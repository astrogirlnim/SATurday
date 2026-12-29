#!/usr/bin/env python3
"""Policy half of the axiom gate. Facts come from CheckDecls.lean.

  gate.py check <build-log>   per-declaration sorry check, statement lock, sign-off rules
  gate.py relock <build-log>  rewrite scripts/statement_lock.txt (never writes approvals)
"""
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PINS = "scripts/open_pins.txt"
LOCK = "scripts/statement_lock.txt"
LOCK_DEPS = "scripts/statement_lock_deps.txt"
ACCEPTED = "scripts/accepted_declarations.txt"
LEDGER = "docs/ladder/fidelity-ledger.csv"
APPROVALS = "docs/ladder/lock-approvals.md"
ENV_FILES = ["lean-toolchain", "lake-manifest.json"]
failures = []


def log(msg):
    print(f"[axiom-gate] {msg}", flush=True)


def fail(msg):
    failures.append(msg)
    log(f"FAIL: {msg}")


def read(path):
    try:
        with open(os.path.join(ROOT, path), encoding="utf-8") as f:
            return f.read()
    except FileNotFoundError:
        return None


def names(text):
    lines = (l.strip() for l in (text or "").splitlines())
    return [l for l in lines if l and not l.startswith("#")]


def parse_lock(text):
    out = {}
    for line in names(text):
        kind, name, digest = line.split()
        out[name] = (kind, digest)
    return out


def headlines():
    rows = csv.DictReader((read(LEDGER) or "").splitlines())
    return sorted({r["artifact"] for r in rows if r["kind"] == "headline"})


def env_hashes():
    out = {}
    for name in ENV_FILES:
        with open(os.path.join(ROOT, "theory", name), "rb") as f:
            out[name] = hashlib.sha256(f.read()).hexdigest()
    return out


def extract(roots):
    with tempfile.TemporaryDirectory() as tmp:
        roots_file, out_file = os.path.join(tmp, "roots"), os.path.join(tmp, "out.json")
        with open(roots_file, "w") as f:
            f.write("\n".join(roots) + "\n")
        subprocess.run(
            ["lake", "env", "lean", "--run", "../scripts/gate/CheckDecls.lean", roots_file, out_file],
            cwd=os.path.join(ROOT, "theory"), check=True)
        with open(out_file, encoding="utf-8") as f:
            return json.load(f)


def merkle(units):
    """unit name -> SHA-256 of its serialization with each reference replaced by the child hash."""
    done, stack = {}, list(units)
    while stack:
        u = stack[-1]
        if u in done:
            stack.pop()
            continue
        missing = [d for d in units[u]["deps"] if d not in done]
        if missing:
            if len(stack) > 10 * len(units) + 100:
                raise RuntimeError(f"cyclic definitions under {u}")
            stack.extend(missing)
            continue
        deps = units[u]["deps"]
        text = re.sub("\x01(\\d+)\x01", lambda m: done[deps[int(m.group(1))]], units[u]["ser"])
        done[u] = hashlib.sha256(text.encode()).hexdigest()
        stack.pop()
    return done


def closure(units, start):
    seen, todo = set(), [start]
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(units[u]["deps"])
    return seen


def culprits(units, hashes, old, start):
    """The deepest constants under `start` that differ from the recorded ones."""
    changed = {u for u in closure(units, start) if old.get(u) != hashes[u]}
    return sorted(u for u in changed if not any(d in changed for d in units[u]["deps"]))


# ------------------------------------------------------------- sign-off -----

def approvals():
    """Rows `| file | name | old | new | date | owner's words |` with date and words filled in."""
    out = set()
    for line in (read(APPROVALS) or "").splitlines():
        cells = [c.strip().strip("`") for c in line.strip().strip("|").split("|")]
        if line.startswith("|") and len(cells) >= 6 and cells[4] and cells[5]:
            out.add(tuple(cells[:4]))
    return out


def git(*args):
    r = subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def history():
    """(parent, commit) pairs since the commit that introduced the gate, the baseline. Only parents
    that already descend from it count, so merging an older branch is compared with our side."""
    added = (git("log", "--diff-filter=A", "--format=%H", "--", "scripts/gate/gate.py") or "").split()
    if not added:
        return []
    base = added[-1]
    lines = (git("rev-list", "--ancestry-path", "--parents", f"{base}..HEAD") or "").splitlines()
    since = {base} | {l.split()[0] for l in lines}
    return [(p, l.split()[0]) for l in lines for p in l.split()[1:] if p in since]


def versions(path, pairs):
    """(before, after, where) for every change to `path` in `pairs`, and the uncommitted change.
    `before` is None when the file did not exist yet."""
    specs = [f"{c}:{path}" for pair in pairs for c in pair]
    r = subprocess.run(["git", "-C", ROOT, "cat-file", "--batch-check=%(objectname)"],
                       input="\n".join(specs) + "\n", capture_output=True, text=True, check=True)
    ids = r.stdout.splitlines() if specs else []
    for i, (_, commit) in enumerate(pairs):
        old, new = ids[2 * i], ids[2 * i + 1]
        if old != new and not old.endswith("missing"):
            after = "" if new.endswith("missing") else git("cat-file", "blob", new)
            yield git("cat-file", "blob", old), after, commit[:7]
    yield git("show", f"HEAD:{path}"), read(path) or "", "working tree"


def signoff_check():
    if (git("rev-parse", "--is-shallow-repository") or "").strip() != "false":
        fail("shallow or missing git history; sign-off rules cannot be checked (fetch-depth: 0)")
        return
    ok, missing, pairs = approvals(), {}, history()
    for path, transitions in (
        (LOCK, lambda a, b: [(n, h[1], parse_lock(b).get(n, (None, "removed"))[1])
                             for n, h in parse_lock(a).items()
                             if parse_lock(b).get(n, (None, "removed"))[1] != h[1]]),
        (PINS, lambda a, b: [(n, "-", "pin") for n in set(names(b)) - set(names(a))]),
        (ACCEPTED, lambda a, b: [(n, "listed", "removed") for n in set(names(a)) - set(names(b))]),
    ):
        for before, after, where in versions(path, pairs):
            if before is None or before == after:
                continue
            for name, old, new in transitions(before, after):
                row = (os.path.basename(path), name, old, new)
                if row not in ok:
                    missing.setdefault(row, where)
    for row, where in sorted(missing.items()):
        fail(f"no owner sign-off for change in {where}; needs a row in {APPROVALS}:\n"
             f"    | {' | '.join(row)} | <date> | <owner's words> |")


# ---------------------------------------------------------------- checks ----

def sorry_check(facts, pins, build_log):
    for p in facts["problems"]:
        fail(p)
    sorried = facts["sorried"]
    for name, mod in sorted(sorried.items()):
        if name not in pins:
            fail(f"sorry outside the open-pin list: {name} ({mod})")
    for pin in sorted(pins):
        if pin not in sorried:
            fail(f"open pin does not exist or no longer uses sorry, remove it from {PINS}: {pin}")
    # Backstop for sorries that leave no constant behind (`example`, commands).
    spans = [facts["ranges"][p] for p in pins if p in facts["ranges"]]
    warnings = re.findall(r"^warning: (?:\S*?/theory/)?(Theory\S*?)\.lean:(\d+):\d+: "
                          r"declaration uses .?sorry", build_log, re.M)
    if len({w for w in warnings}) < len({s[0] for s in spans}):
        fail("build log shows fewer sorry warnings than expected; the backstop cannot be trusted")
    for path, line in sorted(set(warnings)):
        mod, line = path.replace("/", "."), int(line)
        if not any(m == mod and a <= line <= b for m, a, b in spans):
            fail(f"sorry warning outside every open pin: {path}.lean:{line}")
    accepted = set(names(read(ACCEPTED)))
    log(f"declarations conditional on an open pin: {len(facts['conditional'])}")
    for name in sorted(facts["conditional"]):
        log(f"  conditional: {name}")
        if name in accepted:
            fail(f"accepted declaration depends on an open pin: {name}")


def lock_check(facts, pins):
    lock = parse_lock(read(LOCK))
    units, roots = facts["units"], facts["roots"]
    hashes = merkle(units)
    old_deps = dict(l.split() for l in names(read(LOCK_DEPS)))
    env = env_hashes()
    for name in sorted(set(pins) | set(headlines()) | set(env)):
        if name not in lock:
            fail(f"not in the statement lock: {name}")
    for name, (kind, digest) in sorted(lock.items()):
        if kind == "env":
            if env.get(name) != digest:
                fail(f"statement lock: theory/{name} changed (it fixes what Mathlib names mean)")
        elif name not in roots:
            fail(f"statement lock: locked declaration is gone: {name}")
        elif hashes[roots[name]] != digest:
            via = culprits(units, hashes, old_deps, roots[name]) or ["(no recorded difference)"]
            fail(f"statement lock: {name} changed via {', '.join(via)}")
    log(f"statement lock: {len(lock)} entries, {len(units)} project constants under them")


def relock(facts, pins):
    units, roots = facts["units"], facts["roots"]
    hashes = merkle(units)
    old = parse_lock(read(LOCK))
    new = {n: ("env", h) for n, h in env_hashes().items()}
    wanted = set(pins) | set(headlines()) | {n for n, (k, _) in old.items() if k != "env"}
    for name in sorted(wanted):
        if name not in roots:
            log(f"not found, left out of the lock: {name}")
            continue
        new[name] = ("pin" if name in pins else "headline", hashes[roots[name]])
    with open(os.path.join(ROOT, LOCK), "w") as f:
        f.write("# kind name sha256. Written by scripts/relock.sh. A changed or removed line needs\n"
                f"# the owner's sign-off in {APPROVALS}.\n")
        for name, (kind, digest) in sorted(new.items(), key=lambda x: (x[1][0], x[0])):
            f.write(f"{kind} {name} {digest}\n")
    with open(os.path.join(ROOT, LOCK_DEPS), "w") as f:
        f.write("# constant sha256, for naming what changed. Diagnostic only.\n")
        for u in sorted(units):
            f.write(f"{u} {hashes[u]}\n")
    changed = [(n, h, new.get(n, (None, "removed"))[1]) for n, (_, h) in old.items()
               if new.get(n, (None, "removed"))[1] != h]
    log(f"wrote {LOCK} ({len(new)} entries, {len(changed)} changed or removed)")
    if changed:
        log(f"owner sign-off needed. Draft rows for {APPROVALS} (the owner fills the last two):")
        for n, a, b in sorted(changed):
            print(f"| statement_lock.txt | {n} | {a} | {b} |  |  |")


def main():
    mode, build_log = sys.argv[1], open(sys.argv[2], encoding="utf-8", errors="replace").read()
    pins = set(names(read(PINS)))
    locked = [n for n, (k, _) in parse_lock(read(LOCK)).items() if k != "env"]
    facts = extract(sorted(pins | set(headlines()) | set(locked)))
    log(f"checked {facts['constants']} constants in {facts['modules']} modules, "
        f"{len(pins)} open pins")
    if mode == "relock":
        relock(facts, pins)
    else:
        sorry_check(facts, pins, build_log)
        lock_check(facts, pins)
        signoff_check()
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
