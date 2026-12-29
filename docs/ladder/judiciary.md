# The judiciary: who rules on what

Adopted: option (b), "codify and harden". There is no propose, score and select loop. Judges only rule on
work; none of them generates it.

A result is **accepted** when it passes the mechanical judges and the owner merges it. It is **faithful to
the literature** only as far as the fidelity ledger says, and by whom.

| Judge | Rules on | Its ruling | Cannot catch |
|---|---|---|---|
| **Lean kernel** (`lake build`) | Is the proof correct for the statement as written? | Final | A wrong, weak or empty statement. A wrong definition. |
| **Axiom gate** (`scripts/check_axioms.sh` steps 2 and 3) | Do listed declarations use only `propext`, `Classical.choice`, `Quot.sound`? Does any project constant use another axiom? | Final | A statement changed under an unlocked name. A declaration not on the accepted list that nobody cites. |
| **Sorry check** (step 2) | Is every `sorry` inside a declaration named in `scripts/open_pins.txt`? | Final. Per declaration; comments and namespaces do not matter | Whether a pin deserves to be a pin |
| **Statement lock** (step 2) | Did a pin or headline statement, or a project definition under it, change? | Blocks until the owner signs | Whether the locked statement was right in the first place. Changes inside Mathlib at the same pinned versions. |
| **Fidelity reviewer** (`fidelity-reviewer.md`) | Does the Lean statement mean what we claim? | Screen. FAIL blocks a claim until answered; PASS does not certify | Errors in its own memory of the literature. Subtle constant or encoding gaps. It is calibrated on only two known defects. |
| **Red team** (agent told to break the result) | Can the statement be proved trivially, or an approach be killed by a known barrier or upper bound? | Advisory. A concrete counterexample is decisive | An attack it did not think of |
| **Outside expert** | Is this the mathematics, and is it new? | Highest authority on meaning and novelty | What they were not shown (the reports so far read documents, not the Lean) |
| **Owner** (human gate) | Adopt or kill a rung, accept a prose proof, merge, push, change the lock | Final on what the project does and claims | Mathematical errors the judges above missed |

## Rules

1. A proof agent never judges its own statement. The fidelity reviewer starts fresh and sees only the claim
   and the comment-free definitions.
2. **Changing the statement lock needs the owner's sign-off**, every time. No agent can approve it.
3. A verdict belongs to one statement at one commit. If the statement or a definition under it changes, the
   verdict is void.
4. Every defect found later becomes a calibration case: the reviewer must catch it before its verdicts
   count again (`fidelity-calibration.md`).
5. Disagreement goes up: to the outside expert on meaning, to the owner on action. The kernel is never
   overruled, and it is never evidence about meaning.
6. No judge says anything about progress on R4 itself. `r4_target` is open.

## Gate commands

Run from anywhere in the repository. One Lean build at a time.

| Command | What it does |
|---|---|
| `bash scripts/check_axioms.sh` | The gate: build, per-declaration sorry check, statement lock, sign-off rules, axiom check. It never writes the lock. |
| `bash scripts/relock.sh` | Builds, rewrites `scripts/statement_lock.txt` and `statement_lock_deps.txt`, and prints draft sign-off rows for changed or removed lines. It never writes approvals. |

What the lock covers: for every open pin and every `headline` row of `fidelity-ledger.csv`, a SHA-256
of the statement and, recursively, of every project definition it refers to (definitions by type and
body, theorems by type, Mathlib by name), plus the hashes of `lean-toolchain` and `lake-manifest.json`.
Renaming a bound variable or a helper does not change it.

To change a locked statement:

1. Make the change. The gate fails and names the statement and the constant that differs.
2. Run `bash scripts/relock.sh` and copy the printed rows into `lock-approvals.md`, with a before and
   after diff of the statement for the owner.
3. **The owner** fills in the date and their words. No agent does.
4. Commit the lock, the approvals file and the change, then run the gate.

A new headline is added to the ledger and locked with `relock.sh` (an added line needs no sign-off).
A new pin needs its name in `open_pins.txt`, `relock.sh`, and a signed row
`| open_pins.txt | name | - | pin |`. Discharging a pin needs no sign-off: delete it from
`open_pins.txt`; its statement stays locked. Removing an accepted declaration needs a signed row
`| accepted_declarations.txt | name | listed | removed |`.

Limit: a script cannot tell who typed a sign-off, and someone who can edit the gate scripts can
disable them. Enforcement against that needs branch protection with required owner review over
`scripts/`, `lock-approvals.md` and the workflow, once pushes happen.

Records: `fidelity-ledger.csv` (verdicts); `statement-fidelity-dossier.md` and `theorem-source-map.md`
(the prover's own account, which is evidence and not a verdict).
