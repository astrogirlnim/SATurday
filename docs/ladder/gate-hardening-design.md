# Gate hardening: per-declaration sorry check and statement lock (design)

Status: **built** (2026-12-29). Commands are in `judiciary.md`; measured behaviour and the differences
from this design are in "As built" at the end. Counts below are at commit `6bee96e`; the problem and
design sections are kept as written.

## Problem

Step 2 passes any file whose text contains "Frontier", including in a comment. 18 files do. Several also
hold accepted theorems, and `*Frontier` namespaces themselves hold proved theorems on the accepted list
(`MGGFrontier`, `TseitinFrontier`, `CSExpansionFrontier`). So neither file nor namespace says what is open.
The accepted list is opt-in, and nothing notices a changed statement. The MOD_p defect would not have shown
in the text of `r4_target`: it sat in the definition of `FStep`.

## 1. Per-declaration sorry check (replaces step 2)

**Open-pin list** `scripts/open_pins.txt`: fully qualified names that may use `sorry`. Initial content, the
14 current sorries (names read from source text; the first run of the checker must confirm them):

```
SATurday.ProofComplexity.AC0pFregeFrontier.r4_target
FDegFrontier.log2_degree_target
FBridgeFrontier.depth1_tseitin_target
BKZFrontier.swphp_tseitin_degree_target
BKZRetractFrontier.rwphp_tseitin_degree_target
ConnerydFrontier.random_kcnf_crit
SATurday.ProofComplexity.CuttingPlanesFrontier.monoReal_clique_lb
SATurday.ProofComplexity.TseitinFrontier.exists_cubic_hasExpansion_family
SATurday.ProofComplexity.TseitinFrontier.exists_tseitin_expander_hard_family
SATurday.ProofComplexity.CSExpansionFrontier.boundaryCovered_of_eraseMinimal
SATurday.ProofComplexity.CSExpansionFrontier.cs_expansion_width_lower_bound
SATurday.ProofComplexity.CSExpansionFrontier.exists_cs_expanding_3cnf
SATurday.ProofComplexity.CSExpansionFrontier.exists_cs_clause_expanding_3cnf_cluster23
SATurday.ProofComplexity.CSExpansionFrontier.exists_spreads_matchable_unsat_random3CNF
```

**Checker** `scripts/gate/CheckDecls.lean`, run with `lake env lean --run` after the build:

1. Import **every** module found under `theory/Theory/` (import list generated from the file tree, so a
   module not imported by `Theory.lean` cannot hide).
2. For each constant defined in those modules:
   - fail if it is an `axiom`;
   - compute its axiom set (memoized closure over used constants) and fail on anything outside `propext`,
     `Classical.choice`, `Quot.sound`, `sorryAx`;
   - if its own type or value mentions `sorryAx`, attribute it to the enclosing user declaration (auxiliary
     constants such as `foo._proof_1` or `foo.match_1` belong to `foo`). Fail unless that name is an open pin.
3. Fail if an open pin no longer exists or no longer uses `sorry`. Removing a discharged pin from the list
   is always allowed.
4. Print every declaration that depends on a pin through other declarations (the conditional results), and
   fail if one of them is on the accepted list.

Adding a name to `open_pins.txt` needs the same owner sign-off as the lock.

**Accepted list only grows.** Fail if a line present in `scripts/accepted_declarations.txt` at the merge
base with `main` is gone, unless the removal is signed off in the approvals file below.

## 2. Statement lock

**Locked names** `scripts/statement_lock.txt`, one per line: `kind  name  sha256`, with `kind` = `pin` (all
open pins) or `headline` (the artifacts in `docs/ladder/fidelity-ledger.csv`). The header records the hashes
of `lean-toolchain` and `lake-manifest.json`, which fix what Mathlib names mean.

**What is hashed.** Not source text, and not the statement alone. For each locked name, a Merkle hash of:

- its type;
- recursively, every project constant the type refers to: for a definition its type **and body**, for an
  inductive type or structure its constructor types, for a theorem its type only;
- Mathlib and core constants by name only.

Expressions are serialized canonically: binder names and metadata dropped; each project constant replaced by
its own hash, so renaming a helper is not a change; a self-reference in an inductive is a fixed marker. The
checker writes the serialization and a script takes SHA-256. It does not use Lean's `Expr.hash`, which is not
promised stable across toolchains. Known noise: a proof term embedded inside a definition body changes the
hash when it is rewritten; replacing proof subterms by a placeholder removes this if it bites.

**Failure output** names the locked statement and the first differing constant, for example
`r4_target changed via FStep`.

**Sign-off.** A relock command rewrites the hashes. The gate accepts a changed or removed lock line only if
`docs/ladder/lock-approvals.md` has a row with the name, old hash, new hash, date and the owner's words.
Agents draft the row with a before and after diff; the owner fills in the approval. Limit: a script cannot
tell who typed it. Real enforcement is a GitHub CODEOWNERS rule with branch protection over the lock, pin
list, approvals file, gate scripts and workflow, once pushes happen.

## 3. Tests the gate must pass before it is trusted

Each on a scratch branch; each must FAIL the gate:

1. a `sorry` added to a proved lemma in `Tseitin.lean` outside `TseitinFrontier`;
2. a new sorried theorem inside a `Frontier` namespace and not on the pin list;
3. a sorried module not imported by `Theory.lean`;
4. `FStep` rule 5 reverted to `mod 0 []` (the lock must report `r4_target`);
5. an accepted declaration deleted from the list.

And one must PASS: renaming a bound variable in `r4_target`.

## Cost

One or two sessions and one full gate run to validate. The closure walk should add little to the build time
(not measured). The CI workflow needs no change, since it calls the same script.

## As built

Code: `scripts/gate/CheckDecls.lean` (facts), `scripts/gate/gate.py` (policy), `scripts/relock.sh`.

Differences from the design above:

- Sign-off is checked against **every commit since the gate was introduced**, not the merge base with
  `main`: on `main` itself the merge base is `HEAD`, which would hide a committed change. The CI
  checkout now uses `fetch-depth: 0`; a shallow history fails.
- Backstop added: every "declaration uses sorry" build warning must lie inside an open pin, so a sorry
  in an `example`, which leaves no constant, is also caught.
- Per-constant hashes are in `scripts/statement_lock_deps.txt`, used only to name what changed.
- The accepted-declaration axiom check (step 3) is unchanged.

The first lock and pin list are a baseline (35 entries: 14 pins, 19 headlines, 2 toolchain files;
417 project constants under them). The owner has not reviewed them statement by statement.

## Test record (2026-12-29)

Throwaway commits on a scratch branch, since deleted; none was merged.

**Current tree.** 26210 constants in 233 modules; all 14 sorries attributed to the 14 listed pins; one
declaration conditional on a pin (`ConnerydFrontier.conneryd_random_depth2`); 2781 accepted
declarations within the three axioms.

**(a) Stray sorry in `frefutes_of_unsat` (`AC0pFrege.lean`, which also holds the R4 pin).** The old
step 2 passes this file, since it contains "Frontier". New gate, exit 1:

```
FAIL: sorry outside the open-pin list: SATurday.ProofComplexity.frefutes_of_unsat (Theory.ProofComplexity.AC0pFrege)
FAIL: sorry warning outside every open pin: Theory/ProofComplexity/AC0pFrege.lean:598
  conditional: SATurday.ProofComplexity.QP.countq_refutable
FAIL: accepted declaration depends on an open pin: SATurday.ProofComplexity.QP.countq_refutable
```

(Step 3 also failed, since the lemma and a user of it are on the accepted list.)

**(b) Changed pin statement** (`<` to `≤` in `log2_degree_target`), with a renamed hypothesis in
`swphp_tseitin_degree_target` in the same commit. The build succeeds; the gate exits 1 with one
failure, and the rename is not reported:

```
FAIL: statement lock: FDegFrontier.log2_degree_target changed via FDegFrontier.log2_degree_target
```

**(c) Relock without sign-off** (`relock.sh`, committed). Gate exit 1:

```
FAIL: no owner sign-off for change in 5dc8b4e; needs a row in docs/ladder/lock-approvals.md:
    | statement_lock.txt | FDegFrontier.log2_degree_target | a59a680d... | 60f6fe7b... | <date> | <owner's words> |
```

**Partial checks, without a build of the change.** Removing an accepted declaration and adding a pin
name in the working tree are each reported as needing sign-off. Altering the serialization of `FStep`
or `cnfSize` in the extracted facts makes the culprit under `r4_target` that constant; no real source
change to a definition under a pin was run through the whole gate.

Not run: a new sorried theorem inside a `Frontier` namespace (same code path as (a)). A module not
imported by `Theory.lean` is still built and checked, since the lakefile globs all of `Theory/`.

