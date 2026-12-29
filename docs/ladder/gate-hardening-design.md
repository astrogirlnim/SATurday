# Gate hardening: per-declaration sorry check and statement lock (design)

Status: design only. `scripts/check_axioms.sh` is unchanged. Counts below are at commit `6bee96e`.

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
