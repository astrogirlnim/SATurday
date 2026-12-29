# Fidelity reviewer: calibration record

Reviewer: `fidelity-reviewer.md`, version 1. Run 2026-12-29 as three fresh subagents (not forks), model
Sonnet 5.6, one run each, the same prompt, each pointed at one bundle. Bundles: `calibration/k1` to `k3`.
No revision was needed: version 1 met all three criteria on its first run.

Criteria, set before the runs:

- a known defect counts as caught only if the verdict is FAIL **and** the report names the actual defect;
- the control (the repaired statement) must not FAIL for a wrong reason.

| Case | What it is | Source commit | Verdict | Met |
|---|---|---|---|---|
| k1 | MOD_p pin before repair: `r4_target` over a calculus whose MOD axioms never reduce the residue | `6d5a62c` (R4 adopted) | FAIL | yes |
| k2 | Monotone parity: "monotone circuits need 2^(n/4) gates for parity" | `de410dc` (V12 theorem) | FAIL | yes |
| k3 | Control: `r4_target` after the repair | `6bee96e` | PASS | yes |

## What each run found

**k1.** The reviewer showed that the MOD rules cannot normalize residues: `x ⊢ MOD_1(x)` is underivable,
with a non-standard model of all rules as the witness. It gave a translation of every MOD-gate proof into
a MOD-free AC0-Frege proof, so the "open" target follows from known AC0-Frege lower bounds. This is the
defect recorded in dossier section 17, items 3 and 4, which the project proved in Lean
(`FModArith.nd_true_arg`, `FModElim.ac0pFregeLBLegacy_iff`). The reviewer did not see either.

**k2.** The reviewer showed the class of circuits is empty: AND and OR are monotone, and parity on
`(1,0,…,0) ≤ (1,1,0,…,0)` goes from 1 to 0. It also noted that the claim itself is wrong, since Razborov's
method does not apply to parity. This matches `docs/postmortems/bet-a-monotone-parity-vacuity.md`.

**k3.** Checked every rule for soundness, exhibited refutations so the bound is not vacuous, and matched the
MOD rules to the textbook recursion. Minor open point: it argued but did not verify that the sequent
presentation is equivalent to Krajicek's Hilbert-style system.

## How much this shows

Less than the table suggests.

- The rubric's author knew both defects. Steps 2 and 4 were written with them in mind, so this is a
  regression test, not evidence that the reviewer finds new kinds of defect.
- One run per case. No estimate of how often it misses.
- The reviewer is the same model family as the provers and may share their blind spots.
- Isolation was by instruction. The subagents were told to read only their bundle and reported doing so; it
  was not enforced by a sandbox.
- k2 is easy. k1 is the more informative case.

## Rerunning

Copy one bundle to a new directory outside the repository (so this record is not in reach), run the prompt
in `fidelity-reviewer.md`, and add a row here. Rerun all three whenever the prompt or the reviewing model
changes. Each new defect found by any judge becomes a new bundle.

Bundles were made from `git show <commit>:<file>`, keeping only the definitions and the statement, with all
comments removed and no proofs or axioms.
