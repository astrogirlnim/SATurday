# R4 pin repair report (branch r4/pin-repair, 2026-11-20)

Owner-approved change of accepted declarations. Defect: dossier Section 17 items 3 to 5. Repair: Section 17 item 6.

## The fix

`FStep` (theory/Theory/ProofComplexity/AC0pFrege.lean) keeps its 18 rules in the same order. Three `MOD_p` axioms changed:

| rule | before (now `FStepLegacy`) | after |
|---|---|---|
| 5 | `⊢ mod 0 []` | `⊢ mod r []` for every `r` with `r % p = 0` |
| 6 | `mod r [] ⊢`, `r % p ≠ 0` | unchanged |
| 7 | `mod r (φ :: l), φ ⊢ mod (r + p - 1) l` | `mod r (φ :: l), φ ⊢ mod s l` for every `r, s` with `(s + 1) % p = r % p` |
| 8 | `mod r (φ :: l) ⊢ φ, mod r l` | unchanged |
| 9 | `φ, mod (r + p - 1) l ⊢ mod r (φ :: l)` | `φ, mod s l ⊢ mod r (φ :: l)` for every `r, s` with `(s + 1) % p = r % p` |
| 10 | `mod r l ⊢ φ, mod r (φ :: l)` | unchanged |

In Lean, rule 5 is `∃ r, r % p = 0 ∧ S = ([], [.mod r []])`. Rules 7 and 9 are `∃ r s φ l, (s + 1) % p = r % p ∧ S = ...`.

### Why this option and not the other

The alternative was to add `mod r l ⊢ mod (r % p) l` and its converse as new rules. This option was chosen instead, for two reasons:

- **Faithfulness.** With residues taken in `ℤ/p`, the repaired axioms are exactly the standard defining axioms of AC0[p] Frege (`MOD_{p,0}()`, `¬MOD_{p,i}()` for `i ≠ 0`, and `MOD_{p,i}(Γ, φ) ↔ (MOD_{p,i}(Γ) ∧ ¬φ) ∨ (MOD_{p,i-1}(Γ) ∧ φ)`), written in sequent form. Each standard instance is an instance here. The only extra freedom is the choice of natural number representative, and `FModRepair.d_mod_congr` shows it does not matter: `mod r l ⊢ mod r' l` is derivable whenever `r ≡ r'`, for `0 < p`. Adding a separate conversion rule would not be standard.
- **Simpler downstream proofs.** The number and order of disjuncts in `FStep` stay the same, so every `Or.inr` chain and rule shorthand in eight downstream files still works. Only the MOD-axiom cases needed changes.

Soundness now holds for every `p`, including `p = 0`, through the new lemma `mod_succ_shift`. The hypothesis `0 < p` of `fstep_sound` is kept, now named `_hp`, so the statement is unchanged.

## The defect results are kept, about the old calculus

The pre-repair calculus is kept as `FStepLegacy`, `FProofLegacy`, `FRefutesLegacy` and `AC0pFregeLBLegacy` (end of AC0pFrege.lean).

Statement changes:

- **FregeModArith.lean.** `FModArith.fstep_sound_G`, `fproof_sound_G`, `not_mem_of_G` and `nd_*` now take `FStepLegacy` / `FProofLegacy`, where they took `FStep` / `FProof` before. They mean what they meant when proved: they were about the pinned calculus, which is now named `FStepLegacy`.
- **FregeModElim.lean.**
  - `FModElim.block` takes `FStepLegacy`.
  - `elim_mod` and `frefutes_elim_mod` take `FProofLegacy` / `FRefutesLegacy` as input. They still output a MOD-free proof of the repaired `FStep`. The MOD-free rules are the same in both calculi.
  - `FModElim.ac0pFregeLB_iff` is renamed `FModElim.ac0pFregeLBLegacy_iff : AC0pFregeLBLegacy p ↔ BDFregeLB p` (p ≥ 2).
  - New: `fproofLegacy_init`, `fstepLegacy_of_noMod` and `frefutesLegacy_of_noMod` (a MOD-free repaired proof is a legacy proof), and `ac0pFregeLB_bd : AC0pFregeLB p → BDFregeLB p`.

## Sanity lemmas for the repaired system (FregeModRepair.lean, namespace FModRepair)

`Der p F S` means "S is a line of some `FProof p F`".

- `d_mod_p_nil`: `⊢ MOD_{p,p}()` is derivable. It is an axiom. Contrast `nd_mod_p_nil`.
- `d_true_arg`: from the unit clause `{x_i} ∈ F`, `⊢ MOD_{p,1}(x_i)` is derivable. Contrast `nd_true_arg`, which rules this out for the legacy calculus for every residue whenever `F` is satisfiable with `x_i` true, for example `F = {{x_i}}`. A general helper `der_mod_one` derives `⊢ MOD_{p,1}(ψ)` from `⊢ ψ`.
- `d_insert` / `der_insert`: `⊢ MOD_{p,0}(φ,…,φ)` with `p` copies is derivable for every `φ`. Contrast `nd_insert`.
- `d_mod_congr`: the residue congruence described above.
- `g0_not_model`: for p ≥ 2, the `G = {0}` model is not a model of the repaired `FStep`.
- `sig_fails`: `FModElim.sig` sends the repaired axiom `⊢ MOD_{p,p}()` to `⊢ OR()`, which no assignment satisfies. So the MOD-elimination proof of `ac0pFregeLBLegacy_iff` does not carry over.

What can be said about the equivalence itself for the repaired target: only `AC0pFregeLB p → BDFregeLB p` (`ac0pFregeLB_bd`) is proved. The converse is R4 itself. Its negation would require refuting the open problem or showing that bounded-depth Frege simulates AC0[p] Frege, which is believed false, since Count_p / Tseitin mod p separate them. So neither direction is provable here.

## Downstream recheck

All of these were redone and build. Every statement keeps its text, and its meaning is now relative to the standard `FStep`:

- **`fstep_sound`.** The MOD cases now use `mod_succ_shift`.
- **`frefutes_unsat`.** Unchanged.
- **`frefutes_of_unsat` and `sim_resolution`.** Unchanged. They use no MOD axiom.
- **`FBridge.step_sim` (FregeRankBridge.lean, so `FBridge.frege_to_R`).** The `⊢ MOD_r()` case uses `(r : ZMod p) = 0`. The shifted cases use the new `FBridge.cast_pred_of : (s+1) % p = r % p → (s : ZMod p) = r - 1`. The old `cast_pred` is kept but no longer used.
- **`FDeg.step_sim` (FregeDegBridge.lean, so `FDeg.frege_to_PIC`).** The MOD cases are semantic, through `fstep_sound`. Only the patterns and witnesses changed.
- **`FWide.sel_fstep` (FregeWideAnd.lean).**
- **`FTree.step_refA` (FregeTree.lean).** This covers `TProof`, `TProofH` and all tree results.
- **`KEval.step_sound` and `QP.qstep_sound`.** These are MOD-free, so the MOD cases are ruled out. Only the patterns changed.
- **Frontier pins.** `AC0pFregeFrontier.r4_target`, `FBridgeFrontier` and `FDegFrontier` keep the same text. Their meaning changed only through `FStep`. `r4_target` now states the standard AC0[p] Frege lower bound, so it is no longer equivalent to a known bounded-depth Frege bound.

## Not done

- The MOD-gate library for the repaired system: additivity, permutation, deletion of `p` copies, and scaling, as derivations of polynomial size. Only individual instances were derived. `nd_add`, `nd_delete` and `nd_scale` now have only semantic validity (`valid_*`); no derivation was written for them in the repaired calculus.
- No depth or size bounds are attached to the sanity derivations.
- Remote CI has not been observed, because nothing was pushed.
- No independent check of the repaired statement against a source text: no page or section number of Krajíček's book was verified.

## Best next step

Build the MOD-gate arithmetic library for the repaired `FStep`: additivity `MOD_r(l), MOD_s(l') ⊢ MOD_{r+s}(l ++ l')`, permutation invariance, and deletion and insertion of `p` copies, each with polynomial size at depth `max + 1`. Then attempt the Pang `Res(lin F_p)` → `FRefutes p 2` embedding that dossier Section 17 item 1 called for. That would give the first real link from the strongest proved bound to the repaired pin. In parallel, have a reviewer check item 6 of the dossier against a primary source for the standard MOD_p axioms (Section 3.3).
