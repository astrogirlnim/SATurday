# R4 sep-sizes: clean bound, conditional separation, link D (branch r4/sep-sizes, 2026-11-20)

New file `theory/Theory/ProofComplexity/FregeModSep.lean` (namespace `FModSep`, 21 declarations, no unfinished proofs, no axioms). Dossier Section 17 item 9.

## 1. Clean bound
- `tsLines_cub_le`: `tsLines p n 3 (3n) <= tsConst p * (n+1)^3`, `tsConst p = 80000 (p+1)^10` (via `combC_le`: `combC p N <= 2000 (p+1)^3 (N+1)^2`, `vtxC_three_le`, `tsN_cub_succ_le`).
- `tseitin_cubFam_frefutes_poly`: `L.length <= tsConst p (n+1)^3`, `fSize L <= tsSizeConst p (n+1)^4`, `tsSizeConst p = 51840000 (p+1)^15`, `n = 8m^2`, `m >= 6`.
- `frefutes_one_poly`: for large `m`, a depth 1 `FRefutes p` refutation with `fSize <= n^5`.
Constants are crude, not optimized.

## 2. Conditional separation
- `BenSassonBD p` is a `def` (not an axiom): for all `d`, `c`, large `m`, every MOD-free `FRefutes p d` refutation of `tcnf (cubFam m) p (tseitinCharge1 ..)` has `n^c < fSize`. Same shape as `FModElim.BDFregeLB`, restricted to one family; `benSassonBD_bdFregeLB` shows it implies `BDFregeLB p` (on the family `sepFam p`).
- `legacy_superpoly_of_benSassonBD` (through `FModElim.frefutes_elim_mod`, same arithmetic as `ac0pFregeLBLegacy_iff`), `legacy_no_poly_family`.
- `separation_of_benSassonBD`: repaired `FRefutes p 1` has `n^5` size refutations (unconditional part is `frefutes_one_poly`); no depth `d` legacy polynomial family (conditional).
The hypothesis is Ben-Sasson's bounded-depth Frege lower bound for Tseitin mod `p`, not formalized here. Nothing is proved about lower bounds.

## 3. Link D
- `cnfSize_tcnf_le`: for degree at most `D`, `cnfSize (tcnf G q b) <= |E| q + 2|E| q^2 + n q^D D` (the forbidden-labelling clauses are counted through their restriction to the edges at the vertex, not through all `q^|E|` labellings).
- `sepFam q`: the empty-clause CNF at index 0 (so that `cnfSize <= (0+1)^c0` holds) and `tcnf (cubFam (k+6)) q (tseitinCharge1 ..)` otherwise. `sepFam_props`: polynomial `cnfSize` (`c0 = 288 K + 2`, `K = 3q + 6q^2 + 3q^3`) and unsatisfiable.
- `ac0pFregeLB_of_rwphp`: `BKZ.RwphpTseitinDegLB p q` and `BKZ.RwphpSim p q` (both unproved hypotheses) give `AC0pFregeLB p`, for `q >= 2`. The shapes matched; the only adaptation was the explicit `k`-indexed family with `k^c <= (8 (k+6)^2)^c`. Link D is closed in Lean. If `q = p` the two hypotheses contradict the positive control, so only `q != p` is of interest.

## Not done
No lower bound of any kind; `RwphpTseitinDegLB`, `RwphpSim` and `BenSassonBD` remain unproved. Remote CI unobserved; nothing pushed.

## Gate
See the final line of the branch merge commit message / session reply for the declaration count.
