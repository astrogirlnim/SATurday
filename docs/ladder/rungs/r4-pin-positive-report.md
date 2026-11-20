# R4 positive control for the repaired pin (branch r4/pin-positive, 2026-11-20)

Follows `r4-frege-modlib-report.md` ("Best next step"). Dossier Section 17, item 8.

## Result

`theory/Theory/ProofComplexity/FregeModTseitin.lean` (namespace `FModTseitin`), no sorries, 47 declarations registered.

**`FModTseitin.tseitin_frefutes`.** For a prime `p` (`[Fact p.Prime]`), a graph `G : FinGraph n` with every degree at most `D`, and a charge `b : Fin n → ZMod p` with `Σ_v b v ≠ 0`:

```
∃ L, FRefutes p 1 (tcnf G p b) L ∧ L.length ≤ tsLines p n D |E| ∧
  fSize L ≤ tsLines p n D |E| · ((D + 2p + 6) · (tsN p |E| + 2p + 2D + 6))
```

where `|E| = G.card` and

- `tsN p E = 2p²·(E·p)` (the gate-width parameter, at least `2p²` times the number of variables);
- `tsLines p n D E = n · (vtxC p D (tsN p E) + combC p (tsN p E) + 6) + 5`;
- `vtxC p D N = (p+1)^D · (3D + 20N + p + 13)` (one vertex equation from its clauses);
- `combC` is `FModPang.combC` (one Gaussian-elimination step; `combC p N = O(p(N+1)² + p⁴(N+1))`).

So, for fixed `p` and `D`, `O(n·|E|²)` lines and `O(n·|E|³)` total size; in `p`, roughly `O(n·p⁷|E|² + n·(p+1)^D·p³|E|)` lines. Every line has depth 1. The formula `tcnf G p b` is the repository's one-hot Tseitin mod `q` CNF (TseitinBool.lean) at `q = p`, the same encoding the lower-bound files use. Connectivity is not needed: a nonzero total charge suffices.

**`FModTseitin.tseitin_cubFam_frefutes`.** For the cubic expander family `cubFam m` of the lower-bound files (`n = m·m·8` vertices, charge `tseitinCharge1`, `m ≥ mggInformativeFloor`): `FRefutes p 1` refutations with at most `tsLines p n 3 (3n)` lines (`O(p⁷ n³)`) and `fSize ≤ tsLines p n 3 (3n) · (2p + 9)(tsN p (3n) + 2p + 12)` (`O(p¹¹ n⁴)`).

## Route

Route (b), the direct one, but reusing the Pang translation: no `Pang.Refutation` is built, because the clause-to-equation step is the hard part of either route, and in the direct route it is a single case tree.

1. **Vertex equation as a gate.** `hpol G b v = Σ_e sgn(v,e)·y_e − b_v` with `y_e = Σ_{j<p} j·x_{e,j}` (`ypol`, `sgn`). Its translation `FModPang.trF vs (hpol G b v)` is `MOD_{p, b_v.val}` of the one-hot atoms with multiplicities (`res_hpol`, `cf_hpol`, `cf_ypol_xv`).
2. **From the clauses (`vertex`).** A case tree (`tree`) over the values of the at most `D` edges at `v`: at each edge, the "at least one value" clause `aloC` and `OR`-left split into `p` branches, each fixing one atom `x_{e,j}` in the antecedent. At a leaf with labelling `α` (`leaf`):
   - if `netAt v α ≠ b_v`, the forbidden-labelling clause `vC v α` is an axiom and refutes the branch (`dr_clause_false`);
   - otherwise the gate is evaluated (`eval_list`). The atoms of the branch are true. Every other atom with a nonzero coefficient is refuted by an "at most one value" clause `amoC`. The number of true arguments is the net flow `≡ b_v` (`count_hpol`).
   This costs `(p+1)^D` leaves, a constant number per vertex for bounded degree, as the task said.
3. **Summation (`sum_vertices`).** The vertex gates are added one by one with `FModPang.comb_core` (`MOD(f), MOD(g) ⊢ MOD(f + g)`, which `FModLib.mod_scale`/`mod_add`/`mod_perm`/`mod_split` provide). The sum of all vertex equations is the constant `−Σ_v b_v` (`sum_hpol`), whose gate is `MOD_{p, (Σb).val}()`. A cut with the axiom `MOD_{p,r}() ⊢` (`r ≢ 0`) gives the empty sequent.

New generic helpers: `dr_mem`, `dr_neg_mem`, `dr_clause_false` (a clause whose literals all negate antecedent atoms refutes them, `3|C| + 5` lines), and `eval_list` (evaluating a `MOD` gate over decided arguments, `|l|(m+9) + 2` lines).

## What it means

This is a positive control: the repaired pin `FRefutes p d` proves something that bounded-depth Frege cannot do in polynomial size.

- Tseitin mod `p` on bounded-degree expanders needs exponential size in bounded-depth Frege. This is Ben-Sasson's lower bound, and it is **not formalized here**.
- Tseitin mod `p` has polynomial-size depth-1 `FRefutes p` refutations. This is `tseitin_frefutes`, proved in Lean.

Together, these separate the repaired calculus from the legacy one. Before the repair, `FRefutesLegacy` refutations could be converted into MOD-free refutations with polynomial overhead (`FModElim.frefutes_elim_mod`). So if the legacy calculus could refute this family in polynomial size, bounded-depth Frege could too, which contradicts Ben-Sasson. **The repository has no formalized bounded-depth Frege lower bound**: `FModElim.BDFregeLB` is a `Prop` that nothing proves. So the legacy side of the separation is not a Lean theorem, and nothing about the legacy calculus was derived in Lean in this branch.

What the result does *not* say:

- It is an upper bound, the textbook one for Tseitin mod `p` (Count_p-type principles) in AC0[p]-Frege. It is not new mathematics, and it gives no lower bound and no progress on `r4_target`.
- For R4 itself, the consequence is that Tseitin mod `q` with `q = p` cannot witness `AC0pFregeLB p`. The candidate families stay those with `q ≠ p`, which is the standard expectation.

## Not done

- **No Lean separation.** No bounded-depth Frege lower bound exists in the repository, so `¬` (legacy calculus refutes `tcnf (cubFam m) p _` in polynomial size) is not derived. Only the conditional argument above is available.
- **No `n^c` form.** The polynomial bound is stated as the explicit `tsLines`. A clean `≤ C_p·(n+1)^3` corollary, or a Lean statement that this family fails the `AC0pFregeLB` quantifier pattern, was not written.
- **The bounds are not optimized.** The `(p+1)^D` case tree could be `p^D`, and the `O(|E|²)` per summation step comes from `mod_perm` over the full variable list.
- **Primes only.** The result is for prime `p`, because the Pang translation uses `ZMod p` as a field instance through `Pang.Poly`. Composite `p` was not attempted.
- **Not observed.** Remote CI is unobserved; nothing was pushed.

## Gate

`scripts/check_axioms.sh` passed on the branch after merging main at cccd117 (r4/bkz-retract). The build was green, and the accepted tree has no sorries outside the 19 quarantined Frontier sorries, all pre-existing. `CHECKED 2715 declarations with axiom dependencies`, all within `{propext, Classical.choice, Quot.sound}`. It was rerun after merging main at ad972f3 (docs only) and passed again with the same counts; main then moved to 723d2ca (docs only, merged; the Lean tree is identical to the one gated). 47 `FModTseitin.*` names were added to `scripts/accepted_declarations.txt`.

## Best next step

State the separation as a conditional Lean theorem. The hypothesis is the Ben-Sasson-type statement that every bounded-depth MOD-free refutation of `tcnf (cubFam m) p (tseitinCharge1 _ p)` has superpolynomial `fSize`. The conclusion is that no polynomial family of `FRefutesLegacy p d` refutations exists (through `FModElim.frefutes_elim_mod`), while `tseitin_cubFam_frefutes` gives one for `FRefutes p 1`. Add the `≤ C_p (n+1)^3` form of `tsLines` with it. Both are short. An unconditional version would need a formalized bounded-depth Frege lower bound, which is a much larger project.
