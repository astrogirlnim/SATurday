# R4 MOD-gate library and Pang embedding report (branch r4/frege-modlib, 2026-11-20)

Follows `r4-pin-repair-report.md` ("Best next step"). Dossier Section 17, item 7.

## Summary

1. `theory/Theory/ProofComplexity/FregeModLib.lean` (namespace `FModLib`): the MOD-gate arithmetic for the repaired `FStep`. Every lemma is a derivation in `FStep`, with explicit bounds on the number of lines, the depth, and `fSize`.
2. `theory/Theory/ProofComplexity/FregeModPang.lean` (namespace `FModPang`): `pang_to_frefutes`. A `Pang.Refutation Φ V p` (dag-like `Res(lin F_p)`, PangDag.lean) gives an `FRefutes p 1 Φ L`, with polynomial line count and size. The embedding asked for (into `FRefutes p 2`) is therefore done, at depth 1. Depth 1 implies depth 2 because `FDepthLe` is an upper bound.

There are no sorries. 183 declarations are registered (111 in the library, 72 in the embedding), and the gate passed (see "Gate" below).

## Bookkeeping: bounded relative derivations

`FModLib.DB p F b H n T` means the following. There is a list `L` of at most `n` sequents. Each sequent is an `FStep` inference from the hypotheses `H` and the earlier lines of `L`. Each line has at most `b.k` formulas, and each formula has depth at most `b.d` and size at most `b.w`. Every sequent of `T` is in `H ++ L`. `DR … S := DB … [S]`.

`FModLib.db_proof` converts `DB p F b [] n T` into an `FProof p F L` that contains every sequent of `T`, with:

- `L.length ≤ n`;
- `FDepthLe b.d L`;
- `fSize L ≤ n * (b.k * b.w)`.

The combinators are:

- `db_seq` / `db_trans`: sequential composition that shares lines (dag-like).
- `db_family`: one derivation per residue, combined.
- `dr_cut`: a cut of two weakened premises, 3 new lines.
- `dr_weak`, `dr_cuts`, `dr_orR_all`.

Sharing matters here. The step for `φ :: t` uses the statement for `t` at two residues (`r` and `r - 1`), so all `p` residues are derived together, level by level. A tree-like expansion would be exponential, and the earlier `FModRepair.d_mod_congr` is a tree-like `Der` of exactly this kind. The new `FModLib.mod_congr` is linear: in its "φ true" branch the residue changes and changes back, with no recursion.

## Step 1: the library (all at the depth of the `MOD` gates in the statement)

`m = |l|`, `m' = |l'|`, `p > 0`. Residues are arbitrary natural numbers read modulo `p`.

| Lean | sequent | lines at most |
|---|---|---|
| `mod_congr` | `MOD_r(l) ⊢ MOD_{r'}(l)`, `r ≡ r'` | `17 (m+1)` |
| `mod_add` | additivity `MOD_r(l), MOD_s(l') ⊢ MOD_u(l ++ l')`, `u ≡ r+s` | `p(19m+2) + 34m + 17m' + 40` |
| `mod_split` | subtraction `MOD_r(l ++ l'), MOD_s(l) ⊢ MOD_t(l')`, `s+t ≡ r` | same |
| `mod_perm` | permutation `MOD_r(l) ⊢ MOD_r(l')`, `l ~ l'` | `100 p (m+1)² + 34m + 40` |
| `mod_insert` | `MOD_r(l) ⊢ MOD_r(φ^p ++ l)` (insert `p` copies) | `p(19p+2) + 42p + 17m + 50` |
| `mod_delete` | `MOD_r(φ^p ++ l) ⊢ MOD_r(l)` (delete `p` copies) | same |
| `mod_scale` | scaling `MOD_r(l) ⊢ MOD_{c r}(l^c)` (`l^c` = `c` copies of `l`, `rpt c l`) | `2 + c(p(19m+2) + 17(c+2)(m+1) + 43)` |
| `mod_cases` | case split `⊢ MOD_0(l), …, MOD_{p-1}(l)` | `2 + m(10p+5)` |
| `mod_cases_or` | `⊢ OR_{r<p} MOD_r(l)` | `2 + m(10p+5) + 2p + 1` |

**Depth and size.** Every line contains only the arguments of the gates and `MOD` gates over sublists or permutations of the statement's argument lists. So the depth is that of the gates in the statement: `1 + max depth of the arguments`. The exception is `mod_cases_or`, which needs one extra `OR` level. Every formula is at most as large as the largest gate in the statement.

**Line width.** Lines have at most 5 formulas. The exception is `mod_cases`, which has at most `2p + 1`.

**`FProof` corollaries.** `*_fproof` (for example `mod_add_fproof`) states each lemma as `∃ L, FProof p F L ∧ S ∈ L ∧ L.length ≤ n ∧ FDepthLe d L ∧ fSize L ≤ n · k · w`. Here `d` and `w` are the depth and size of one named gate, and `k = 5` (or `2p + 3`). For example:

- `mod_add`: depth of `MOD(l ++ l')`, `fSize ≤ (lines) · 5 · size(MOD(l ++ l'))`.
- `mod_perm`: depth and size of `MOD(l)`.

## Step 2: `Pang.Refutation` into `FRefutes p 1`

**Translation.**

- `vs = V.sort`.
- A linear `h = c + Σ c_v x_v` is translated to `trF vs h = MOD_{p, (-c).val}(x_v repeated c_v.val times, v ∈ vs)`. This is a depth-1 formula with at most `p|V|` arguments.
- A line `L` is translated to `trS vs L = ⊢ trF h₁, …, trF h_m`.

**Rules.** Each rule is a bounded relative derivation from the translated premises.

| Pang rule | Lean | how |
|---|---|---|
| `init` | `sim_init`, `sim_lit` | clause axiom `⊢ OR(lits)`; `x ⊢ MOD_{p-1}(x^{p-1})` (`rep_true`); `¬x ⊢ MOD_0(x)`; OR-left, cut |
| `zero`, `bool` | `sim_zeroL`, `sim_bool` | `⊢ MOD_0()`; `⊢ MOD_0(x), MOD_1(x)` in 13 lines |
| `weak` | `sim_weak` | weakening |
| `falseConst` | `sim_false` | cut with the axiom `MOD_{p,-c}() ⊢` |
| `comb` | `sim_comb`, `comb_core` | `MOD(f), MOD(g) ⊢ MOD(af + cg)`: scale both, add, permute into `p` copies of a block `Q` followed by the canonical arguments, subtract `⊢ MOD_0(Q^p)` (`zero_rpt`, from `mod_cases` + `mod_scale`); two cuts |
| `mul` | `sim_mul` | `deg(fg) ≤ 1` forces `g` or `f` to be constant (`totalDegree_mul_of_isDomain`). `g = c` is `comb` with `(c, 0)`. A nonzero constant `f` is `falseConst`. `fg = 0` is `zero`. |

**Main theorem.** `FModPang.pang_to_frefutes (R : Pang.Refutation Φ V p) (W) (hW : every line has ≤ W equations) (hΦ : every clause of Φ has ≤ W literals)` gives:

```
∃ L, FRefutes p 1 Φ L ∧ L.length ≤ S · stepC p (2p²|V|) W ∧
  fSize L ≤ S · stepC p (2p²|V|) W · ((W + 2p + 6)(2p²|V| + 2W + p + 1))
```

The terms are:

- `stepC p N W = combC p N + W(4p + 8) + 20`;
- `combC p N = 2·scaleC + 2·addC + permC + zeroC + 15`, which is `O(p(N+1)² + p⁴(N+1))`.

So each Pang node costs `O(p⁵|V|² + p⁶|V| + pW)` lines. `p` is prime (`[Fact p.Prime]`), as in `Pang.Refutation`.

**Direction and what it means.** This is the standard simulation, not new mathematics: Res(lin F_p) lines are disjunctions of depth-1 `MOD_p` gates.

- It runs from Pang's system into `FRefutes`. So a lower bound for `FRefutes p 1` (and hence for the R4 pin at depth 1) would give a lower bound for `Pang.Refutation`, not the other way round.
- The proved Pang and `R_ρ^p` lower bounds (`C1.c1_main`, PangR) say nothing about `FRefutes`, and no lower bound for the pin follows.
- Its value is as a fidelity and non-vacuity check of the repaired pin. Anything Pang's system refutes in polynomial size, `FRefutes p 1` refutes in size polynomial in `S`, `|V|`, `W` (for fixed `p`).
- With the legacy calculus this was impossible (dossier item 5), so the repair did what it was meant to do.

## Not done

- **Hypothesis `hΦ` (clause width ≤ `W`).** It is an assumption of convenience: the clause formula `clauseFm C` appears in lines of the Frege proof. It costs nothing, because `W` can be taken as the maximum of the line widths and the CNF width.
- **No converse.** `FRefutes` into Pang is not attempted, and neither is any statement about higher depth.
- **No explicit polynomial-size corollary for a named family.** For example, Tseitin mod p in `FRefutes p 1` through Pang's upper bounds would need a Lean `Pang.Refutation` upper bound, which the repository does not have as far as checked.
- **The size bounds are not optimized.** The constants (19, 34, 100, …) come from the line counts of the constructions.
- **Not observed.** Remote CI is unobserved (nothing is pushed).
- **Not checked against a source.** No external source was checked for the textbook versions of these derivations.

## Gate

`scripts/check_axioms.sh` passed twice: on the branch before main moved (2614 declarations checked), and again after merging main at 318c3ba (r4/bkz-hyp): build green, accepted tree sorry free (17 quarantined Frontier sorries, all pre-existing), `CHECKED 2636 declarations with axiom dependencies`, all within `{propext, Classical.choice, Quot.sound}`. 183 names were added to `scripts/accepted_declarations.txt`.

## Best next step

Use the library to state and prove a positive control for the repaired pin: for example, polynomial-size `FRefutes p 1` refutations of a `Count_p`/Tseitin-mod-p family. The route is either through an explicit `Pang.Refutation` upper bound (Gaussian elimination) composed with `pang_to_frefutes`, or directly with `mod_add`/`mod_split`. This would show in Lean that the repaired target separates from bounded-depth Frege in the expected direction (`FModElim.ac0pFregeLB_bd` gives only `AC0pFregeLB p → BDFregeLB p`).
