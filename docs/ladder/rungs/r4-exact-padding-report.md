# R4 exact-size padding (referee follow-up 6, completed)

Branch `r4/exact-padding`, file `theory/Theory/ProofComplexity/PadExact.lean`.
Date 2026-11-20.

## What was open

`ReviewPadding.lean` (`tseitin_dag_exp_all_scales`) gives, for every large `n`, a hard
instance `cubFam m` on `8m^2` vertices with `n/2 < 8m^2 ≤ n`. A hard instance on
exactly `n` vertices was left open. The response to the review
(`docs/reports/response-to-expert-review-2026-11-19.md`, item 6) says this needs an
expander-modification lemma.

## Result

For every `n ≥ 288` there is an explicit graph `padFam n : FinGraph n` on exactly `n`
vertices with maximum degree at most `4`. It is connected, and its inverse expansion is
`2 * mggF2CubK = 328`. For every `n ≥ padFloor p q`, the headline Tseitin bounds hold on
`padFam n` at size `n`. No parity condition is needed: the graph is not regular,
because it has leaves.

### Construction (pendant padding)

Let `m = padM n = ⌊√(n/8)⌋` and `N = 8m^2`, so `N ≤ n ≤ 2N` (`padM_spec`, for
`m ≥ 3`). The graph `padGraph G h` puts `G = cubFam m` on the vertices `0..N-1`
unchanged (`padEmb`). It then adds the pendant edges `{i, N+i}` for `i < n - N`
(`padPend N n`, the edges `e` with `e.2 = e.1 + N`). Each old vertex gets at most one
leaf, so its degree is at most 4. Each new vertex has degree 1.

### Expansion lemma (`padGraph_expansion`)

If `G` on `N` vertices has `HasExpansionInv G k` with `k ≥ 1`, and `N ≤ n ≤ 2N`, then
`HasExpansionInv (padGraph G h) (2k)`. Proof on paper:

- `S0` is the old part of `S` (`padOld`), and `B` is the set of pendant edges cut by
  `S`.
- `padGraph_card_le_old`: `|S| ≤ 2|S0| + |B|`. Every new vertex of `S` is either the
  leaf of a vertex in `S0` (at most `|S0|` of these) or the far end of a cut pendant
  edge.
- `padGraph_boundary`: `|∂_G S0| + |B| ≤ |∂_{G'} S|`. Old edges and pendant edges are
  disjoint, and an old edge is cut by `S` exactly when it is cut by `S0`.
- Case `2|S0| ≤ N`: use `|S0| ≤ k|∂S0|`.
- Case `2|S0| > N`: the old complement `T` has `2|T| < N`, and `∂T = ∂S0`. Apply the
  counting lemma to the complement of `S`; it has the same `B` and old part `T`. Since
  `2|S| ≤ n`, this gives `|S| ≤ |Sᶜ| ≤ 2|T| + |B|`.
- In both cases `|S| ≤ 2k|∂S0| + |B| ≤ 2k|∂_{G'}S|`.

Why this route: it keeps every old edge, so the old graph's expansion transfers with no
case analysis on how edges were modified. The Lean proof uses only images and filters,
and it is about 300 lines in total.

Two alternatives were not used:

- A 3-regular construction: subdivide two edges and join the two new vertices, which
  adds vertices in pairs and needs `n` even. It needs edge deletion, a matching of
  modified edges, and a path-crossing argument.
- Subdividing edges, which keeps maximum degree 3 but gives inverse expansion `4k`.

Both are longer in Lean, and both give a worse or equal constant.

### Degree bound and edge counts

- `padGraph_degree_le`: `degree ≤ Δ + 1`.
- `padGraph_connected`: connected, by lifting reachability and stepping across a
  pendant edge.
- `padFam_card`: `n ≤ 4|E|` and `2|E| ≤ 3n`. This uses the handshake bound
  `two_card_le_of_degree_le` and `padPend_card` (`N + |P| ≤ n`).

### Tseitin bounds at exact size

`tseitin_bool_degree` applies directly with `Δ = 4` and `k = 328`:

- `padFam_no_pcd`: there is no PC refutation of degree `d` whenever
  `2624((q-1)d + q^2 + 4q) + 2 ≤ n`.
- Tree-like and dag-like Res(lin) follow from the PC degree bound exactly as in the
  `*_idx` proofs, with degree `padDeg q n = ((n-2)/2624 - q(q+4))/(q-1)`. For dag-like
  Res(lin), `padW p q n = padDeg q n / (p-1)`.
- Pang's bound: `Pang.exp_of_degree` assumes `|V| ≤ 3nq`. That fails for the padded
  graph at the parameter where the degree bound is available. We call it with the
  parameter `nP = (n - 2624q)/2` and use a copy, `Pang.exp_of_degree4`, that assumes
  `|V| ≤ 4nq`. The slack in `D ≥ cDmin` (`8d^2 + 24d + 1400 ≥ 72d + 27`) absorbs the
  extra factor. The constant `cC` is unchanged. The result is `2^(nP/cC)`, which is at
  least `2^(n/(4 cC))`.

## Theorems (all in `SATurday.ProofComplexity` unless noted)

- `padFam_expander {n} (hn : 288 ≤ n) : (∀ v, degree (padFam n) v ≤ 4) ∧ (padFam n).IsConnected ∧ HasExpansionInv (padFam n) (2 * mggF2CubK)`
- `padGraph_expansion {N n k} {G : FinGraph N} (h : N ≤ n) (hn : n ≤ 2 * N) (hk : 1 ≤ k) (hG : HasExpansionInv G k) : HasExpansionInv (padGraph G h) (2 * k)`
- `tseitin_bool_degree_Fp_exact p hq hpq (hn : padFloor p q ≤ n) : (∀ v, degree (padFam n) v ≤ 4) ∧ (padFam n).IsConnected ∧ HasExpansionInv (padFam n) (2 * mggF2CubK) ∧ ∀ b, ¬ PCD (cnfAx (F := ZMod p) (tcnf (padFam n) q b)) (padDeg q n) 1`
- `reslin_tseitin_size_exact p hq hpq hn b w s : RLF.RLD (… tcnf (padFam n) q b …) w ∅ s → 2 ^ ((padDeg q n - (q + 3) - p) / (p - 1)) ≤ 2 * s`
- `reslin_tseitin_dag_size_exact p hq hpq hn : q + 5 ≤ padW p q n ∧ ∀ b 𝓛, RLF.RLDag … 𝓛 → ∅ ∈ 𝓛 → (W' * W' < 72 (q+3) |𝓛| (log2 (3|𝓛|) + 1)) ∧ W'^2 / (72 (q+3) (log2 (3 W'^2) + 1)) ≤ |𝓛|`, where `W' = padW p q n - (q + 3)`
- `tseitin_dag_exp_exact p hq hpq hn : (degree ≤ 4) ∧ connected ∧ HasExpansionInv (padFam n) 328 ∧ ∀ b (R : Pang.Refutation (tcnf (padFam n) q b) (tVars (padFam n) q) p), 2 ^ (n / (4 * Pang.cC p q)) ≤ R.S`
- `tseitin_dag_exp_exact_nonvacuous`: the same, plus the following for the explicit
  charge `tseitinCharge1 n q`: the total charge is nonzero, the CNF is unsatisfiable,
  and a `Pang.Refutation` exists.
- Helper lemmas: `padEmb`, `padPend`, `padGraph`, `padOld`, `padM`, `padFam`, `padF`,
  `padFloor`, `padDeg`, `padW`, `padFloor_spec`, `padM_spec`, `padM_le`,
  `padFam_card`, `padFam_edge`, `two_card_le_of_degree_le`, `padPend_card`,
  `TseitinPC.tcnf_clause_props_deg`, `TseitinPC.padFam_clause_props`,
  `TseitinPC.padFam_no_pcd`, `padDeg_arith`, `padP_arith`, `Pang.six_le_sq_add_nine`, `Pang.exp_of_degree4`, instance `finEdgeFintype`.

`padFloor p q = 8 (padF p q)^2` with
`padF p q = tseitinFloor p q + 2624 (q(q+4) + (q-1)(p-1)(q+5)) + 10496 q + 8`. It is
explicit and not optimized.

## Caveats

- **Leaves make the padding mild.** The graph is not regular. Each leaf's Tseitin
  constraint fixes its single edge variable, so the formula on `padFam n` is essentially
  the formula on `cubFam m` plus `n - 8m^2` unit-like constraints that move charge onto
  old vertices. The hardness is proved by the general theorem `tseitin_bool_degree`
  from the expansion of the padded graph, but its source is the `8m^2`-vertex core.
  This is the usual meaning of padding. A reader who wants min-degree-3 or 3-regular
  exact-size expanders should note that this is not that.
- The constants are worse than at the scales `8m^2`:
  - PC degree: `/2624` and `q(q+4)`, instead of `/1312` and `q(q+3)`;
  - Pang: `n/(4 cC)`, instead of `n/cC` at the scales `8m^2`, and instead of
    `n/(2 cC)` in the earlier every-scale version.
- Not done: exact-size versions of `C1.c1_tseitin_exp` and `c1_main`. `C1.exp_of_degree_R`
  has the same `|V| ≤ 3nq` hypothesis and would need the same 4/3 copy. Its slack was
  not checked.
- The 3-regular construction (even `n`) is not formalized.
- Padding in the R4 sense of item (3) in dossier Section 12 (a formula-size measure) is
  not addressed. Only the vertex count is exact.
