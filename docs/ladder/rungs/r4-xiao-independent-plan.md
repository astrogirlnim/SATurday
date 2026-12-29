# R4: plan for an independent proof of the AC0[p]-Frege Tseitin bound (branch r4/xiao-indep, 2026-12-29)

Inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on Tseitin Formulas",
arXiv 2612.22450 v1 (14 Dec 2026). The paper is on arXiv under CC BY 4.0. His Lean repository has no
licence, so nothing in it may be reused. This plan is for a proof written from the paper and the
published literature only.

The planning session wrote no Lean and ran no build. Implementation started on 2026-12-29;
progress and the session count are in Section 10.

Target, unchanged and not edited by this work:

```
theorem ac0pFregeLB (p : ℕ) (hp : p.Prime) : AC0pFregeLB p
```

against the exact pin in `theory/Theory/ProofComplexity/AC0pFrege.lean` (`FStep` with its 18 rules,
`FRefutes`, `fSize`, `cnfSize`, `AC0pFregeLB`), with the three standard axioms only. We prove our
pin, not his theorem `ModTree.superpoly`, and we do not define his proof system at all.

## 0. Summary

- The paper's proof has three parts: (A) a size-degree theorem for operator evaluations
  (Section 3, Appendix A), (B) operators for Tseitin from a "stable potential" (Section 4),
  (C) existence of a stable potential from a Gaussian random matrix (Section 5, Appendix B).
- A and B are proved in full in the paper. I rechecked both by hand and adapted A to our sequent
  calculus directly (Section 3 below), so no simulation into his system is needed.
- C is where the paper is thin. The deterministic stability lemma (5.1) and the rounding lemma
  (5.2) are proved in full on paper. Two probabilistic inputs are only sketched: the spectral gap
  of a Gaussian Hermitian matrix (cited to Ramirez, Rider and Virag, with a 1.5 page sketch in
  Appendix B) and the delocalization of its top eigenvector (three sentences). I found no error in
  either sketch and I see how to fill both with known mathematics. No new mathematics in the
  research sense seems to be needed, but those two inputs have no complete written proof anywhere
  that we are allowed to read, and they are about a third of the work.
- Size: 13,000 to 20,000 lines of Lean, 25 to 40 prover sessions.
- Odds (Section 8): about 60% that the full theorem lands within that budget, about 80% that it
  lands at all by this route. If only the spectral gap fails, everything else stands as a theorem
  conditional on one classical statement of random matrix theory.

## 1. Clean-room record

What this session read:

- The paper: abstract page and the TeX source of v1 from arXiv (all of `main`, `formulas`, `rank`,
  `operators`, `potentials`, `gap`, `rules`, `verification`, `references`).
- Our own tree at commit 6bee96e, outside any Xiao file: `AC0pFrege.lean`, module headers of the
  Pang, Conneryd, Tseitin and bridge files, and names in our Mathlib pin.
- `r4-xiao-audit-report.md` Sections 2 and 3.
- `r4-xiao-port-plan.md` Sections 1 to 6, 12.3 and 12.4.

What it did not read: his repository (`/Volumes/SSK Drive/xiao-build/`, including `probeA/`), any
`Xiao*.lean` file, the Lean code of `r4/xiao-port`, and Sections 7 to 11, 12.1, 12.2, 12.5 and 12.6
of the port plan.

One exposure to record. Port plan Section 12.3 describes in one paragraph how his code proves
Lemma 5.2 (a finite set of rounding directions, sign vectors, finite averaging), and Section 2 of
that plan and Section 6 of the paper say that his code gets the spectral gap by Gaussian
integration by parts for resolvents. This plan uses neither. For Lemma 5.2 we follow the paper's
own continuous argument, and for the gap we follow Appendix B of the paper. If a later session
wants a different route for either, it must come from the published literature and be written
down in this file before any Lean is written.

Rules for the sessions that implement this plan:

1. Do not open his repository, the `Xiao*.lean` files, or the branches `r4/xiao-port` and
   `backup/xiao-port-replay`. Do not read port plan Sections 7 to 12.
2. Sources allowed: the paper, published literature, Mathlib, our own code outside the replay.
3. New files do not start with `Xiao` and do not reuse his names (`ModTree`, `RankApprox`,
   `PhaseCheck`, `SpectrumCheck`, `GUEWindow` and so on). Names proposed in Section 6.
4. The prover sessions that replayed his code have seen it. If the owner wants a strict clean room,
   the implementing sessions should start from this file and the paper, not from those sessions'
   notes.

## 2. The proof architecture, in our words

Fix a prime `p`. Take `q = 3` if `p = 2` and `q = 2` otherwise, so `q ≠ p` and `q` is prime.

The formulas. `G_b` has `b` paths of `b` vertices each (path `i` has vertices `(i,1), ..., (i,b)`)
and one cross edge between `(i,j)` and `(j,i)` for each `i < j`. It has `n = b^2` vertices, maximum
degree 3 and `m = 3b(b-1)/2` edges. The CNF is one-hot Tseitin mod `q` on `G_b` with total charge
1: variables `x_{e,a}` ("edge `e` carries flow `a`"), clauses of width at most 3. This is the same
kind of CNF as our `tcnf` (`TseitinBool.lean`), on a different graph.

Part A: operators instead of assignments. No Boolean assignment satisfies the clauses, so the
Razborov-Smolensky approximation cannot be evaluated at a point. Instead, give each variable a
linear operator `T_i` on a finite-dimensional space `V` over a field of characteristic `p`, with a
subspace `U` of at least half the dimension such that, on vectors of `U`, products of at most `D`
of the `T_i` depend only on the set of factors, and every clause-violation polynomial is zero.
Call this a local evaluation through degree `D`. On `U`, two polynomials of degree at most `D`
that agree on the Boolean cube act the same way. The theorem of Part A: a depth `d`, size `S`
refutation forces `D < 100 (p+1) ((p-1) ⌈4 ln(4S+4)⌉)^d`.

The proof of Part A has three steps.

1. One subspace for all errors. With `𝓜` the words of length at most `a`, pick a nonzero `W ≤ U`
   minimizing `r = dim(𝓜W) / dim W`, and put `Z = 𝓜W`. Testing `U` gives `r ≤ 2`. For any
   polynomial map `F` of degree at most `D - a`: `rank(F|Z) ≤ r · rank(F|W)` (apply minimality to
   the kernel of `F` on `W`). This is the minimum-growth idea of Petridis.
2. Rank reduction at a disjunction. For `g_1..g_s` Boolean on the cube, and `P` a candidate
   indicator of "all `g_i` are 0", measure the error by `R(P) = rank` of `u ↦ (P g_i u)_i` on `Z`.
   Some 0/1 combination `Q = Σ c_i g_i` gives `R(P (1 - Q^(p-1))) ≤ (1 - 1/(2r)) R(P)`. The
   coefficients are chosen one at a time in reverse order so that `Σ c_i G_i` keeps at least half
   of the dimension of the error space. After `t` rounds the error rank is at most `(3/4)^t dim Z`.
3. Common vector. With `t = ⌈4 ln(4S+4)⌉` the error ranks of all disjunctions of the proof add up
   to less than `dim W`, so one nonzero `ξ ∈ W` lies in every kernel. At `ξ` each approximant
   satisfies two facts: the complement of a disjunction kills every child, and anything that kills
   every child kills the disjunction. With these, every line of the proof has value 1 at `ξ`, and
   the empty line has value 0. Contradiction.

Part B: the operators. Let `K` be a field of characteristic `p` with an element `ω` of order `q`
(for odd `p`, `K = F_p` and `ω = -1`; for `p = 2`, `K = F_4`). `V` has a basis indexed by edge
labelings `c ∈ (Z/q)^E` modulo gradients. Suppose we have a function `s` from labelings to vertex
potentials modulo constants that is equivariant (`s(c + B^T g) = s(c) + [g]` for all `c`, `g`) and
such that for at least half of the labelings `c` ("good" ones), changing at most `L` entries of
`c` changes `s(c)` on at most `n/20` vertices, up to a constant. Define the shift
`X_e v_[c] = ω^(β · ν(s(c+e) - s(c))) v_[c+e]`, where `ν` takes the representative of smallest
support and `β` is the charge. Starting from a good class, words in the `X_e` that use at most `L`
distinct edges depend only on the sum of their letters (the exponents telescope, because two
representatives of support below `n/2` are equal). So such words commute, `X_e^q = 1`, and the
product around a vertex `v` is the scalar `ω^(β_v)`. The Fourier projections
`T_{e,a} = q^(-1) Σ_j ω^(-aj) X_e^j` are then a local evaluation through degree `L` on the span `U`
of the good classes. With `L = ⌊b^(1/100)⌋` and Part A this gives the bound.

Part C: a stable potential exists. Integrate the labeling along each path; this fixes the
potential up to one offset `r_i ∈ Z/q` per path. What is left of the labeling is an array
`h_ij ∈ Z/q` on pairs of paths, on which a change of offsets acts by `h_ij ↦ h_ij + r_i - r_j`.
Changing at most `L` edge labels changes `h` only in at most `L` rows and columns. So we need a
rule that reads offsets `r` off `h`, commutes with the offset action, and for most `h` survives
arbitrary changes to `L` rows and columns. The rule:

1. Fix a Hermitian matrix `Z` and let `A(h)_ij = Z_ij ζ^(h_ij)` for `i < j`, `A(h)_ii = Z_ii`,
   `A(h)_ji = conj A(h)_ij`, with `ζ = e^(2πi/q)`. The offset action `h_ij ↦ h_ij + r_i - r_j`
   is conjugation of `A(h)` by the diagonal unitary `D_r = diag(ζ^(r_i))`. The map `Z ↦ A(h)`
   itself, for a general `h`, is an entrywise twist and not a conjugation (it is a conjugation
   exactly when `h_ij = r_i - r_j`); see step 4 and the session 5 record in Section 10.
2. Take a unit vector `w` maximizing `min over |J| ≤ L of w_J̄^* A w_J̄` (the quadratic form after
   the adversary deletes `L` coordinates). If `A` has top eigenvalue at least 1, all eigenvalues
   at most 4 in absolute value, a gap `λ_1 - λ_2 ≥ γ` and a top eigenvector `v` with
   `‖v‖_∞^2 ≤ κ`, and `E_0 = 24 L κ < 1`, then every maximizer for every matrix that differs
   from `A` in at most `L` rows and columns is within `√E_0 + √(2 E_0 (1 + 1/γ))` of `v`, up to
   phase (Lemma 5.1, stated with a gap parameter; derivation in Section 5.2a). Nothing is asked
   of the changed matrix. With `κ = (log b)^2 / b`, `L ≤ b^(1/100)` and any `γ ≥ b^(-g)`,
   `g < 0.79`, this is at most `b^(-1/10)` for all large `b`. The paper's text has
   `γ = b^(-3/4)`; what C6 proves (`spectral_estimates`) is `γ = b^(-0.77)`, and that is the
   value this plan uses.
3. Fix the phase of `w` up to a `q`-th root of unity using a random linear functional of the vector
   `(|w_i| e^(i q arg w_i))_i`, which is blind to the offsets. Then round the phase of each
   coordinate, after an independent random rotation per coordinate, to the nearest `q`-th root of
   unity. This gives the offsets (Lemma 5.2).
4. For `Z` Gaussian (GUE), each fixed `h` gives a GUE matrix (the entries are independent and
   the law of each off-diagonal entry is invariant under rotation, so the entrywise twist
   preserves the law; this is not unitary invariance), which has the spectral properties
   in step 2 with high probability. Averaging, some fixed `Z` and some fixed rounding randomness
   work for most labelings at once. Equivariance holds for every labeling because all choices are
   made on one representative of each orbit and transported.

## 3. Part A against our pin, without his proof system (hand check, this session)

The paper proves Part A for a Frege-style system with lines that are formulas. Our pin is a
sequent calculus over `Fm` (`var`, `neg`, `and`, `or`, `mod r`). The replay simulated our rules in
his system. An independent proof should not do that. The argument applies to `FRefutes` directly:

- Approximants. `B(var i) = x_i` for a variable of the CNF and `0` otherwise;
  `B(neg φ) = 1 - B(φ)`; `B(mod r l) = 1 - (Σ B(l_i) - r)^(p-1)`;
  `B(or l) = 1 - Π_{k<t} (1 - Q_k^(p-1))` with `Q_k = Σ c_{k,i} B(l_i)`;
  `B(and l) = Π_{k<t} (1 - Q_k^(p-1))` with `Q_k = Σ c_{k,i} (1 - B(l_i))`; `B(or []) = 0`,
  `B(and []) = 1`.
- A sequent `Γ ⊢ Δ` gets one more approximated disjunction `B(Γ ⊢ Δ)` over the children
  `1 - B(γ)` for `γ ∈ Γ` and `B(δ)` for `δ ∈ Δ`. This costs one extra level: degree
  `a = ((p-1) t)^(d+1)`. The pin quantifies over every fixed `d`, so that is free.
- The disjunctions to control are the distinct `or` and `and` subformulas and the distinct
  nonempty sequents, at most `fSize L` in total after cutting the proof at its first empty sequent.
- The two facts at `ξ` for each disjunction `C` with children `b_i`: (K1) `(1 - B_C) b_i ≃ 0`;
  (K2) if `R b_i ≃ 0` for all `i` and `deg R + 2a ≤ D` then `R B_C ≃ 0`.

Claim: every line `S` of the proof has `B(S) ≃ 1`. Write `R = 1 - B(S)`; by (K1) `R` kills every
child of `S`. I checked each of the 18 rules:

| rule of `FStep` | why `R ≃ 0` |
|---|---|
| clause `⊢ clauseFm C` | `1 - B(or)` kills each literal, so it equals itself times the violation polynomial of `C`, which is 0 on `U`; hence `B(or) ≃ 1`, and `R` kills `B(or)` |
| `φ ⊢ φ` | `R = R (1 - B_φ) + R B_φ ≃ 0` |
| `⊢ and []`, `or [] ⊢` | the child is the constant 1 |
| the six `MOD` axioms | at most three children `c_1, c_2, c_3`; `R ≃ R Π (1 - c_i)` and `Π (1 - c_i)` vanishes on the Boolean cube (the `MOD` polynomials are exact and all `B` are Boolean on the cube), so it is 0 on `U` |
| weakening / subset | `R` kills all children of the premise `T`, so `R B_T ≃ 0` by (K2), and `B_T ≃ 1` |
| cut on `φ` | `R (1 - B_φ)` kills every child of the first premise (`B_φ (1 - B_φ)` vanishes on the cube), so `R (1 - B_φ) ≃ 0`; likewise `R B_φ ≃ 0` |
| `neg` left, `neg` right | premise and conclusion have the same list of child polynomials |
| `and` left, `or` right | (K1) for the inner gate gives `R` kills the premise's extra child; then as weakening |
| `and` right, `or` left | for each member `φ`, `R` times the child of `φ` is `≃ 0` by the premise for `φ` (as in cut); (K2) for the inner gate, then `R = R B + R (1 - B) ≃ 0` |

Every multiplier has degree at most `4a`, well inside `D ≥ 100 (p+1) a`. The `MOD` axioms are
easier here than in the paper's Appendix A, because our axioms are sequents of at most three
formulas and need no nested connectives. This check is a hand check, not a formal one.

We have a precedent in our own tree for this shape of proof: `ConnerydSim.lean` and
`ConnerydMain.lean` do two layers of the same approximation for `FRefutes p 1`, rule by rule, with
a common multiplier. The polynomial side there lives in a quotient of the polynomial ring; here it
lives in operators on a vector space, so the algebra layer is new, but the rule analysis and the
bookkeeping of sequents can follow our own earlier code.

## 4. Steps, paper support, and estimates

"Paper" says what the paper gives: complete (a proof we can follow line by line), sketch
(the idea and the main computation, with steps missing), or nothing. "Checked" is my own hand check
in this session. A session is one working session of the prover on this drive.

| step | content | paper | checked | lines | sessions |
|---|---|---|---|---|---|
| A1 | words and multilinear polynomials acting on `V`; "agree on the cube implies equal on `U`" | complete (Def. 3.1 and the paragraph after it) | yes | 600 to 900 | 1 |
| A2 | minimum-growth subspace, rank comparison (Lemma 3.3) | complete | yes | 300 to 500 | 1 |
| A3 | rank reduction (Lemma 3.4), iteration, common vector | complete | yes, including the reverse-order choice of coefficients | 600 to 900 | 1 to 2 |
| A4 | approximants of `Fm` and of sequents, degree bound, facts (K1), (K2) | complete for his syntax; ours in Section 3 | yes | 700 to 1,000 | 1 to 2 |
| A5 | the 18 rules at the common vector, the size-degree theorem for `FRefutes` | complete for his rules (Appendix A); ours in Section 3 | yes, table above | 800 to 1,200 | 1 to 2 |
| B1 | graph `G_b`, the CNF as a `tcnf`, variable numbering, `cnfSize` bound, unsatisfiable | complete | yes | 400 to 700 | 1 |
| B2 | potentials modulo constants, smallest-support representative, shifts `X_e`, telescoping (4.4) | complete | yes | 700 to 1,000 | 1 to 2 |
| B3 | star relation, Fourier projections, Boolean laws, clauses vanish, `dim U ≥ dim V / 2` (Lemma 4.2) | complete | yes | 800 to 1,300 | 1 to 2 |
| C1 | path integration, the array `h`, offset action, "at most `L` rows and columns change", orbit representatives, equivariance of `s`, support count (proof of Lemma 4.1 from 5.2) | complete | yes | 900 to 1,400 | 2 |
| C2 | Lemma 5.1: stability of the max-min vector | complete | yes, every inequality | 700 to 1,100 | 1 to 2 |
| C3 | Lemma 5.2: phase fixing and rounding, union bound over perturbations | complete as mathematics, asymptotic (`o(1)`, "large `b`") | yes | 1,800 to 2,800 | 3 to 4 |
| C4 | Gaussian Hermitian model, invariance under unitary conjugation, `A(h)` has the same law for each `h` | one sentence each | standard | 700 to 1,100 | 1 to 2 |
| C5 | delocalization of the top eigenvector (5.3) | sketch: three sentences, through the Haar law of the eigenvector | the sketch is right; my substitute below | 800 to 1,400 | 2 |
| C6 | spectral estimates (5.2): `λ_1 ≥ 1`, `‖A‖ ≤ 4`, gap | in the text: a citation (RRV Theorem 1.1, Prop. 3.5), not usable for us; Appendix B: sketch | main computations yes; details below | 3,700 to 6,200 | 6 to 9 |
| C7 | choice of `Z` and of the rounding randomness by averaging; Lemma 4.1 | complete | yes | 400 to 700 | 1 |
| D | parameters, the family for all `n`, `AC0pFregeLB p` | complete (one paragraph) | yes | 300 to 500 | 1 |

Totals: Part A 3,000 to 4,500 lines; Part B 1,900 to 3,000; Part C 9,000 to 14,700; assembly 300
to 500. Sum about 14,000 to 22,700 at face value; with reuse of our `tcnf`, Pang multilinear and
Conneryd sequent code I expect 13,000 to 20,000 lines and 25 to 40 sessions. The replay was about
9,000 lines with his code as a guide; without a guide, expect more lines and slower sessions.

Order: C6 first (it decides feasibility), then C5 and C4, then C2 and C3, then A, B, C1, C7, D.
Parts A and B are low risk and should not be written before C6 is known to go through. Only one
Lean build runs at a time on this drive.

## 5. The two special checks, and the other thin places

### 5.1 Lemma 5.2 (rounding): the paper's proof is complete

The audit found that his code proves this lemma by a different construction than the paper. For
us only the paper matters, and its proof stands on its own. I checked:

- `J_q(z) = |z| e^(i q arg z)` is `(1 + 2q)`-Lipschitz and invariant under multiplication by `ζ`.
  For a unit vector `w`, `H(w) = Σ α_i J_q(w_i)` with independent standard complex Gaussians `α_i`
  is a standard complex Gaussian; `H(D_r w) = H(w)`; `H(e^(iθ) w) = e^(iqθ) H(w)`.
- For each of the at most `(1 + qm)^L` perturbations, the aligned maximizer `w` has
  `‖w - v‖ ≤ b^(-1/10)` by Lemma 5.1, so `H(w) - H(v)` is Gaussian with variance at most
  `(1+2q)^2 b^(-1/5)` and exceeds `b^(-1/20)` with probability at most `exp(-b^(1/10) / (1+2q)^2)`.
  The union bound holds since `L log b` is far below `b^(1/10)`. Also `|H(v)| ≥ b^(-1/100)` with
  probability at least `1 - b^(-1/50)`.
- So the rotated vectors satisfy `‖ŵ - v̂‖ = O(b^(-1/25))`, at most `O(b^(1 - 1/25))` coordinates
  move by more than `b^(-1/2 - 1/50)`, and away from the small coordinates of `v` and the
  coordinates near a rounding boundary (few, by Markov, thanks to the independent rotations `θ_i`)
  the labels agree. The count is uniform over perturbations because the boundary test is applied
  to `v` only.
- Equivariance does not depend on any of this: labels are chosen on one representative per orbit
  and transported, and the stabilizer of an orbit is the constant offsets.

What is missing is only explicitness: every `o(1)` must become an inequality for `b ≥ b_0`. That is
work, not risk. We only need half of the labelings to be good, so every failure probability may be
a constant such as `1/20`, which is simpler than the paper's `1 - o(1)`.

Choices of ours that make the Lean easier and stay on the paper's route: write `J_q(z)` as
`z^q / |z|^(q-1)` (no `arg`); define rounding as the `a` maximizing `Re(ζ^(-a) e^(iθ) z)` with a
fixed tie rule, and measure the margin as the gap between the best and second best value.

### 5.2 Appendix B (spectral gap): a sketch, plausible, the main risk

The body of the paper gets the gap `b^(-3/4)` from the convergence of the top two GUE eigenvalues
to the Airy point process (Ramirez, Rider and Virag). Formalizing that theorem is out of reach.
Appendix B gives a direct argument for the weaker gap `b^(-0.77)`, which is enough for Lemma 5.1
(the paper says so in one sentence; the derivation is in Section 5.2a below).
His code does not follow Appendix B, so nobody has machine checked this argument. Its steps:

1. Tridiagonal form. The eigenvalues of the Gaussian matrix are those of a random tridiagonal
   matrix with `N(0, 1/b)` on the diagonal and `sqrt(Y_j / b)` next to it, `Y_j` a sum of `j`
   independent mean-one exponentials (Dumitriu and Edelman 2002, after Trotter). With
   `P(|sqrt(Y_j) - sqrt(j)| > t) ≤ 2 e^(-t^2)` this is within `η = b^(-0.48)` in norm of the
   deterministic matrix `J` with entries `sqrt(j/b)`, so all eigenvalues are within `η` of those
   of `J`. Sketch. I checked the Chernoff exponent and the row-sum bound. We need only the
   marginal law of each entry (a union bound), not their independence, which shortens the
   induction: after one Householder step the remaining block is again Gaussian by invariance.
2. `‖J‖ ≤ 2` (row sums) and `λ_1(J) > 3/2` (a block test vector). This also gives `λ_1 ≥ 1`,
   `‖A‖ ≤ 4` and `E λ_1 ≤ 2 + O(η)`. Complete enough.
3. The characteristic polynomials of `J` are rescaled Hermite polynomials: `p_j' = j p_{j-1}`,
   `p_b'' - b z p_b' + b^2 p_b = 0`, so `m = p_b' / (b p_b)` satisfies `m^2 - z m + 1 = -m'/b` and
   `0 ≤ -m' ≤ m / (z - 2)`. At `z = 2 + 2η` this gives `m ≥ 1 - O(sqrt η)` and then
   `Σ_{i ≥ 3} 1 / (λ_1 - λ_i) ≥ b - O(b^0.76)`. I rechecked the algebra; it is right. Mathlib has
   the Hermite polynomials.
4. `E Σ_{i ≥ 2} 1 / (λ_1 - λ_i) ≤ (b/2) E λ_1`, from the second derivative of the convex function
   `λ_1(A)`, Gaussian integration by parts in each coordinate, and Euler's identity for a
   homogeneous function. Sketch. The identity `Σ_a |v_i^* H_a v_1|^2 = 1` is right. The paper
   handles the lack of integrability by second differences and Fatou's lemma. This is the least
   detailed step.
5. Subtract: `E 1 / (λ_1 - λ_2) = O(b^0.76)`, then Markov.

Why the cancellation in 5 cannot be avoided: step 4 alone gives a gap of order `1/b`, and Lemma 5.1
needs the gap to be well above `L ‖v‖_∞^2`, which is about `L (log b)^2 / b`. So the bulk sum in step 3 must be
known to relative precision better than `1 / (L log b)`.

How I would fill step 4 without derivatives of eigenvalues (my sketch, not in the paper, not
checked beyond the leading terms): for a Hermitian direction `H` and the test vector
`v_1 + t Σ_{i≥2} c_i v_i`, `c_i = v_i^* H v_1 / (λ_1 - λ_i)`, the Rayleigh quotient gives
`λ_1(A + tH) + λ_1(A - tH) - 2 λ_1(A) ≥ 2 t^2 Σ_{i≥2} |v_i^* H v_1|^2 / (λ_1 - λ_i) - C(A) t^3`.
The expectation of the left side is exact by the one-dimensional Gaussian shift formula, and its
limit after dividing by `t^2` is `E[λ_1 (b^2 x_a^2 - b)]`. Fatou and a sum over `a` finish, with
`Σ_a` of the right side equal to `b E λ_1` by homogeneity (a scaling argument).

Risks in Appendix B, plainly:

- It is a sketch of about 100 lines of TeX for what will be 4,000 to 6,000 lines of Lean. Steps 1
  and 4 each hide a real piece of measure theory.
- The exponents are tight in one place: the upper and lower estimates must agree to `O(b^0.76)`.
  I checked that `η = b^(-0.48)` gives `b sqrt(η) = b^0.76`, `1/η = b^0.48` and `b η = b^0.52`.
- Mathlib (our pin) has the standard Gaussian on a Euclidean space with invariance under linear
  isometries, the real Gaussian, Hermite polynomials and the Rayleigh quotient. It does not have
  Courant-Fischer or Weyl's eigenvalue inequalities, the Gamma tail bound, or any random matrix
  theory. All of that is ours to write.
- A fallback route for step 3 and for `λ_1 ≤ 2 + η` is the textbook resolvent method for the
  semicircle law (Pastur and Shcherbina, or Anderson, Guionnet and Zeitouni). The paper says his
  code uses integration by parts for resolvents, so if we ever take this route it must be written
  from a textbook, in this file, first.

### 5.2a Does the gap `b^(-0.77)` suffice for Lemma 5.1? Yes (session 5 check)

Checked against the proof of Lemma 5.1 in the paper (Section 5.3, "Stability under changes of
rows and columns") and the last sentence of Appendix B. The proof never uses the number `3/4`
except in its last line, so we state the lemma with a gap parameter.

Hypotheses on `A` (Hermitian, `b × b`), all supplied by C6 and C5:
(H1) `λ_1 ≥ 1`; (H2) `|λ_k| ≤ 4` for all `k`, used as `λ_1 ≤ 4` and `|u^* A u| ≤ 4 ‖u‖^2`
(Lean: `abs_bil_le_of_abs_lam`); (H3) `λ_1 - λ_2 ≥ γ > 0`; (H4) a unit top eigenvector `v` with
`|v_i|^2 ≤ κ` for all `i`. Let `A'` agree with `A` off the rows and columns in `I`, `|I| ≤ L`,
and put `E_0 = 24 L κ`. Assume `E_0 < 1`.

1. The loss bound (the fine one). For `K` with `|K| ≤ 2L` write `v = v_K̄ + v_K`. Because `v` is
   an eigenvector, `A v = λ_1 v`, the cross term is exact:
   `v_K̄^* A v_K̄ = λ_1 - 2 λ_1 ‖v_K‖^2 + v_K^* A v_K ≥ λ_1 - (2·4 + 4) ‖v_K‖^2 ≥ λ_1 - 12·2Lκ
   = λ_1 - E_0`. The loss is of order `‖v_K‖^2`, not `‖v_K‖`.
2. The test vector is `u = v_Ī / ‖v_Ī‖` (the top eigenvector with the changed coordinates
   deleted). For any `J`, `|J| ≤ L`, the vector `u_J̄` is supported off `I`, where `A'` and `A`
   have the same form, so `u_J̄^* A' u_J̄ = v_K̄^* A v_K̄ / ‖v_Ī‖^2` with `K = I ∪ J`. By 1 the
   numerator is at least `λ_1 - E_0 > 0`, and `‖v_Ī‖ ≤ 1`, so the max-min value of `A'` is at
   least `λ_1 - E_0`.
3. Let `w` be a maximizer for `A'` and `x = w_Ī`. Taking `J = I` in the minimum, and using that
   `x` is supported off `I`: `λ_1 - E_0 ≤ x^* A' x = x^* A x ≤ λ_1 |v^* x|^2
   + λ_2 (‖x‖^2 - |v^* x|^2)` (Lean: `exists_top_coord`). With `‖x‖^2 = 1 - ‖w_I‖^2` this reads
   `λ_1 ‖w_I‖^2 + (λ_1 - λ_2)(‖x‖^2 - |v^* x|^2) ≤ E_0`. Both terms are nonnegative, so by (H1)
   `‖w_I‖^2 ≤ E_0` and by (H3) `‖x‖^2 - |v^* x|^2 ≤ E_0 / γ`. Adding,
   `1 - |v^* x|^2 ≤ E_0 (1 + 1/γ)`.
4. Choose the phase of `w` so that `v^* x ≥ 0`. Then `‖x - v‖^2 = ‖x‖^2 + 1 - 2 v^* x
   ≤ 2 (1 - |v^* x|) ≤ 2 (1 - |v^* x|^2)`, and
   **`‖w - v‖ ≤ ‖w_I‖ + ‖x - v‖ ≤ √E_0 + √(2 E_0 (1 + 1/γ))`.**
   For `γ ≤ 1` this gives `‖w - v‖^2 ≤ 10 E_0 / γ`.

Numbers. With `κ = (log b)^2 / b` (C5) and `L ≤ b^(0.01)`: `E_0 ≤ 24 b^(-0.99) (log b)^2`.
With `γ = b^(-g)`: `‖w - v‖^2 ≤ 240 b^(g - 0.99) (log b)^2`. The target is `b^(-1/5)`, so the
condition is **`240 (log b)^2 ≤ b^(0.79 - g)`**.

- `g = 0.77` (C6, `spectral_estimates`): `‖w - v‖^2 ≤ 240 b^(-0.22) (log b)^2`, the paper's
  `O(b^(-0.22) (log b)^2)`. The condition is `240 (log b)^2 ≤ b^(0.02)`. It holds for all large
  `b` and only for large `b`: with the natural logarithm it needs about `log b ≥ 970`. So
  **0.77 suffices**, asymptotically, which is all the pin asks (`∃ N, ∀ n ≥ N`), and the
  threshold joins the other astronomically large thresholds of C6 and C3.
- `g = 3/4` (the paper's text): the condition is `240 (log b)^2 ≤ b^(0.04)`, about
  `log b ≥ 450`. Also asymptotic only. The paper's exponent buys nothing we need.
- Any `g < 0.79` works; `g ≥ 0.79` does not, for this `L` and this target distance.

What does not work: a crude loss bound. If step 1 is replaced by Cauchy-Schwarz on the cross
term, `|v^* A v - v_K̄^* A v_K̄| ≤ 2 ‖A‖ ‖v_K‖ + ...`, the loss is of order
`√(L κ) = b^(-0.495) log b` and `E_0 / γ` grows like `b^(0.275)`; that fails for `0.77` and for
`3/4` alike. So C2 must be proved with the test vector of step 2 and the exact cross term of
step 1. A reviewer's rough estimate (loss about `L (log b)^2 / b`, distance about
`b^(-0.11) log b`) agrees with the fine bound.

What C2 must therefore be stated as: Lemma 5.1 with the parameters `L`, `κ`, `γ` and the
conclusion in bold above, under (H1) to (H4) and `24 L κ < 1`, with no exponents in it. The
exponents enter once, in the assembly (C7 or D), through the single inequality
`√E_0 + √(2 E_0 (1 + 1/γ)) ≤ b^(-1/10)` for `b ≥ b_0`. Lemma 5.2 uses only the conclusion
`‖w - v‖ ≤ b^(-1/10)`.

Could C6 give a better exponent if it were needed? The method bounds `P(gap ≤ γ)` by
`γ · O(b √η + 1/η + b η)`, and `η` must stay above the size `b^(-1/2)` of the fluctuations of
the tridiagonal entries, so the bracket cannot go below about `b^(3/4)`: gaps `b^(-g)` for any
`g > 3/4` should be within reach by taking `η` closer to `b^(-1/2)` (a change of the exponents
in `GaussHermGapLimit.lean`; estimated, not carried out), and `g ≤ 3/4` is not. It is not needed.

### 5.3 Delocalization (5.3): a sketch, with a simpler substitute

The paper says: the law of the top eigenspace is unitarily invariant, so the moduli of the
coordinates of `v` are those of a normalized Gaussian vector. Turning that into Lean needs the
uniqueness of the invariant measure on the sphere. A shorter way to the two bounds we need (my
argument, hand checked): let `g` be an independent standard complex Gaussian vector and `U(g)` a
unitary whose `k`-th row is `g^* / ‖g‖` (a Householder reflection). `U(g) A U(g)^*` is again GUE,
and its top eigenvector has `k`-th coordinate `⟨g, v⟩ / ‖g‖`. For a fixed unit `v`, `⟨g, v⟩` is a
standard complex Gaussian. Hence
`P(|v_k|^2 < τ/b) ≤ 2τ + P(‖g‖^2 > 2b)` and `P(|v_k|^2 > s/b) ≤ e^(-s/2) + P(‖g‖^2 < b/2)`,
which give both parts of (5.3) by Markov and a union bound. The hidden cost is measurability of
events about "the top eigenvector"; define them through the gap event and the quadratic form.

### 5.4 Other places where the paper is short

- "Any two polynomials of degree at most `D` that agree on the cube give the same operator on `U`":
  one paragraph. Correct; our Pang files already have multilinear reduction (`ml`, `polyOf`).
- "Compactness gives a maximum" in (5.4): fine, Mathlib has it.
- "Fix one `Z` such that a fraction `1 - o(1)` of labelings are good": Fubini; needs the events to
  be measurable in `Z`.
- The count of perturbations and all "for large `b`" thresholds: explicit constants are ours.

### 5.5 Alternatives I considered and rejected

- A weaker gap. The trivial bound from step 4 alone (`gap ≥ c/b`) is not enough, see 5.2.
- A non-Gaussian matrix with an easy gap. The offset symmetry forbids any planted direction, and a
  matrix with a few dominant rows has a localized top vector, which the adversary can destroy.
- A combinatorial rule (most consistent offsets). Its stability is a spin glass question.
- A smaller `L`. The pin needs `L` above every fixed power of `log b`, so the precision needed in
  5.2 does not relax in any useful way.

## 6. Credit wording and file layout

File header for every new Lean file of this work:

```
/-!
# <title>

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file follows <Section/Lemma> of that
paper. The Lean development here was written from the paper and the published literature. It does
not use, and is not derived from, the Lean code that accompanies the paper.
<where our argument differs from the paper>
-/
```

For docs and the README line of the result:

> Proof strategy inspired by M. Xiao, arXiv:2612.22450. Xiao announced the theorem and formalized
> it in Lean 4 for his own proof system. Our formalization is independent of his code: it proves
> our own statement `AC0pFregeLB p` for the sequent calculus pinned in `AC0pFrege.lean`, written
> from the paper. The mathematical ideas (operator evaluations, the minimum-growth subspace,
> stable potentials from a Gaussian matrix) are his. Any errors in our formalization are ours.

Also cite where used: Petridis (minimum growth), Pang arXiv 2610.00837 and Bellantoni, Pitassi and
Urquhart (rank measure and approximation), Dumitriu and Edelman (tridiagonal model), Singer
(synchronization). Where we depart from the paper (sequent calculus in Section 3, delocalization in
5.3, second differences in 5.2) the header says so, so that credit and blame are both placed
correctly. Priority for the theorem is his in every public statement; we claim only an independent
formalization of our statement.

Proposed names (none starts with `Xiao`, none reuses his module names): `OpEval*.lean` for Part A
(namespace `OpEval`), `OpTseitin*.lean` for Part B, `StableLine*.lean` for C1 to C3 and C7,
`GaussHerm*.lean` for C4 to C6, final theorem `OpEval.ac0pFregeLB`.

## 7. What to do with the replayed files

State found on 2026-12-29: local `main` is at 6bee96e again. The replay (37 files
`theory/Theory/ProofComplexity/Xiao*.lean`, about 9,000 lines, plus edits to `Theory.lean`,
`scripts/accepted_declarations.txt`, `r4-frontier.md` and the port plan) is on the branches
`r4/xiao-port` and `backup/xiao-port-replay` only. Nothing was ever pushed.

Recommendation:

1. Keep the replay out of `main` and out of anything that is pushed or published. Since it was
   never pushed, leaving `main` at 6bee96e is enough; no history needs rewriting.
2. Keep `backup/xiao-port-replay` as a local, private branch until the independent proof is merged
   or the owner has written permission or a licence from Xiao. It is evidence for us that the
   theorem holds; it is not something we may distribute. Do not import it, do not copy from it,
   and do not show it to the sessions that write the independent proof.
3. When the independent version is on `main` and has passed the gate, delete both replay branches
   and the worktree `SATurday-wt/xiao-port`, and remove the external build
   `/Volumes/SSK Drive/xiao-build/` unless the owner wants it for the audit record.
4. Keep `r4-xiao-audit-report.md`: it is our own analysis and quotes his statement only as far as
   needed to describe it. Keep the port plan off `main`, or cut it to Sections 1 to 6: its later
   sections describe his code module by module.
5. Independently of all this, ask Xiao for a licence. With one, the replay becomes a legitimate
   cross-check and the question disappears.

## 8. Odds

| question | odds | why |
|---|---|---|
| Parts A and B land (size-degree theorem for `FRefutes`, operators from a stable potential) | 90% | complete proofs, rechecked, close to code we already have |
| C1, C2, C3, C7 land | 85% | complete proofs; long but elementary; complex phases are fiddly in Lean |
| C4, C5 land | 80% | standard, Mathlib has the Gaussian base; measurability is the cost |
| Appendix B is correct as mathematics | 90% | I found no error; the statement is far weaker than the known truth (`b^(-2/3)`) |
| C6 lands within 9 sessions | 60% | a sketch, two real pieces of measure theory, no Mathlib support for spectra of random matrices |
| the whole theorem within 25 to 40 sessions | about 60% | product of the above, with some correlation |
| the whole theorem at all by this route | about 80% | the theorem is machine checked in his system, so the target is true; the risk is effort, not truth |

If C6 alone fails, the rest gives a theorem with one hypothesis: for all large `b`, a `b` by `b`
GUE matrix has `λ_1 ≥ 1`, `‖A‖ ≤ 4` and `λ_1 - λ_2 ≥ b^(-0.77)` with probability at least `0.99`.
That is a classical fact, but as a hypothesis it does not close `r4_target`, and it must be
reported that way.

Stop rule: C6 goes first. If after 6 sessions step 1 (tridiagonal marginals) or step 4 (the
second-difference inequality) of 5.2 is not proved, stop and report to the owner before writing
Parts A and B.

## 9. Not done in this session

- No Lean, no build. All checks above are by hand.
- The fill-ins of Sections 5.2 (step 4) and 5.3 are my sketches and were checked only to leading
  order.
- I did not look for a published full proof of a polynomial lower bound on the top GUE gap that is
  shorter than Appendix B. A literature scan for one is cheap and should precede C6.
- Explicit constants and the threshold `b_0` were not worked out.

## 10. Progress log

Session count for C6 (stop rule: 6): **5 of 6 used** (session 5 was a cleanup session after an
independent review: no new mathematics in C6, see its record at the end). After session 2 both items named in the stop
rule are proved: the tridiagonal marginals with their tail bounds (step 1) and the
second-difference inequality (step 4). After session 3 all of step 1 is proved, assembled into one
statement (`gaussHerm_lam_near`). After session 4 steps 2, 3 and 5 are proved as well, and the
five steps are assembled into one statement (`spectral_estimates`): all of Appendix B is machine
checked, with no open statement. What is still to be done around C6 (interface, review) is listed
at the end of the session 4 record.

### C6 session 1 (2026-12-29): step 1 of 5.2, the tridiagonal marginals

Clean-room record for this session. Read: this plan; the TeX source of v1 of the paper from arXiv
(`gap.tex` in full, a `grep` of `potentials.tex` for the normalization of the matrix); Mathlib at
our pin (the Gaussian, characteristic function, `PiLp`, unitary group and trace files);
`docs/ladder/judiciary.md` and the gate scripts. Not read or opened: his repository, any
`Xiao*.lean` file, the branches `r4/xiao-port` and `backup/xiao-port-replay`, the worktree
`SATurday-wt/xiao-port`, and the port plan (no section of it). No literature beyond the paper was
needed; the Householder reflection is textbook material and is credited in the file header.

Lean written (four files, about 1,060 lines, no `sorry`, no new pin, no lock change):

| file | content |
|---|---|
| `GaussHermStd.lean` | three facts about Mathlib's `stdGaussian`: image under a coisometry (`stdGaussian_map_of_rightInverse`), orthogonal splitting into an independent sum (`stdGaussian_map_add`), and the Householder principle `stdGaussian_map_randomIsometry` (an isometry of a block, chosen measurably from data that does not see the block, keeps the block standard Gaussian) |
| `GaussHermModel.lean` | the model: `Gin n` is `ℂ^(n×n)` with the Frobenius norm as a real inner product space, `hermOf v x = (√v/2)(X + Xᴴ)`, `gaussHerm n v` its law under the standard Gaussian; almost surely Hermitian; unitary conjugation is an isometry of `Gin n` (`conjL`), hence `gaussHerm_map_conj` (unitary invariance) |
| `GaussHermTridiag.lean` | one step: `gaussHerm_map_stepMat` (after conjugating the lower right block by a unitary chosen from the first column, the block has law `gaussHerm n v` again); `gaussHerm_map_corner` (corner entry is `N(0, v)`); `gaussHerm_map_l2_colTail` (norm of the first column is `√(v/2) ‖g‖`, `g` standard Gaussian in `ℂ^n`); the entries `tdDiag`, `tdOff` of the tridiagonal form by recursion, and their marginal laws `map_tdDiag`, `map_tdOff` |
| `GaussHermHouseholder.lean` | the complex Householder matrix `hhMat`, unitary, entries measurable in the vector (`householder : UChoice n`), and `hhMat_mulVec`: it maps `c` to `‖c‖ e₀` |

Choices that differ from the paper, all recorded in the file headers:

- The model is the Hermitian part of a matrix of independent complex Gaussians, not independent
  entries on and above the diagonal. The law is the same, and unitary invariance becomes one line
  from Mathlib's `stdGaussian_map`. That the entries have the paper's description (independent
  `N(0, v)` on the diagonal and complex Gaussians above it) is not proved and is not needed for C6;
  C4 needs only invariance under entrywise phases, which is again an isometry of `Gin n`.
- Only the marginal law of each tridiagonal entry is proved, as planned in 5.2 step 1. No
  independence between steps is used.
- The laws hold for every measurable choice of unitary at each step (`UChoice`); Householder is
  one instance.
- Mathlib has no measurable structure on `Matrix`; we use the product one as a scoped instance in
  the namespace `GaussHerm`.

What is left of step 1 (none of it is measure theory of the kind that was the risk):

1. Tails: `P(|N(0, v)| > s)` (Mathlib has the Gaussian moment generating function) and
   `P(|‖g‖/√2 - √m| > t) ≤ 2 exp(-t²)` for `g` standard Gaussian in `ℂ^m` (Chernoff, from the
   Gaussian integral; not in Mathlib).
2. Deterministic: for Hermitian `A` the product of the block unitaries `diag(1, hhMat c)`
   conjugates `A` to the real symmetric tridiagonal matrix with entries `tdDiag`, `tdOff`
   (`hhMat_mulVec` is the key fact), so the two have the same eigenvalues.
3. Deterministic: a tridiagonal matrix within `η/3` entrywise of `J` is within `η` in operator
   norm, and the sorted eigenvalues move by at most the operator norm (Weyl; not in Mathlib, to be
   proved from the Courant-Fischer principle or from the Rayleigh quotient for `λ_1` and a
   deflation for `λ_2`; only `λ_1`, `λ_2` and the resolvent sum are used downstream).
4. Assemble (couple) with a union bound over the `2b - 1` entries.

Doubts and findings about the paper's sketch so far:

- No error found in the tridiagonalization paragraph. The step law, the law of the corner and the
  law of the column norm are now machine checked.
- The threshold is astronomically large. The union bound needs
  `2b exp(-b^0.04 / 9)` to be small, and for the `E λ_1` estimate below `b^(-1.96)`; that holds
  only from about `b ≥ e^230`. The theorem is asymptotic, so this is not an error, but explicit
  constants will be of that size and the "for large `b`" bookkeeping must be symbolic.
- Weyl's inequality is a real cost that Section 4 did not list separately (it sits inside the
  line count of C6).
- The literature scan asked for in Section 9 (a shorter published proof of a polynomial lower
  bound on the top gap) was done only briefly: one web search at the end of the session. It found
  no elementary non-asymptotic bound for the top gap of the GUE. The nearest results are exact
  finite-`N` formulas for the density of the top gap (Perret and Schehr), bulk gap tails (Tao),
  and tail bounds for single gaps of Wigner matrices (Nguyen, Tao and Vu), which as far as I can
  tell give a gap of order `b^(-2)` in our normalization at constant probability, far short of the
  `b^(-0.77)` that Lemma 5.1 needs. None of these was read in full. So Appendix B remains the
  route; a proper scan is still open.

Gate and merge: see the commit log of `r4/xiao-indep`; the gate was run on the merged tree before
the merge into local `main`. Nothing was pushed. The new declarations are not in
`accepted_declarations.txt` (they are intermediate lemmas, not certified results); the gate's
sorry check and project-axiom check cover them, and `#print axioms` on the main theorems was run
by hand.

Budget. Step 1's risky part (the laws) took one session instead of the two or three feared. The
remaining parts of step 1 are about two sessions, steps 2 and 3 about two, step 4 two to three,
step 5 half. That is 7 to 9 sessions for C6 in total, inside the 6 to 9 of Section 4. For the stop
rule (steps 1 and 4 proved after 6 sessions) the order should change: do the tails next, then go
straight to step 4 (the second-difference inequality) in sessions 2 to 4, and leave the
deterministic parts 2 and 3 above and Hermite (step 3 of 5.2) for after, since they carry no risk.

### C6 session 2 (2026-12-29): the tail bounds of step 1, and step 4 of 5.2

Clean-room record for this session. Read: this plan (Sections 5.2 and 10), the four `GaussHerm`
files of session 1, `docs/ladder/judiciary.md`, the gate script, and Mathlib at our pin (the real
Gaussian and its moment generating function, the Chernoff bounds in `Moments/Basic`, the Gaussian
integral, `Integral/Pi`, the spectral theorem for Hermitian matrices, the rotation invariance of a
centered Gaussian in `Gaussian/Fernique`, Fatou's lemma). The paper was not opened again; the
session worked from Section 5.2 of this plan. Not read or opened: his repository, any `Xiao*.lean`
file, the branches `r4/xiao-port` and `backup/xiao-port-replay`, the worktree
`SATurday-wt/xiao-port`, `/Volumes/SSK Drive/xiao-build`. No web search.

Lean written (three files, about 1,590 lines, no `sorry`, no new pin, no lock change). The main
theorems depend on `propext`, `Classical.choice`, `Quot.sound` only (`#print axioms`, by hand).

| file | lines | content |
|---|---|---|
| `GaussHermTails.lean` | 383 | `gaussianReal_abs_tail`: `P(|N(0, v)| ≥ s) ≤ 2 exp(-s²/(2v))`. `mgf_half_norm_sq`: for a standard Gaussian `g` of `ℂ^m` the moment generating function of `‖g‖²/2` is `(1 - λ)^(-m)`. `stdGaussian_norm_tail`: `P(|‖g‖/√2 - √m| ≥ t) ≤ 2 exp(-t²)`. `tdDiag_tail`, `tdOff_tail`: the same two bounds for the entries of the tridiagonal form, for every measurable choice of unitaries |
| `GaussHermTopEig.lean` | 438 | `topEig M`: the supremum of the Rayleigh form over unit vectors; Rayleigh bound for all vectors, homogeneity, invariance under unitary conjugation, value on a real diagonal matrix. `topEig_second_diff_diag`: the exact second-difference inequality at a diagonal matrix. `topEig_second_diff_degenerate`: at a repeated top entry the second difference is at least linear in `t` |
| `GaussHermSecondDiff.lean` | 768 | `stdGaussian_map_cos_sin` (rotation), `integral_norm_sq_hermOf_apply` (`E |a_ij|² = v`), `lamTop` Lipschitz and integrable, `integral_secDiff` (the expected second difference, exactly), `secDiff_lower`, `integral_resS`, and the two results below |

The two results of step 4, for `x` a standard Gaussian point of `Gin n`, `A = hermOf v x`,
`λ₁ = lamTop v x` and `λ_i = eig v x i` (Mathlib's eigenvalues of `A`):

```
theorem lintegral_gapSum_le (hv : 0 ≤ v) :
    ∫⁻ x, ENNReal.ofReal (2 * v * gapSum v x) ∂(stdGaussian (Gin n))
      ≤ ENNReal.ofReal (∫ x, lamTop v x ∂(stdGaussian (Gin n)))

theorem ae_top_simple (hv : 0 < v) :
    ∀ᵐ x ∂(stdGaussian (Gin n)), ∀ i j, eig v x i = lamTop v x → eig v x j = lamTop v x → i = j
```

Here `gapSum v x = Σ 1 / (λ₁ - λ_i)` over the eigenvalues strictly below `λ₁`. With `v = 1/b` the
first is `E Σ_{i ≥ 2} 1 / (λ₁ - λ_i) ≤ (b/2) E λ₁`, which is step 4, and the second says that the
sum leaves out nothing but `λ₁` itself, almost surely.

How the proof differs from the paper's sketch and from my fill-in in 5.2. It is simpler than both,
and the changes are recorded in the file headers.

- No derivative of an eigenvalue, no Gaussian integration by parts, no Cameron-Martin shift and no
  Euler identity. For independent standard Gaussian `x` and `g`, rotation invariance gives
  `x + t g ~ √(1 + t²) x`, and `λ₁` is positively homogeneous, so
  `E [λ₁(x + t g) + λ₁(x - t g) - 2 λ₁(x)] = 2 (√(1 + t²) - 1) E λ₁ ≤ t² E λ₁` exactly. The
  direction of the second difference is itself Gaussian, which replaces the sum over coordinates.
- The deterministic lower bound has no cubic error term. In the eigenbasis of `A`, with test
  vectors `e ± t u`, `u_i = K_{i1} / (λ₁ - λ_i)`, the odd terms cancel between `+t` and `-t` and
  both vectors have squared norm `1 + t² N`, so
  `2 t² S ≤ (second difference) (1 + t² N)` with `S = Σ |K_{i1}|² / (λ₁ - λ_i)` and
  `N = Σ |K_{i1}|² / (λ₁ - λ_i)²`. The sums run over `λ_i < λ₁` only, so no simplicity of `λ₁` is
  assumed at this point.
- Measurability of eigenvectors is avoided. For fixed `x` the direction `g` is conjugated by the
  eigenvector matrix of `x`, which does not change its law, and the integral over `g` is taken
  first. Fatou's lemma is then used twice, in `g` at fixed `x` and in `x`; the second use needs
  only the measurability of `x ↦ ∫ (second difference) dg`, which is a parametric integral of a
  continuous function. The left side of `lintegral_gapSum_le` is a lower integral and the theorem
  holds as stated without knowing that `gapSum` is measurable.
- Almost sure simplicity of `λ₁` was not in the plan as a separate item, and the paper does not
  mention it. It is needed (with Lean's `1/0 = 0` the bare inequality would say nothing about a
  zero gap). It falls out of the same second differences.

Check of the constant: for `n = 2`, `v = 1` both sides can be computed by hand
(`λ₁ - λ₂ = √2 χ₃`), and they are equal, `1/√π` each. So the inequality is sharp, as it should be:
in truth it is an identity.

A point of Lean hygiene: the real scalar action on `Gin n` is found through `WithLp`, and at our
toolchain the general `Module` lemmas and the `ContinuousConstSMul` instance do not match it unless
`backward.isDefEq.respectTransparency` is switched off. Three sections of
`GaussHermSecondDiff.lean` switch it off, as several Mathlib files on `PiLp` do.

What is left of C6 after session 2.

1. Step 1, deterministic part: the product of the block Householder matrices conjugates a Hermitian
   `A` to the real symmetric tridiagonal matrix with entries `tdDiag`, `tdOff`, hence the same
   eigenvalues (unchanged from the session 1 list).
2. Step 1, perturbation: Weyl's inequality for the sorted eigenvalues, or the two special cases
   used downstream. `topEig` is already the Rayleigh supremum, so `|λ₁(A) - λ₁(B)| ≤ ‖A - B‖` is a
   few lines; `λ₂` and the resolvent sum need Courant-Fischer or a deflation. This also gives the
   measurability of the eigenvalues in `x`, which step 5 needs for Markov's inequality and which
   lets `lintegral_gapSum_le` be restated on the law `gaussHerm n v`.
3. Step 1, assembly: the union bound over the `2b - 1` entries, from `tdDiag_tail` and
   `tdOff_tail`.
4. Step 2: `‖J‖ ≤ 2`, `λ₁(J) > 3/2`, and `E λ₁ ≤ 2 + O(η)` (needs a crude tail for `λ₁` off the
   good event; `|lamTop v x| ≤ C ‖x‖` and Cauchy-Schwarz will do).
5. Step 3: Hermite polynomials and the bulk sum `Σ_{i ≥ 3} 1 / (λ₁ - λ_i) ≥ b - O(b^0.76)`.
6. Step 5: subtract and apply Markov. The eigenvalues in `gapSum` are Mathlib's `eigenvalues` of
   `hermOf v x`; those of the tridiagonal matrix agree with them as a multiset by item 1.

Doubts and findings about the paper's sketch after session 2.

- No error found in step 4. The inequality is now machine checked, with a proof that does not use
  the paper's method, so the paper's remark that second differences and Fatou handle integrability
  is confirmed in substance.
- The paper's step 4 is silent on a repeated top eigenvalue. This is a gap in the sketch, not an
  error; `ae_top_simple` closes it.
- Nothing in this session touched the tight exponents of step 3. That is now the place where an
  error in the sketch, if there is one, would show.

Gate and merge: see the commit log of `r4/xiao-indep`. The gate was run on the branch after merging
local `main` into it, and again on `main` after the merge. Nothing was pushed. As in session 1 the
new declarations are not in `accepted_declarations.txt`.

Budget, honestly. Sessions 1 and 2 did what the plan feared would take four to six sessions, and
the two risky pieces of measure theory are behind us. The rest of C6 is items 1 to 6 above: items
1 to 3 about two sessions, item 4 half a session, item 5 (Hermite, with the tight exponents) two
sessions, item 6 half to one. That is 5 to 6 more sessions, 7 to 8 in total for C6, inside the 6 to
9 of Section 4 and at the low end of it. The stop rule as written (step 1's marginals and step 4
proved within 6 sessions) is met at session 2. All of C6 within 6 sessions is possible but not
likely; 7 or 8 is the honest number. The odds for "C6 lands within 9 sessions" in Section 8 move
from 60% to about 85%; the remaining risk is the exponent bookkeeping in step 3 and the size of
Weyl's inequality, not measure theory.

### C6 session 3 (2026-12-29): the rest of step 1 (Householder, Weyl, union bound)

Clean-room record for this session. Read: this plan (Sections 5.2 and 10), `docs/ladder/judiciary.md`,
the gate script, the seven `GaussHerm` files of sessions 1 and 2, and Mathlib at our pin
(`Analysis/Matrix/Spectrum`, the rank-nullity lemmas in `LinearAlgebra/FiniteDimensional/Lemmas`,
`Fin` intervals, the Borel structure on products). The paper was not opened; the session worked
from Section 5.2 of this plan. Not read or opened: his repository, any `Xiao*.lean` file, the
branches `r4/xiao-port` and `backup/xiao-port-replay`, the worktree `SATurday-wt/xiao-port`,
`/Volumes/SSK Drive/xiao-build`. No web search. Weyl's inequality and Schur's test are textbook
material and are credited in the file header.

Lean written (three files, about 940 lines, no `sorry`, no new pin, no lock change). The main
theorems depend on `propext`, `Classical.choice`, `Quot.sound` only (`#print axioms`, by hand).

| file | lines | content |
|---|---|---|
| `GaussHermTridiagMat.lean` | 208 | bordered matrices; `tdMat Ws n A`, the tridiagonal form, and `tdU Ws n A`, the product of the block unitaries `diag(1, W)`; `tdU_mem_unitaryGroup`; `tdU_conj`: for Hermitian `A`, `tdU * A * star tdU = tdMat`, for every family of unitaries that sends its vector to `‖c‖ e₀` (`SendsToE0`; `householder_sendsToE0`); `tdMat_apply`: the entries of `tdMat` are `tdDiag` on the diagonal, `tdOff` next to it and zero elsewhere |
| `GaussHermWeyl.lean` | 465 | `lam A k`, the `k`-th largest eigenvalue of the Hermitian part of `A`, a total function of the matrix; `le_add_of_card_lt`, the dimension count; `lam_le_lam_add`, `abs_lam_sub_le` (Weyl for every sorted eigenvalue); `lam_conj` (unitary invariance); `topEig_eq_lam`; `continuous_lam`, `measurable_lam`, `measurable_topEig`; Schur's test `abs_bil_le_of_row_col`; `abs_lam_sub_le_of_tridiag` (a tridiagonal difference with entries at most `δ` moves every eigenvalue by at most `3δ`); `abs_lam_le_of_row_col` |
| `GaussHermSpectrum.lean` | 268 | `lam_tdMat` (the tridiagonal form has the same sorted eigenvalues); `jMat n v`, the deterministic comparison matrix with `√v √m` next to the diagonal; `abs_lam_jMat_le` (`≤ 2 √v √n`, so `‖J‖ ≤ 2` at `v = 1/n`); `measureReal_badSet_le` (the union bound); `gaussHerm_lam_near`; `lintegral_gapSumM_le` and `ae_lam_lt_topEig` (step 4 on the law `gaussHerm n v`) |

The statements that later steps will use:

```
theorem gaussHerm_lam_near (n : ℕ) {v s t δ : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsδ : s ≤ δ) (htδ : √v * t ≤ δ) :
    (gaussHerm n v).real {A | ∃ k : Fin n, 3 * δ < |lam A k - lam (jMat n v) k|}
      ≤ 2 * n * exp (-s ^ 2 / (2 * v)) + 2 * ((n - 1 : ℕ) : ℝ) * exp (-t ^ 2)

theorem lintegral_gapSumM_le (hv : 0 ≤ v) :
    ∫⁻ A, ENNReal.ofReal (2 * v * gapSumM A) ∂(gaussHerm n v)
      ≤ ENNReal.ofReal (∫ A, topEig A ∂(gaussHerm n v))

theorem ae_lam_lt_topEig (hv : 0 < v) :
    ∀ᵐ A ∂(gaussHerm n v), ∀ k : Fin n, k ≠ 0 → lam A k < topEig A
```

with `gapSumM A = Σ_k 1 / (topEig A - lam A k)` over the sorted eigenvalues strictly below the
top, and `topEig A = lam A 0`. With `v = 1/b`, `s = δ = b^(-0.48)/3` and `t = √b δ` the first is
step 1 of 5.2 in full: all eigenvalues are within `η = b^(-0.48)` of those of `J`, off an event of
probability at most `2b exp(-b^0.04/18) + 2b exp(-b^0.04/9)`.

How the proofs go, and where they differ from what the plan expected.

- Weyl's inequality did not need the Courant-Fischer principle. One dimension count does it: if
  `A = U diag(d) Uᴴ`, `B = U' diag(d') U'ᴴ`, the form of `A` is at most the form of `B` plus `ε`,
  and the indices with `a ≤ d i` and those with `d' i ≤ b` number more than `n` in total, then
  there is a nonzero vector supported on both index sets in the two eigenbases, and it gives
  `a ≤ b + ε`. Taking `a` and `b` to be the `k`-th sorted eigenvalues gives Weyl for every `k` at
  once, and the same lemma with a unitary change of variable gives unitary invariance of the
  sorted eigenvalues. So the session 2 worry about "the size of Weyl" is gone: about 150 lines.
- Mathlib's `IsHermitian.eigenvalues` on the index type `Fin n` is not sorted in any provable
  way: it is `eigenvalues₀` (sorted, indexed by `Fin (card (Fin n))`) composed with an equivalence
  obtained by choice. `lam` uses `eigenvalues₀` directly, and `exists_perm` relates the two by a
  permutation, which is enough to move sums and counts across.
- `lam` and `topEig` are defined for every square matrix (through the Hermitian part), so they
  are continuous functions on the matrix space and measurable for the product structure. This is
  what lets step 4 be restated on `gaussHerm n v`, and what step 5 needs for Markov.
- The Householder result is stated for any family of unitaries with `W c · c = ‖c‖ e₀`; the
  induction keeps the first basis vector fixed because every later unitary is block diagonal.
- The comparison matrix is not constant along the off-diagonal: its entries are `√(m/b)` for
  `m = b-1, …, 1`. This agrees with step 3 of 5.2 (its characteristic polynomials are rescaled
  Hermite polynomials).

What is left of C6 after session 3.

1. Step 2: `λ₁(J) > 3/2` (a block test vector; `‖J‖ ≤ 2` is done), and `E λ₁ ≤ 2 + O(η)`, which
   needs a crude bound for `λ₁` off the good event (`|lamTop v x| ≤ C ‖x‖`, proved in session 2,
   and Cauchy-Schwarz) together with `gaussHerm_lam_near`.
2. Step 3: the characteristic polynomial of `jMat` as a rescaled Hermite polynomial (three-term
   recurrence against Mathlib's `hermite`), the differential equation, the bound
   `m(2 + 2η) ≥ 1 - O(√η)` for `m = p'/(b p)`, and from it and Weyl the bulk sum
   `Σ_{k ≥ 2} 1 / (λ₁ - λ_k) ≥ b - O(b^0.76)` on the good event (indices from `0`). This needs
   the link between `lam (jMat n v)` and the roots of the characteristic polynomial; Mathlib has
   `IsHermitian.charpoly_eq` and `roots_charpoly_eq_eigenvalues₀`.
3. Step 5: subtract, Markov, and the final statement of C6 in the form Lemma 5.1 uses, with the
   symbolic "for all large `b`".

Doubts and findings about the paper's sketch after session 3.

- No error found in step 1. It is now machine checked end to end, with constant `3` in the
  row-sum bound (the paper's `η/3` per entry).
- The astronomically large threshold noted in session 1 stands: the bound in
  `gaussHerm_lam_near` is small only when `b^0.04` is large.
- Step 3 is still untouched, and it is the one place with tight exponents.

Gate and merge: see the commit log of `r4/xiao-indep`. Local `main` was merged into the branch
first (a fast-forward), the gate was run on the branch, and again on `main` after the merge.
Nothing was pushed. As before the new declarations are not in `accepted_declarations.txt`.

Budget, honestly. Session 3 did items 1 to 3 of the session 2 list (estimated at two sessions)
and the `‖J‖ ≤ 2` half of item 4. What remains is item 1 above (half a session to one), step 3
(two sessions, possibly three: polynomial identities and a differential equation in Lean are slow
even when the mathematics is settled, and the exponent bookkeeping has not been tried), and step 5
(half to one). That is 3 to 5 more sessions, 6 to 8 in total for C6; 7 is the honest single
number. Finishing all of C6 inside the 6 sessions of the stop rule would need step 3 to go as
smoothly as Weyl did, which I would put at one in three. "C6 lands within 9 sessions" stays at
about 85%.

### C6 session 4 (2026-12-29): steps 2, 3 and 5 (Hermite, the bulk sum, the gap)

Clean-room record for this session. Read: this plan (Sections 2, 4, 5.2 and 10),
`docs/ladder/judiciary.md`, the gate script, the `GaussHerm` files of sessions 1 to 3, and Mathlib
at our pin (Laplace expansion of determinants, derivatives of polynomials and of finite products,
orthonormal bases, Markov's inequality, the limits of `x^n e^(-x)` and of real powers). The paper
was not opened; the session worked from Section 5.2 of this plan. Not read or opened: his
repository, any `Xiao*.lean` file, the branches `r4/xiao-port` and `backup/xiao-port-replay`, the
worktree `SATurday-wt/xiao-port`, `/Volumes/SSK Drive/xiao-build`. No web search. Hermite's
recurrence and differential equation are textbook material and are credited in the file header.

Lean written (four files, about 1,180 lines, no `sorry`, no new pin, no lock change). The main
theorems depend on `propext`, `Classical.choice`, `Quot.sound` only (`#print axioms`, by hand, on
`spectral_estimates`, `gap_prob_le`, `integral_topEig_le`, `gapSumM_ge`, `lam_jMat_zero_gt`,
`resolvent_identity`, `det_zJ`).

| file | lines | content |
|---|---|---|
| `GaussHermCharPoly.lean` | 322 | `hq v k`, the rescaled Hermite polynomials by the recurrence `q_(k+2) = X q_(k+1) - v (k+1) q_k`; `derivative_hq_succ` (`q_(k+1)' = (k+1) q_k`); `hq_ode` (`v q'' - X q' + n q = 0`); `det_zJ` (`det (z - jMat n v) = q_n(z)`, by expanding along the first row and then the first column); `det_sub_eq_prod_lam` (for Hermitian `A`, `det (z - A) = ∏ (z - lam A k)`); `resolvent_identity`: for `z` above all eigenvalues `μ_k` of `jMat n v`, `v (S₁² - S₂) - z S₁ + n = 0` with `S₁ = Σ 1/(z - μ_k)`, `S₂ = Σ 1/(z - μ_k)²` |
| `GaussHermBulk.lean` | 217 | `lam_jMat_zero_ge` (`λ₁(J) ≥ 2 √v √n - 2 √v`), `lam_jMat_zero_gt` (`λ₁(J) > 3/2` for `v = 1/n`, `n ≥ 17`); `res1_jMat_ge` (`Σ 1/(2 + 2η - μ_k) ≥ n (1 - √(2 (η + 1/(4nη))))`); `gapSumM_ge` (the bulk sum for a matrix within `η` of `J` with a simple top eigenvalue) |
| `GaussHermGap.lean` | 346 | `integral_norm_sq_stdGaussian` (`E ‖x‖² = dim`); `integral_topEig_le` (`E λ₁ ≤ 2 √v √n + 3δ + (K/2) p + C/(2K)`); `integrable_gapSumM`; `gap_prob_le`, the gap with explicit error terms for every `n ≥ 2` |
| `GaussHermGapLimit.lean` | 293 | `tendsto_pow_mul_exp_neg_rpow`, `tailP_le`, `gap_bracket_le` (the exponent bookkeeping), and `spectral_estimates` |

The final statements:

```
theorem gap_prob_le (hn : 2 ≤ n) {δ K γ : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hγ : 0 < γ) :
    (gaussHerm n (1 / n)).real {A | topEig A - lam A ⟨1, hn⟩ ≤ γ}
      ≤ γ * (3 / 2 * n * δ + n * √(2 * (3 * δ + 1 / (4 * n * (3 * δ)))) + 1 / (3 * δ)
          + n * (1 + K / 4) * tailP n δ + n ^ 6 / (2 * K))

theorem spectral_estimates {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      (gaussHerm n (1 / n)).real {A | ¬(1 ≤ topEig A ∧ (∀ k, |lam A k| ≤ 4)
        ∧ (n : ℝ) ^ (-0.77 : ℝ) < topEig A - lam A ⟨1, hn⟩)} ≤ ε
```

Here `tailP n δ = 2n exp(-nδ²/2) + 2(n-1) exp(-nδ²)` is the bound of `gaussHerm_lam_near`,
`topEig A = lam A 0` and `lam A 1` are the two largest eigenvalues. The second statement is the
hypothesis named in Section 8 ("for all large `b`, `λ_1 ≥ 1`, `‖A‖ ≤ 4` and
`λ_1 - λ_2 ≥ b^(-0.77)` with probability at least 0.99"), for every `ε` in place of `0.01`.

How the proofs go, and where they differ from the paper's sketch and from the plan.

- Mathlib's `hermite` is not used. The polynomials are defined by the recurrence with the
  variance as a parameter, which removes every square root from the algebra; the Appell property
  and the differential equation are then two short inductions.
- The differential equation is used only through the two power sums. Differentiating
  `∏ (z - μ_k)` twice on the half line above the eigenvalues gives `q' = q S₁` and
  `q'' = q (S₁² - S₂)`, so Hermite's equation becomes `v (S₁² - S₂) - z S₁ + n = 0`. This is the
  paper's `m² - z m + 1 = -m'/b` with `m = S₁/n`, and `S₂ ≤ S₁ / (z - c)` (for `μ_k ≤ c < z`) is
  its `0 ≤ -m' ≤ m / (z - 2)`.
- `λ₁(J) > 3/2` is not proved by a block test vector. Taking `c = λ₁(J)` and `z = c + √v` in the
  same two facts, with `n + v S₁² ≥ 2 √(vn) S₁`, gives `λ₁(J) ≥ 2 √v √n - 2 √v`, that is
  `2 - 2/√n` in the paper's normalization. This is stronger than the paper's bound and cost
  twenty lines once the identity was there.
- The bulk sum: at `z = 2 + 2η` the identity gives `(n - S₁)² ≤ 2θ n S₁` with
  `θ = η + 1/(4nη)`, hence `S₁ ≥ n (1 - √(2θ))`. On the good event `λ₁ - λ_k ≤ z - μ_k`, and the
  two terms `k = 0, 1` cost at most `1/(2η)` each.
- `E λ₁`: on the good event `λ₁ ≤ 2 √v √n + 3δ`; off it, `|λ₁| ≤ K/2 + λ₁²/(2K)` and
  `E λ₁² ≤ lamC² E ‖x‖²`, a crude polynomial bound that the exponentially small probability
  absorbs. The parameter `K` replaces Cauchy-Schwarz.
- Step 5 is done with real integrals. The resolvent sum is integrable because its lower
  integral is finite (step 4); the term of the second eigenvalue plus the bulk bound on the good
  event is at most the whole sum almost surely (simplicity of `λ₁` from session 2); Markov.
- The exponents: with `η = 3δ = n^(-0.48)`, `K = n^7`, `γ = n^(-0.77)` the bracket is at most
  `(0.5 + 1.6 + 1 + 0.5 + 0.4) n^0.76 = 4 n^0.76` once `4 n^20 exp(-n^0.04/18) ≤ 1/2`, so
  `P(gap ≤ n^(-0.77)) ≤ 4 n^(-0.01)`.

Doubts and findings about the paper's sketch after session 4.

- No error found in steps 2, 3 and 5. The exponent check of Section 5.2 (`b √η = b^0.76`,
  `1/η = b^0.48`, `b η = b^0.52`) is now machine checked.
- The margin is as thin as the plan said: the probability of a small gap is `4 n^(-0.01)` plus
  an exponentially small term, and `N` in `spectral_estimates` is not explicit. It comes from
  three limits and is astronomically large (the bound needs `n^0.01` large and
  `n^20 exp(-n^0.04/18)` small). The theorem is asymptotic, as the paper's is.
- Appendix B as a whole is correct as far as these statements go. The places where the sketch
  was silent (simplicity of `λ₁`, integrability of the resolvent sum, measurability of the
  eigenvalues) are all closed.

What is still to be done around C6. None of it is an open mathematical step.

1. Interface. `‖A‖ ≤ 4` is stated as `|lam A k| ≤ 4` for all `k`, and the eigenvalues are those
   of the Hermitian part (the matrix is Hermitian almost surely, `gaussHerm_isHermitian`). When
   C2 and C3 are written they may want the operator norm, the Rayleigh form (`bil`), or
   Mathlib's `eigenvalues`; `abs_bil_le_of_row_col`, `bil_le_topEig_mul` and `exists_perm` are
   the bridges. Expect a few dozen lines, written with the consumer.
2. The model. `gaussHerm n v` is the Hermitian part of a matrix of independent complex Gaussians
   (session 1). That its entries have the paper's description is still not proved; C4 needs
   only invariance under conjugation and entrywise phases.
3. Review. The new declarations are not in `accepted_declarations.txt` and no fidelity review
   has looked at `spectral_estimates`. A reviewer should check the statement against Section 5
   of the paper before anything downstream cites it.

Gate and merge: see the commit log of `r4/xiao-indep`. Local `main` was merged into the branch
first (a fast-forward), the gate was run on the branch, and again on `main` after the merge.
Nothing was pushed.

Budget, honestly. Session 4 did what session 3 estimated at 3 to 5 sessions: steps 2, 3 and 5.
Step 3, named as the last real risk, went through in one sitting because the differential
equation is needed only as one identity between two power sums. C6 used 4 sessions of the 6 in
the stop rule and about 4,700 lines (plan: 3,700 to 6,200 lines, 6 to 9 sessions). For C6 itself
I expect zero to one more session, for item 1 above, and it is better spent while writing C2.
"C6 lands within 9 sessions" in Section 8 is settled: it landed. The whole project (Section 4)
is otherwise untouched: C4, C5, C2, C3, C1, C7, Parts A and B and the assembly are all still to
be written, 20 to 32 sessions by the plan's own count, and C3 (asymptotic, 1,800 to 2,800 lines)
is now the largest single item.

### C6 session 5 (2026-12-29): cleanup after review (exponent, twist, interface lemmas)

Clean-room record for this session. Read: this plan, the `GaussHerm` files of sessions 1 to 4,
the gate script, Mathlib at our pin (`stdGaussian`, `PiLp`, `Circle`, `rotation`), and the paper:
the PDF of arXiv 2612.22450 was downloaded from arxiv.org into a new folder of the session
scratchpad; this machine has no PDF text tool, so the text was read from the TeX source of v1
(also from arXiv, already in the scratchpad from the planning session): `potentials.tex`
(Section 5) and `gap.tex` (Appendix B). Not read or opened: his repository, any `Xiao*.lean`
file, the branches `r4/xiao-port` and `backup/xiao-port-replay`, the worktree
`SATurday-wt/xiao-port`, `/Volumes/SSK Drive/xiao-build`. No web search.

An independent review found `spectral_estimates` faithful and raised three items.

1. The exponent. Section 2 stated Lemma 5.1 with the gap `b^(-3/4)` while C6 proves
   `b^(-0.77)`, and Section 5.2 said `0.77` "is enough" with no derivation. Verdict: **`0.77`
   suffices.** The paper says so itself (the proposition of Appendix B and its last sentence),
   and the derivation is now written out in Section 5.2a: with the fine loss bound the distance
   is at most `√E_0 + √(2 E_0 (1 + 1/γ))`, `E_0 = 24 L κ`, which for `γ = b^(-0.77)` is
   `O(b^(-0.11) log b)` and below `b^(-1/10)` for all large `b`. Any gap exponent below `0.79`
   works. A crude loss bound does not work for any of the exponents in play, so C2 has to use
   the test vector "`v` with the changed coordinates deleted". Section 2 now states Lemma 5.1
   with a gap parameter `γ`, and C2 is to be stated that way. No Lean was changed for this item
   except that the two inequalities the derivation takes from the spectrum are now lemmas
   (`abs_bil_le_of_abs_lam`, `exists_top_coord`).
2. Twist invariance. Both statements are right, about different maps. The offset action
   `h_ij ↦ h_ij + r_i - r_j` is conjugation of `A(h)` by `diag(ζ^(r_i))`; this is what the paper
   and Section 2 say. The map `Z ↦ A(h)` for a general antisymmetric `h` is not a conjugation
   by a diagonal unitary (that would force `h_ij = r_i - r_j`), which is the reviewer's point;
   "for fixed `h` this is a GUE matrix" holds because the entries are independent and each
   off-diagonal entry has a rotation invariant law. Section 2 (steps 1 and 4) now says this in
   words. In Lean: `gaussHerm_map_twist` (any unit `u` with `u j i = (u i j)⁻¹`),
   `gaussHerm_map_twist_zpow` (the paper's `ζ^(h_ij)`, `h` antisymmetric over `ℤ`, hence zero on
   the diagonal), and `twist_coboundary` (the twist by `d_i / d_j` is the conjugation by
   `diag d`). The proof is one line of mathematics: the twist of `hermOf v x` is `hermOf v` of
   the entrywise rotated `x`, and entrywise rotation is an isometry of `Gin n`.
3. Interface lemmas, listed below.

Lean written: one file, `GaussHermInterface.lean`, about 680 lines, no `sorry`, no new pin, no
lock change, imported in `Theory.lean`. All main statements depend on `propext`,
`Classical.choice`, `Quot.sound` only (`#print axioms`, by hand).

| lemma | statement |
|---|---|
| `bil_eq_sum_ueig` | `wᴴ A w = Σ_i μ_i ‖(Uᴴ w)_i‖²` in the eigenbasis of the Hermitian part |
| `abs_bil_le_of_abs_lam` | if `|lam A k| ≤ c` for all `k` then `|wᴴ A w| ≤ c ‖w‖²` (two-sided Rayleigh bound) |
| `abs_bil_le_iSup_abs_lam` | the same with `c = max_k |lam A k|` |
| `le_bil_of_le_lam` | if `c ≤ lam A k` for all `k` then `c ‖w‖² ≤ wᴴ A w` |
| `exists_top_coord` | `wᴴ A w ≤ λ₁ |vᴴ w|² + λ₂ (‖w‖² - |vᴴ w|²)`, with `|vᴴ w|` given as a coordinate of `Uᴴ w` |
| `quadForm_eq_bil`, `norm_quadForm_le` | for Hermitian `A` the complex number `wᴴ A w` is real, and `‖wᴴ A w‖ ≤ c ‖w‖²` |
| `specGood`, `measurableSet_specGood`, `measurableSet_specBad` | the event of `spectral_estimates` and its complement (in the literal form used there) are measurable |
| `spectral_estimates_good` | `P(specGood n hn (n^(-0.77))) ≥ 1 - ε` for all large `n` |
| `twistL`, `twist`, `hermOf_twistL`, `twist_isHermitian`, `gaussHerm_map_twist`, `gaussHerm_map_twist_zpow`, `twist_coboundary` | item 2 |
| `gaussHerm_map_diag` | each diagonal entry has law `N(0, v)` (`diag_im_eq_zero`: it is real for a Hermitian matrix) |
| `gaussHerm_map_offDiag`, `integral_norm_sq_offDiag` | each off-diagonal entry is `√(v/2)` times a standard Gaussian of `ℂ`; `E |a_ij|² = v` |
| `gaussHerm_eq_map_triMat`, `gaussHerm_eq_map_prod` | joint law: `gaussHerm n v` is the law of the Hermitian matrix with diagonal `√v d_i` and upper entries `√(v/2) z_ij`, `(d, z)` standard Gaussian on `ℝ^n × ℂ^(pairs i<j)`; equivalently the image of the product of the two standard Gaussian measures |

On independence. `gaussHerm_eq_map_triMat` is the paper's definition of the matrix (independent
entries on and above the diagonal): a standard Gaussian vector has independent standard normal
coordinates in any orthonormal basis (Mathlib, `stdGaussian_eq_map_pi_orthonormalBasis`), and
`gaussHerm_eq_map_prod` separates the diagonal from the rest. A statement in the form
`iIndepFun` for the family of entries is not written; nothing downstream is known to need it.
This closes item 2 of the session 4 list ("the model"), and item 1 as far as it can be closed
before C2 exists.

What a reviewer may still want: `exists_top_coord` names the top eigenvector only through the
coordinate `i0` of Mathlib's eigenvector matrix. C2 and C5 will have to agree on one definition
of "the top eigenvector" (column `i0` of `uvec A`, or any unit vector attaining `topEig`); with
a gap the two agree up to phase. That choice belongs to the session that writes C2.

Gate and merge: see the commit log of `r4/xiao-indep`. Local `main` was merged into the branch
first (a fast-forward), the gate was run on the branch, and again on `main` after the merge.
Nothing was pushed.
