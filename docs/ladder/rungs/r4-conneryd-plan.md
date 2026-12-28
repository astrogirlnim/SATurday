# R4: formalizing Conneryd's depth-2 bound (plan)

Date 2026-12-24. Branch `r4/conneryd-depth2`. Source: J. Conneryd, "Random (log n)-CNF Formulas
Are Hard for Depth-2 Frege with Modular Gates", arXiv 2610.40397 v1. I read the TeX source
(e-print, fetched today) myself, sections 2, 3, and Appendix A in full.

Labels as in the other R4 notes: HAND = my reading, not machine checked.

## 1. What the paper proves (my reading)

- Thm 3.1 (criterion). F a CNF on n variables, width <= D, integer s >= 1, with
  (i) every subformula of fewer than s clauses is satisfiable and
  (ii) |N(A)| > D + |A| for every A subset of F with s <= |A| <= 2s.
  Then PC degree of F > D over every field. The proof is an Alekhnovich-Razborov operator
  R(m) = reduction of m modulo the ideal of cl(Vars m), where cl(T) is the largest admissible
  (|A| <= 2s) maximizer of the deficiency h_T(A) = |A| - |N(A) \ T|.
- Prop 3.3. A random k-CNF (M = n 2^k clauses, omega(1) <= k <= O(log n)) is unsatisfiable and
  satisfies (i), (ii) with s = n/sqrt k, D = n/2 - 4n/sqrt k, w.h.p. Union bounds only.
- Thm A.3 (size-degree, any Frege rule set), Thm A.2 (depth 2: PC degree > n/2 - a n/sqrt k and
  width <= k give size exp(Omega_{p,a}(sqrt k log n))). Corollary 1.2 combines them.
- Thm 1.3 (degree upper bound n/2 - n ln k/(2k) + O(n/k)): not needed for the lower bound; not
  formalized.

## 2. Check of the argument (HAND)

I went through Sections 2 and 3 line by line and Appendix A at the level needed for the depth-2
case. I found no gap.

- Lemmas 3.2 to 3.6 (closure, monotonicity, absorption, local extendability via Hall,
  compatibility of reductions) are correct as written. In compatibility, the only point that
  needs a word is that restriction by the matching assignment rho cannot create a second copy of
  the leading monomial m: a monomial mapped onto m strictly contains m and is larger in deg-lex.
- Prop 3.3: the estimates check out ((small-union), B_k, p_u <= 2^-k e^{-4 sqrt k},
  exponent n ln 2 - 3 j sqrt k). s and D are not integers in the paper; any rounding works.
- Appendix A, depth 2. Lemma A.5 (kernel growth) is the same statement as Pang Lemma 4.2 /
  Theorem 4.3, already in Lean as `Pang.round`, `Pang.iterate_rank`, `Pang.common_multiplier`.
  Our Lean version picks a good coefficient vector per round deterministically (an averaging
  argument), so the randomness of the paper is not needed; the two layers are handled by fixing
  the layer-1 choices first and then choosing layer 2 for the now fixed inputs.
- One place is under-specified for our system, not wrong: Theorem A.3 is stated for a finite set
  of Frege rule schemes, and the constant B depends on the rule. Our pinned calculus `FStep` is a
  sequent calculus whose AND-right and OR-left rules have one premise per conjunct, so the number
  of premises is unbounded and the paper's B does not apply directly. This is handled below by a
  direct simulation that uses the exact prefix identity 1 - App(AND) = sum r_j (1 - l_j); it
  needs no product over the premises (Section 4).

## 3. Mapping onto our definitions

- Depth. `FRefutes p 1` (formulas of `Fm.depth <= 1` inside a sequent) is depth 2 in the
  literature: a line is OR(neg Gamma, Delta) over literals, ANDs/ORs of literals and MOD_p of
  literals. So the target is `FRefutes p 1`. (The paper's depth 2 also allows MOD over AND,
  i.e. part of our depth 2; we do not cover that.)
- Atoms of a sequent (as in `FDeg.trL`): an OR in the succedent and an AND in the antecedent are
  split into literal atoms; literals and MOD_p gates of literals are exact atoms of degree <= p-1;
  the only atoms that need a layer-1 RS approximation are positive ANDs of literals (and negative
  ORs, which are ANDs of negated literals).
- PC side: `Pang.CD (cnfAx F) D` is the space of degree-D consequences; `1 notin CD` is "no
  degree-D refutation"; `PCL.no_refutation_of_operator` is the operator criterion;
  `PCL.rdc`, `PCL.vsub`, `PCL.rdc_supp_sub` give reductions modulo vanishing ideals and support
  locality (the ideal of a clause set in the Boolean algebra is the vanishing ideal of its
  satisfying points).
- Variables: Pang's counting is over a finite set V of variables. Theorems are first stated for
  proofs whose formulas use only variables of V (as `FDeg`), as in earlier work.

## 4. Milestones

M1. `ConnerydCriterion.lean`: Thm 3.1 for `CNF` (Finset of clauses), any field: deficiency,
    closure, monotonicity, absorption, Hall-based local extendability, compatibility, the
    operator, `conneryd_criterion : ... -> ¬ PCD (cnfAx F) D 1`.
M2. `ConnerydSim.lean`: depth-2 size-degree relation for `FRefutes p 1`. Layer-1 approximators
    for AND atoms, layer-2 line polynomials, a two-layer common multiplier (from
    `Pang.iterate_rank` and `Pang.exists_common_kernel`), and a rule-by-rule simulation of the
    18 `FStep` rules in the submodule {h : f h in C_D}. Output: M1 rho_K(1)^t1 + M2 rho_K(d)^t2
    >= 1 in integer form.
M3. `ConnerydParams.lean`: binomial ratio estimate N(K-d)/N(K) >= (1-r)((K-d+1)/(n-K+d))^d and
    the parameter choice giving size >= exp(c sqrt k ln n) from PC degree > n/2 - a n/sqrt k.
M4. Main deterministic theorem: CNF on V with width <= k satisfying (i), (ii) => depth-2 bound.
M5. Prop 3.3 (existence of such CNFs): counting proof if time allows, otherwise a Frontier pin
    in a designated Frontier file.

Reuse: `Pang.*` (C_D, absorption, cube lemma, prefix identity, iterate_rank, common kernel),
`FDeg` translation ideas, `PCL` reduction operators, `PIC.Ind`.

## 5. Status (2026-12-28, second session)

The Dec 24 session wrote the modules but never compiled them. This session compiled them, fixed
them, and closed the missing piece of M1. All of the following are kernel checked, on
{propext, Classical.choice, Quot.sound}, and listed in `scripts/accepted_declarations.txt`.

- M1 done. `Conneryd.conneryd_criterion : Crit F D s → ¬ PCD (cnfAx F) D 1` over any field
  (Theorem 3.1). The final operator step (axioms killed, `R(x_i t) = R(x_i R(t))` via absorption,
  `R(1) ≠ 0` via (i)) was missing on Dec 24 and was written here (`conn_axiom`, `conn_step`,
  `conn_one`).
- M2 done. `ConnerydSim.depth2_size_degree` (integer form of the size-degree relation for
  `FRefutes p 1`). Two small fixes only.
- M3 done. `ConnerydParams` and `depth2_contra`. A real bug fixed: `Nn_pred_ratio` was false
  for `K > n + 1`. It now has the hypothesis `K ≤ n`; the one caller has `2K ≤ n`.
- M4 done. `depth2_core`, `big_eventually`, `conneryd_depth2` (degree hypothesis),
  `conneryd_depth2_crit` (Crit hypothesis). Statement: for each prime `p` there is `n0` such that
  for `n ≥ n0`, `192² ≤ k ≤ 2 ln n`, a width-`≤ k` CNF on `n` variables satisfying
  `Crit Φ (n/2 - 4m) m`, `m = n / ⌊√k⌋`, has every `FRefutes p 1` refutation over those variables
  of size `fSize L + |L| ≥ exp(√k ln n / (4000 (p-1)))`.
- M5 left as the Frontier pin `ConnerydFrontier.random_kcnf_crit` (Prop 3.3, existence form,
  with the integer rounding above). `ConnerydFrontier.conneryd_random_depth2` is the
  unconditional-looking corollary and depends on that pin (`sorryAx`); it is quarantined.

Gaps against the paper, unchanged from Section 3: our depth 2 is `FRefutes p 1` (no MOD over AND);
proofs must use only the `n` formula variables (`FDeg.VarS`); the constant is explicit and poor
(1/4000(p-1)), and `k ≥ 192²` with `k ≤ 2 ln n` makes `n0` astronomically large. The rounding claim
in the Frontier docstring (that Prop 3.3 survives `s = n/⌊√k⌋`) is the Dec 24 worker's HAND check,
not re-verified this session.
