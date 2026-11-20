import Theory.ProofComplexity.BKZHyp

/-!
# Frontier (OPEN): polynomial calculus degree for Tseitin with weak pigeonhole hypotheses

Quarantined statement, not part of the accepted tree.

`BKZ.SwphpTseitinDegLB p q` (BKZHyp.lean): polynomial calculus over `F_p` of degree `n^ε` does not
refute one-hot Tseitin mod `q` (`p ∤ q`) on `cubFam m` together with the polynomials of the cedents
`{f(u) ≠ c}_{u < t}` of Buss, Kolodziejczyk and Zdanowski, for families `f` of `t` decision trees
of polylogarithmic height, `c < t^2` given by polylogarithmically many fresh bit variables.

Status.  Not found in the literature in this form.  The closest published statement is Theorem 46
(b) of the paper (proof sketch): Nullstellensatz, the onto pigeonhole principle in place of Tseitin,
`f` in `PV_1(α)` (decision trees, no parity queries), by a switching lemma applied to a constant
depth Frege proof of the weak pigeonhole principle for `f`.  The same method is expected to apply
(a switching lemma for restrictions that keep Tseitin a Tseitin formula is needed); this is a
judgment, not a proof.  For `t · h` small against `n` there is a direct restriction argument (not
formalized).

What it would give: `BKZ.tseitin_tree_size_of_degLB` (proved from this statement as a hypothesis),
a size bound for tree-like refutations from decision tree hypotheses.  It would NOT give a bound
for AC0[p] Frege: Theorem 45 of the paper needs `f` in `PV_2^{⊕_p P}` (parity queries and an `NP`
type oracle), whose cedents are wide and not covered by `FTree.tree_frege_pc_degree_hyp`.
Nothing may depend on this file.

LOG: R4 bkz-hyp session, Frontier pin for the degree statement
-/

open SATurday.ProofComplexity

namespace BKZFrontier

/-- OPEN (intentional `sorry`, Frontier quarantine).  The degree statement of `BKZHyp.lean` for
primes `p ∤ q`, `q ≥ 2`. -/
theorem swphp_tseitin_degree_target (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) : BKZ.SwphpTseitinDegLB p q := by
  sorry

end BKZFrontier
