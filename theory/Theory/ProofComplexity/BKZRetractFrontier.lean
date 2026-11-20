import Theory.ProofComplexity.BKZRetract

/-!
# Frontier (OPEN): polynomial calculus degree for Tseitin with retraction weak pigeonhole axioms

Quarantined statement, not part of the accepted tree.

`BKZ.RwphpTseitinDegLB p q` (BKZRetract.lean): polynomial calculus over `F_p` of degree `n^ε` does
not refute one-hot Tseitin mod `q` (`p ∤ q`) on `cubFam m` together with the polynomials of the
retraction weak pigeonhole hypotheses `BKZ.retHyp` (`g ∘ f` is not the identity at `c`, with
answer and witness variables for the `NP` type queries), for `f`, `g` given by witnessed query
trees with all parameters polylogarithmic.

Status.  OPEN.  Not in the literature.  By the simulation claimed in the paper of Buss,
Kolodziejczyk and Zdanowski (remark after Theorem 45; restated as `BKZ.RwphpSim`, not formalized,
and not written out in the paper) it implies super polynomial lower bounds for constant depth
AC0[p] Frege refutations of Tseitin (`BKZ.tseitin_superpoly_of_rwphp`, proved from the two
statements as hypotheses), which is the open problem R4.  In the other direction (argued on paper
only, report Section 4.3) a counterexample would give, at a fixed depth, AC0[p] Frege refutations
of Tseitin mod `q` of size `2^(n^eps)` for every `eps > 0`, each for infinitely many `n`.  So the
statement lies between R4 for Tseitin and an exponential lower bound at one fixed depth; it is not
a step that is easier than R4.  No lower bound method is known for it: the axioms contain `MOD_p`
queries, where switching lemmas do not apply (the paper says this for the weaker Nullstellensatz
system with sWPHP(`PV_1^{⊕_p P}`)).

A first version of this statement, with the range of `f` bounded only under assignments and not on
the leaf labels, was false (report Section 4.2).

Nothing may depend on this file.

LOG: R4 bkz-retract session, Frontier pin for the degree statement with retraction hypotheses
-/

open SATurday.ProofComplexity

namespace BKZRetractFrontier

/-- OPEN (intentional `sorry`, Frontier quarantine).  The degree statement of `BKZRetract.lean` for
primes `p ∤ q`, `q ≥ 2`. -/
theorem rwphp_tseitin_degree_target (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) : BKZ.RwphpTseitinDegLB p q := by
  sorry

end BKZRetractFrontier
