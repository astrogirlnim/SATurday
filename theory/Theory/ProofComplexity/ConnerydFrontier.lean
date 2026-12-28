import Theory.ProofComplexity.ConnerydMain

/-!
# Frontier: existence of CNFs satisfying Conneryd's conditions (arXiv 2610.40397, Prop. 3.3)

OPEN in this repository (true by Conneryd's union bound argument, not formalized here).
`random_kcnf_crit` states the deterministic consequence of Proposition 3.3 that we need: for all
large `n` and `192² ≤ k ≤ 2 ln n` there is an unsatisfiable `k`-CNF on the variables `0, …, n-1`
with at most `n 2^k` clauses (each clause on `k` distinct variables) satisfying the expansion
conditions of Theorem 3.1 (`Conneryd.Crit`) with `s = n / ⌊√k⌋` and `D = n/2 - 4s`.  Conneryd
proves that a uniformly random such formula (`n 2^k` clauses sampled with replacement) has these
properties with probability `1 - o(1)`; the integer rounding used here only changes lower order
terms of his estimates (my check, see docs/ladder/rungs/r4-conneryd-plan.md).

`conneryd_random_depth2` combines the pin with the kernel checked `ConnerydSim.conneryd_depth2_crit`:
such a formula needs size `exp(√k ln n / (4000 (p-1)))` in `FRefutes p 1`.  With `k ≈ 2 ln n`
this is `exp(Ω_p((ln n)^{3/2}))`, super polynomial in `n` and in the formula size `≤ n^{O(1)}`.
It depends on the pin and is quarantined here.  Nothing outside this file may use either.

LOG: R4 Conneryd depth-2 session, Frontier pin for Proposition 3.3
-/

open SATurday.ProofComplexity

namespace ConnerydFrontier

/-- OPEN (intentional Frontier pin): Conneryd, Proposition 3.3, existence form. -/
theorem random_kcnf_crit : ∃ n0 : ℕ, ∀ n k : ℕ, n0 ≤ n → 36864 ≤ k → (k : ℝ) ≤ 2 * Real.log n →
    ∃ Φ : CNF, (∀ C ∈ Φ, C.card = k ∧ (Conneryd.cvars C).card = k ∧
        Conneryd.cvars C ⊆ Finset.range n) ∧
      Φ.card ≤ n * 2 ^ k ∧ ¬ Satisfiable Φ ∧
      Conneryd.Crit Φ (n / 2 - 4 * (n / Nat.sqrt k)) (n / Nat.sqrt k) := by
  sorry

/-- Conneryd, Corollary 1.2, conditional on the pin: random-like `(log n)`-CNFs are hard for
depth-2 AC0[p]-Frege (`FRefutes p 1`), for refutations over the variables `0, …, n-1`. -/
theorem conneryd_random_depth2 (p : ℕ) [Fact p.Prime] : ∃ n0 : ℕ, ∀ n k : ℕ, n0 ≤ n →
    36864 ≤ k → (k : ℝ) ≤ 2 * Real.log n →
    ∃ Φ : CNF, (∀ C ∈ Φ, C.card = k) ∧ Φ.card ≤ n * 2 ^ k ∧ ¬ Satisfiable Φ ∧
      ∀ L : List Seq, FRefutes p 1 Φ L → (∀ S ∈ L, FDeg.VarS (Finset.range n) S) →
        Real.exp (ConnerydSim.cP' p * Real.sqrt k * Real.log n) ≤ (fSize L : ℝ) + L.length := by
  obtain ⟨n1, h1⟩ := random_kcnf_crit
  obtain ⟨n2, h2⟩ := ConnerydSim.conneryd_depth2_crit p
  refine ⟨max n1 n2, fun n k hn hk hkL => ?_⟩
  obtain ⟨Φ, hΦ, hcard, hunsat, hG⟩ := h1 n k (le_of_max_le_left hn) hk hkL
  refine ⟨Φ, fun C hC => (hΦ C hC).1, hcard, hunsat, fun L hL hV => ?_⟩
  exact h2 n k (le_of_max_le_right hn) hk hkL Φ (Finset.range n) L (Finset.card_range n)
    (fun C hC => le_of_eq (hΦ C hC).1) hG hL hV

end ConnerydFrontier
