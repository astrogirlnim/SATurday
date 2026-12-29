import Theory.ProofComplexity.GaussHermCharPoly

/-!
# The resolvent sum of the comparison matrix: the top eigenvalue and the bulk sum

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file is the analytic half of the third
step of Appendix B of that paper, and the lower bound for the top eigenvalue of the deterministic
matrix from its second step. The Lean development here was written from the paper and the
published literature. It does not use, and is not derived from, the Lean code that accompanies
the paper.

With `S₁ = Σ 1 / (z - μ_k)` and `S₂ = Σ 1 / (z - μ_k)²` over the eigenvalues of `jMat n v`, the
identity `v (S₁² - S₂) - z S₁ + n = 0` and the bound `S₂ ≤ S₁ / (z - c)` for `μ_k ≤ c < z` give
everything here.

* `lam_jMat_zero_ge`: the top eigenvalue of `jMat n v` is at least `2 √v √n - 2 √v`. The paper
  uses a block test vector for the weaker `> 3/2`; the resolvent identity gives more with less
  work. `lam_jMat_zero_gt`: it exceeds `3/2` for `v = 1/n`, `n ≥ 17`.
* `res1_jMat_ge`: for `v = 1/n` and `z = 2 + 2η`, `S₁ ≥ n (1 - √(2 (η + 1/(4nη))))`.
* `gapSumM_ge`: if every sorted eigenvalue of `A` is within `η` of the corresponding one of
  `jMat n (1/n)` and the top eigenvalue of `A` is simple, the resolvent sum of `A` at its top
  eigenvalue is at least `1 / (λ₁ - λ₂) + n (1 - √(2 (η + 1/(4nη)))) - 1/η`.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), steps 2 and 3, session 4
-/

namespace GaussHerm

open Matrix Real

noncomputable section

section Res

variable {n : ℕ} (μ : Fin n → ℝ)

theorem res1_pos [NeZero n] {z : ℝ} (hz : ∀ k, μ k < z) : 0 < res1 μ z :=
  Finset.sum_pos (fun k _ => inv_pos.2 (sub_pos.2 (hz k))) Finset.univ_nonempty

theorem res2_le {z c : ℝ} (hc : ∀ k, μ k ≤ c) (hz : c < z) :
    res2 μ z ≤ res1 μ z * (z - c)⁻¹ := by
  unfold res1 res2
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : 0 < z - c := sub_pos.2 hz
  have h2 : z - c ≤ z - μ k := by linarith [hc k]
  rw [sq, mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h1 h2) (inv_pos.2 (h1.trans_le h2)).le

end Res

/-! ## The top eigenvalue of the comparison matrix -/

/-- The top eigenvalue of the comparison matrix is at least `2 √v √n - 2 √v`. -/
theorem lam_jMat_zero_ge {v : ℝ} (hv : 0 < v) (n : ℕ) [NeZero n] :
    2 * (√v * √n) - 2 * √v ≤ lam (jMat n v) 0 := by
  set μ := lam (jMat n v) with hμ
  set c := μ 0 with hc0
  set r := √v with hr
  set w := √(n : ℝ) with hw
  have hc : ∀ k, μ k ≤ c := fun k => lam_antitone _ (Fin.zero_le k)
  have hr0 : 0 < r := Real.sqrt_pos.2 hv
  have hvr : r * r = v := Real.mul_self_sqrt hv.le
  have hn : w * w = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hz : ∀ k, μ k < c + r := fun k => by linarith [hc k]
  have hid := resolvent_identity hv.le n hz
  rw [← hμ] at hid
  have h2 := res2_le μ hc (by linarith : c < c + r)
  have hS := res1_pos μ hz
  set S := res1 μ (c + r) with hSdef
  set S2 := res2 μ (c + r) with hS2def
  have hzc : c + r - c = r := by ring
  rw [hzc] at h2
  have h3 : v * S2 ≤ r * S := by
    calc v * S2 ≤ v * (S * r⁻¹) := mul_le_mul_of_nonneg_left h2 hv.le
      _ = r * S := by
        rw [← hvr]
        field_simp
  have hid' : r * r * S ^ 2 - v * S2 - (c + r) * S + w * w = 0 := by
    rw [hvr, hn]
    linarith
  have h4 : 2 * (r * w) * S ≤ (c + 2 * r) * S := by
    nlinarith [sq_nonneg (w - r * S)]
  have h5 := le_of_mul_le_mul_right h4 hS
  linarith

theorem sqrt_inv_mul_sqrt {n : ℕ} (hn : 0 < n) : √(1 / (n : ℝ)) * √(n : ℝ) = 1 := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_mul (by positivity), one_div, inv_mul_cancel₀ h.ne', Real.sqrt_one]

/-- In the paper's normalization the top eigenvalue of the comparison matrix exceeds `3/2`. -/
theorem lam_jMat_zero_gt (n : ℕ) [NeZero n] (hn : 17 ≤ n) :
    3 / 2 < lam (jMat n (1 / n)) 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := lam_jMat_zero_ge (v := 1 / (n : ℝ)) (by positivity) n
  rw [sqrt_inv_mul_sqrt (by omega)] at h
  have hs : √(1 / (n : ℝ)) < 1 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    rw [div_lt_iff₀ hn0]
    have : (17 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  linarith

/-! ## The bulk sum -/

theorem lam_jMat_le_two (n : ℕ) (k : Fin n) : lam (jMat n (1 / n)) k ≤ 2 := by
  have h := abs_lam_jMat_le n (v := 1 / (n : ℝ)) k
  rw [sqrt_inv_mul_sqrt (Fin.pos k)] at h
  linarith [le_abs_self (lam (jMat n (1 / n)) k)]

/-- The resolvent sum of the comparison matrix just above the edge:
`Σ 1 / (2 + 2η - μ_k) ≥ n (1 - √(2 (η + 1/(4nη))))`. -/
theorem res1_jMat_ge (n : ℕ) [NeZero n] {η : ℝ} (hη : 0 < η) :
    n * (1 - √(2 * (η + 1 / (4 * n * η)))) ≤ res1 (lam (jMat n (1 / n))) (2 + 2 * η) := by
  set μ := lam (jMat n (1 / n)) with hμ
  have hN : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set N : ℝ := (n : ℝ) with hNdef
  have hc : ∀ k, μ k ≤ 2 := lam_jMat_le_two n
  have hz : ∀ k, μ k < 2 + 2 * η := fun k => by linarith [hc k]
  have hid := resolvent_identity (v := 1 / N) (by positivity) n hz
  rw [← hμ] at hid
  have h2 := res2_le μ hc (by linarith : (2 : ℝ) < 2 + 2 * η)
  have hS := res1_pos μ hz
  set S := res1 μ (2 + 2 * η) with hSdef
  set S2 := res2 μ (2 + 2 * η) with hS2def
  have hzc : (2 : ℝ) + 2 * η - 2 = 2 * η := by ring
  rw [hzc] at h2
  set θ := η + 1 / (4 * N * η) with hθ
  have hθ0 : 0 < θ := by positivity
  -- the identity, cleared of the denominator
  have hid' : S ^ 2 - S2 - (2 + 2 * η) * N * S + N ^ 2 = 0 := by
    have : N * (1 / N * (S ^ 2 - S2) - (2 + 2 * η) * S + N) = 0 := by rw [hid, mul_zero]
    rw [← this]
    field_simp
  have hkey : (N - S) ^ 2 ≤ 2 * θ * (N * S) := by
    have e : 2 * θ * (N * S) = 2 * η * N * S + S * (2 * η)⁻¹ := by
      rw [hθ]
      field_simp
      ring
    rw [e]
    nlinarith
  by_cases hSN : N ≤ S
  · have : N * (1 - √(2 * θ)) ≤ N := by
      nlinarith [Real.sqrt_nonneg (2 * θ)]
    linarith
  · push Not at hSN
    have h1 : (N - S) ^ 2 ≤ 2 * θ * N ^ 2 := by
      nlinarith
    have h3 : N - S ≤ √(2 * θ) * N := by
      by_contra hcon
      push Not at hcon
      have hpos : 0 ≤ √(2 * θ) * N := by positivity
      have := mul_self_lt_mul_self hpos hcon
      have hsq : √(2 * θ) * √(2 * θ) = 2 * θ := Real.mul_self_sqrt (by positivity)
      nlinarith
    linarith

/-- The resolvent sum of a matrix whose sorted eigenvalues are all within `η` of those of the
comparison matrix, and whose top eigenvalue is simple. -/
theorem gapSumM_ge (n : ℕ) [NeZero n] (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η)
    {A : Matrix (Fin n) (Fin n) ℂ}
    (hnear : ∀ k, |lam A k - lam (jMat n (1 / n)) k| ≤ η)
    (hsimple : ∀ k : Fin n, k ≠ 0 → lam A k < topEig A) :
    (topEig A - lam A ⟨1, hn⟩)⁻¹ + n * (1 - √(2 * (η + 1 / (4 * n * η)))) - 1 / η
      ≤ gapSumM A := by
  set μ := lam (jMat n (1 / n)) with hμ
  set i1 : Fin n := ⟨1, hn⟩ with hi1
  set t := topEig A with ht
  have ht0 : t = lam A 0 := topEig_eq_lam A
  have hc : ∀ k, μ k ≤ 2 := lam_jMat_le_two n
  have hz : ∀ k, μ k < 2 + 2 * η := fun k => by linarith [hc k]
  have hi10 : i1 ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [hi1] at this
  have hbig : ∀ k, k ≠ 0 → (2 + 2 * η - μ k)⁻¹ ≤ (t - lam A k)⁻¹ := by
    intro k hk
    have h1 : 0 < t - lam A k := sub_pos.2 (hsimple k hk)
    have h2 := (abs_le.1 (hnear 0)).2
    have h3 := (abs_le.1 (hnear k)).1
    have h4 := hc 0
    exact inv_anti₀ h1 (by linarith)
  have hsmall : ∀ k, (2 + 2 * η - μ k)⁻¹ ≤ (2 * η)⁻¹ := fun k =>
    inv_anti₀ (by positivity) (by linarith [hc k])
  set g : Fin n → ℝ := fun k => (2 + 2 * η - μ k)⁻¹ - (if k = 0 then (2 * η)⁻¹ else 0)
    + (if k = i1 then (t - lam A i1)⁻¹ - (2 * η)⁻¹ else 0) with hg
  have hsum : ∑ k, g k = res1 μ (2 + 2 * η) - (2 * η)⁻¹ + ((t - lam A i1)⁻¹ - (2 * η)⁻¹) := by
    simp only [hg, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, res1]
  have hle : ∀ k, g k ≤ if lam A k < t then (t - lam A k)⁻¹ else 0 := by
    intro k
    by_cases hk0 : k = 0
    · have h1 : ¬(lam A k < t) := by rw [hk0, ht0]; exact lt_irrefl _
      have h2 : ¬((0 : Fin n) = i1) := fun h => hi10 h.symm
      simp only [hg, hk0, if_true, h2, if_false, add_zero]
      rw [← hk0, if_neg h1]
      linarith [hsmall k]
    · rw [if_pos (hsimple k hk0)]
      by_cases hk1 : k = i1
      · simp only [hg, hk1, hi10, if_true, if_false, sub_zero]
        linarith [hsmall i1]
      · simp only [hg, hk0, hk1, if_false, sub_zero, add_zero]
        exact hbig k hk0
  have hres := res1_jMat_ge n hη
  rw [← hμ] at hres
  have hfin : ∑ k, g k ≤ gapSumM A := Finset.sum_le_sum fun k _ => hle k
  rw [hsum] at hfin
  have e : (2 * η)⁻¹ + (2 * η)⁻¹ = 1 / η := by
    field_simp
    norm_num
  linarith

end

end GaussHerm
