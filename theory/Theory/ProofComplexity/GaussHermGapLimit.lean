import Theory.ProofComplexity.GaussHermGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The spectral estimates for all large sizes

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file states the outcome of Appendix B
of that paper in the form its Section 5 uses: for all large `n`, with probability close to one,
the Gaussian Hermitian matrix with entries of variance `1/n` has top eigenvalue at least `1`, all
eigenvalues at most `4` in absolute value, and a gap of more than `n^(-0.77)` between the top two
eigenvalues. The Lean development here was written from the paper and the published literature.
It does not use, and is not derived from, the Lean code that accompanies the paper.

The parameters are the paper's: `η = n^(-0.48)` for the distance to the comparison matrix, so
that `n √η = n^0.76`, `1/η = n^0.48` and `n η = n^0.52`.

* `tendsto_pow_mul_exp_neg_rpow`: `x^20 exp(-x^0.04 / 18) → 0`.
* `gap_bracket_le`: with these parameters the bracket of `gap_prob_le` is at most `4 n^0.76`.
* `spectral_estimates`: the statement above.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 5, session 4
-/

namespace GaussHerm

open MeasureTheory Matrix Real Filter Topology

noncomputable section

theorem tendsto_pow_mul_exp_neg_rpow :
    Tendsto (fun x : ℝ => x ^ 20 * exp (-(x ^ (0.04 : ℝ) / 18))) atTop (𝓝 0) := by
  have hy : Tendsto (fun x : ℝ => x ^ (0.04 : ℝ) / 18) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).atTop_div_const (by norm_num)
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 500).comp hy
  have h2 := h1.const_mul ((18 : ℝ) ^ 500)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  have e : (x ^ (0.04 : ℝ)) ^ 500 = x ^ 20 := by
    rw [← Real.rpow_natCast (x ^ (0.04 : ℝ)) 500, ← Real.rpow_mul hx.le]
    have : (0.04 : ℝ) * ((500 : ℕ) : ℝ) = ((20 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  rw [div_pow, e]
  field_simp

/-- The probability of the bad event in the paper's normalization. -/
theorem measureReal_farSet_le {n : ℕ} (hn0 : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (gaussHerm n (1 / n)).real (farSet n (1 / n) δ) ≤ tailP n δ := by
  have hv : (0 : ℝ) < 1 / n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    positivity
  have hsv : √(1 / (n : ℝ)) * (δ * √n) ≤ δ := by
    rw [mul_left_comm, sqrt_inv_mul_sqrt hn0, mul_one]
  exact gaussHerm_lam_near n hv hδ.le (by positivity) le_rfl hsv

section Params

variable {x : ℝ}

theorem rpow_mul_rpow (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx a b).symm

/-- The exponent in the tail bound: with `δ = x^(-0.48) / 3`, `δ² x = x^0.04 / 9`. -/
theorem delta_sq_mul (hx : 0 < x) : (x ^ (-0.48 : ℝ) / 3) ^ 2 * x = x ^ (0.04 : ℝ) / 9 := by
  have h : x ^ (-0.48 : ℝ) * x ^ (-0.48 : ℝ) * x ^ (1 : ℝ) = x ^ (0.04 : ℝ) := by
    rw [rpow_mul_rpow hx, rpow_mul_rpow hx]
    norm_num
  rw [Real.rpow_one] at h
  rw [← h]
  ring

/-- The tail bound with the paper's parameters. -/
theorem tailP_le {n : ℕ} (hn : 1 ≤ n) :
    tailP n ((n : ℝ) ^ (-0.48 : ℝ) / 3)
      ≤ 4 * ((n : ℝ) * exp (-((n : ℝ) ^ (0.04 : ℝ) / 18))) := by
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0 : ℝ) < n := by linarith
  set x : ℝ := (n : ℝ) with hxdef
  have hd := delta_sq_mul hx
  have hy0 : 0 ≤ x ^ (0.04 : ℝ) := Real.rpow_nonneg hx.le _
  unfold tailP
  rw [← hxdef]
  have e1 : -(x ^ (-0.48 : ℝ) / 3) ^ 2 / (2 * (1 / x)) = -(x ^ (0.04 : ℝ) / 18) := by
    have : -(x ^ (-0.48 : ℝ) / 3) ^ 2 / (2 * (1 / x))
        = -((x ^ (-0.48 : ℝ) / 3) ^ 2 * x) / 2 := by
      field_simp
    rw [this, hd]
    ring
  have e2 : (x ^ (-0.48 : ℝ) / 3 * √x) ^ 2 = x ^ (0.04 : ℝ) / 9 := by
    rw [mul_pow, Real.sq_sqrt hx.le, hd]
  rw [e1, e2]
  have h1 : exp (-(x ^ (0.04 : ℝ) / 9)) ≤ exp (-(x ^ (0.04 : ℝ) / 18)) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : ((n - 1 : ℕ) : ℝ) ≤ x := by
    rw [hxdef]
    exact_mod_cast Nat.sub_le n 1
  have hE : 0 < exp (-(x ^ (0.04 : ℝ) / 18)) := Real.exp_pos _
  have h4 : 2 * ((n - 1 : ℕ) : ℝ) * exp (-(x ^ (0.04 : ℝ) / 9))
      ≤ 2 * x * exp (-(x ^ (0.04 : ℝ) / 18)) :=
    mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by positivity)
  linarith

/-- With the paper's parameters the bracket of `gap_prob_le` is at most `4 x^0.76`, given that
the exponentially small term is small. -/
theorem gap_bracket_le (hx : 2 ≤ x) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : 4 * (x ^ 20 * exp (-(x ^ (0.04 : ℝ) / 18))) ≤ 1 / 2)
    (hTle : T ≤ 4 * (x * exp (-(x ^ (0.04 : ℝ) / 18)))) :
    3 / 2 * x * (x ^ (-0.48 : ℝ) / 3)
        + x * √(2 * (3 * (x ^ (-0.48 : ℝ) / 3) + 1 / (4 * x * (3 * (x ^ (-0.48 : ℝ) / 3)))))
        + 1 / (3 * (x ^ (-0.48 : ℝ) / 3)) + x * (1 + x ^ 7 / 4) * T + x ^ 6 / (2 * x ^ 7)
      ≤ 4 * x ^ (0.76 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set η := x ^ (-0.48 : ℝ) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hx0 _
  have e3 : 3 * (η / 3) = η := by ring
  rw [e3]
  set R := x ^ (0.76 : ℝ) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hx1 (by norm_num)
  -- the four polynomial terms
  have t1 : x * η ≤ R := by
    have : x ^ (1 : ℝ) * x ^ (-0.48 : ℝ) = x ^ (0.52 : ℝ) := by
      rw [rpow_mul_rpow hx0]
      norm_num
    rw [Real.rpow_one] at this
    rw [hη, this]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have t3 : 1 / η ≤ R := by
    have : 1 / η = x ^ (0.48 : ℝ) := by
      rw [hη, one_div, ← Real.rpow_neg hx0.le]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have t2 : x * √(2 * (η + 1 / (4 * x * η))) ≤ 1.6 * R := by
    have h1 : 1 / (x * η) ≤ η := by
      have e : 1 / (x * η) = x ^ (-0.52 : ℝ) := by
        have : x ^ (1 : ℝ) * x ^ (-0.48 : ℝ) = x ^ (0.52 : ℝ) := by
          rw [rpow_mul_rpow hx0]
          norm_num
        rw [Real.rpow_one] at this
        rw [hη, this, one_div, ← Real.rpow_neg hx0.le]
      rw [e, hη]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h2 : 2 * (η + 1 / (4 * x * η)) ≤ (1.6 * x ^ (-0.24 : ℝ)) ^ 2 := by
      have e : (1.6 * x ^ (-0.24 : ℝ)) ^ 2 = 2.56 * η := by
        have : x ^ (-0.24 : ℝ) * x ^ (-0.24 : ℝ) = x ^ (-0.48 : ℝ) := by
          rw [rpow_mul_rpow hx0]
          norm_num
        rw [mul_pow, sq (x ^ (-0.24 : ℝ)), this, hη]
        norm_num
      have e' : 1 / (4 * x * η) = 1 / (x * η) / 4 := by
        field_simp
      rw [e, e']
      linarith
    have h3 : √(2 * (η + 1 / (4 * x * η))) ≤ 1.6 * x ^ (-0.24 : ℝ) := by
      have hp : 0 ≤ 1.6 * x ^ (-0.24 : ℝ) := by
        have := Real.rpow_nonneg hx0.le (-0.24 : ℝ)
        positivity
      rw [← Real.sqrt_sq hp]
      exact Real.sqrt_le_sqrt h2
    have h4 : x * x ^ (-0.24 : ℝ) = R := by
      have : x ^ (1 : ℝ) * x ^ (-0.24 : ℝ) = x ^ (0.76 : ℝ) := by
        rw [rpow_mul_rpow hx0]
        norm_num
      rw [Real.rpow_one] at this
      rw [this]
    calc x * √(2 * (η + 1 / (4 * x * η))) ≤ x * (1.6 * x ^ (-0.24 : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 hx0.le
      _ = 1.6 * R := by rw [← h4]; ring
  have t5 : x ^ 6 / (2 * x ^ 7) ≤ 0.4 * R := by
    have : x ^ 6 / (2 * x ^ 7) = 1 / (2 * x) := by
      field_simp
    rw [this]
    have : 1 / (2 * x) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have t4 : x * (1 + x ^ 7 / 4) * T ≤ 0.5 * R := by
    have hx7 : 2 ≤ x ^ 7 := hx.trans (le_self_pow₀ hx1 (by norm_num))
    have h1 : x * (1 + x ^ 7 / 4) ≤ x ^ 8 := by
      have : x ^ 8 = x * x ^ 7 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
    have hE : 0 < exp (-(x ^ (0.04 : ℝ) / 18)) := Real.exp_pos _
    have h2 : x * (1 + x ^ 7 / 4) * T ≤ x ^ 8 * T := mul_le_mul_of_nonneg_right h1 hT0
    have h3 : x ^ 8 * T ≤ x ^ 8 * (4 * (x * exp (-(x ^ (0.04 : ℝ) / 18)))) :=
      mul_le_mul_of_nonneg_left hTle (by positivity)
    have h4 : x ^ 9 ≤ x ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
    have h5 : x ^ 9 * exp (-(x ^ (0.04 : ℝ) / 18)) ≤ x ^ 20 * exp (-(x ^ (0.04 : ℝ) / 18)) :=
      mul_le_mul_of_nonneg_right h4 hE.le
    have e : x ^ 8 * (4 * (x * exp (-(x ^ (0.04 : ℝ) / 18))))
        = 4 * (x ^ 9 * exp (-(x ^ (0.04 : ℝ) / 18))) := by ring
    rw [e] at h3
    linarith
  have e1 : 3 / 2 * x * (η / 3) = x * η / 2 := by ring
  have e4 : 1 / (3 * (η / 3)) = 1 / η := by rw [e3]
  rw [e1]
  linarith

end Params

/-- The spectral estimates of Section 5.2 of the paper, for all large `n`: outside an event of
probability at most `ε`, the Gaussian Hermitian matrix with entries of variance `1/n` has top
eigenvalue at least `1`, all eigenvalues at most `4` in absolute value, and a gap of more than
`n^(-0.77)` between its two largest eigenvalues. -/
theorem spectral_estimates {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      (gaussHerm n (1 / n)).real {A | ¬(1 ≤ topEig A ∧ (∀ k, |lam A k| ≤ 4)
        ∧ (n : ℝ) ^ (-0.77 : ℝ) < topEig A - lam A ⟨1, hn⟩)} ≤ ε := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : 0 < min (1 / 8) (ε / 8) := lt_min (by norm_num) (by positivity)
  have ev1 := ((tendsto_pow_mul_exp_neg_rpow.comp hcast).eventually_le_const hc)
  have ev2 := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.01)).comp hcast).eventually_le_const
    (by positivity : 0 < ε / 8))
  have ev3 := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.48)).comp hcast).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev1.and (ev2.and ev3)).and (eventually_ge_atTop 17))
  refine ⟨N, fun n hn hNn => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, h17⟩ := hN n hNn
  simp only [Function.comp] at h1 h2 h3
  haveI : NeZero n := ⟨by omega⟩
  have hx17 : (17 : ℝ) ≤ n := by exact_mod_cast h17
  have hx0 : (0 : ℝ) < n := by linarith
  set x : ℝ := (n : ℝ) with hxdef
  set E := exp (-(x ^ (0.04 : ℝ) / 18)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1a : x ^ 20 * E ≤ 1 / 8 := h1.trans (min_le_left _ _)
  have h1b : x ^ 20 * E ≤ ε / 8 := h1.trans (min_le_right _ _)
  set η := x ^ (-0.48 : ℝ) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hx0 _
  set δ := η / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  set γ := x ^ (-0.77 : ℝ) with hγ
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hx0 _
  set P := gaussHerm n (1 / n) with hP
  -- the two events
  have hfar : P.real (farSet n (1 / n) δ) ≤ tailP n δ := measureReal_farSet_le (by omega) hδ0
  have htail : tailP n δ ≤ 4 * (x * E) := tailP_le (by omega)
  have hxE : x * E ≤ x ^ 20 * E :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by norm_num)) hE0.le
  have hgap := gap_prob_le (n := n) hn hδ0 (by positivity : (0 : ℝ) < x ^ 7) hγ0
  have hbr := gap_bracket_le (x := x) (by linarith) (tailP_nonneg n δ)
    (show 4 * (x ^ 20 * E) ≤ 1 / 2 by linarith) htail
  rw [← hη, ← hδ] at hbr
  have hgap' : P.real {A | topEig A - lam A ⟨1, hn⟩ ≤ γ} ≤ 4 * x ^ (-0.01 : ℝ) := by
    refine hgap.trans ?_
    have e : γ * (4 * x ^ (0.76 : ℝ)) = 4 * x ^ (-0.01 : ℝ) := by
      have : x ^ (-0.77 : ℝ) * x ^ (0.76 : ℝ) = x ^ (-0.01 : ℝ) := by
        rw [rpow_mul_rpow hx0]
        norm_num
      rw [hγ, ← this]
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left hbr hγ0.le
  -- the complement of the good event is inside the union of the two
  have hsub : {A : Matrix (Fin n) (Fin n) ℂ | ¬(1 ≤ topEig A ∧ (∀ k, |lam A k| ≤ 4)
      ∧ γ < topEig A - lam A ⟨1, hn⟩)}
      ⊆ farSet n (1 / n) δ ∪ {A | topEig A - lam A ⟨1, hn⟩ ≤ γ} := by
    intro A hA
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hnf, hng⟩ := hcon
    have hnear : ∀ k, |lam A k - lam (jMat n (1 / n)) k| ≤ η := by
      intro k
      by_contra h
      refine hnf ⟨k, ?_⟩
      have : 3 * δ = η := by rw [hδ]; ring
      rw [this]
      exact not_le.1 h
    refine hA ⟨?_, fun k => ?_, not_le.1 hng⟩
    · rw [topEig_eq_lam]
      have h4 := (abs_le.1 (hnear 0)).1
      have h5 := lam_jMat_zero_gt n h17
      linarith
    · have h4 := abs_le.1 (hnear k)
      have h5 := lam_jMat_le_two n k
      have h6 := abs_lam_jMat_le n (v := 1 / (n : ℝ)) k
      rw [sqrt_inv_mul_sqrt (by omega)] at h6
      have h7 := abs_le.1 h6
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2, h7.1, h7.2]
  calc P.real {A | ¬(1 ≤ topEig A ∧ (∀ k, |lam A k| ≤ 4) ∧ γ < topEig A - lam A ⟨1, hn⟩)}
      ≤ P.real (farSet n (1 / n) δ ∪ {A | topEig A - lam A ⟨1, hn⟩ ≤ γ}) := measureReal_mono hsub
    _ ≤ P.real (farSet n (1 / n) δ) + P.real {A | topEig A - lam A ⟨1, hn⟩ ≤ γ} :=
        measureReal_union_le _ _
    _ ≤ ε := by linarith

end

end GaussHerm
