import Theory.ProofComplexity.GaussHermBulk

/-!
# The gap between the top two eigenvalues of the Gaussian Hermitian matrix

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file carries out the end of the second
step of Appendix B of that paper (the expected top eigenvalue) and its fifth step (subtract the
bulk sum from the expected resolvent sum, then Markov's inequality), with explicit error terms.
The Lean development here was written from the paper and the published literature. It does not
use, and is not derived from, the Lean code that accompanies the paper.

* `integral_norm_sq_stdGaussian`: `E ‖x‖² = dim` for a standard Gaussian vector.
* `integral_topEig_le`: `E λ₁ ≤ 2 √v √n + 3δ + (K/2) p + C / (2K)` for every `K > 0`, with `p`
  the bound of `gaussHerm_lam_near` for the bad event and `C` a crude bound for `E λ₁²`.
* `integrable_gapSumM`: the resolvent sum is integrable, and `2 v E Σ ≤ max (E λ₁) 0`.
* `gap_prob_le`: for `v = 1/n` and all `δ, K, γ > 0`,
  `P(λ₁ - λ₂ ≤ γ) ≤ γ (3nδ/2 + n √(2 (3δ + 1/(12nδ))) + 1/(3δ) + n (1 + K/4) p + n⁶ / (2K))`.
  With `δ = n^(-0.48) / 3` the bracket is `O(n^0.76)` once `n` is so large that the exponentially
  small `p = tailP n δ` beats the polynomial factors.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), steps 2 and 5, session 4
-/

namespace GaussHerm

open MeasureTheory ProbabilityTheory Matrix Real
open scoped RealInnerProductSpace

noncomputable section

/-! ## The second moment of the norm -/

section Std

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `E ‖x‖²` is the dimension, for a standard Gaussian vector `x`. -/
theorem integral_norm_sq_stdGaussian :
    Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) ∧
      ∫ x, ‖x‖ ^ 2 ∂(stdGaussian E) = Module.finrank ℝ E := by
  set b := stdOrthonormalBasis ℝ E with hb
  have e : (fun x : E => ‖x‖ ^ 2) = fun x => ∑ i, ⟪b i, x⟫ ^ 2 := by
    funext x
    exact (b.sum_sq_inner_right x).symm
  rw [e]
  refine ⟨integrable_finset_sum _ fun i _ => (integral_inner_sq (b i)).1, ?_⟩
  rw [integral_finset_sum _ fun i _ => (integral_inner_sq (b i)).1]
  simp [(integral_inner_sq _).2]

end Std

theorem finrank_gin (n : ℕ) : Module.finrank ℝ (Gin n) = 2 * (n * n) := by
  rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]

/-! ## The expected top eigenvalue -/

section Mean

set_option backward.isDefEq.respectTransparency false

/-- The event that some sorted eigenvalue is far from that of the comparison matrix. -/
def farSet (n : ℕ) (v δ : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ k : Fin n, 3 * δ < |lam A k - lam (jMat n v) k|}

theorem measurableSet_farSet (n : ℕ) (v δ : ℝ) : MeasurableSet (farSet n v δ) := by
  have : farSet n v δ = ⋃ k : Fin n, {A | 3 * δ < |lam A k - lam (jMat n v) k|} := by
    ext A
    simp [farSet]
  rw [this]
  exact MeasurableSet.iUnion fun k => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_lam k).sub measurable_const))

/-- The expected top eigenvalue: at most the edge `2 √v √n`, plus `3δ`, plus the contribution of
the bad event, for every `K > 0`. -/
theorem integral_topEig_le (n : ℕ) [NeZero n] {v s t δ K : ℝ} (hv : 0 < v) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hsδ : s ≤ δ) (htδ : √v * t ≤ δ) (hK : 0 < K) :
    ∫ A, topEig A ∂(gaussHerm n v) ≤ 2 * (√v * √n) + 3 * δ
      + K / 2 * (2 * n * exp (-s ^ 2 / (2 * v)) + 2 * ((n - 1 : ℕ) : ℝ) * exp (-t ^ 2))
      + lamC n v ^ 2 * (Module.finrank ℝ (Gin n)) / (2 * K) := by
  have hBm := measurableSet_farSet n v δ
  have hPB : (gaussHerm n v).real (farSet n v δ) ≤ _ := gaussHerm_lam_near n hv hs ht hsδ htδ
  have hδ : 0 ≤ δ := hs.trans hsδ
  set c := 2 * (√v * √n) with hcdef
  have hc : 0 ≤ c := by positivity
  set B' : Set (Gin n) := hermOf v ⁻¹' farSet n v δ with hB'
  have hB'm : MeasurableSet B' := measurable_hermOf v hBm
  have hPB' : (stdGaussian (Gin n)).real B' = (gaussHerm n v).real (farSet n v δ) := by
    unfold gaussHerm
    rw [map_measureReal_apply (measurable_hermOf v) hBm]
  have hpt : ∀ x : Gin n, lamTop v x
      ≤ (c + 3 * δ) + B'.indicator (fun _ => K / 2) x + lamC n v ^ 2 / (2 * K) * ‖x‖ ^ 2 := by
    intro x
    have hsq : lamTop v x ^ 2 / (2 * K) ≤ lamC n v ^ 2 / (2 * K) * ‖x‖ ^ 2 := by
      have h1 := abs_lamTop_le v x
      have h2 : lamTop v x ^ 2 ≤ (lamC n v * ‖x‖) ^ 2 :=
        sq_le_sq' (by linarith [neg_abs_le (lamTop v x)]) (le_trans (le_abs_self _) h1)
      rw [div_mul_eq_mul_div, ← mul_pow]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    by_cases hx : x ∈ B'
    · rw [Set.indicator_of_mem hx]
      have h3 : lamTop v x ≤ K / 2 + lamTop v x ^ 2 / (2 * K) := by
        rw [← sub_nonneg]
        have : K / 2 + lamTop v x ^ 2 / (2 * K) - lamTop v x = (lamTop v x - K) ^ 2 / (2 * K) := by
          field_simp
          ring
        rw [this]
        positivity
      linarith
    · rw [Set.indicator_of_notMem hx]
      have hx' : ∀ k, |lam (hermOf v x) k - lam (jMat n v) k| ≤ 3 * δ := by
        intro k
        by_contra h
        exact hx ⟨k, not_le.1 h⟩
      have h4 : lamTop v x ≤ c + 3 * δ := by
        show topEig (hermOf v x) ≤ _
        rw [topEig_eq_lam]
        have h5 := (abs_le.1 (hx' 0)).2
        have h6 := abs_lam_jMat_le n (v := v) 0
        linarith [le_abs_self (lam (jMat n v) 0)]
      have : 0 ≤ lamTop v x ^ 2 / (2 * K) := by positivity
      linarith
  have hnsq := integral_norm_sq_stdGaussian (E := Gin n)
  have hi1 : Integrable (fun x : Gin n => (c + 3 * δ) + B'.indicator (fun _ => K / 2) x)
      (stdGaussian (Gin n)) :=
    (integrable_const _).add ((integrable_const _).indicator hB'm)
  have hi2 : Integrable (fun x : Gin n => lamC n v ^ 2 / (2 * K) * ‖x‖ ^ 2)
      (stdGaussian (Gin n)) := hnsq.1.const_mul _
  have h : ∫ x, lamTop v x ∂(stdGaussian (Gin n))
      ≤ ∫ x, ((c + 3 * δ) + B'.indicator (fun _ => K / 2) x
        + lamC n v ^ 2 / (2 * K) * ‖x‖ ^ 2) ∂(stdGaussian (Gin n)) :=
    integral_mono (integrable_lamTop v) (hi1.add hi2) hpt
  have e1 : ∫ A, topEig A ∂(gaussHerm n v) = ∫ x, lamTop v x ∂(stdGaussian (Gin n)) := by
    unfold gaussHerm
    rw [integral_map (measurable_hermOf v).aemeasurable measurable_topEig.aestronglyMeasurable]
    rfl
  rw [e1]
  refine h.trans ?_
  rw [integral_add hi1 hi2, integral_add (integrable_const _)
    ((integrable_const _).indicator hB'm), integral_const, integral_indicator_const _ hB'm,
    integral_const_mul, hnsq.2, hPB']
  simp only [probReal_univ, smul_eq_mul]
  have h7 : (gaussHerm n v).real (farSet n v δ) * (K / 2)
      ≤ K / 2 * (2 * n * exp (-s ^ 2 / (2 * v)) + 2 * ((n - 1 : ℕ) : ℝ) * exp (-t ^ 2)) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hPB (by positivity)
  have h8 : lamC n v ^ 2 / (2 * K) * (Module.finrank ℝ (Gin n) : ℝ)
      = lamC n v ^ 2 * (Module.finrank ℝ (Gin n)) / (2 * K) := by ring
  linarith

end Mean

/-! ## The resolvent sum is integrable -/

section Gap

variable {n : ℕ}

theorem gapSumM_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ gapSumM A := by
  unfold gapSumM
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs with h
  · exact (inv_pos.2 (sub_pos.2 h)).le
  · exact le_rfl

variable [NeZero n]

theorem integrable_gapSumM {v : ℝ} (hv : 0 < v) :
    Integrable (gapSumM (n := n)) (gaussHerm n v) ∧
      2 * v * ∫ A, gapSumM A ∂(gaussHerm n v) ≤ max (∫ A, topEig A ∂(gaussHerm n v)) 0 := by
  have h := lintegral_gapSumM_le (n := n) hv.le
  have hm : Measurable fun A : Matrix (Fin n) (Fin n) ℂ => 2 * v * gapSumM A :=
    measurable_gapSumM.const_mul _
  have h0 : ∀ A : Matrix (Fin n) (Fin n) ℂ, 0 ≤ 2 * v * gapSumM A := fun A =>
    mul_nonneg (by positivity) (gapSumM_nonneg A)
  have hfin : ∫⁻ A, ENNReal.ofReal (2 * v * gapSumM A) ∂(gaussHerm n v) < ⊤ :=
    h.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun A : Matrix (Fin n) (Fin n) ℂ => 2 * v * gapSumM A)
      (gaussHerm n v) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 hfin⟩
  constructor
  · have := hint.const_mul (2 * v)⁻¹
    refine this.congr (ae_of_all _ fun A => ?_)
    field_simp
  · rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0)
      hm.aestronglyMeasurable, ← ENNReal.toReal_ofReal']
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-! ## The gap -/

/-- The bound of `gaussHerm_lam_near` in the paper's normalization `v = 1/n`, with `s = δ` and
`t = δ √n`. -/
def tailP (n : ℕ) (δ : ℝ) : ℝ :=
  2 * n * exp (-δ ^ 2 / (2 * (1 / (n : ℝ)))) + 2 * ((n - 1 : ℕ) : ℝ) * exp (-(δ * √n) ^ 2)

theorem tailP_nonneg (n : ℕ) (δ : ℝ) : 0 ≤ tailP n δ := by
  unfold tailP
  positivity

/-- The gap between the top two eigenvalues, with explicit error terms: for the Gaussian Hermitian
matrix with entries of variance `1/n`, and all `δ, K, γ > 0`. -/
theorem gap_prob_le (hn : 2 ≤ n) {δ K γ : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hγ : 0 < γ) :
    (gaussHerm n (1 / n)).real {A | topEig A - lam A ⟨1, hn⟩ ≤ γ}
      ≤ γ * (3 / 2 * n * δ + n * √(2 * (3 * δ + 1 / (4 * n * (3 * δ)))) + 1 / (3 * δ)
          + n * (1 + K / 4) * tailP n δ + n ^ 6 / (2 * K)) := by
  have hn0 : 0 < n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn0
  have hv : (0 : ℝ) < 1 / n := by positivity
  set P := gaussHerm n (1 / n) with hP
  set i1 : Fin n := ⟨1, hn⟩ with hi1
  have hi10 : i1 ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [hi1] at this
  set η := 3 * δ with hη
  have hη0 : 0 < η := by positivity
  set rt := √(2 * (η + 1 / (4 * n * η))) with hrt
  have hrt0 : 0 ≤ rt := Real.sqrt_nonneg _
  set L := n * (1 - rt) - 1 / η with hL
  have hLn : L ≤ n := by
    have : 0 < 1 / η := by positivity
    nlinarith
  -- the bad event
  set B := farSet n (1 / n) δ with hB
  have hBm : MeasurableSet B := measurableSet_farSet n _ δ
  have hsv : √(1 / (n : ℝ)) * (δ * √n) ≤ δ := by
    rw [mul_left_comm, sqrt_inv_mul_sqrt hn0, mul_one]
  have hPB : P.real B ≤ tailP n δ :=
    gaussHerm_lam_near n hv hδ.le (by positivity) le_rfl hsv
  have hPB0 : 0 ≤ P.real B := measureReal_nonneg
  -- the expected top eigenvalue
  have hE := integral_topEig_le n hv hδ.le (by positivity : 0 ≤ δ * √(n : ℝ)) le_rfl hsv hK
  rw [sqrt_inv_mul_sqrt hn0, finrank_gin] at hE
  have hlamC : lamC n (1 / n) ^ 2 = (n : ℝ) ^ 3 := by
    unfold lamC
    have : √(1 / (n : ℝ)) ^ 2 = 1 / n := Real.sq_sqrt hv.le
    rw [mul_pow, mul_pow, this]
    field_simp
  rw [hlamC] at hE
  have hE' : max (∫ A, topEig A ∂P) 0
      ≤ 2 + 3 * δ + K / 2 * tailP n δ + (n : ℝ) ^ 5 / K := by
    have e : (n : ℝ) ^ 3 * ((2 * (n * n) : ℕ) : ℝ) / (2 * K) = (n : ℝ) ^ 5 / K := by
      push_cast
      field_simp
    rw [e] at hE
    refine max_le ?_ ?_
    · have : (2 : ℝ) * 1 = 2 := by norm_num
      rw [this] at hE
      exact hE
    · have := tailP_nonneg n δ
      positivity
  -- the term of the resolvent sum that belongs to the second eigenvalue
  set Xp : Matrix (Fin n) (Fin n) ℂ → ℝ :=
    fun A => if lam A i1 < topEig A then (topEig A - lam A i1)⁻¹ else 0 with hXp
  have hXm : Measurable Xp :=
    Measurable.ite (measurableSet_lt (measurable_lam i1) measurable_topEig)
      (measurable_topEig.sub (measurable_lam i1)).inv measurable_const
  have hX0 : ∀ A, 0 ≤ Xp A := by
    intro A
    simp only [hXp]
    split_ifs with h
    · exact (inv_pos.2 (sub_pos.2 h)).le
    · exact le_rfl
  have hXle : ∀ A, Xp A ≤ gapSumM A := by
    intro A
    unfold gapSumM
    refine Finset.single_le_sum (f := fun k => if lam A k < topEig A
      then (topEig A - lam A k)⁻¹ else 0) (fun k _ => ?_) (Finset.mem_univ i1)
    beta_reduce
    split_ifs with h
    · exact (inv_pos.2 (sub_pos.2 h)).le
    · exact le_rfl
  obtain ⟨hGint, hGle⟩ := integrable_gapSumM (n := n) hv
  have hXint : Integrable Xp P :=
    hGint.mono' hXm.aestronglyMeasurable (ae_of_all _ fun A => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX0 A)]
      exact hXle A)
  have hsimple := ae_lam_lt_topEig (n := n) hv
  have hae : ∀ᵐ A ∂P, Xp A + Bᶜ.indicator (fun _ => L) A ≤ gapSumM A := by
    filter_upwards [hsimple] with A hA
    by_cases hAB : A ∈ B
    · rw [Set.indicator_of_notMem (by simpa using hAB), add_zero]
      exact hXle A
    · rw [Set.indicator_of_mem (by simpa using hAB)]
      have hnear : ∀ k, |lam A k - lam (jMat n (1 / n)) k| ≤ η := by
        intro k
        by_contra h
        exact hAB ⟨k, not_le.1 h⟩
      have h1 := gapSumM_ge n hn hη0 hnear hA
      simp only [hXp]
      rw [if_pos (hA i1 hi10)]
      linarith
  have hIint : Integrable (Bᶜ.indicator fun _ : Matrix (Fin n) (Fin n) ℂ => L) P :=
    (integrable_const _).indicator hBm.compl
  have h1 : ∫ A, (Xp A + Bᶜ.indicator (fun _ => L) A) ∂P ≤ ∫ A, gapSumM A ∂P :=
    integral_mono_ae (hXint.add hIint) hGint hae
  rw [integral_add hXint hIint, integral_indicator_const _ hBm.compl, measureReal_compl hBm,
    probReal_univ, smul_eq_mul] at h1
  -- the expectation of the reciprocal gap
  have hXbound : ∫ A, Xp A ∂P ≤ 3 / 2 * n * δ + n * rt + 1 / η
      + n * (1 + K / 4) * tailP n δ + n ^ 6 / (2 * K) := by
    have h2 : L * P.real B ≤ n * tailP n δ :=
      (mul_le_mul_of_nonneg_right hLn hPB0).trans (mul_le_mul_of_nonneg_left hPB hN.le)
    have h3 : ∫ A, gapSumM A ∂P ≤ n / 2 * (2 + 3 * δ + K / 2 * tailP n δ + (n : ℝ) ^ 5 / K) := by
      have h4 := hGle.trans hE'
      have e : ∫ A, gapSumM A ∂P = n / 2 * (2 * (1 / n) * ∫ A, gapSumM A ∂P) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have e2 : n / 2 * (2 + 3 * δ + K / 2 * tailP n δ + (n : ℝ) ^ 5 / K)
        = n + 3 / 2 * n * δ + n * (K / 4) * tailP n δ + n ^ 6 / (2 * K) := by
      field_simp
      ring
    rw [e2] at h3
    have e3 : (1 - P.real B) * L = L - L * P.real B := by ring
    rw [e3] at h1
    rw [hL] at h1 h2
    linarith
  -- Markov's inequality
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ hX0) hXint (1 / γ)
  have hsub : P.real {A | topEig A - lam A i1 ≤ γ} ≤ P.real {A | 1 / γ ≤ Xp A} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsimple] with A hA
    intro hAγ
    have hpos : 0 < topEig A - lam A i1 := sub_pos.2 (hA i1 hi10)
    show 1 / γ ≤ Xp A
    simp only [hXp]
    rw [if_pos (hA i1 hi10), one_div]
    exact inv_anti₀ hpos hAγ
  have hfinal : P.real {A | topEig A - lam A i1 ≤ γ} ≤ γ * ∫ A, Xp A ∂P := by
    have h5 : 1 / γ * P.real {A | topEig A - lam A i1 ≤ γ} ≤ ∫ A, Xp A ∂P :=
      (mul_le_mul_of_nonneg_left hsub (by positivity)).trans hmark
    have e : P.real {A | topEig A - lam A i1 ≤ γ}
        = γ * (1 / γ * P.real {A | topEig A - lam A i1 ≤ γ}) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h5 hγ.le
  exact hfinal.trans (mul_le_mul_of_nonneg_left hXbound hγ.le)

end Gap

end

end GaussHerm
