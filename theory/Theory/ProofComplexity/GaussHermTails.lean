import Theory.ProofComplexity.GaussHermTridiag
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic

/-!
# Tail bounds for the entries of the tridiagonal form

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file proves the two tail bounds quoted
in the tridiagonalization paragraph of Appendix B of that paper. The Lean development here was
written from the paper and the published literature (the Chernoff bound for a chi-square variable
is textbook material). It does not use, and is not derived from, the Lean code that accompanies
the paper.

* `gaussianReal_abs_tail`: `P(|N(0, v)| ≥ s) ≤ 2 exp(-s² / (2v))`.
* `stdGaussian_norm_tail`: for a standard Gaussian vector `g` of `ℂ^m`,
  `P(|‖g‖/√2 - √m| ≥ t) ≤ 2 exp(-t²)`.
* `tdDiag_tail`, `tdOff_tail`: the same for the entries of the tridiagonal form.

The second bound is the Chernoff bound for `‖g‖²/2`, whose moment generating function is
`(1 - λ)^(-m)` (`mgf_half_norm_sq`), with the parameter `λ = 1 - m/a` at the level `a`, and the
inequality `1 + x ≤ exp x`.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 1, session 2
-/

namespace GaussHerm

open MeasureTheory ProbabilityTheory WithLp Real
open scoped NNReal

noncomputable section

/-! ## The real Gaussian -/

/-- Two-sided tail of a centered real Gaussian. -/
theorem gaussianReal_abs_tail (v : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal 0 v).real {x | s ≤ |x|} ≤ 2 * exp (-s ^ 2 / (2 * v)) := by
  by_cases hv : v = 0
  · subst hv
    have h1 : (gaussianReal 0 (0 : ℝ≥0)).real {x | s ≤ |x|} ≤ 1 := measureReal_le_one
    simpa using h1.trans (by norm_num)
  have hv' : (0 : ℝ) < v := by positivity
  have hup : (gaussianReal 0 v).real {x | s ≤ x} ≤ exp (-s ^ 2 / (2 * v)) := by
    have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := fun x => x) s
      (t := s / v) (by positivity) (integrable_exp_mul_gaussianReal _)
    rw [mgf_fun_id_gaussianReal] at h
    refine h.trans_eq ?_
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have hlo : (gaussianReal 0 v).real {x | x ≤ -s} ≤ exp (-s ^ 2 / (2 * v)) := by
    have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := fun x => x) (-s)
      (t := -(s / v)) (by simp; positivity) (integrable_exp_mul_gaussianReal _)
    rw [mgf_fun_id_gaussianReal] at h
    refine h.trans_eq ?_
    rw [← exp_add]
    congr 1
    field_simp
    ring
  calc (gaussianReal 0 v).real {x | s ≤ |x|}
      ≤ (gaussianReal 0 v).real ({x | s ≤ x} ∪ {x | x ≤ -s}) := by
        refine measureReal_mono (fun x hx => ?_)
        rcases le_abs.1 (show s ≤ |x| from hx) with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa using (neg_le_neg h))
    _ ≤ (gaussianReal 0 v).real {x | s ≤ x} + (gaussianReal 0 v).real {x | x ≤ -s} :=
        measureReal_union_le _ _
    _ ≤ 2 * exp (-s ^ 2 / (2 * v)) := by linarith

/-! ## The moment generating function of the squared norm -/

theorem integral_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    ∫ x, exp (a * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by simp)]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • exp (a * x ^ 2)
      = (√(2 * π))⁻¹ * exp (-(1 / 2 - a) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian]
  have h1 : π / (1 / 2 - a) = (2 * π) / (1 - 2 * a) := by
    have : (1 : ℝ) / 2 - a ≠ 0 := by linarith
    have : (1 : ℝ) - 2 * a ≠ 0 := by linarith
    field_simp
  have h2 : (0 : ℝ) < √(2 * π) := by positivity
  rw [h1, sqrt_div (by positivity)]
  field_simp

theorem integrable_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : ℝ => exp (a * x ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have h0 := integral_exp_mul_sq_gaussianReal ha
  rw [integral_undef h] at h0
  have : (0 : ℝ) < (√(1 - 2 * a))⁻¹ := by
    have : (0 : ℝ) < 1 - 2 * a := by linarith
    positivity
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_exp_mul_norm_sq {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : E => exp (a * ‖x‖ ^ 2)) (stdGaussian E) ∧
      ∫ x, exp (a * ‖x‖ ^ 2) ∂(stdGaussian E)
        = (√(1 - 2 * a))⁻¹ ^ Module.finrank ℝ E := by
  set b := stdOrthonormalBasis ℝ E
  have hmeas : Measurable (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • b i) := by
    fun_prop
  have hfun : ∀ x : Fin (Module.finrank ℝ E) → ℝ,
      exp (a * ‖∑ i, x i • b i‖ ^ 2) = ∏ i, exp (a * x i ^ 2) := by
    intro x
    have h1 : ∑ i, x i • b i = b.repr.symm (toLp 2 x) := b.sum_repr_symm (toLp 2 x)
    rw [h1, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      exp_sum]
  have hcont : Continuous (fun x : E => exp (a * ‖x‖ ^ 2)) := by fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  constructor
  · rw [integrable_map_measure hcont.aestronglyMeasurable hmeas.aemeasurable]
    simp only [Function.comp_def, hfun]
    exact Integrable.fintype_prod (fun _ => integrable_exp_mul_sq_gaussianReal ha)
  · rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
    simp only [hfun]
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin (Module.finrank ℝ E)) (y : ℝ) => exp (a * y ^ 2))]
    simp [integral_exp_mul_sq_gaussianReal ha]

/-- The moment generating function of `‖g‖² / 2`, `g` a standard Gaussian vector of `ℂ^m`. -/
theorem mgf_half_norm_sq (m : ℕ) {l : ℝ} (hl : l < 1) :
    Integrable (fun g : EuclideanSpace ℂ (Fin m) => exp (l * (‖g‖ ^ 2 / 2)))
        (stdGaussian (EuclideanSpace ℂ (Fin m))) ∧
      mgf (fun g : EuclideanSpace ℂ (Fin m) => ‖g‖ ^ 2 / 2)
        (stdGaussian (EuclideanSpace ℂ (Fin m))) l = ((1 - l)⁻¹) ^ m := by
  have h := stdGaussian_exp_mul_norm_sq (E := EuclideanSpace ℂ (Fin m)) (a := l / 2)
    (by linarith)
  have hfun : (fun g : EuclideanSpace ℂ (Fin m) => exp (l * (‖g‖ ^ 2 / 2)))
      = fun g => exp (l / 2 * ‖g‖ ^ 2) := by
    funext g
    congr 1
    ring
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2 * m := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  refine ⟨hfun ▸ h.1, ?_⟩
  have hpos : (0 : ℝ) ≤ 1 - l := by linarith
  rw [mgf, hfun, h.2, hdim, pow_mul, inv_pow, sq_sqrt (by linarith)]
  congr 2
  ring

/-! ## The norm of a standard complex Gaussian vector -/

/-- Upper tail: `P(‖g‖/√2 ≥ √m + t) ≤ exp(-t²)`. -/
theorem stdGaussian_norm_upper_tail {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℂ (Fin m))).real {g | √m + t ≤ invSqrt2 * ‖g‖}
      ≤ exp (-t ^ 2) := by
  set s : ℝ := √m with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hms : (m : ℝ) = s ^ 2 := (sq_sqrt (Nat.cast_nonneg m)).symm
  set a : ℝ := (s + t) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hma : (m : ℝ) ≤ a := by rw [hms, ha]; nlinarith
  set l : ℝ := 1 - m / a with hl
  have hl0 : 0 ≤ l := by
    rw [hl, sub_nonneg, div_le_one ha0]
    exact hma
  have hl1 : l < 1 := by
    rw [hl]
    have : 0 < (m : ℝ) / a := by positivity
    linarith
  obtain ⟨hint, hmgf⟩ := mgf_half_norm_sq m hl1
  have hch := measure_ge_le_exp_mul_mgf (μ := stdGaussian (EuclideanSpace ℂ (Fin m)))
    (X := fun g : EuclideanSpace ℂ (Fin m) => ‖g‖ ^ 2 / 2) a hl0 hint
  rw [hmgf] at hch
  have hsub : {g : EuclideanSpace ℂ (Fin m) | s + t ≤ invSqrt2 * ‖g‖}
      ⊆ {g | a ≤ ‖g‖ ^ 2 / 2} := by
    intro g hg
    have h2 : (s + t) ^ 2 ≤ (invSqrt2 * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hg 2
    have h3 : (invSqrt2 * ‖g‖) ^ 2 = ‖g‖ ^ 2 / 2 := by
      rw [mul_pow, sq invSqrt2, invSqrt2_mul_self]
      ring
    show a ≤ ‖g‖ ^ 2 / 2
    rw [ha, ← h3]
    exact h2
  refine (measureReal_mono hsub).trans (hch.trans ?_)
  have hinv : (1 - l)⁻¹ ≤ exp (2 * t / s) := by
    have h1 : (1 - l)⁻¹ = (1 + t / s) ^ 2 := by
      rw [hl, ha, hms]
      field_simp
      ring
    have h2 : 1 + t / s ≤ exp (t / s) := by linarith [add_one_le_exp (t / s)]
    have h3 : (1 + t / s) ^ 2 ≤ exp (t / s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [h1]
    refine h3.trans_eq ?_
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow : ((1 - l)⁻¹) ^ m ≤ exp (m * (2 * t / s)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hinv m
  calc exp (-l * a) * ((1 - l)⁻¹) ^ m ≤ exp (-l * a) * exp (m * (2 * t / s)) := by gcongr
    _ = exp (-t ^ 2) := by
      rw [← exp_add]
      congr 1
      rw [hl, ha, hms]
      field_simp
      ring

/-- Lower tail: `P(‖g‖/√2 ≤ √m - t) ≤ exp(-t²)` for `t > 0`. -/
theorem stdGaussian_norm_lower_tail {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    (stdGaussian (EuclideanSpace ℂ (Fin m))).real {g | invSqrt2 * ‖g‖ ≤ √m - t}
      ≤ exp (-t ^ 2) := by
  set s : ℝ := √m with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hms : (m : ℝ) = s ^ 2 := (sq_sqrt (Nat.cast_nonneg m)).symm
  rcases lt_trichotomy s t with hst | hst | hst
  · -- the event is empty
    have hempty : {g : EuclideanSpace ℂ (Fin m) | invSqrt2 * ‖g‖ ≤ s - t} = ∅ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have : 0 ≤ invSqrt2 * ‖g‖ := mul_nonneg invSqrt2_nonneg (norm_nonneg _)
      linarith
    rw [hempty]
    simp [(exp_pos _).le]
  · -- `t = √m`: Chernoff with parameter `-2`
    obtain ⟨hint, hmgf⟩ := mgf_half_norm_sq m (l := -2) (by norm_num)
    have hch := measure_le_le_exp_mul_mgf (μ := stdGaussian (EuclideanSpace ℂ (Fin m)))
      (X := fun g : EuclideanSpace ℂ (Fin m) => ‖g‖ ^ 2 / 2) 0 (t := -2) (by norm_num) hint
    rw [hmgf] at hch
    have hsub : {g : EuclideanSpace ℂ (Fin m) | invSqrt2 * ‖g‖ ≤ s - t}
        ⊆ {g | ‖g‖ ^ 2 / 2 ≤ 0} := by
      intro g hg
      have h0 : 0 ≤ invSqrt2 * ‖g‖ := mul_nonneg invSqrt2_nonneg (norm_nonneg _)
      have h1 : invSqrt2 * ‖g‖ = 0 := le_antisymm (by simpa [hst] using hg) h0
      have h3 : (invSqrt2 * ‖g‖) ^ 2 = ‖g‖ ^ 2 / 2 := by
        rw [mul_pow, sq invSqrt2, invSqrt2_mul_self]
        ring
      show ‖g‖ ^ 2 / 2 ≤ 0
      rw [← h3, h1]
      norm_num
    refine (measureReal_mono hsub).trans (hch.trans ?_)
    have h3 : ((1 - (-2 : ℝ))⁻¹) ≤ exp (-1) := by
      rw [exp_neg]
      have : exp 1 ≤ 3 := exp_one_lt_three.le
      have h1 : (1 - (-2 : ℝ)) = 3 := by norm_num
      rw [h1]
      exact inv_anti₀ (exp_pos 1) this
    calc exp (-(-2) * 0) * ((1 - (-2 : ℝ))⁻¹) ^ m ≤ 1 * exp (-1) ^ m := by
          have : exp (-(-2) * 0) = 1 := by simp
          rw [this]
          gcongr
      _ = exp (-t ^ 2) := by
          rw [one_mul, ← exp_nat_mul, ← hst, ← hms]
          congr 1
          ring
  · -- `0 < √m - t`
    set c : ℝ := s - t with hc
    have hc0 : 0 < c := by rw [hc]; linarith
    have hcs : c < s := by rw [hc]; linarith
    set l : ℝ := 1 - m / c ^ 2 with hl
    have hl0 : l ≤ 0 := by
      rw [hl, sub_nonpos, le_div_iff₀ (by positivity), hms]
      nlinarith
    obtain ⟨hint, hmgf⟩ := mgf_half_norm_sq m (l := l) (by linarith)
    have hch := measure_le_le_exp_mul_mgf (μ := stdGaussian (EuclideanSpace ℂ (Fin m)))
      (X := fun g : EuclideanSpace ℂ (Fin m) => ‖g‖ ^ 2 / 2) (c ^ 2) hl0 hint
    rw [hmgf] at hch
    have hsub : {g : EuclideanSpace ℂ (Fin m) | invSqrt2 * ‖g‖ ≤ c}
        ⊆ {g | ‖g‖ ^ 2 / 2 ≤ c ^ 2} := by
      intro g hg
      have h0 : 0 ≤ invSqrt2 * ‖g‖ := mul_nonneg invSqrt2_nonneg (norm_nonneg _)
      have h2 : (invSqrt2 * ‖g‖) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ h0 hg 2
      have h3 : (invSqrt2 * ‖g‖) ^ 2 = ‖g‖ ^ 2 / 2 := by
        rw [mul_pow, sq invSqrt2, invSqrt2_mul_self]
        ring
      show ‖g‖ ^ 2 / 2 ≤ c ^ 2
      rw [← h3]
      exact h2
    refine (measureReal_mono hsub).trans (hch.trans ?_)
    have hinv : (1 - l)⁻¹ ≤ exp (-(2 * t / s)) := by
      have h1 : (1 - l)⁻¹ = (1 - t / s) ^ 2 := by
        rw [hl, hc, hms]
        have : s - t ≠ 0 := by linarith
        field_simp
        ring
      have h2 : 1 - t / s ≤ exp (-(t / s)) := by linarith [add_one_le_exp (-(t / s))]
      have h20 : 0 ≤ 1 - t / s := by
        rw [sub_nonneg, div_le_one hs0]
        linarith
      have h3 : (1 - t / s) ^ 2 ≤ exp (-(t / s)) ^ 2 := pow_le_pow_left₀ h20 h2 2
      rw [h1]
      refine h3.trans_eq ?_
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    have hpow : ((1 - l)⁻¹) ^ m ≤ exp (m * (-(2 * t / s))) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hinv m
    calc exp (-l * c ^ 2) * ((1 - l)⁻¹) ^ m
        ≤ exp (-l * c ^ 2) * exp (m * (-(2 * t / s))) := by gcongr
      _ = exp (-t ^ 2) := by
        rw [← exp_add]
        congr 1
        rw [hl, hc, hms]
        have : s - t ≠ 0 := by linarith
        field_simp
        ring

/-- The norm of a standard Gaussian vector of `ℂ^m`, divided by `√2`, is within `t` of `√m`
except with probability `2 exp(-t²)`. -/
theorem stdGaussian_norm_tail (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℂ (Fin m))).real {g | t ≤ |invSqrt2 * ‖g‖ - √m|}
      ≤ 2 * exp (-t ^ 2) := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : {g : EuclideanSpace ℂ (Fin 0) | t ≤ |invSqrt2 * ‖g‖ - √(0 : ℕ)|} = ∅ := by
      ext g
      have hg : g = 0 := Subsingleton.elim _ _
      simp [hg, ht0]
    rw [hempty]
    simp
    positivity
  calc (stdGaussian (EuclideanSpace ℂ (Fin m))).real {g | t ≤ |invSqrt2 * ‖g‖ - √m|}
      ≤ (stdGaussian (EuclideanSpace ℂ (Fin m))).real
          ({g | √m + t ≤ invSqrt2 * ‖g‖} ∪ {g | invSqrt2 * ‖g‖ ≤ √m - t}) := by
        refine measureReal_mono (fun g hg => ?_)
        rcases le_abs.1 (show t ≤ |invSqrt2 * ‖g‖ - √m| from hg) with h | h
        · exact Or.inl (by show √m + t ≤ invSqrt2 * ‖g‖; linarith)
        · exact Or.inr (by show invSqrt2 * ‖g‖ ≤ √m - t; linarith)
    _ ≤ (stdGaussian (EuclideanSpace ℂ (Fin m))).real {g | √m + t ≤ invSqrt2 * ‖g‖}
        + (stdGaussian (EuclideanSpace ℂ (Fin m))).real {g | invSqrt2 * ‖g‖ ≤ √m - t} :=
        measureReal_union_le _ _
    _ ≤ 2 * exp (-t ^ 2) := by
        linarith [stdGaussian_norm_upper_tail hm ht0.le, stdGaussian_norm_lower_tail hm ht0]

/-! ## The entries of the tridiagonal form -/

/-- Each diagonal entry of the tridiagonal form is at most `s` in absolute value except with
probability `2 exp(-s² / (2v))`. -/
theorem tdDiag_tail (Ws : ∀ n, UChoice n) {v : ℝ} (hv : 0 ≤ v) {n k : ℕ} (hk : k < n)
    {s : ℝ} (hs : 0 ≤ s) :
    (gaussHerm n v).real {A | s ≤ |tdDiag Ws n A k|} ≤ 2 * exp (-s ^ 2 / (2 * v)) := by
  have h := gaussianReal_abs_tail v.toNNReal hs
  rw [← map_tdDiag Ws hv n k hk,
    map_measureReal_apply (measurable_tdDiag Ws n k)
      (measurableSet_le measurable_const measurable_abs)] at h
  simpa [Real.coe_toNNReal v hv] using h

/-- The off-diagonal entry of the tridiagonal form with `m` rows below it is within `√v t` of
`√(v m)` except with probability `2 exp(-t²)`. -/
theorem tdOff_tail (Ws : ∀ n, UChoice n) {v : ℝ} (hv : 0 < v) {m n k : ℕ} (h : n = k + 1 + m)
    {t : ℝ} (ht : 0 ≤ t) :
    (gaussHerm n v).real {A | √v * t ≤ |tdOff Ws n A k - √v * √m|} ≤ 2 * exp (-t ^ 2) := by
  have h0 := stdGaussian_norm_tail m ht
  have hsv : 0 < √v := Real.sqrt_pos.2 hv
  have hmeas : Measurable fun g : EuclideanSpace ℂ (Fin m) => √v * invSqrt2 * ‖g‖ :=
    measurable_norm.const_mul _
  have hset : MeasurableSet {y : ℝ | √v * t ≤ |y - √v * √m|} :=
    measurableSet_le measurable_const (by fun_prop)
  have h1 : (gaussHerm n v).real {A | √v * t ≤ |tdOff Ws n A k - √v * √m|}
      = ((gaussHerm n v).map (fun A => tdOff Ws n A k)).real
          {y : ℝ | √v * t ≤ |y - √v * √m|} := by
    rw [map_measureReal_apply (measurable_tdOff Ws n k) hset]
    rfl
  rw [h1, map_tdOff Ws v m n k h, map_measureReal_apply hmeas hset]
  refine (measureReal_mono (fun g hg => ?_)).trans h0
  have hg' : √v * t ≤ |√v * invSqrt2 * ‖g‖ - √v * √m| := hg
  have e : √v * invSqrt2 * ‖g‖ - √v * √m = √v * (invSqrt2 * ‖g‖ - √m) := by ring
  rw [e, abs_mul, abs_of_pos hsv] at hg'
  exact le_of_mul_le_mul_left hg' hsv

end

end GaussHerm
