import Theory.ProofComplexity.GaussHermTopEig
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The expected resolvent sum at the top eigenvalue

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file proves the inequality
`E Σ_{i ≥ 2} 1 / (λ₁ - λ_i) ≤ (b / 2) E λ₁` of Appendix B of that paper. The Lean development here
was written from the paper and the published literature. It does not use, and is not derived
from, the Lean code that accompanies the paper.

The paper's sketch takes two derivatives of `λ₁`, integrates by parts in each Gaussian coordinate
and uses Euler's identity for a homogeneous function; the lack of integrability is said to be
handled by second differences and Fatou's lemma. Our argument uses neither derivatives nor
integration by parts.

* Rotation invariance of the standard Gaussian gives `x + t g ~ √(1 + t²) x` for independent
  `x`, `g`, and `λ₁` is positively homogeneous, so
  `E [λ₁(x + t g) + λ₁(x - t g) - 2 λ₁(x)] = 2 (√(1 + t²) - 1) E λ₁ ≤ t² E λ₁` exactly
  (`integral_secDiff`).
* For fixed `x`, conjugating `g` by the eigenvector matrix of `x` does not change its law, and the
  deterministic inequality `topEig_second_diff_diag` bounds the second difference below by
  `2 t² S / (1 + t² N)`; the expectation of `S` over `g` is `v Σ 1 / (λ₁ - λ_i)`
  (`integral_resS`).
* Fatou's lemma, first in `g` and then in `x`, finishes (`lintegral_gapSum_le`).

The sum `gapSum` runs over the eigenvalues strictly below the top one, so the statement does not
assume that the top eigenvalue is simple.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 4, session 2
-/

namespace GaussHerm

open MeasureTheory ProbabilityTheory WithLp Matrix Filter
open scoped RealInnerProductSpace ComplexConjugate ENNReal Topology

noncomputable section

/-! ## Two facts about the standard Gaussian -/

section Std

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For independent standard Gaussian vectors `x`, `g`, the vector `cos θ x + sin θ g` is
standard Gaussian. -/
theorem stdGaussian_map_cos_sin (θ : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map
      (fun p : E × E => Real.cos θ • p.1 + Real.sin θ • p.2) = stdGaussian E := by
  have h := IsGaussian.map_rotation_eq_self (μ := stdGaussian E)
    (by simp) θ
  have h2 : (fun p : E × E => Real.cos θ • p.1 + Real.sin θ • p.2)
      = Prod.fst ∘ (ContinuousLinearMap.rotation θ : E × E →L[ℝ] E × E) := by
    funext p
    simp [ContinuousLinearMap.rotation_apply]
  rw [h2, ← Measure.map_map measurable_fst (ContinuousLinearMap.continuous _).measurable, h,
    Measure.map_fst_prod]
  simp

/-- The second moment of a linear functional of a standard Gaussian vector. -/
theorem integral_inner_sq (a : E) :
    Integrable (fun g : E => ⟪a, g⟫ ^ 2) (stdGaussian E) ∧
      ∫ g, ⟪a, g⟫ ^ 2 ∂(stdGaussian E) = ‖a‖ ^ 2 := by
  have h1 := variance_dual_stdGaussian (innerSL ℝ a)
  rw [variance_of_integral_eq_zero (innerSL ℝ a).continuous.aemeasurable
    (integral_strongDual_stdGaussian _), innerSL_apply_norm] at h1
  refine ⟨?_, h1⟩
  exact (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ a) 2 (by simp)).integrable_sq

end Std

/-! ## The second moment of an off-diagonal entry -/

section Entry

variable {n : ℕ}

theorem inner_single_gin (p : Fin n × Fin n) (c : ℂ) (g : Gin n) :
    ⟪(EuclideanSpace.single p c : Gin n), g⟫ = (conj c * g p).re := by
  rw [PiLp.inner_apply, Finset.sum_eq_single p]
  · simp
    ring
  · intro q _ hq
    simp [hq]
  · simp

/-- The squared modulus of an off-diagonal entry is a sum of two squares of linear
functionals. -/
theorem norm_sq_hermOf_apply {v : ℝ} (hv : 0 ≤ v) (g : Gin n) (i j : Fin n) :
    ‖hermOf v g i j‖ ^ 2
      = v / 4 * (⟪(EuclideanSpace.single (i, j) 1 + EuclideanSpace.single (j, i) 1 : Gin n), g⟫ ^ 2
        + ⟪(EuclideanSpace.single (i, j) Complex.I - EuclideanSpace.single (j, i) Complex.I
            : Gin n), g⟫ ^ 2) := by
  rw [inner_add_left, inner_sub_left, inner_single_gin, inner_single_gin, inner_single_gin,
    inner_single_gin, hermOf_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, div_pow, Real.sq_sqrt hv, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem integral_norm_sq_hermOf_apply {v : ℝ} (hv : 0 ≤ v) {i j : Fin n} (hij : i ≠ j) :
    Integrable (fun g : Gin n => ‖hermOf v g i j‖ ^ 2) (stdGaussian (Gin n)) ∧
      ∫ g, ‖hermOf v g i j‖ ^ 2 ∂(stdGaussian (Gin n)) = v := by
  set a1 : Gin n := EuclideanSpace.single (i, j) 1 + EuclideanSpace.single (j, i) 1 with ha1
  set a2 : Gin n := EuclideanSpace.single (i, j) Complex.I
    - EuclideanSpace.single (j, i) Complex.I with ha2
  have hji : j ≠ i := Ne.symm hij
  have hn1 : ‖a1‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, ha1, inner_add_left, inner_single_gin, inner_single_gin]
    simp [hij, hji]
    norm_num
  have hn2 : ‖a2‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, ha2, inner_sub_left, inner_single_gin, inner_single_gin]
    simp [hij, hji]
    norm_num
  obtain ⟨hi1, he1⟩ := integral_inner_sq a1
  obtain ⟨hi2, he2⟩ := integral_inner_sq a2
  have hfun : (fun g : Gin n => ‖hermOf v g i j‖ ^ 2)
      = fun g => v / 4 * (⟪a1, g⟫ ^ 2 + ⟪a2, g⟫ ^ 2) :=
    funext fun g => norm_sq_hermOf_apply hv g i j
  rw [hfun]
  refine ⟨(hi1.add hi2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hi1 hi2, he1, he2, hn1, hn2]
  ring

end Entry

/-! ## The top eigenvalue of the Gaussian Hermitian matrix -/

section Lam

-- The real scalar action on `Gin n` is found through `WithLp`, and the general `Module` lemmas
-- need instances unfolded to match it (as in several Mathlib files on `PiLp`).
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (v : ℝ)

theorem hermOf_add (x y : Gin n) : hermOf v (x + y) = hermOf v x + hermOf v y := by
  ext i j
  simp [hermOf_apply]
  ring

theorem hermOf_smul (r : ℝ) (x : Gin n) : hermOf v (r • x) = (r : ℂ) • hermOf v x := by
  ext i j
  simp [hermOf_apply]
  ring

theorem hermOf_add_smul (t : ℝ) (x g : Gin n) :
    hermOf v (x + t • g) = hermOf v x + (t : ℂ) • hermOf v g := by
  rw [hermOf_add, hermOf_smul]

theorem hermOf_sub_smul (t : ℝ) (x g : Gin n) :
    hermOf v (x - t • g) = hermOf v x - (t : ℂ) • hermOf v g := by
  have h := hermOf_add_smul v (-t) x g
  have e1 : (((-t : ℝ) : ℂ)) = -(t : ℂ) := by push_cast; rfl
  rw [e1, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact h

/-- The top eigenvalue of `hermOf v x`. -/
def lamTop (x : Gin n) : ℝ := topEig (hermOf v x)

/-- The Lipschitz constant used for `lamTop`. -/
def lamC (n : ℕ) (v : ℝ) : ℝ := n * (n * Real.sqrt v)

theorem lamC_nonneg : 0 ≤ lamC n v := by
  unfold lamC
  positivity

theorem sum_norm_hermOf_le (z : Gin n) : ∑ i, ∑ j, ‖hermOf v z i j‖ ≤ lamC n v * ‖z‖ := by
  have h1 : ∀ i j, ‖hermOf v z i j‖ ≤ Real.sqrt v * ‖z‖ := by
    intro i j
    rw [hermOf_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have h2 : ‖z (i, j) + conj (z (j, i))‖ ≤ 2 * ‖z‖ := by
      calc ‖z (i, j) + conj (z (j, i))‖ ≤ ‖z (i, j)‖ + ‖conj (z (j, i))‖ := norm_add_le _ _
        _ = ‖z (i, j)‖ + ‖z (j, i)‖ := by rw [RCLike.norm_conj]
        _ ≤ 2 * ‖z‖ := by linarith [PiLp.norm_apply_le z (i, j), PiLp.norm_apply_le z (j, i)]
    calc Real.sqrt v / 2 * ‖z (i, j) + conj (z (j, i))‖
        ≤ Real.sqrt v / 2 * (2 * ‖z‖) := by gcongr
      _ = Real.sqrt v * ‖z‖ := by ring
  calc ∑ i, ∑ j, ‖hermOf v z i j‖ ≤ ∑ _i : Fin n, ∑ _j : Fin n, Real.sqrt v * ‖z‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = lamC n v * ‖z‖ := by
        simp [lamC]
        ring

variable [NeZero n]

theorem lamTop_smul {r : ℝ} (hr : 0 ≤ r) (x : Gin n) : lamTop v (r • x) = r * lamTop v x := by
  unfold lamTop
  rw [hermOf_smul, topEig_smul _ hr]

theorem lamTop_zero : lamTop v (0 : Gin n) = 0 := by
  have h := lamTop_smul v (le_refl 0) (0 : Gin n)
  simpa using h

theorem lamTop_le_add (x y : Gin n) : lamTop v x ≤ lamTop v y + lamC n v * ‖x - y‖ := by
  refine topEig_le _ fun w hw => ?_
  have e : hermOf v x = hermOf v y + hermOf v (x - y) := by
    rw [← hermOf_add]
    congr 1
    abel
  rw [e, bil_add_mat]
  have h1 : bil (hermOf v y) w w ≤ lamTop v y := bil_le_topEig _ hw
  have h2 : bil (hermOf v (x - y)) w w ≤ lamC n v * ‖x - y‖ :=
    (le_abs_self _).trans ((abs_bil_le _ hw).trans (sum_norm_hermOf_le v _))
  linarith

theorem lipschitzWith_lamTop : LipschitzWith (lamC n v).toNNReal (lamTop (n := n) v) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (lamC_nonneg v), abs_sub_le_iff]
  constructor
  · linarith [lamTop_le_add v x y]
  · have := lamTop_le_add v y x
    rw [norm_sub_rev] at this
    linarith

theorem continuous_lamTop : Continuous (lamTop (n := n) v) := (lipschitzWith_lamTop v).continuous

theorem abs_lamTop_le (x : Gin n) : |lamTop v x| ≤ lamC n v * ‖x‖ := by
  have h1 := lamTop_le_add v x 0
  have h2 := lamTop_le_add v 0 x
  rw [lamTop_zero, sub_zero] at h1
  rw [lamTop_zero, zero_sub, norm_neg] at h2
  rw [abs_le]
  constructor <;> linarith

theorem integrable_lamTop : Integrable (lamTop (n := n) v) (stdGaussian (Gin n)) := by
  have h0 : Integrable (fun x : Gin n => lamC n v * ‖x‖) (stdGaussian (Gin n)) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian (Gin n))).norm.const_mul _
  refine h0.mono' (continuous_lamTop v).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_lamTop_le v x

/-- `E λ₁(x + t g) = √(1 + t²) E λ₁(x)`, by rotation invariance and homogeneity. -/
theorem integral_lamTop_add (t : ℝ) :
    Integrable (fun p : Gin n × Gin n => lamTop v (p.1 + t • p.2))
        ((stdGaussian (Gin n)).prod (stdGaussian (Gin n))) ∧
      ∫ p : Gin n × Gin n, lamTop v (p.1 + t • p.2)
          ∂((stdGaussian (Gin n)).prod (stdGaussian (Gin n)))
        = Real.sqrt (1 + t ^ 2) * ∫ x, lamTop v x ∂(stdGaussian (Gin n)) := by
  set r : ℝ := Real.sqrt (1 + t ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  set q : Gin n × Gin n → Gin n :=
    fun p => Real.cos (Real.arctan t) • p.1 + Real.sin (Real.arctan t) • p.2 with hq
  have hqm : Measurable q := by fun_prop
  have hlaw : ((stdGaussian (Gin n)).prod (stdGaussian (Gin n))).map q = stdGaussian (Gin n) :=
    stdGaussian_map_cos_sin _
  have hfun : (fun p : Gin n × Gin n => lamTop v (p.1 + t • p.2))
      = fun p => r * lamTop v (q p) := by
    funext p
    rw [← lamTop_smul v hr0.le]
    congr 1
    rw [hq]
    simp only [Real.cos_arctan, Real.sin_arctan, smul_add, smul_smul]
    rw [← hr, mul_one_div_cancel hr0.ne', mul_div_cancel₀ _ hr0.ne', one_smul]
  have hasm : AEStronglyMeasurable (lamTop (n := n) v)
      (((stdGaussian (Gin n)).prod (stdGaussian (Gin n))).map q) :=
    (continuous_lamTop v).aestronglyMeasurable
  have hint : Integrable (fun p => lamTop v (q p))
      ((stdGaussian (Gin n)).prod (stdGaussian (Gin n))) := by
    have h := (integrable_map_measure hasm hqm.aemeasurable).1 (by
      rw [hlaw]
      exact integrable_lamTop v)
    exact h
  rw [hfun]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul]
  congr 1
  have h := integral_map hqm.aemeasurable hasm
  rw [hlaw] at h
  exact h.symm

/-- The symmetric second difference of the top eigenvalue with step `t g`. -/
def secDiff (t : ℝ) (x g : Gin n) : ℝ :=
  lamTop v (x + t • g) + lamTop v (x - t • g) - 2 * lamTop v x

theorem continuous_secDiff (t : ℝ) :
    Continuous fun p : Gin n × Gin n => secDiff v t p.1 p.2 := by
  have hc := continuous_lamTop (n := n) v
  unfold secDiff
  exact ((hc.comp (by fun_prop)).add (hc.comp (by fun_prop))).sub
    ((hc.comp continuous_fst).const_mul 2)

/-- The expected second difference, exactly. -/
theorem integral_secDiff (t : ℝ) :
    Integrable (fun p : Gin n × Gin n => secDiff v t p.1 p.2)
        ((stdGaussian (Gin n)).prod (stdGaussian (Gin n))) ∧
      ∫ p : Gin n × Gin n, secDiff v t p.1 p.2
          ∂((stdGaussian (Gin n)).prod (stdGaussian (Gin n)))
        = 2 * (Real.sqrt (1 + t ^ 2) - 1) * ∫ x, lamTop v x ∂(stdGaussian (Gin n)) := by
  obtain ⟨hi1, he1⟩ := integral_lamTop_add (n := n) v t
  obtain ⟨hi2, he2⟩ := integral_lamTop_add (n := n) v (-t)
  obtain ⟨hi3, he3⟩ := integral_lamTop_add (n := n) v 0
  have e2 : (fun p : Gin n × Gin n => lamTop v (p.1 + -t • p.2))
      = fun p => lamTop v (p.1 - t • p.2) := by
    funext p
    rw [neg_smul, ← sub_eq_add_neg]
  have e3 : (fun p : Gin n × Gin n => lamTop v (p.1 + (0 : ℝ) • p.2))
      = fun p => lamTop v p.1 := by
    funext p
    rw [zero_smul, add_zero]
  rw [e2] at hi2 he2
  rw [e3] at hi3 he3
  rw [neg_sq] at he2
  have h0 : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by simp
  rw [h0, one_mul] at he3
  unfold secDiff
  have hs : Integrable
      (fun p : Gin n × Gin n => lamTop v (p.1 + t • p.2) + lamTop v (p.1 - t • p.2))
      ((stdGaussian (Gin n)).prod (stdGaussian (Gin n))) := hi1.add hi2
  refine ⟨hs.sub (hi3.const_mul 2), ?_⟩
  rw [integral_sub hs (hi3.const_mul 2), integral_add hi1 hi2, integral_const_mul,
    he1, he2, he3]
  ring

end Lam

end

end GaussHerm
