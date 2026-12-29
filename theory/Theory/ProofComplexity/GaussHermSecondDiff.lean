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

The same second differences show that the top eigenvalue is almost surely simple
(`ae_top_simple`): at a matrix with a repeated top eigenvalue the second difference is at least
linear in `t` (`topEig_second_diff_degenerate`), so the rescaled second differences blow up there,
while their expectation stays bounded.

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

/-! ## The pointwise lower bound for the second difference -/

section Lower

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (v : ℝ)

/-- The eigenvalues of `hermOf v x`. -/
def eig (x : Gin n) : Fin n → ℝ := (hermOf_isHermitian v x).eigenvalues

/-- The unitary matrix of eigenvectors of `hermOf v x`. -/
def eigU (x : Gin n) : Matrix.unitaryGroup (Fin n) ℂ :=
  (hermOf_isHermitian v x).eigenvectorUnitary

theorem hermOf_eq_conj (x : Gin n) :
    hermOf v x = (eigU v x).1 * rdiag (eig v x) * star (eigU v x).1 := by
  have h := (hermOf_isHermitian v x).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem hermOf_rot (U : Matrix.unitaryGroup (Fin n) ℂ) (g : Gin n) :
    hermOf v (conjL (star U) g) = star U.1 * hermOf v g * U.1 := by
  rw [hermOf_conjL]
  simp

theorem conj_rot_cancel (U : Matrix.unitaryGroup (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ) :
    U.1 * (star U.1 * H * U.1) * star U.1 = H := by
  have h1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  calc U.1 * (star U.1 * H * U.1) * star U.1
      = (U.1 * star U.1) * H * (U.1 * star U.1) := by simp only [Matrix.mul_assoc]
    _ = H := by rw [h1, Matrix.one_mul, Matrix.mul_one]

variable [NeZero n]

theorem lamTop_eq_eig (x : Gin n) {i0 : Fin n} (hmax : ∀ i, eig v x i ≤ eig v x i0) :
    lamTop v x = eig v x i0 := by
  unfold lamTop
  rw [hermOf_eq_conj, topEig_conj, topEig_rdiag _ hmax]

theorem lamTop_add_smul_eq (x g : Gin n) (t : ℝ) :
    lamTop v (x + t • g)
      = topEig (rdiag (eig v x) + (t : ℂ) • hermOf v (conjL (star (eigU v x)) g)) := by
  unfold lamTop
  have e : hermOf v (x + t • g) = (eigU v x).1
      * (rdiag (eig v x) + (t : ℂ) • hermOf v (conjL (star (eigU v x)) g))
      * star (eigU v x).1 := by
    rw [hermOf_add_smul, hermOf_rot, Matrix.mul_add, Matrix.add_mul, ← hermOf_eq_conj,
      Matrix.mul_smul, Matrix.smul_mul, conj_rot_cancel]
  rw [e, topEig_conj]

theorem lamTop_sub_smul_eq (x g : Gin n) (t : ℝ) :
    lamTop v (x - t • g)
      = topEig (rdiag (eig v x) - (t : ℂ) • hermOf v (conjL (star (eigU v x)) g)) := by
  unfold lamTop
  have e : hermOf v (x - t • g) = (eigU v x).1
      * (rdiag (eig v x) - (t : ℂ) • hermOf v (conjL (star (eigU v x)) g))
      * star (eigU v x).1 := by
    rw [hermOf_sub_smul, hermOf_rot, Matrix.mul_sub, Matrix.sub_mul, ← hermOf_eq_conj,
      Matrix.mul_smul, Matrix.smul_mul, conj_rot_cancel]
  rw [e, topEig_conj]

/-- The second difference of the top eigenvalue is bounded below, with no error term, in the
eigenbasis of `x`. -/
theorem secDiff_lower (x g : Gin n) (t : ℝ) {i0 : Fin n}
    (hmax : ∀ i, eig v x i ≤ eig v x i0) :
    2 * t ^ 2 * resS (eig v x) i0 (hermOf v (conjL (star (eigU v x)) g))
      ≤ secDiff v t x g
        * (1 + t ^ 2 * resN (eig v x) i0 (hermOf v (conjL (star (eigU v x)) g))) := by
  unfold secDiff
  rw [lamTop_add_smul_eq, lamTop_sub_smul_eq, lamTop_eq_eig v x hmax]
  exact topEig_second_diff_diag _ _ _ (hermOf_isHermitian v _) t

theorem secDiff_nonneg (t : ℝ) (x g : Gin n) : 0 ≤ secDiff v t x g := by
  obtain ⟨i0, hmax⟩ := Finite.exists_max (eig v x)
  have h := secDiff_lower v x g t hmax
  have hS := resS_nonneg (eig v x) i0 (hermOf v (conjL (star (eigU v x)) g))
  have hN := resN_nonneg (eig v x) i0 (hermOf v (conjL (star (eigU v x)) g))
  have h1 : 0 ≤ secDiff v t x g
      * (1 + t ^ 2 * resN (eig v x) i0 (hermOf v (conjL (star (eigU v x)) g))) :=
    le_trans (by positivity) h
  exact nonneg_of_mul_nonneg_left h1 (by positivity)

end Lower

/-! ## Integrating over the direction -/

section Direction

variable {n : ℕ} (v : ℝ) (d : Fin n → ℝ) (i0 : Fin n)

/-- `Σ 1 / (d i0 - d i)` over the indices with `d i < d i0`. -/
def gapOf (d : Fin n → ℝ) (i0 : Fin n) : ℝ := ∑ i, if d i < d i0 then (d i0 - d i)⁻¹ else 0

theorem gapOf_nonneg : 0 ≤ gapOf d i0 := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs with h
  · exact inv_nonneg.2 (sub_pos.2 h).le
  · exact le_rfl

theorem measurable_hermOf_apply (i j : Fin n) : Measurable fun g : Gin n => hermOf v g i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_hermOf v))

theorem measurable_resS : Measurable fun g : Gin n => resS d i0 (hermOf v g) := by
  unfold resS
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases h : d i < d i0
  · simp only [h, if_true]
    exact ((measurable_hermOf_apply v i i0).norm.pow_const 2).div_const _
  · simp only [h, if_false]
    exact measurable_const

theorem measurable_resN : Measurable fun g : Gin n => resN d i0 (hermOf v g) := by
  unfold resN
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases h : d i < d i0
  · simp only [h, if_true]
    exact ((measurable_hermOf_apply v i i0).norm.pow_const 2).div_const _
  · simp only [h, if_false]
    exact measurable_const

/-- The expectation of `S` over a Gaussian direction. -/
theorem integral_resS {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun g : Gin n => resS d i0 (hermOf v g)) (stdGaussian (Gin n)) ∧
      ∫ g, resS d i0 (hermOf v g) ∂(stdGaussian (Gin n)) = v * gapOf d i0 := by
  have hterm : ∀ i, Integrable (fun g : Gin n =>
        if d i < d i0 then ‖hermOf v g i i0‖ ^ 2 / (d i0 - d i) else 0) (stdGaussian (Gin n)) ∧
      ∫ g : Gin n, (if d i < d i0 then ‖hermOf v g i i0‖ ^ 2 / (d i0 - d i) else 0)
          ∂(stdGaussian (Gin n))
        = v * (if d i < d i0 then (d i0 - d i)⁻¹ else 0) := by
    intro i
    by_cases h : d i < d i0
    · have hi : i ≠ i0 := by
        rintro rfl
        exact lt_irrefl _ h
      obtain ⟨hint, he⟩ := integral_norm_sq_hermOf_apply (n := n) hv hi
      simp only [h, if_true]
      refine ⟨hint.div_const _, ?_⟩
      rw [integral_div, he, div_eq_mul_inv]
    · simp only [h, if_false]
      exact ⟨integrable_const _, by simp⟩
  unfold resS gapOf
  refine ⟨integrable_finset_sum _ fun i _ => (hterm i).1, ?_⟩
  rw [integral_finset_sum _ fun i _ => (hterm i).1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hterm i).2

/-- The steps `1 / (k + 1)` along which the second differences are taken. -/
def tk (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem tk_pos (k : ℕ) : 0 < tk k := by
  unfold tk
  positivity

theorem tendsto_tk : Tendsto tk atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Fatou's lemma in the direction `g`. -/
theorem ofReal_gapOf_le_liminf {v : ℝ} (hv : 0 ≤ v) :
    ENNReal.ofReal (2 * v * gapOf d i0)
      ≤ liminf (fun k : ℕ => ∫⁻ g : Gin n, ENNReal.ofReal
          (2 * resS d i0 (hermOf v g) / (1 + tk k ^ 2 * resN d i0 (hermOf v g)))
          ∂(stdGaussian (Gin n))) atTop := by
  obtain ⟨hint, he⟩ := integral_resS (n := n) d i0 hv
  have h1 : ENNReal.ofReal (2 * v * gapOf d i0)
      = ∫⁻ g : Gin n, ENNReal.ofReal (2 * resS d i0 (hermOf v g)) ∂(stdGaussian (Gin n)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2)
      (ae_of_all _ fun g => mul_nonneg zero_le_two (resS_nonneg _ _ _)), integral_const_mul, he,
      mul_assoc]
  have h2 : ∀ g : Gin n, liminf (fun k : ℕ => ENNReal.ofReal
      (2 * resS d i0 (hermOf v g) / (1 + tk k ^ 2 * resN d i0 (hermOf v g)))) atTop
      = ENNReal.ofReal (2 * resS d i0 (hermOf v g)) := by
    intro g
    have hN := resN_nonneg d i0 (hermOf v g)
    have hc : Continuous fun t : ℝ =>
        2 * resS d i0 (hermOf v g) / (1 + t ^ 2 * resN d i0 (hermOf v g)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
      have : 0 < 1 + t ^ 2 * resN d i0 (hermOf v g) := by positivity
      exact this.ne'
    have ht := (hc.tendsto 0).comp tendsto_tk
    have e0 : 2 * resS d i0 (hermOf v g) / (1 + (0 : ℝ) ^ 2 * resN d i0 (hermOf v g))
        = 2 * resS d i0 (hermOf v g) := by simp
    rw [e0] at ht
    exact ((ENNReal.continuous_ofReal.tendsto _).comp ht).liminf_eq
  rw [h1]
  calc ∫⁻ g : Gin n, ENNReal.ofReal (2 * resS d i0 (hermOf v g)) ∂(stdGaussian (Gin n))
      = ∫⁻ g : Gin n, liminf (fun k : ℕ => ENNReal.ofReal
          (2 * resS d i0 (hermOf v g) / (1 + tk k ^ 2 * resN d i0 (hermOf v g)))) atTop
          ∂(stdGaussian (Gin n)) := lintegral_congr fun g => (h2 g).symm
    _ ≤ _ := lintegral_liminf_le fun k => ENNReal.measurable_ofReal.comp
        (((measurable_resS v d i0).const_mul 2).div
          (((measurable_resN v d i0).const_mul _).const_add 1))

end Direction

/-! ## The expected resolvent sum -/

section Main

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [NeZero n] (v : ℝ)

/-- The resolvent sum at the top eigenvalue: `Σ 1 / (λ₁ - λ_i)` over the eigenvalues strictly
below the top one. -/
def gapSum (x : Gin n) : ℝ :=
  ∑ i, if eig v x i < lamTop v x then (lamTop v x - eig v x i)⁻¹ else 0

/-- Fatou's lemma in `g`, at a fixed matrix. -/
theorem ofReal_gapSum_le_liminf {v : ℝ} (hv : 0 ≤ v) (x : Gin n) :
    ENNReal.ofReal (2 * v * gapSum v x)
      ≤ liminf (fun k : ℕ => ∫⁻ g : Gin n, ENNReal.ofReal (secDiff v (tk k) x g / tk k ^ 2)
          ∂(stdGaussian (Gin n))) atTop := by
  obtain ⟨i0, hmax⟩ := Finite.exists_max (eig v x)
  have hgap : gapSum v x = gapOf (eig v x) i0 := by
    unfold gapSum gapOf
    rw [lamTop_eq_eig v x hmax]
  rw [hgap]
  refine (ofReal_gapOf_le_liminf (eig v x) i0 hv).trans
    (liminf_le_liminf (Eventually.of_forall fun k => ?_))
  have hmeas : Measurable fun g : Gin n => ENNReal.ofReal
      (2 * resS (eig v x) i0 (hermOf v g) / (1 + tk k ^ 2 * resN (eig v x) i0 (hermOf v g))) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_resS v (eig v x) i0).const_mul 2).div
        (((measurable_resN v (eig v x) i0).const_mul _).const_add 1))
  have hmap := lintegral_map (μ := stdGaussian (Gin n)) hmeas
    (conjL (star (eigU v x))).continuous.measurable
  rw [stdGaussian_map] at hmap
  show ∫⁻ g : Gin n, ENNReal.ofReal
      (2 * resS (eig v x) i0 (hermOf v g) / (1 + tk k ^ 2 * resN (eig v x) i0 (hermOf v g)))
      ∂(stdGaussian (Gin n)) ≤ _
  rw [hmap]
  refine lintegral_mono fun g => ENNReal.ofReal_le_ofReal ?_
  have h := secDiff_lower v x g (tk k) hmax
  have hN := resN_nonneg (eig v x) i0 (hermOf v (conjL (star (eigU v x)) g))
  have ht := tk_pos k
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 2 * resS (eig v x) i0 (hermOf v (conjL (star (eigU v x)) g)) * tk k ^ 2
      = 2 * tk k ^ 2 * resS (eig v x) i0 (hermOf v (conjL (star (eigU v x)) g)) := by ring
    _ ≤ _ := h

theorem integral_lamTop_nonneg : 0 ≤ ∫ x, lamTop v x ∂(stdGaussian (Gin n)) := by
  obtain ⟨_, he⟩ := integral_secDiff (n := n) v 1
  have h0 : 0 ≤ ∫ p : Gin n × Gin n, secDiff v 1 p.1 p.2
      ∂((stdGaussian (Gin n)).prod (stdGaussian (Gin n))) :=
    integral_nonneg fun p => secDiff_nonneg v 1 p.1 p.2
  rw [he] at h0
  have h1 : (1 : ℝ) < Real.sqrt (1 + 1 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact nonneg_of_mul_nonneg_right h0 (by linarith)

theorem lintegral_secDiff_le {t : ℝ} (ht : 0 < t) :
    ∫⁻ x : Gin n, ∫⁻ g : Gin n, ENNReal.ofReal (secDiff v t x g / t ^ 2)
        ∂(stdGaussian (Gin n)) ∂(stdGaussian (Gin n))
      ≤ ENNReal.ofReal (∫ x, lamTop v x ∂(stdGaussian (Gin n))) := by
  obtain ⟨hint, he⟩ := integral_secDiff (n := n) v t
  have hm := integral_lamTop_nonneg (n := n) v
  have hmeas : Measurable fun p : Gin n × Gin n =>
      ENNReal.ofReal (secDiff v t p.1 p.2 / t ^ 2) :=
    ENNReal.measurable_ofReal.comp ((continuous_secDiff v t).measurable.div_const _)
  rw [← lintegral_prod _ hmeas.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (ae_of_all _ fun p => div_nonneg (secDiff_nonneg v t p.1 p.2) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_div, he, div_le_iff₀ (by positivity)]
  have hr : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg (t ^ 2)]
  nlinarith [hr, hm, sq_nonneg t]

/-- **The expected resolvent sum.** For the Gaussian Hermitian matrix with entry variance `v`,
`2 v E Σ 1 / (λ₁ - λ_i) ≤ E λ₁`, the sum over the eigenvalues strictly below `λ₁`. With
`v = 1 / b` this is the inequality `E Σ 1 / (λ₁ - λ_i) ≤ (b / 2) E λ₁` of Appendix B. -/
theorem lintegral_gapSum_le {v : ℝ} (hv : 0 ≤ v) :
    ∫⁻ x : Gin n, ENNReal.ofReal (2 * v * gapSum v x) ∂(stdGaussian (Gin n))
      ≤ ENNReal.ofReal (∫ x, lamTop v x ∂(stdGaussian (Gin n))) := by
  have hmeas : ∀ k : ℕ, Measurable fun x : Gin n =>
      ∫⁻ g : Gin n, ENNReal.ofReal (secDiff v (tk k) x g / tk k ^ 2) ∂(stdGaussian (Gin n)) := by
    intro k
    have h0 : Measurable fun p : Gin n × Gin n =>
        ENNReal.ofReal (secDiff v (tk k) p.1 p.2 / tk k ^ 2) :=
      ENNReal.measurable_ofReal.comp ((continuous_secDiff v (tk k)).measurable.div_const _)
    exact h0.lintegral_prod_right'
  calc ∫⁻ x : Gin n, ENNReal.ofReal (2 * v * gapSum v x) ∂(stdGaussian (Gin n))
      ≤ ∫⁻ x : Gin n, liminf (fun k : ℕ => ∫⁻ g : Gin n,
          ENNReal.ofReal (secDiff v (tk k) x g / tk k ^ 2) ∂(stdGaussian (Gin n))) atTop
          ∂(stdGaussian (Gin n)) := lintegral_mono fun x => ofReal_gapSum_le_liminf hv x
    _ ≤ liminf (fun k : ℕ => ∫⁻ x : Gin n, ∫⁻ g : Gin n,
          ENNReal.ofReal (secDiff v (tk k) x g / tk k ^ 2) ∂(stdGaussian (Gin n))
          ∂(stdGaussian (Gin n))) atTop := lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal (∫ x, lamTop v x ∂(stdGaussian (Gin n))) := by
        refine (liminf_le_liminf (Eventually.of_forall fun k =>
          lintegral_secDiff_le v (tk_pos k))).trans ?_
        simp

/-! ## The top eigenvalue is almost surely simple -/

/-- The difference of the real parts of two diagonal entries. -/
def diagDiff (i j : Fin n) (g : Gin n) : ℝ := (hermOf v g i i).re - (hermOf v g j j).re

omit [NeZero n] in
theorem measurable_diagDiff (i j : Fin n) : Measurable (diagDiff v i j) :=
  (Complex.measurable_re.comp (measurable_hermOf_apply v i i)).sub
    (Complex.measurable_re.comp (measurable_hermOf_apply v j j))

omit [NeZero n] in
theorem diagDiff_eq (i j : Fin n) (g : Gin n) :
    diagDiff v i j g = Real.sqrt v
      * ⟪(EuclideanSpace.single (i, i) 1 - EuclideanSpace.single (j, j) 1 : Gin n), g⟫ := by
  unfold diagDiff
  rw [inner_sub_left, inner_single_gin, inner_single_gin, hermOf_apply, hermOf_apply]
  simp
  ring

omit [NeZero n] in
/-- The mean absolute difference of two diagonal entries is not zero. -/
theorem lintegral_abs_diagDiff_ne_zero {v : ℝ} (hv : 0 < v) {i j : Fin n} (hij : i ≠ j) :
    ∫⁻ g : Gin n, ENNReal.ofReal |diagDiff v i j g| ∂(stdGaussian (Gin n)) ≠ 0 := by
  intro h0
  have hm : Measurable fun g : Gin n => ENNReal.ofReal |diagDiff v i j g| :=
    ENNReal.measurable_ofReal.comp (measurable_diagDiff v i j).abs
  rw [lintegral_eq_zero_iff hm] at h0
  set a : Gin n := EuclideanSpace.single (i, i) 1 - EuclideanSpace.single (j, j) 1 with ha
  have hji : j ≠ i := Ne.symm hij
  have hn : ‖a‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, ha, inner_sub_left, inner_single_gin, inner_single_gin]
    simp [hij, hji]
    norm_num
  obtain ⟨_, he⟩ := integral_inner_sq a
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hz : (fun g : Gin n => ⟪a, g⟫ ^ 2) =ᵐ[stdGaussian (Gin n)] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with g hg
    have h1 : |diagDiff v i j g| ≤ 0 := ENNReal.ofReal_eq_zero.1 hg
    have h2 : diagDiff v i j g = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
    rw [diagDiff_eq] at h2
    have h3 : ⟪a, g⟫ = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hsv.ne'
      · exact h
    show ⟪a, g⟫ ^ 2 = 0
    rw [h3]
    norm_num
  rw [integral_congr_ae hz, integral_zero, hn] at he
  norm_num at he

/-- At a matrix whose top eigenvalue is repeated, the rescaled second differences blow up. -/
theorem liminf_secDiff_eq_top {v : ℝ} (hv : 0 < v) (x : Gin n) {i0 i1 : Fin n} (hne : i0 ≠ i1)
    (hmax : ∀ i, eig v x i ≤ eig v x i0) (heq : eig v x i1 = eig v x i0) :
    liminf (fun k : ℕ => ∫⁻ g : Gin n, ENNReal.ofReal (secDiff v (tk k) x g / tk k ^ 2)
        ∂(stdGaussian (Gin n))) atTop = ⊤ := by
  set c : ℝ≥0∞ := ∫⁻ g : Gin n, ENNReal.ofReal |diagDiff v i0 i1 g| ∂(stdGaussian (Gin n))
    with hc
  have hc0 : c ≠ 0 := lintegral_abs_diagDiff_ne_zero hv hne
  have hmeas : Measurable fun g : Gin n => ENNReal.ofReal |diagDiff v i0 i1 g| :=
    ENNReal.measurable_ofReal.comp (measurable_diagDiff v i0 i1).abs
  have hmap := lintegral_map (μ := stdGaussian (Gin n)) hmeas
    (conjL (star (eigU v x))).continuous.measurable
  rw [stdGaussian_map] at hmap
  have hlow : ∀ k : ℕ, ENNReal.ofReal ((tk k)⁻¹) * c
      ≤ ∫⁻ g : Gin n, ENNReal.ofReal (secDiff v (tk k) x g / tk k ^ 2)
          ∂(stdGaussian (Gin n)) := by
    intro k
    have ht := tk_pos k
    have hm2 : Measurable fun g : Gin n =>
        ENNReal.ofReal |diagDiff v i0 i1 (conjL (star (eigU v x)) g)| :=
      hmeas.comp (conjL (star (eigU v x))).continuous.measurable
    rw [hc, hmap, ← lintegral_const_mul _ hm2]
    refine lintegral_mono fun g => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := topEig_second_diff_degenerate (eig v x) i0
      (hermOf v (conjL (star (eigU v x)) g)) heq (tk k)
    have hs : secDiff v (tk k) x g
        = topEig (rdiag (eig v x) + (tk k : ℂ) • hermOf v (conjL (star (eigU v x)) g))
          + topEig (rdiag (eig v x) - (tk k : ℂ) • hermOf v (conjL (star (eigU v x)) g))
          - 2 * eig v x i0 := by
      unfold secDiff
      rw [lamTop_add_smul_eq, lamTop_sub_smul_eq, lamTop_eq_eig v x hmax]
    rw [← hs] at h
    rw [le_div_iff₀ (by positivity)]
    calc (tk k)⁻¹ * |diagDiff v i0 i1 (conjL (star (eigU v x)) g)| * tk k ^ 2
        = tk k * |diagDiff v i0 i1 (conjL (star (eigU v x)) g)| := by
          field_simp
      _ ≤ secDiff v (tk k) x g := h
  have htend : Tendsto (fun k : ℕ => ENNReal.ofReal ((tk k)⁻¹) * c) atTop (𝓝 ⊤) := by
    have h1 : Tendsto (fun k : ℕ => (tk k)⁻¹) atTop atTop := by
      have e : (fun k : ℕ => (tk k)⁻¹) = fun k : ℕ => (k : ℝ) + 1 := by
        funext k
        simp [tk]
      rw [e]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := ENNReal.tendsto_ofReal_atTop.comp h1
    have h3 : Tendsto (fun k : ℕ => ENNReal.ofReal ((tk k)⁻¹) * c) atTop (𝓝 (⊤ * c)) :=
      ENNReal.Tendsto.mul_const h2 (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul hc0] at h3
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = liminf (fun k : ℕ => ENNReal.ofReal ((tk k)⁻¹) * c) atTop :=
        htend.liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall hlow)

/-- **The top eigenvalue of the Gaussian Hermitian matrix is almost surely simple.** -/
theorem ae_top_simple {v : ℝ} (hv : 0 < v) :
    ∀ᵐ x : Gin n ∂(stdGaussian (Gin n)),
      ∀ i j, eig v x i = lamTop v x → eig v x j = lamTop v x → i = j := by
  have hmeas : ∀ k : ℕ, Measurable fun x : Gin n =>
      ∫⁻ g : Gin n, ENNReal.ofReal (secDiff v (tk k) x g / tk k ^ 2) ∂(stdGaussian (Gin n)) := by
    intro k
    have h0 : Measurable fun p : Gin n × Gin n =>
        ENNReal.ofReal (secDiff v (tk k) p.1 p.2 / tk k ^ 2) :=
      ENNReal.measurable_ofReal.comp ((continuous_secDiff v (tk k)).measurable.div_const _)
    exact h0.lintegral_prod_right'
  have hL : Measurable fun x : Gin n => liminf (fun k : ℕ => ∫⁻ g : Gin n,
      ENNReal.ofReal (secDiff v (tk k) x g / tk k ^ 2) ∂(stdGaussian (Gin n))) atTop :=
    Measurable.liminf hmeas
  have hfin : ∫⁻ x : Gin n, liminf (fun k : ℕ => ∫⁻ g : Gin n,
      ENNReal.ofReal (secDiff v (tk k) x g / tk k ^ 2) ∂(stdGaussian (Gin n))) atTop
      ∂(stdGaussian (Gin n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (b := ENNReal.ofReal (∫ x, lamTop v x ∂(stdGaussian (Gin n)))) ?_
    refine (lintegral_liminf_le hmeas).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun k =>
      lintegral_secDiff_le v (tk_pos k))).trans ?_
    simp
  filter_upwards [ae_lt_top hL hfin] with x hx i j hi hj
  by_contra hij
  obtain ⟨i0, hmax⟩ := Finite.exists_max (eig v x)
  have htop := lamTop_eq_eig v x hmax
  have hmaxi : ∀ l, eig v x l ≤ eig v x i := by
    intro l
    rw [hi, htop]
    exact hmax l
  have h := liminf_secDiff_eq_top hv x hij hmaxi (by rw [hi, hj])
  rw [h] at hx
  exact lt_irrefl _ hx

end Main

end

end GaussHerm
