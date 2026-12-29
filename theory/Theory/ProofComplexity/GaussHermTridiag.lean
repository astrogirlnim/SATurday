import Theory.ProofComplexity.GaussHermModel

/-!
# One Householder step on the Gaussian Hermitian matrix, and the tridiagonal marginals

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file follows the tridiagonalization
paragraph of Appendix B of that paper (after Dumitriu and Edelman, "Matrix models for beta
ensembles", J. Math. Phys. 43 (2002), and Trotter). The Lean development here was written from the
paper and the published literature. It does not use, and is not derived from, the Lean code that
accompanies the paper.

Where we differ from the paper: the paper states the joint law of the tridiagonal entries. We prove
only the marginal law of each entry, which is all that the union bound of Appendix B uses, and for
that no independence between different steps is needed. The unitary `W c` used at each step is a
parameter here: the laws hold for every measurable choice.

Main results, for `A` with law `gaussHerm n v`:
* `gaussHerm_map_stepMat`: after one step the remaining block again has law `gaussHerm`.
* `map_tdDiag`: every diagonal entry of the tridiagonal form has law `N(0, v)`.
* `map_tdOff`: the off-diagonal entry with `m` rows below it has the law of `√(v/2) ‖g‖`, `g` a
  standard Gaussian vector of `ℂ^m` (so its square is `v` times a sum of `m` independent mean-one
  exponentials, the paper's `Y_m`).

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 1, session 1
-/

namespace GaussHerm

open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped RealInnerProductSpace ComplexConjugate NNReal

noncomputable section

instance instFiniteDimensionalEuc (m : ℕ) : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin m)) :=
  FiniteDimensional.trans ℝ ℂ _

/-! ## The lower right block -/

/-- A matrix of `Gin n` as the lower right block of a matrix of `Gin (n + 1)`, zero elsewhere. -/
def blockEmbFun {n : ℕ} (y : Gin n) : Gin (n + 1) :=
  toLp 2 fun p => Fin.cases 0 (fun i => Fin.cases 0 (fun j => y (i, j)) p.2) p.1

@[simp] theorem blockEmbFun_zero_left {n : ℕ} (y : Gin n) (j : Fin (n + 1)) :
    blockEmbFun y (0, j) = 0 := rfl
@[simp] theorem blockEmbFun_zero_right {n : ℕ} (y : Gin n) (i : Fin (n + 1)) :
    blockEmbFun y (i, 0) = 0 := by
  cases i using Fin.cases <;> rfl
@[simp] theorem blockEmbFun_succ {n : ℕ} (y : Gin n) (i j : Fin n) :
    blockEmbFun y (i.succ, j.succ) = y (i, j) := rfl

theorem norm_sq_gin_succ {n : ℕ} (x : Gin (n + 1)) :
    ‖x‖ ^ 2 = ‖x (0, 0)‖ ^ 2 + ∑ j : Fin n, ‖x (0, j.succ)‖ ^ 2
      + ∑ i : Fin n, ‖x (i.succ, 0)‖ ^ 2 + ∑ i : Fin n, ∑ j : Fin n, ‖x (i.succ, j.succ)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
  ring

/-- The embedding of the lower right block, a linear isometry. -/
def blockEmb (n : ℕ) : Gin n →ₗᵢ[ℝ] Gin (n + 1) where
  toFun := blockEmbFun
  map_add' x y := by
    ext ⟨i, j⟩
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blockEmbFun]
  map_smul' r x := by
    ext ⟨i, j⟩
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blockEmbFun]
  norm_map' y := by
    have h2 : ‖blockEmbFun y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_gin_succ, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

@[simp] theorem blockEmb_apply {n : ℕ} (y : Gin n) : blockEmb n y = blockEmbFun y := rfl

/-- The lower right block of a matrix of `Gin (n + 1)`. -/
def blockProj (n : ℕ) : Gin (n + 1) →L[ℝ] Gin n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => toLp 2 fun p => x (p.1.succ, p.2.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem blockProj_apply {n : ℕ} (x : Gin (n + 1)) (p : Fin n × Fin n) :
    blockProj n x p = x (p.1.succ, p.2.succ) := rfl

theorem inner_blockEmb {n : ℕ} (x : Gin (n + 1)) (y : Gin n) :
    ⟪x, blockEmb n y⟫ = ⟪blockProj n x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ]

/-! ## One Householder step -/

theorem measurable_ofMat_comp {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → Matrix (Fin n) (Fin n) ℂ} (hf : ∀ i j, Measurable fun a => f a i j) :
    Measurable fun a => ofMat (f a) :=
  (MeasurableEquiv.toLp 2 (Fin n × Fin n → ℂ)).measurable.comp
    (measurable_pi_lambda _ fun p => hf p.1 p.2)

/-- The first column of `A` below the diagonal. -/
def colTail {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Fin n → ℂ := fun i => A i.succ 0

theorem measurable_colTail {n : ℕ} : Measurable (colTail (n := n)) := by
  refine measurable_pi_lambda _ fun i => ?_
  exact (measurable_pi_apply (0 : Fin (n + 1))).comp (measurable_pi_apply i.succ)

/-- A measurable choice of a unitary matrix for each vector. -/
structure UChoice (n : ℕ) where
  /-- the unitary matrix chosen for the vector `c` -/
  W : (Fin n → ℂ) → Matrix.unitaryGroup (Fin n) ℂ
  measurable : ∀ i j, Measurable fun c => (W c).1 i j

/-- One step of the reduction: conjugate the lower right block by the unitary chosen for the first
column. -/
def stepMat {n : ℕ} (W : UChoice n) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (W.W (colTail A)).1 * A.submatrix Fin.succ Fin.succ * star (W.W (colTail A)).1

theorem measurable_stepMat {n : ℕ} (W : UChoice n) : Measurable (stepMat W) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [stepMat, Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply]
  refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ ?_
  · refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
    · exact (W.measurable i k).comp measurable_colTail
    · exact (measurable_pi_apply l.succ).comp (measurable_pi_apply k.succ)
  · exact Complex.continuous_conj.measurable.comp ((W.measurable j l).comp measurable_colTail)

theorem submatrix_hermOf {n : ℕ} (v : ℝ) (x : Gin (n + 1)) :
    (hermOf v x).submatrix Fin.succ Fin.succ = hermOf v (blockProj n x) := by
  ext i j
  simp [hermOf_apply]

theorem colTail_hermOf_add {n : ℕ} (v : ℝ) (x : Gin (n + 1)) (y : Gin n) :
    colTail (hermOf v (x + blockEmb n y)) = colTail (hermOf v x) := by
  funext i
  simp [colTail, hermOf_apply]

theorem stepMat_hermOf {n : ℕ} (v : ℝ) (W : UChoice n) (x : Gin (n + 1)) :
    stepMat W (hermOf v x)
      = hermOf v (conjL (W.W (colTail (hermOf v x))) (blockProj n x)) := by
  simp only [stepMat, hermOf_conjL, submatrix_hermOf]

theorem measurable_conjL_choice {n : ℕ} (W : UChoice n) :
    Measurable fun p : (Fin n → ℂ) × Gin n => conjL (W.W p.1) p.2 := by
  refine measurable_ofMat_comp fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.star_apply, toMat_apply]
  refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ ?_
  · refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
    · exact (W.measurable i k).comp measurable_fst
    · have : Measurable fun x : Gin n => x (k, l) := by fun_prop
      exact this.comp measurable_snd
  · exact Complex.continuous_conj.measurable.comp ((W.measurable j l).comp measurable_fst)

/-- The Gaussian form of the step: the conjugated lower right block of a standard Gaussian point
of `Gin (n + 1)` is a standard Gaussian point of `Gin n`. -/
theorem stdGaussian_map_step {n : ℕ} (v : ℝ) (W : UChoice n) :
    (stdGaussian (Gin (n + 1))).map
      (fun x : Gin (n + 1) => conjL (W.W (colTail (hermOf v x))) (blockProj n x))
      = stdGaussian (Gin n) :=
  stdGaussian_map_randomIsometry (E := Gin (n + 1)) (G := Gin n) (X := Fin n → ℂ)
    (blockEmb n) (blockProj n) inner_blockEmb
    (fun x : Gin (n + 1) => colTail (hermOf v x))
    (measurable_colTail.comp (measurable_hermOf v)) (colTail_hermOf_add v)
    (fun c => conjL (W.W c)) (measurable_conjL_choice W)

theorem measurable_step {n : ℕ} (v : ℝ) (W : UChoice n) :
    Measurable fun x : Gin (n + 1) => conjL (W.W (colTail (hermOf v x))) (blockProj n x) := by
  have hc : Measurable fun x : Gin (n + 1) => colTail (hermOf v x) :=
    measurable_colTail.comp (measurable_hermOf v)
  refine measurable_ofMat_comp fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.star_apply, toMat_apply, blockProj_apply]
  refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ ?_
  · refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
    · exact (W.measurable i k).comp hc
    · have : Measurable fun x : Gin (n + 1) => x (k.succ, l.succ) := by fun_prop
      exact this
  · exact Complex.continuous_conj.measurable.comp ((W.measurable j l).comp hc)

/-- After one step, the remaining block is again a Gaussian Hermitian matrix. -/
theorem gaussHerm_map_stepMat {n : ℕ} (v : ℝ) (W : UChoice n) :
    (gaussHerm (n + 1) v).map (stepMat W) = gaussHerm n v := by
  have hfun : stepMat W ∘ hermOf v
      = hermOf v ∘ fun x : Gin (n + 1) => conjL (W.W (colTail (hermOf v x))) (blockProj n x) :=
    funext fun x => stepMat_hermOf v W x
  unfold gaussHerm
  rw [Measure.map_map (measurable_stepMat W) (measurable_hermOf v), hfun,
    ← Measure.map_map (measurable_hermOf v) (measurable_step v W), stdGaussian_map_step]

/-! ## The laws of the first diagonal entry and of the first column -/

theorem stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  congr 1
  rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  first
    | (simp; done)
    | (simp; ring)

/-- The real part of the corner entry, as a continuous linear functional. -/
def reCorner (n : ℕ) : Gin (n + 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (x (0, 0)).re
      map_add' := fun _ _ => by simp
      map_smul' := fun r x => by
        show ((r : ℂ) * x (0, 0)).re = r * (x (0, 0)).re
        simp }

/-- A real number as the corner entry of a matrix that is zero elsewhere. -/
def cornerEmb (n : ℕ) : ℝ →L[ℝ] Gin (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => toLp 2 fun p => if p = (0, 0) then (r : ℂ) else 0
      map_add' := fun a b => by
        ext p
        by_cases hp : p = (0, 0) <;> simp [hp]
      map_smul' := fun a b => by
        ext p
        show (if p = (0, 0) then ((a * b : ℝ) : ℂ) else 0)
          = (a : ℂ) * (if p = (0, 0) then (b : ℂ) else 0)
        by_cases hp : p = (0, 0) <;> simp [hp] }

theorem stdGaussian_map_reCorner (n : ℕ) :
    (stdGaussian (Gin (n + 1))).map (reCorner n) = gaussianReal 0 1 := by
  rw [← stdGaussian_real]
  refine stdGaussian_map_of_rightInverse (reCorner n) (cornerEmb n) ?_ ?_ ?_
  · intro r
    show ((if ((0 : Fin (n + 1)), (0 : Fin (n + 1))) = (0, 0) then (r : ℂ) else 0)).re = r
    simp
  · intro x
    show ‖(x (0, 0)).re‖ ≤ ‖x‖
    calc ‖(x (0, 0)).re‖ ≤ ‖x (0, 0)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ := PiLp.norm_apply_le x (0, 0)
  · intro r
    have h2 : ‖cornerEmb n r‖ ^ 2 = ‖r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      show ∑ p : Fin (n + 1) × Fin (n + 1), ‖(if p = (0, 0) then (r : ℂ) else 0)‖ ^ 2 = ‖r‖ ^ 2
      rw [Finset.sum_eq_single (0, 0)]
      · simp
      · intro p _ hp
        simp [hp]
      · simp
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2)

/-- The corner entry of the Gaussian Hermitian matrix is a real Gaussian of variance `v`. -/
theorem gaussHerm_map_corner (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (gaussHerm (n + 1) v).map (fun A => (A 0 0).re) = gaussianReal 0 v.toNNReal := by
  have hm : Measurable fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => (A 0 0).re :=
    Complex.measurable_re.comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
  have hfun : (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => (A 0 0).re) ∘ hermOf v
      = (fun r => Real.sqrt v * r) ∘ reCorner n := by
    funext x
    show (hermOf v x 0 0).re = Real.sqrt v * (x (0, 0)).re
    rw [hermOf_apply]
    simp
    ring
  unfold gaussHerm
  rw [Measure.map_map hm (measurable_hermOf v), hfun,
    ← Measure.map_map (measurable_const_mul _) (reCorner n).continuous.measurable,
    stdGaussian_map_reCorner, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]

/-- `1 / √2`. -/
def invSqrt2 : ℝ := (Real.sqrt 2)⁻¹

theorem invSqrt2_nonneg : 0 ≤ invSqrt2 := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem invSqrt2_mul_self : invSqrt2 * invSqrt2 = 1 / 2 := by
  unfold invSqrt2
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem invSqrt2_mul_self_complex : (invSqrt2 : ℂ) * (invSqrt2 : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, invSqrt2_mul_self]
  norm_num

theorem norm_invSqrt2_mul_sq (z : ℂ) : ‖(invSqrt2 : ℂ) * z‖ ^ 2 = 1 / 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two invSqrt2,
    invSqrt2_mul_self]

/-- The first column below the diagonal, symmetrized and scaled to a coisometry. -/
def colMap (n : ℕ) : Gin (n + 1) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => toLp 2 fun i => (invSqrt2 : ℂ) * (x (i.succ, 0) + conj (x (0, i.succ)))
      map_add' := fun x y => by
        ext i
        simp
        ring
      map_smul' := fun r x => by
        ext i
        show (invSqrt2 : ℂ) * ((r : ℂ) * x (i.succ, 0) + conj ((r : ℂ) * x (0, i.succ)))
          = (r : ℂ) * ((invSqrt2 : ℂ) * (x (i.succ, 0) + conj (x (0, i.succ))))
        simp
        ring }

@[simp] theorem colMap_apply {n : ℕ} (x : Gin (n + 1)) (i : Fin n) :
    colMap n x i = (invSqrt2 : ℂ) * (x (i.succ, 0) + conj (x (0, i.succ))) := rfl

/-- A right inverse of `colMap`. -/
def colEmb (n : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℝ] Gin (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => toLp 2 fun p =>
        Fin.cases (Fin.cases 0 (fun j => (invSqrt2 : ℂ) * conj (y j)) p.2)
          (fun i => Fin.cases ((invSqrt2 : ℂ) * y i) (fun _ => 0) p.2) p.1
      map_add' := fun x y => by
        ext ⟨i, j⟩
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp [mul_add]
      map_smul' := fun r x => by
        ext ⟨i, j⟩
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · show (0 : ℂ) = (r : ℂ) * 0
          simp
        · show (invSqrt2 : ℂ) * conj ((r : ℂ) * x j) = (r : ℂ) * ((invSqrt2 : ℂ) * conj (x j))
          simp
          ring
        · show (invSqrt2 : ℂ) * ((r : ℂ) * x i) = (r : ℂ) * ((invSqrt2 : ℂ) * x i)
          ring
        · show (0 : ℂ) = (r : ℂ) * 0
          simp }

@[simp] theorem colEmb_zero_zero {n : ℕ} (y : EuclideanSpace ℂ (Fin n)) :
    colEmb n y (0, 0) = 0 := rfl
@[simp] theorem colEmb_zero_succ {n : ℕ} (y : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    colEmb n y (0, j.succ) = (invSqrt2 : ℂ) * conj (y j) := rfl
@[simp] theorem colEmb_succ_zero {n : ℕ} (y : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    colEmb n y (i.succ, 0) = (invSqrt2 : ℂ) * y i := rfl
@[simp] theorem colEmb_succ_succ {n : ℕ} (y : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    colEmb n y (i.succ, j.succ) = 0 := rfl

theorem stdGaussian_map_colMap (n : ℕ) :
    (stdGaussian (Gin (n + 1))).map (colMap n) = stdGaussian (EuclideanSpace ℂ (Fin n)) := by
  refine stdGaussian_map_of_rightInverse (colMap n) (colEmb n) ?_ ?_ ?_
  · intro y
    ext i
    rw [colMap_apply, colEmb_succ_zero, colEmb_zero_succ]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    linear_combination (2 * y i) * invSqrt2_mul_self_complex
  · intro x
    have h2 : ‖colMap n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, norm_sq_gin_succ]
      have h1 : ∀ i : Fin n, ‖colMap n x i‖ ^ 2
          ≤ ‖x (i.succ, 0)‖ ^ 2 + ‖x (0, i.succ)‖ ^ 2 := by
        intro i
        rw [colMap_apply, norm_invSqrt2_mul_sq]
        have ht := norm_add_le (x (i.succ, 0)) (conj (x (0, i.succ)))
        rw [RCLike.norm_conj] at ht
        nlinarith [sq_nonneg (‖x (i.succ, 0)‖ - ‖x (0, i.succ)‖), norm_nonneg (x (i.succ, 0)),
          norm_nonneg (x (0, i.succ)),
          norm_nonneg (x (i.succ, 0) + conj (x (0, i.succ)))]
      have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      rw [Finset.sum_add_distrib] at h3
      have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖x (i.succ, j.succ)‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [sq_nonneg ‖x (0, 0)‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  · intro y
    have h2 : ‖colEmb n y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_gin_succ, EuclideanSpace.norm_sq_eq]
      simp only [colEmb_zero_zero, colEmb_zero_succ, colEmb_succ_zero, colEmb_succ_succ,
        norm_invSqrt2_mul_sq, RCLike.norm_conj, norm_zero, ← Finset.mul_sum]
      simp
      ring
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2)

/-- The Euclidean norm of a vector of `ℂ^n`. -/
def l2 {n : ℕ} (c : Fin n → ℂ) : ℝ := ‖(toLp 2 c : EuclideanSpace ℂ (Fin n))‖

theorem measurable_l2 {n : ℕ} : Measurable (l2 (n := n)) :=
  measurable_norm.comp (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurable

theorem l2_colTail_hermOf {n : ℕ} {v : ℝ} (x : Gin (n + 1)) :
    l2 (colTail (hermOf v x)) = Real.sqrt v * invSqrt2 * ‖colMap n x‖ := by
  have h : (toLp 2 (colTail (hermOf v x)) : EuclideanSpace ℂ (Fin n))
      = ((Real.sqrt v * invSqrt2 : ℝ) : ℂ) • colMap n x := by
    ext i
    show hermOf v x i.succ 0 = ((Real.sqrt v * invSqrt2 : ℝ) : ℂ) * colMap n x i
    rw [hermOf_apply, colMap_apply]
    push_cast
    linear_combination (-(Real.sqrt v : ℂ) * (x (i.succ, 0) + conj (x (0, i.succ))))
      * invSqrt2_mul_self_complex
  unfold l2
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) invSqrt2_nonneg)]

/-- The norm of the first column below the diagonal has the law of `√(v/2) ‖g‖` for a standard
Gaussian vector `g` of `ℂ^n`. -/
theorem gaussHerm_map_l2_colTail (n : ℕ) (v : ℝ) :
    (gaussHerm (n + 1) v).map (fun A => l2 (colTail A))
      = (stdGaussian (EuclideanSpace ℂ (Fin n))).map (fun g => Real.sqrt v * invSqrt2 * ‖g‖) := by
  have hm : Measurable fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => l2 (colTail A) :=
    measurable_l2.comp measurable_colTail
  have hg : Measurable fun g : EuclideanSpace ℂ (Fin n) => Real.sqrt v * invSqrt2 * ‖g‖ :=
    measurable_norm.const_mul _
  have hfun : (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => l2 (colTail A)) ∘ hermOf v
      = (fun g : EuclideanSpace ℂ (Fin n) => Real.sqrt v * invSqrt2 * ‖g‖) ∘ colMap n :=
    funext fun x => l2_colTail_hermOf x
  unfold gaussHerm
  rw [Measure.map_map hm (measurable_hermOf v), hfun,
    ← Measure.map_map hg (colMap n).continuous.measurable, stdGaussian_map_colMap]

/-! ## The tridiagonal entries and their marginal laws -/

/-- The `k`-th diagonal entry of the tridiagonal form reached by the steps `Ws`. -/
def tdDiag (Ws : ∀ n, UChoice n) : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, A, 0 => (A 0 0).re
  | n + 1, A, k + 1 => tdDiag Ws n (stepMat (Ws n) A) k

/-- The `k`-th off-diagonal entry of the tridiagonal form reached by the steps `Ws`. -/
def tdOff (Ws : ∀ n, UChoice n) : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, A, 0 => l2 (colTail A)
  | n + 1, A, k + 1 => tdOff Ws n (stepMat (Ws n) A) k

theorem measurable_tdDiag (Ws : ∀ n, UChoice n) :
    ∀ (n k : ℕ), Measurable fun A => tdDiag Ws n A k
  | 0, _ => measurable_const
  | _ + 1, 0 => Complex.measurable_re.comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
  | n + 1, k + 1 => (measurable_tdDiag Ws n k).comp (measurable_stepMat (Ws n))

theorem measurable_tdOff (Ws : ∀ n, UChoice n) :
    ∀ (n k : ℕ), Measurable fun A => tdOff Ws n A k
  | 0, _ => measurable_const
  | _ + 1, 0 => measurable_l2.comp measurable_colTail
  | n + 1, k + 1 => (measurable_tdOff Ws n k).comp (measurable_stepMat (Ws n))

/-- Every diagonal entry of the tridiagonal form of a Gaussian Hermitian matrix is a real
Gaussian of variance `v`. -/
theorem map_tdDiag (Ws : ∀ n, UChoice n) {v : ℝ} (hv : 0 ≤ v) :
    ∀ (n k : ℕ), k < n →
      (gaussHerm n v).map (fun A => tdDiag Ws n A k) = gaussianReal 0 v.toNNReal
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => gaussHerm_map_corner n hv
  | n + 1, k + 1, h => by
    have ih := map_tdDiag Ws hv n k (Nat.lt_of_succ_lt_succ h)
    rw [← gaussHerm_map_stepMat v (Ws n),
      Measure.map_map (measurable_tdDiag Ws n k) (measurable_stepMat (Ws n))] at ih
    exact ih

/-- The off-diagonal entry of the tridiagonal form with `m` rows below it has the law of
`√(v/2) ‖g‖`, where `g` is a standard Gaussian vector of `ℂ^m`. -/
theorem map_tdOff (Ws : ∀ n, UChoice n) (v : ℝ) (m : ℕ) :
    ∀ (n k : ℕ), n = k + 1 + m →
      (gaussHerm n v).map (fun A => tdOff Ws n A k)
        = (stdGaussian (EuclideanSpace ℂ (Fin m))).map (fun g => Real.sqrt v * invSqrt2 * ‖g‖)
  | 0, _, h => by omega
  | n + 1, 0, h => by
    obtain rfl : n = m := by omega
    exact gaussHerm_map_l2_colTail n v
  | n + 1, k + 1, h => by
    have ih := map_tdOff Ws v m n k (by omega)
    rw [← gaussHerm_map_stepMat v (Ws n),
      Measure.map_map (measurable_tdOff Ws n k) (measurable_stepMat (Ws n))] at ih
    exact ih

end

end GaussHerm
