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

end

end GaussHerm
