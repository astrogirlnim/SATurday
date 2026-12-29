import Theory.ProofComplexity.GaussHermStd
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Gaussian Hermitian matrix and its invariance under unitary conjugation

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file follows the definition of the
normalized complex Hermitian Gaussian matrix in Section 5 of that paper and the first step of
Appendix B. The Lean development here was written from the paper and the published literature. It
does not use, and is not derived from, the Lean code that accompanies the paper.

Our model. The paper takes independent Gaussian entries on and above the diagonal. We take the
Hermitian part of a square matrix of independent complex Gaussians instead: `x` is a standard
Gaussian vector of the real inner product space `Gin n = ℂ^(n × n)` (Frobenius norm), and
`hermOf v x = (√v / 2) (X + Xᴴ)`. The law `gaussHerm n v` is the same as the paper's (diagonal
entries real `N(0, v)`, off-diagonal entries complex with `E |a|² = v`, independent up to
symmetry), and unitary conjugation becomes an isometry of `Gin n`, so invariance follows from the
invariance of the standard Gaussian (`gaussHerm_map_conj`).

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 1, session 1
-/

namespace GaussHerm

open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

/-- The space of `n × n` complex matrices with the Frobenius norm, as a real inner product
space. -/
abbrev Gin (n : ℕ) : Type := EuclideanSpace ℂ (Fin n × Fin n)

instance instFiniteDimensionalGin (n : ℕ) : FiniteDimensional ℝ (Gin n) :=
  FiniteDimensional.trans ℝ ℂ (Gin n)

/-- The matrix of a point of `Gin n`. -/
def toMat {n : ℕ} (x : Gin n) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (i, j)

/-- The point of `Gin n` of a matrix. -/
def ofMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Gin n := toLp 2 fun p => A p.1 p.2

@[simp] theorem toMat_apply {n : ℕ} (x : Gin n) (i j : Fin n) : toMat x i j = x (i, j) := rfl
@[simp] theorem ofMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin n) :
    ofMat A p = A p.1 p.2 := rfl
@[simp] theorem toMat_ofMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : toMat (ofMat A) = A := rfl
@[simp] theorem ofMat_toMat {n : ℕ} (x : Gin n) : ofMat (toMat x) = x := rfl

theorem toMat_add {n : ℕ} (x y : Gin n) : toMat (x + y) = toMat x + toMat y := rfl

theorem toMat_smul {n : ℕ} (r : ℝ) (x : Gin n) : toMat (r • x) = (r : ℂ) • toMat x := by
  ext i j
  simp [toMat]

theorem ofMat_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : ofMat (A + B) = ofMat A + ofMat B :=
  rfl

/-- The squared norm of `Gin n` is the trace of `Xᴴ X`. -/
theorem norm_sq_eq_trace {n : ℕ} (x : Gin n) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = ((toMat x)ᴴ * toMat x).trace := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    toMat_apply, Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

theorem norm_ofMat_eq_of_trace {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : (Aᴴ * A).trace = (Bᴴ * B).trace) : ‖ofMat A‖ = ‖ofMat B‖ := by
  have h2 : ‖ofMat A‖ ^ 2 = ‖ofMat B‖ ^ 2 := by
    have := norm_sq_eq_trace (ofMat A)
    have h' := norm_sq_eq_trace (ofMat B)
    rw [toMat_ofMat] at this h'
    rw [h, ← h'] at this
    exact_mod_cast this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- Conjugation by a unitary matrix, as a linear isometric equivalence of `Gin n`. -/
def conjL {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : Gin n ≃ₗᵢ[ℝ] Gin n where
  toFun x := ofMat (U.1 * toMat x * star U.1)
  invFun x := ofMat (star U.1 * toMat x * U.1)
  map_add' x y := by
    rw [toMat_add, Matrix.mul_add, Matrix.add_mul, ofMat_add]
  map_smul' r x := by
    have e : toMat (r • x) = (r : ℂ) • toMat x := toMat_smul r x
    show ofMat (U.1 * toMat (r • x) * star U.1) = r • ofMat (U.1 * toMat x * star U.1)
    rw [e, Matrix.mul_smul, Matrix.smul_mul]
    ext p
    simp only [ofMat_apply]
    first
      | rw [Matrix.smul_apply, Complex.real_smul]
      | (rw [Matrix.smul_apply]; simp)
  left_inv x := by
    have h := Matrix.UnitaryGroup.star_mul_self U
    show ofMat (star U.1 * (U.1 * toMat x * star U.1) * U.1) = x
    have : star U.1 * (U.1 * toMat x * star U.1) * U.1
        = (star U.1 * U.1) * toMat x * (star U.1 * U.1) := by
      simp only [Matrix.mul_assoc]
    rw [this, h, Matrix.one_mul, Matrix.mul_one, ofMat_toMat]
  right_inv x := by
    have h : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
    show ofMat (U.1 * (star U.1 * toMat x * U.1) * star U.1) = x
    have : U.1 * (star U.1 * toMat x * U.1) * star U.1
        = (U.1 * star U.1) * toMat x * (U.1 * star U.1) := by
      simp only [Matrix.mul_assoc]
    rw [this, h, Matrix.one_mul, Matrix.mul_one, ofMat_toMat]
  norm_map' x := by
    have h := Matrix.UnitaryGroup.star_mul_self U
    show ‖ofMat (U.1 * toMat x * star U.1)‖ = ‖x‖
    rw [← ofMat_toMat x]
    apply norm_ofMat_eq_of_trace
    rw [toMat_ofMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose U.1, star_star]
    have : U.1 * ((toMat x)ᴴ * star U.1) * (U.1 * toMat x * star U.1)
        = U.1 * ((toMat x)ᴴ * ((star U.1 * U.1) * toMat x) * star U.1) := by
      simp only [Matrix.mul_assoc]
    rw [this, h, Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

theorem toMat_conjL {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : Gin n) :
    toMat (conjL U x) = U.1 * toMat x * star U.1 := rfl

/-- The Hermitian matrix `(√v / 2) (X + Xᴴ)` of a point of `Gin n`. -/
def hermOf {n : ℕ} (v : ℝ) (x : Gin n) : Matrix (Fin n) (Fin n) ℂ :=
  ((Real.sqrt v / 2 : ℝ) : ℂ) • (toMat x + (toMat x)ᴴ)

theorem hermOf_apply {n : ℕ} (v : ℝ) (x : Gin n) (i j : Fin n) :
    hermOf v x i j = ((Real.sqrt v / 2 : ℝ) : ℂ) * (x (i, j) + conj (x (j, i))) := by
  simp [hermOf]

theorem hermOf_isHermitian {n : ℕ} (v : ℝ) (x : Gin n) : (hermOf v x).IsHermitian := by
  ext i j
  simp [hermOf_apply, add_comm]

theorem hermOf_conjL {n : ℕ} (v : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ) (x : Gin n) :
    hermOf v (conjL U x) = U.1 * hermOf v x * star U.1 := by
  unfold hermOf
  rw [toMat_conjL, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← Matrix.star_eq_conjTranspose U.1, ← Matrix.star_eq_conjTranspose (star U.1), star_star,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

/-- The product measurable structure on matrices (Mathlib has no instance). Scoped to this
namespace. -/
scoped instance instMeasurableSpaceMatrix {n : ℕ} : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) :=
  MeasurableSpace.pi

theorem measurable_hermOf {n : ℕ} (v : ℝ) : Measurable (hermOf (n := n) v) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [hermOf_apply]
  fun_prop

/-- The law of the `n × n` Gaussian Hermitian matrix with entry variance `v` (the paper's
normalization is `v = 1 / b` at `n = b`). -/
def gaussHerm (n : ℕ) (v : ℝ) : Measure (Matrix (Fin n) (Fin n) ℂ) :=
  (stdGaussian (Gin n)).map (hermOf v)

instance (n : ℕ) (v : ℝ) : IsProbabilityMeasure (gaussHerm n v) :=
  Measure.isProbabilityMeasure_map (measurable_hermOf v).aemeasurable

/-- The Gaussian Hermitian matrix is almost surely Hermitian. -/
theorem gaussHerm_isHermitian (n : ℕ) (v : ℝ) :
    ∀ᵐ A ∂(gaussHerm n v), A.IsHermitian := by
  rw [gaussHerm, ae_map_iff (measurable_hermOf v).aemeasurable]
  · exact Filter.Eventually.of_forall fun x => hermOf_isHermitian v x
  · have : {A : Matrix (Fin n) (Fin n) ℂ | A.IsHermitian} = ⋂ i, ⋂ j, {A | conj (A j i) = A i j} := by
      ext A
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h i j
        have := congrFun (congrFun h i) j
        simpa using this
      · intro h
        ext i j
        simpa using h i j
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

/-- Unitary invariance: for a fixed unitary `U`, `U A Uᴴ` has the law of `A`. -/
theorem gaussHerm_map_conj (n : ℕ) (v : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (gaussHerm n v).map (fun A => U.1 * A * star U.1) = gaussHerm n v := by
  have hm : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ => U.1 * A * star U.1) := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    simp only [Matrix.mul_apply]
    fun_prop
  rw [gaussHerm, Measure.map_map hm (measurable_hermOf v)]
  have : (fun A : Matrix (Fin n) (Fin n) ℂ => U.1 * A * star U.1) ∘ hermOf v
      = hermOf v ∘ conjL U := by
    funext x
    simp [hermOf_conjL]
  rw [this, ← Measure.map_map (measurable_hermOf v) (conjL U).continuous.measurable,
    stdGaussian_map]

end

end GaussHerm
