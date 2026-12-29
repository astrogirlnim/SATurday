import Theory.ProofComplexity.GaussHermSpectrum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The characteristic polynomial of the comparison matrix

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file is the algebraic half of the
third step of Appendix B of that paper: the characteristic polynomials of the deterministic
tridiagonal matrix are rescaled Hermite polynomials, and they satisfy Hermite's differential
equation (C. Hermite, 1864; textbook material, e.g. Szegő, Orthogonal Polynomials, Chapter 5).
The Lean development here was written from the paper and the published literature. It does not
use, and is not derived from, the Lean code that accompanies the paper.

The polynomials are defined here by their three-term recurrence, with the variance `v` as a
parameter, so no square root appears: `hq v (k+2) = X * hq v (k+1) - v (k+1) * hq v k`.
For `v = 1` these are the probabilists' Hermite polynomials.

* `derivative_hq_succ`: `(hq v (k+1))' = (k+1) hq v k`.
* `hq_ode`: `v q'' - X q' + n q = 0` for `q = hq v n`.
* `det_zJ`: `det (z - jMat n v) = (hq v n)(z)` (expansion along the first row and column).
* `det_sub_eq_prod_lam`: for a Hermitian `A`, `det (z - A) = ∏ (z - lam A k)`.
* `resolvent_identity`: for `z` above every eigenvalue `μ_k` of `jMat n v`, with
  `S₁ = Σ 1 / (z - μ_k)` and `S₂ = Σ 1 / (z - μ_k)²`: `v (S₁² - S₂) - z S₁ + n = 0`.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 3, session 4
-/

namespace GaussHerm

open Matrix Polynomial Real

noncomputable section

/-! ## The polynomials -/

/-- The rescaled Hermite polynomials, by their three-term recurrence. -/
def hq (v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | (k + 2) => X * hq v (k + 1) - C (v * ((k : ℝ) + 1)) * hq v k

theorem hq_zero (v : ℝ) : hq v 0 = 1 := rfl

theorem hq_one (v : ℝ) : hq v 1 = X := rfl

theorem hq_succ_succ (v : ℝ) (k : ℕ) :
    hq v (k + 2) = X * hq v (k + 1) - C (v * ((k : ℝ) + 1)) * hq v k := rfl

theorem derivative_hq_succ (v : ℝ) (k : ℕ) :
    derivative (hq v (k + 1)) = C ((k : ℝ) + 1) * hq v k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [hq_one, hq_zero]
  | one =>
    rw [hq_succ_succ, hq_one, hq_zero, mul_one]
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, Nat.cast_zero,
      Nat.cast_one, zero_add, map_add, map_one]
    ring
  | more k ih1 ih2 =>
    have e : hq v (k + 2 + 1) = X * hq v (k + 2) - C (v * (((k + 1 : ℕ) : ℝ) + 1)) * hq v (k + 1) :=
      rfl
    have ih2' : derivative (hq v (k + 2)) = C (((k + 1 : ℕ) : ℝ) + 1) * hq v (k + 1) := ih2
    have c2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 1 + 1 := by push_cast; ring
    rw [e, c2]
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, ih2', ih1]
    rw [hq_succ_succ v k]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_mul]
    ring

/-- Hermite's differential equation. -/
theorem hq_ode (v : ℝ) (n : ℕ) :
    C v * derivative (derivative (hq v n)) - X * derivative (hq v n) + C (n : ℝ) * hq v n = 0 := by
  rcases n with _ | _ | k
  · simp [hq_zero]
  · simp [hq_one]
  · rw [derivative_hq_succ v (k + 1)]
    simp only [derivative_mul, derivative_C, derivative_hq_succ v k, hq_succ_succ v k]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_mul]
    ring

theorem hq_ode_eval (v : ℝ) (n : ℕ) (z : ℝ) :
    v * (derivative (derivative (hq v n))).eval z - z * (derivative (hq v n)).eval z
      + n * (hq v n).eval z = 0 := by
  have h := congrArg (Polynomial.eval z) (hq_ode v n)
  simpa using h

/-! ## The determinant of `z - jMat n v` -/

/-- The entries of `z - jMat n v`, as a real function of two natural numbers. -/
def zE (n : ℕ) (v z : ℝ) (i j : ℕ) : ℝ :=
  (if i = j then z else 0)
    - (if i + 1 = j ∨ j + 1 = i then √v * √((n - 1 - min i j : ℕ) : ℝ) else 0)

/-- The matrix `z - jMat n v`. -/
def zJ (n : ℕ) (v z : ℝ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ((zE n v z i j : ℝ) : ℂ)

theorem zJ_eq (n : ℕ) (v z : ℝ) : zJ n v z = (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - jMat n v := by
  ext i j
  simp only [zJ, zE, Matrix.of_apply, jMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.ext_iff, smul_eq_mul]
  split_ifs <;> simp

theorem zE_succ_succ (n : ℕ) (v z : ℝ) (i j : ℕ) : zE (n + 1) v z (i + 1) (j + 1) = zE n v z i j := by
  have h : n + 1 - 1 - min (i + 1) (j + 1) = n - 1 - min i j := by omega
  simp only [zE, h, add_left_inj]

theorem zE_zero_zero (n : ℕ) (v z : ℝ) : zE n v z 0 0 = z := by simp [zE]

theorem zE_zero_one (n : ℕ) (v z : ℝ) : zE (n + 2) v z 0 1 = -(√v * √((n : ℝ) + 1)) := by
  simp [zE]

theorem zE_one_zero (n : ℕ) (v z : ℝ) : zE (n + 2) v z 1 0 = -(√v * √((n : ℝ) + 1)) := by
  simp [zE]

theorem zE_zero_add_two (n : ℕ) (v z : ℝ) (j : ℕ) : zE n v z 0 (j + 2) = 0 := by
  have h1 : ¬(0 = j + 2) := by omega
  have h2 : ¬(0 + 1 = j + 2 ∨ j + 2 + 1 = 0) := by omega
  simp only [zE, if_neg h1, if_neg h2, sub_zero]

theorem zE_add_two_zero (n : ℕ) (v z : ℝ) (i : ℕ) : zE n v z (i + 2) 0 = 0 := by
  have h1 : ¬(i + 2 = 0) := by omega
  have h2 : ¬(i + 2 + 1 = 0 ∨ 0 + 1 = i + 2) := by omega
  simp only [zE, if_neg h1, if_neg h2, sub_zero]

/-- The three-term recurrence for the determinants. -/
theorem det_zJ_succ_succ {v : ℝ} (hv : 0 ≤ v) (n : ℕ) (z : ℝ) :
    (zJ (n + 2) v z).det
      = z * (zJ (n + 1) v z).det - ((v * ((n : ℝ) + 1) : ℝ) : ℂ) * (zJ n v z).det := by
  have hsub0 : (zJ (n + 2) v z).submatrix Fin.succ (Fin.succAbove 0) = zJ (n + 1) v z := by
    ext i j
    simp only [zJ, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.val_succ,
      zE_succ_succ]
  have hsub1 : (((zJ (n + 2) v z).submatrix Fin.succ (Fin.succAbove 1)).submatrix
      (Fin.succAbove 0) Fin.succ) = zJ n v z := by
    ext i j
    have e : (1 : Fin (n + 2)).succAbove j.succ = j.succ.succ := by
      rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_succ, Fin.succAbove_zero]
    simp only [zJ, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, e, Fin.val_succ,
      zE_succ_succ]
  have hdet1 : ((zJ (n + 2) v z).submatrix Fin.succ (Fin.succAbove 1)).det
      = ((-(√v * √((n : ℝ) + 1)) : ℝ) : ℂ) * (zJ n v z).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ, hsub1]
    have e0 : (1 : Fin (n + 2)).succAbove 0 = 0 := by
      rw [← Fin.succ_zero_eq_one]
      exact Fin.succ_succAbove_zero 0
    have hrest : ∀ i : Fin n, ((zJ (n + 2) v z).submatrix Fin.succ (Fin.succAbove 1)) i.succ 0 = 0 := by
      intro i
      simp only [zJ, Matrix.submatrix_apply, Matrix.of_apply, e0, Fin.val_succ, Fin.val_zero,
        zE_add_two_zero, Complex.ofReal_zero]
    simp only [hrest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [zJ, Matrix.submatrix_apply, Matrix.of_apply, e0, Fin.val_succ, Fin.val_zero,
      zero_add, zE_one_zero, pow_zero, one_mul]
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, hsub0]
  have hrest : ∀ j : Fin n, zJ (n + 2) v z 0 j.succ.succ = 0 := by
    intro j
    simp only [zJ, Matrix.of_apply, Fin.val_succ, Fin.val_zero, zE_zero_add_two,
      Complex.ofReal_zero]
  simp only [hrest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have e1 : (Fin.succ (0 : Fin (n + 1))) = (1 : Fin (n + 2)) := Fin.succ_zero_eq_one
  rw [e1, hdet1]
  have h00 : zJ (n + 2) v z 0 0 = (z : ℂ) := by
    simp only [zJ, Matrix.of_apply, Fin.val_zero, zE_zero_zero]
  have h01 : zJ (n + 2) v z 0 1 = ((-(√v * √((n : ℝ) + 1)) : ℝ) : ℂ) := by
    simp only [zJ, Matrix.of_apply, Fin.val_zero, Fin.val_one, zE_zero_one]
  rw [h00, h01]
  have hsq : ((-(√v * √((n : ℝ) + 1)) : ℝ) : ℂ) * ((-(√v * √((n : ℝ) + 1)) : ℝ) : ℂ)
      = ((v * ((n : ℝ) + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have h1 : √v * √v = v := Real.mul_self_sqrt hv
    have h2 : √((n : ℝ) + 1) * √((n : ℝ) + 1) = (n : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    calc -(√v * √((n : ℝ) + 1)) * -(√v * √((n : ℝ) + 1))
        = (√v * √v) * (√((n : ℝ) + 1) * √((n : ℝ) + 1)) := by ring
      _ = v * ((n : ℝ) + 1) := by rw [h1, h2]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
  rw [← hsq]
  ring

/-- The characteristic polynomial of the comparison matrix is the rescaled Hermite polynomial. -/
theorem det_zJ {v : ℝ} (hv : 0 ≤ v) (n : ℕ) (z : ℝ) :
    (zJ n v z).det = (((hq v n).eval z : ℝ) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hq_zero]
  | one =>
    rw [Matrix.det_unique]
    simp [zJ, zE_zero_zero, hq_one]
  | more n ih1 ih2 =>
    rw [det_zJ_succ_succ hv, ih1, ih2, hq_succ_succ]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    push_cast
    ring

/-! ## The determinant as a product over the sorted eigenvalues -/

theorem prod_ueig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f : ℝ → ℂ) :
    ∏ i, f (ueig A i) = ∏ k, f (lam A k) := by
  obtain ⟨σ, hσ⟩ := exists_perm A
  simp_rw [hσ]
  exact Equiv.prod_comp σ fun k => f (lam A k)

/-- For a Hermitian matrix, `det (z - A)` is the product of `z - λ_k` over its eigenvalues. -/
theorem det_sub_eq_prod_lam {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (z : ℝ) :
    ((z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = ∏ k, ((z - lam A k : ℝ) : ℂ) := by
  have h1 : (uvec A).1 * star (uvec A).1 = 1 := Matrix.mem_unitaryGroup_iff.1 (uvec A).2
  have h2 : star (uvec A).1 * (uvec A).1 = 1 := Matrix.UnitaryGroup.star_mul_self (uvec A)
  have hd : (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A
      = (uvec A).1 * (diagonal fun i => ((z - ueig A i : ℝ) : ℂ)) * star (uvec A).1 := by
    have e : (diagonal fun i => ((z - ueig A i : ℝ) : ℂ))
        = (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - rdiag (ueig A) := by
      rw [Matrix.smul_one_eq_diagonal, rdiag, Matrix.diagonal_sub]
      congr 1
      funext i
      push_cast
      rfl
    conv_lhs => rw [← hpart_eq hA, hpart_eq_conj A]
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]
  rw [hd, Matrix.det_conj_of_mul_eq_one h1 h2, Matrix.det_diagonal]
  exact prod_ueig A fun e => ((z - e : ℝ) : ℂ)

theorem jMat_isHermitian (n : ℕ) (v : ℝ) : (jMat n v).IsHermitian := by
  ext i j
  simp only [jMat, Matrix.conjTranspose_apply, Matrix.of_apply, min_comm (j : ℕ) i,
    or_comm (a := (j : ℕ) + 1 = i)]
  split_ifs <;> simp

/-- The rescaled Hermite polynomial is the product of `z - μ_k` over the eigenvalues of the
comparison matrix. -/
theorem eval_hq_eq_prod {v : ℝ} (hv : 0 ≤ v) (n : ℕ) (z : ℝ) :
    (hq v n).eval z = ∏ k, (z - lam (jMat n v) k) := by
  have h := det_zJ hv n z
  rw [zJ_eq, det_sub_eq_prod_lam (jMat_isHermitian n v)] at h
  have h' : ((∏ k, (z - lam (jMat n v) k) : ℝ) : ℂ) = (((hq v n).eval z : ℝ) : ℂ) := by
    rw [← h]
    push_cast
    rfl
  exact (Complex.ofReal_injective h').symm

/-! ## The resolvent identity -/

section Resolvent

variable {n : ℕ} (μ : Fin n → ℝ)

/-- `Σ 1 / (z - μ_k)`. -/
def res1 (z : ℝ) : ℝ := ∑ k, (z - μ k)⁻¹

/-- `Σ 1 / (z - μ_k)²`. -/
def res2 (z : ℝ) : ℝ := ∑ k, ((z - μ k) ^ 2)⁻¹

theorem hasDerivAt_prod_sub {z : ℝ} (hz : ∀ k, μ k < z) :
    HasDerivAt (fun y => ∏ k, (y - μ k)) ((∏ k, (z - μ k)) * res1 μ z) z := by
  have h := HasDerivAt.fun_finset_prod (u := Finset.univ) (f := fun k y => y - μ k)
    (f' := fun _ => (1 : ℝ)) (x := z) fun k _ => (hasDerivAt_id z).sub_const (μ k)
  convert h using 1
  rw [res1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : z - μ k ≠ 0 := (sub_pos.2 (hz k)).ne'
  rw [smul_eq_mul, mul_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  field_simp

theorem hasDerivAt_res1 {z : ℝ} (hz : ∀ k, μ k < z) : HasDerivAt (res1 μ) (-res2 μ z) z := by
  have hk : ∀ k, HasDerivAt (fun y => (y - μ k)⁻¹) (-((z - μ k) ^ 2)⁻¹) z := by
    intro k
    have := ((hasDerivAt_id z).sub_const (μ k)).inv (sub_pos.2 (hz k)).ne'
    exact this.congr_deriv (by simp [neg_div])
  have h := HasDerivAt.fun_sum (u := Finset.univ) (A := fun k y => (y - μ k)⁻¹)
    (A' := fun k => -((z - μ k) ^ 2)⁻¹) (x := z) fun k _ => hk k
  unfold res1 res2
  convert h using 1
  rw [Finset.sum_neg_distrib]

end Resolvent

/-- The resolvent identity for the comparison matrix: for `z` above all its eigenvalues,
`v (S₁² - S₂) - z S₁ + n = 0`. -/
theorem resolvent_identity {v : ℝ} (hv : 0 ≤ v) (n : ℕ) {z : ℝ}
    (hz : ∀ k, lam (jMat n v) k < z) :
    v * (res1 (lam (jMat n v)) z ^ 2 - res2 (lam (jMat n v)) z)
      - z * res1 (lam (jMat n v)) z + n = 0 := by
  set μ := lam (jMat n v) with hμ
  set P : ℝ := ∏ k, (z - μ k) with hP
  have hPpos : 0 < P := Finset.prod_pos fun k _ => sub_pos.2 (hz k)
  have hfun : (fun y => (hq v n).eval y) = fun y => ∏ k, (y - μ k) := by
    funext y
    exact eval_hq_eq_prod hv n y
  -- first derivative
  have hd1 : ∀ y, (∀ k, μ k < y) →
      (derivative (hq v n)).eval y = (∏ k, (y - μ k)) * res1 μ y := by
    intro y hy
    have h1 := (hq v n).hasDerivAt y
    rw [hfun] at h1
    exact h1.unique (hasDerivAt_prod_sub μ hy)
  -- second derivative
  have hopen : ∀ᶠ y in nhds z, ∀ k, μ k < y := by
    rw [Filter.eventually_all]
    intro k
    exact eventually_gt_nhds (hz k)
  have hd2 : (derivative (derivative (hq v n))).eval z = P * (res1 μ z ^ 2 - res2 μ z) := by
    have h1 := (derivative (hq v n)).hasDerivAt z
    have h2 : HasDerivAt (fun y => (∏ k, (y - μ k)) * res1 μ y)
        (P * res1 μ z * res1 μ z + P * (-res2 μ z)) z :=
      (hasDerivAt_prod_sub μ hz).mul (hasDerivAt_res1 μ hz)
    have h3 : (fun y => (derivative (hq v n)).eval y)
        =ᶠ[nhds z] fun y => (∏ k, (y - μ k)) * res1 μ y := by
      filter_upwards [hopen] with y hy using hd1 y hy
    rw [h1.unique (h2.congr_of_eventuallyEq h3)]
    ring
  have hode := hq_ode_eval v n z
  rw [hd2, hd1 z hz, eval_hq_eq_prod hv n z, ← hμ, ← hP] at hode
  have : P * (v * (res1 μ z ^ 2 - res2 μ z) - z * res1 μ z + n) = 0 := by
    rw [← hode]
    ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hPpos.ne'
  · exact h

end

end GaussHerm
