import Theory.ProofComplexity.GaussHermHouseholder

/-!
# The tridiagonal form: the product of the block unitaries conjugates `A` to it

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file is the deterministic half of the
tridiagonalization paragraph of Appendix B of that paper (Householder's reduction of a Hermitian
matrix to a real symmetric tridiagonal matrix, textbook material). The Lean development here was
written from the paper and the published literature. It does not use, and is not derived from,
the Lean code that accompanies the paper.

For a family `Ws` of unitary choices such that `W c` maps `c` to `‖c‖ e₀` (`SendsToE0`; the
Householder matrices are an instance, `householder_sendsToE0`), and a Hermitian matrix `A`:

* `tdMat Ws n A` is the real symmetric tridiagonal matrix with diagonal entries `tdDiag Ws n A k`
  and off-diagonal entries `tdOff Ws n A k` (`tdMat_apply`);
* `tdU Ws n A` is unitary (`tdU_mem_unitaryGroup`) and
  `tdU Ws n A * A * star (tdU Ws n A) = tdMat Ws n A` (`tdU_conj`).

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 1, session 3
-/

namespace GaussHerm

open Matrix WithLp
open scoped ComplexConjugate

noncomputable section

/-! ## Bordered matrices -/

/-- The matrix with corner `a`, first column `c` below the corner, first row `conj c`, and lower
right block `B`. -/
def bord {n : ℕ} (a : ℂ) (c : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => Fin.cases (Fin.cases a (fun j' => conj (c j')) j)
    (fun i' => Fin.cases (c i') (fun j' => B i' j') j) i

section
variable {n : ℕ} (a : ℂ) (c : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ)

@[simp] theorem bord_zero_zero : bord a c B 0 0 = a := rfl
@[simp] theorem bord_succ_zero (i : Fin n) : bord a c B i.succ 0 = c i := rfl
@[simp] theorem bord_zero_succ (j : Fin n) : bord a c B 0 j.succ = conj (c j) := rfl
@[simp] theorem bord_succ_succ (i j : Fin n) : bord a c B i.succ j.succ = B i j := rfl

end

/-- The block diagonal matrix `diag(1, M)`. -/
def bd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  bord 1 0 M

theorem bord_one {n : ℕ} : bord 1 0 (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · have h : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [h]
  · simp [Fin.succ_ne_zero]
  · simp [Matrix.one_apply]

/-- Conjugation of a bordered matrix by `diag(1, M)`. -/
theorem bd_mul_bord_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (c : Fin n → ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    bd M * bord a c B * star (bd M) = bord a (M *ᵥ c) (M * B * star M) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, bd]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, bd, Matrix.mulVec, dotProduct, mul_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, bd, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, bd]

theorem bd_mem_unitaryGroup {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ) : bd M ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  have h := bd_mul_bord_mul M 1 0 1
  rw [bord_one, Matrix.mul_one, Matrix.mul_one, hM, Matrix.mulVec_zero, bord_one] at h
  exact h

/-- The vector `l e₀`. -/
def e0v {n : ℕ} (l : ℝ) : Fin n → ℂ := fun i => if (i : ℕ) = 0 then (l : ℂ) else 0

theorem bd_mulVec_e0v {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (l : ℝ) :
    bd M *ᵥ e0v l = e0v l := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.mulVec, dotProduct, bd, e0v]
  · simp [Matrix.mulVec, dotProduct, bd, e0v]

/-- A Hermitian matrix in bordered form. -/
theorem eq_bord_of_isHermitian {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.IsHermitian) :
    A = bord ((A 0 0).re : ℂ) (colTail A) (A.submatrix Fin.succ Fin.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rw [bord_zero_zero]
    have h := hA.apply 0 0
    exact (Complex.conj_eq_iff_re.1 h).symm
  · rw [bord_zero_succ]
    exact (hA.apply 0 j.succ).symm
  · rfl
  · rfl

/-! ## The tridiagonal matrix and the unitary that reaches it -/

/-- The tridiagonal form reached by the steps `Ws`. -/
def tdMat (Ws : ∀ n, UChoice n) : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 0
  | n + 1, A => bord ((A 0 0).re : ℂ) (e0v (l2 (colTail A))) (tdMat Ws n (stepMat (Ws n) A))

/-- The product of the block unitaries of the steps `Ws`. -/
def tdU (Ws : ∀ n, UChoice n) : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 1
  | n + 1, A => bd (tdU Ws n (stepMat (Ws n) A) * ((Ws n).W (colTail A)).1)

/-- Every unitary of the family maps its vector `c` to `‖c‖ e₀`. -/
def SendsToE0 (Ws : ∀ n, UChoice n) : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℂ), ((Ws n).W c).1 *ᵥ c = e0v (l2 c)

theorem householder_sendsToE0 : SendsToE0 householder := by
  intro n c
  cases n with
  | zero => funext i; exact i.elim0
  | succ n =>
    show hhMat (n + 1) c *ᵥ c = e0v (l2 c)
    rw [hhMat_mulVec]
    funext i
    have h : (i : ℕ) = 0 ↔ i = 0 := by
      rw [Fin.ext_iff]
      rfl
    simp only [e0v, h]

theorem tdU_mem_unitaryGroup (Ws : ∀ n, UChoice n) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), tdU Ws n A ∈ Matrix.unitaryGroup (Fin n) ℂ
  | 0, _ => by
    rw [Matrix.mem_unitaryGroup_iff]
    simp [tdU]
  | n + 1, A => bd_mem_unitaryGroup
      (mul_mem (tdU_mem_unitaryGroup Ws n _) ((Ws n).W (colTail A)).2)

theorem tdU_mulVec_e0v (Ws : ∀ n, UChoice n) (l : ℝ) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), tdU Ws n A *ᵥ e0v l = e0v l
  | 0, _ => funext fun i => i.elim0
  | _ + 1, _ => bd_mulVec_e0v _ l

theorem stepMat_isHermitian {n : ℕ} (W : UChoice n) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.IsHermitian) : (stepMat W A).IsHermitian := by
  unfold stepMat
  rw [Matrix.star_eq_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (hA.submatrix _)

/-- The product of the block unitaries conjugates a Hermitian matrix to its tridiagonal form. -/
theorem tdU_conj {Ws : ∀ n, UChoice n} (hW : SendsToE0 Ws) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian →
      tdU Ws n A * A * star (tdU Ws n A) = tdMat Ws n A
  | 0, _, _ => by
    ext i
    exact i.elim0
  | n + 1, A, hA => by
    have ih := tdU_conj hW n (stepMat (Ws n) A) (stepMat_isHermitian (Ws n) hA)
    have hb := eq_bord_of_isHermitian hA
    set W := ((Ws n).W (colTail A)).1 with hWdef
    set U' := tdU Ws n (stepMat (Ws n) A) with hU'
    show bd (U' * W) * A * star (bd (U' * W)) = _
    conv_lhs => rw [hb]
    rw [bd_mul_bord_mul]
    have h1 : (U' * W) *ᵥ colTail A = e0v (l2 (colTail A)) := by
      rw [← Matrix.mulVec_mulVec, hWdef, hW n (colTail A), hU', tdU_mulVec_e0v]
    have h2 : U' * W * A.submatrix Fin.succ Fin.succ * star (U' * W)
        = tdMat Ws n (stepMat (Ws n) A) := by
      rw [← ih, Matrix.star_mul]
      simp only [stepMat, Matrix.mul_assoc]
      rfl
    rw [h1, h2]
    rfl

theorem tdMat_isHermitian {Ws : ∀ n, UChoice n} (hW : SendsToE0 Ws) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : (tdMat Ws n A).IsHermitian := by
  rw [← tdU_conj hW n A hA, Matrix.star_eq_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ hA

/-- The entries of the tridiagonal form: `tdDiag` on the diagonal, `tdOff` next to it, zero
elsewhere. -/
theorem tdMat_apply (Ws : ∀ n, UChoice n) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      tdMat Ws n A i j = if (i : ℕ) = j then (tdDiag Ws n A i : ℂ)
        else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (tdOff Ws n A (min (i : ℕ) j) : ℂ) else 0
  | 0, _, i, _ => i.elim0
  | n + 1, A, i, j => by
    have ih := tdMat_apply Ws n (stepMat (Ws n) A)
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [tdMat, tdDiag]
    · simp only [tdMat, bord_zero_succ, e0v]
      by_cases hj : (j : ℕ) = 0
      · simp [hj, tdOff]
      · simp [hj]
    · simp only [tdMat, bord_succ_zero, e0v]
      by_cases hi : (i : ℕ) = 0
      · simp [hi, tdOff]
      · simp [hi]
    · simp only [tdMat, bord_succ_succ, ih, Fin.val_succ, Nat.add_right_cancel_iff,
        Nat.succ_min_succ, tdDiag, tdOff]

end

end GaussHerm
