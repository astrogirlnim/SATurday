import Theory.ProofComplexity.GaussHermTridiag

/-!
# The Householder choice of unitary matrices

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file supplies the "rotate its tail onto
the first coordinate" of the tridiagonalization paragraph of Appendix B of that paper. The Lean
development here was written from the paper and the published literature (the complex Householder
reflection is textbook material, e.g. Golub and Van Loan, "Matrix Computations", Section 5.1). It
does not use, and is not derived from, the Lean code that accompanies the paper.

For a vector `c` we take `θ = c₀ / |c₀|` (or `1`), `u = θ̄ c - ‖c‖ e₀`, and
`hhMat c = θ̄ (1 - 2 u uᴴ / ‖u‖²)`. This file proves that `hhMat c` is unitary and that its entries
are measurable in `c`, which makes it a `UChoice` (`householder`), so the marginal laws of
`GaussHermTridiag` apply to it.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 1, session 1
-/

namespace GaussHerm

open MeasureTheory Matrix WithLp
open scoped ComplexConjugate

noncomputable section

/-- The phase `z / |z|` of a complex number, `1` at `0`. -/
def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem conj_phase_mul_phase (z : ℂ) : conj (phase z) * phase z = 1 := by
  unfold phase
  split_ifs with h
  · simp
  · have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h)
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul']
    field_simp

theorem conj_phase_mul_self (z : ℂ) : conj (phase z) * z = (‖z‖ : ℂ) := by
  unfold phase
  split_ifs with h
  · simp [h]
  · have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h)
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
    field_simp

theorem measurable_phase : Measurable phase :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.div (Complex.measurable_ofReal.comp measurable_norm))

/-- The reflection `1 - 2 u uᴴ / ‖u‖²` (the identity when `u = 0`). -/
def reflMat {n : ℕ} (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - ((2 / ∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec u (star u)

theorem vecMulVec_self_mul {n : ℕ} (u : Fin n → ℂ) :
    Matrix.vecMulVec u (star u) * Matrix.vecMulVec u (star u)
      = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec u (star u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.star_apply,
    smul_eq_mul, Complex.star_def]
  have h : ∀ k, (u i * conj (u k)) * (u k * conj (u j))
      = (u i * conj (u j)) * ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    have hk := Complex.conj_mul' (u k)
    push_cast
    rw [← hk]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  push_cast
  ring

theorem reflMat_mul_self {n : ℕ} (u : Fin n → ℂ) : reflMat u * reflMat u = 1 := by
  unfold reflMat
  set N : ℝ := ∑ i, ‖u i‖ ^ 2 with hN
  set M := Matrix.vecMulVec u (star u) with hM
  have hMM : M * M = (N : ℂ) • M := vecMulVec_self_mul u
  have hexp : (1 - ((2 / N : ℝ) : ℂ) • M) * (1 - ((2 / N : ℝ) : ℂ) • M)
      = 1 + (((2 / N : ℝ) : ℂ) ^ 2 * (N : ℂ) - 2 * ((2 / N : ℝ) : ℂ)) • M := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hMM, smul_smul]
    module
  have hzero : ((2 / N : ℝ) : ℂ) ^ 2 * (N : ℂ) - 2 * ((2 / N : ℝ) : ℂ) = 0 := by
    by_cases h0 : N = 0
    · simp [h0]
    · have : (N : ℂ) ≠ 0 := by exact_mod_cast h0
      push_cast
      field_simp
      ring
  rw [hexp, hzero, zero_smul, add_zero]

theorem star_reflMat {n : ℕ} (u : Fin n → ℂ) : star (reflMat u) = reflMat u := by
  unfold reflMat
  rw [star_sub, star_one, star_smul, Matrix.star_eq_conjTranspose (Matrix.vecMulVec u (star u)),
    Matrix.conjTranspose_vecMulVec, star_star, Complex.star_def, Complex.conj_ofReal]

/-- The Householder matrix of a vector: a unitary matrix that maps `c` to `‖c‖ e₀`. -/
def hhMat : (n : ℕ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 1
  | _ + 1, c => conj (phase (c 0)) •
      reflMat (fun i => conj (phase (c 0)) * c i - if i = 0 then (l2 c : ℂ) else 0)

theorem hhMat_mem_unitaryGroup : ∀ (n : ℕ) (c : Fin n → ℂ),
    hhMat n c ∈ Matrix.unitaryGroup (Fin n) ℂ
  | 0, _ => by
    rw [Matrix.mem_unitaryGroup_iff]
    simp [hhMat]
  | n + 1, c => by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [hhMat]
    rw [star_smul, star_reflMat, smul_mul_smul_comm, reflMat_mul_self, Complex.star_def,
      Complex.conj_conj, conj_phase_mul_phase, one_smul]

theorem measurable_hhMat : ∀ (n : ℕ) (i j : Fin n), Measurable fun c => hhMat n c i j
  | 0, i, _ => i.elim0
  | n + 1, i, j => by
    have hθ : Measurable fun c : Fin (n + 1) → ℂ => conj (phase (c 0)) :=
      Complex.continuous_conj.measurable.comp (measurable_phase.comp (measurable_pi_apply 0))
    have hl : Measurable fun c : Fin (n + 1) → ℂ => (l2 c : ℂ) :=
      Complex.measurable_ofReal.comp measurable_l2
    have hu : ∀ k : Fin (n + 1), Measurable fun c : Fin (n + 1) → ℂ =>
        conj (phase (c 0)) * c k - if k = 0 then (l2 c : ℂ) else 0 := by
      intro k
      refine (hθ.mul (measurable_pi_apply k)).sub ?_
      by_cases hk : k = 0
      · simpa [hk] using hl
      · simp [hk]
    simp only [hhMat, reflMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, Complex.star_def]
    refine hθ.mul (Measurable.sub measurable_const (Measurable.mul ?_ ?_))
    · refine Complex.measurable_ofReal.comp (measurable_const.div ?_)
      exact Finset.measurable_sum _ fun k _ => (measurable_norm.comp (hu k)).pow_const 2
    · exact (hu i).mul (Complex.continuous_conj.measurable.comp (hu j))

/-- The Householder matrices as a measurable choice of unitary matrices. -/
def householder (n : ℕ) : UChoice n where
  W c := ⟨hhMat n c, hhMat_mem_unitaryGroup n c⟩
  measurable := measurable_hhMat n

end

end GaussHerm
