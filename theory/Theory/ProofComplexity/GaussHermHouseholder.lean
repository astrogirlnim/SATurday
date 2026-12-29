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

theorem l2_sq {n : ℕ} (c : Fin n → ℂ) : l2 c ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  unfold l2
  rw [EuclideanSpace.norm_sq_eq]

/-- The Householder matrix maps `c` to `‖c‖ e₀`. -/
theorem hhMat_mulVec {n : ℕ} (c : Fin (n + 1) → ℂ) :
    hhMat (n + 1) c *ᵥ c = fun i => if i = 0 then (l2 c : ℂ) else 0 := by
  simp only [hhMat]
  set θ := conj (phase (c 0)) with hθ
  set r : ℝ := l2 c with hr
  set u : Fin (n + 1) → ℂ := fun i => θ * c i - if i = 0 then (r : ℂ) else 0 with hu
  have hθθ : conj θ * θ = 1 := by
    rw [hθ, Complex.conj_conj, mul_comm]
    exact conj_phase_mul_phase _
  have hx0 : θ * c 0 = (‖c 0‖ : ℂ) := conj_phase_mul_self _
  have hu0 : u 0 = (‖c 0‖ : ℂ) - r := by simp [hu, hx0]
  have hcu0 : conj (u 0) = (‖c 0‖ : ℂ) - r := by
    rw [hu0]
    simp
  have huk : ∀ k, k ≠ 0 → u k = θ * c k := fun k hk => by simp [hu, hk]
  have hr2 : ((r : ℂ)) ^ 2 = ∑ k, (‖c k‖ : ℂ) ^ 2 := by
    have := l2_sq c
    rw [← hr] at this
    exact_mod_cast this
  have hS : ∑ k, conj (u k) * (θ * c k) = (r : ℂ) ^ 2 - (r : ℂ) * (‖c 0‖ : ℂ) := by
    have h1 : ∀ k, conj (u k) * (θ * c k)
        = (‖c k‖ : ℂ) ^ 2 - (if k = 0 then (r : ℂ) * (‖c 0‖ : ℂ) else 0) := by
      intro k
      have hk2 := Complex.conj_mul' (c k)
      by_cases hk : k = 0
      · subst hk
        rw [hcu0, hx0]
        simp only [if_true]
        ring
      · rw [huk k hk]
        simp only [hk, if_false, sub_zero, map_mul]
        linear_combination (conj (c k) * c k) * hθθ + hk2
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← hr2]
    simp
  have hN : ((∑ k, ‖u k‖ ^ 2 : ℝ) : ℂ) = 2 * ((r : ℂ) ^ 2 - (r : ℂ) * (‖c 0‖ : ℂ)) := by
    have h1 : ∀ k, (‖u k‖ : ℂ) ^ 2 = conj (u k) * (θ * c k)
        - (if k = 0 then ((‖c 0‖ : ℂ) - r) * r else 0) := by
      intro k
      rw [← Complex.conj_mul' (u k)]
      by_cases hk : k = 0
      · subst hk
        rw [hcu0, hu0, hx0]
        simp only [if_true]
        ring
      · rw [huk k hk]
        simp only [hk, if_false, sub_zero]
    push_cast
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, hS]
    simp
    ring
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, reflMat, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, Complex.star_def]
  set a : ℂ := ((2 / ∑ k, ‖u k‖ ^ 2 : ℝ) : ℂ) with ha
  have hterm : ∀ j, θ * ((if i = j then 1 else 0) - a * (u i * conj (u j))) * c j
      = (if i = j then θ * c j else 0) - a * u i * (conj (u j) * (θ * c j)) := by
    intro j
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hS, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  have hui : θ * c i = u i + if i = 0 then (r : ℂ) else 0 := by simp [hu]
  rw [hui]
  by_cases h0 : (∑ k, ‖u k‖ ^ 2 : ℝ) = 0
  · have hz : ‖u i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖u k‖).1 h0 i (Finset.mem_univ i)
    have hz' : u i = 0 := by simpa using hz
    rw [hz']
    simp
  · have hne : ((∑ k, ‖u k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    have haS : a * ((r : ℂ) ^ 2 - (r : ℂ) * (‖c 0‖ : ℂ)) = 1 := by
      have ha' : a = 2 / (2 * ((r : ℂ) ^ 2 - (r : ℂ) * (‖c 0‖ : ℂ))) := by
        rw [ha, Complex.ofReal_div, hN]
        norm_num
      have hX2 : 2 * ((r : ℂ) ^ 2 - (r : ℂ) * (‖c 0‖ : ℂ)) ≠ 0 := by
        rw [← hN]
        exact hne
      rw [ha', div_mul_eq_mul_div, div_eq_one_iff_eq hX2]
    linear_combination (-(u i)) * haS

end

end GaussHerm
