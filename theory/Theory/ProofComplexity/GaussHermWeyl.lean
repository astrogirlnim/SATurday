import Theory.ProofComplexity.GaussHermTopEig
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Sorted eigenvalues and Weyl's perturbation inequality

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); Appendix B of that paper compares the
eigenvalues of a tridiagonal matrix with those of a nearby one, which is Weyl's inequality
(H. Weyl, Math. Ann. 71 (1912); textbook material, e.g. Horn and Johnson, Matrix Analysis,
Theorem 4.3.1). The Lean development here was written from the paper and the published
literature. It does not use, and is not derived from, the Lean code that accompanies the paper.

`lam A k` is the `k`-th largest eigenvalue (counted from `0`) of the Hermitian part of `A`; it is
defined for every square matrix so that it is a total, continuous function of the entries.

* `le_add_of_card_lt`: the dimension count behind Weyl's inequality. If the quadratic form of
  `U diag(d) Uᴴ` is at most that of `U' diag(d') U'ᴴ` plus `ε`, and more than `n` indices in total
  have `a ≤ d i` or `d' i ≤ b`, then `a ≤ b + ε`.
* `lam_le_lam_add`, `abs_lam_sub_le`: Weyl's inequality for all sorted eigenvalues.
* `lam_conj`: unitary conjugation does not change the sorted eigenvalues.
* `topEig_eq_lam`: the Rayleigh supremum is `lam A 0`.
* `continuous_lam`, `measurable_lam`, `measurable_topEig`.
* `abs_lam_sub_le_of_tridiag`: two matrices that differ by a tridiagonal matrix with entries at
  most `δ` have sorted eigenvalues within `3δ` (Schur's test, `abs_bil_le_of_row_col`).

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 1, session 3
-/

namespace GaussHerm

open Matrix
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ}

/-! ## The dimension count -/

theorem nsq_eq_zero {w : Fin n → ℂ} (h0 : nsq w = 0) : w = 0 := by
  funext i
  have h1 : ‖w i‖ ^ 2 ≤ nsq w :=
    Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  rw [h0] at h1
  have : ‖w i‖ ^ 2 = 0 := le_antisymm h1 (by positivity)
  simpa using this

theorem bil_conj_rdiag (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ) (w : Fin n → ℂ) :
    bil (U.1 * rdiag d * star U.1) w w = ∑ i, d i * ‖(star U.1 *ᵥ w) i‖ ^ 2 := by
  rw [← bil_mulVec, bil_rdiag]

theorem nsq_star_mulVec (U : Matrix.unitaryGroup (Fin n) ℂ) (w : Fin n → ℂ) :
    nsq (star U.1 *ᵥ w) = nsq w :=
  nsq_mulVec w (Matrix.mem_unitaryGroup_iff.1 U.2)

/-- A nonzero vector whose coordinates in two orthonormal bases vanish outside two index sets
whose sizes add up to more than the dimension. -/
theorem exists_ne_zero_vanishing (U U' : Matrix.unitaryGroup (Fin n) ℂ) (S S' : Finset (Fin n))
    (hc : n < S.card + S'.card) :
    ∃ w : Fin n → ℂ, w ≠ 0 ∧ (∀ i, i ∉ S → (star U.1 *ᵥ w) i = 0)
      ∧ (∀ i, i ∉ S' → (star U'.1 *ᵥ w) i = 0) := by
  classical
  let R : Matrix ({i // i ∉ S} ⊕ {i // i ∉ S'}) (Fin n) ℂ :=
    Matrix.of fun s j => Sum.elim (fun i => star U.1 i.1 j) (fun i => star U'.1 i.1 j) s
  have hfin : Module.finrank ℂ ({i // i ∉ S} ⊕ {i // i ∉ S'} → ℂ)
      < Module.finrank ℂ (Fin n → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
    have h1 := Finset.card_le_univ S
    have h2 := Finset.card_le_univ S'
    rw [Fintype.card_fin] at h1 h2
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := R.mulVecLin) hfin
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
  refine ⟨w, hw0, fun i hi => ?_, fun i hi => ?_⟩
  · exact congrFun hw (Sum.inl ⟨i, hi⟩)
  · exact congrFun hw (Sum.inr ⟨i, hi⟩)

/-- The dimension count behind Weyl's inequality. -/
theorem le_add_of_card_lt (U U' : Matrix.unitaryGroup (Fin n) ℂ) (d d' : Fin n → ℝ) {ε a b : ℝ}
    (h : ∀ w, bil (U.1 * rdiag d * star U.1) w w
      ≤ bil (U'.1 * rdiag d' * star U'.1) w w + ε * nsq w)
    (hc : n < (Finset.univ.filter fun i => a ≤ d i).card
      + (Finset.univ.filter fun i => d' i ≤ b).card) :
    a ≤ b + ε := by
  obtain ⟨w, hw0, hS, hS'⟩ := exists_ne_zero_vanishing U U' _ _ hc
  have hpos : 0 < nsq w :=
    lt_of_le_of_ne (nsq_nonneg w) fun h0 => hw0 (nsq_eq_zero h0.symm)
  have h1 : a * nsq w ≤ bil (U.1 * rdiag d * star U.1) w w := by
    rw [bil_conj_rdiag, ← nsq_star_mulVec U w, nsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : a ≤ d i
    · exact mul_le_mul_of_nonneg_right hi (by positivity)
    · rw [hS i (by simpa using hi)]
      simp
  have h2 : bil (U'.1 * rdiag d' * star U'.1) w w ≤ b * nsq w := by
    rw [bil_conj_rdiag, ← nsq_star_mulVec U' w, nsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : d' i ≤ b
    · exact mul_le_mul_of_nonneg_right hi (by positivity)
    · rw [hS' i (by simpa using hi)]
      simp
  have h3 : a * nsq w ≤ (b + ε) * nsq w := by
    have := h w
    linarith
  exact le_of_mul_le_mul_right h3 hpos

/-! ## The Hermitian part and the sorted eigenvalues -/

/-- The Hermitian part `(A + Aᴴ) / 2`. -/
def hpart (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (((1 / 2 : ℝ) : ℂ)) • (A + Aᴴ)

theorem hpart_isHermitian (A : Matrix (Fin n) (Fin n) ℂ) : (hpart A).IsHermitian := by
  unfold hpart
  ext i j
  simp [add_comm]
  ring

theorem hpart_eq {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : hpart A = A := by
  unfold hpart
  rw [hA.eq, ← two_smul ℂ A, smul_smul]
  norm_num

theorem bil_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    bil Aᴴ w w = bil A w w := by
  unfold bil
  have h : star w ⬝ᵥ Aᴴ *ᵥ w = star (star w ⬝ᵥ A *ᵥ w) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  rw [h, Complex.star_def, Complex.conj_re]

theorem bil_hpart (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    bil (hpart A) w w = bil A w w := by
  unfold hpart
  rw [bil_smul_mat, bil_add_mat, bil_conjTranspose]
  ring

/-- The `k`-th largest eigenvalue, counted from `0`, of the Hermitian part of `A`. -/
def lam (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) : ℝ :=
  (hpart_isHermitian A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)

theorem lam_antitone (A : Matrix (Fin n) (Fin n) ℂ) : Antitone (lam A) := fun _ _ h =>
  (hpart_isHermitian A).eigenvalues₀_antitone (by simpa using h)

/-- Mathlib's eigenvalues of the Hermitian part, unsorted. -/
def ueig (A : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℝ := (hpart_isHermitian A).eigenvalues

/-- Mathlib's unitary matrix of eigenvectors of the Hermitian part. -/
def uvec (A : Matrix (Fin n) (Fin n) ℂ) : Matrix.unitaryGroup (Fin n) ℂ :=
  (hpart_isHermitian A).eigenvectorUnitary

theorem hpart_eq_conj (A : Matrix (Fin n) (Fin n) ℂ) :
    hpart A = (uvec A).1 * rdiag (ueig A) * star (uvec A).1 := by
  have h := (hpart_isHermitian A).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- The unsorted eigenvalues are a rearrangement of the sorted ones. -/
theorem exists_perm (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ueig A i = lam A (σ i) :=
  ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n)),
    fun _ => rfl⟩

theorem card_lam_le (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    (k : ℕ) + 1 ≤ (Finset.univ.filter fun i => lam A k ≤ ueig A i).card := by
  obtain ⟨σ, hσ⟩ := exists_perm A
  rw [← Fin.card_Iic k]
  refine Finset.card_le_card_of_injOn σ.symm (fun j hj => ?_) σ.symm.injective.injOn
  rw [Finset.mem_coe, Finset.mem_Iic] at hj
  rw [Finset.mem_coe, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [hσ, Equiv.apply_symm_apply]
  exact lam_antitone A hj

theorem card_le_lam (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    n - (k : ℕ) ≤ (Finset.univ.filter fun i => ueig A i ≤ lam A k).card := by
  obtain ⟨σ, hσ⟩ := exists_perm A
  rw [← Fin.card_Ici k]
  refine Finset.card_le_card_of_injOn σ.symm (fun j hj => ?_) σ.symm.injective.injOn
  rw [Finset.mem_coe, Finset.mem_Ici] at hj
  rw [Finset.mem_coe, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [hσ, Equiv.apply_symm_apply]
  exact lam_antitone A hj

/-! ## Weyl's inequality -/

/-- Weyl's inequality, in a form that also covers a unitary change of basis: if the quadratic
form of `A` at `w` is at most that of `B` at `V w` plus `ε ‖w‖²`, then every sorted eigenvalue of
`A` is at most the corresponding one of `B` plus `ε`. -/
theorem lam_le_lam_add_of_unitary {A B : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}
    (V : Matrix.unitaryGroup (Fin n) ℂ)
    (h : ∀ w, bil A w w ≤ bil B (V.1 *ᵥ w) (V.1 *ᵥ w) + ε * nsq w) (k : Fin n) :
    lam A k ≤ lam B k + ε := by
  refine le_add_of_card_lt (uvec A) (star V * uvec B) (ueig A) (ueig B) (fun w => ?_) ?_
  · rw [← hpart_eq_conj, bil_hpart]
    have e : (star V * uvec B).1 * rdiag (ueig B) * star (star V * uvec B).1
        = star V.1 * hpart B * star (star V.1) := by
      rw [hpart_eq_conj B]
      show (star V.1 * (uvec B).1) * rdiag (ueig B) * star (star V.1 * (uvec B).1) = _
      rw [Matrix.star_mul]
      simp only [Matrix.mul_assoc]
    rw [e, ← bil_mulVec, star_star, bil_hpart]
    exact h w
  · have h1 := card_lam_le A k
    have h2 := card_le_lam B k
    have hk := k.2
    omega

/-- Weyl's inequality, one direction. -/
theorem lam_le_lam_add {A B : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}
    (h : ∀ w, bil A w w ≤ bil B w w + ε * nsq w) (k : Fin n) : lam A k ≤ lam B k + ε :=
  lam_le_lam_add_of_unitary 1 (fun w => by simpa using h w) k

/-- Weyl's inequality: if the quadratic form of `A - B` is bounded by `ε` in absolute value, the
sorted eigenvalues of `A` and `B` differ by at most `ε`. -/
theorem abs_lam_sub_le {A B : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}
    (h : ∀ w, |bil (A - B) w w| ≤ ε * nsq w) (k : Fin n) : |lam A k - lam B k| ≤ ε := by
  have hsub : ∀ w, bil (A - B) w w = bil A w w - bil B w w := by
    intro w
    have := bil_add_mat (A - B) B w w
    rw [sub_add_cancel] at this
    linarith
  rw [abs_sub_le_iff]
  constructor
  · have := lam_le_lam_add (A := A) (B := B) (ε := ε)
      (fun w => by have := (abs_le.1 (h w)).2; rw [hsub] at this; linarith) k
    linarith
  · have := lam_le_lam_add (A := B) (B := A) (ε := ε)
      (fun w => by have := (abs_le.1 (h w)).1; rw [hsub] at this; linarith) k
    linarith

/-- Unitary conjugation does not change the sorted eigenvalues. -/
theorem lam_conj (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    lam (U.1 * A * star U.1) = lam A := by
  have h1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  have h2 : star U.1 * U.1 = 1 := Matrix.UnitaryGroup.star_mul_self U
  funext k
  refine le_antisymm ?_ ?_
  · have := lam_le_lam_add_of_unitary (A := U.1 * A * star U.1) (B := A) (ε := 0) (star U)
      (fun w => by
        rw [← bil_mulVec]
        simp) k
    linarith
  · have := lam_le_lam_add_of_unitary (A := A) (B := U.1 * A * star U.1) (ε := 0) U
      (fun w => by
        rw [← bil_mulVec, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
        simp) k
    linarith

/-- A sum over the unsorted eigenvalues is the sum over the sorted ones. -/
theorem sum_ueig (A : Matrix (Fin n) (Fin n) ℂ) (f : ℝ → ℝ) :
    ∑ i, f (ueig A i) = ∑ k, f (lam A k) := by
  obtain ⟨σ, hσ⟩ := exists_perm A
  simp_rw [hσ]
  exact Equiv.sum_comp σ fun k => f (lam A k)

theorem topEig_hpart [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) : topEig (hpart A) = topEig A := by
  unfold topEig
  simp only [bil_hpart]

/-- The Rayleigh supremum is the largest eigenvalue of the Hermitian part. -/
theorem topEig_eq_lam [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) : topEig A = lam A 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm A
  obtain ⟨i0, hmax⟩ := Finite.exists_max (ueig A)
  rw [← topEig_hpart, hpart_eq_conj, topEig_conj, topEig_rdiag _ hmax]
  refine le_antisymm ?_ ?_
  · rw [hσ]
    exact lam_antitone A (Fin.zero_le _)
  · have := hmax (σ.symm 0)
    rwa [hσ, Equiv.apply_symm_apply] at this

theorem lam_le_topEig [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    lam A k ≤ topEig A := by
  rw [topEig_eq_lam]
  exact lam_antitone A (Fin.zero_le _)

/-! ## Continuity and measurability -/

/-- The quadratic form is bounded by the sum of the absolute values of the entries. -/
theorem abs_bil_le_sum_mul (M : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    |bil M w w| ≤ (∑ i, ∑ j, ‖M i j‖) * nsq w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bil, nsq, dotProduct]
  haveI : NeZero n := ⟨hn.ne'⟩
  have hneg : ∀ w : Fin n → ℂ, bil (-M) w w = -bil M w w := by
    intro w
    have := bil_add_mat M (-M) w w
    rw [add_neg_cancel, bil_zero_mat] at this
    linarith
  rw [abs_le]
  constructor
  · have h1 := bil_le_topEig_mul (-M) w
    have h2 : topEig (-M) ≤ ∑ i, ∑ j, ‖M i j‖ :=
      topEig_le _ fun u hu => by
        have := abs_bil_le (-M) hu
        simp only [Matrix.neg_apply, norm_neg] at this
        exact (le_abs_self _).trans this
    rw [hneg] at h1
    nlinarith [nsq_nonneg w]
  · have h1 := bil_le_topEig_mul M w
    have h2 : topEig M ≤ ∑ i, ∑ j, ‖M i j‖ :=
      topEig_le _ fun u hu => (le_abs_self _).trans (abs_bil_le M hu)
    nlinarith [nsq_nonneg w]

/-- The sorted eigenvalues move by at most the sum of the absolute values of the entries of the
difference. -/
theorem abs_lam_sub_le_sum (A B : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    |lam A k - lam B k| ≤ ∑ i, ∑ j, ‖A i j - B i j‖ :=
  abs_lam_sub_le (fun w => abs_bil_le_sum_mul (A - B) w) k

theorem continuous_lam (k : Fin n) : Continuous fun A : Matrix (Fin n) (Fin n) ℂ => lam A k := by
  rw [continuous_iff_continuousAt]
  intro A0
  have hc : Continuous fun A : Matrix (Fin n) (Fin n) ℂ => ∑ i, ∑ j, ‖A i j - A0 i j‖ := by
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    exact ((continuous_apply_apply i j).sub continuous_const).norm
  have h0 : Filter.Tendsto (fun A : Matrix (Fin n) (Fin n) ℂ => ∑ i, ∑ j, ‖A i j - A0 i j‖)
      (nhds A0) (nhds 0) := by
    have := hc.tendsto A0
    simpa using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun A => ?_) h0
  rw [Real.norm_eq_abs]
  exact abs_lam_sub_le_sum A A0 k

instance instBorelSpaceMatrix : BorelSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))

theorem measurable_lam (k : Fin n) : Measurable fun A : Matrix (Fin n) (Fin n) ℂ => lam A k :=
  (continuous_lam k).measurable

theorem measurable_topEig : Measurable fun A : Matrix (Fin n) (Fin n) ℂ => topEig A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact measurable_of_finite _
  haveI : NeZero n := ⟨hn.ne'⟩
  simp only [topEig_eq_lam]
  exact measurable_lam 0

/-! ## Tridiagonal perturbations -/

/-- Schur's test for the quadratic form: absolute row and column sums at most `c` bound the form
by `c ‖w‖²`. -/
theorem abs_bil_le_of_row_col (M : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ c) (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ c) (w : Fin n → ℂ) :
    |bil M w w| ≤ c * nsq w := by
  unfold bil
  simp only [dotProduct, mulVec, Pi.star_apply]
  have e1 : ∑ i, ∑ j, ‖M i j‖ * ‖w i‖ ^ 2 / 2 = (∑ i, (∑ j, ‖M i j‖) * ‖w i‖ ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
  have e2 : ∑ i, ∑ j, ‖M i j‖ * ‖w j‖ ^ 2 / 2 = (∑ j, (∑ i, ‖M i j‖) * ‖w j‖ ^ 2) / 2 := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
  have b1 : ∑ i, (∑ j, ‖M i j‖) * ‖w i‖ ^ 2 ≤ c * nsq w := by
    rw [nsq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (by positivity)
  have b2 : ∑ j, (∑ i, ‖M i j‖) * ‖w j‖ ^ 2 ≤ c * nsq w := by
    rw [nsq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (by positivity)
  calc |(∑ i, star (w i) * ∑ j, M i j * w j).re|
      ≤ ‖∑ i, star (w i) * ∑ j, M i j * w j‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖M i j‖ * (‖w i‖ * ‖w j‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact le_of_eq (by ring)
    _ ≤ ∑ i, ∑ j, (‖M i j‖ * ‖w i‖ ^ 2 / 2 + ‖M i j‖ * ‖w j‖ ^ 2 / 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        nlinarith [mul_nonneg (norm_nonneg (M i j)) (sq_nonneg (‖w i‖ - ‖w j‖))]
    _ = (∑ i, (∑ j, ‖M i j‖) * ‖w i‖ ^ 2) / 2 + (∑ j, (∑ i, ‖M i j‖) * ‖w j‖ ^ 2) / 2 := by
        simp only [Finset.sum_add_distrib]
        rw [e1, e2]
    _ ≤ c * nsq w := by linarith

theorem sum_ite_le_of_unique (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ j j', P j → P j' → j = j') {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ j, (if P j then δ else 0) ≤ δ := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter P).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb =>
      hP a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  have h2 : ((Finset.univ.filter P).card : ℝ) ≤ 1 := by exact_mod_cast h1
  nlinarith

/-- The row sums of a tridiagonal matrix with entries at most `δ` are at most `3δ`. -/
theorem sum_norm_le_of_tridiag (E : Matrix (Fin n) (Fin n) ℂ) {δ : ℝ}
    (hfar : ∀ i j : Fin n, ¬((i : ℕ) = j ∨ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → E i j = 0)
    (hnear : ∀ i j, ‖E i j‖ ≤ δ) (i : Fin n) :
    ∑ j, ‖E i j‖ ≤ 3 * δ ∧ ∑ j, ‖E j i‖ ≤ 3 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hnear i i)
  have key : ∀ F : Fin n → ℂ, (∀ j, ‖F j‖ ≤ δ) →
      (∀ j : Fin n, ¬((i : ℕ) = j ∨ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → F j = 0) →
      ∑ j, ‖F j‖ ≤ 3 * δ := by
    intro F hF hF0
    have hb : ∀ j : Fin n, ‖F j‖ ≤ (if (i : ℕ) = j then δ else 0)
        + (if (i : ℕ) + 1 = j then δ else 0) + (if (j : ℕ) + 1 = i then δ else 0) := by
      intro j
      by_cases h : (i : ℕ) = j ∨ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
      · have := hF j
        rcases h with h | h | h
        · simp [h, this]
        · have h2 : ¬((i : ℕ) = j) := by omega
          have h3 : ¬((j : ℕ) + 1 = i) := by omega
          simp [h, h2, h3, this]
        · have h2 : ¬((i : ℕ) = j) := by omega
          have h3 : ¬((i : ℕ) + 1 = j) := by omega
          simp [h, h2, h3, this]
      · rw [hF0 j h]
        push Not at h
        simp [h.1, h.2.1, h.2.2]
    refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s1 := sum_ite_le_of_unique (fun j : Fin n => (i : ℕ) = j)
      (fun j j' h h' => Fin.ext (by omega)) hδ
    have s2 := sum_ite_le_of_unique (fun j : Fin n => (i : ℕ) + 1 = j)
      (fun j j' h h' => Fin.ext (by omega)) hδ
    have s3 := sum_ite_le_of_unique (fun j : Fin n => (j : ℕ) + 1 = i)
      (fun j j' h h' => Fin.ext (by omega)) hδ
    linarith
  refine ⟨key (fun j => E i j) (hnear i) (hfar i), key (fun j => E j i) (fun j => hnear j i) ?_⟩
  intro j hj
  exact hfar j i (by omega)

/-- Two matrices that differ by a tridiagonal matrix with entries at most `δ` have sorted
eigenvalues within `3δ` of each other. -/
theorem abs_lam_sub_le_of_tridiag {A B : Matrix (Fin n) (Fin n) ℂ} {δ : ℝ}
    (hfar : ∀ i j : Fin n, ¬((i : ℕ) = j ∨ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → A i j = B i j)
    (hnear : ∀ i j, ‖A i j - B i j‖ ≤ δ) (k : Fin n) : |lam A k - lam B k| ≤ 3 * δ := by
  refine abs_lam_sub_le (fun w => ?_) k
  have hE := sum_norm_le_of_tridiag (A - B)
    (fun i j h => by rw [Matrix.sub_apply, hfar i j h, sub_self]) hnear
  exact abs_bil_le_of_row_col (A - B) (fun i => (hE i).1) (fun j => (hE j).2) w

theorem lam_zero (k : Fin n) : lam (0 : Matrix (Fin n) (Fin n) ℂ) k = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm (0 : Matrix (Fin n) (Fin n) ℂ)
  have h0 : hpart (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [hpart]
  have h1 : ueig (0 : Matrix (Fin n) (Fin n) ℂ) = 0 :=
    (hpart_isHermitian (0 : Matrix (Fin n) (Fin n) ℂ)).eigenvalues_eq_zero_iff.2 h0
  have h2 := hσ (σ.symm k)
  rw [Equiv.apply_symm_apply, h1] at h2
  exact h2.symm

/-- Absolute row and column sums at most `c` bound every eigenvalue by `c`. -/
theorem abs_lam_le_of_row_col (M : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ c) (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ c) (k : Fin n) :
    |lam M k| ≤ c := by
  have h := abs_lam_sub_le (A := M) (B := 0) (ε := c)
    (fun w => by rw [sub_zero]; exact abs_bil_le_of_row_col M hrow hcol w) k
  rwa [lam_zero, sub_zero] at h

end

end GaussHerm
