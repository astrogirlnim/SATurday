import Theory.ProofComplexity.GaussHermTridiagMat
import Theory.ProofComplexity.GaussHermWeyl
import Theory.ProofComplexity.GaussHermSecondDiff
import Theory.ProofComplexity.GaussHermTails

/-!
# The spectrum of the Gaussian Hermitian matrix: the comparison matrix and the resolvent sum

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file assembles the first step of
Appendix B of that paper (all eigenvalues of the Gaussian matrix are close to those of a
deterministic tridiagonal matrix, with high probability) and restates the inequality for the
expected resolvent sum on the law of the matrix. The Lean development here was written from the
paper and the published literature. It does not use, and is not derived from, the Lean code that
accompanies the paper.

* `lam_tdMat`: a Hermitian matrix and its tridiagonal form have the same sorted eigenvalues.
* `jMat n v`: the deterministic comparison matrix, zero on the diagonal and `√v √m` next to it,
  `m` the number of rows below.
* `abs_lam_jMat_le`: its eigenvalues are at most `2 √v √n` in absolute value (row sums).
* `measureReal_badSet_le`: the union bound over the `2n - 1` entries of the tridiagonal form.
* `gaussHerm_lam_near`: outside an event of that probability, every sorted eigenvalue of the
  Gaussian matrix is within `3δ` of the corresponding eigenvalue of `jMat n v`.
* `lintegral_gapSumM_le`, `ae_lam_lt_topEig`: the expected resolvent sum and the almost sure
  simplicity of the top eigenvalue, on the law `gaussHerm n v` and in terms of the sorted
  eigenvalues.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), steps 1 and 4, session 3
-/

namespace GaussHerm

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal

noncomputable section

/-! ## The tridiagonal form has the same eigenvalues -/

theorem lam_tdMat {Ws : ∀ n, UChoice n} (hW : SendsToE0 Ws) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : lam (tdMat Ws n A) = lam A := by
  rw [← tdU_conj hW n A hA]
  exact lam_conj ⟨_, tdU_mem_unitaryGroup Ws n A⟩ A

/-! ## The comparison matrix and the union bound -/

/-- The deterministic tridiagonal matrix: zero on the diagonal, `√v √m` at the off-diagonal
positions with `m` rows below. -/
def jMat (n : ℕ) (v : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    then ((√v * √((n - 1 - min (i : ℕ) j : ℕ) : ℝ) : ℝ) : ℂ) else 0

/-- The comparison matrix has absolute row sums at most `2 √v √n` (so its norm is at most `2` in
the paper's normalization `v = 1 / n`). -/
theorem sum_norm_jMat_le (n : ℕ) {v : ℝ} (i : Fin n) :
    ∑ j, ‖jMat n v i j‖ ≤ 2 * (√v * √n) ∧ ∑ j, ‖jMat n v j i‖ ≤ 2 * (√v * √n) := by
  have hc : 0 ≤ √v * √(n : ℝ) := by positivity
  have hb : ∀ j : Fin n, ‖jMat n v i j‖
      ≤ (if (i : ℕ) + 1 = j then √v * √(n : ℝ) else 0)
        + (if (j : ℕ) + 1 = i then √v * √(n : ℝ) else 0) := by
    intro j
    have hent : ‖((√v * √((n - 1 - min (i : ℕ) j : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ √v * √(n : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    simp only [jMat, Matrix.of_apply]
    by_cases h1 : (i : ℕ) + 1 = j
    · have h2 : ¬((j : ℕ) + 1 = i) := by omega
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
      exact hent
    · by_cases h2 : (j : ℕ) + 1 = i
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
        exact hent
      · rw [if_neg (by tauto), if_neg h1, if_neg h2, norm_zero, add_zero]
  have hsym : ∀ j : Fin n, jMat n v j i = jMat n v i j := by
    intro j
    simp only [jMat, Matrix.of_apply, min_comm (j : ℕ) i, or_comm]
  have hrow : ∑ j, ‖jMat n v i j‖ ≤ 2 * (√v * √n) := by
    refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
    rw [Finset.sum_add_distrib]
    have s2 := sum_ite_le_of_unique (fun j : Fin n => (i : ℕ) + 1 = j)
      (fun j j' h h' => Fin.ext (by omega)) hc
    have s3 := sum_ite_le_of_unique (fun j : Fin n => (j : ℕ) + 1 = i)
      (fun j j' h h' => Fin.ext (by omega)) hc
    linarith
  refine ⟨hrow, ?_⟩
  simp only [hsym]
  exact hrow

/-- Every eigenvalue of the comparison matrix is at most `2 √v √n` in absolute value. -/
theorem abs_lam_jMat_le (n : ℕ) {v : ℝ} (k : Fin n) : |lam (jMat n v) k| ≤ 2 * (√v * √n) :=
  abs_lam_le_of_row_col _ (fun i => (sum_norm_jMat_le n i).1) (fun j => (sum_norm_jMat_le n j).2) k

/-- The event that some entry of the tridiagonal form is far from the corresponding entry of
`jMat n v`. -/
def badSet (Ws : ∀ n, UChoice n) (n : ℕ) (v s t : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | (∃ k, k < n ∧ s ≤ |tdDiag Ws n A k|)
    ∨ (∃ k, k + 1 < n ∧ √v * t ≤ |tdOff Ws n A k - √v * √((n - 1 - k : ℕ) : ℝ)|)}

/-- The union bound over the `n` diagonal and `n - 1` off-diagonal entries. -/
theorem measureReal_badSet_le (Ws : ∀ n, UChoice n) (n : ℕ) {v s t : ℝ} (hv : 0 < v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (gaussHerm n v).real (badSet Ws n v s t)
      ≤ 2 * n * exp (-s ^ 2 / (2 * v)) + 2 * ((n - 1 : ℕ) : ℝ) * exp (-t ^ 2) := by
  set D : ℕ → Set (Matrix (Fin n) (Fin n) ℂ) := fun k => {A | s ≤ |tdDiag Ws n A k|} with hD
  set O : ℕ → Set (Matrix (Fin n) (Fin n) ℂ) :=
    fun k => {A | √v * t ≤ |tdOff Ws n A k - √v * √((n - 1 - k : ℕ) : ℝ)|} with hO
  have hsub : badSet Ws n v s t
      ⊆ (⋃ k ∈ Finset.range n, D k) ∪ (⋃ k ∈ Finset.range (n - 1), O k) := by
    rintro A (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) h)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) h)
  have hDk : ∀ k ∈ Finset.range n, (gaussHerm n v).real (D k) ≤ 2 * exp (-s ^ 2 / (2 * v)) :=
    fun k hk => tdDiag_tail Ws hv.le (Finset.mem_range.1 hk) hs
  have hOk : ∀ k ∈ Finset.range (n - 1), (gaussHerm n v).real (O k) ≤ 2 * exp (-t ^ 2) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    exact tdOff_tail Ws hv (m := n - 1 - k) (n := n) (k := k) (by omega) ht
  calc (gaussHerm n v).real (badSet Ws n v s t)
      ≤ (gaussHerm n v).real ((⋃ k ∈ Finset.range n, D k) ∪ (⋃ k ∈ Finset.range (n - 1), O k)) :=
        measureReal_mono hsub
    _ ≤ (gaussHerm n v).real (⋃ k ∈ Finset.range n, D k)
        + (gaussHerm n v).real (⋃ k ∈ Finset.range (n - 1), O k) := measureReal_union_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (gaussHerm n v).real (D k)
        + ∑ k ∈ Finset.range (n - 1), (gaussHerm n v).real (O k) :=
        add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _k ∈ Finset.range n, 2 * exp (-s ^ 2 / (2 * v))
        + ∑ _k ∈ Finset.range (n - 1), 2 * exp (-t ^ 2) :=
        add_le_add (Finset.sum_le_sum hDk) (Finset.sum_le_sum hOk)
    _ = 2 * n * exp (-s ^ 2 / (2 * v)) + 2 * ((n - 1 : ℕ) : ℝ) * exp (-t ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul]
        ring

/-- Off the bad event, the tridiagonal form of a Hermitian matrix is entrywise close to the
comparison matrix, so all sorted eigenvalues are close. -/
theorem abs_lam_sub_jMat_le {Ws : ∀ n, UChoice n} (hW : SendsToE0 Ws) {n : ℕ} {v s t δ : ℝ}
    (hsδ : s ≤ δ) (htδ : √v * t ≤ δ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hgood : A ∉ badSet Ws n v s t) (k : Fin n) :
    |lam A k - lam (jMat n v) k| ≤ 3 * δ := by
  have hd : ∀ k, k < n → |tdDiag Ws n A k| < s := by
    intro k hk
    by_contra h
    exact hgood (Or.inl ⟨k, hk, not_lt.1 h⟩)
  have ho : ∀ k, k + 1 < n → |tdOff Ws n A k - √v * √((n - 1 - k : ℕ) : ℝ)| < √v * t := by
    intro k hk
    by_contra h
    exact hgood (Or.inr ⟨k, hk, not_lt.1 h⟩)
  have hδ : 0 ≤ δ := by
    have := hd k k.2
    linarith [abs_nonneg (tdDiag Ws n A k)]
  rw [← lam_tdMat hW hA]
  refine abs_lam_sub_le_of_tridiag (fun i j h => ?_) (fun i j => ?_) k
  · push Not at h
    rw [tdMat_apply]
    simp [jMat, h.1, h.2.1, h.2.2]
  · rw [tdMat_apply]
    by_cases h1 : (i : ℕ) = j
    · have h2 : ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
      rw [if_pos h1]
      simp only [jMat, Matrix.of_apply]
      rw [if_neg h2, sub_zero, Complex.norm_real, Real.norm_eq_abs]
      exact ((hd i i.2).le).trans hsδ
    · by_cases h2 : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
      · simp only [h1, if_false, jMat, Matrix.of_apply, h2, if_true]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hm : min (i : ℕ) j + 1 < n := by
          have := i.2
          have := j.2
          omega
        exact ((ho _ hm).le).trans htδ
      · simp only [h1, if_false, jMat, Matrix.of_apply, h2, sub_zero, norm_zero]
        exact hδ

/-- Step 1 of Appendix B, assembled: outside an event of small probability, every sorted
eigenvalue of the Gaussian Hermitian matrix is within `3δ` of the corresponding eigenvalue of the
deterministic tridiagonal matrix `jMat n v`. -/
theorem gaussHerm_lam_near (n : ℕ) {v s t δ : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsδ : s ≤ δ) (htδ : √v * t ≤ δ) :
    (gaussHerm n v).real {A | ∃ k : Fin n, 3 * δ < |lam A k - lam (jMat n v) k|}
      ≤ 2 * n * exp (-s ^ 2 / (2 * v)) + 2 * ((n - 1 : ℕ) : ℝ) * exp (-t ^ 2) := by
  refine le_trans ?_ (measureReal_badSet_le householder n hv hs ht)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [gaussHerm_isHermitian n v] with A hA
  intro ⟨k, hk⟩
  by_contra hgood
  exact absurd (abs_lam_sub_jMat_le householder_sendsToE0 hsδ htδ hA hgood k) (not_le.2 hk)

/-! ## The resolvent sum on the law of the matrix -/

section Gap

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- The resolvent sum at the top eigenvalue of (the Hermitian part of) a matrix: `Σ 1 / (λ₁ - λ_k)`
over the sorted eigenvalues strictly below the top one. -/
def gapSumM (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ k, if lam A k < topEig A then (topEig A - lam A k)⁻¹ else 0

theorem measurable_gapSumM : Measurable (gapSumM (n := n)) := by
  unfold gapSumM
  refine Finset.measurable_sum _ fun k _ => ?_
  exact Measurable.ite (measurableSet_lt (measurable_lam k) measurable_topEig)
    (measurable_topEig.sub (measurable_lam k)).inv measurable_const

theorem eigenvalues_congr {A B : Matrix (Fin n) (Fin n) ℂ} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : hA.eigenvalues = hB.eigenvalues := by
  subst h
  rfl

theorem eig_eq_ueig (v : ℝ) (x : Gin n) : eig v x = ueig (hermOf v x) :=
  eigenvalues_congr (hpart_eq (hermOf_isHermitian v x)).symm _ _

theorem gapSum_eq (v : ℝ) (x : Gin n) : gapSum v x = gapSumM (hermOf v x) := by
  unfold gapSum gapSumM
  rw [eig_eq_ueig]
  exact sum_ueig (hermOf v x)
    (fun e => if e < topEig (hermOf v x) then (topEig (hermOf v x) - e)⁻¹ else 0)

variable [NeZero n]

/-- The expected resolvent sum, on the law of the Gaussian Hermitian matrix:
`2 v E Σ_{λ_k < λ₁} 1 / (λ₁ - λ_k) ≤ E λ₁`. -/
theorem lintegral_gapSumM_le {v : ℝ} (hv : 0 ≤ v) :
    ∫⁻ A, ENNReal.ofReal (2 * v * gapSumM A) ∂(gaussHerm n v)
      ≤ ENNReal.ofReal (∫ A, topEig A ∂(gaussHerm n v)) := by
  have h := lintegral_gapSum_le (n := n) hv
  have hm : Measurable fun A : Matrix (Fin n) (Fin n) ℂ => ENNReal.ofReal (2 * v * gapSumM A) :=
    ENNReal.measurable_ofReal.comp (measurable_gapSumM.const_mul _)
  unfold gaussHerm
  rw [lintegral_map hm (measurable_hermOf v),
    integral_map (measurable_hermOf v).aemeasurable measurable_topEig.aestronglyMeasurable]
  simp only [← gapSum_eq]
  exact h

/-- Almost surely every sorted eigenvalue after the first is strictly below the top one. -/
theorem ae_lam_lt_topEig {v : ℝ} (hv : 0 < v) :
    ∀ᵐ A ∂(gaussHerm n v), ∀ k : Fin n, k ≠ 0 → lam A k < topEig A := by
  have hset : MeasurableSet
      {A : Matrix (Fin n) (Fin n) ℂ | ∀ k : Fin n, k ≠ 0 → lam A k < topEig A} := by
    have e : {A : Matrix (Fin n) (Fin n) ℂ | ∀ k : Fin n, k ≠ 0 → lam A k < topEig A}
        = ⋂ k : Fin n, ⋂ _ : k ≠ 0, {A | lam A k < topEig A} := by
      ext A
      simp
    rw [e]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_lam k) measurable_topEig
  unfold gaussHerm
  rw [ae_map_iff (measurable_hermOf v).aemeasurable hset]
  filter_upwards [ae_top_simple (n := n) hv] with x hx k hk
  refine lt_of_le_of_ne (lam_le_topEig _ k) fun heq => hk ?_
  obtain ⟨σ, hσ⟩ := exists_perm (hermOf v x)
  have h1 : eig v x (σ.symm k) = lamTop v x := by
    rw [eig_eq_ueig, hσ, Equiv.apply_symm_apply]
    exact heq
  have h2 : eig v x (σ.symm 0) = lamTop v x := by
    rw [eig_eq_ueig, hσ, Equiv.apply_symm_apply]
    exact (topEig_eq_lam _).symm
  exact σ.symm.injective (hx _ _ h1 h2)

end Gap

end

end GaussHerm
