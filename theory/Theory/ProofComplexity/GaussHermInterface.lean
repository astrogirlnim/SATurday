import Theory.ProofComplexity.GaussHermGapLimit
import Mathlib.Analysis.Complex.Isometry

/-!
# Interface lemmas for the Gaussian Hermitian matrix

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file collects the facts about the
Gaussian Hermitian matrix of Section 5 of that paper that the later steps use, next to the
spectral estimates. The Lean development here was written from the paper and the published
literature. It does not use, and is not derived from, the Lean code that accompanies the paper.

* Two-sided Rayleigh bound. `abs_bil_le_of_abs_lam`: if every eigenvalue of the Hermitian part
  of `A` is at most `c` in absolute value, then `|wᴴ A w| ≤ c ‖w‖²`. `quadForm_eq_bil` and
  `norm_quadForm_le` give the same for the complex number `wᴴ A w` when `A` is Hermitian.
  `exists_top_coord`: `wᴴ A w ≤ λ₁ |vᴴ w|² + λ₂ (‖w‖² - |vᴴ w|²)`, the inequality that turns a
  gap into closeness to the top eigenvector.
* The spectral event. `specGood n hn γ` is the event of `spectral_estimates`;
  `measurableSet_specGood`, `measurableSet_specBad`, and the restatement `spectral_estimates_good`.
* Entrywise twist. For unit complex numbers `u i j` with `u j i = (u i j)⁻¹`, the map
  `A ↦ (u i j * A i j)` preserves the law `gaussHerm n v` (`gaussHerm_map_twist`). The paper's
  `A(h)_ij = Z_ij ζ^(h_ij)` is the case `u i j = ζ ^ h i j` with `h` antisymmetric
  (`gaussHerm_map_twist_zpow`). For a general antisymmetric `h` this map is not a conjugation by
  a diagonal unitary (it is one exactly when `h i j = r i - r j`); the invariance comes from the
  rotation invariance of the individual entries.
* Entry laws. `gaussHerm_map_diag`: a diagonal entry is a real Gaussian of variance `v`.
  `gaussHerm_map_offDiag`: an off-diagonal entry is `√(v/2)` times a standard Gaussian of `ℂ`,
  and `integral_norm_sq_offDiag`: its mean square is `v`.
* Joint law. `gaussHerm_eq_map_triMat`: `gaussHerm n v` is the law of the Hermitian matrix with
  diagonal `√v d_i` and entries `√(v/2) z_ij` above the diagonal, where `(d, z)` is a standard
  Gaussian vector of `ℝ^n × ℂ^(pairs i < j)`. This is the paper's definition (independent
  entries on and above the diagonal).

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), interface lemmas, session 5
-/

namespace GaussHerm

open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

variable {n : ℕ}

/-! ## The two-sided Rayleigh bound -/

/-- The quadratic form in the eigenbasis of the Hermitian part. -/
theorem bil_eq_sum_ueig (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    bil A w w = ∑ i, ueig A i * ‖(star (uvec A).1 *ᵥ w) i‖ ^ 2 := by
  rw [← bil_hpart, hpart_eq_conj, bil_conj_rdiag]

/-- Two-sided Rayleigh bound: if all eigenvalues of the Hermitian part of `A` are at most `c` in
absolute value, then `|wᴴ A w| ≤ c ‖w‖²`. -/
theorem abs_bil_le_of_abs_lam {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (h : ∀ k, |lam A k| ≤ c)
    (w : Fin n → ℂ) : |bil A w w| ≤ c * nsq w := by
  obtain ⟨σ, hσ⟩ := exists_perm A
  rw [bil_eq_sum_ueig, ← nsq_star_mulVec (uvec A) w, nsq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖(star (uvec A).1 *ᵥ w) i‖ ^ 2), hσ]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

/-- Lower Rayleigh bound: `wᴴ A w ≥ λ_min ‖w‖²`, with `c` any lower bound for the eigenvalues. -/
theorem le_bil_of_le_lam {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (h : ∀ k, c ≤ lam A k)
    (w : Fin n → ℂ) : c * nsq w ≤ bil A w w := by
  obtain ⟨σ, hσ⟩ := exists_perm A
  rw [bil_eq_sum_ueig, ← nsq_star_mulVec (uvec A) w, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hσ]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

/-- The two-sided Rayleigh bound with the largest absolute value of an eigenvalue. -/
theorem abs_bil_le_iSup_abs_lam (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    |bil A w w| ≤ (⨆ k, |lam A k|) * nsq w :=
  abs_bil_le_of_abs_lam (fun k => le_ciSup (Finite.bddAbove_range fun k => |lam A k|) k) w

/-- Rayleigh bound with the second eigenvalue: there is a coordinate `i0` of the eigenbasis
(that of a top eigenvector `v`, so that `‖(Uᴴ w) i0‖ = |vᴴ w|`) with
`wᴴ A w ≤ λ₁ |vᴴ w|² + λ₂ (‖w‖² - |vᴴ w|²)` for every `w`. -/
theorem exists_top_coord (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ i0 : Fin n, ueig A i0 = lam A ⟨0, by omega⟩ ∧ ∀ w : Fin n → ℂ,
      bil A w w ≤ lam A ⟨0, by omega⟩ * ‖(star (uvec A).1 *ᵥ w) i0‖ ^ 2
        + lam A ⟨1, hn⟩ * (nsq w - ‖(star (uvec A).1 *ᵥ w) i0‖ ^ 2) := by
  obtain ⟨σ, hσ⟩ := exists_perm A
  refine ⟨σ.symm ⟨0, by omega⟩, by rw [hσ, Equiv.apply_symm_apply], fun w => ?_⟩
  have hn' : nsq w = ∑ i, ‖(star (uvec A).1 *ᵥ w) i‖ ^ 2 := (nsq_star_mulVec (uvec A) w).symm
  rw [bil_eq_sum_ueig, hn',
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (σ.symm ⟨0, by omega⟩)),
    ← Finset.add_sum_erase Finset.univ (fun i => ‖(star (uvec A).1 *ᵥ w) i‖ ^ 2)
      (Finset.mem_univ (σ.symm ⟨0, by omega⟩)), add_sub_cancel_left, Finset.mul_sum]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i hi => ?_)
  · rw [hσ, Equiv.apply_symm_apply]
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hσ]
    apply lam_antitone
    have h0 : σ i ≠ ⟨0, by omega⟩ := fun h =>
      (Finset.ne_of_mem_erase hi) (by rw [← h, Equiv.symm_apply_apply])
    have h1 : (σ i).val ≠ 0 := fun h => h0 (Fin.ext h)
    exact Fin.mk_le_of_le_val (by omega)

/-- For a Hermitian matrix the quadratic form `wᴴ A w` is real. -/
theorem quadForm_eq_bil {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (w : Fin n → ℂ) :
    star w ⬝ᵥ A *ᵥ w = (bil A w w : ℂ) := by
  have h : star (star w ⬝ᵥ A *ᵥ w) = star w ⬝ᵥ A *ᵥ w := by
    have h1 : star w ⬝ᵥ Aᴴ *ᵥ w = star (star w ⬝ᵥ A *ᵥ w) := by
      rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
    rw [← h1, hA.eq]
  refine Complex.ext (by simp [bil]) ?_
  rw [Complex.ofReal_im]
  exact Complex.conj_eq_iff_im.1 h

/-- Two-sided Rayleigh bound for a Hermitian matrix, for the complex quadratic form. -/
theorem norm_quadForm_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ k, |lam A k| ≤ c) (w : Fin n → ℂ) : ‖star w ⬝ᵥ A *ᵥ w‖ ≤ c * nsq w := by
  rw [quadForm_eq_bil hA, Complex.norm_real, Real.norm_eq_abs]
  exact abs_bil_le_of_abs_lam h w

/-! ## The spectral event -/

/-- The good event of the spectral estimates: top eigenvalue at least `1`, all eigenvalues at
most `4` in absolute value, and a gap of more than `γ` between the two largest eigenvalues. -/
def specGood (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | 1 ≤ topEig A ∧ (∀ k, |lam A k| ≤ 4) ∧ γ < topEig A - lam A ⟨1, hn⟩}

theorem measurableSet_specGood (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) : MeasurableSet (specGood n hn γ) := by
  have e : specGood n hn γ = {A | 1 ≤ topEig A} ∩ ((⋂ k : Fin n, {A | |lam A k| ≤ 4})
      ∩ {A | γ < topEig A - lam A ⟨1, hn⟩}) := by
    ext A
    simp [specGood]
  rw [e]
  refine (measurableSet_le measurable_const measurable_topEig).inter
    ((MeasurableSet.iInter fun k => ?_).inter ?_)
  · exact measurableSet_le (continuous_abs.measurable.comp (measurable_lam k)) measurable_const
  · exact measurableSet_lt measurable_const (measurable_topEig.sub (measurable_lam _))

/-- The bad event of `spectral_estimates`, in the form it is stated there, is measurable. -/
theorem measurableSet_specBad (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℂ | ¬(1 ≤ topEig A ∧ (∀ k, |lam A k| ≤ 4)
      ∧ γ < topEig A - lam A ⟨1, hn⟩)} :=
  (measurableSet_specGood n hn γ).compl

/-- The spectral estimates as a lower bound for the probability of the good event. -/
theorem spectral_estimates_good {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      1 - ε ≤ (gaussHerm n (1 / n)).real (specGood n hn ((n : ℝ) ^ (-0.77 : ℝ))) := by
  obtain ⟨N, hN⟩ := spectral_estimates hε
  refine ⟨N, fun n hn hNn => ?_⟩
  have h := hN n hn hNn
  have hc := probReal_compl_eq_one_sub (μ := gaussHerm n (1 / n))
    (measurableSet_specGood n hn ((n : ℝ) ^ (-0.77 : ℝ)))
  have e : (specGood n hn ((n : ℝ) ^ (-0.77 : ℝ)))ᶜ
      = {A : Matrix (Fin n) (Fin n) ℂ | ¬(1 ≤ topEig A ∧ (∀ k, |lam A k| ≤ 4)
        ∧ (n : ℝ) ^ (-0.77 : ℝ) < topEig A - lam A ⟨1, hn⟩)} := rfl
  rw [e] at hc
  linarith

/-! ## The entrywise twist -/

/-- Entrywise multiplication of a point of `Gin n` by unit complex numbers, as a linear isometric
equivalence. -/
def twistL (u : Fin n → Fin n → Circle) : Gin n ≃ₗᵢ[ℝ] Gin n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun p : Fin n × Fin n => rotation (u p.1 p.2)

theorem twistL_apply (u : Fin n → Fin n → Circle) (x : Gin n) (p : Fin n × Fin n) :
    twistL u x p = (u p.1 p.2 : ℂ) * x p := rfl

/-- Entrywise multiplication of a matrix by unit complex numbers. -/
def twist (u : Fin n → Fin n → Circle) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (u i j : ℂ) * A i j

@[simp] theorem twist_apply (u : Fin n → Fin n → Circle) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : twist u A i j = (u i j : ℂ) * A i j := rfl

theorem measurable_twist (u : Fin n → Fin n → Circle) : Measurable (twist u) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [twist_apply]
  fun_prop

theorem hermOf_twistL (v : ℝ) (u : Fin n → Fin n → Circle) (hu : ∀ i j, u j i = (u i j)⁻¹)
    (x : Gin n) : hermOf v (twistL u x) = twist u (hermOf v x) := by
  ext i j
  rw [twist_apply, hermOf_apply, hermOf_apply, twistL_apply, twistL_apply]
  show _ * ((u i j : ℂ) * x (i, j) + conj ((u j i : ℂ) * x (j, i))) = _
  rw [hu i j, map_mul, Circle.coe_inv_eq_conj, Complex.conj_conj]
  ring

/-- The twisted matrix of a Hermitian matrix is Hermitian. -/
theorem twist_isHermitian (u : Fin n → Fin n → Circle) (hu : ∀ i j, u j i = (u i j)⁻¹)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : (twist u A).IsHermitian := by
  ext i j
  have h := congrFun (congrFun hA i) j
  rw [conjTranspose_apply] at h
  rw [conjTranspose_apply, twist_apply, twist_apply, star_mul', h, hu i j,
    Circle.coe_inv_eq_conj]
  simp

/-- Twist invariance: for unit complex numbers with `u j i = (u i j)⁻¹`, the entrywise twist
`A ↦ (u i j * A i j)` preserves the law of the Gaussian Hermitian matrix. No condition on the
diagonal of `u` is needed (the hypothesis forces `u i i = ±1`). -/
theorem gaussHerm_map_twist (n : ℕ) (v : ℝ) (u : Fin n → Fin n → Circle)
    (hu : ∀ i j, u j i = (u i j)⁻¹) : (gaussHerm n v).map (twist u) = gaussHerm n v := by
  rw [gaussHerm, Measure.map_map (measurable_twist u) (measurable_hermOf v)]
  have : twist u ∘ hermOf v = hermOf v ∘ twistL u := by
    funext x
    simp [hermOf_twistL v u hu]
  rw [this, ← Measure.map_map (measurable_hermOf v) (twistL u).continuous.measurable,
    stdGaussian_map]

/-- The paper's form of the twist: `A(h)_ij = A_ij ζ^(h_ij)` for a unit complex number `ζ` and an
antisymmetric integer array `h` (so `h i i = 0`). -/
theorem gaussHerm_map_twist_zpow (n : ℕ) (v : ℝ) (ζ : Circle) (h : Fin n → Fin n → ℤ)
    (hanti : ∀ i j, h j i = -h i j) :
    (gaussHerm n v).map (fun A => Matrix.of fun i j => A i j * (ζ : ℂ) ^ h i j) = gaussHerm n v := by
  have e : (fun A : Matrix (Fin n) (Fin n) ℂ => Matrix.of fun i j => A i j * (ζ : ℂ) ^ h i j)
      = twist fun i j => ζ ^ h i j := by
    funext A
    ext i j
    simp [mul_comm]
  rw [e]
  exact gaussHerm_map_twist n v _ fun i j => by rw [hanti i j, _root_.zpow_neg]

/-- The twist by a coboundary `u i j = d i / d j` is conjugation by the diagonal unitary
`diag d`. This is the offset action `h i j ↦ h i j + r i - r j` of the paper. -/
theorem twist_coboundary (d : Fin n → Circle) (A : Matrix (Fin n) (Fin n) ℂ) :
    twist (fun i j => d i / d j) A
      = diagonal (fun i => (d i : ℂ)) * A * star (diagonal fun i => (d i : ℂ)) := by
  ext i j
  have hj : ((d j : ℂ))⁻¹ = conj (d j : ℂ) := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  rw [twist_apply, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp [div_eq_mul_inv, hj]
  ring

/-! ## The laws of the entries -/

/-- The real part of a diagonal coordinate, as a continuous linear functional. -/
def reDiag (i : Fin n) : Gin n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (x (i, i)).re
      map_add' := fun _ _ => by simp
      map_smul' := fun r x => by
        show ((r : ℂ) * x (i, i)).re = r * (x (i, i)).re
        simp }

/-- A real number as a diagonal entry of a matrix that is zero elsewhere. -/
def diagEmb (i : Fin n) : ℝ →L[ℝ] Gin n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => toLp 2 fun p => if p = (i, i) then (r : ℂ) else 0
      map_add' := fun a b => by
        ext p
        by_cases hp : p = (i, i) <;> simp [hp]
      map_smul' := fun a b => by
        ext p
        show (if p = (i, i) then ((a * b : ℝ) : ℂ) else 0)
          = (a : ℂ) * (if p = (i, i) then (b : ℂ) else 0)
        by_cases hp : p = (i, i) <;> simp [hp] }

theorem stdGaussian_map_reDiag (i : Fin n) :
    (stdGaussian (Gin n)).map (reDiag i) = gaussianReal 0 1 := by
  rw [← stdGaussian_real]
  refine stdGaussian_map_of_rightInverse (reDiag i) (diagEmb i) ?_ ?_ ?_
  · intro r
    show ((if (i, i) = (i, i) then (r : ℂ) else 0)).re = r
    simp
  · intro x
    show ‖(x (i, i)).re‖ ≤ ‖x‖
    calc ‖(x (i, i)).re‖ ≤ ‖x (i, i)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ := PiLp.norm_apply_le x (i, i)
  · intro r
    have h2 : ‖diagEmb i r‖ ^ 2 = ‖r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      show ∑ p : Fin n × Fin n, ‖(if p = (i, i) then (r : ℂ) else 0)‖ ^ 2 = ‖r‖ ^ 2
      rw [Finset.sum_eq_single (i, i)]
      · simp
      · intro p _ hp
        simp [hp]
      · simp
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2)

/-- Every diagonal entry of the Gaussian Hermitian matrix is a real Gaussian of variance `v`. -/
theorem gaussHerm_map_diag (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (i : Fin n) :
    (gaussHerm n v).map (fun A => (A i i).re) = gaussianReal 0 v.toNNReal := by
  have hm : Measurable fun A : Matrix (Fin n) (Fin n) ℂ => (A i i).re :=
    Complex.measurable_re.comp ((measurable_pi_apply i).comp (measurable_pi_apply i))
  have hfun : (fun A : Matrix (Fin n) (Fin n) ℂ => (A i i).re) ∘ hermOf v
      = (fun r => Real.sqrt v * r) ∘ reDiag i := by
    funext x
    show (hermOf v x i i).re = Real.sqrt v * (x (i, i)).re
    rw [hermOf_apply]
    simp
    ring
  unfold gaussHerm
  rw [Measure.map_map hm (measurable_hermOf v), hfun,
    ← Measure.map_map (measurable_const_mul _) (reDiag i).continuous.measurable,
    stdGaussian_map_reDiag, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]

/-- The diagonal entries of a Hermitian matrix are real. -/
theorem diag_im_eq_zero {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (i : Fin n) :
    (A i i).im = 0 := by
  have h := congrFun (congrFun hA i) i
  rw [conjTranspose_apply] at h
  exact Complex.conj_eq_iff_im.1 h

/-- The symmetrized off-diagonal coordinate `(x_ij + conj x_ji) / √2`. -/
def offMap (i j : Fin n) : Gin n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (invSqrt2 : ℂ) * (x (i, j) + conj (x (j, i)))
      map_add' := fun x y => by
        simp
        ring
      map_smul' := fun r x => by
        show (invSqrt2 : ℂ) * ((r : ℂ) * x (i, j) + conj ((r : ℂ) * x (j, i)))
          = (r : ℂ) * ((invSqrt2 : ℂ) * (x (i, j) + conj (x (j, i))))
        simp
        ring }

theorem offMap_apply (i j : Fin n) (x : Gin n) :
    offMap i j x = (invSqrt2 : ℂ) * (x (i, j) + conj (x (j, i))) := rfl

/-- A right inverse of `offMap i j` for `i ≠ j`. -/
def offEmb (i j : Fin n) : ℂ →L[ℝ] Gin n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => toLp 2 fun p =>
        if p = (i, j) then (invSqrt2 : ℂ) * z
        else if p = (j, i) then (invSqrt2 : ℂ) * conj z else 0
      map_add' := fun a b => by
        ext p
        by_cases hp : p = (i, j)
        · simp [hp, mul_add]
        · by_cases hq : p = (j, i)
          · subst hq
            show (if ((j, i) : Fin n × Fin n) = (i, j) then (invSqrt2 : ℂ) * (a + b)
                else if ((j, i) : Fin n × Fin n) = (j, i) then (invSqrt2 : ℂ) * conj (a + b) else 0)
              = (if ((j, i) : Fin n × Fin n) = (i, j) then (invSqrt2 : ℂ) * a
                else if ((j, i) : Fin n × Fin n) = (j, i) then (invSqrt2 : ℂ) * conj a else 0)
              + (if ((j, i) : Fin n × Fin n) = (i, j) then (invSqrt2 : ℂ) * b
                else if ((j, i) : Fin n × Fin n) = (j, i) then (invSqrt2 : ℂ) * conj b else 0)
            rw [if_neg hp, if_pos rfl, if_neg hp, if_pos rfl, if_neg hp, if_pos rfl, map_add]
            ring
          · simp [hp, hq]
      map_smul' := fun a b => by
        ext p
        show (if p = (i, j) then (invSqrt2 : ℂ) * ((a : ℂ) * b)
            else if p = (j, i) then (invSqrt2 : ℂ) * conj ((a : ℂ) * b) else 0)
          = (a : ℂ) * (if p = (i, j) then (invSqrt2 : ℂ) * b
            else if p = (j, i) then (invSqrt2 : ℂ) * conj b else 0)
        by_cases hp : p = (i, j)
        · simp only [hp, if_true]
          ring
        · by_cases hq : p = (j, i)
          · subst hq
            rw [if_neg hp, if_pos rfl, if_neg hp, if_pos rfl, map_mul, Complex.conj_ofReal]
            ring
          · simp [hp, hq] }

theorem norm_add_conj_sq_le (a b : ℂ) : 1 / 2 * ‖a + conj b‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h1 : ‖a + conj b‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]
  have h2 : ‖a + conj b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem stdGaussian_map_offMap {i j : Fin n} (hij : i ≠ j) :
    (stdGaussian (Gin n)).map (offMap i j) = stdGaussian ℂ := by
  have hne : ((i, j) : Fin n × Fin n) ≠ (j, i) := fun h => hij (Prod.ext_iff.1 h).1
  refine stdGaussian_map_of_rightInverse (offMap i j) (offEmb i j) ?_ ?_ ?_
  · intro z
    show (invSqrt2 : ℂ) * ((if ((i, j) : Fin n × Fin n) = (i, j) then (invSqrt2 : ℂ) * z
        else if ((i, j) : Fin n × Fin n) = (j, i) then (invSqrt2 : ℂ) * conj z else 0)
      + conj (if ((j, i) : Fin n × Fin n) = (i, j) then (invSqrt2 : ℂ) * z
        else if ((j, i) : Fin n × Fin n) = (j, i) then (invSqrt2 : ℂ) * conj z else 0)) = z
    rw [if_pos rfl, if_neg hne.symm, if_pos rfl, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    linear_combination (2 * z) * invSqrt2_mul_self_complex
  · intro x
    have h2 : ‖offMap i j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [offMap_apply, norm_invSqrt2_mul_sq, EuclideanSpace.norm_sq_eq]
      refine (norm_add_conj_sq_le _ _).trans ?_
      have := Finset.sum_le_univ_sum_of_nonneg (s := {(i, j), (j, i)})
        (f := fun p : Fin n × Fin n => ‖x p‖ ^ 2) (fun p => by positivity)
      rwa [Finset.sum_pair hne] at this
    exact le_of_sq_le_sq h2 (norm_nonneg _)
  · intro z
    have h2 : ‖offEmb i j z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      show ∑ p : Fin n × Fin n, ‖(if p = (i, j) then (invSqrt2 : ℂ) * z
          else if p = (j, i) then (invSqrt2 : ℂ) * conj z else 0)‖ ^ 2 = ‖z‖ ^ 2
      rw [← Finset.sum_subset (Finset.subset_univ {(i, j), (j, i)}), Finset.sum_pair hne]
      · rw [if_pos rfl, if_neg hne.symm, if_pos rfl, norm_invSqrt2_mul_sq, norm_invSqrt2_mul_sq,
          RCLike.norm_conj]
        ring
      · intro p _ hp
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [hp.1, hp.2]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2)

theorem measurable_entry (i j : Fin n) :
    Measurable fun A : Matrix (Fin n) (Fin n) ℂ => A i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Every off-diagonal entry of the Gaussian Hermitian matrix is `√(v/2)` times a standard
Gaussian of `ℂ` (real and imaginary parts independent `N(0, 1)`). -/
theorem gaussHerm_map_offDiag (n : ℕ) (v : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (gaussHerm n v).map (fun A => A i j)
      = (stdGaussian ℂ).map (fun z => ((Real.sqrt v * invSqrt2 : ℝ) : ℂ) * z) := by
  have hfun : (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) ∘ hermOf v
      = (fun z => ((Real.sqrt v * invSqrt2 : ℝ) : ℂ) * z) ∘ offMap i j := by
    funext x
    show hermOf v x i j = ((Real.sqrt v * invSqrt2 : ℝ) : ℂ) * offMap i j x
    rw [hermOf_apply, offMap_apply]
    push_cast
    linear_combination (-(Real.sqrt v : ℂ) * (x (i, j) + conj (x (j, i))))
      * invSqrt2_mul_self_complex
  unfold gaussHerm
  rw [Measure.map_map (measurable_entry i j) (measurable_hermOf v), hfun,
    ← Measure.map_map (measurable_const_mul _) (offMap i j).continuous.measurable,
    stdGaussian_map_offMap hij]

/-- The mean square of an off-diagonal entry is `v`. -/
theorem integral_norm_sq_offDiag (n : ℕ) {v : ℝ} (hv : 0 ≤ v) {i j : Fin n} (hij : i ≠ j) :
    ∫ A, ‖A i j‖ ^ 2 ∂(gaussHerm n v) = v := by
  have h1 : ∫ A, ‖A i j‖ ^ 2 ∂(gaussHerm n v)
      = ∫ z, ‖z‖ ^ 2 ∂((gaussHerm n v).map (fun A => A i j)) := by
    rw [integral_map (measurable_entry i j).aemeasurable
      (by fun_prop : Continuous fun z : ℂ => ‖z‖ ^ 2).aestronglyMeasurable]
  rw [h1, gaussHerm_map_offDiag n v hij, integral_map (measurable_const_mul _).aemeasurable
    (by fun_prop : Continuous fun z : ℂ => ‖z‖ ^ 2).aestronglyMeasurable]
  have h2 : ∀ z : ℂ, ‖((Real.sqrt v * invSqrt2 : ℝ) : ℂ) * z‖ ^ 2 = v / 2 * ‖z‖ ^ 2 := by
    intro z
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt hv, pow_two invSqrt2, invSqrt2_mul_self]
    ring
  simp_rw [h2]
  rw [integral_const_mul, (integral_norm_sq_stdGaussian (E := ℂ)).2, Complex.finrank_real_complex]
  norm_num

/-! ## The joint law of the entries on and above the diagonal -/

/-- The pairs `i < j`. -/
abbrev UpIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

instance instFiniteDimensionalUp (n : ℕ) : FiniteDimensional ℝ (EuclideanSpace ℂ (UpIdx n)) :=
  FiniteDimensional.trans ℝ ℂ (EuclideanSpace ℂ (UpIdx n))

/-- The coordinates of the paper's model: a real number for each diagonal entry and a complex
number for each pair `i < j`. -/
abbrev Tri (n : ℕ) : Type := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℂ (UpIdx n))

/-- A sum over all pairs splits into the diagonal, and the pairs `i < j` taken with their
transposes. -/
theorem sum_pairs_eq (f : Fin n × Fin n → ℝ) :
    ∑ p, f p = ∑ i, f (i, i) + ∑ q : UpIdx n, (f q.1 + f (q.1.2, q.1.1)) := by
  have h1 : ∑ p, f p = ∑ p with p.1 = p.2, f p + ∑ p with ¬p.1 = p.2, f p :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : ∑ p : Fin n × Fin n with ¬p.1 = p.2, f p
      = ∑ p : Fin n × Fin n with p.1 < p.2, f p + ∑ p : Fin n × Fin n with p.2 < p.1, f p := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun p : Fin n × Fin n =>
      ¬p.1 = p.2) (fun p => p.1 < p.2), Finset.filter_filter, Finset.filter_filter]
    congr 1
    · refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
      exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
    · refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨h1, h2⟩
        exact lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1)
      · intro h
        exact ⟨h.ne', not_lt.2 h.le⟩
  have h3 : ∑ p : Fin n × Fin n with p.1 = p.2, f p = ∑ i, f (i, i) := by
    refine Finset.sum_bij' (fun p _ => p.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_univ _
    · intro i _
      simp
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_filter] at hp
      exact Prod.ext rfl hp.2
    · intro i _
      rfl
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_filter] at hp
      have : a = b := hp.2
      subst this
      rfl
  have h4 : ∑ p : Fin n × Fin n with p.1 < p.2, f p = ∑ q : UpIdx n, f q.1 :=
    Finset.sum_subtype _ (fun p => by simp) f
  have h5 : ∑ p : Fin n × Fin n with p.2 < p.1, f p = ∑ q : UpIdx n, f (q.1.2, q.1.1) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
      (fun p => by simp) (fun p => f (p.2, p.1))]
    refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_ <;>
      simp
  rw [h1, h2, h3, h4, h5, Finset.sum_add_distrib]

/-- The coordinates of a point of `Gin n` that the Hermitian matrix depends on. A coisometry. -/
def triMap (n : ℕ) : Gin n →L[ℝ] Tri n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => toLp 2 (toLp 2 fun i => (x (i, i)).re,
        toLp 2 fun q : UpIdx n => (invSqrt2 : ℂ) * (x q.1 + conj (x (q.1.2, q.1.1))))
      map_add' := fun x y => by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · ext i
          simp
        · ext q
          simp
          ring
      map_smul' := fun r x => by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · ext i
          show ((r : ℂ) * x (i, i)).re = r * (x (i, i)).re
          simp
        · ext q
          show (invSqrt2 : ℂ) * ((r : ℂ) * x q.1 + conj ((r : ℂ) * x (q.1.2, q.1.1)))
            = (r : ℂ) * ((invSqrt2 : ℂ) * (x q.1 + conj (x (q.1.2, q.1.1))))
          simp
          ring }

theorem triMap_fst (x : Gin n) (i : Fin n) : (ofLp (triMap n x)).1 i = (x (i, i)).re := rfl

theorem triMap_snd (x : Gin n) (q : UpIdx n) :
    (ofLp (triMap n x)).2 q = (invSqrt2 : ℂ) * (x q.1 + conj (x (q.1.2, q.1.1))) := rfl

/-- The entry `(i, j)` of the point of `Gin n` built from the coordinates `y`. -/
def triEntry (y : Tri n) (p : Fin n × Fin n) : ℂ :=
  if p.1 = p.2 then ((ofLp y).1 p.1 : ℂ)
  else if h : p.1 < p.2 then (invSqrt2 : ℂ) * (ofLp y).2 ⟨p, h⟩
  else if h' : p.2 < p.1 then (invSqrt2 : ℂ) * conj ((ofLp y).2 ⟨(p.2, p.1), h'⟩) else 0

theorem triEntry_diag (y : Tri n) (i : Fin n) : triEntry y (i, i) = ((ofLp y).1 i : ℂ) := by
  simp [triEntry]

theorem triEntry_up (y : Tri n) (q : UpIdx n) :
    triEntry y q.1 = (invSqrt2 : ℂ) * (ofLp y).2 q := by
  have h : q.1.1 < q.1.2 := q.2
  simp [triEntry, h.ne, h]

theorem triEntry_low (y : Tri n) (q : UpIdx n) :
    triEntry y (q.1.2, q.1.1) = (invSqrt2 : ℂ) * conj ((ofLp y).2 q) := by
  have h : q.1.1 < q.1.2 := q.2
  simp [triEntry, h.ne', not_lt.2 h.le, h]

theorem triEntry_add (y y' : Tri n) (p : Fin n × Fin n) :
    triEntry (y + y') p = triEntry y p + triEntry y' p := by
  unfold triEntry
  split_ifs <;> simp [mul_add]

theorem triEntry_smul (r : ℝ) (y : Tri n) (p : Fin n × Fin n) :
    triEntry (r • y) p = (r : ℂ) * triEntry y p := by
  unfold triEntry
  split_ifs
  · simp
  · simp
    ring
  · simp
    ring
  · simp

/-- A right inverse of `triMap`. -/
def triEmb (n : ℕ) : Tri n →L[ℝ] Gin n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => toLp 2 (triEntry y)
      map_add' := fun y y' => by
        ext p
        exact triEntry_add y y' p
      map_smul' := fun r y => by
        ext p
        show triEntry (r • y) p = (r : ℂ) * triEntry y p
        exact triEntry_smul r y p }

theorem triEmb_apply (y : Tri n) (p : Fin n × Fin n) : triEmb n y p = triEntry y p := rfl

theorem norm_sq_tri (y : Tri n) :
    ‖y‖ ^ 2 = ∑ i, (ofLp y).1 i ^ 2 + ∑ q : UpIdx n, ‖(ofLp y).2 q‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp

theorem triMap_triEmb (y : Tri n) : triMap n (triEmb n y) = y := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · ext i
    rw [triMap_fst, triEmb_apply, triEntry_diag, Complex.ofReal_re]
  · ext q
    rw [triMap_snd, triEmb_apply, triEmb_apply, triEntry_up, triEntry_low, map_mul,
      Complex.conj_conj, Complex.conj_ofReal]
    linear_combination (2 * (ofLp y).2 q) * invSqrt2_mul_self_complex

theorem norm_triMap_le (x : Gin n) : ‖triMap n x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_tri, EuclideanSpace.norm_sq_eq, sum_pairs_eq]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun q _ => ?_)
  · rw [triMap_fst, ← sq_abs, ← sq_abs ‖x (i, i)‖, abs_norm]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · rw [triMap_snd, norm_invSqrt2_mul_sq]
    exact norm_add_conj_sq_le _ _

theorem norm_triEmb (y : Tri n) : ‖triEmb n y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_tri, EuclideanSpace.norm_sq_eq, sum_pairs_eq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [triEmb_apply, triEntry_diag, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [triEmb_apply, triEmb_apply, triEntry_up, triEntry_low, norm_invSqrt2_mul_sq,
      norm_invSqrt2_mul_sq, RCLike.norm_conj]
    ring

/-- The triangular coordinates of a standard Gaussian point of `Gin n` are a standard Gaussian
vector. -/
theorem stdGaussian_map_triMap (n : ℕ) : (stdGaussian (Gin n)).map (triMap n) = stdGaussian (Tri n) :=
  stdGaussian_map_of_rightInverse (triMap n) (triEmb n) triMap_triEmb norm_triMap_le
    fun y => (norm_triEmb y).le

/-- The paper's matrix: diagonal entries `√v d_i`, entries `√(v/2) z_ij` above the diagonal, and
their conjugates below. -/
def triMat (v : ℝ) (y : Tri n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = j then ((Real.sqrt v * (ofLp y).1 i : ℝ) : ℂ)
    else if h : i < j then ((Real.sqrt v * invSqrt2 : ℝ) : ℂ) * (ofLp y).2 ⟨(i, j), h⟩
    else if h' : j < i then ((Real.sqrt v * invSqrt2 : ℝ) : ℂ) * conj ((ofLp y).2 ⟨(j, i), h'⟩)
    else 0

theorem measurable_triMat (v : ℝ) : Measurable (triMat (n := n) v) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  show Measurable fun y : Tri n => triMat v y i j
  unfold triMat
  simp only [Matrix.of_apply]
  split_ifs <;> fun_prop

theorem hermOf_eq_triMat (v : ℝ) (x : Gin n) : hermOf v x = triMat v (triMap n x) := by
  ext i j
  rw [hermOf_apply]
  unfold triMat
  simp only [Matrix.of_apply]
  split_ifs with h1 h2 h3
  · subst h1
    rw [triMap_fst]
    apply Complex.ext <;> simp
    ring
  · rw [triMap_snd]
    push_cast
    linear_combination (-(Real.sqrt v : ℂ) * (x (i, j) + conj (x (j, i))))
      * invSqrt2_mul_self_complex
  · rw [triMap_snd]
    simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    linear_combination (-(Real.sqrt v : ℂ) * (x (i, j) + conj (x (j, i))))
      * invSqrt2_mul_self_complex
  · exact absurd (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1)) h3

/-- The law `gaussHerm n v` is the paper's: the Hermitian matrix with diagonal entries `√v d_i`
and entries `√(v/2) z_ij` above the diagonal, where `(d, z)` is a standard Gaussian vector of
`ℝ^n × ℂ^(pairs i < j)`. -/
theorem gaussHerm_eq_map_triMat (n : ℕ) (v : ℝ) :
    gaussHerm n v = (stdGaussian (Tri n)).map (triMat v) := by
  rw [← stdGaussian_map_triMap, Measure.map_map (measurable_triMat v)
    (triMap n).continuous.measurable]
  have : triMat v ∘ triMap n = hermOf v := by
    funext x
    exact (hermOf_eq_triMat v x).symm
  rw [this]
  rfl

/-- The same with the diagonal and the entries above it drawn independently: the law is the image
of the product of the standard Gaussian measures of `ℝ^n` and of `ℂ^(pairs i < j)`. -/
theorem gaussHerm_eq_map_prod (n : ℕ) (v : ℝ) :
    gaussHerm n v = ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℂ (UpIdx n)))).map (fun p => triMat v (toLp 2 p)) := by
  rw [gaussHerm_eq_map_triMat, ← stdGaussian_prod, Measure.map_map (measurable_triMat v)
    (by fun_prop)]
  rfl

end

end GaussHerm
