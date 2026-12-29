import Theory.ProofComplexity.GaussHermModel
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.Pointwise

/-!
# The top eigenvalue and its second difference

Part of an independent formalization of an exponential lower bound for AC0[p]-Frege on Tseitin
formulas. The proof strategy is inspired by M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
Tseitin Formulas", arXiv:2612.22450 (v1, 14 Dec 2026); this file is the deterministic half of the
"second differences" step of Appendix B of that paper (the bound on the expected resolvent sum).
The Lean development here was written from the paper and the published literature. It does not
use, and is not derived from, the Lean code that accompanies the paper.

The paper differentiates the top eigenvalue twice and says that the lack of integrability is
handled by second differences. We never differentiate. The top eigenvalue `topEig M` is the
supremum of the Rayleigh form over unit vectors, and for a real diagonal matrix `D` with top entry
`d i0` and a Hermitian `K` the test vectors `e ± t u`, with
`u i = K i i0 / (d i0 - d i)` on the indices with `d i < d i0`, give the exact inequality

  `2 t² S ≤ (topEig (D + tK) + topEig (D - tK) - 2 d i0) (1 + t² N)`

(`topEig_second_diff_diag`), where `S = Σ |K i i0|² / (d i0 - d i)` and
`N = Σ |K i i0|² / (d i0 - d i)²`. There is no error term: the first-order terms and the cubic
terms cancel between `+t` and `-t`, and both test vectors have squared norm `1 + t² N`.
The indices with `d i = d i0` are left out of the sums, so no simplicity of the top eigenvalue is
assumed.

LOG: R4 independent AC0[p]-Frege proof, component C6 (spectral gap), step 4, session 2
-/

namespace GaussHerm

open Matrix
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ}

/-! ## The Rayleigh form -/

/-- The real part of `aᴴ M b`. -/
def bil (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n → ℂ) : ℝ := (star a ⬝ᵥ M *ᵥ b).re

/-- The squared Euclidean norm of a vector. -/
def nsq (a : Fin n → ℂ) : ℝ := ∑ i, ‖a i‖ ^ 2

variable (M N : Matrix (Fin n) (Fin n) ℂ) (a a' b b' : Fin n → ℂ)

theorem bil_add_left : bil M (a + a') b = bil M a b + bil M a' b := by
  simp [bil, add_dotProduct]

theorem bil_add_right : bil M a (b + b') = bil M a b + bil M a b' := by
  simp [bil, mulVec_add, dotProduct_add]

theorem bil_smul_left (t : ℝ) : bil M ((t : ℂ) • a) b = t * bil M a b := by
  simp only [bil, star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal]
  rw [smul_eq_mul, Complex.re_ofReal_mul]

theorem bil_smul_right (t : ℝ) : bil M a ((t : ℂ) • b) = t * bil M a b := by
  simp only [bil, mulVec_smul, dotProduct_smul]
  rw [smul_eq_mul, Complex.re_ofReal_mul]

theorem bil_add_mat : bil (M + N) a b = bil M a b + bil N a b := by
  simp [bil, add_mulVec, dotProduct_add]

theorem bil_smul_mat (t : ℝ) : bil ((t : ℂ) • M) a b = t * bil M a b := by
  simp only [bil, smul_mulVec, dotProduct_smul]
  rw [smul_eq_mul, Complex.re_ofReal_mul]

theorem bil_zero_mat : bil (0 : Matrix (Fin n) (Fin n) ℂ) a b = 0 := by
  simp [bil]

theorem bil_one : bil 1 a a = nsq a := by
  simp only [bil, one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum, nsq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem nsq_nonneg : 0 ≤ nsq a := Finset.sum_nonneg fun _ _ => by positivity

/-- The expansion of the Rayleigh form of `M + tK` at `e + tu`. -/
theorem bil_expand (K : Matrix (Fin n) (Fin n) ℂ) (e u : Fin n → ℂ) (t : ℝ) :
    bil (M + (t : ℂ) • K) (e + (t : ℂ) • u) (e + (t : ℂ) • u)
      = bil M e e + t * (bil M e u + bil M u e) + t ^ 2 * bil M u u + t * bil K e e
        + t ^ 2 * (bil K e u + bil K u e) + t ^ 3 * bil K u u := by
  simp only [bil_add_mat, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
    bil_smul_mat]
  ring

/-- The sum of the Rayleigh forms of `M ± tK` at `e ± tu`: the odd terms cancel. -/
theorem bil_second_diff (K : Matrix (Fin n) (Fin n) ℂ) (e u : Fin n → ℂ) (t : ℝ) :
    bil (M + (t : ℂ) • K) (e + (t : ℂ) • u) (e + (t : ℂ) • u)
        + bil (M - (t : ℂ) • K) (e - (t : ℂ) • u) (e - (t : ℂ) • u)
      = 2 * bil M e e + 2 * t ^ 2 * bil M u u + 2 * t ^ 2 * (bil K e u + bil K u e) := by
  have h := bil_expand M K e u (-t)
  have e1 : (((-t : ℝ) : ℂ)) = -(t : ℂ) := by push_cast; rfl
  rw [e1, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  rw [bil_expand, h]
  ring

theorem nsq_add_smul (e u : Fin n → ℂ) (t : ℝ) :
    nsq (e + (t : ℂ) • u) = nsq e + t * (bil 1 e u + bil 1 u e) + t ^ 2 * nsq u := by
  have h := bil_expand 1 0 e u t
  simp only [smul_zero, add_zero, bil_zero_mat, mul_zero, bil_one] at h
  exact h

theorem nsq_sub_smul (e u : Fin n → ℂ) (t : ℝ) :
    nsq (e - (t : ℂ) • u) = nsq e - t * (bil 1 e u + bil 1 u e) + t ^ 2 * nsq u := by
  have h := nsq_add_smul e u (-t)
  have e1 : (((-t : ℝ) : ℂ)) = -(t : ℂ) := by push_cast; rfl
  rw [e1, neg_smul, ← sub_eq_add_neg] at h
  rw [h]
  ring

/-- A change of variables by a matrix. -/
theorem bil_mulVec (U : Matrix (Fin n) (Fin n) ℂ) :
    bil M (star U *ᵥ a) (star U *ᵥ b) = bil (U * M * star U) a b := by
  simp only [bil, star_mulVec, star_star, ← Matrix.star_eq_conjTranspose, mulVec_mulVec,
    dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]

theorem nsq_mulVec {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * star U = 1) :
    nsq (star U *ᵥ a) = nsq a := by
  rw [← bil_one, bil_mulVec, Matrix.mul_one, hU, bil_one]

/-- A crude bound on the Rayleigh form at a unit vector. -/
theorem abs_bil_le {w : Fin n → ℂ} (hw : nsq w = 1) : |bil M w w| ≤ ∑ i, ∑ j, ‖M i j‖ := by
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := by
    intro i
    have h1 : ‖w i‖ ^ 2 ≤ nsq w :=
      Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    rw [hw] at h1
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
  calc |bil M w w| ≤ ‖star w ⬝ᵥ M *ᵥ w‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖star w i * (M *ᵥ w) i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖M i j‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Pi.star_apply, norm_star]
      calc ‖w i‖ * ‖(M *ᵥ w) i‖ ≤ 1 * ∑ j, ‖M i j * w j‖ :=
            mul_le_mul (hw1 i) (show ‖∑ j, M i j * w j‖ ≤ _ from norm_sum_le _ _) (norm_nonneg _)
              zero_le_one
        _ ≤ ∑ j, ‖M i j‖ := by
          rw [one_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hw1 j)

/-! ## The top eigenvalue as a supremum -/

/-- The supremum of the Rayleigh form over unit vectors. For a Hermitian matrix this is its
largest eigenvalue (`topEig_diagonal`, `topEig_conj`). -/
def topEig (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ⨆ w : {w : Fin n → ℂ // nsq w = 1}, bil M w.1 w.1

theorem bddAbove_bil :
    BddAbove (Set.range fun w : {w : Fin n → ℂ // nsq w = 1} => bil M w.1 w.1) :=
  ⟨∑ i, ∑ j, ‖M i j‖, by
    rintro _ ⟨w, rfl⟩
    exact (le_abs_self _).trans (abs_bil_le M w.2)⟩

theorem bil_le_topEig {w : Fin n → ℂ} (hw : nsq w = 1) : bil M w w ≤ topEig M :=
  le_ciSup (bddAbove_bil M) (⟨w, hw⟩ : {w : Fin n → ℂ // nsq w = 1})

instance instNonemptyUnit [NeZero n] : Nonempty {w : Fin n → ℂ // nsq w = 1} :=
  ⟨⟨Pi.single 0 1, by
    simp only [nsq]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp⟩⟩

theorem topEig_le [NeZero n] {c : ℝ} (h : ∀ w : Fin n → ℂ, nsq w = 1 → bil M w w ≤ c) :
    topEig M ≤ c :=
  ciSup_le fun w => h w.1 w.2

/-- The Rayleigh bound for every vector. -/
theorem bil_le_topEig_mul (w : Fin n → ℂ) : bil M w w ≤ topEig M * nsq w := by
  by_cases h0 : nsq w = 0
  · have hw : w = 0 := by
      funext i
      have h1 : ‖w i‖ ^ 2 ≤ nsq w :=
        Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ i)
      rw [h0] at h1
      have : ‖w i‖ ^ 2 = 0 := le_antisymm h1 (by positivity)
      simpa using this
    rw [h0, hw]
    simp [bil]
  · have hpos : 0 < nsq w := lt_of_le_of_ne (nsq_nonneg w) (Ne.symm h0)
    set c : ℝ := (Real.sqrt (nsq w))⁻¹ with hc
    have hc2 : c * c * nsq w = 1 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt hpos.le]
      exact inv_mul_cancel₀ h0
    have hunit : nsq ((c : ℂ) • w) = 1 := by
      rw [← bil_one, bil_smul_left, bil_smul_right, bil_one, ← mul_assoc]
      exact hc2
    have h := bil_le_topEig M hunit
    rw [bil_smul_left, bil_smul_right, ← mul_assoc] at h
    have h2 : c * c * bil M w w * nsq w ≤ topEig M * nsq w :=
      mul_le_mul_of_nonneg_right h hpos.le
    calc bil M w w = c * c * nsq w * bil M w w := by rw [hc2, one_mul]
      _ = c * c * bil M w w * nsq w := by ring
      _ ≤ topEig M * nsq w := h2

theorem topEig_smul [NeZero n] {r : ℝ} (hr : 0 ≤ r) : topEig ((r : ℂ) • M) = r * topEig M := by
  unfold topEig
  rw [Real.mul_iSup_of_nonneg hr]
  simp only [bil_smul_mat]

/-- Conjugation by a unitary matrix does not change `topEig`. -/
theorem topEig_conj_le [NeZero n] {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * star U = 1) :
    topEig (U * M * star U) ≤ topEig M := by
  refine topEig_le _ fun w hw => ?_
  rw [← bil_mulVec]
  exact bil_le_topEig M (by rw [nsq_mulVec w hU, hw])

theorem topEig_conj [NeZero n] (U : Matrix.unitaryGroup (Fin n) ℂ) :
    topEig (U.1 * M * star U.1) = topEig M := by
  have h1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  have h2 : star U.1 * U.1 = 1 := Matrix.UnitaryGroup.star_mul_self U
  refine le_antisymm (topEig_conj_le M h1) ?_
  have h := topEig_conj_le (U.1 * M * star U.1) (U := star U.1) (by rw [star_star, h2])
  have e : star U.1 * (U.1 * M * star U.1) * star (star U.1) = M := by
    rw [star_star]
    calc star U.1 * (U.1 * M * star U.1) * U.1
        = (star U.1 * U.1) * M * (star U.1 * U.1) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  rwa [e] at h

/-! ## Real diagonal matrices -/

/-- The real diagonal matrix with entries `d`. -/
def rdiag (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (d i : ℂ)

theorem bil_rdiag (d : Fin n → ℝ) (w : Fin n → ℂ) :
    bil (rdiag d) w w = ∑ i, d i * ‖w i‖ ^ 2 := by
  simp only [bil, rdiag, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : star (w i) * ((d i : ℂ) * w i) = ((d i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [this, Complex.ofReal_re]

theorem nsq_single (i0 : Fin n) : nsq (Pi.single i0 (1 : ℂ)) = 1 := by
  simp only [nsq]
  rw [Finset.sum_eq_single i0]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- The top eigenvalue of a real diagonal matrix is its largest entry. -/
theorem topEig_rdiag [NeZero n] (d : Fin n → ℝ) {i0 : Fin n} (hmax : ∀ i, d i ≤ d i0) :
    topEig (rdiag d) = d i0 := by
  refine le_antisymm (topEig_le _ fun w hw => ?_) ?_
  · rw [bil_rdiag]
    calc ∑ i, d i * ‖w i‖ ^ 2 ≤ ∑ i, d i0 * ‖w i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (by positivity)
      _ = d i0 := by
          rw [← Finset.mul_sum]
          show d i0 * nsq w = d i0
          rw [hw, mul_one]
  · have h := bil_le_topEig (rdiag d) (nsq_single i0)
    rw [bil_rdiag, Finset.sum_eq_single i0] at h
    · simpa using h
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp

/-! ## The second difference at a diagonal matrix -/

/-- The first-order correction of the top eigenvector: `u i = K i i0 / (d i0 - d i)` on the
indices below the top, zero elsewhere. -/
def corrVec (d : Fin n → ℝ) (i0 : Fin n) (K : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℂ :=
  fun i => if d i < d i0 then K i i0 / ((d i0 - d i : ℝ) : ℂ) else 0

/-- `S = Σ |K i i0|² / (d i0 - d i)` over the indices below the top. -/
def resS (d : Fin n → ℝ) (i0 : Fin n) (K : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, if d i < d i0 then ‖K i i0‖ ^ 2 / (d i0 - d i) else 0

/-- `N = Σ |K i i0|² / (d i0 - d i)²` over the indices below the top. -/
def resN (d : Fin n → ℝ) (i0 : Fin n) (K : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, if d i < d i0 then ‖K i i0‖ ^ 2 / (d i0 - d i) ^ 2 else 0

variable (d : Fin n → ℝ) (i0 : Fin n) (K : Matrix (Fin n) (Fin n) ℂ)

theorem resS_nonneg : 0 ≤ resS d i0 K := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs with h
  · have : 0 < d i0 - d i := sub_pos.2 h
    positivity
  · exact le_rfl

theorem resN_nonneg : 0 ≤ resN d i0 K := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs with h
  · positivity
  · exact le_rfl

theorem norm_sq_corrVec (i : Fin n) :
    ‖corrVec d i0 K i‖ ^ 2 = if d i < d i0 then ‖K i i0‖ ^ 2 / (d i0 - d i) ^ 2 else 0 := by
  unfold corrVec
  split_ifs with h
  · have hp : 0 < d i0 - d i := sub_pos.2 h
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_pow]
  · simp

theorem nsq_corrVec : nsq (corrVec d i0 K) = resN d i0 K := by
  simp only [nsq, resN, norm_sq_corrVec]

theorem corrVec_self : corrVec d i0 K i0 = 0 := by
  simp [corrVec]

theorem bil_rdiag_corrVec :
    bil (rdiag d) (corrVec d i0 K) (corrVec d i0 K) = d i0 * resN d i0 K - resS d i0 K := by
  rw [bil_rdiag, resN, resS, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_corrVec]
  split_ifs with h
  · have hp : d i0 - d i ≠ 0 := (sub_pos.2 h).ne'
    field_simp
    ring
  · simp

theorem conj_corrVec_mul (i : Fin n) :
    (conj (corrVec d i0 K i) * K i i0).re
      = if d i < d i0 then ‖K i i0‖ ^ 2 / (d i0 - d i) else 0 := by
  unfold corrVec
  split_ifs with h
  · have hp : d i0 - d i ≠ 0 := (sub_pos.2 h).ne'
    have : conj (K i i0 / ((d i0 - d i : ℝ) : ℂ)) * K i i0
        = ((‖K i i0‖ ^ 2 / (d i0 - d i) : ℝ) : ℂ) := by
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
      push_cast
      rfl
    rw [this, Complex.ofReal_re]
  · simp

theorem bil_corrVec_single :
    bil K (corrVec d i0 K) (Pi.single i0 1) = resS d i0 K := by
  simp only [bil, mulVec_single_one, dotProduct, Pi.star_apply, Complex.re_sum, resS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def]
  exact conj_corrVec_mul d i0 K i

theorem bil_single_corrVec (hK : K.IsHermitian) :
    bil K (Pi.single i0 1) (corrVec d i0 K) = resS d i0 K := by
  have h1 : star (Pi.single i0 (1 : ℂ)) ⬝ᵥ K *ᵥ corrVec d i0 K = (K *ᵥ corrVec d i0 K) i0 := by
    rw [← Pi.single_star, star_one, single_one_dotProduct]
  unfold bil
  rw [h1]
  simp only [mulVec, dotProduct, Complex.re_sum, resS]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : K i0 i = conj (K i i0) := by
    rw [← hK.apply i0 i]
    rfl
  rw [← conj_corrVec_mul d i0 K i, h2, ← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]

theorem bil_one_single_corrVec : bil 1 (Pi.single i0 1) (corrVec d i0 K) = 0 := by
  have h1 : star (Pi.single i0 (1 : ℂ)) ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ corrVec d i0 K
      = corrVec d i0 K i0 := by
    rw [one_mulVec, ← Pi.single_star, star_one, single_one_dotProduct]
  unfold bil
  rw [h1, corrVec_self]
  simp

theorem bil_one_corrVec_single : bil 1 (corrVec d i0 K) (Pi.single i0 1) = 0 := by
  unfold bil
  rw [one_mulVec, dotProduct_single_one, Pi.star_apply, corrVec_self]
  simp

/-- The second-difference inequality at a real diagonal matrix, with no error term. -/
theorem topEig_second_diff_diag (hK : K.IsHermitian) (t : ℝ) :
    2 * t ^ 2 * resS d i0 K
      ≤ (topEig (rdiag d + (t : ℂ) • K) + topEig (rdiag d - (t : ℂ) • K) - 2 * d i0)
        * (1 + t ^ 2 * resN d i0 K) := by
  set e : Fin n → ℂ := Pi.single i0 1 with he
  set u : Fin n → ℂ := corrVec d i0 K with hu
  have hn1 : nsq (e + (t : ℂ) • u) = 1 + t ^ 2 * resN d i0 K := by
    rw [nsq_add_smul, he, hu, nsq_single, bil_one_single_corrVec, bil_one_corrVec_single,
      nsq_corrVec]
    ring
  have hn2 : nsq (e - (t : ℂ) • u) = 1 + t ^ 2 * resN d i0 K := by
    rw [nsq_sub_smul, he, hu, nsq_single, bil_one_single_corrVec, bil_one_corrVec_single,
      nsq_corrVec]
    ring
  have h1 := bil_le_topEig_mul (rdiag d + (t : ℂ) • K) (e + (t : ℂ) • u)
  have h2 := bil_le_topEig_mul (rdiag d - (t : ℂ) • K) (e - (t : ℂ) • u)
  rw [hn1] at h1
  rw [hn2] at h2
  have h3 := bil_second_diff (rdiag d) K e u t
  have hee : bil (rdiag d) e e = d i0 := by
    rw [bil_rdiag, Finset.sum_eq_single i0]
    · simp [he]
    · intro i _ hi
      simp [he, Pi.single_eq_of_ne hi]
    · simp
  rw [hee, hu, bil_rdiag_corrVec, he, bil_single_corrVec d i0 K hK, bil_corrVec_single] at h3
  rw [← he, ← hu] at h3
  nlinarith [h1, h2, h3]

/-! ## The second difference at a diagonal matrix with a repeated top entry -/

theorem bil_single_single (i : Fin n) :
    bil K (Pi.single i 1) (Pi.single i 1) = (K i i).re := by
  unfold bil
  rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct]
  rfl

/-- If the entry `d i0` is repeated at `i1`, the second difference is at least linear in `t`:
this is how a double top eigenvalue shows up. -/
theorem topEig_second_diff_degenerate {i1 : Fin n} (h : d i1 = d i0) (t : ℝ) :
    t * |(K i0 i0).re - (K i1 i1).re|
      ≤ topEig (rdiag d + (t : ℂ) • K) + topEig (rdiag d - (t : ℂ) • K) - 2 * d i0 := by
  have hb : ∀ (i : Fin n) (s : ℝ), d i + s * (K i i).re ≤ topEig (rdiag d + (s : ℂ) • K) := by
    intro i s
    have h1 := bil_le_topEig (rdiag d + (s : ℂ) • K) (nsq_single i)
    rw [bil_add_mat, bil_smul_mat, bil_single_single, bil_single_single] at h1
    simpa [rdiag] using h1
  have hm : ∀ i : Fin n, d i - t * (K i i).re ≤ topEig (rdiag d - (t : ℂ) • K) := by
    intro i
    have h1 := hb i (-t)
    have e1 : (((-t : ℝ) : ℂ)) = -(t : ℂ) := by push_cast; rfl
    rw [e1, neg_smul, ← sub_eq_add_neg] at h1
    linarith
  rcases abs_cases ((K i0 i0).re - (K i1 i1).re) with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]
    nlinarith [hb i0 t, hm i1]
  · rw [h1]
    nlinarith [hb i1 t, hm i0]

end

end GaussHerm
