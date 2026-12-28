import Theory.ProofComplexity.ConnerydParams
import Theory.ProofComplexity.ConnerydCriterion

/-!
# Conneryd's depth-2 lower bound (arXiv 2610.40397, Corollary 1.2, deterministic form)

`depth2_core`: if a CNF `Φ` on the variables `V` (`|V| = n`) of width `≤ k` has no polynomial
calculus refutation over `F_p` of degree `≤ n/2 - 4m`, `m = n / ⌊√k⌋`, then every refutation in
`FRefutes p 1` (depth 2 in the literature's count) over `V` has
`fSize L + |L| ≥ exp(c_p √k ln n)`, `c_p = 1 / (4000 (p-1))`, provided `k ≥ 192²` and `n` satisfies
three explicit polylogarithmic inequalities (`Big`).

`conneryd_depth2`: for every prime `p` there is `n₀` such that the bound holds for all `n ≥ n₀` and
`192² ≤ k ≤ 2 ln n`, given the degree hypothesis.  `conneryd_depth2_crit`: the same with the
degree hypothesis replaced by Conneryd's expansion conditions (Theorem 3.1) with `s = m`,
`D = n/2 - 4m` (`Conneryd.Crit`).

LOG: R4 Conneryd depth-2 session, main theorem
-/

open SATurday.ProofComplexity MvPolynomial

namespace SATurday.ProofComplexity.ConnerydSim

noncomputable section
open Classical Pang

/-- `exp(-2x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_neg_two_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-2 * x) ≤ 1 - x := by
  have hy : 0 < 1 - x := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hy
  have h2 : -2 * x ≤ 1 - (1 - x)⁻¹ := by
    have : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_eq_one_div, div_le_iff₀ hy]; nlinarith
    linarith
  calc Real.exp (-2 * x) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.2 (h2.trans hl)
    _ = 1 - x := Real.exp_log hy

/-- The constant `c_p`. -/
def cP' (p : ℕ) : ℝ := 1 / (4000 * ((p : ℝ) - 1))

/-- The upper bound `d̄` for the layer-1 degree. -/
def dbar (p : ℕ) (s L0 : ℝ) : ℝ := s * L0 / 400 + 11 * ((p : ℝ) - 1)

/-- `λ = c_p s L0 + 1`. -/
def lamv (p : ℕ) (s L0 : ℝ) : ℝ := cP' p * s * L0 + 1

/-- The explicit largeness conditions on `n` (with `s = √k`, `L0 = ln n`). -/
structure Big (p n : ℕ) (s L0 : ℝ) : Prop where
  h0 : 4 * s + 4 ≤ n
  h1 : 4 * dbar p s L0 + 2 ≤ (n : ℝ) / 4
  h2 : 2 * dbar p s L0 * (4 * dbar p s L0 + 2) ≤ n
  h3 : 2 * ((p : ℝ) - 1) * dbar p s L0 *
      (lamv p s L0 * s * Real.exp (6 / 25 * L0) * Real.exp (6 * ((p : ℝ) - 1) + 1) / 3 + 1) +
      4 * dbar p s L0 + s ^ 2 + 2 ≤ 2 * n / s

set_option maxHeartbeats 2000000 in
theorem depth2_core {p : ℕ} [Fact p.Prime] {Φ : CNF} {V : Finset ℕ} {L : List Seq} {n k : ℕ}
    (hn : V.card = n) (hk : 36864 ≤ k) (hL : FRefutes p 1 Φ L) (hV : ∀ S ∈ L, FDeg.VarS V S)
    (hw : ∀ C ∈ Φ, C.card ≤ k)
    (hdeg : (1 : PP p) ∉ CD (cnfAx Φ) (n / 2 - 4 * (n / Nat.sqrt k)))
    (hB : Big p n (Real.sqrt k) (Real.log n)) :
    Real.exp (cP' p * Real.sqrt k * Real.log n) ≤ (fSize L : ℝ) + L.length := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set s := Real.sqrt k with hs
  set L0 := Real.log n with hL0
  set P : ℝ := (p : ℝ) - 1 with hP
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hP1 : 1 ≤ P := by rw [hP]; linarith
  have hPcast : ((p - 1 : ℕ) : ℝ) = P := by rw [hP, Nat.cast_sub (by omega)]; simp
  have hs192 : 192 ≤ s := by
    have h0 : Real.sqrt (36864 : ℝ) = 192 := by
      rw [show (36864 : ℝ) = 192 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs, ← h0]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hs0 : 0 < s := by linarith
  have hs2 : s ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg _)
  have hB0 := hB.h0
  have hB1 := hB.h1
  have hB2 := hB.h2
  have hB3 := hB.h3
  try rw [← hP] at hB3
  have hnR : (4 : ℝ) * s + 4 ≤ n := hB0
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hL0n : 0 ≤ L0 := Real.log_nonneg hn1
  -- r = ⌊√k⌋ and m = n / r
  set r := Nat.sqrt k with hr
  have hrs : (r : ℝ) ≤ s := by
    have h1 : ((r : ℝ)) ^ 2 ≤ k := by exact_mod_cast Nat.sqrt_le' k
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
  have hsr : s < r + 1 := by
    have h1 : (k : ℝ) < ((r : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' k
    have := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have hr0 : (0 : ℝ) < r := by linarith
  set m := n / r with hm
  have hmr : (m : ℝ) * r ≤ n := by exact_mod_cast Nat.div_mul_le_self n r
  have hmr2 : (n : ℝ) < ((m : ℝ) + 1) * r := by
    have h1 := Nat.div_add_mod n r
    have h2 := Nat.mod_lt n (show 0 < r by exact_mod_cast hr0)
    have : n < (m + 1) * r := by rw [hm]; nlinarith
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  -- s m ≤ 2 n and n < s m + s
  have hsm1 : s * m ≤ 2 * n := by nlinarith
  have hsm2 : (n : ℝ) < s * m + s := by nlinarith
  -- D and K
  set h2n := n / 2 with hh2n
  have hh2 : (n : ℝ) - 1 ≤ 2 * (h2n : ℝ) ∧ 2 * (h2n : ℝ) ≤ n := by
    have h1 := Nat.div_add_mod n 2
    have h2 := Nat.mod_lt n (show 0 < 2 by norm_num)
    constructor
    · have : n ≤ 2 * h2n + 1 := by omega
      have : (n : ℝ) ≤ 2 * h2n + 1 := by exact_mod_cast this
      linarith
    · have : 2 * h2n ≤ n := by omega
      exact_mod_cast this
  have h6m : 6 * m ≤ h2n := by
    have : (6 : ℝ) * m ≤ h2n := by nlinarith
    exact_mod_cast this
  set D := h2n - 4 * m with hD
  set K := D - 2 * m with hK
  have hKR : (K : ℝ) = h2n - 6 * m := by
    rw [hK, hD, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hDK : D = K + 2 * m := by omega
  have h2K : 2 * K ≤ n := by omega
  have hKlo : (n : ℝ) / 4 ≤ K := by rw [hKR]; nlinarith
  have hKhi : (K : ℝ) ≤ n / 2 := by rw [hKR]; linarith
  -- dbar
  have hdb0 : 0 ≤ dbar p s L0 := by unfold dbar; rw [← hP]; positivity
  have hdbn : dbar p s L0 ≤ n / 16 := by linarith
  -- λ and t1
  set lam := lamv p s L0 with hlam
  have hc : cP' p = 1 / (4000 * P) := by rw [cP', hP]
  have hlam1 : 1 ≤ lam := by
    rw [hlam, lamv, hc]
    have : 0 ≤ 1 / (4000 * P) * s * L0 := by positivity
    linarith
  set t1 := ⌈10 * lam⌉₊ with ht1
  have ht1lo : 10 * lam ≤ t1 := Nat.le_ceil _
  have ht1hi : (t1 : ℝ) < 10 * lam + 1 := Nat.ceil_lt_add_one (by linarith)
  set d := t1 * (p - 1) with hd
  have hdR : (d : ℝ) = t1 * P := by rw [hd]; push_cast; rw [hPcast]
  have hddb : (d : ℝ) ≤ dbar p s L0 := by
    rw [hdR]
    have e : dbar p s L0 = (10 * lam + 1) * P := by
      rw [dbar, hlam, lamv, hc, ← hP]; field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_right ht1hi.le (by linarith)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdK : d ≤ K := by
    have : (d : ℝ) ≤ K := by linarith
    exact_mod_cast this
  -- β₂
  set β2 : ℝ := ((n : ℝ) - 2 * K + 1) / ((n : ℝ) - K + 1) *
    (((K : ℝ) - d + 1) / ((n : ℝ) - K + d)) ^ d with hβ2
  set βlo : ℝ := 6 / s * Real.exp (-(6 / 25 * L0 + 6 * P + 1)) with hβlo
  have hβlo0 : 0 < βlo := by positivity
  have hF1 : 6 / s ≤ ((n : ℝ) - 2 * K + 1) / ((n : ℝ) - K + 1) := by
    rw [div_le_div_iff₀ hs0 (by linarith)]
    have : (n : ℝ) - 2 * K + 1 ≥ 12 * m + 1 := by rw [hKR]; linarith [hh2.2]
    nlinarith
  set xb : ℝ := 48 / s + (4 * dbar p s L0 + 2) / n with hxb
  have hxb0 : 0 ≤ xb := by positivity
  have hx1 : 48 / s ≤ 1 / 4 := by rw [div_le_iff₀ hs0]; linarith
  have hx2 : (4 * dbar p s L0 + 2) / n ≤ 1 / 4 := by rw [div_le_iff₀ hnpos]; linarith
  have hxb1 : xb ≤ 1 / 2 := by linarith
  have hq : 1 - xb ≤ ((K : ℝ) - d + 1) / ((n : ℝ) - K + d) := by
    have hden : (n : ℝ) / 2 ≤ (n : ℝ) - K + d := by linarith
    rw [le_div_iff₀ (by linarith)]
    have hnum : (n : ℝ) - 2 * K + 2 * d - 1 ≤ 12 * m + 2 * d := by rw [hKR]; linarith [hh2.1]
    have hxa : xb * ((n : ℝ) / 2) = 24 * n / s + 2 * dbar p s L0 + 1 := by
      rw [hxb]; field_simp; ring
    have hm12 : (12 : ℝ) * m ≤ 24 * n / s := by
      rw [le_div_iff₀ hs0]; nlinarith
    have : xb * ((n : ℝ) - K + d) ≥ xb * ((n : ℝ) / 2) := mul_le_mul_of_nonneg_left hden hxb0
    nlinarith
  have hqd : Real.exp (-(2 * xb * dbar p s L0)) ≤ (((K : ℝ) - d + 1) / ((n : ℝ) - K + d)) ^ d := by
    calc Real.exp (-(2 * xb * dbar p s L0)) ≤ Real.exp (-(2 * xb * d)) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp (-2 * xb) ^ d := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 - xb) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_le hxb0 hxb1) _
      _ ≤ _ := pow_le_pow_left₀ (by linarith) hq _
  have hexpo : 2 * xb * dbar p s L0 ≤ 6 / 25 * L0 + 6 * P + 1 := by
    have e1 : 2 * (48 / s) * dbar p s L0 = 6 / 25 * L0 + 1056 * P / s := by
      rw [dbar, ← hP]; field_simp; ring
    have e2 : 1056 * P / s ≤ 6 * P := by rw [div_le_iff₀ hs0]; nlinarith
    have e3 : 2 * ((4 * dbar p s L0 + 2) / n) * dbar p s L0 ≤ 1 := by
      rw [show 2 * ((4 * dbar p s L0 + 2) / n) * dbar p s L0 =
        2 * dbar p s L0 * (4 * dbar p s L0 + 2) / n by ring, div_le_iff₀ hnpos]; linarith
    have : 2 * xb * dbar p s L0 = 2 * (48 / s) * dbar p s L0 +
        2 * ((4 * dbar p s L0 + 2) / n) * dbar p s L0 := by rw [hxb]; ring
    linarith
  have hβ2lo : βlo ≤ β2 := by
    rw [hβlo, hβ2]
    refine mul_le_mul hF1 ((Real.exp_le_exp.2 (by linarith)).trans hqd) (Real.exp_pos _).le
      ((div_nonneg (by norm_num) hs0.le).trans hF1)
  have hβ2pos : 0 < β2 := lt_of_lt_of_le hβlo0 hβ2lo
  set t2 := ⌈2 * lam / β2⌉₊ with ht2
  have ht2lo : 2 * lam / β2 ≤ t2 := Nat.le_ceil _
  have ht2hi : (t2 : ℝ) < 2 * lam / β2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht2b : (t2 : ℝ) ≤ lam * s * Real.exp (6 / 25 * L0) * Real.exp (6 * P + 1) / 3 + 1 := by
    have : 2 * lam / β2 ≤ 2 * lam / βlo := div_le_div_of_nonneg_left (by linarith) hβlo0 hβ2lo
    have e : 2 * lam / βlo = lam * s * Real.exp (6 / 25 * L0) * Real.exp (6 * P + 1) / 3 := by
      rw [hβlo, show -(6 / 25 * L0 + 6 * P + 1) = -(6 / 25 * L0) + -(6 * P + 1) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_neg]
      field_simp; ring
    linarith
  -- the contradiction
  by_contra hcon
  push_neg at hcon
  have hS : 2 * ((fSize L : ℝ) + L.length) ≤ Real.exp lam := by
    have e : Real.exp lam = Real.exp (cP' p * s * L0) * Real.exp 1 := by
      rw [hlam, lamv, Real.exp_add]
    have : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hA := Real.exp_pos (cP' p * s * L0)
    have h2e := mul_le_mul_of_nonneg_left this hA.le
    rw [e]; linarith
  have hKV : K ≤ V.card := by rw [hn]; omega
  have hdK' : t1 * (p - 1) ≤ K := hdK
  have hK2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  refine depth2_contra (V := V) (D := D) (K := K) (t1 := t1) (t2 := t2) (w := k) hL hV hw
    (by omega) hdeg (by exact_mod_cast (show (1 : ℝ) ≤ t1 by linarith))
    (Nat.one_le_iff_ne_zero.2 (by
      intro h0; rw [h0] at ht2lo; have : 0 < 2 * lam / β2 := by positivity
      simp at ht2lo; linarith))
    hdK' hKV ?_ (lam := lam) (β1 := 1 / 5) (β2 := β2) hS ?_ ?_ (by linarith) ?_
  · -- the degree budget
    have hreal : (K : ℝ) + 2 * (t2 * (P * d)) + 4 * d + k ≤ D := by
      have hDR : (D : ℝ) = K + 2 * m := by rw [hDK]; push_cast; ring
      rw [hDR]
      have ht2n : (0 : ℝ) ≤ t2 := Nat.cast_nonneg _
      have e1 : (t2 : ℝ) * (P * d) ≤
          (lam * s * Real.exp (6 / 25 * L0) * Real.exp (6 * P + 1) / 3 + 1) * (P * dbar p s L0) :=
        mul_le_mul ht2b (mul_le_mul_of_nonneg_left hddb (by linarith)) (by positivity)
          (by positivity)
      have e2 : (2 : ℝ) * n / s ≤ 2 * m + 2 := by
        rw [div_le_iff₀ hs0]; linarith
      rw [← hs2]
      linarith
    have hc : ((K + 2 * (t2 * ((p - 1) * d)) + 4 * d + k : ℕ) : ℝ) =
        (K : ℝ) + 2 * (t2 * (P * d)) + 4 * d + k := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hPcast]
    have hnat : K + 2 * (t2 * ((p - 1) * d)) + 4 * d + k ≤ D := by
      have : ((K + 2 * (t2 * ((p - 1) * d)) + 4 * d + k : ℕ) : ℝ) ≤ (D : ℝ) := by
        rw [hc]; exact hreal
      exact_mod_cast this
    exact hnat
  · -- β₁
    rw [hn]
    have h1 := Nn_pred_ratio n K (by
      have : (1 : ℝ) ≤ K := by linarith
      exact_mod_cast this) (by omega)
    have hNK : (0 : ℝ) < Nn n K := by exact_mod_cast Nn_pos' n K
    rw [le_div_iff₀ hNK]
    have h1R : (Nn n K : ℝ) * K ≤ Nn n (K - 1) * (n + 1) := by exact_mod_cast h1
    have : (n : ℝ) + 1 ≤ 5 * K := by linarith
    have hN1 : (0 : ℝ) ≤ Nn n (K - 1) := Nat.cast_nonneg _
    have h3 : (Nn n (K - 1) : ℝ) * (n + 1) ≤ Nn n (K - 1) * (5 * K) :=
      mul_le_mul_of_nonneg_left this hN1
    have hKpos : (0 : ℝ) < K := by linarith
    have h4 : (Nn n K : ℝ) ≤ 5 * Nn n (K - 1) := by
      by_contra hc
      push_neg at hc
      have := mul_lt_mul_of_pos_right hc hKpos
      linarith
    linarith
  · -- β₂
    rw [hn]
    have hNK : (0 : ℝ) < Nn n K := by exact_mod_cast Nn_pos' n K
    rw [le_div_iff₀ hNK]
    exact Nn_ratio_ge n K d h2K hdK
  · -- λ ≤ t₂ β₂ / 2
    have := (div_le_iff₀ hβ2pos).1 ht2lo
    linarith

/-! ## Eventually the largeness conditions hold -/

/-- `B x^j ≤ exp (a x)` once `x ≥ B (j+1)! / a^{j+1}`. -/
theorem poly_le_exp {a B x : ℝ} {j : ℕ} (ha : 0 < a) (hB : 0 ≤ B) (hx1 : 0 < x)
    (hx : B * (j + 1).factorial / a ^ (j + 1) ≤ x) : B * x ^ j ≤ Real.exp (a * x) := by
  have h := Real.pow_div_factorial_le_exp (a * x) (by positivity) (j + 1)
  have hf : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have haj : (0 : ℝ) < a ^ (j + 1) := pow_pos ha _
  have hxj : (0 : ℝ) ≤ x ^ j := by positivity
  have e1 : B * x ^ j = (B * (j + 1).factorial / a ^ (j + 1)) * x ^ j *
      (a ^ (j + 1) / (j + 1).factorial) := by field_simp
  have e2 : x * x ^ j * (a ^ (j + 1) / (j + 1).factorial) = (a * x) ^ (j + 1) / (j + 1).factorial := by
    rw [mul_pow, pow_succ]; ring
  calc B * x ^ j = (B * (j + 1).factorial / a ^ (j + 1)) * x ^ j *
        (a ^ (j + 1) / (j + 1).factorial) := e1
    _ ≤ x * x ^ j * (a ^ (j + 1) / (j + 1).factorial) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hxj) (by positivity)
    _ = (a * x) ^ (j + 1) / (j + 1).factorial := e2
    _ ≤ Real.exp (a * x) := h

set_option maxHeartbeats 1000000 in
/-- For every prime `p` the conditions `Big` hold for all large `n` and `192² ≤ k ≤ 2 ln n`. -/
theorem big_eventually (p : ℕ) [Fact p.Prime] : ∃ n0 : ℕ, ∀ n k : ℕ, n0 ≤ n → 36864 ≤ k →
    (k : ℝ) ≤ 2 * Real.log n → Big p n (Real.sqrt k) (Real.log n) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set P : ℝ := (p : ℝ) - 1 with hP
  have hP1 : 1 ≤ P := by
    rw [hP]; have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  set E := Real.exp (6 * P + 1) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  set C : ℝ := 2 * P * E + 2 * P + 8 with hC
  -- thresholds
  set T1 : ℝ := 8 * (1 + 1).factorial / 1 ^ (1 + 1)
  set T2 : ℝ := 24 * (2 + 1).factorial / 1 ^ (2 + 1)
  set T3 : ℝ := 12 * (4 + 1).factorial / 1 ^ (4 + 1)
  set T4 : ℝ := C * (6 + 1).factorial / (19 / 25) ^ (6 + 1)
  set Ls : ℝ := max (max (12 * P) (max T1 T2)) (max T3 T4) + 2 with hLs
  refine ⟨⌈Real.exp Ls⌉₊ + 1, fun n k hn hk hkL => ?_⟩
  have hnR : Real.exp Ls < n := by
    have := Nat.le_ceil (Real.exp Ls)
    have : ((⌈Real.exp Ls⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  have hnpos : (0 : ℝ) < n := lt_trans (Real.exp_pos _) hnR
  set L0 := Real.log n with hL0
  have hL0s : Ls ≤ L0 := by
    rw [hL0, ← Real.log_exp Ls]; exact Real.log_le_log (Real.exp_pos _) hnR.le
  have hexpL : Real.exp L0 = n := Real.exp_log hnpos
  have hmax0 : 0 ≤ max (max (12 * P) (max T1 T2)) (max T3 T4) :=
    le_trans (by linarith : (0 : ℝ) ≤ 12 * P) ((le_max_left _ _).trans (le_max_left _ _))
  have hL2 : 2 ≤ L0 := by linarith
  have hL12 : 12 * P ≤ L0 := by
    have := le_max_left (12 * P) (max T1 T2)
    have := le_max_left (max (12 * P) (max T1 T2)) (max T3 T4); linarith
  have hT1 : T1 ≤ L0 := by
    have := le_max_left T1 T2; have := le_max_right (12 * P) (max T1 T2)
    have := le_max_left (max (12 * P) (max T1 T2)) (max T3 T4); linarith
  have hT2 : T2 ≤ L0 := by
    have := le_max_right T1 T2; have := le_max_right (12 * P) (max T1 T2)
    have := le_max_left (max (12 * P) (max T1 T2)) (max T3 T4); linarith
  have hT3 : T3 ≤ L0 := by
    have := le_max_left T3 T4
    have := le_max_right (max (12 * P) (max T1 T2)) (max T3 T4); linarith
  have hT4 : T4 ≤ L0 := by
    have := le_max_right T3 T4
    have := le_max_right (max (12 * P) (max T1 T2)) (max T3 T4); linarith
  have hL0p : 0 < L0 := by linarith
  set s := Real.sqrt k with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsL : s ≤ L0 := by
    have : s ^ 2 ≤ L0 ^ 2 := by rw [hs2]; nlinarith
    exact (pow_le_pow_iff_left₀ hs0 hL0p.le (by norm_num)).1 this
  have hspos : 0 < s := by
    rw [hs]; apply Real.sqrt_pos.2; exact_mod_cast (show 0 < k by omega)
  have hk2 : s ^ 2 ≤ L0 ^ 2 := by rw [hs2]; nlinarith
  have hdb : dbar p s L0 ≤ L0 ^ 2 := by
    unfold dbar; rw [← hP]; nlinarith
  have hdb0 : 0 ≤ dbar p s L0 := by unfold dbar; rw [← hP]; positivity
  have hlam : lamv p s L0 ≤ L0 ^ 2 := by
    unfold lamv cP'; rw [← hP]
    have : 1 / (4000 * P) * s * L0 ≤ L0 ^ 2 / 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  have hlam0 : 0 ≤ lamv p s L0 := by unfold lamv cP'; rw [← hP]; positivity
  have e1 := poly_le_exp (a := 1) (B := 8) (j := 1) one_pos (by norm_num) hL0p hT1
  have e2 := poly_le_exp (a := 1) (B := 24) (j := 2) one_pos (by norm_num) hL0p hT2
  have e3 := poly_le_exp (a := 1) (B := 12) (j := 4) one_pos (by norm_num) hL0p hT3
  have e4 := poly_le_exp (a := 19 / 25) (B := C) (j := 6) (by norm_num) (by positivity) hL0p hT4
  rw [one_mul, hexpL] at e1 e2 e3
  rw [pow_one] at e1
  have hL4 : (4 : ℝ) ≤ L0 ^ 2 := by nlinarith
  have hL24 : L0 ^ 2 ≤ L0 ^ 4 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · have : (16 : ℝ) * L0 ^ 2 + 8 ≤ n := by linarith
    linarith
  · have : 2 * dbar p s L0 * (4 * dbar p s L0 + 2) ≤ 2 * L0 ^ 2 * (4 * L0 ^ 2 + 2) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h4 : 2 * L0 ^ 2 * (4 * L0 ^ 2 + 2) = 8 * L0 ^ 4 + 4 * L0 ^ 2 := by ring
    linarith
  · -- the main condition
    have hx : Real.exp (6 / 25 * L0) * Real.exp (19 / 25 * L0) = n := by
      rw [← Real.exp_add, ← hexpL]; ring_nf
    have hx1 : 1 ≤ Real.exp (6 / 25 * L0) := Real.one_le_exp (by positivity)
    set X := Real.exp (6 / 25 * L0) with hX
    have hLHS : 2 * P * dbar p s L0 * (lamv p s L0 * s * X * E / 3 + 1) + 4 * dbar p s L0 + s ^ 2 + 2
        ≤ C * L0 ^ 5 * X := by
      have a1 : lamv p s L0 * s * X * E / 3 ≤ L0 ^ 3 * X * E := by
        have : lamv p s L0 * s ≤ L0 ^ 2 * L0 := mul_le_mul hlam hsL hs0 (by positivity)
        have hXE : 0 ≤ X * E := by positivity
        have h5 : lamv p s L0 * s * (X * E) ≤ L0 ^ 2 * L0 * (X * E) :=
          mul_le_mul_of_nonneg_right this hXE
        have h6 : 0 ≤ lamv p s L0 * s * (X * E) := mul_nonneg (mul_nonneg hlam0 hs0) hXE
        linarith
      have a2 : 2 * P * dbar p s L0 * (lamv p s L0 * s * X * E / 3 + 1) ≤
          2 * P * L0 ^ 2 * (L0 ^ 3 * X * E + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdb (by positivity)) (by linarith) (by positivity)
          (by positivity)
      have hL5 : L0 ^ 2 ≤ L0 ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hL5' : L0 ^ 2 * X ≤ L0 ^ 5 * X := mul_le_mul_of_nonneg_right hL5 (by positivity)
      have hX2 : L0 ^ 2 ≤ L0 ^ 2 * X := le_mul_of_one_le_right (by positivity) hx1
      have h2 : (2 : ℝ) ≤ L0 ^ 5 * X := by nlinarith
      rw [hC]
      nlinarith
    have hRHS : C * L0 ^ 5 * X ≤ 2 * n / s := by
      rw [le_div_iff₀ hspos]
      have : C * L0 ^ 6 ≤ Real.exp (19 / 25 * L0) := e4
      have hC0 : 0 ≤ C := by positivity
      calc C * L0 ^ 5 * X * s ≤ C * L0 ^ 5 * X * L0 :=
            mul_le_mul_of_nonneg_left hsL (by positivity)
        _ = C * L0 ^ 6 * X := by ring
        _ ≤ Real.exp (19 / 25 * L0) * X := mul_le_mul_of_nonneg_right this (by positivity)
        _ = n := by rw [mul_comm, hx]
        _ ≤ 2 * n := by linarith
    exact hLHS.trans hRHS

/-- **Conneryd, Corollary 1.2 (deterministic form).**  For every prime `p` there is `n₀` such that
for `n ≥ n₀`, `192² ≤ k ≤ 2 ln n`, every CNF `Φ` of width `≤ k` on `n` variables with polynomial
calculus degree over `F_p` larger than `n/2 - 4 (n / ⌊√k⌋)` needs size
`exp(√k ln n / (4000 (p-1)))` in `FRefutes p 1` (depth-2 AC0[p]-Frege). -/
theorem conneryd_depth2 (p : ℕ) [Fact p.Prime] : ∃ n0 : ℕ, ∀ n k : ℕ, n0 ≤ n → 36864 ≤ k →
    (k : ℝ) ≤ 2 * Real.log n → ∀ (Φ : CNF) (V : Finset ℕ) (L : List Seq), V.card = n →
    (∀ C ∈ Φ, C.card ≤ k) → (1 : PP p) ∉ CD (cnfAx Φ) (n / 2 - 4 * (n / Nat.sqrt k)) →
    FRefutes p 1 Φ L → (∀ S ∈ L, FDeg.VarS V S) →
    Real.exp (cP' p * Real.sqrt k * Real.log n) ≤ (fSize L : ℝ) + L.length := by
  obtain ⟨n0, h⟩ := big_eventually p
  exact ⟨n0, fun n k hn hk hkL Φ V L hV hw hdeg hL hVL =>
    depth2_core hV hk hL hVL hw hdeg (h n k hn hk hkL)⟩

/-- The same with Conneryd's expansion conditions (Theorem 3.1) in place of the degree bound. -/
theorem conneryd_depth2_crit (p : ℕ) [Fact p.Prime] : ∃ n0 : ℕ, ∀ n k : ℕ, n0 ≤ n → 36864 ≤ k →
    (k : ℝ) ≤ 2 * Real.log n → ∀ (Φ : CNF) (V : Finset ℕ) (L : List Seq), V.card = n →
    (∀ C ∈ Φ, C.card ≤ k) →
    Conneryd.Crit Φ (n / 2 - 4 * (n / Nat.sqrt k)) (n / Nat.sqrt k) →
    FRefutes p 1 Φ L → (∀ S ∈ L, FDeg.VarS V S) →
    Real.exp (cP' p * Real.sqrt k * Real.log n) ≤ (fSize L : ℝ) + L.length := by
  obtain ⟨n0, h⟩ := conneryd_depth2 p
  refine ⟨n0, fun n k hn hk hkL Φ V L hV hw hG hL hVL => h n k hn hk hkL Φ V L hV hw ?_ hL hVL⟩
  intro hmem
  rcases hmem with h0 | hpcd
  · exact one_ne_zero h0
  · exact Conneryd.conneryd_criterion (K := ZMod p) hG hpcd

end

end SATurday.ProofComplexity.ConnerydSim
