import Theory.ProofComplexity.ConnerydSim

/-!
# Parameters for the depth-2 tradeoff (Conneryd, arXiv 2610.40397, Section A.5)

* Binomial estimates for `N_n(j) = ∑_{u ≤ j} C(n, u)`: `N_n(K) K ≤ N_n(K-1) (n+1)`
  (`Nn_pred_ratio`), `N_n(K) (n - 2K + 1) ≤ C(n,K) (n - K + 1)` for `2K ≤ n` (`Nn_le_choose`),
  and `C(n, K-d) ≥ C(n, K) ((K-d+1)/(n-K+d))^d` (`choose_sub_ge`).
* `depth2_real`: the size-degree relation of `ConnerydSim.depth2_size_degree` with ratios,
  `1 ≤ fSize L · ρ₁^{t₁} + |L| · ρ₂^{t₂}`.
* `depth2_contra`: with `t₁ ≥ 10 λ`, `t₂ ≥ 2 λ / β` and `2 S ≤ e^λ` (`S = fSize L + |L|`) the
  relation fails; so a refutation of size `S` forces `λ < ln (2S)`.

LOG: R4 Conneryd depth-2 session, parameters
-/

open SATurday.ProofComplexity MvPolynomial

namespace SATurday.ProofComplexity.ConnerydSim

noncomputable section
open Classical Pang

/-! ## Binomial sums -/

theorem Nn_succ (n k : ℕ) : Nn n (k + 1) = Nn n k + n.choose (k + 1) := by
  unfold Nn; rw [Finset.sum_range_succ]

theorem choose_rel (n j : ℕ) : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) :=
  Nat.choose_succ_right_eq n j

/-- `N_n(K) K ≤ N_n(K-1) (n+1)`. -/
theorem Nn_pred_ratio (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n) : Nn n K * K ≤ Nn n (K - 1) * (n + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nn_succ]
  have h1 : n.choose j ≤ Nn n j := by
    unfold Nn
    exact Finset.single_le_sum (f := fun u => n.choose u) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ j)
  have h2 := choose_rel n j
  -- C(n, j+1) (j+1) = C(n,j)(n-j) ≤ N(j) (n - j)
  have h3 : n.choose (j + 1) * (j + 1) ≤ Nn n j * (n - j) := by
    rw [h2]; exact Nat.mul_le_mul_right _ h1
  have h4 : Nn n j * (n - j) + Nn n j * (j + 1) ≤ Nn n j * (n + 1) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- `N_n(K) (n - 2K + 1) ≤ C(n,K) (n - K + 1)` for `2K ≤ n` (real form). -/
theorem Nn_le_choose (n : ℕ) : ∀ K : ℕ, 2 * K ≤ n →
    (Nn n K : ℝ) * ((n : ℝ) - 2 * K + 1) ≤ (n.choose K : ℝ) * ((n : ℝ) - K + 1)
  | 0, _ => by simp [Nn]
  | K + 1, h => by
    have ih := Nn_le_choose n K (by omega)
    have hrel : ((n.choose (K + 1) : ℕ) : ℝ) * (K + 1) = (n.choose K : ℝ) * ((n : ℝ) - K) := by
      have := choose_rel n K
      have hc : ((n - K : ℕ) : ℝ) = (n : ℝ) - K := by rw [Nat.cast_sub (by omega)]
      rw [← hc]; exact_mod_cast this
    rw [Nn_succ]
    push_cast
    have hA : (2 : ℝ) * K + 2 ≤ n := by exact_mod_cast h
    have hN0 : (0 : ℝ) ≤ Nn n K := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ n.choose K := Nat.cast_nonneg _
    -- N (B - 1) ≤ a A, with B = n - 2K, A = n - K
    have key : (Nn n K : ℝ) * ((n : ℝ) - 2 * K - 1) ≤ (n.choose K : ℝ) * ((n : ℝ) - K) := by
      have hB : (0 : ℝ) < (n : ℝ) - 2 * K + 1 := by linarith
      have e1 : (Nn n K : ℝ) * ((n : ℝ) - 2 * K - 1) * ((n : ℝ) - 2 * K + 1) ≤
          (n.choose K : ℝ) * ((n : ℝ) - K + 1) * ((n : ℝ) - 2 * K - 1) := by
        have := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2 * K - 1)
        linarith
      have e2 : (n.choose K : ℝ) * ((n : ℝ) - K + 1) * ((n : ℝ) - 2 * K - 1) ≤
          (n.choose K : ℝ) * ((n : ℝ) - K) * ((n : ℝ) - 2 * K + 1) := by
        have : ((n : ℝ) - K + 1) * ((n : ℝ) - 2 * K - 1) ≤ ((n : ℝ) - K) * ((n : ℝ) - 2 * K + 1) := by
          nlinarith
        nlinarith
      exact le_of_mul_le_mul_right (e1.trans e2) hB
    nlinarith

/-- `C(n, K - d) ≥ C(n, K) ((K - d + 1) / (n - K + d))^d` for `d ≤ K`, `2K ≤ n`. -/
theorem choose_sub_ge (n K : ℕ) (hKn : 2 * K ≤ n) : ∀ d : ℕ, d ≤ K →
    (n.choose K : ℝ) * (((K : ℝ) - d + 1) / ((n : ℝ) - K + d)) ^ d ≤ (n.choose (K - d) : ℝ)
  | 0, _ => by simp
  | d + 1, h => by
    have ih := choose_sub_ge n K hKn d (by omega)
    set j := K - (d + 1) with hj
    have hjd : K - d = j + 1 := by omega
    have hrel : ((n.choose (j + 1) : ℕ) : ℝ) * (j + 1) = (n.choose j : ℝ) * ((n : ℝ) - j) := by
      have := choose_rel n j
      have hc : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by rw [Nat.cast_sub (by omega)]
      rw [← hc]; exact_mod_cast this
    have hjR : (j : ℝ) = (K : ℝ) - d - 1 := by
      have : j + d + 1 = K := by omega
      have : (j : ℝ) + d + 1 = K := by exact_mod_cast this
      linarith
    rw [hjd] at ih
    have hKR : (2 : ℝ) * K ≤ n := by exact_mod_cast hKn
    have hd1 : (d : ℝ) + 1 ≤ K := by exact_mod_cast h
    have hden : (0 : ℝ) < (n : ℝ) - K + d := by linarith
    have hnj : (0 : ℝ) < (n : ℝ) - j := by rw [hjR]; linarith
    set q0 := ((K : ℝ) - d + 1) / ((n : ℝ) - K + d) with hq0
    set q1 := ((K : ℝ) - ↑(d + 1) + 1) / ((n : ℝ) - K + ↑(d + 1)) with hq1
    have hq1e : q1 = ((j : ℝ) + 1) / ((n : ℝ) - j) := by
      rw [hq1, hjR]; push_cast; congr 1 <;> ring
    have hq1n : 0 ≤ q1 := by rw [hq1e]; positivity
    have hq10 : q1 ≤ q0 := by
      rw [hq1e, hq0, div_le_div_iff₀ hnj hden, hjR]
      nlinarith
    have hcj : (n.choose j : ℝ) = (n.choose (j + 1) : ℝ) * q1 := by
      rw [hq1e, mul_div_assoc', eq_div_iff hnj.ne', hrel]
    have hc0 : (0 : ℝ) ≤ n.choose K := Nat.cast_nonneg _
    calc (n.choose K : ℝ) * q1 ^ (d + 1) = (n.choose K : ℝ) * q1 ^ d * q1 := by ring
      _ ≤ (n.choose K : ℝ) * q0 ^ d * q1 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hq1n hq10 d) hc0) hq1n
      _ ≤ (n.choose (j + 1) : ℝ) * q1 := mul_le_mul_of_nonneg_right ih hq1n
      _ = (n.choose (K - (d + 1)) : ℝ) := by rw [← hcj]

/-- `N_n(K - d) / N_n(K) ≥ ((n - 2K + 1)/(n - K + 1)) ((K-d+1)/(n-K+d))^d`. -/
theorem Nn_ratio_ge (n K d : ℕ) (hKn : 2 * K ≤ n) (hd : d ≤ K) :
    ((n : ℝ) - 2 * K + 1) / ((n : ℝ) - K + 1) * (((K : ℝ) - d + 1) / ((n : ℝ) - K + d)) ^ d *
      (Nn n K : ℝ) ≤ (Nn n (K - d) : ℝ) := by
  have hKR : (2 : ℝ) * K ≤ n := by exact_mod_cast hKn
  have hA : (0 : ℝ) < (n : ℝ) - K + 1 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg _; linarith
  have h1 := Nn_le_choose n K hKn
  have h2 := choose_sub_ge n K hKn d hd
  have h3 : (n.choose (K - d) : ℝ) ≤ Nn n (K - d) := by
    unfold Nn
    exact_mod_cast Finset.single_le_sum (f := fun u => n.choose u) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ (K - d))
  set q := (((K : ℝ) - d + 1) / ((n : ℝ) - K + d)) ^ d
  have hq : 0 ≤ q := by
    apply pow_nonneg
    by_cases h0 : (n : ℝ) - K + d = 0
    · rw [h0, div_zero]
    · apply div_nonneg
      · have : (d : ℝ) ≤ K := by exact_mod_cast hd
        linarith
      · have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith
  have : ((n : ℝ) - 2 * K + 1) / ((n : ℝ) - K + 1) * (Nn n K : ℝ) ≤ n.choose K := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]; linarith
  calc ((n : ℝ) - 2 * K + 1) / ((n : ℝ) - K + 1) * q * (Nn n K : ℝ)
      = ((n : ℝ) - 2 * K + 1) / ((n : ℝ) - K + 1) * (Nn n K : ℝ) * q := by ring
    _ ≤ n.choose K * q := mul_le_mul_of_nonneg_right this hq
    _ ≤ n.choose (K - d) := by linarith
    _ ≤ Nn n (K - d) := h3

/-! ## The relation with ratios -/

theorem Nn_mono' {n k k' : ℕ} (h : k ≤ k') : Nn n k ≤ Nn n k' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem Nn_pos' (n k : ℕ) : 0 < Nn n k := by
  unfold Nn
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

/-- `θ / (p N) ≤ exp (-(N'/N)/2)` where `θ = p N - (p-1) N'`, `N' ≤ N`. -/
theorem ratio_le_exp {p N N' : ℕ} (hp : 2 ≤ p) (hN : 0 < N) (hN' : N' ≤ N) :
    ((p * N - (p - 1) * N' : ℕ) : ℝ) / ((p * N : ℕ) : ℝ) ≤ Real.exp (-((N' : ℝ) / N / 2)) := by
  have hle : (p - 1) * N' ≤ p * N := (Nat.mul_le_mul (Nat.sub_le p 1) hN')
  rw [Nat.cast_sub hle]
  push_cast
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hp1]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN'0 : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
  have hpN : (0 : ℝ) < p * N := by positivity
  have e : ((p : ℝ) * N - ((p : ℝ) - 1) * N') / (p * N) = 1 - (1 - 1 / p) * (N' / N) := by
    field_simp
  rw [e]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have h1 : (1 : ℝ) / 2 ≤ 1 - 1 / p := by
    have : (1 : ℝ) / p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h2 : (0 : ℝ) ≤ N' / N := by positivity
  nlinarith

/-- **Contradiction form of the depth-2 relation.**  If `2 S ≤ e^λ` for `S = fSize L + |L|`,
`β₁ ≤ N(K-1)/N(K)`, `β₂ ≤ N(K-d)/N(K)` and `t_i β_i / 2 ≥ λ`, then no such refutation exists. -/
theorem depth2_contra {Φ : CNF} {V : Finset ℕ} {L : List Seq} {D K t1 t2 w : ℕ}
    {p : ℕ} [Fact p.Prime]
    (hL : FRefutes p 1 Φ L) (hV : ∀ S ∈ L, FDeg.VarS V S) (hw : ∀ C ∈ Φ, C.card ≤ w)
    (hD : 2 ≤ D) (h1 : (1 : PP p) ∉ CD (cnfAx Φ) D) (ht1 : 1 ≤ t1) (ht2 : 1 ≤ t2)
    (hdK : t1 * (p - 1) ≤ K) (hKn : K ≤ V.card)
    (hb : K + 2 * (t2 * ((p - 1) * (t1 * (p - 1)))) + 4 * (t1 * (p - 1)) + w ≤ D)
    {lam β1 β2 : ℝ} (hS : 2 * ((fSize L : ℝ) + L.length) ≤ Real.exp lam)
    (hβ1 : β1 ≤ (Nn V.card (K - 1) : ℝ) / Nn V.card K)
    (hβ2 : β2 ≤ (Nn V.card (K - t1 * (p - 1)) : ℝ) / Nn V.card K)
    (h1l : lam ≤ t1 * β1 / 2) (h2l : lam ≤ t2 * β2 / 2) : False := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmain := depth2_size_degree hL hV hw hD h1 ht1 ht2 hdK hKn hb
  set N := Nn V.card K
  have hN : 0 < N := Nn_pos' _ _
  set A := p * N with hA
  have hApos : (0 : ℝ) < A := by rw [hA]; positivity
  set θ1 := p * N - (p - 1) * Nn V.card (K - 1)
  set θ2 := p * N - (p - 1) * Nn V.card (K - t1 * (p - 1))
  have hR : ((A : ℝ) ^ t1 * (A : ℝ) ^ t2) ≤
      (fSize L : ℝ) * (θ1 : ℝ) ^ t1 * (A : ℝ) ^ t2 + (L.length : ℝ) * (θ2 : ℝ) ^ t2 * (A : ℝ) ^ t1 := by
    exact_mod_cast hmain
  have hρ1 : (θ1 : ℝ) / A ≤ Real.exp (-(β1 / 2)) := by
    refine (ratio_le_exp hp2 hN (Nn_mono' (by omega))).trans (Real.exp_le_exp.2 ?_)
    linarith
  have hρ2 : (θ2 : ℝ) / A ≤ Real.exp (-(β2 / 2)) := by
    refine (ratio_le_exp hp2 hN (Nn_mono' (by omega))).trans (Real.exp_le_exp.2 ?_)
    linarith
  have hθ1 : (0 : ℝ) ≤ (θ1 : ℝ) / A := by positivity
  have hθ2 : (0 : ℝ) ≤ (θ2 : ℝ) / A := by positivity
  -- divide
  have hdiv : (1 : ℝ) ≤ (fSize L : ℝ) * ((θ1 : ℝ) / A) ^ t1 + (L.length : ℝ) * ((θ2 : ℝ) / A) ^ t2 := by
    rw [div_pow, div_pow]
    have h1p : (0 : ℝ) < (A : ℝ) ^ t1 := pow_pos hApos _
    have h2p : (0 : ℝ) < (A : ℝ) ^ t2 := pow_pos hApos _
    rw [← sub_nonneg]
    have : (fSize L : ℝ) * ((θ1 : ℝ) ^ t1 / (A : ℝ) ^ t1) + (L.length : ℝ) *
        ((θ2 : ℝ) ^ t2 / (A : ℝ) ^ t2) - 1 =
        ((fSize L : ℝ) * (θ1 : ℝ) ^ t1 * (A : ℝ) ^ t2 + (L.length : ℝ) * (θ2 : ℝ) ^ t2 * (A : ℝ) ^ t1
          - (A : ℝ) ^ t1 * (A : ℝ) ^ t2) / ((A : ℝ) ^ t1 * (A : ℝ) ^ t2) := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  have hp1 : ((θ1 : ℝ) / A) ^ t1 ≤ Real.exp (-lam) := by
    calc ((θ1 : ℝ) / A) ^ t1 ≤ Real.exp (-(β1 / 2)) ^ t1 := pow_le_pow_left₀ hθ1 hρ1 _
      _ = Real.exp (-(t1 * β1 / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-lam) := Real.exp_le_exp.2 (by linarith)
  have hp2' : ((θ2 : ℝ) / A) ^ t2 ≤ Real.exp (-lam) := by
    calc ((θ2 : ℝ) / A) ^ t2 ≤ Real.exp (-(β2 / 2)) ^ t2 := pow_le_pow_left₀ hθ2 hρ2 _
      _ = Real.exp (-(t2 * β2 / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-lam) := Real.exp_le_exp.2 (by linarith)
  have hf0 : (0 : ℝ) ≤ fSize L := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hsum : (1 : ℝ) ≤ ((fSize L : ℝ) + L.length) * Real.exp (-lam) := by
    have := mul_le_mul_of_nonneg_left hp1 hf0
    have := mul_le_mul_of_nonneg_left hp2' hl0
    nlinarith
  have hexp : Real.exp (-lam) * Real.exp lam = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-lam) := Real.exp_pos _
  nlinarith

end

end SATurday.ProofComplexity.ConnerydSim
