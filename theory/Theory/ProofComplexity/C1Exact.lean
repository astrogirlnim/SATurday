import Theory.ProofComplexity.PadExact
import Theory.ProofComplexity.C1Final
import Theory.ProofComplexity.C1Real

/-!
# C1 at exact size `n` (padding)

`C1.exp_of_degree_R` assumes `|V| <= 3 n q`; on `padFam n` only `|V| <= 4 n q` is available.
The slack in `D >= cDminR` is not enough for the factor `4/3` when `rho` is large, so the constant
`24 d` in `cDminR` is raised to `72 d` (`cDminR4`, `cN0R4`); `cCR` is unchanged.
-/

open SATurday.ProofComplexity SATurday.ProofComplexity.PCL MvPolynomial

namespace C1

noncomputable section
open Classical Pang

variable {p : ℕ} [Fact p.Prime]

def cDminR4 (p q d : ℕ) : ℕ := 72 * d + 8 * ((p - 1) * d) + 2 * q + 1400
def cN0R4 (p q d : ℕ) : ℕ := 2 + 1312 * (q * (q + 3) + (q - 1) * cDminR4 p q d)

/-- `C1.exp_of_degree_R` with `V.card <= 4 n q` and the threshold `cN0R4` (same constant `cCR`). -/
theorem exp_of_degree_R4 {Φ : CNF} {V : Finset ℕ} {ρ : ℕ} (R : RRefutation Φ V ρ p) {q n d : ℕ}
    (hd : d = (p - 1) * ρ) (hρ : 1 ≤ ρ) (hq : 2 ≤ q)
    (hn : cN0R4 p q d ≤ n) (h1n : n ≤ 2 * V.card) (h2n : V.card ≤ 4 * n * q)
    (hw : ∀ C ∈ Φ, C.card ≤ q + 3)
    (h1 : (1 : PP p) ∉ CD (cnfAx Φ) (((n - 2) / 1312 - q * (q + 3)) / (q - 1))) :
    2 ^ (n / cCR p q d) ≤ R.S := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd1 : 1 ≤ d := by rw [hd]; exact Nat.mul_pos (by omega) hρ
  obtain ⟨E, hE⟩ : ∃ E, E = (p - 1) * d := ⟨_, rfl⟩
  have hEd : d ≤ E := by rw [hE]; exact Nat.le_mul_of_pos_left d (by omega)
  have hE1 : 1 ≤ E := by omega
  set X := (n - 2) / 1312 with hX
  set D := (X - q * (q + 3)) / (q - 1) with hDdef
  have hq1 : 0 < q - 1 := by omega
  have hXge : q * (q + 3) + (q - 1) * cDminR4 p q d ≤ X := by
    rw [hX, Nat.le_div_iff_mul_le (by norm_num)]
    unfold cN0R4 at hn; omega
  have hDmin : cDminR4 p q d ≤ D := by
    rw [hDdef, Nat.le_div_iff_mul_le hq1]
    have e : cDminR4 p q d * (q - 1) = (q - 1) * cDminR4 p q d := mul_comm _ _
    omega
  have hnX : n ≤ 1312 * X + 1313 := by
    have h1 := Nat.div_add_mod (n - 2) 1312
    have h2 := Nat.mod_lt (n - 2) (show 0 < 1312 by norm_num)
    rw [← hX] at h1
    omega
  have hXD : X < (q - 1) * (D + 1) + q * (q + 3) := by
    have h1 := Nat.div_add_mod (X - q * (q + 3)) (q - 1)
    have h2 := Nat.mod_lt (X - q * (q + 3)) hq1
    rw [← hDdef] at h1
    have hXq : q * (q + 3) ≤ X := by
      have : 0 ≤ (q - 1) * cDminR4 p q d := Nat.zero_le _
      omega
    have e : (q - 1) * (D + 1) = (q - 1) * D + (q - 1) := by ring
    omega
  unfold cDminR4 at hDmin
  rw [← hE] at hDmin
  have hnD : n ≤ cA q * D := by
    unfold cA
    have e1 : (q - 1) * (D + 1) ≤ q * D + q := by
      have : (q - 1) * (D + 1) = (q - 1) * D + (q - 1) := by ring
      have h6 : (q - 1) * D ≤ q * D := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    have e2 : q * (q + 3) ≤ q * D := Nat.mul_le_mul_left _ (by omega)
    have e3 : q ≤ D := by omega
    have e4 : X ≤ (2 * q + 1) * D := by nlinarith [e1, e2, e3, hXD]
    have e5 : 1312 * X ≤ 1312 * ((2 * q + 1) * D) := Nat.mul_le_mul_left _ e4
    nlinarith [e5, hnX, hDmin]
  set K := D / 4 with hK
  set t := D / (8 * E) with ht
  have hK4 : 4 * K ≤ D := Nat.mul_div_le D 4
  have hK4' : D ≤ 4 * K + 3 := by omega
  have ht8 : 8 * E * t ≤ D := Nat.mul_div_le D _
  have hT : 8 * (t * E) ≤ D := by nlinarith [ht8]
  have ht1 : 1 ≤ t := Nat.div_pos (by omega) (by omega)
  have hDX : D ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hXn : 1312 * X ≤ n := by
    rw [hX]; exact (Nat.mul_div_le (n - 2) 1312).trans (Nat.sub_le _ _)
  have hKV : K ≤ V.card := by omega
  have hD9 : 2 * D ≤ 9 * (K - 2 * d) := by omega
  have hlamb : V.card ≤ cLam q * (K - 2 * d) := by
    calc V.card ≤ 4 * n * q := h2n
      _ ≤ 4 * (cA q * D) * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnD)
      _ = 2 * cA q * (2 * D) * q := by ring
      _ ≤ 2 * cA q * (9 * (K - 2 * d)) * q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD9)
      _ = cLam q * (K - 2 * d) := by unfold cLam; ring
  have hsz := c1_size_exp (Φ := Φ) (V := V) R (D := D) (K := K) (t := t) (w := q + 3)
    (lam := cLam q) (d := d) hd hρ
    (by omega) h1 ht1 hw (by omega) hKV (by rw [← hE]; omega) (by rw [← hE]; omega) (by omega)
    hlamb
  refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hsz
  have e : cCR p q d = cA q * (8 * E) * cSR q d := by unfold cCR; rw [hE]
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have h1' : n / cA q ≤ D := Nat.div_le_of_le_mul hnD
  have h2' : n / cA q / (8 * E) ≤ t := Nat.div_le_div_right h1'
  exact Nat.div_le_div_right h2'


theorem cN0R4_eq (p q d : ℕ) : cN0R4 p q d = A0 q + (1312 * (q - 1) * (72 + 8 * (p - 1))) * d := by
  unfold cN0R4 cDminR4 A0; ring

theorem cN0_le_cN0R4 (p q ρ : ℕ) (hρ : 1 ≤ ρ) : Pang.cN0 p q ≤ cN0R4 p q ((p - 1) * ρ) := by
  unfold Pang.cN0 cN0R4 Pang.cDmin cDminR4
  have h1 : p - 1 ≤ (p - 1) * ρ := Nat.le_mul_of_pos_right _ hρ
  have h2 : (p - 1) * (p - 1) ≤ (p - 1) * ((p - 1) * ρ) := Nat.mul_le_mul_left _ h1
  have : (q - 1) * (24 * (p - 1) + 8 * ((p - 1) * (p - 1)) + 2 * q + 1400) ≤
      (q - 1) * (72 * ((p - 1) * ρ) + 8 * ((p - 1) * ((p - 1) * ρ)) + 2 * q + 1400) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end

end C1

namespace SATurday.ProofComplexity
open TseitinPC

/-- **C1 exponential bound at exact size.**  On `padFam n` (exactly `n` vertices), for rank
`rho >= 1` with `cN0R4 p q ((p-1) rho) <= nP` where `nP = (n - 2624 q) / 2`, every `R_rho^p`
refutation of the Tseitin mod `q` formula has at least `2^(nP / cCR)` nodes, hence at least
`2^(n / (4 cCR))`. -/
theorem c1_tseitin_exp_exact (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) {n : ℕ} (hn : padFloor p q ≤ n) (b : Fin n → ZMod q) (ρ : ℕ) (hρ : 1 ≤ ρ)
    (hc : C1.cN0R4 p q ((p - 1) * ρ) ≤ (n - 2624 * q) / 2)
    (R : C1.RRefutation (tcnf (padFam n) q b) (tVars (padFam n) q) ρ p) :
    2 ^ (((n - 2624 * q) / 2) / C1.cCR p q ((p - 1) * ρ)) ≤ R.S ∧
      2 ^ (n / (4 * C1.cCR p q ((p - 1) * ρ))) ≤ R.S := by
  obtain ⟨h288, hmF, hF⟩ := padFloor_spec hn
  have hcN : Pang.cN0 p q ≤ (n - 2624 * q) / 2 := (C1.cN0_le_cN0R4 p q ρ hρ).trans hc
  have hno := padFam_no_pcd p hq hpq h288 (padP_arith hcN) b
  have hn0 : 0 < n := by omega
  have hF' := hF
  unfold padF tseitinFloor at hF'
  obtain ⟨c1, c2⟩ := padFam_card h288
  have v1 := card_tVars_ge (q := q) hn0 (padFam n)
  have v2 := Pang.card_tVars_le (q := q) (padFam n)
  have h1n : (n - 2624 * q) / 2 ≤ 2 * (tVars (padFam n) q).card := by omega
  have h2n : (tVars (padFam n) q).card ≤ 4 * ((n - 2624 * q) / 2) * q := by
    refine v2.trans ?_
    have : (padFam n).card ≤ 4 * ((n - 2624 * q) / 2) := by omega
    exact Nat.mul_le_mul_right _ this
  have hR := C1.exp_of_degree_R4 R rfl hρ hq hc h1n h2n
    (fun C hC => (padFam_clause_props h288 hq hC).2) (by
      intro h
      rcases h with h0 | hp
      · exact one_ne_zero h0
      · exact hno hp)
  refine ⟨hR, le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hR⟩
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (by omega)

/-- **C1 (bounded rank) at exact size.**  `p ∤ q` primes, `(κ+1) ε < 1`.  There is `N0` such that for
every `n ≥ N0` the graph `padFam n` has exactly `n` vertices, max degree `≤ 4`, is connected with
inverse expansion `328`, and for every charge `b` and every rank `1 ≤ ρ ≤ ε ln nP`,
`nP = (n - 2624 q) / 2`, every `R_ρ^p` refutation of `tcnf (padFam n) q b` has at least
`exp (nP ^ (1 - (κ+1) ε))` nodes. -/
theorem c1_main_exact (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q) (hpq : ¬ p ∣ q)
    (ε : ℝ) (hε : 0 < ε) (hεκ : (C1.kappa p q + 1) * ε < 1) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      (∀ v, degree (padFam n) v ≤ 4) ∧ (padFam n).IsConnected ∧
      HasExpansionInv (padFam n) (2 * mggF2CubK) ∧ ∀ b : Fin n → ZMod q,
      ∀ ρ : ℕ, 1 ≤ ρ → (ρ : ℝ) ≤ ε * Real.log (((n - 2624 * q) / 2 : ℕ) : ℝ) →
      ∀ R : C1.RRefutation (tcnf (padFam n) q b) (tVars (padFam n) q) ρ p,
        Real.exp ((((n - 2624 * q) / 2 : ℕ) : ℝ) ^ (1 - (C1.kappa p q + 1) * ε)) ≤ R.S := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨M₁, hM₁⟩ := C1.eventually_conditions p q hp (3 * ε) (by positivity)
  obtain ⟨M₂, hM₂⟩ := C1.eventually_conditions p q hp ε hε
  refine ⟨max (padFloor p q) (2624 * q + 2 * max M₁ M₂), fun n hn => ?_⟩
  have hnF : padFloor p q ≤ n := (le_max_left _ _).trans hn
  have hnM : 2624 * q + 2 * max M₁ M₂ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨h288, -, -⟩ := padFloor_spec hnF
  obtain ⟨hdeg, hconn, hexp⟩ := padFam_expander h288
  refine ⟨hdeg, hconn, hexp, fun b ρ hρ1 hρ R => ?_⟩
  set nP := (n - 2624 * q) / 2 with hnP
  have hnPM : max M₁ M₂ ≤ nP := by
    rw [hnP, Nat.le_div_iff_mul_le (by norm_num)]; omega
  obtain ⟨h2, hE1', hE2'⟩ := hM₁ nP ((le_max_left _ _).trans hnPM)
  obtain ⟨-, -, hE2⟩ := hM₂ nP ((le_max_right _ _).trans hnPM)
  have hL0 : 0 ≤ Real.log (nP : ℝ) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ nP := by exact_mod_cast h2
    linarith)
  have he : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hB : 1312 * (q - 1) * (72 + 8 * (p - 1)) ≤ 3 * C1.B0 p q := by
    unfold C1.B0
    have : 3 * (1312 * (q - 1) * (24 + 8 * (p - 1))) = 1312 * (q - 1) * (72 + 24 * (p - 1)) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (by omega)
  have hBR : ((1312 * (q - 1) * (72 + 8 * (p - 1)) : ℕ) : ℝ) ≤ 3 * (C1.B0 p q : ℝ) := by
    exact_mod_cast hB
  have hE1 : (C1.A0 q : ℝ) + C1.B0 p q * (((p : ℝ) - 1) * (ε * Real.log nP)) ≤ nP := by
    have h3 : (C1.B0 p q : ℝ) * (((p : ℝ) - 1) * (ε * Real.log nP)) ≤
        C1.B0 p q * (((p : ℝ) - 1) * (3 * ε * Real.log nP)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ he
      have : 0 ≤ ε * Real.log nP := by positivity
      linarith
    linarith
  obtain ⟨-, hex⟩ := C1.real_chain p q ρ nP hp hq ε hε hεκ hρ1 hρ h2 hE1 hE2
  have hc : C1.cN0R4 p q ((p - 1) * ρ) ≤ nP := by
    have hd : (((p - 1) * ρ : ℕ) : ℝ) ≤ ((p : ℝ) - 1) * (ε * Real.log nP) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      exact mul_le_mul_of_nonneg_left hρ he
    have : (C1.cN0R4 p q ((p - 1) * ρ) : ℝ) ≤ nP := by
      rw [C1.cN0R4_eq, Nat.cast_add, Nat.cast_mul]
      set B' : ℝ := ((1312 * (q - 1) * (72 + 8 * (p - 1)) : ℕ) : ℝ) with hB'
      have hB'0 : 0 ≤ B' := Nat.cast_nonneg _
      have hx : 0 ≤ ((p : ℝ) - 1) * (ε * Real.log nP) := mul_nonneg he (by positivity)
      have hd' : (((p - 1) * ρ : ℕ) : ℝ) ≤ ((p : ℝ) - 1) * (ε * Real.log nP) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
        exact mul_le_mul_of_nonneg_left hρ he
      have s1 : B' * (((p - 1) * ρ : ℕ) : ℝ) ≤ B' * (((p : ℝ) - 1) * (ε * Real.log nP)) :=
        mul_le_mul_of_nonneg_left hd' hB'0
      have s2 : B' * (((p : ℝ) - 1) * (ε * Real.log nP)) ≤
          3 * C1.B0 p q * (((p : ℝ) - 1) * (ε * Real.log nP)) :=
        mul_le_mul_of_nonneg_right hBR hx
      have s3 : (C1.B0 p q : ℝ) * (((p : ℝ) - 1) * (3 * ε * Real.log nP)) =
          3 * C1.B0 p q * (((p : ℝ) - 1) * (ε * Real.log nP)) := by ring
      linarith
    exact_mod_cast this
  have hS := (c1_tseitin_exp_exact p hq hpq hnF b ρ hρ1 hc R).1
  refine hex.trans ?_
  exact_mod_cast hS

end SATurday.ProofComplexity
