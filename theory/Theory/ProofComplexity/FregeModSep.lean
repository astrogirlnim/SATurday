import Theory.ProofComplexity.FregeModTseitin
import Theory.ProofComplexity.FregeModElim
import Theory.ProofComplexity.TseitinExplicit
import Theory.ProofComplexity.BKZRetract

/-!
# R4: clean bounds, the conditional separation, and link D

Follows `r4-pin-positive-report.md` ("Best next step") and the links table of
`r4-bkz-retract-report.md` (link D).

1. **Clean bound** (`tsLines_cub_le`, `tseitin_cubFam_frefutes_poly`): for a fixed prime `p`,
   `tsLines p n 3 (3 n) ≤ tsConst p * (n + 1)^3` and the refutations of `cubFam m` have
   `fSize ≤ tsSizeConst p * (n + 1)^4`, `n = 8 m^2`; polynomial in the `n^c` form
   (`frefutes_one_poly`).
2. **Conditional separation.** `BenSassonBD p` (a `def`, used only as a hypothesis, not proved):
   MOD-free bounded depth refutations of one-hot Tseitin mod `p` on `cubFam m` (charge
   `tseitinCharge1`) have super polynomial size.  Then `legacy_superpoly_of_benSassonBD`
   (via `FModElim.frefutes_elim_mod`), and unconditionally `frefutes_one_poly`; combined in
   `separation_of_benSassonBD`.  Also `benSassonBD_bdFregeLB`: the hypothesis gives the
   existing `FModElim.BDFregeLB p` on an explicit family (`sepFam`).
3. **Link D.** `cnfSize_tcnf_le` (size of the one-hot Tseitin CNF, `O(q^D n)` for degree `D`),
   `sepFam_props` (the explicit family has polynomial `cnfSize` and is unsatisfiable) and
   `ac0pFregeLB_of_rwphp`: `RwphpTseitinDegLB p q` and `RwphpSim p q` give `AC0pFregeLB p`.

No unfinished proofs and no axioms.  Known mathematics (textbook counting); bookkeeping only.
-/

open SATurday.ProofComplexity SATurday.ProofComplexity.TseitinPC FModTseitin FModPang Finset

namespace FModSep
open Classical

/-! ## 1. The clean polynomial bound -/

theorem combC_le (p N : ℕ) : combC p N ≤ 2000 * (p + 1) ^ 3 * (N + 1) ^ 2 := by
  simp only [combC, scaleC, addC, permC, zeroC]
  ring_nf
  nlinarith [Nat.zero_le (p*N), Nat.zero_le (p*p*N), Nat.zero_le (p*p*p*N), Nat.zero_le (p*p*p*N*N),Nat.zero_le (p*p*p), Nat.zero_le (N*N), Nat.zero_le (p*p*N*N), Nat.zero_le (p*N*N),  Nat.zero_le (p*p), Nat.zero_le (N*p*p), Nat.zero_le (p*p*p*N*N)]

theorem vtxC_three_le (p N : ℕ) : vtxC p 3 N ≤ 100 * (p + 1) ^ 4 * (N + 1) := by
  simp only [vtxC, treeC, leafC]
  ring_nf
  nlinarith [Nat.zero_le (p*N), Nat.zero_le (p*p*N), Nat.zero_le (p*p*p*N), Nat.zero_le (p*p*p*p*N),Nat.zero_le (p*p*p), Nat.zero_le (p*p*p*p), Nat.zero_le (p*p)]

theorem tsN_cub_succ_le (p n : ℕ) : tsN p (3 * n) + 1 ≤ 6 * (p + 1) ^ 3 * (n + 1) := by
  simp only [tsN]
  nlinarith [Nat.zero_le (p*n), Nat.zero_le (p*p*n), Nat.zero_le (p*p*p*n), Nat.zero_le (p*p*p), Nat.zero_le (p*p), Nat.zero_le (p*n*n), Nat.zero_le (n*n)]

/-- Clean constant of the positive control. -/
def tsConst (p : ℕ) : ℕ := 80000 * (p + 1) ^ 10

theorem tsLines_cub_le (p n : ℕ) : tsLines p n 3 (3 * n) ≤ tsConst p * (n + 1) ^ 3 := by
  set N := tsN p (3 * n) with hN
  have h1 := combC_le p N
  have h2 := vtxC_three_le p N
  have h3 := tsN_cub_succ_le p n
  rw [← hN] at h3
  have hx : 1 ≤ (p + 1) := by omega
  have hy : 1 ≤ (N + 1) := by omega
  have hpow3 : (p+1)^3 ≤ (p+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hy2 : N + 1 ≤ (N+1)^2 := by nlinarith
  have hper : vtxC p 3 N + combC p N + 6 ≤ 2200 * (p + 1) ^ 4 * (N + 1) ^ 2 := by
    have a : 100 * (p + 1) ^ 4 * (N + 1) ≤ 100 * (p + 1) ^ 4 * (N + 1) ^ 2 :=
      Nat.mul_le_mul_left _ hy2
    have b : 2000 * (p + 1) ^ 3 * (N + 1) ^ 2 ≤ 2000 * (p + 1) ^ 4 * (N + 1) ^ 2 := by gcongr
    have c : 1 ≤ (p+1)^4 * (N+1)^2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have hsq : (N + 1) ^ 2 ≤ 36 * (p + 1) ^ 6 * (n + 1) ^ 2 := by
    calc (N+1)^2 ≤ (6 * (p + 1) ^ 3 * (n + 1))^2 := Nat.pow_le_pow_left h3 2
      _ = 36 * (p + 1) ^ 6 * (n + 1) ^ 2 := by ring
  have hn : n ≤ n + 1 := by omega
  have h5 : 5 ≤ 5 * ((p+1)^10 * (n+1)^3) := by
    have : 1 ≤ (p+1)^10 * (n+1)^3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  unfold tsLines tsConst
  rw [← hN]
  calc n * (vtxC p 3 N + combC p N + 6) + 5
      ≤ n * (2200 * (p + 1) ^ 4 * (36 * (p + 1) ^ 6 * (n + 1) ^ 2)) + 5 := by
        gcongr
        exact hper.trans (by gcongr)
    _ ≤ (n+1) * (2200 * (p + 1) ^ 4 * (36 * (p + 1) ^ 6 * (n + 1) ^ 2)) + 5 * ((p+1)^10 * (n+1)^3) := by
        gcongr
    _ ≤ 80000 * (p + 1) ^ 10 * (n + 1) ^ 3 := by nlinarith [Nat.zero_le ((p+1)^10 * (n+1)^3)]

/-- Clean constant of the size bound (`tsConst p * 648 * (p+1)^5`). -/
def tsSizeConst (p : ℕ) : ℕ := 51840000 * (p + 1) ^ 15

theorem tsSize_factor_le (p n : ℕ) :
    (2 * p + 9) * (tsN p (3 * n) + 2 * p + 12) ≤ 648 * (p + 1) ^ 5 * (n + 1) := by
  have h3 := tsN_cub_succ_le p n
  have h1 : (2 * p + 9) ≤ 9 * (p + 1) := by omega
  have h2 : tsN p (3 * n) + 2 * p + 12 ≤ 12 * (p + 1) * (tsN p (3 * n) + 1) := by nlinarith
  calc (2 * p + 9) * (tsN p (3 * n) + 2 * p + 12)
      ≤ (9 * (p + 1)) * (12 * (p + 1) * (tsN p (3 * n) + 1)) := Nat.mul_le_mul h1 h2
    _ ≤ (9 * (p + 1)) * (12 * (p + 1) * (6 * (p + 1) ^ 3 * (n + 1))) := by gcongr
    _ = 648 * (p + 1) ^ 5 * (n + 1) := by ring

/-- **Clean form of the positive control for `cubFam`.**  For a fixed prime `p`, `n = 8 m^2`
and `m ≥ 6`: depth 1 `FRefutes p` refutations with at most `80000 (p+1)^10 (n+1)^3` lines and
`fSize ≤ 51840000 (p+1)^15 (n+1)^4`. -/
theorem tseitin_cubFam_frefutes_poly {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : mggInformativeFloor ≤ m) :
    ∃ L, FRefutes p 1 (tcnf (cubFam m) p (tseitinCharge1 (m * m * 8) p)) L ∧
      L.length ≤ tsConst p * (m * m * 8 + 1) ^ 3 ∧
      fSize L ≤ tsSizeConst p * (m * m * 8 + 1) ^ 4 := by
  obtain ⟨L, hL, h1, h2⟩ := tseitin_cubFam_frefutes (p := p) hm
  refine ⟨L, hL, h1.trans (tsLines_cub_le p _), h2.trans ?_⟩
  have hl := tsLines_cub_le p (m * m * 8)
  have hf := tsSize_factor_le p (m * m * 8)
  calc _ ≤ (tsConst p * (m * m * 8 + 1) ^ 3) * (648 * (p + 1) ^ 5 * (m * m * 8 + 1)) :=
        Nat.mul_le_mul hl hf
    _ = tsSizeConst p * (m * m * 8 + 1) ^ 4 := by unfold tsConst tsSizeConst; ring

/-- Polynomial size in the `n^c` form: for large `m`, `n = 8 m^2`, a depth 1 refutation of size at
most `n^5`. -/
theorem frefutes_one_poly {p : ℕ} [Fact p.Prime] :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      ∃ L, FRefutes p 1 (tcnf (cubFam m) p (tseitinCharge1 (m * m * 8) p)) L ∧
        fSize L ≤ (m * m * 8) ^ 5 := by
  refine ⟨max mggInformativeFloor (16 * tsSizeConst p), fun m hm => ?_⟩
  have hm6 : mggInformativeFloor ≤ m := le_trans (le_max_left _ _) hm
  have hmS : 16 * tsSizeConst p ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨L, hL, -, hs⟩ := tseitin_cubFam_frefutes_poly (p := p) hm6
  refine ⟨L, hL, hs.trans ?_⟩
  have hn : m ≤ m * m * 8 := by nlinarith [Nat.zero_le m]
  have hn1 : 1 ≤ m * m * 8 := by unfold mggInformativeFloor at hm6; nlinarith
  generalize m * m * 8 = N at hn hn1 hs ⊢
  generalize tsSizeConst p = S at hmS hs ⊢
  have h2 : (N + 1) ≤ 2 * N := by omega
  calc S * (N + 1) ^ 4
      ≤ S * (2 * N) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4)
    _ = (16 * S) * N ^ 4 := by ring
    _ ≤ N * N ^ 4 := Nat.mul_le_mul (hmS.trans hn) le_rfl
    _ = N ^ 5 := by ring

/-! ## 2. The conditional separation -/

open FModElim in
/-- **The Ben-Sasson type hypothesis** (not proved here; a `def` used only as a hypothesis).
MOD-free depth `d` refutations of one-hot Tseitin mod `p` on the cubic expanders `cubFam m`
(charge `tseitinCharge1`, `n = 8 m^2` vertices) have size above every `n^c`, for all large `m`.
This is the shape of `FModElim.BDFregeLB` restricted to this family (Ben-Sasson: bounded depth
Frege needs exponential size for Tseitin mod `p` on expanders, `p` prime; not formalized). -/
def BenSassonBD (p : ℕ) [NeZero p] : Prop :=
  ∀ d c : ℕ, ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ L : List Seq,
    FRefutes p d (tcnf (cubFam m) p (tseitinCharge1 (m * m * 8) p)) L →
    (∀ T ∈ L, ∀ ψ ∈ T.1 ++ T.2, FModElim.noMod ψ = true) → (m * m * 8) ^ c < fSize L

/-- **Legacy calculus has no polynomial size refutations, from the Ben-Sasson hypothesis.**
For every depth `d` and exponent `c`, large `m`: every `FRefutesLegacy p d` refutation of the
Tseitin family has size above `n^c`.  Proof: `FModElim.frefutes_elim_mod` turns a legacy
refutation into a MOD-free one at quadratic cost. -/
theorem legacy_superpoly_of_benSassonBD (p : ℕ) [Fact p.Prime] [NeZero p] (h : BenSassonBD p)
    (d c : ℕ) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ L : List Seq,
      FRefutesLegacy p d (tcnf (cubFam m) p (tseitinCharge1 (m * m * 8) p)) L →
      (m * m * 8) ^ c < fSize L := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨m0, hm0⟩ := h d (2 * c + 7)
  refine ⟨max m0 2, fun m hm L hL => ?_⟩
  obtain ⟨L', hL', hmod, -, hs⟩ := FModElim.frefutes_elim_mod hp hL
  have hlt := hm0 m (le_of_max_le_left hm) L' hL' hmod
  by_contra hle
  have hle : fSize L ≤ (m * m * 8) ^ c := Nat.not_lt.1 hle
  have hm2 : 2 ≤ m := le_of_max_le_right hm
  have hn2 : 2 ≤ m * m * 8 := by nlinarith
  have h7 : 81 < (m * m * 8) ^ 7 := by
    calc 81 < 2 ^ 7 := by norm_num
      _ ≤ (m * m * 8) ^ 7 := Nat.pow_le_pow_left hn2 7
  have hsq : fSize L ^ 2 ≤ ((m * m * 8) ^ c) ^ 2 := Nat.pow_le_pow_left hle 2
  have hpos : 0 < ((m * m * 8) ^ c) ^ 2 := by positivity
  have hbig : 81 * fSize L ^ 2 < (m * m * 8) ^ (2 * c + 7) :=
    calc 81 * fSize L ^ 2 ≤ 81 * ((m * m * 8) ^ c) ^ 2 := Nat.mul_le_mul_left 81 hsq
      _ < (m * m * 8) ^ 7 * ((m * m * 8) ^ c) ^ 2 := Nat.mul_lt_mul_of_pos_right h7 hpos
      _ = (m * m * 8) ^ (2 * c + 7) := by ring
  omega

/-- No polynomial size family of legacy refutations: for every depth `d` and exponent `c`, it is
false that all `m ≥ m1` have a legacy refutation of size at most `n^c`. -/
theorem legacy_no_poly_family (p : ℕ) [Fact p.Prime] [NeZero p] (h : BenSassonBD p) (d c : ℕ) :
    ¬ ∃ m1 : ℕ, ∀ m : ℕ, m1 ≤ m →
      ∃ L, FRefutesLegacy p d (tcnf (cubFam m) p (tseitinCharge1 (m * m * 8) p)) L ∧
        fSize L ≤ (m * m * 8) ^ c := by
  rintro ⟨m1, hm1⟩
  obtain ⟨m0, hm0⟩ := legacy_superpoly_of_benSassonBD p h d c
  obtain ⟨L, hL, hs⟩ := hm1 (max m1 m0) (le_max_left _ _)
  exact absurd (hm0 _ (le_max_right _ _) L hL) (Nat.not_lt.2 hs)

/-- **Conditional separation.**  Under `BenSassonBD p`, on the one-hot Tseitin family mod `p` over
`cubFam m`: (a) the repaired calculus `FRefutes p 1` has refutations of size at most `n^5` for
all large `m` (unconditional, `frefutes_one_poly`); (b) for every depth `d` the legacy calculus
`FRefutesLegacy p d` has no polynomial size family of refutations. -/
theorem separation_of_benSassonBD (p : ℕ) [Fact p.Prime] [NeZero p] (h : BenSassonBD p) :
    (∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      ∃ L, FRefutes p 1 (tcnf (cubFam m) p (tseitinCharge1 (m * m * 8) p)) L ∧
        fSize L ≤ (m * m * 8) ^ 5) ∧
    ∀ d c : ℕ, ¬ ∃ m1 : ℕ, ∀ m : ℕ, m1 ≤ m →
      ∃ L, FRefutesLegacy p d (tcnf (cubFam m) p (tseitinCharge1 (m * m * 8) p)) L ∧
        fSize L ≤ (m * m * 8) ^ c :=
  ⟨frefutes_one_poly, legacy_no_poly_family p h⟩

/-! ## 3. Link D: the Tseitin CNF is polynomial -/

theorem cnfSize_union_le (A B : CNF) : cnfSize (A ∪ B) ≤ cnfSize A + cnfSize B := by
  unfold cnfSize
  have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun C : Clause => C.card)
  omega

theorem cnfSize_tcnf_le {n : ℕ} (G : FinGraph n) (q : ℕ) [NeZero q] (b : Fin n → ZMod q) (D : ℕ)
    (hD : ∀ v, (incE G v).card ≤ D) :
    cnfSize (tcnf G q b) ≤ G.card * q + 2 * (G.card * (q * q)) + n * q ^ D * D := by
  unfold tcnf
  refine (cnfSize_union_le _ _).trans ?_
  have h12 := cnfSize_union_le (univ.image (aloC G q))
    (((univ ×ˢ (range q ×ˢ range q)).filter (fun x : G × ℕ × ℕ => x.2.1 ≠ x.2.2)).image
      (fun x => amoC G x.1 x.2.1 x.2.2))
  have h1 : cnfSize (univ.image (aloC G q)) ≤ G.card * q := by
    unfold cnfSize
    calc _ ≤ ∑ e : G, (aloC G q e).card := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ e : G, q := Finset.sum_le_sum fun e _ => by
          unfold aloC; exact card_image_le.trans (by simp)
      _ = G.card * q := by simp
  have h2 : cnfSize (((univ ×ˢ (range q ×ˢ range q)).filter
      (fun x : G × ℕ × ℕ => x.2.1 ≠ x.2.2)).image (fun x => amoC G x.1 x.2.1 x.2.2)) ≤
      2 * (G.card * (q * q)) := by
    unfold cnfSize
    calc _ ≤ ∑ x ∈ (univ ×ˢ (range q ×ˢ range q)).filter
          (fun x : G × ℕ × ℕ => x.2.1 ≠ x.2.2), (amoC G x.1 x.2.1 x.2.2).card :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ x ∈ (univ ×ˢ (range q ×ˢ range q)).filter
          (fun x : G × ℕ × ℕ => x.2.1 ≠ x.2.2), 2 := Finset.sum_le_sum fun x _ => by
          unfold amoC; exact Finset.card_le_two
      _ ≤ ∑ x ∈ (univ ×ˢ (range q ×ˢ range q) : Finset (G × ℕ × ℕ)), 2 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * (G.card * (q * q)) := by simp [Finset.card_product]; ring
  have h3 : cnfSize (((univ ×ˢ univ).filter
      (fun x : Fin n × (G → ZMod q) => netAt G q x.1 x.2 ≠ b x.1)).image
      (fun x => vC G q x.1 x.2)) ≤ n * q ^ D * D := by
    let A : Fin n → Finset (G → ZMod q) := fun v =>
      Fintype.piFinset (fun e : G => if e ∈ incE G v then (univ : Finset (ZMod q)) else {0})
    have hA : ∀ v, (A v).card ≤ q ^ D := by
      intro v
      simp only [A, Fintype.card_piFinset]
      have : ∏ e : G, (if e ∈ incE G v then (univ : Finset (ZMod q)) else {0}).card =
          ∏ e : G, (if e ∈ incE G v then q else 1) := by
        refine Finset.prod_congr rfl fun e _ => ?_
        split_ifs <;> simp [ZMod.card]
      rw [this, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have : (univ.filter fun e : G => e ∈ incE G v) = incE G v := by
        ext e; simp
      rw [this]
      exact Nat.pow_le_pow_right (NeZero.pos q) (hD v)
    have hsub : ((univ ×ˢ univ).filter
      (fun x : Fin n × (G → ZMod q) => netAt G q x.1 x.2 ≠ b x.1)).image
      (fun x => vC G q x.1 x.2) ⊆ (univ.sigma A).image (fun x => vC G q x.1 x.2) := by
      intro C hC
      obtain ⟨⟨v, α⟩, -, rfl⟩ := Finset.mem_image.1 hC
      refine Finset.mem_image.2 ⟨⟨v, fun e => if e ∈ incE G v then α e else 0⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, mem_univ, true_and, A, Fintype.mem_piFinset]
        intro e
        by_cases h : e ∈ incE G v <;> simp [h]
      · unfold vC
        exact Finset.image_congr (fun e he => by
          have he' : e ∈ incE G v := by simpa using he
          simp [he'])
    unfold cnfSize
    calc _ ≤ ∑ C ∈ (univ.sigma A).image (fun x => vC G q x.1 x.2), C.card :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ x ∈ univ.sigma A, (vC G q x.1 x.2).card :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ x ∈ univ.sigma A, D := Finset.sum_le_sum fun x _ => by
          unfold vC; exact card_image_le.trans (hD x.1)
      _ = (∑ v : Fin n, (A v).card) * D := by
          rw [Finset.sum_const, Finset.card_sigma, smul_eq_mul]
      _ ≤ (∑ v : Fin n, q ^ D) * D := Nat.mul_le_mul_right _ (Finset.sum_le_sum fun v _ => hA v)
      _ = n * q ^ D * D := by simp
  omega


/-- The explicit family: a trivially unsatisfiable CNF at index `0` (so `cnfSize ≤ (0 + 1)^c0`),
and one-hot Tseitin mod `q` on `cubFam (k + 6)` with charge `tseitinCharge1` otherwise. -/
noncomputable def sepFam (q : ℕ) [NeZero q] (k : ℕ) : CNF :=
  if k = 0 then {∅} else
    tcnf (cubFam (k + mggInformativeFloor)) q
      (tseitinCharge1 ((k + mggInformativeFloor) * (k + mggInformativeFloor) * 8) q)

theorem sepFam_of_pos (q : ℕ) [NeZero q] {k : ℕ} (hk : k ≠ 0) :
    sepFam q k = tcnf (cubFam (k + mggInformativeFloor)) q
      (tseitinCharge1 ((k + mggInformativeFloor) * (k + mggInformativeFloor) * 8) q) := by
  simp [sepFam, hk]

/-- The explicit family is polynomial in size and unsatisfiable. -/
theorem sepFam_props (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (∃ c0 : ℕ, ∀ k, cnfSize (sepFam q k) ≤ (k + 1) ^ c0) ∧ ∀ k, ¬ Satisfiable (sepFam q k) := by
  refine ⟨⟨288 * (3 * q + 6 * (q * q) + 3 * q ^ 3) + 2, fun k => ?_⟩, fun k => ?_⟩
  · by_cases hk : k = 0
    · subst hk; simp [sepFam, cnfSize]
    · rw [sepFam_of_pos q hk]
      set m := k + mggInformativeFloor with hm
      have hm6 : mggInformativeFloor ≤ m := by omega
      obtain ⟨hreg, -, -⟩ := cubFam_props hm6
      have hE := Pang.card_G_le hreg
      have hdeg : ∀ v, (incE (cubFam m) v).card ≤ 3 := fun v => (card_incE_le v).trans (hreg v).le
      have h := cnfSize_tcnf_le (cubFam m) q (tseitinCharge1 (m * m * 8) q) 3 hdeg
      set K := 3 * q + 6 * (q * q) + 3 * q ^ 3 with hK
      have h1 : cnfSize (tcnf (cubFam m) q (tseitinCharge1 (m * m * 8) q)) ≤ (m * m * 8) * K := by
        have : (cubFam m).card * q + 2 * ((cubFam m).card * (q * q)) + m * m * 8 * q ^ 3 * 3 ≤
            (m * m * 8) * K := by
          rw [hK]
          have := Nat.mul_le_mul_right (q + 2 * (q * q)) hE
          nlinarith
        omega
      have h2 : (m * m * 8) * K ≤ 288 * K * (k + 1) ^ 2 := by
        have : m * m * 8 ≤ 288 * (k + 1) ^ 2 := by
          have : m ≤ 6 * (k + 1) := by unfold mggInformativeFloor at hm; omega
          nlinarith
        calc (m * m * 8) * K ≤ (288 * (k + 1) ^ 2) * K := Nat.mul_le_mul_right _ this
          _ = _ := by ring
      have hk2 : 2 ≤ k + 1 := by omega
      have h3 : 288 * K < 2 ^ (288 * K) := Nat.lt_two_pow_self
      have h4 : 2 ^ (288 * K) ≤ (k + 1) ^ (288 * K) := Nat.pow_le_pow_left hk2 _
      calc cnfSize _ ≤ 288 * K * (k + 1) ^ 2 := h1.trans h2
        _ ≤ (k + 1) ^ (288 * K) * (k + 1) ^ 2 := Nat.mul_le_mul_right _ (h3.le.trans h4)
        _ = (k + 1) ^ (288 * K + 2) := by ring
  · by_cases hk : k = 0
    · subst hk
      rintro ⟨a, ha⟩
      obtain ⟨l, hl⟩ := ha ∅ (by simp [sepFam])
      simp at hl
    · rw [sepFam_of_pos q hk]
      exact tcnf_charge1_unsat (by positivity) _ q hq

/-- Transfer of a lower bound on the `m`-indexed Tseitin family to the explicit family `sepFam`
indexed by `k`. -/
theorem sepFam_lb {q : ℕ} [NeZero q] {R : ℕ → CNF → List Seq → Prop}
    (h : ∀ d c : ℕ, ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ L : List Seq,
      R d (tcnf (cubFam m) q (tseitinCharge1 (m * m * 8) q)) L → (m * m * 8) ^ c < fSize L)
    (d c : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ L, R d (sepFam q n) L → n ^ c < fSize L := by
  obtain ⟨m0, hm0⟩ := h d c
  refine ⟨max 1 m0, fun n hn L hL => ?_⟩
  have hn1 : n ≠ 0 := by have := le_of_max_le_left hn; omega
  have hm0n : m0 ≤ n + mggInformativeFloor := by have := le_of_max_le_right hn; omega
  rw [sepFam_of_pos q hn1] at hL
  have := hm0 _ hm0n L hL
  refine lt_of_le_of_lt (Nat.pow_le_pow_left ?_ c) this
  nlinarith

/-- **The Ben-Sasson hypothesis gives `FModElim.BDFregeLB p`** (on the family `sepFam p`). -/
theorem benSassonBD_bdFregeLB (p : ℕ) [Fact p.Prime] [NeZero p] (h : BenSassonBD p) :
    FModElim.BDFregeLB p := by
  have hp := sepFam_props p (Fact.out : p.Prime).two_le
  refine ⟨sepFam p, hp.1, hp.2, fun d c => ?_⟩
  obtain ⟨N, hN⟩ := sepFam_lb (q := p)
    (R := fun d F L => FRefutes p d F L ∧ ∀ T ∈ L, ∀ ψ ∈ T.1 ++ T.2, FModElim.noMod ψ = true)
    (fun d c => by
      obtain ⟨m0, hm0⟩ := h d c
      exact ⟨m0, fun m hm L hL => hm0 m hm L hL.1 hL.2⟩) d c
  exact ⟨N, fun n hn L hL hm => hN n hn L ⟨hL, hm⟩⟩

/-- **Link D, closed in Lean.**  The degree statement `BKZ.RwphpTseitinDegLB p q` and the
simulation `BKZ.RwphpSim p q` (both hypotheses; neither is proved) give `AC0pFregeLB p`, on the
explicit family `sepFam q` of one-hot Tseitin mod `q` formulas (polynomial `cnfSize`,
unsatisfiable, `sepFam_props`).  Since `AC0pFregeLB p` is the target `r4_target`, this reduces
R4 to the two hypotheses. -/
theorem ac0pFregeLB_of_rwphp (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hLB : BKZ.RwphpTseitinDegLB p q) (hsim : BKZ.RwphpSim p q) : AC0pFregeLB p := by
  have hp := sepFam_props q hq
  refine ⟨sepFam q, hp.1, hp.2, fun d c => ?_⟩
  exact sepFam_lb (q := q) (R := fun d F L => FRefutes p d F L)
    (fun d c => by
      obtain ⟨m0, hm0⟩ := BKZ.tseitin_superpoly_of_rwphp p hLB hsim d c
      exact ⟨m0, fun m hm L hL => hm0 m hm _ L hL⟩) d c

end FModSep
