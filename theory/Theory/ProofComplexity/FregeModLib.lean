import Theory.ProofComplexity.AC0pFrege

/-!
# MOD-gate arithmetic in the repaired AC0[p] Frege calculus `FStep`

Polynomial-size, bounded-depth derivations, in the repaired calculus `FStep` (AC0pFrege.lean), of
the basic facts about `MOD_p` gates (`p > 0`; `m = |l|`, `m' = |l'|`):

| lemma | sequent | lines at most |
|---|---|---|
| `mod_congr` | `MOD_r(l) ⊢ MOD_{r'}(l)`, `r ≡ r'` | `17 (m + 1)` |
| `mod_add` | `MOD_r(l), MOD_s(l') ⊢ MOD_u(l ++ l')`, `u ≡ r + s` | `p (19 m + 2) + 34 m + 17 m' + 40` |
| `mod_split` | `MOD_r(l ++ l'), MOD_s(l) ⊢ MOD_t(l')`, `s + t ≡ r` | same as `mod_add` |
| `mod_perm` | `MOD_r(l) ⊢ MOD_r(l')`, `l ~ l'` | `100 p (m + 1)² + 34 m + 40` |
| `mod_insert` | `MOD_r(l) ⊢ MOD_r(φ^p ++ l)` | `p (19 p + 2) + 42 p + 17 m + 50` |
| `mod_delete` | `MOD_r(φ^p ++ l) ⊢ MOD_r(l)` | same as `mod_insert` |
| `mod_scale` | `MOD_r(l) ⊢ MOD_{c r}(l^c)` (`c` copies of `l`) | `2 + c (p (19 m + 2) + 17 (c + 2)(m + 1) + 43)` |
| `mod_cases` | `⊢ MOD_0(l), …, MOD_{p-1}(l)` | `2 + m (10 p + 5)` |
| `mod_cases_or` | `⊢ OR(MOD_0(l), …, MOD_{p-1}(l))` | `2 + m (10 p + 5) + 2 p + 1` |

Bookkeeping.  `FModLib.DB p F b H n T`: there is a list `L` of at most `n` sequents, each an
`FStep` inference from the hypotheses `H` and the earlier lines of `L`, each with at most `b.k`
formulas of depth at most `b.d` and size at most `b.w`, and every sequent of `T` is in `H ++ L`.
`FModLib.db_proof` turns `DB p F b [] n [S]` into an `FProof p F L` with `S ∈ L`,
`FDepthLe b.d L`, `L.length ≤ n` and `fSize L ≤ n * (b.k * b.w)`.  So every lemma is a statement
about `FProof`/`FStep` derivations, with explicit line count, depth and size.

Depth and width.  Each lemma's hypotheses only ask that the `MOD` gates of its statement (and
their arguments) satisfy the bound `b` (`Good b`); every line of the derivation consists of `MOD`
gates over sublists or permutations of the argument lists and of the arguments themselves, so the
depth is `1 + max depth of the arguments` (the depth of the `MOD` gates in the statement), except
`mod_cases_or`, which needs one more `OR` level, and formula sizes are at most the size of the
largest gate.  Lines have at most `5` formulas, except `mod_cases` (`2 p + 1`).  Hence `fSize` is
at most (lines) × 5 × (size of the largest gate).

The derivations need sharing (dag-like proofs): the step for `φ :: t` uses the statement for `t`
at two residues, so all `p` residues are derived together (`db_family`); a tree-like expansion
would be exponential.  These are standard facts about AC0[p] Frege, and the constructions are the
textbook ones; nothing here is new mathematics.  What is new is only that they are checked for this
repository's pinned calculus, with explicit bounds.
-/

namespace SATurday.ProofComplexity

namespace FModLib

open Fm

/-! ## Size and depth of `MOD` gates -/

/-- Sum of the sizes of a list of formulas. -/
def sizeL (l : List Fm) : ℕ := (l.map Fm.size).sum

/-- Maximum depth of a list of formulas. -/
def depthL (l : List Fm) : ℕ := (l.map Fm.depth).foldr max 0

theorem size_mod (r : ℕ) (l : List Fm) : (Fm.mod r l).size = sizeL l + 1 := by
  rw [Fm.size]; congr 1
  have := Fm.attach_map l Fm.size
  simp only at this
  rw [this]; rfl

theorem depth_mod (r : ℕ) (l : List Fm) : (Fm.mod r l).depth = depthL l + 1 := by
  rw [Fm.depth]; congr 1
  have := Fm.attach_map l Fm.depth
  simp only at this
  rw [this]; rfl

theorem size_or (l : List Fm) : (Fm.or l).size = sizeL l + 1 := by
  rw [Fm.size]; congr 1
  have := Fm.attach_map l Fm.size
  simp only at this
  rw [this]; rfl

theorem depth_or (l : List Fm) : (Fm.or l).depth = depthL l + 1 := by
  rw [Fm.depth]; congr 1
  have := Fm.attach_map l Fm.depth
  simp only at this
  rw [this]; rfl

theorem sizeL_cons (φ : Fm) (l : List Fm) : sizeL (φ :: l) = φ.size + sizeL l := by
  simp [sizeL]

theorem sizeL_append (l l' : List Fm) : sizeL (l ++ l') = sizeL l + sizeL l' := by
  simp [sizeL]

theorem depthL_cons (φ : Fm) (l : List Fm) : depthL (φ :: l) = max φ.depth (depthL l) := by
  simp [depthL]

theorem sizeL_sublist {l l' : List Fm} (h : List.Sublist l l') : sizeL l ≤ sizeL l' := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [sizeL_cons]; omega
  | cons_cons a _ ih => rw [sizeL_cons, sizeL_cons]; omega

theorem depthL_sublist {l l' : List Fm} (h : List.Sublist l l') : depthL l ≤ depthL l' := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [depthL_cons]; omega
  | cons_cons a _ ih => rw [depthL_cons, depthL_cons]; omega

theorem size_le_sizeL {φ : Fm} {l : List Fm} (h : φ ∈ l) : φ.size ≤ sizeL l := by
  have := sizeL_sublist (List.singleton_sublist.2 h)
  simpa [sizeL] using this

theorem depth_le_depthL {φ : Fm} {l : List Fm} (h : φ ∈ l) : φ.depth ≤ depthL l := by
  have := depthL_sublist (List.singleton_sublist.2 h)
  simpa [depthL] using this

theorem sizeL_perm {l l' : List Fm} (h : l.Perm l') : sizeL l = sizeL l' := by
  unfold sizeL; exact (h.map _).sum_eq

theorem depthL_perm {l l' : List Fm} (h : l.Perm l') : depthL l = depthL l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [depthL_cons, depthL_cons, ih]
  | swap x y l => simp only [depthL_cons]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-! ## Bounded relative derivations -/

/-- Bounds on the lines of a derivation: depth `d`, formula size `w`, at most `k` formulas. -/
structure Bd where
  d : ℕ
  w : ℕ
  k : ℕ

/-- A formula within the depth and size bounds. -/
structure Good (b : Bd) (φ : Fm) : Prop where
  dep : φ.depth ≤ b.d
  sz : φ.size ≤ b.w

/-- A sequent within the bounds. -/
def Ok (b : Bd) (S : Seq) : Prop := S.1.length + S.2.length ≤ b.k ∧ ∀ φ ∈ S.1 ++ S.2, Good b φ

/-- Relative bounded derivation: `T` is derivable from the hypotheses `H` with at most `n` new
lines, each an `FStep` inference from `H` and earlier new lines, and each within `b`. -/
def DB (p : ℕ) (F : CNF) (b : Bd) (H : List Seq) (n : ℕ) (T : List Seq) : Prop :=
  ∃ L : List Seq, (∀ i (hi : i < L.length), FStep p F (H ++ L.take i) (L.get ⟨i, hi⟩)) ∧
    L.length ≤ n ∧ (∀ S ∈ L, Ok b S) ∧ ∀ S ∈ T, S ∈ H ++ L

variable {p : ℕ} {F : CNF} {b : Bd}

theorem db_mono {H H' : List Seq} {n n' : ℕ} {T T' : List Seq} (h : DB p F b H n T)
    (hn : n ≤ n') (hT : ∀ S ∈ T', S ∈ T) (hH : ∀ S ∈ H, S ∈ H') : DB p F b H' n' T' := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  refine ⟨L, fun i hi => fstep_mono (fun S hS => ?_) (h1 i hi), by omega, h3, fun S hS => ?_⟩
  · rcases List.mem_append.1 hS with h | h
    · exact List.mem_append_left _ (hH S h)
    · exact List.mem_append_right _ h
  · rcases List.mem_append.1 (h4 S (hT S hS)) with h | h
    · exact List.mem_append_left _ (hH S h)
    · exact List.mem_append_right _ h

theorem db_hyp {H T : List Seq} (h : ∀ S ∈ T, S ∈ H) : DB p F b H 0 T :=
  ⟨[], fun i hi => by simp at hi, le_rfl, by simp, fun S hS => List.mem_append_left _ (h S hS)⟩

theorem db_seq {H T1 T2 : List Seq} {n1 n2 : ℕ} (h1 : DB p F b H n1 T1)
    (h2 : DB p F b (H ++ T1) n2 T2) : DB p F b H (n1 + n2) (T1 ++ T2) := by
  obtain ⟨L1, a1, b1, c1, d1⟩ := h1
  obtain ⟨L2, a2, b2, c2, d2⟩ := h2
  have hT1 : ∀ S ∈ H ++ T1, S ∈ H ++ L1 := by
    intro S hS
    rcases List.mem_append.1 hS with h | h
    · exact List.mem_append_left _ h
    · exact d1 S h
  refine ⟨L1 ++ L2, fun i hi => ?_, by simp; omega, ?_, ?_⟩
  · by_cases hi1 : i < L1.length
    · have e : (L1 ++ L2).get ⟨i, hi⟩ = L1.get ⟨i, hi1⟩ := by
        simp [List.getElem_append_left hi1]
      rw [e]
      refine fstep_mono (fun T hT => ?_) (a1 i hi1)
      rw [List.take_append_of_le_length hi1.le]; exact hT
    · have hi2 : i - L1.length < L2.length := by simp at hi; omega
      have e : (L1 ++ L2).get ⟨i, hi⟩ = L2.get ⟨i - L1.length, hi2⟩ := by
        simp [List.getElem_append_right (Nat.le_of_not_lt hi1)]
      rw [e]
      refine fstep_mono (fun T hT => ?_) (a2 _ hi2)
      rw [List.take_append, List.take_of_length_le (by omega)]
      rcases List.mem_append.1 hT with h | h
      · rcases List.mem_append.1 (hT1 T h) with h' | h'
        · exact List.mem_append_left _ h'
        · exact List.mem_append_right _ (List.mem_append_left _ h')
      · exact List.mem_append_right _ (List.mem_append_right _ h)
  · intro S hS
    rcases List.mem_append.1 hS with h | h
    · exact c1 S h
    · exact c2 S h
  · intro S hS
    rcases List.mem_append.1 hS with h | h
    · rcases List.mem_append.1 (d1 S h) with h' | h'
      · exact List.mem_append_left _ h'
      · exact List.mem_append_right _ (List.mem_append_left _ h')
    · rcases List.mem_append.1 (d2 S h) with h' | h'
      · rcases List.mem_append.1 (hT1 S h') with h'' | h''
        · exact List.mem_append_left _ h''
        · exact List.mem_append_right _ (List.mem_append_left _ h'')
      · exact List.mem_append_right _ (List.mem_append_right _ h')

/-- Sequential composition, keeping only the second targets; the second stage may use any
hypotheses among `H` and the first targets. -/
theorem db_trans {H H2 T1 T2 : List Seq} {n1 n2 n : ℕ} (h1 : DB p F b H n1 T1)
    (h2 : DB p F b H2 n2 T2) (hH : ∀ S ∈ H2, S ∈ H ++ T1) (hn : n1 + n2 ≤ n) :
    DB p F b H n T2 :=
  db_mono (db_seq h1 (db_mono h2 le_rfl (fun _ h => h) hH)) hn
    (fun _ hS => List.mem_append_right _ hS) (fun _ h => h)

/-- One line. -/
theorem db_line {H : List Seq} {S : Seq} (h : FStep p F H S) (hS : Ok b S) : DB p F b H 1 [S] :=
  ⟨[S], fun i hi => by simp at hi; subst hi; simpa using h, le_rfl,
    fun T hT => by rw [List.mem_singleton] at hT; subst hT; exact hS, by simp⟩

/-- Families: one derivation per index, combined. -/
theorem db_family {H : List Seq} {m : ℕ} (S : ℕ → Seq) :
    ∀ R : List ℕ, (∀ r ∈ R, DB p F b H m [S r]) → DB p F b H (R.length * m) (R.map S)
  | [], _ => db_mono (db_hyp (T := []) (by simp)) (Nat.zero_le _) (by simp) (fun _ h => h)
  | r :: R, h => by
      have h1 := h r (by simp)
      have h2 := db_family S R (fun r' hr' => h r' (by simp [hr']))
      have := db_seq h1 (db_mono h2 le_rfl (fun _ h => h) (fun _ h => List.mem_append_left _ h))
      refine db_mono this (by simp; ring_nf; omega) (fun _ h => h) (fun _ h => h)

theorem fsize_le {L : List Seq} {k w : ℕ} (h : ∀ S ∈ L, S.1.length + S.2.length ≤ k ∧
    ∀ φ ∈ S.1 ++ S.2, φ.size ≤ w) : fSize L ≤ L.length * (k * w) := by
  induction L with
  | nil => simp [fSize]
  | cons S L ih =>
      have ih' := ih (fun T hT => h T (by simp [hT]))
      have hS := h S (by simp)
      have e : fSize (S :: L) = ((S.1 ++ S.2).map Fm.size).sum + fSize L := by simp [fSize]
      have hs : ((S.1 ++ S.2).map Fm.size).sum ≤ k * w := by
        have := List.sum_le_card_nsmul ((S.1 ++ S.2).map Fm.size) w (by
          intro x hx; obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hx; exact hS.2 φ hφ)
        simp only [List.length_map, List.length_append, smul_eq_mul] at this
        exact this.trans (Nat.mul_le_mul_right _ hS.1)
      rw [e, List.length_cons]; nlinarith

/-- A bounded derivation from no hypotheses is an `FProof` with the stated bounds. -/
theorem db_proof {n : ℕ} {T : List Seq} (h : DB p F b [] n T) :
    ∃ L, FProof p F L ∧ (∀ S ∈ T, S ∈ L) ∧ L.length ≤ n ∧ FDepthLe b.d L ∧
      fSize L ≤ n * (b.k * b.w) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  refine ⟨L, fun i hi => by simpa using h1 i hi, fun S hS => by simpa using h4 S hS, h2,
    fun S hS φ hφ => ((h3 S hS).2 φ hφ).dep, ?_⟩
  exact (fsize_le fun S hS => ⟨(h3 S hS).1, fun φ hφ => ((h3 S hS).2 φ hφ).sz⟩).trans
    (Nat.mul_le_mul_right _ h2)

/-! ## Single sequents -/

/-- `S` is derivable from `H` in at most `n` lines within `b`. -/
abbrev DR (p : ℕ) (F : CNF) (b : Bd) (H : List Seq) (n : ℕ) (S : Seq) : Prop := DB p F b H n [S]

theorem dr_le {H : List Seq} {n m : ℕ} {S : Seq} (h : DR p F b H n S) (hn : n ≤ m) :
    DR p F b H m S := db_mono h hn (fun _ h => h) (fun _ h => h)

theorem dr_hyp {H : List Seq} {S : Seq} (h : S ∈ H) : DR p F b H 0 S :=
  db_hyp (by simpa using h)

theorem ok_sub {S S' : Seq} (h : Ok b S) (h1 : ∀ φ ∈ S'.1 ++ S'.2, φ ∈ S.1 ++ S.2)
    (hl : S'.1.length + S'.2.length ≤ S.1.length + S.2.length) : Ok b S' :=
  ⟨hl.trans h.1, fun φ hφ => h.2 φ (h1 φ hφ)⟩

/-- Weakening of a derived sequent. -/
theorem dr_weak {H : List Seq} {n : ℕ} {T S : Seq} (hT : DR p F b H n T) (h1 : T.1 ⊆ S.1)
    (h2 : T.2 ⊆ S.2) (hS : Ok b S) : DR p F b H (n + 1) S :=
  db_trans hT (db_line (H := [T]) (step_weak (by simp) h1 h2) hS)
    (fun _ h => List.mem_append_right _ h) le_rfl

/-- Cut of two derived sequents, with weakening of both premises (`3` new lines). -/
theorem dr_cut {H : List Seq} {n1 n2 : ℕ} {Γ Δ : List Fm} (χ : Fm) {T U : Seq}
    (hT : DR p F b H n1 T) (hU : DR p F b H n2 U)
    (h1 : T.1 ⊆ Γ) (h2 : T.2 ⊆ χ :: Δ) (h3 : U.1 ⊆ χ :: Γ) (h4 : U.2 ⊆ Δ)
    (o1 : Ok b (Γ, χ :: Δ)) (o2 : Ok b (χ :: Γ, Δ)) : DR p F b H (n1 + n2 + 3) (Γ, Δ) := by
  have hTU := db_seq hT (db_mono hU le_rfl (fun _ h => h) (fun _ h => List.mem_append_left _ h))
  have hc : DB p F b [T, U] 3 [(Γ, Δ)] := by
    have a := db_line (p := p) (F := F) (H := [T, U]) (step_weak (T := T) (by simp) h1 h2) o1
    have c := db_line (p := p) (F := F) (H := [T, U]) (step_weak (T := U) (by simp) h3 h4) o2
    have ac := db_seq a (db_mono c le_rfl (fun _ h => h) (fun _ h => List.mem_append_left _ h))
    have d := db_line (p := p) (F := F) (H := [T, U] ++ ([(Γ, χ :: Δ)] ++ [(χ :: Γ, Δ)]))
      (step_cut (S := (Γ, Δ)) χ (by simp) (by simp))
      (ok_sub o1 (fun φ hφ => by simp at hφ ⊢; tauto) (by simp only [List.length_cons]; omega))
    exact db_trans ac d (fun _ h => h) le_rfl
  exact db_trans hTU hc (fun _ h => List.mem_append_right _ h) (by omega)

/-! ## The `MOD_p` axioms as one-line derivations -/

theorem step_nil {prev : List Seq} {r : ℕ} (hr : r % p = 0) :
    FStep p F prev ([], [.mod r []]) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))

theorem step_nilF {prev : List Seq} {r : ℕ} (hr : r % p ≠ 0) :
    FStep p F prev ([.mod r []], []) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))))

theorem step_a3 {prev : List Seq} {r s : ℕ} (φ : Fm) (l : List Fm) (h : (s + 1) % p = r % p) :
    FStep p F prev ([.mod r (φ :: l), φ], [.mod s l]) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, s, φ, l, h, rfl⟩))))))

theorem step_a4 {prev : List Seq} (r : ℕ) (φ : Fm) (l : List Fm) :
    FStep p F prev ([.mod r (φ :: l)], [φ, .mod r l]) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, φ, l, rfl⟩)))))))

theorem step_a5 {prev : List Seq} {r s : ℕ} (φ : Fm) (l : List Fm) (h : (s + 1) % p = r % p) :
    FStep p F prev ([φ, .mod s l], [.mod r (φ :: l)]) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨r, s, φ, l, h, rfl⟩))))))))

theorem step_a6 {prev : List Seq} (r : ℕ) (φ : Fm) (l : List Fm) :
    FStep p F prev ([.mod r l], [φ, .mod r (φ :: l)]) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨r, φ, l, rfl⟩)))))))))

theorem step_orR {prev : List Seq} {l Γ Δ : List Fm} {φ : Fm} (hφ : φ ∈ l)
    (h : (Γ, φ :: Δ) ∈ prev) : FStep p F prev (Γ, .or l :: Δ) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, Γ, Δ, φ, hφ, rfl, h⟩))))))))))))))))

theorem step_negR {prev : List Seq} {Γ Δ : List Fm} (φ : Fm) (h : (φ :: Γ, Δ) ∈ prev) :
    FStep p F prev (Γ, .neg φ :: Δ) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ, Γ, Δ, rfl, h⟩)))))))))))))

theorem good_mod_r {r s : ℕ} {l : List Fm} (h : Good b (.mod r l)) : Good b (.mod s l) :=
  ⟨by rw [depth_mod]; have := h.dep; rw [depth_mod] at this; exact this,
    by rw [size_mod]; have := h.sz; rw [size_mod] at this; exact this⟩

theorem good_mod_sub {r s : ℕ} {l l' : List Fm} (hs : List.Sublist l' l) (h : Good b (.mod r l)) :
    Good b (.mod s l') := by
  have h1 := h.dep; have h2 := h.sz
  rw [size_mod] at h2; rw [depth_mod] at h1
  exact ⟨by rw [depth_mod]; have := depthL_sublist hs; omega,
    by rw [size_mod]; have := sizeL_sublist hs; omega⟩

theorem good_mod_perm {r s : ℕ} {l l' : List Fm} (hs : l.Perm l') (h : Good b (.mod r l)) :
    Good b (.mod s l') := by
  have h1 := h.dep; have h2 := h.sz
  rw [size_mod] at h2; rw [depth_mod] at h1
  exact ⟨by rw [depth_mod, ← depthL_perm hs]; exact h1, by rw [size_mod, ← sizeL_perm hs]; exact h2⟩

theorem good_mod_mem {r : ℕ} {l : List Fm} {φ : Fm} (hφ : φ ∈ l) (h : Good b (.mod r l)) :
    Good b φ := by
  have h1 := h.dep; have h2 := h.sz
  rw [size_mod] at h2; rw [depth_mod] at h1
  exact ⟨by have := depth_le_depthL hφ; omega, by have := size_le_sizeL hφ; omega⟩

theorem dr_ax {H : List Seq} (φ : Fm) (o : Good b φ) (hk : 2 ≤ b.k) :
    DR p F b H 1 ([φ], [φ]) :=
  db_line (step_ax φ) ⟨by simpa using hk, by simp [o]⟩

theorem dr_nil {H : List Seq} {r : ℕ} (hr : r % p = 0) (o : Good b (.mod r [])) (hk : 1 ≤ b.k) :
    DR p F b H 1 ([], [.mod r []]) :=
  db_line (step_nil hr)
    ⟨by simpa using hk, by simp [o]⟩

theorem dr_nilF {H : List Seq} {r : ℕ} (hr : r % p ≠ 0) (o : Good b (.mod r [])) (hk : 1 ≤ b.k) :
    DR p F b H 1 ([.mod r []], []) :=
  db_line (step_nilF hr)
    ⟨by simpa using hk, by simp [o]⟩

theorem dr_a3 {H : List Seq} {r s : ℕ} (φ : Fm) (l : List Fm) (h : (s + 1) % p = r % p)
    (o : Good b (.mod r (φ :: l))) (hk : 3 ≤ b.k) :
    DR p F b H 1 ([.mod r (φ :: l), φ], [.mod s l]) :=
  db_line (step_a3 φ l h)
    ⟨by simpa using hk, by
      simp [o, good_mod_mem (List.mem_cons_self ..) o,
        good_mod_sub (s := s) (List.sublist_cons_self _ _) o]⟩

theorem dr_a4 {H : List Seq} (r : ℕ) (φ : Fm) (l : List Fm)
    (o : Good b (.mod r (φ :: l))) (hk : 3 ≤ b.k) :
    DR p F b H 1 ([.mod r (φ :: l)], [φ, .mod r l]) :=
  db_line (step_a4 r φ l)
    ⟨by simpa using hk, by
      simp [o, good_mod_mem (List.mem_cons_self ..) o,
        good_mod_sub (s := r) (List.sublist_cons_self _ _) o]⟩

theorem dr_a5 {H : List Seq} {r s : ℕ} (φ : Fm) (l : List Fm) (h : (s + 1) % p = r % p)
    (o : Good b (.mod r (φ :: l))) (hk : 3 ≤ b.k) :
    DR p F b H 1 ([φ, .mod s l], [.mod r (φ :: l)]) :=
  db_line (step_a5 φ l h)
    ⟨by simpa using hk, by
      simp [o, good_mod_mem (List.mem_cons_self ..) o,
        good_mod_sub (s := s) (List.sublist_cons_self _ _) o]⟩

theorem dr_a6 {H : List Seq} (r : ℕ) (φ : Fm) (l : List Fm)
    (o : Good b (.mod r (φ :: l))) (hk : 3 ≤ b.k) :
    DR p F b H 1 ([.mod r l], [φ, .mod r (φ :: l)]) :=
  db_line (step_a6 r φ l)
    ⟨by simpa using hk, by
      simp [o, good_mod_mem (List.mem_cons_self ..) o,
        good_mod_sub (s := r) (List.sublist_cons_self _ _) o]⟩

theorem ok_mk {S : Seq} (h1 : S.1.length + S.2.length ≤ b.k) (h2 : ∀ φ ∈ S.1 ++ S.2, Good b φ) :
    Ok b S := ⟨h1, h2⟩

/-- Closes `Ok b S` for a concrete sequent `S` from `Good` facts in the context. -/
syntax "okt" : tactic
macro_rules
  | `(tactic| okt) => `(tactic| (refine ok_mk ?_ ?_ <;> simp only [List.length_cons,
      List.length_nil, List.length_append, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.forall_mem_nil, and_true] <;> (try omega) <;> and_intros <;>
      first | assumption | (apply good_mod_r; assumption) | (intro _ h; cases h)))

/-- Closes a list inclusion between concrete lists. -/
macro "sbt" : tactic => `(tactic| (simp only [List.subset_def, List.mem_cons,
  List.not_mem_nil, or_false] <;> intros <;> tauto))

/-! ## Residue congruence (linear size) -/

theorem mod_pred {r : ℕ} (hp : 0 < p) : ((r + p - 1) % p + 1) % p = r % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r + p - 1 + 1 = r + p by omega,
    Nat.add_mod_right]

/-- `MOD_r(l) ⊢ MOD_{r'}(l)` for `r ≡ r'`, in `17 (|l| + 1)` lines. -/
theorem mod_congr {H : List Seq} (hp : 0 < p) (hk : 5 ≤ b.k) :
    ∀ (l : List Fm) {r r' : ℕ}, r % p = r' % p → Good b (.mod 0 l) →
      DR p F b H (17 * (l.length + 1)) ([.mod r l], [.mod r' l])
  | [], r, r', h, g => by
      have g1 : Good b (.mod r []) := good_mod_r g
      have g2 : Good b (.mod r' []) := good_mod_r g
      by_cases h0 : r % p = 0
      · exact dr_le (dr_weak (dr_nil (r := r') (h ▸ h0) g2 (by omega)) (by simp) (by simp)
          (by okt)) (by omega)
      · exact dr_le (dr_weak (dr_nilF h0 g1 (by omega)) (by simp) (by simp) (by okt)) (by omega)
  | φ :: l, r, r', h, g => by
      have gφ : Good b φ := good_mod_mem (List.mem_cons_self ..) g
      have gl : Good b (.mod 0 l) := good_mod_sub (List.sublist_cons_self _ _) g
      have gc : Good b (.mod r (φ :: l)) := good_mod_r g
      set s := (r + p - 1) % p
      have hs : (s + 1) % p = r % p := mod_pred hp
      have hs' : (s + 1) % p = r' % p := hs.trans h
      have t1 := dr_a3 (p := p) (H := H) (F := F) φ l hs gc (by omega)
      have t2 := dr_a5 (p := p) (H := H) (F := F) (r := r') φ l hs' (good_mod_r g) (by omega)
      have tT := dr_cut (Γ := [.mod r (φ :: l), φ]) (Δ := [.mod r' (φ :: l)]) (.mod s l) t1 t2
        (by simp) (by simp) (by intro x hx; simp at hx ⊢; tauto) (by simp) (by okt) (by okt)
      have f1 := dr_a4 (p := p) (H := H) (F := F) r φ l gc (by omega)
      have f2 := mod_congr (H := H) hp hk l h gl
      have f3 := dr_a6 (p := p) (H := H) (F := F) r' φ l (good_mod_r g) (by omega)
      have f12 := dr_cut (Γ := [.mod r (φ :: l)]) (Δ := [φ, .mod r' l]) (.mod r l) f1 f2
        (by simp) (by intro x hx; simp at hx ⊢; tauto) (by simp) (by simp) (by okt) (by okt)
      have fT := dr_cut (Γ := [.mod r (φ :: l)]) (Δ := [φ, .mod r' (φ :: l)]) (.mod r' l) f12 f3
        (by simp) (by intro x hx; simp at hx ⊢; tauto) (by simp) (by simp) (by okt) (by okt)
      have := dr_cut (Γ := [.mod r (φ :: l)]) (Δ := [.mod r' (φ :: l)]) φ fT tT
        (by simp) (by simp) (by intro x hx; simp at hx ⊢; tauto) (by simp) (by okt) (by okt)
      exact dr_le this (by simp; ring_nf; omega)

/-! ## Additivity -/

theorem mod_pred_add (hp : 0 < p) (r s : ℕ) : ((r + p - 1) % p + s + 1) % p = (r + s) % p := by
  have h2 := Nat.ModEq.add_right s (mod_pred (r := r) hp)
  unfold Nat.ModEq at h2
  rw [show (r + p - 1) % p + s + 1 = (r + p - 1) % p + 1 + s by ring]; exact h2

theorem mem_fam {S : ℕ → Seq} {q : ℕ} (hq : q < p) : S q ∈ (List.range p).map S :=
  List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩

/-- The additivity family: `MOD_r(t), MOD_s(l') ⊢ MOD_{r+s}(t ++ l')`. -/
def addS (s : ℕ) (l' t : List Fm) (r : ℕ) : Seq :=
  ([.mod r t, .mod s l'], [.mod (r + s) (t ++ l')])

theorem add_base (hk : 5 ≤ b.k) (s : ℕ) (l' : List Fm) (g : Good b (.mod 0 l'))
    {r : ℕ} (hr : r < p) : DR p F b [] 2 (addS s l' [] r) := by
  have g0 : Good b (.mod r []) := good_mod_sub (List.nil_sublist _) g
  unfold addS
  rw [List.nil_append]
  by_cases h0 : r = 0
  · subst h0
    exact dr_weak (dr_ax (.mod s l') (good_mod_r g) (by omega)) (by simp) (by simp) (by okt)
  · exact dr_weak (dr_nilF (r := r) (by rw [Nat.mod_eq_of_lt hr]; exact h0) g0 (by omega))
      (by simp) (by simp) (by okt)

theorem add_step (hp : 0 < p) (hk : 5 ≤ b.k) (s : ℕ) (l' : List Fm) (φ : Fm) (t : List Fm)
    (g : Good b (.mod 0 (φ :: (t ++ l')))) {r : ℕ} (hr : r < p) :
    DR p F b ((List.range p).map (addS s l' t)) 19 (addS s l' (φ :: t) r) := by
  have hq : (r + p - 1) % p < p := Nat.mod_lt _ hp
  have hq1 : ((r + p - 1) % p + 1) % p = r % p := mod_pred hp
  have hq2 : ((r + p - 1) % p + s + 1) % p = (r + s) % p := mod_pred_add hp r s
  set q := (r + p - 1) % p
  have gφ : Good b φ := good_mod_mem (List.mem_cons_self ..) g
  have g1 : Good b (.mod 0 (φ :: t)) :=
    good_mod_sub ((List.sublist_append_left t l').cons_cons φ) g
  have g2 : Good b (.mod 0 (t ++ l')) := good_mod_sub (List.sublist_cons_self _ _) g
  have g3 : Good b (.mod 0 t) :=
    good_mod_sub ((List.sublist_append_left t l').trans (List.sublist_cons_self _ _)) g
  have g4 : Good b (.mod 0 l') :=
    good_mod_sub ((List.sublist_append_right t l').trans (List.sublist_cons_self _ _)) g
  have hQ := dr_hyp (p := p) (F := F) (b := b) (mem_fam (S := addS s l' t) hq)
  have hR := dr_hyp (p := p) (F := F) (b := b) (mem_fam (S := addS s l' t) hr)
  unfold addS at hQ hR ⊢
  have t1 := dr_a3 (p := p) (H := (List.range p).map (addS s l' t)) (F := F) φ t hq1 (good_mod_r g1)
    (by omega)
  have t2 := dr_a5 (p := p) (H := (List.range p).map (addS s l' t)) (F := F) (r := r + s) φ (t ++ l') hq2
    (good_mod_r g) (by omega)
  have t3 := dr_cut (Γ := [.mod r (φ :: t), φ, .mod s l']) (Δ := [.mod (q + s) (t ++ l')])
    (.mod q t) t1 hQ (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have t4 := dr_cut (Γ := [.mod r (φ :: t), φ, .mod s l'])
    (Δ := [.mod (r + s) (φ :: (t ++ l'))]) (.mod (q + s) (t ++ l')) t3 t2
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have f1 := dr_a4 (p := p) (H := (List.range p).map (addS s l' t)) (F := F) r φ t (good_mod_r g1)
    (by omega)
  have f2 := dr_a6 (p := p) (H := (List.range p).map (addS s l' t)) (F := F) (r + s) φ (t ++ l')
    (good_mod_r g) (by omega)
  have f3 := dr_cut (Γ := [.mod r (φ :: t), .mod s l']) (Δ := [φ, .mod (r + s) (t ++ l')])
    (.mod r t) f1 hR (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have f4 := dr_cut (Γ := [.mod r (φ :: t), .mod s l'])
    (Δ := [φ, .mod (r + s) (φ :: (t ++ l'))]) (.mod (r + s) (t ++ l')) f3 f2
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  exact dr_cut (Γ := [.mod r (φ :: t), .mod s l']) (Δ := [.mod (r + s) (φ :: (t ++ l'))]) φ
    f4 t4 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)

theorem add_fam (hp : 0 < p) (hk : 5 ≤ b.k) (s : ℕ) (l' : List Fm) :
    ∀ t : List Fm, Good b (.mod 0 (t ++ l')) →
      DB p F b [] (p * (19 * t.length + 2)) ((List.range p).map (addS s l' t))
  | [], g => by
      have := db_family (p := p) (F := F) (b := b) (H := []) (m := 2) (addS s l' [])
        (List.range p) (fun r hr => add_base hk s l' g (List.mem_range.1 hr))
      exact db_mono this (by simp [mul_comm]) (fun _ h => h) (fun _ h => h)
  | φ :: t, g => by
      have ih := add_fam hp hk s l' t (good_mod_sub (List.sublist_cons_self _ _) g)
      have st := db_family (p := p) (F := F) (b := b) (H := (List.range p).map (addS s l' t))
        (m := 19) (addS s l' (φ :: t)) (List.range p)
        (fun r hr => add_step hp hk s l' φ t g (List.mem_range.1 hr))
      exact db_trans ih st (fun S h => List.mem_append_right _ h)
        (by simp only [List.length_range, List.length_cons]; nlinarith)

/-- **Additivity**: `MOD_r(l), MOD_s(l') ⊢ MOD_u(l ++ l')` for `u ≡ r + s`, in at most
`p (19 |l| + 2) + 34 |l| + 17 |l'| + 40` lines, at the depth of `MOD(l ++ l')`, with at most `5`
formulas per line. -/
theorem mod_add (hp : 0 < p) (hk : 5 ≤ b.k) {H : List Seq} {r s u : ℕ} (l l' : List Fm)
    (hu : u % p = (r + s) % p) (g : Good b (.mod 0 (l ++ l'))) :
    DR p F b H (p * (19 * l.length + 2) + 34 * l.length + 17 * l'.length + 40)
      ([.mod r l, .mod s l'], [.mod u (l ++ l')]) := by
  have gl : Good b (.mod 0 l) := good_mod_sub (List.sublist_append_left l l') g
  have gl' : Good b (.mod 0 l') := good_mod_sub (List.sublist_append_right l l') g
  have fam := db_mono (H' := H) (T' := [addS s l' l (r % p)]) (add_fam (F := F) hp hk s l' l g) le_rfl
    (fun S hS => by rw [List.mem_singleton] at hS; subst hS; exact mem_fam (Nat.mod_lt _ hp))
    (by simp)
  unfold addS at fam
  have c1 := mod_congr (H := H) (F := F) hp hk l (r := r) (r' := r % p) (Nat.mod_mod _ _).symm gl
  have c2 := mod_congr (H := H) (F := F) hp hk (l ++ l') (r := r % p + s) (r' := u)
    (by rw [hu, Nat.mod_add_mod]) g
  have x1 := dr_cut (Γ := [.mod r l, .mod s l']) (Δ := [.mod (r % p + s) (l ++ l')])
    (.mod (r % p) l) c1 fam (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have x2 := dr_cut (Γ := [.mod r l, .mod s l']) (Δ := [.mod u (l ++ l')])
    (.mod (r % p + s) (l ++ l')) x1 c2 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  exact dr_le x2 (by simp only [List.length_append]; nlinarith)

/-! ## Subtraction -/

/-- The subtraction family: `MOD_{s+t}(l ++ l'), MOD_s(l) ⊢ MOD_t(l')`. -/
def splitS (t : ℕ) (l' l : List Fm) (s : ℕ) : Seq :=
  ([.mod (s + t) (l ++ l'), .mod s l], [.mod t l'])

theorem split_base (hk : 5 ≤ b.k) (t : ℕ) (l' : List Fm) (g : Good b (.mod 0 l'))
    {s : ℕ} (hs : s < p) : DR p F b [] 2 (splitS t l' [] s) := by
  have g0 : Good b (.mod s []) := good_mod_sub (List.nil_sublist _) g
  unfold splitS
  rw [List.nil_append]
  by_cases h0 : s = 0
  · subst h0
    exact dr_weak (dr_ax (.mod t l') (good_mod_r g) (by omega)) (by simp) (by simp) (by okt)
  · exact dr_weak (dr_nilF (r := s) (by rw [Nat.mod_eq_of_lt hs]; exact h0) g0 (by omega))
      (by simp) (by simp) (by okt)

theorem split_step (hp : 0 < p) (hk : 5 ≤ b.k) (t : ℕ) (l' : List Fm) (φ : Fm) (l : List Fm)
    (g : Good b (.mod 0 (φ :: (l ++ l')))) {s : ℕ} (hs : s < p) :
    DR p F b ((List.range p).map (splitS t l' l)) 19 (splitS t l' (φ :: l) s) := by
  have hq : (s + p - 1) % p < p := Nat.mod_lt _ hp
  have hq1 : ((s + p - 1) % p + 1) % p = s % p := mod_pred hp
  have hq2 : ((s + p - 1) % p + t + 1) % p = (s + t) % p := mod_pred_add hp s t
  set q := (s + p - 1) % p
  have gφ : Good b φ := good_mod_mem (List.mem_cons_self ..) g
  have g1 : Good b (.mod 0 (φ :: l)) :=
    good_mod_sub ((List.sublist_append_left l l').cons_cons φ) g
  have g2 : Good b (.mod 0 (l ++ l')) := good_mod_sub (List.sublist_cons_self _ _) g
  have g3 : Good b (.mod 0 l) :=
    good_mod_sub ((List.sublist_append_left l l').trans (List.sublist_cons_self _ _)) g
  have g4 : Good b (.mod 0 l') :=
    good_mod_sub ((List.sublist_append_right l l').trans (List.sublist_cons_self _ _)) g
  have hQ := dr_hyp (p := p) (F := F) (b := b) (mem_fam (S := splitS t l' l) hq)
  have hS := dr_hyp (p := p) (F := F) (b := b) (mem_fam (S := splitS t l' l) hs)
  unfold splitS at hQ hS ⊢
  have t1 := dr_a3 (p := p) (H := (List.range p).map (splitS t l' l)) (F := F) (r := s + t) (s := q + t)
    φ (l ++ l') hq2 (good_mod_r g) (by omega)
  have t2 := dr_a3 (p := p) (H := (List.range p).map (splitS t l' l)) (F := F) (r := s) (s := q) φ l hq1
    (good_mod_r g1) (by omega)
  have t3 := dr_cut (Γ := [.mod (q + t) (l ++ l'), .mod s (φ :: l), φ]) (Δ := [.mod t l'])
    (.mod q l) t2 hQ (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have t4 := dr_cut (Γ := [.mod (s + t) (φ :: (l ++ l')), .mod s (φ :: l), φ])
    (Δ := [.mod t l']) (.mod (q + t) (l ++ l')) t1 t3
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have f1 := dr_a4 (p := p) (H := (List.range p).map (splitS t l' l)) (F := F) (s + t) φ (l ++ l')
    (good_mod_r g) (by omega)
  have f2 := dr_a4 (p := p) (H := (List.range p).map (splitS t l' l)) (F := F) s φ l (good_mod_r g1)
    (by omega)
  have f3 := dr_cut (Γ := [.mod (s + t) (l ++ l'), .mod s (φ :: l)]) (Δ := [φ, .mod t l'])
    (.mod s l) f2 hS (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have f4 := dr_cut (Γ := [.mod (s + t) (φ :: (l ++ l')), .mod s (φ :: l)])
    (Δ := [φ, .mod t l']) (.mod (s + t) (l ++ l')) f1 f3
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  exact dr_cut (Γ := [.mod (s + t) (φ :: (l ++ l')), .mod s (φ :: l)]) (Δ := [.mod t l']) φ
    f4 t4 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)

theorem split_fam (hp : 0 < p) (hk : 5 ≤ b.k) (t : ℕ) (l' : List Fm) :
    ∀ l : List Fm, Good b (.mod 0 (l ++ l')) →
      DB p F b [] (p * (19 * l.length + 2)) ((List.range p).map (splitS t l' l))
  | [], g => by
      have := db_family (p := p) (F := F) (b := b) (H := []) (m := 2) (splitS t l' [])
        (List.range p) (fun r hr => split_base hk t l' g (List.mem_range.1 hr))
      exact db_mono this (by simp [mul_comm]) (fun _ h => h) (fun _ h => h)
  | φ :: l, g => by
      have ih := split_fam hp hk t l' l (good_mod_sub (List.sublist_cons_self _ _) g)
      have st := db_family (p := p) (F := F) (b := b) (H := (List.range p).map (splitS t l' l))
        (m := 19) (splitS t l' (φ :: l)) (List.range p)
        (fun r hr => split_step hp hk t l' φ l g (List.mem_range.1 hr))
      exact db_trans ih st (fun S h => List.mem_append_right _ h)
        (by simp only [List.length_range, List.length_cons]; nlinarith)

/-- **Subtraction**: `MOD_r(l ++ l'), MOD_s(l) ⊢ MOD_t(l')` for `s + t ≡ r`, with the same bounds
as `mod_add`. -/
theorem mod_split (hp : 0 < p) (hk : 5 ≤ b.k) {H : List Seq} {r s t : ℕ} (l l' : List Fm)
    (hu : (s + t) % p = r % p) (g : Good b (.mod 0 (l ++ l'))) :
    DR p F b H (p * (19 * l.length + 2) + 34 * l.length + 17 * l'.length + 40)
      ([.mod r (l ++ l'), .mod s l], [.mod t l']) := by
  have gl : Good b (.mod 0 l) := good_mod_sub (List.sublist_append_left l l') g
  have gl' : Good b (.mod 0 l') := good_mod_sub (List.sublist_append_right l l') g
  have fam := db_mono (H' := H) (T' := [splitS t l' l (s % p)]) (split_fam (F := F) hp hk t l' l g) le_rfl
    (fun S hS => by rw [List.mem_singleton] at hS; subst hS; exact mem_fam (Nat.mod_lt _ hp))
    (by simp)
  unfold splitS at fam
  have c1 := mod_congr (H := H) (F := F) hp hk (l ++ l') (r := r) (r' := s % p + t)
    (by rw [Nat.mod_add_mod, hu]) g
  have c2 := mod_congr (H := H) (F := F) hp hk l (r := s) (r' := s % p) (Nat.mod_mod _ _).symm gl
  have x1 := dr_cut (Γ := [.mod (s % p + t) (l ++ l'), .mod s l]) (Δ := [.mod t l'])
    (.mod (s % p) l) c2 fam (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have x2 := dr_cut (Γ := [.mod r (l ++ l'), .mod s l]) (Δ := [.mod t l'])
    (.mod (s % p + t) (l ++ l')) c1 x1 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  exact dr_le x2 (by simp only [List.length_append]; nlinarith)

/-! ## Insertion and deletion of `p` copies -/

theorem rep_good {φ : Fm} {N k : ℕ} (hk : k ≤ N) (g : Good b (.mod 0 (List.replicate N φ))) {r : ℕ} :
    Good b (.mod r (List.replicate k φ)) :=
  good_mod_sub ((List.replicate_sublist_replicate φ).2 hk) g

theorem rep_true {H : List Seq} (hk : 3 ≤ b.k) {φ : Fm} {N : ℕ} (gφ : Good b φ)
    (g : Good b (.mod 0 (List.replicate N φ))) :
    ∀ k ≤ N, DR p F b H (4 * k + 2) ([φ], [.mod (k % p) (List.replicate k φ)])
  | 0, _ => by
      have g0 : Good b (.mod (0 % p) ([] : List Fm)) := rep_good (k := 0) (Nat.zero_le _) g
      exact dr_weak (dr_nil (r := 0 % p) (by simp) g0 (by omega)) (by simp) (by simp) (by okt)
  | k + 1, hkN => by
      have ih := rep_true (H := H) hk gφ g k (by omega)
      have gk : Good b (.mod 0 (List.replicate k φ)) := rep_good (by omega) g
      have gk1 : Good b (.mod 0 (φ :: List.replicate k φ)) := rep_good (k := k + 1) hkN g
      have a := dr_a5 (p := p) (H := H) (F := F) (r := (k + 1) % p) (s := k % p) φ (List.replicate k φ)
        (by rw [Nat.mod_mod, Nat.mod_add_mod]) (good_mod_r gk1) (by omega)
      have := dr_cut (Γ := [φ]) (Δ := [.mod ((k + 1) % p) (φ :: List.replicate k φ)])
        (.mod (k % p) (List.replicate k φ)) ih a (by sbt) (by sbt) (by sbt) (by sbt) (by okt)
        (by okt)
      exact dr_le this (by omega)

theorem rep_false {H : List Seq} (hk : 3 ≤ b.k) {φ : Fm} {N : ℕ} (gφ : Good b φ)
    (g : Good b (.mod 0 (List.replicate N φ))) :
    ∀ k ≤ N, DR p F b H (4 * k + 2) ([], [φ, .mod 0 (List.replicate k φ)])
  | 0, _ => by
      have g0 : Good b (.mod 0 ([] : List Fm)) := rep_good (k := 0) (Nat.zero_le _) g
      exact dr_weak (dr_nil (r := 0) (by simp) g0 (by omega)) (by simp) (by simp) (by okt)
  | k + 1, hkN => by
      have ih := rep_false (H := H) hk gφ g k (by omega)
      have gk : Good b (.mod 0 (List.replicate k φ)) := rep_good (by omega) g
      have gk1 : Good b (.mod 0 (φ :: List.replicate k φ)) := rep_good (k := k + 1) hkN g
      have a := dr_a6 (p := p) (H := H) (F := F) 0 φ (List.replicate k φ) gk1 (by omega)
      have := dr_cut (Γ := []) (Δ := [φ, .mod 0 (φ :: List.replicate k φ)])
        (.mod 0 (List.replicate k φ)) ih a (by sbt) (by sbt) (by sbt) (by sbt) (by okt)
        (by okt)
      exact dr_le this (by omega)

/-- `⊢ MOD_0(φ, …, φ)` (`p` copies) in `8 p + 7` lines. -/
theorem rep_zero {H : List Seq} (hk : 3 ≤ b.k) {φ : Fm} (gφ : Good b φ)
    (g : Good b (.mod 0 (List.replicate p φ))) :
    DR p F b H (8 * p + 7) ([], [.mod 0 (List.replicate p φ)]) := by
  have a := rep_true (p := p) (H := H) (F := F) hk gφ g p le_rfl
  rw [Nat.mod_self] at a
  have c := rep_false (p := p) (H := H) (F := F) hk gφ g p le_rfl
  have := dr_cut (Γ := []) (Δ := [.mod 0 (List.replicate p φ)]) φ c a
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  exact dr_le this (by omega)

/-- **Insertion of `p` copies**: `MOD_r(l) ⊢ MOD_r(φ, …, φ, l)`. -/
theorem mod_insert (hp : 0 < p) (hk : 5 ≤ b.k) {H : List Seq} {r : ℕ} (φ : Fm) (l : List Fm)
    (g : Good b (.mod 0 (List.replicate p φ ++ l))) :
    DR p F b H (p * (19 * p + 2) + 42 * p + 17 * l.length + 50)
      ([.mod r l], [.mod r (List.replicate p φ ++ l)]) := by
  have gφ : Good b φ :=
    good_mod_mem (List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩)) g
  have gr : Good b (.mod 0 (List.replicate p φ)) := good_mod_sub (List.sublist_append_left _ _) g
  have gl : Good b (.mod 0 l) := good_mod_sub (List.sublist_append_right _ _) g
  have z := rep_zero (H := H) (F := F) (by omega) gφ gr
  have a := mod_add (H := H) (F := F) (r := 0) (s := r) (u := r) hp hk (List.replicate p φ) l
    (by simp) g
  have := dr_cut (Γ := [.mod r l]) (Δ := [.mod r (List.replicate p φ ++ l)])
    (.mod 0 (List.replicate p φ)) z a (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  exact dr_le this (by simp only [List.length_replicate]; nlinarith)

/-- **Deletion of `p` copies**: `MOD_r(φ, …, φ, l) ⊢ MOD_r(l)`. -/
theorem mod_delete (hp : 0 < p) (hk : 5 ≤ b.k) {H : List Seq} {r : ℕ} (φ : Fm) (l : List Fm)
    (g : Good b (.mod 0 (List.replicate p φ ++ l))) :
    DR p F b H (p * (19 * p + 2) + 42 * p + 17 * l.length + 50)
      ([.mod r (List.replicate p φ ++ l)], [.mod r l]) := by
  have gφ : Good b φ :=
    good_mod_mem (List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩)) g
  have gr : Good b (.mod 0 (List.replicate p φ)) := good_mod_sub (List.sublist_append_left _ _) g
  have gl : Good b (.mod 0 l) := good_mod_sub (List.sublist_append_right _ _) g
  have z := rep_zero (H := H) (F := F) (by omega) gφ gr
  have a := mod_split (H := H) (F := F) (r := r) (s := 0) (t := r) hp hk (List.replicate p φ) l
    (by simp) g
  have := dr_cut (Γ := [.mod r (List.replicate p φ ++ l)]) (Δ := [.mod r l])
    (.mod 0 (List.replicate p φ)) z a (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  exact dr_le this (by simp only [List.length_replicate]; nlinarith)

/-! ## Permutation -/

/-- The family `MOD_r(l) ⊢ MOD_r(l')`. -/
def idS (l l' : List Fm) (r : ℕ) : Seq := ([.mod r l], [.mod r l'])

/-- Lifting `MOD_r(t) ⊢ MOD_r(t')` (all residues) through a common head `x`. -/
theorem lift_step (hp : 0 < p) (hk : 5 ≤ b.k) (x : Fm) (t t' : List Fm)
    (g : Good b (.mod 0 (x :: t))) (g' : Good b (.mod 0 (x :: t'))) {r : ℕ} (hr : r < p) :
    DR p F b ((List.range p).map (idS t t')) 19 (idS (x :: t) (x :: t') r) := by
  have hq : (r + p - 1) % p < p := Nat.mod_lt _ hp
  have hq1 : ((r + p - 1) % p + 1) % p = r % p := mod_pred hp
  set q := (r + p - 1) % p
  have gx : Good b x := good_mod_mem (List.mem_cons_self ..) g
  have gt : Good b (.mod 0 t) := good_mod_sub (List.sublist_cons_self _ _) g
  have gt' : Good b (.mod 0 t') := good_mod_sub (List.sublist_cons_self _ _) g'
  have hQ := dr_hyp (p := p) (F := F) (b := b) (mem_fam (S := idS t t') hq)
  have hR := dr_hyp (p := p) (F := F) (b := b) (mem_fam (S := idS t t') hr)
  unfold idS at hQ hR ⊢
  have t1 := dr_a3 (p := p) (H := (List.range p).map (idS t t')) (F := F) x t hq1 (good_mod_r g)
    (by omega)
  have t2 := dr_a5 (p := p) (H := (List.range p).map (idS t t')) (F := F) (r := r) x t' hq1
    (good_mod_r g') (by omega)
  have t3 := dr_cut (Γ := [.mod r (x :: t), x]) (Δ := [.mod q t']) (.mod q t) t1 hQ
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have t4 := dr_cut (Γ := [.mod r (x :: t), x]) (Δ := [.mod r (x :: t')]) (.mod q t') t3 t2
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have f1 := dr_a4 (p := p) (H := (List.range p).map (idS t t')) (F := F) r x t (good_mod_r g) (by omega)
  have f2 := dr_a6 (p := p) (H := (List.range p).map (idS t t')) (F := F) r x t' (good_mod_r g')
    (by omega)
  have f3 := dr_cut (Γ := [.mod r (x :: t)]) (Δ := [x, .mod r t']) (.mod r t) f1 hR
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have f4 := dr_cut (Γ := [.mod r (x :: t)]) (Δ := [x, .mod r (x :: t')]) (.mod r t') f3 f2
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  exact dr_cut (Γ := [.mod r (x :: t)]) (Δ := [.mod r (x :: t')]) x f4 t4
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)

/-- Swapping the first two arguments: `MOD_r(y, x, c) ⊢ MOD_r(x, y, c)` in `61` lines. -/
theorem swap2 (hp : 0 < p) (hk : 5 ≤ b.k) {H : List Seq} (x y : Fm) (c : List Fm)
    (g : Good b (.mod 0 (x :: y :: c))) (r : ℕ) :
    DR p F b H 61 ([.mod r (y :: x :: c)], [.mod r (x :: y :: c)]) := by
  have hq1 : ((r + p - 1) % p + 1) % p = r % p := mod_pred hp
  have hq2 : (((r + p - 1) % p + p - 1) % p + 1) % p = (r + p - 1) % p % p := mod_pred hp
  set q := (r + p - 1) % p
  set q2 := (q + p - 1) % p
  have gA : Good b (.mod 0 (y :: x :: c)) := good_mod_perm (List.Perm.swap y x c) g
  have gx : Good b x := good_mod_mem (List.mem_cons_self ..) g
  have gy : Good b y := good_mod_mem (by simp) g
  have gyc : Good b (.mod 0 (y :: c)) := good_mod_sub (List.sublist_cons_self _ _) g
  have gxc : Good b (.mod 0 (x :: c)) := good_mod_sub (List.sublist_cons_self _ _) gA
  have gc : Good b (.mod 0 c) := good_mod_sub (List.sublist_cons_self _ _) gyc
  -- y true, x true
  have a := dr_a3 (p := p) (H := H) (F := F) (r := r) (s := q) y (x :: c) hq1 (good_mod_r gA) (by omega)
  have b1 := dr_a3 (p := p) (H := H) (F := F) (r := q) (s := q2) x c hq2 (good_mod_r gxc) (by omega)
  have c1 := dr_a5 (p := p) (H := H) (F := F) (r := q) (s := q2) y c hq2 (good_mod_r gyc) (by omega)
  have d1 := dr_a5 (p := p) (H := H) (F := F) (r := r) (s := q) x (y :: c) hq1 (good_mod_r g) (by omega)
  have ab := dr_cut (Γ := [.mod r (y :: x :: c), y, x]) (Δ := [.mod q2 c]) (.mod q (x :: c)) a b1
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have abc := dr_cut (Γ := [.mod r (y :: x :: c), y, x]) (Δ := [.mod q (y :: c)]) (.mod q2 c)
    ab c1 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have TT := dr_cut (Γ := [.mod r (y :: x :: c), y, x]) (Δ := [.mod r (x :: y :: c)])
    (.mod q (y :: c)) abc d1 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  -- y true, x false
  have b2 := dr_a4 (p := p) (H := H) (F := F) q x c (good_mod_r gxc) (by omega)
  have c2 := dr_a5 (p := p) (H := H) (F := F) (r := r) (s := q) y c hq1 (good_mod_r gyc) (by omega)
  have d2 := dr_a6 (p := p) (H := H) (F := F) r x (y :: c) (good_mod_r g) (by omega)
  have ab2 := dr_cut (Γ := [.mod r (y :: x :: c), y]) (Δ := [x, .mod q c]) (.mod q (x :: c)) a b2
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have abc2 := dr_cut (Γ := [.mod r (y :: x :: c), y]) (Δ := [x, .mod r (y :: c)]) (.mod q c)
    ab2 c2 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have TF := dr_cut (Γ := [.mod r (y :: x :: c), y]) (Δ := [x, .mod r (x :: y :: c)])
    (.mod r (y :: c)) abc2 d2 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  -- y false, x true
  have a3 := dr_a4 (p := p) (H := H) (F := F) r y (x :: c) (good_mod_r gA) (by omega)
  have b3 := dr_a3 (p := p) (H := H) (F := F) (r := r) (s := q) x c hq1 (good_mod_r gxc) (by omega)
  have c3 := dr_a6 (p := p) (H := H) (F := F) q y c (good_mod_r gyc) (by omega)
  have ab3 := dr_cut (Γ := [.mod r (y :: x :: c), x]) (Δ := [y, .mod q c]) (.mod r (x :: c)) a3 b3
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have abc3 := dr_cut (Γ := [.mod r (y :: x :: c), x]) (Δ := [y, .mod q (y :: c)]) (.mod q c)
    ab3 c3 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have FT := dr_cut (Γ := [.mod r (y :: x :: c), x]) (Δ := [y, .mod r (x :: y :: c)])
    (.mod q (y :: c)) abc3 d1 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  -- y false, x false
  have b4 := dr_a4 (p := p) (H := H) (F := F) r x c (good_mod_r gxc) (by omega)
  have c4 := dr_a6 (p := p) (H := H) (F := F) r y c (good_mod_r gyc) (by omega)
  have ab4 := dr_cut (Γ := [.mod r (y :: x :: c)]) (Δ := [y, x, .mod r c]) (.mod r (x :: c)) a3 b4
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have abc4 := dr_cut (Γ := [.mod r (y :: x :: c)]) (Δ := [y, x, .mod r (y :: c)]) (.mod r c)
    ab4 c4 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have FF := dr_cut (Γ := [.mod r (y :: x :: c)]) (Δ := [y, x, .mod r (x :: y :: c)])
    (.mod r (y :: c)) abc4 d2 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  -- combine
  have T := dr_cut (Γ := [.mod r (y :: x :: c), y]) (Δ := [.mod r (x :: y :: c)]) x TF TT
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have Fb := dr_cut (Γ := [.mod r (y :: x :: c)]) (Δ := [y, .mod r (x :: y :: c)]) x FF FT
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  exact dr_cut (Γ := [.mod r (y :: x :: c)]) (Δ := [.mod r (x :: y :: c)]) y Fb T
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)

/-- The move-to-front family: `MOD_r(a ++ x :: bl) ⊢ MOD_r(x :: (a ++ bl))`. -/
def mfS (x : Fm) (bl a : List Fm) (r : ℕ) : Seq := idS (a ++ x :: bl) (x :: (a ++ bl)) r

theorem mf_step (hp : 0 < p) (hk : 5 ≤ b.k) (x : Fm) (bl : List Fm) (y : Fm) (a : List Fm)
    (g : Good b (.mod 0 (y :: (a ++ x :: bl)))) {r : ℕ} (hr : r < p) :
    DR p F b ((List.range p).map (mfS x bl a)) 83 (mfS x bl (y :: a) r) := by
  have g1 : Good b (.mod 0 (y :: x :: (a ++ bl))) :=
    good_mod_perm (List.perm_middle.cons y) g
  have g2 : Good b (.mod 0 (x :: y :: (a ++ bl))) := good_mod_perm (List.Perm.swap x y _) g1
  have lift : DR p F b ((List.range p).map (mfS x bl a)) 19
      ([.mod r (y :: (a ++ x :: bl))], [.mod r (y :: x :: (a ++ bl))]) :=
    lift_step hp hk y (a ++ x :: bl) (x :: (a ++ bl)) g g1 hr
  have sw := swap2 (H := (List.range p).map (mfS x bl a)) (F := F) hp hk x y (a ++ bl) g2 r
  exact dr_cut (Γ := [.mod r (y :: (a ++ x :: bl))]) (Δ := [.mod r (x :: y :: (a ++ bl))])
    (.mod r (y :: x :: (a ++ bl))) lift sw (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)

theorem mf_fam (hp : 0 < p) (hk : 5 ≤ b.k) (x : Fm) (bl : List Fm) :
    ∀ a : List Fm, Good b (.mod 0 (a ++ x :: bl)) →
      DB p F b [] (p * (83 * a.length + 1)) ((List.range p).map (mfS x bl a))
  | [], g => by
      have := db_family (p := p) (F := F) (b := b) (H := []) (m := 1) (mfS x bl [])
        (List.range p) (fun r _ => dr_ax (.mod r (x :: bl)) (good_mod_r g) (by omega))
      exact db_mono this (by simp) (fun _ h => h) (fun _ h => h)
  | y :: a, g => by
      have ih := mf_fam hp hk x bl a (good_mod_sub (List.sublist_cons_self _ _) g)
      have st := db_family (p := p) (F := F) (b := b) (H := (List.range p).map (mfS x bl a))
        (m := 83) (mfS x bl (y :: a)) (List.range p)
        (fun r hr => mf_step hp hk x bl y a g (List.mem_range.1 hr))
      exact db_trans ih st (fun S h => List.mem_append_right _ h)
        (by simp only [List.length_range, List.length_cons]; nlinarith)

theorem perm_fam (hp : 0 < p) (hk : 5 ≤ b.k) :
    ∀ (l' l : List Fm), l.Perm l' → Good b (.mod 0 l) →
      DB p F b [] (100 * p * (l.length + 1) ^ 2) ((List.range p).map (idS l l'))
  | [], l, h, g => by
      rw [List.perm_nil] at h; subst h
      have := db_family (p := p) (F := F) (b := b) (H := []) (m := 1) (idS [] [])
        (List.range p) (fun r _ => dr_ax (.mod r []) (good_mod_r g) (by omega))
      exact db_mono this (by simp; omega) (fun _ h => h) (fun _ h => h)
  | x :: t', l, h, g => by
      have hx : x ∈ l := h.symm.subset (List.mem_cons_self ..)
      obtain ⟨a, bl, rfl⟩ := List.append_of_mem hx
      have h' : (a ++ bl).Perm t' := (List.perm_middle.symm.trans h).cons_inv
      have gab : Good b (.mod 0 (a ++ bl)) :=
        good_mod_sub ((List.sublist_cons_self x bl).append_left a) g
      have gA : Good b (.mod 0 (x :: (a ++ bl))) := good_mod_perm List.perm_middle g
      have gB : Good b (.mod 0 (x :: t')) := good_mod_perm h g
      have ih := perm_fam hp hk t' (a ++ bl) h' gab
      have lift := db_family (p := p) (F := F) (b := b) (H := (List.range p).map (idS (a ++ bl) t'))
        (m := 19) (idS (x :: (a ++ bl)) (x :: t')) (List.range p)
        (fun r hr => lift_step hp hk x (a ++ bl) t' gA gB (List.mem_range.1 hr))
      have mf := mf_fam (F := F) hp hk x bl a g
      have s1 := db_seq ih (db_mono lift le_rfl (fun _ h => h) (fun _ h => by simpa using h))
      have s2 := db_seq s1 (db_mono mf le_rfl (fun _ h => h) (fun _ h => by simp at h))
      have comp := db_family (p := p) (F := F) (b := b)
        (H := (List.range p).map (mfS x bl a) ++ (List.range p).map (idS (x :: (a ++ bl)) (x :: t')))
        (m := 3) (idS (a ++ x :: bl) (x :: t')) (List.range p) (fun r hr => by
          have m1 := dr_hyp (p := p) (F := F) (b := b)
            (H := (List.range p).map (mfS x bl a) ++
              (List.range p).map (idS (x :: (a ++ bl)) (x :: t')))
            (List.mem_append_left _ (mem_fam (S := mfS x bl a) (List.mem_range.1 hr)))
          have m2 := dr_hyp (p := p) (F := F) (b := b)
            (H := (List.range p).map (mfS x bl a) ++
              (List.range p).map (idS (x :: (a ++ bl)) (x :: t')))
            (List.mem_append_right _ (mem_fam (S := idS (x :: (a ++ bl)) (x :: t'))
              (List.mem_range.1 hr)))
          unfold mfS idS at m1; unfold idS at m2 ⊢
          have gl : Good b (.mod 0 (a ++ x :: bl)) := g
          exact dr_cut (Γ := [.mod r (a ++ x :: bl)]) (Δ := [.mod r (x :: t')])
            (.mod r (x :: (a ++ bl))) m1 m2 (by sbt) (by sbt) (by sbt) (by sbt) (by okt)
            (by okt))
      have ha : a.length ≤ (a ++ bl).length := by simp
      refine db_trans s2 comp (fun S hS => ?_) ?_
      · rcases List.mem_append.1 hS with h | h
        · exact List.mem_append_right _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h))
      · simp only [List.length_range, List.length_append, List.length_cons] at ha ⊢
        nlinarith [Nat.mul_le_mul_left p ha]

/-- **Permutation invariance**: `MOD_r(l) ⊢ MOD_r(l')` for `l ~ l'`, in at most
`100 p (|l| + 1)² + 34 |l| + 40` lines. -/
theorem mod_perm (hp : 0 < p) (hk : 5 ≤ b.k) {H : List Seq} {r : ℕ} {l l' : List Fm}
    (h : l.Perm l') (g : Good b (.mod 0 l)) :
    DR p F b H (100 * p * (l.length + 1) ^ 2 + 34 * l.length + 40) ([.mod r l], [.mod r l']) := by
  have g' : Good b (.mod 0 l') := good_mod_perm h g
  have fam := db_mono (H' := H) (T' := [idS l l' (r % p)]) (perm_fam (F := F) hp hk l' l h g)
    le_rfl (fun S hS => by rw [List.mem_singleton] at hS; subst hS; exact mem_fam (Nat.mod_lt _ hp))
    (by simp)
  unfold idS at fam
  have c1 := mod_congr (H := H) (F := F) hp hk l (r := r) (r' := r % p) (Nat.mod_mod _ _).symm g
  have c2 := mod_congr (H := H) (F := F) hp hk l' (r := r % p) (r' := r) (Nat.mod_mod _ _) g'
  have x1 := dr_cut (Γ := [.mod r l]) (Δ := [.mod (r % p) l']) (.mod (r % p) l) c1 fam
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have x2 := dr_cut (Γ := [.mod r l]) (Δ := [.mod r l']) (.mod (r % p) l') x1 c2
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  rw [← h.length_eq] at x2
  exact dr_le x2 (by nlinarith)

/-! ## Scaling -/

/-- `c` copies of `l`, concatenated. -/
def rpt (c : ℕ) (l : List Fm) : List Fm := (List.replicate c l).flatten

theorem rpt_zero (l : List Fm) : rpt 0 l = [] := rfl

theorem rpt_succ (c : ℕ) (l : List Fm) : rpt (c + 1) l = l ++ rpt c l := by
  simp [rpt, List.replicate_succ]

theorem length_rpt (c : ℕ) (l : List Fm) : (rpt c l).length = c * l.length := by
  induction c with
  | zero => simp [rpt]
  | succ c ih => rw [rpt_succ, List.length_append, ih]; ring

theorem rpt_sublist (l : List Fm) {c : ℕ} : ∀ {C : ℕ}, c ≤ C → List.Sublist (rpt c l) (rpt C l)
  | 0, h => by rw [Nat.le_zero.1 h]
  | C + 1, h => by
      rcases Nat.lt_or_ge c (C + 1) with h' | h'
      · rw [rpt_succ]; exact (rpt_sublist l (by omega)).trans (List.sublist_append_right _ _)
      · rw [show c = C + 1 by omega]

theorem mod_scale_aux (hp : 0 < p) (hk : 5 ≤ b.k) {H : List Seq} {r : ℕ} (l : List Fm)
    (gl : Good b (.mod 0 l)) (C : ℕ) (g : Good b (.mod 0 (rpt C l))) :
    ∀ c ≤ C, DR p F b H (2 + c * (p * (19 * l.length + 2) + 17 * (C + 2) * (l.length + 1) + 43))
      ([.mod r l], [.mod (c * r) (rpt c l)])
  | 0, _ => by
      have g0 : Good b (.mod 0 ([] : List Fm)) := good_mod_sub (List.nil_sublist _) gl
      rw [rpt_zero]
      exact dr_le (dr_weak (dr_nil (r := 0 * r) (by simp) (good_mod_r g0) (by omega)) (by simp)
        (by simp) (by okt)) (by omega)
  | c + 1, hc => by
      have ih := mod_scale_aux hp hk (H := H) (r := r) l gl C g c (by omega)
      have gc : Good b (.mod 0 (l ++ rpt c l)) := by
        rw [← rpt_succ]; exact good_mod_sub (rpt_sublist l hc) g
      have gc' : Good b (.mod 0 (rpt c l)) := good_mod_sub (List.sublist_append_right _ _) gc
      have a := mod_add (H := H) (F := F) (r := r) (s := c * r) (u := (c + 1) * r) hp hk l (rpt c l)
        (by rw [show (c + 1) * r = r + c * r by ring]) gc
      have := dr_cut (Γ := [.mod r l]) (Δ := [.mod ((c + 1) * r) (l ++ rpt c l)])
        (.mod (c * r) (rpt c l)) ih a (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
      rw [rpt_succ]
      refine dr_le this ?_
      rw [length_rpt]
      have h1 : c * l.length ≤ C * (l.length + 1) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith

/-- **Scaling**: `MOD_r(l) ⊢ MOD_{c r}(l, …, l)` (`c` copies), in at most
`2 + c (p (19 |l| + 2) + 17 (c + 2) (|l| + 1) + 43)` lines. -/
theorem mod_scale (hp : 0 < p) (hk : 5 ≤ b.k) {H : List Seq} {r : ℕ} (l : List Fm) (c : ℕ)
    (gl : Good b (.mod 0 l)) (g : Good b (.mod 0 (rpt c l))) :
    DR p F b H (2 + c * (p * (19 * l.length + 2) + 17 * (c + 2) * (l.length + 1) + 43))
      ([.mod r l], [.mod (c * r) (rpt c l)]) :=
  mod_scale_aux hp hk l gl c g c le_rfl

/-! ## Case split on the residue -/

/-- `MOD_0(l), …, MOD_{p-1}(l)`. -/
def resL (p : ℕ) (l : List Fm) : List Fm := (List.range p).map (fun r => Fm.mod r l)

theorem length_resL (l : List Fm) : (resL p l).length = p := by simp [resL]

theorem mem_resL {l : List Fm} {r : ℕ} (hr : r < p) : Fm.mod r l ∈ resL p l :=
  List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩

theorem good_resL {l : List Fm} (g : Good b (.mod 0 l)) : ∀ φ ∈ resL p l, Good b φ := by
  intro φ hφ
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hφ
  exact good_mod_r g

/-- Cutting a list of formulas `Δ0` out of the succedent. -/
theorem dr_cuts {H : List Seq} {m : ℕ} {Γ Δ : List Fm} :
    ∀ (Δ0 : List Fm) {n : ℕ}, DR p F b H n (Γ, Δ0 ++ Δ) → Ok b (Γ, Δ0 ++ Δ) →
      (∀ χ ∈ Δ0, DR p F b H m (χ :: Γ, Δ)) → DR p F b H (n + Δ0.length * (m + 3)) (Γ, Δ)
  | [], n, h, _, _ => by simpa using h
  | χ :: Δ0, n, h, o, hc => by
      have o2 : Ok b (χ :: Γ, Δ0 ++ Δ) :=
        ok_sub o (fun φ hφ => by simp at hφ ⊢; tauto) (by simp; omega)
      have c := dr_cut (Γ := Γ) (Δ := Δ0 ++ Δ) χ h (hc χ (by simp)) (List.Subset.refl _)
        (List.Subset.refl _) (List.Subset.refl _) (List.subset_append_right _ _) o o2
      have o3 : Ok b (Γ, Δ0 ++ Δ) := ok_sub o (fun φ hφ => by simp at hφ ⊢; tauto) (by simp)
      have ih := dr_cuts Δ0 c o3 (fun χ' h' => hc χ' (by simp [h']))
      exact dr_le ih (by simp; ring_nf; omega)

theorem cases_step (hp : 0 < p) (hk : 2 * p + 1 ≤ b.k) (hk3 : 3 ≤ b.k) (φ : Fm) (t : List Fm)
    (g : Good b (.mod 0 (φ :: t))) :
    DR p F b [([], resL p t)] (10 * p + 5) ([], resL p (φ :: t)) := by
  have gφ : Good b φ := good_mod_mem (List.mem_cons_self ..) g
  have gt : Good b (.mod 0 t) := good_mod_sub (List.sublist_cons_self _ _) g
  have Rt := good_resL (p := p) gt
  have Rφ := good_resL (p := p) g
  have Z := dr_hyp (p := p) (F := F) (b := b) (H := [([], resL p t)]) (List.mem_singleton_self _)
  -- φ false
  have zF := dr_weak (S := ([], resL p t ++ φ :: resL p (φ :: t))) Z (by simp)
    (List.subset_append_left _ _) ⟨by simp [length_resL]; omega, by
      intro ψ hψ; simp only [List.nil_append, List.mem_append, List.mem_cons] at hψ
      rcases hψ with h | rfl | h
      · exact Rt ψ h
      · exact gφ
      · exact Rφ ψ h⟩
  have F1 := dr_cuts (m := 2) (Γ := []) (Δ := φ :: resL p (φ :: t)) (resL p t) zF
    ⟨by simp [length_resL]; omega, by
      intro ψ hψ; simp only [List.nil_append, List.mem_append, List.mem_cons] at hψ
      rcases hψ with h | rfl | h
      · exact Rt ψ h
      · exact gφ
      · exact Rφ ψ h⟩
    (fun χ hχ => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hχ
      have hr' := List.mem_range.1 hr
      have a6 := dr_a6 (p := p) (H := [([], resL p t)]) (F := F) r φ t (good_mod_r g) hk3
      exact dr_weak a6 (List.Subset.refl _) (by
          intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl
          · simp
          · exact List.mem_cons_of_mem _ (mem_resL hr'))
        ⟨by simp [length_resL]; omega, by
          intro ψ hψ; simp only [List.cons_append, List.nil_append, List.mem_cons] at hψ
          rcases hψ with rfl | rfl | h
          · exact good_mod_r gt
          · exact gφ
          · exact Rφ ψ h⟩)
  -- φ true
  have zT := dr_weak (S := ([φ], resL p t ++ resL p (φ :: t))) Z (by simp)
    (List.subset_append_left _ _) ⟨by simp [length_resL]; omega, by
      intro ψ hψ; simp only [List.cons_append, List.nil_append, List.mem_append, List.mem_cons] at hψ
      rcases hψ with rfl | h | h
      · exact gφ
      · exact Rt ψ h
      · exact Rφ ψ h⟩
  have T1 := dr_cuts (m := 2) (Γ := [φ]) (Δ := resL p (φ :: t)) (resL p t) zT
    ⟨by simp [length_resL]; omega, by
      intro ψ hψ; simp only [List.cons_append, List.nil_append, List.mem_append, List.mem_cons] at hψ
      rcases hψ with rfl | h | h
      · exact gφ
      · exact Rt ψ h
      · exact Rφ ψ h⟩
    (fun χ hχ => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hχ
      have hr' := List.mem_range.1 hr
      have a5 := dr_a5 (p := p) (H := [([], resL p t)]) (F := F) (r := (r + 1) % p) (s := r) φ t
        (Nat.mod_mod _ _).symm (good_mod_r g) hk3
      exact dr_weak a5 (by sbt) (by
          intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          subst hψ; exact mem_resL (Nat.mod_lt _ hp))
        ⟨by simp [length_resL]; omega, by
          intro ψ hψ; simp only [List.cons_append, List.nil_append, List.mem_cons] at hψ
          rcases hψ with rfl | rfl | h
          · exact good_mod_r gt
          · exact gφ
          · exact Rφ ψ h⟩)
  have := dr_cut (Γ := []) (Δ := resL p (φ :: t)) φ F1 T1 (List.Subset.refl _)
    (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _)
    ⟨by simp [length_resL]; omega, by
      intro ψ hψ; simp only [List.nil_append, List.mem_cons] at hψ
      rcases hψ with rfl | h
      · exact gφ
      · exact Rφ ψ h⟩
    ⟨by simp [length_resL]; omega, by
      intro ψ hψ; simp only [List.cons_append, List.nil_append, List.mem_cons] at hψ
      rcases hψ with rfl | h
      · exact gφ
      · exact Rφ ψ h⟩
  exact dr_le this (by simp [length_resL]; omega)

theorem cases_aux (hp : 0 < p) (hk : 2 * p + 1 ≤ b.k) (hk3 : 3 ≤ b.k) :
    ∀ l : List Fm, Good b (.mod 0 l) →
      DR p F b [] (2 + l.length * (10 * p + 5)) ([], resL p l)
  | [], g => by
      have := dr_nil (p := p) (H := []) (F := F) (r := 0) (Nat.zero_mod p) g (by omega)
      exact dr_le (dr_weak this (by simp) (by
          intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          subst hψ; exact mem_resL hp)
        ⟨by simp [length_resL]; omega, by simpa using good_resL (p := p) g⟩) (by simp)
  | φ :: t, g => by
      have ih := cases_aux hp hk hk3 t (good_mod_sub (List.sublist_cons_self _ _) g)
      have st := cases_step (F := F) hp hk hk3 φ t g
      exact db_trans ih st (fun S h => List.mem_append_right _ (by simpa using h))
        (by simp only [List.length_cons]; nlinarith)

/-- **Case split on the residue**: `⊢ MOD_0(l), …, MOD_{p-1}(l)` in `2 + |l| (10 p + 5)` lines,
with at most `2 p + 1` formulas per line. -/
theorem mod_cases (hp : 0 < p) (hk : 2 * p + 1 ≤ b.k) (hk3 : 3 ≤ b.k) {H : List Seq} (l : List Fm)
    (g : Good b (.mod 0 l)) : DR p F b H (2 + l.length * (10 * p + 5)) ([], resL p l) :=
  db_mono (cases_aux hp hk hk3 l g) le_rfl (fun _ h => h) (by simp)

theorem dr_orR {H : List Seq} {n : ℕ} {Γ Δ l : List Fm} {φ : Fm} (h : DR p F b H n (Γ, φ :: Δ))
    (hφ : φ ∈ l) (o : Ok b (Γ, .or l :: Δ)) : DR p F b H (n + 1) (Γ, .or l :: Δ) :=
  db_trans h (db_line (H := [(Γ, φ :: Δ)]) (step_orR hφ (by simp)) o)
    (fun _ h => List.mem_append_right _ h) le_rfl

theorem dr_orR_all {H : List Seq} {Γ Δ l : List Fm} :
    ∀ (Δ0 : List Fm) {n : ℕ}, (∀ φ ∈ Δ0, φ ∈ l) → DR p F b H n (Γ, Δ0 ++ (.or l :: Δ)) →
      Ok b (Γ, Δ0 ++ (.or l :: Δ)) → DR p F b H (n + 2 * Δ0.length) (Γ, .or l :: Δ)
  | [], n, _, h, _ => by simpa using h
  | φ :: Δ0, n, hl, h, o => by
      have o1 : Ok b (Γ, .or l :: (Δ0 ++ .or l :: Δ)) :=
        ok_sub o (fun ψ hψ => by simp at hψ ⊢; tauto) (by simp)
      have h1 := dr_orR (l := l) h (hl φ (by simp)) o1
      have o2 : Ok b (Γ, Δ0 ++ .or l :: Δ) :=
        ok_sub o (fun ψ hψ => by simp at hψ ⊢; tauto) (by simp)
      have h2 := dr_weak (S := (Γ, Δ0 ++ .or l :: Δ)) h1 (List.Subset.refl _)
        (fun ψ hψ => by simp at hψ ⊢; tauto) o2
      have := dr_orR_all Δ0 (fun ψ hψ => hl ψ (by simp [hψ])) h2 o2
      exact dr_le this (by simp; omega)

/-- **Case split as one formula**: `⊢ OR(MOD_0(l), …, MOD_{p-1}(l))`, one level deeper. -/
theorem mod_cases_or (hp : 0 < p) (hk : 2 * p + 1 ≤ b.k) (hk3 : 3 ≤ b.k) {H : List Seq}
    (l : List Fm) (g : Good b (.mod 0 l)) (go : Good b (.or (resL p l))) :
    DR p F b H (2 + l.length * (10 * p + 5) + 2 * p + 1) ([], [.or (resL p l)]) := by
  have Z := mod_cases (H := H) (F := F) hp hk hk3 l g
  have o : Ok b ([], resL p l ++ [.or (resL p l)]) := ⟨by simp [length_resL]; omega, by
    intro ψ hψ; simp only [List.nil_append, List.mem_append, List.mem_singleton] at hψ
    rcases hψ with h | rfl
    · exact good_resL g ψ h
    · exact go⟩
  have Z1 := dr_weak (S := ([], resL p l ++ [.or (resL p l)])) Z (by simp)
    (List.subset_append_left _ _) o
  have := dr_orR_all (Δ := []) (resL p l) (fun _ h => h) Z1 o
  exact dr_le this (by simp [length_resL]; omega)

/-! ## The lemmas as statements about `FProof`

Each lemma is instantiated with the bound given by one gate of its statement (`gateBd`): depth and
formula size of that gate, and `5` (or `2 p + 1`) formulas per line. -/

/-- The bound of one gate `φ`: depth and size of `φ`, at most `k` formulas per line. -/
def gateBd (φ : Fm) (k : ℕ) : Bd := ⟨φ.depth, φ.size, k⟩

theorem good_gate (φ : Fm) (k : ℕ) : Good (gateBd φ k) φ := ⟨le_rfl, le_rfl⟩

theorem good_or_mem {l : List Fm} {φ : Fm} (hφ : φ ∈ l) (h : Good b (.or l)) : Good b φ := by
  have h1 := h.dep; have h2 := h.sz
  rw [size_or] at h2; rw [depth_or] at h1
  exact ⟨by have := depth_le_depthL hφ; omega, by have := size_le_sizeL hφ; omega⟩

theorem mod_congr_fproof (hp : 0 < p) {r r' : ℕ} (l : List Fm) (h : r % p = r' % p) :
    ∃ L, FProof p F L ∧ ([.mod r l], [.mod r' l]) ∈ L ∧ L.length ≤ 17 * (l.length + 1) ∧
      FDepthLe (Fm.mod 0 l).depth L ∧
      fSize L ≤ 17 * (l.length + 1) * (5 * (Fm.mod 0 l).size) := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := db_proof (mod_congr (F := F) (b := gateBd (.mod 0 l) 5)
    (H := []) hp le_rfl l h (good_gate _ _))
  exact ⟨L, h1, h2 _ (List.mem_singleton_self _), h3, h4, h5⟩

theorem mod_add_fproof (hp : 0 < p) {r s u : ℕ} (l l' : List Fm) (hu : u % p = (r + s) % p) :
    ∃ L, FProof p F L ∧ ([.mod r l, .mod s l'], [.mod u (l ++ l')]) ∈ L ∧
      L.length ≤ p * (19 * l.length + 2) + 34 * l.length + 17 * l'.length + 40 ∧
      FDepthLe (Fm.mod 0 (l ++ l')).depth L ∧
      fSize L ≤ (p * (19 * l.length + 2) + 34 * l.length + 17 * l'.length + 40) *
        (5 * (Fm.mod 0 (l ++ l')).size) := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := db_proof (mod_add (F := F)
    (b := gateBd (.mod 0 (l ++ l')) 5) (H := []) hp le_rfl l l' hu (good_gate _ _))
  exact ⟨L, h1, h2 _ (List.mem_singleton_self _), h3, h4, h5⟩

theorem mod_split_fproof (hp : 0 < p) {r s t : ℕ} (l l' : List Fm) (hu : (s + t) % p = r % p) :
    ∃ L, FProof p F L ∧ ([.mod r (l ++ l'), .mod s l], [.mod t l']) ∈ L ∧
      L.length ≤ p * (19 * l.length + 2) + 34 * l.length + 17 * l'.length + 40 ∧
      FDepthLe (Fm.mod 0 (l ++ l')).depth L ∧
      fSize L ≤ (p * (19 * l.length + 2) + 34 * l.length + 17 * l'.length + 40) *
        (5 * (Fm.mod 0 (l ++ l')).size) := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := db_proof (mod_split (F := F)
    (b := gateBd (.mod 0 (l ++ l')) 5) (H := []) hp le_rfl l l' hu (good_gate _ _))
  exact ⟨L, h1, h2 _ (List.mem_singleton_self _), h3, h4, h5⟩

theorem mod_perm_fproof (hp : 0 < p) {r : ℕ} {l l' : List Fm} (h : l.Perm l') :
    ∃ L, FProof p F L ∧ ([.mod r l], [.mod r l']) ∈ L ∧
      L.length ≤ 100 * p * (l.length + 1) ^ 2 + 34 * l.length + 40 ∧
      FDepthLe (Fm.mod 0 l).depth L ∧
      fSize L ≤ (100 * p * (l.length + 1) ^ 2 + 34 * l.length + 40) * (5 * (Fm.mod 0 l).size) := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := db_proof (mod_perm (F := F) (b := gateBd (.mod 0 l) 5)
    (H := []) (r := r) hp le_rfl h (good_gate _ _))
  exact ⟨L, h1, h2 _ (List.mem_singleton_self _), h3, h4, h5⟩

theorem mod_insert_fproof (hp : 0 < p) {r : ℕ} (φ : Fm) (l : List Fm) :
    ∃ L, FProof p F L ∧ ([.mod r l], [.mod r (List.replicate p φ ++ l)]) ∈ L ∧
      L.length ≤ p * (19 * p + 2) + 42 * p + 17 * l.length + 50 ∧
      FDepthLe (Fm.mod 0 (List.replicate p φ ++ l)).depth L ∧
      fSize L ≤ (p * (19 * p + 2) + 42 * p + 17 * l.length + 50) *
        (5 * (Fm.mod 0 (List.replicate p φ ++ l)).size) := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := db_proof (mod_insert (F := F)
    (b := gateBd (.mod 0 (List.replicate p φ ++ l)) 5) (H := []) (r := r) hp le_rfl φ l
    (good_gate _ _))
  exact ⟨L, h1, h2 _ (List.mem_singleton_self _), h3, h4, h5⟩

theorem mod_delete_fproof (hp : 0 < p) {r : ℕ} (φ : Fm) (l : List Fm) :
    ∃ L, FProof p F L ∧ ([.mod r (List.replicate p φ ++ l)], [.mod r l]) ∈ L ∧
      L.length ≤ p * (19 * p + 2) + 42 * p + 17 * l.length + 50 ∧
      FDepthLe (Fm.mod 0 (List.replicate p φ ++ l)).depth L ∧
      fSize L ≤ (p * (19 * p + 2) + 42 * p + 17 * l.length + 50) *
        (5 * (Fm.mod 0 (List.replicate p φ ++ l)).size) := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := db_proof (mod_delete (F := F)
    (b := gateBd (.mod 0 (List.replicate p φ ++ l)) 5) (H := []) (r := r) hp le_rfl φ l
    (good_gate _ _))
  exact ⟨L, h1, h2 _ (List.mem_singleton_self _), h3, h4, h5⟩

theorem mod_scale_fproof (hp : 0 < p) {r : ℕ} (l : List Fm) (c : ℕ) :
    ∃ L, FProof p F L ∧ ([.mod r l], [.mod (c * r) (rpt c l)]) ∈ L ∧
      L.length ≤ 2 + c * (p * (19 * l.length + 2) + 17 * (c + 2) * (l.length + 1) + 43) ∧
      FDepthLe (Fm.mod 0 (l ++ rpt c l)).depth L ∧
      fSize L ≤ (2 + c * (p * (19 * l.length + 2) + 17 * (c + 2) * (l.length + 1) + 43)) *
        (5 * (Fm.mod 0 (l ++ rpt c l)).size) := by
  have g := good_gate (.mod 0 (l ++ rpt c l)) 5
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := db_proof (mod_scale (F := F) (H := []) (r := r) hp le_rfl l c
    (good_mod_sub (List.sublist_append_left _ _) g) (good_mod_sub (List.sublist_append_right _ _) g))
  exact ⟨L, h1, h2 _ (List.mem_singleton_self _), h3, h4, h5⟩

theorem mod_cases_fproof (hp : 0 < p) (l : List Fm) :
    ∃ L, FProof p F L ∧ (([], resL p l) : Seq) ∈ L ∧ L.length ≤ 2 + l.length * (10 * p + 5) ∧
      FDepthLe (Fm.mod 0 l).depth L ∧
      fSize L ≤ (2 + l.length * (10 * p + 5)) * ((2 * p + 3) * (Fm.mod 0 l).size) := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := db_proof (mod_cases (F := F)
    (b := gateBd (.mod 0 l) (2 * p + 3)) (H := []) hp (by simp [gateBd]) (by simp [gateBd]) l
    (good_gate _ _))
  exact ⟨L, h1, h2 _ (List.mem_singleton_self _), h3, h4, h5⟩

theorem mod_cases_or_fproof (hp : 0 < p) (l : List Fm) :
    ∃ L, FProof p F L ∧ (([], [.or (resL p l)]) : Seq) ∈ L ∧
      L.length ≤ 2 + l.length * (10 * p + 5) + 2 * p + 1 ∧
      FDepthLe (Fm.or (resL p l)).depth L ∧
      fSize L ≤ (2 + l.length * (10 * p + 5) + 2 * p + 1) *
        ((2 * p + 3) * (Fm.or (resL p l)).size) := by
  have g := good_gate (.or (resL p l)) (2 * p + 3)
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := db_proof (mod_cases_or (F := F) (H := []) hp
    (by simp [gateBd]) (by simp [gateBd]) l (good_or_mem (mem_resL hp) g) g)
  exact ⟨L, h1, h2 _ (List.mem_singleton_self _), h3, h4, h5⟩

end FModLib

end SATurday.ProofComplexity
