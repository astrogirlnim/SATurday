import Theory.ProofComplexity.FregeModPang
import Theory.ProofComplexity.TseitinIndexed

/-!
# Positive control for the repaired R4 pin: Tseitin mod `p` in depth-1 `FRefutes p`

For a prime `p`, a graph `G` on `n` vertices of maximum degree `D`, and a charge `b` with
`Σ_v b_v ≠ 0`, the one-hot Tseitin mod `p` CNF `tcnf G p b` (TseitinBool.lean, the encoding the
lower bounds use, at `q = p`) has a refutation in the repaired calculus `FRefutes p 1` of size
polynomial in `n` and `|E|` (`tseitin_frefutes`, explicit bound `tsLines p n D |E|`); for the
cubic expanders `cubFam m` of the lower-bound files, `tseitin_cubFam_frefutes`.

Route (direct, using the `Pang` translation `trF` of linear equations over `F_p` and its
combination step `FModPang.comb_core`; no `Pang.Refutation` is built):
* `hpol G b v = Σ_e sgn(v,e) y_e - b_v` with `y_e = Σ_{j<p} j x_{e,j}`: the vertex equation.
  Its gate `trF vs (hpol G b v)` is `MOD_{p, b_v}` of the one-hot atoms with multiplicities.
* `vertex`: `⊢ trF vs (hpol G b v)` from the clauses, by a case tree over the values of the
  (at most `D`) edges at `v` (`tree`, from the "at least one value" clauses and `OR`-left).  At a
  leaf (`leaf`) either the forbidden-labelling clause `vC` refutes the branch, or the gate is
  evaluated (`eval_list`): atoms of the branch are true, every other atom with a nonzero
  coefficient is refuted by an "at most one value" clause, and the count of true atoms is the
  net flow, `≡ b_v` (`count_hpol`).  `(p + 1)^D (3 D + 20 N + p + 13)` lines per vertex.
* `sum_vertices`: add the vertex gates one by one with `comb_core` (Gaussian elimination: the
  sum of all vertex equations is the constant `-Σ_v b_v`, `sum_hpol`), then cut with the axiom
  `MOD_{p,r}() ⊢` for `r ≢ 0`.

All lines are depth 1.  Standard mathematics (the textbook upper bound for Tseitin mod `p` /
`Count_p`-type principles in AC0[p]-Frege); new here only as a check of this repository's pinned
calculus, with explicit bounds.

Together with the bounded-depth Frege lower bounds for Tseitin mod `p` on expanders (Ben-Sasson,
not formalized here), this separates the repaired pin from the MOD-free (legacy) calculus.  No
bounded-depth Frege lower bound is formalized in the repository, so that separation is not a Lean
theorem.
-/

open SATurday.ProofComplexity SATurday.ProofComplexity.FModLib SATurday.ProofComplexity.TseitinPC
  FModPang MvPolynomial

namespace FModTseitin

noncomputable section
open Classical

/-! ## Generic derivations -/

section Generic

variable {p : ℕ} {F : CNF} {b : Bd}

theorem ok_of {S : Seq} (h1 : S.1.length + S.2.length ≤ b.k)
    (h2 : ∀ φ ∈ S.1 ++ S.2, Good b φ) : Ok b S := ⟨h1, h2⟩

/-- A list of variables. -/
def Atoms (Γ : List Fm) : Prop := ∀ ψ ∈ Γ, ∃ x, ψ = .var x

theorem good_atom (hw : 2 ≤ b.w) {ψ : Fm} (h : ∃ x, ψ = .var x) : Good b ψ := by
  obtain ⟨x, rfl⟩ := h; exact ⟨by simp [Fm.depth], by simp [Fm.size]; omega⟩

theorem good_neg_atom (hw : 2 ≤ b.w) {ψ : Fm} (h : ∃ x, ψ = .var x) : Good b (.neg ψ) := by
  obtain ⟨x, rfl⟩ := h; exact ⟨by simp [Fm.depth], by simp [Fm.size]; omega⟩

theorem atoms_cons {φ : Fm} {Γ : List Fm} (h : ∃ x, φ = .var x) (hΓ : Atoms Γ) :
    Atoms (φ :: Γ) := by
  intro ψ hψ; rcases List.mem_cons.1 hψ with rfl | h'
  · exact h
  · exact hΓ ψ h'

/-- `Γ ⊢ φ` for `φ ∈ Γ`, in 2 lines. -/
theorem dr_mem {H : List Seq} {Γ : List Fm} {φ : Fm} (hφ : φ ∈ Γ) (hΓ : Atoms Γ) (hw : 2 ≤ b.w)
    (hk : Γ.length + 2 ≤ b.k) : DR p F b H 2 (Γ, [φ]) := by
  have g : Good b φ := good_atom hw (hΓ φ hφ)
  exact dr_weak (dr_ax φ g (by omega)) (by simpa using hφ) (by simp)
    (ok_of (by simp; omega) (by
      intro ψ hψ; simp only [List.mem_append, List.mem_singleton] at hψ
      rcases hψ with h | rfl
      · exact good_atom hw (hΓ ψ h)
      · exact g))

/-- `¬φ, Γ ⊢` for `φ ∈ Γ`, in 3 lines. -/
theorem dr_neg_mem {H : List Seq} {Γ : List Fm} {φ : Fm} (hφ : φ ∈ Γ) (hΓ : Atoms Γ)
    (hw : 2 ≤ b.w) (hk : Γ.length + 2 ≤ b.k) : DR p F b H 3 (.neg φ :: Γ, []) := by
  have a := dr_mem (p := p) (F := F) (H := H) hφ hΓ hw hk
  refine db_trans a (db_line (H := [(Γ, [φ])]) (step_negL φ Γ [] (by simp)) (ok_of
    (by simp; omega) ?_)) (fun _ h => List.mem_append_right _ h) le_rfl
  intro ψ hψ; simp only [List.append_nil, List.mem_cons] at hψ
  rcases hψ with rfl | h
  · exact good_neg_atom hw (hΓ φ hφ)
  · exact good_atom hw (hΓ ψ h)

/-- Closes `Ok b S` for a concrete sequent, from `Good` facts in the context (including a
hypothesis `∀ ψ ∈ Γ, Good b ψ` for list variables `Γ`). -/
macro "okx" : tactic => `(tactic| focus
  refine ok_of ?_ ?_
  · simp only [List.length_cons, List.length_nil, List.length_append]
    omega
  · intro ψ hψ
    simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at hψ
    aesop)

/-- A clause of `F` all of whose literals are negations of members of `Γ` refutes `Γ`:
`Γ ⊢` in `3 |C| + 5` lines. -/
theorem dr_clause_false {H : List Seq} {Γ : List Fm} {C : Clause} (hC : C ∈ F)
    (hneg : ∀ l ∈ C, l.pos = false ∧ Fm.var l.var ∈ Γ) (hΓ : Atoms Γ) (hd : 1 ≤ b.d)
    (hw : 2 * C.card + 1 ≤ b.w) (hw2 : 2 ≤ b.w) (hk : Γ.length + 2 ≤ b.k) :
    DR p F b H (3 * C.card + 5) (Γ, []) := by
  have gcl : Good b (clauseFm C) := good_clauseFm hd hw
  have hΓg : ∀ ψ ∈ Γ, Good b ψ := fun ψ h => good_atom hw2 (hΓ ψ h)
  have hD : ∀ l ∈ C.toList, DR p F b H 3 (litFm l :: Γ, []) := fun l hl => by
    obtain ⟨h1, h2⟩ := hneg l (Finset.mem_toList.1 hl)
    have e : litFm l = .neg (.var l.var) := by simp [litFm, h1]
    rw [e]; exact dr_neg_mem h2 hΓ hw2 hk
  have fam := db_familyA (p := p) (F := F) (b := b) (H := H) (m := 3)
    (fun l => (litFm l :: Γ, ([] : List Fm))) C.toList hD
  have orL : DB p F b (H ++ C.toList.map (fun l => (litFm l :: Γ, ([] : List Fm)))) 1
      [(clauseFm C :: Γ, [])] :=
    db_line (step_orL (C.toList.map litFm) Γ [] (fun φ hφ => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hφ
      exact List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩))) (by okx)
  have t := db_trans fam orL (fun _ h => h) le_rfl
  have hcl : DR p F b H 1 ([], [clauseFm C]) :=
    db_line (step_hyp hC) ⟨by simp; omega, by simp [gcl]⟩
  have := dr_cut (Γ := Γ) (Δ := []) (clauseFm C) hcl t (by simp) (by simp)
    (List.Subset.refl _) (by simp) (by okx) (by okx)
  exact dr_le this (by rw [Finset.length_toList]; omega)

/-- **Evaluation of a `MOD` gate** under a list of true atoms `Γ`: if every argument is either
in `Γ` or refuted together with `Γ` (in `m` lines), then `Γ ⊢ MOD_r(l)` for `r` congruent to the
number of arguments in `Γ`, in `|l| (m + 9) + 2` lines. -/
theorem eval_list {H : List Seq} {Γ : List Fm} {m : ℕ} (hΓ : Atoms Γ) (hw2 : 2 ≤ b.w)
    (hk : Γ.length + 3 ≤ b.k) :
    ∀ (l : List Fm), (∀ φ ∈ l, φ ∈ Γ ∨ DR p F b H m (φ :: Γ, [])) → Good b (.mod 0 l) →
      ∀ r, r % p = (l.countP (fun φ => decide (φ ∈ Γ))) % p →
      DR p F b H (l.length * (m + 9) + 2) (Γ, [.mod r l])
  | [], _, g, r, hr => by
      have hΓg : ∀ ψ ∈ Γ, Good b ψ := fun ψ h => good_atom hw2 (hΓ ψ h)
      have g0 : Good b (.mod r []) := good_mod_r g
      have h0 : r % p = 0 := by simpa using hr
      exact dr_le (dr_weak (dr_nil h0 g0 (by omega)) (by simp) (by simp) (by okx)) (by simp)
  | φ :: l, hl, g, r, hr => by
      have hΓg : ∀ ψ ∈ Γ, Good b ψ := fun ψ h => good_atom hw2 (hΓ ψ h)
      have gφ : Good b φ := good_mod_mem (List.mem_cons_self ..) g
      have gl : Good b (.mod 0 l) := good_mod_sub (List.sublist_cons_self _ _) g
      have gr : Good b (.mod r (φ :: l)) := good_mod_r g
      have hl' : ∀ ψ ∈ l, ψ ∈ Γ ∨ DR p F b H m (ψ :: Γ, []) :=
        fun ψ h => hl ψ (List.mem_cons_of_mem _ h)
      by_cases hφ : φ ∈ Γ
      · set s := l.countP (fun φ => decide (φ ∈ Γ))
        have hc : (φ :: l).countP (fun φ => decide (φ ∈ Γ)) = s + 1 := by
          rw [List.countP_cons_of_pos (by simpa using hφ)]
        have gs : Good b (.mod s l) := good_mod_r gl
        have ih := eval_list hΓ hw2 hk l hl' gl s rfl
        have a5 := dr_a5 (p := p) (F := F) (H := H) (r := r) (s := s) φ l (by rw [hr, hc]) gr
          (by omega)
        have m1 := dr_mem (p := p) (F := F) (H := H) hφ hΓ hw2 (by omega)
        have x0 := dr_cut (Γ := .mod s l :: Γ) (Δ := [.mod r (φ :: l)]) φ m1 a5
          (by sbt) (by sbt) (by sbt) (by sbt) (by okx) (by okx)
        have x1 := dr_cut (Γ := Γ) (Δ := [.mod r (φ :: l)]) (.mod s l) ih x0
          (by sbt) (by sbt) (by sbt) (by sbt) (by okx) (by okx)
        exact dr_le x1 (by simp only [List.length_cons]; nlinarith)
      · have hF : DR p F b H m (φ :: Γ, []) := (hl φ (List.mem_cons_self ..)).resolve_left hφ
        have hc : (φ :: l).countP (fun φ => decide (φ ∈ Γ)) =
            l.countP (fun φ => decide (φ ∈ Γ)) := by
          rw [List.countP_cons_of_neg (by simpa using hφ)]
        have gs : Good b (.mod r l) := good_mod_r gl
        have ih := eval_list hΓ hw2 hk l hl' gl r (by rw [hr, hc])
        have a6 := dr_a6 (p := p) (F := F) (H := H) r φ l gr (by omega)
        have x0 := dr_cut (Γ := Γ) (Δ := [φ, .mod r (φ :: l)]) (.mod r l) ih a6
          (by sbt) (by sbt) (by sbt) (by sbt) (by okx) (by okx)
        have x1 := dr_cut (Γ := Γ) (Δ := [.mod r (φ :: l)]) φ x0 hF
          (by sbt) (by sbt) (by sbt) (by sbt) (by okx) (by okx)
        exact dr_le x1 (by simp only [List.length_cons]; nlinarith)

end Generic

/-! ## Tseitin mod p as linear equations over `F_p` -/

section Poly

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The atom `x_{e,j}` ("edge `e` carries `j`"). -/
def xa (e : FinEdge n) (j : ℕ) : Fm := .var (xv e j)

/-- Sign of edge `e` at `v`: `1` at its first end, `-1` at its second end, `0` elsewhere. -/
def sgn (p : ℕ) (v : Fin n) (e : FinEdge n) : ZMod p :=
  (if e.val.1 = v then 1 else 0) - (if e.val.2 = v then 1 else 0)

/-- The value of edge `e`, `Σ_{j < p} j x_{e,j}`, a linear polynomial over `F_p`. -/
def ypol (p : ℕ) [Fact p.Prime] (e : FinEdge n) : Pang.Poly p :=
  ∑ j ∈ Finset.range p, C (j : ZMod p) * X (xv e j)

/-- The vertex equation of `v`: `Σ_e sgn(v, e) y_e - b_v` (the net flow minus the charge). -/
def hpol (G : FinGraph n) (b : Fin n → ZMod p) (v : Fin n) : Pang.Poly p :=
  ∑ e : G, C (sgn p v e.1) * ypol p e.1 - C (b v)

theorem cf_ypol (e : FinEdge n) (w : ℕ) :
    cf (ypol p e) w = ∑ j ∈ Finset.range p, (j : ZMod p) * (if w = xv e j then 1 else 0) := by
  rw [ypol, cf, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul]; congr 1; exact cf_X (p := p) _ _

theorem cf_ypol_xv (hn : 0 < n) (e e' : FinEdge n) {j : ℕ} (hj : j < p) :
    cf (ypol p e) (xv e' j) = if e = e' then (j : ZMod p) else 0 := by
  rw [cf_ypol]
  have key : ∀ i, (xv e' j = xv e i) ↔ (e = e' ∧ j = i) := fun i =>
    ⟨fun h => by obtain ⟨h1, h2⟩ := xv_inj hn h; exact ⟨h1.symm, h2⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  simp_rw [key]
  by_cases he : e = e'
  · simp only [he, true_and, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp [hj]
  · simp [he]

theorem coeff0_ypol (e : FinEdge n) : coeff 0 (ypol p e) = 0 := by
  rw [ypol, coeff_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [coeff_C_mul, coeff0_X, mul_zero]

theorem cf_hpol (G : FinGraph n) (b : Fin n → ZMod p) (v : Fin n) (w : ℕ) :
    cf (hpol G b v) w = ∑ e : G, sgn p v e.1 * cf (ypol p e.1) w := by
  rw [hpol, cf, coeff_sub, coeff_sum]
  have : coeff (Finsupp.single w 1) (C (b v) : Pang.Poly p) = 0 := cf_C (p := p) _ _
  rw [this, sub_zero]
  exact Finset.sum_congr rfl fun e _ => by rw [coeff_C_mul]; rfl

theorem res_hpol (G : FinGraph n) (b : Fin n → ZMod p) (v : Fin n) :
    res (hpol G b v) = (b v).val := by
  have : coeff 0 (hpol G b v) = - b v := by
    rw [hpol, coeff_sub, coeff_sum, coeff_C, if_pos rfl]
    rw [Finset.sum_eq_zero fun e _ => by rw [coeff_C_mul, coeff0_ypol, mul_zero]]
    ring
  rw [res, this, neg_neg]

theorem sum_sgn (e : FinEdge n) : ∑ v : Fin n, sgn p v e = 0 := by
  unfold sgn
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

/-- Summing all vertex equations gives the constant `-Σ_v b_v`. -/
theorem sum_hpol (G : FinGraph n) (b : Fin n → ZMod p) :
    ∑ v, hpol G b v = C (-(∑ v, b v)) := by
  unfold hpol
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have : ∀ e : G, ∑ v : Fin n, C (sgn p v e.1) * ypol p e.1 = 0 := fun e => by
    rw [← Finset.sum_mul, ← map_sum, sum_sgn, map_zero, zero_mul]
  rw [Finset.sum_eq_zero fun e _ => this e, ← map_sum, map_neg, zero_sub]

theorem sgn_eq_zero {G : FinGraph n} {v : Fin n} {e : G} (he : e ∉ incE G v) :
    sgn p v e.1 = 0 := by
  have h1 : ¬ e.1.val.1 = v := fun h => he (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Finset.mem_filter.2 ⟨e.2, Or.inl h⟩⟩)
  have h2 : ¬ e.1.val.2 = v := fun h => he (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Finset.mem_filter.2 ⟨e.2, Or.inr h⟩⟩)
  simp [sgn, h1, h2]

theorem netAt_eq (G : FinGraph n) (v : Fin n) (α : G → ZMod p) :
    netAt G p v α = ∑ e : G, sgn p v e.1 * α e := by
  unfold netAt
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold sgn; split_ifs <;> ring

end Poly

/-! ## The vertex equations from the clauses -/

section Vertex

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {G : FinGraph n} {b : Fin n → ZMod p} {bd : Bd}

/-- The antecedent fixing the values `α` of the edges in `es`. -/
def Gam (es : List G) (α : G → ZMod p) : List Fm := es.map fun e => xa e.1 (α e).val

omit [Fact p.Prime] in
theorem atoms_Gam (es : List G) (α : G → ZMod p) : Atoms (Gam es α) := by
  intro ψ hψ
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hψ
  exact ⟨_, rfl⟩

omit [Fact p.Prime] in
theorem length_Gam (es : List G) (α : G → ZMod p) : (Gam es α).length = es.length := by
  simp [Gam]

omit [Fact p.Prime] in
theorem var_mem_Gam {es : List G} {α : G → ZMod p} {w : ℕ} :
    Fm.var w ∈ Gam es α ↔ ∃ e ∈ es, w = xv e.1 (α e).val := by
  simp only [Gam, xa, List.mem_map, Fm.var.injEq]
  exact ⟨fun ⟨e, h, e'⟩ => ⟨e, h, e'.symm⟩, fun ⟨e, h, e'⟩ => ⟨e, h, e'.symm⟩⟩

omit [Fact p.Prime] in
theorem xv_mem_tVars (e : G) {j : ℕ} (hj : j < p) : xv e.1 j ∈ tVars G p :=
  Finset.mem_image.2 ⟨(e, j), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, rfl⟩

theorem alo_mem (e : G) : aloC G p e ∈ tcnf G p b :=
  Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_image.2
    ⟨e, Finset.mem_univ _, rfl⟩))))

theorem amo_mem (e : G) {j j' : ℕ} (hj : j < p) (hj' : j' < p) (hne : j ≠ j') :
    amoC G e j j' ∈ tcnf G p b :=
  Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2
    ⟨(e, j, j'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hj, Finset.mem_range.2 hj'⟩⟩, hne⟩, rfl⟩))))

theorem vC_mem {v : Fin n} {α : G → ZMod p} (h : netAt G p v α ≠ b v) : vC G p v α ∈ tcnf G p b :=
  Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨(v, α), Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩, rfl⟩))

theorem countP_blk (P : Fm → Bool) (vs : List ℕ) (m : ℕ → ℕ) :
    (blk vs m).countP P = (vs.map fun w => if P (.var w) then m w else 0).sum := by
  induction vs with
  | nil => simp [blk]
  | cons w vs ih =>
      rw [blk_cons, List.countP_append, ih, List.countP_replicate]
      simp only [List.map_cons, List.sum_cons]

theorem mem_blk_iff {vs : List ℕ} {m : ℕ → ℕ} {ψ : Fm} :
    ψ ∈ blk vs m ↔ ∃ w ∈ vs, 0 < m w ∧ ψ = .var w := by
  simp only [blk, List.mem_flatMap, List.mem_replicate]
  constructor
  · rintro ⟨w, hw, h1, rfl⟩; exact ⟨w, hw, Nat.pos_of_ne_zero h1, rfl⟩
  · rintro ⟨w, hw, h1, rfl⟩; exact ⟨w, hw, Nat.pos_iff_ne_zero.1 h1, rfl⟩

/-- The number of true atoms in the gate of the vertex equation is the net flow. -/
theorem count_hpol (hn : 0 < n) {vs : List ℕ} (hnd : vs.Nodup) (hvs : vs.toFinset = tVars G p)
    (v : Fin n) (α : G → ZMod p) :
    (((mlt vs (hpol G b v)).countP (fun φ => decide (φ ∈ Gam (incE G v).toList α)) : ℕ) :
      ZMod p) = netAt G p v α := by
  set Γ := Gam (incE G v).toList α
  set h := hpol G b v
  rw [mlt, countP_blk, Nat.cast_list_sum, List.map_map]
  have e1 : ∀ w, ((Nat.cast ∘ fun w => if decide (Fm.var w ∈ Γ) = true then (cf h w).val else 0) w :
      ZMod p) = if Fm.var w ∈ Γ then cf h w else 0 := by
    intro w; simp only [Function.comp, decide_eq_true_eq]; split_ifs <;> simp
  rw [List.map_congr_left (fun w _ => e1 w), ← List.sum_toFinset _ hnd, hvs,
    ← Finset.sum_filter]
  have e2 : (tVars G p).filter (fun w => Fm.var w ∈ Γ) =
      (incE G v).image (fun e => xv e.1 (α e).val) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Γ, var_mem_Gam, Finset.mem_toList]
    constructor
    · rintro ⟨_, e, he, rfl⟩; exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨xv_mem_tVars e (ZMod.val_lt _), e, he, rfl⟩
  rw [e2, Finset.sum_image (fun e1 _ e2 _ h12 => Subtype.ext (xv_inj hn h12).1), netAt_eq]
  rw [← Finset.sum_subset (Finset.subset_univ (incE G v)) (fun e _ he => by
    rw [sgn_eq_zero he, zero_mul])]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cf_hpol]
  rw [Finset.sum_eq_single e]
  · rw [cf_ypol_xv hn _ _ (ZMod.val_lt _), if_pos rfl, ZMod.natCast_zmod_val]
  · intro e' _ hne
    rw [cf_ypol_xv hn _ _ (ZMod.val_lt _), if_neg (fun h => hne (Subtype.ext h)), mul_zero]
  · simp

/-- Leaf cost. -/
def leafC (D N : ℕ) : ℕ := 3 * D + 20 * N + 8

/-- **Leaf of the case tree**: once the values `α` of all edges at `v` are fixed (as atoms in the
antecedent), the gate of the vertex equation of `v` follows from the clauses. -/
theorem leaf (hn : 0 < n) {H : List Seq} {vs : List ℕ} (v : Fin n) (α : G → ZMod p)
    (hnd : vs.Nodup) (hvs : vs.toFinset = tVars G p) {D N : ℕ} (hpN : p * vs.length ≤ N)
    (hdeg : (incE G v).card ≤ D) (hd : 1 ≤ bd.d) (hw : N + 2 * p + 2 * D + 6 ≤ bd.w)
    (hk : D + 2 * p + 6 ≤ bd.k) :
    DR p (tcnf G p b) bd H (leafC D N) (Gam (incE G v).toList α, [trF vs (hpol G b v)]) := by
  set Γ := Gam (incE G v).toList α with hΓdef
  have hA : Atoms Γ := atoms_Gam _ _
  have hlen : Γ.length ≤ D := by rw [hΓdef, length_Gam, Finset.length_toList]; exact hdeg
  have hw2 : 2 ≤ bd.w := by omega
  have hΓg : ∀ ψ ∈ Γ, Good bd ψ := fun ψ h => good_atom hw2 (hA ψ h)
  have gT : Good bd (trF vs (hpol G b v)) := good_trF hd vs hpN (by omega) _
  by_cases hnet : netAt G p v α = b v
  · have hl : ∀ φ ∈ mlt vs (hpol G b v), φ ∈ Γ ∨ DR p (tcnf G p b) bd H 11 (φ :: Γ, []) := by
      intro φ hφ
      obtain ⟨w, -, hpos, rfl⟩ := mem_blk_iff.1 hφ
      have hcf : cf (hpol G b v) w ≠ 0 := fun h0 => by simp [h0] at hpos
      rw [cf_hpol] at hcf
      obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcf
      have hsg : sgn p v e.1 ≠ 0 := left_ne_zero_of_mul he
      have hcy : cf (ypol p e.1) w ≠ 0 := right_ne_zero_of_mul he
      rw [cf_ypol] at hcy
      obtain ⟨j, hj, hj2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcy
      have hwj : w = xv e.1 j := by by_contra hc; simp [hc] at hj2
      have hj' : j < p := Finset.mem_range.1 hj
      have heI : e ∈ incE G v := by by_contra hc; exact hsg (sgn_eq_zero hc)
      by_cases hja : j = (α e).val
      · left; exact var_mem_Gam.2 ⟨e, Finset.mem_toList.2 heI, by rw [hwj, hja]⟩
      · right
        subst hwj
        have hC := amo_mem (b := b) e hj' (ZMod.val_lt (α e)) hja
        have hcard : (amoC G e j (α e).val).card ≤ 2 := by
          unfold amoC; exact (Finset.card_insert_le _ _).trans (by simp)
        have := dr_clause_false (p := p) (b := bd) (H := H) (Γ := xa e.1 j :: Γ) hC (by
            intro l hl
            simp only [amoC, Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl
            · exact ⟨rfl, List.mem_cons_self ..⟩
            · exact ⟨rfl, List.mem_cons_of_mem _ (var_mem_Gam.2 ⟨e, Finset.mem_toList.2 heI, rfl⟩)⟩)
          (atoms_cons ⟨_, rfl⟩ hA) hd (by omega) hw2 (by simp only [List.length_cons]; omega)
        exact dr_le this (by omega)
    have hcong : (b v).val % p =
        (mlt vs (hpol G b v)).countP (fun φ => decide (φ ∈ Γ)) % p := by
      have h1 : (((mlt vs (hpol G b v)).countP (fun φ => decide (φ ∈ Γ)) : ℕ) : ZMod p) =
          (((b v).val : ℕ) : ZMod p) := by
        rw [hΓdef, count_hpol (b := b) hn hnd hvs v α, hnet]
        exact (ZMod.natCast_zmod_val _).symm
      exact ((ZMod.natCast_eq_natCast_iff' _ _ _).1 h1).symm
    have ev := eval_list (p := p) (F := tcnf G p b) (b := bd) (H := H) (m := 11) hA hw2 (by omega)
      (mlt vs (hpol G b v)) hl (good_mod_r gT) (b v).val hcong
    have e : trF vs (hpol G b v) = .mod (b v).val (mlt vs (hpol G b v)) := by
      rw [trF, res_hpol]
    rw [e]
    refine dr_le ev ?_
    have := length_mlt vs (hpol G b v)
    unfold leafC; nlinarith
  · have hC := vC_mem (b := b) hnet
    have hcard : (vC G p v α).card ≤ D := Finset.card_image_le.trans hdeg
    have := dr_clause_false (p := p) (b := bd) (H := H) (Γ := Γ) hC (by
        intro l hl
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hl
        exact ⟨rfl, var_mem_Gam.2 ⟨e, Finset.mem_toList.2 he, rfl⟩⟩)
      hA hd (by omega) hw2 (by omega)
    have := dr_weak (S := (Γ, [trF vs (hpol G b v)])) this (by simp) (by simp) (by okx)
    exact dr_le this (by unfold leafC; omega)

/-- Cost of the case tree over `k` edges, with leaves of cost `n0`. -/
def treeC (p k n0 : ℕ) : ℕ := (p + 1) ^ k * (n0 + p + 5)

theorem treeC_step (p k n0 : ℕ) : p * (treeC p k n0 + 1) + 5 ≤ treeC p (k + 1) n0 := by
  unfold treeC
  have h1 : 1 ≤ (p + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : p + 5 ≤ (p + 1) ^ k * (n0 + p + 5) := by nlinarith
  rw [pow_succ]; nlinarith

/-- **Case tree**: split on the value of each edge in `rem` (the alo clause `⊢ OR_j x_{e,j}` and
`OR`-left), from derivations at the leaves where all values are fixed. -/
theorem tree {H : List Seq} {T : Fm} (gT : Good bd T) {D n0 : ℕ} (hd : 1 ≤ bd.d)
    (hw : 2 * p + 2 ≤ bd.w) (hk : D + 2 ≤ bd.k) :
    ∀ (rem done : List G), (done ++ rem).Nodup → (done ++ rem).length ≤ D →
      (∀ α : G → ZMod p, DR p (tcnf G p b) bd H n0 (Gam (done ++ rem) α, [T])) →
      ∀ α : G → ZMod p, DR p (tcnf G p b) bd H (treeC p rem.length n0) (Gam done α, [T])
  | [], done, _, _, hleaf, α => by
      rw [List.append_nil] at hleaf
      exact dr_le (hleaf α) (by unfold treeC; simp; omega)
  | e :: rem, done, hnd, hlen, hleaf, α => by
      have hnd' : (done ++ [e] ++ rem).Nodup := by simpa using hnd
      have hlen' : (done ++ [e] ++ rem).length ≤ D := by simpa using hlen
      have ih := tree gT hd hw hk rem (done ++ [e]) hnd' hlen' (by simpa using hleaf)
      have he : e ∉ done := fun h => List.disjoint_of_nodup_append hnd h (List.mem_cons_self ..)
      set Γ := Gam done α with hΓdef
      have hA : Atoms Γ := atoms_Gam _ _
      have hw2 : 2 ≤ bd.w := by omega
      have hΓg : ∀ ψ ∈ Γ, Good bd ψ := fun ψ h => good_atom hw2 (hA ψ h)
      have gx : ∀ j, Good bd (xa e.1 j) := fun j => good_atom hw2 ⟨_, rfl⟩
      have hΓlen : Γ.length + 1 ≤ D := by
        rw [hΓdef, length_Gam]; simp only [List.length_append, List.length_cons] at hlen; omega
      have hj : ∀ j ∈ List.range p, DR p (tcnf G p b) bd H (treeC p rem.length n0 + 1)
          (xa e.1 j :: Γ, [T]) := by
        intro j hj
        have hjp := List.mem_range.1 hj
        have h1 := ih (Function.update α e (j : ZMod p))
        have eq : Gam (done ++ [e]) (Function.update α e (j : ZMod p)) = Γ ++ [xa e.1 j] := by
          simp only [Gam, List.map_append, List.map_cons, List.map_nil, Function.update_self,
            ZMod.val_cast_of_lt hjp, hΓdef]
          congr 1
          refine List.map_congr_left fun e' he' => ?_
          rw [Function.update_of_ne (by rintro rfl; exact he he')]
        rw [eq] at h1
        exact dr_weak h1 (fun x hx => by simp at hx ⊢; tauto) (List.Subset.refl _) (by okx)
      have fam := db_familyA (p := p) (F := tcnf G p b) (b := bd) (H := H)
        (m := treeC p rem.length n0 + 1) (fun j => (xa e.1 j :: Γ, [T])) (List.range p) hj
      have gcl : Good bd (clauseFm (aloC G p e)) := good_clauseFm hd (by
        have : (aloC G p e).card ≤ p := Finset.card_image_le.trans (by simp)
        omega)
      have orL : DB p (tcnf G p b) bd (H ++ (List.range p).map (fun j => (xa e.1 j :: Γ, [T]))) 1
          [(clauseFm (aloC G p e) :: Γ, [T])] :=
        db_line (step_orL ((aloC G p e).toList.map litFm) Γ [T] (fun φ hφ => by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hφ
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hl)
          exact List.mem_append_right _ (List.mem_map.2
            ⟨j, List.mem_range.2 (Finset.mem_range.1 hj), by simp [litFm, xa]⟩))) (by okx)
      have t := db_trans fam orL (fun _ h => h) le_rfl
      have hcl : DR p (tcnf G p b) bd H 1 ([], [clauseFm (aloC G p e)]) :=
        db_line (step_hyp (alo_mem (b := b) e)) ⟨by simp; omega, by simp [gcl]⟩
      have := dr_cut (Γ := Γ) (Δ := [T]) (clauseFm (aloC G p e)) hcl t (by simp) (by simp)
        (List.Subset.refl _) (List.Subset.refl _) (by okx) (by okx)
      refine dr_le this ?_
      have := treeC_step p rem.length n0
      simp only [List.length_range, List.length_cons]; nlinarith

/-- Cost of one vertex equation (`D` bounds the degree, `N` the gate width parameter). -/
def vtxC (p D N : ℕ) : ℕ := treeC p D (leafC D N)

/-- **The vertex equation from the clauses**: `⊢ MOD_{p, b_v}(…)`, the gate of `hpol G b v`,
in `vtxC p D N = (p + 1)^D (3 D + 20 N + p + 13)` lines. -/
theorem vertex (hn : 0 < n) {H : List Seq} {vs : List ℕ} (v : Fin n) (hnd : vs.Nodup)
    (hvs : vs.toFinset = tVars G p) {D N : ℕ} (hpN : p * vs.length ≤ N)
    (hdeg : (incE G v).card ≤ D) (hd : 1 ≤ bd.d) (hw : N + 2 * p + 2 * D + 6 ≤ bd.w)
    (hk : D + 2 * p + 6 ≤ bd.k) :
    DR p (tcnf G p b) bd H (vtxC p D N) ([], [trF vs (hpol G b v)]) := by
  have gT := good_trF (b := bd) hd vs hpN (by omega) (hpol G b v)
  have := tree (b := b) (H := H) gT (D := D) (n0 := leafC D N) hd (by omega) (by omega)
    (incE G v).toList [] (by simpa using Finset.nodup_toList _) (by simpa using hdeg)
    (fun α => by simpa using leaf hn v α hnd hvs hpN hdeg hd hw hk) (fun _ => 0)
  refine dr_le (by simpa [Gam] using this) ?_
  unfold vtxC treeC
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdeg)

/-- **Summing the vertex equations** (Gaussian elimination, one `comb` step per vertex). -/
theorem sum_vertices (hn : 0 < n) {H : List Seq} {vs : List ℕ} (hnd : vs.Nodup)
    (hvs : vs.toFinset = tVars G p) {D N : ℕ} (hN : 2 * p * p * vs.length ≤ N)
    (hdeg : ∀ v, (incE G v).card ≤ D) (hd : 1 ≤ bd.d) (hw : N + 2 * p + 2 * D + 6 ≤ bd.w)
    (hk : D + 2 * p + 6 ≤ bd.k) :
    ∀ Vs : List (Fin n), DR p (tcnf G p b) bd H (Vs.length * (vtxC p D N + combC p N + 6) + 1)
      ([], [trF vs (Vs.map (hpol G b)).sum])
  | [] => by
      have hp1 := one_lt_p (p := p)
      have hpN : p * vs.length ≤ N := by
        have : p * vs.length ≤ 2 * p * p * vs.length := by
          have := Nat.mul_le_mul_right vs.length (show p ≤ 2 * p * p by nlinarith)
          simpa [mul_assoc] using this
        omega
      have g0 := good_trF (b := bd) hd vs hpN (by omega) (0 : Pang.Poly p)
      rw [trF_zero] at g0
      simp only [List.map_nil, List.sum_nil, List.length_nil, zero_mul, zero_add]
      rw [trF_zero]; exact dr_nil (Nat.zero_mod p) g0 (by omega)
  | v :: Vs => by
      have hp1 := one_lt_p (p := p)
      have hpN : p * vs.length ≤ N := by
        have : p * vs.length ≤ 2 * p * p * vs.length := by
          have := Nat.mul_le_mul_right vs.length (show p ≤ 2 * p * p by nlinarith)
          simpa [mul_assoc] using this
        omega
      have ih := sum_vertices (H := H) hn hnd hvs hN hdeg hd hw hk Vs
      have hv := vertex (b := b) hn (H := H) v hnd hvs hpN (hdeg v) hd hw hk
      have core := comb_core (H := H) (F := tcnf G p b) (b := bd) (by omega) (by omega) hd vs hN
        (by omega) (hpol G b v) ((Vs.map (hpol G b)).sum) 1 1
      have e : (C 1 * hpol G b v + C 1 * (Vs.map (hpol G b)).sum : Pang.Poly p) =
          ((v :: Vs).map (hpol G b)).sum := by simp
      rw [e] at core
      have gf := good_trF (b := bd) hd vs hpN (by omega) (hpol G b v)
      have gg := good_trF (b := bd) hd vs hpN (by omega) (Vs.map (hpol G b)).sum
      have gt := good_trF (b := bd) hd vs hpN (by omega) ((v :: Vs).map (hpol G b)).sum
      have x1 := dr_cut (Γ := [trF vs (Vs.map (hpol G b)).sum])
        (Δ := [trF vs ((v :: Vs).map (hpol G b)).sum]) (trF vs (hpol G b v)) hv core
        (by sbt) (by sbt) (by sbt) (by sbt) (by okx) (by okx)
      have x2 := dr_cut (Γ := []) (Δ := [trF vs ((v :: Vs).map (hpol G b)).sum])
        (trF vs (Vs.map (hpol G b)).sum) ih x1
        (by sbt) (by sbt) (by sbt) (by sbt) (by okx) (by okx)
      exact dr_le x2 (by simp only [List.length_cons]; ring_nf; omega)

end Vertex


/-! ## The refutation -/

/-- Width parameter: `2 p² · (p |E|)` (at least `2 p²` times the number of variables). -/
def tsN (p E : ℕ) : ℕ := 2 * p * p * (E * p)

/-- The line bound: `n` vertex derivations and `n` summation steps, plus 5. -/
def tsLines (p n D E : ℕ) : ℕ := n * (vtxC p D (tsN p E) + combC p (tsN p E) + 6) + 5

/-- The line format: depth 1, formulas of size at most `tsN p E + 2 p + 2 D + 6`, at most
`D + 2 p + 6` formulas per line. -/
def tsBd (p D E : ℕ) : Bd := ⟨1, tsN p E + 2 * p + 2 * D + 6, D + 2 * p + 6⟩

/-- **Positive control for the repaired R4 pin.**  For a prime `p`, a graph `G` on `n` vertices
of maximum degree at most `D`, and a charge `b : Fin n → F_p` with nonzero total, the one-hot CNF
`tcnf G p b` of Tseitin mod `p` has a depth-1 refutation in the repaired AC0[p] Frege calculus
`FRefutes p 1` with at most `tsLines p n D |E|` lines, each with at most `D + 2 p + 6` formulas of
size at most `tsN p |E| + 2 p + 2 D + 6` (`tsN p |E| = 2 p³ |E|`).  For fixed `p` and `D` this is
`O(n |E|²)` lines and `O(n |E|³)` total size. -/
theorem tseitin_frefutes {p : ℕ} [Fact p.Prime] {n : ℕ} (G : FinGraph n) (b : Fin n → ZMod p)
    (hb : ∑ v, b v ≠ 0) (D : ℕ) (hD : ∀ v, degree G v ≤ D) :
    ∃ L, FRefutes p 1 (tcnf G p b) L ∧ L.length ≤ tsLines p n D G.card ∧
      fSize L ≤ tsLines p n D G.card * ((D + 2 * p + 6) * (tsN p G.card + 2 * p + 2 * D + 6)) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (by simp) hb
    · exact h
  set vs := (tVars G p).sort (· ≤ ·)
  have hnd : vs.Nodup := Finset.sort_nodup _ _
  have hvs : vs.toFinset = tVars G p := Finset.sort_toFinset _ _
  have hlen : vs.length ≤ G.card * p := by rw [Finset.length_sort]; exact Pang.card_tVars_le G
  set bd := tsBd p D G.card with hbd
  have hN : 2 * p * p * vs.length ≤ tsN p G.card := by unfold tsN; exact Nat.mul_le_mul_left _ hlen
  have hdeg : ∀ v, (incE G v).card ≤ D := fun v => (card_incE_le v).trans (hD v)
  have S := sum_vertices (b := b) (bd := bd) (H := []) hn hnd hvs hN hdeg (by simp [hbd, tsBd])
    (by simp [hbd, tsBd]) (by simp [hbd, tsBd]) (Finset.univ : Finset (Fin n)).toList
  rw [Finset.sum_map_toList, sum_hpol, trF_C, neg_neg, Finset.length_toList, Finset.card_univ,
    Fintype.card_fin] at S
  have hr : (∑ v, b v).val % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]; exact fun h => hb ((ZMod.val_eq_zero _).1 h)
  have g0 : Good bd (.mod (∑ v, b v).val []) :=
    ⟨by simp [depth_mod, depthL, hbd, tsBd], by simp [size_mod, sizeL, hbd, tsBd]⟩
  have nf := dr_nilF (p := p) (F := tcnf G p b) (H := []) hr g0 (by simp [hbd, tsBd])
  have hk2 : 2 ≤ bd.k := by simp [hbd, tsBd]
  have x := dr_cut (Γ := []) (Δ := []) (.mod (∑ v, b v).val []) S nf
    (by sbt) (by sbt) (by sbt) (by sbt) (by okx) (by okx)
  obtain ⟨L, hP, hT, hl, hdep, hsize⟩ := db_proof x
  have hl' : n * (vtxC p D (tsN p G.card) + combC p (tsN p G.card) + 6) + 1 + 1 + 3 ≤
      tsLines p n D G.card := by
    unfold tsLines; omega
  refine ⟨L, ⟨hP, hdep, hT _ (List.mem_singleton_self _)⟩, hl.trans hl', hsize.trans ?_⟩
  exact Nat.mul_le_mul hl' (le_of_eq (by simp [hbd, tsBd]))

theorem tsLines_mono {p n D E E' : ℕ} (h : E ≤ E') : tsLines p n D E ≤ tsLines p n D E' := by
  have hN : tsN p E ≤ tsN p E' := by unfold tsN; gcongr
  simp only [tsLines, vtxC, treeC, leafC, combC, zeroC, scaleC, addC, permC]
  gcongr

/-- **The cubic expander family of the lower bounds** (`cubFam m`, `m * m * 8` vertices, charge `1` at
vertex `0`), at `q = p`: depth-1 `FRefutes p` refutations with at most
`tsLines p n 3 (3 n)` lines, `n = m * m * 8`, which is `O(n³)` for fixed `p`. -/
theorem tseitin_cubFam_frefutes {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : mggInformativeFloor ≤ m) :
    ∃ L, FRefutes p 1 (tcnf (cubFam m) p (tseitinCharge1 (m * m * 8) p)) L ∧
      L.length ≤ tsLines p (m * m * 8) 3 (3 * (m * m * 8)) ∧
      fSize L ≤ tsLines p (m * m * 8) 3 (3 * (m * m * 8)) *
        ((2 * p + 9) * (tsN p (3 * (m * m * 8)) + 2 * p + 12)) := by
  obtain ⟨hreg, -, -⟩ := cubFam_props hm
  have hm0 : 0 < m := lt_of_lt_of_le (by decide) hm
  have hn : 0 < m * m * 8 := by positivity
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨L, hL, h1, h2⟩ := tseitin_frefutes (cubFam m) _ (tseitinCharge1_sum hn p hp2) 3
    (fun v => (hreg v).le)
  have hE := Pang.card_G_le hreg
  have hmono := tsLines_mono (p := p) (n := m * m * 8) (D := 3) hE
  have hN : tsN p (cubFam m).card ≤ tsN p (3 * (m * m * 8)) := by unfold tsN; gcongr
  refine ⟨L, hL, h1.trans hmono, h2.trans ?_⟩
  exact Nat.mul_le_mul hmono (Nat.mul_le_mul (by omega) (by omega))

end

end FModTseitin
