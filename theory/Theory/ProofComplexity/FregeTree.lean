import Theory.ProofComplexity.PICTree

/-!
# Tree-like proofs in the pinned sequent calculus: no degree wall

`TProof p F P S s`: a tree-like derivation of the sequent `S` with `s` nodes in the sequent calculus
of `AC0pFrege.lean`.  A node is one application of the pinned step relation `FStep p F prev S` (the
same 18 rules as in `FProof`), where every sequent of the list `prev` carries its own subtree; the
size is the number of nodes.  `P` is a condition on every sequent of the tree (the fragment).

For the fragment `DegS p d` of `FregeDegBridge.lean` (every term of the translation of every
sequent has syntactic degree at most `d`; formulas of any depth) a tree-like refutation with `s`
nodes gives a polynomial calculus refutation of degree at most `d * log2 s + max w (3 d)`
(`tree_frege_pc_degree`).  The proof does not go through the dag-like bridge `frege_to_PIC` (which
reuses lines); it bounds the measure `PICT.Ref` of the translated sequent at every node directly:

* premise free rules except the clause axiom: the sequent is valid, has at most three formulas, and
  each of them has `pd ≤ d`, so the single terms are derived from the terms of the translation
  (`split_cd`) and the product of their complements vanishes on the cube (`valid_ref`);
* weakening, negation rules, `AND` left, `OR` right: the translated premise is a subset;
* cut on `φ`: deduction on the smaller premise with the indicator of `φ` (`cut_core`);
* `AND` right, `OR` left with any number of premises: deduction on every premise except the one
  with the largest subtree (`gate_core`).

With the polynomial calculus degree bound for Tseitin this gives an exponential size bound for
tree-like refutations in the fragment at every degree up to `n^(1-δ)` (`frege_tree_main_idx`),
with a refutation in the fragment for `d ≥ q + 3` (`tproof_of_unsat`).  A tree-like derivation is
a proof in the pinned dag-like sense with no more lines (`tproof_to_fproof`).  Known mathematics
(tree-like size-degree argument); no novelty is claimed.

LOG: R4 treedeg fable session, tree-like sequent calculus
-/

open SATurday.ProofComplexity SATurday.ProofComplexity.PCL MvPolynomial PIC FDeg PICT

namespace FTree

set_option linter.unusedSectionVars false

noncomputable section
open Classical Pang

variable {p : ℕ} [Fact p.Prime]

/-! ## Polynomial calculus lemmas for the translation -/

theorem sg_deg (s : Bool) (φ : Fm) : (sg s (val p φ)).totalDegree ≤ pd p φ := by
  cases s
  · exact (deg_one_sub _).trans (deg_val φ)
  · exact deg_val φ

theorem sg_cube (s : Bool) (φ : Fm) (a : Assignment) :
    eval (boolPt (F := ZMod p) a) (sg s (val p φ)) = 0 ∨
      eval (boolPt (F := ZMod p) a) (sg s (val p φ)) = 1 := by
  rw [eval_sg_val]; split_ifs <;> simp

theorem deg_tr {φ : Fm} {s : Bool} {g : PP p} (hg : g ∈ trL p s φ) :
    g.totalDegree ≤ td p s φ := by
  obtain ⟨ψ, s', rfl, h2, -, -⟩ := tr_form φ s g hg
  exact (sg_deg s' ψ).trans h2

theorem deg_trS {d : ℕ} {S : Seq} (hd : DegS p d S) {g : PP p} (hg : g ∈ trS p S) :
    g.totalDegree ≤ d := by
  rcases mem_trS.1 hg with ⟨φ, hφ, h⟩ | ⟨φ, hφ, h⟩
  · exact (deg_tr h).trans (hd.1 φ hφ)
  · exact (deg_tr h).trans (hd.2 φ hφ)

/-- `1 - ∏ f ψ` from the `1 - f ψ`. -/
theorem one_sub_prod {A : Set (PP p)} {E : ℕ} (f : Fm → PP p)
    (hf : ∀ ψ, (f ψ).totalDegree ≤ pd p ψ) :
    ∀ l : List Fm, (∀ ψ ∈ l, 1 - f ψ ∈ CD A E) → (l.map (pd p)).sum ≤ E →
      1 - (l.map f).prod ∈ CD A E := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons ψ l ih =>
    intro h hE
    rw [List.map_cons, List.sum_cons] at hE
    rw [List.map_cons, List.prod_cons]
    have e : 1 - f ψ * (l.map f).prod = (1 - f ψ) + f ψ * (1 - (l.map f).prod) := by ring
    rw [e]
    refine add_mem (h ψ (by simp))
      (cd_mul (ih (fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)) (by omega)) ?_)
    have d1 := hf ψ
    have d2 : (1 - (l.map f).prod).totalDegree ≤ (l.map (pd p)).sum :=
      (deg_one_sub _).trans (deg_list_prod l f (pd p) fun χ _ => hf χ)
    omega

/-- **Splitting in polynomial calculus.**  If all terms of the translation of `φ` with sign `s`
are derived, so is the single term `sg s (val p φ)`, in degree `pd p φ`. -/
theorem split_cd {A : Set (PP p)} {E : ℕ} : ∀ (φ : Fm) (s : Bool), pd p φ ≤ E →
    (∀ g ∈ trL p s φ, g ∈ CD A E) → sg s (val p φ) ∈ CD A E := by
  refine Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i s _ h
    exact h _ (by rw [trL_var, val_var]; simp)
  · intro φ ih s hE h
    rw [pd_neg] at hE
    have h1 := ih (!s) hE (fun g hg => h g (by rw [trL_neg]; exact hg))
    have e : sg s (val p (.neg φ)) = sg (!s) (val p φ) := by
      rw [val_neg]; cases s <;> simp [sg]
    rw [e]; exact h1
  · intro l ih s hE h
    cases s
    · show 1 - val p (.and l) ∈ CD A E
      rw [val_and]
      refine one_sub_prod (val p) deg_val l (fun ψ hψ => ?_) (by rw [pd_and] at hE; exact hE)
      exact ih ψ hψ false ((pd_le_and hψ).trans hE)
        (fun g hg => h g ((mem_trL_and_false l g).2 ⟨ψ, hψ, hg⟩))
    · have := h (val p (.and l)) (by rw [trL_and_true]; simp)
      exact this
  · intro l ih s hE h
    cases s
    · have := h (1 - val p (.or l)) (by rw [trL_or_false]; simp)
      exact this
    · show val p (.or l) ∈ CD A E
      rw [val_or]
      refine one_sub_prod (fun ψ => 1 - val p ψ) (fun ψ => (deg_one_sub _).trans (deg_val ψ)) l
        (fun ψ hψ => ?_) (by rw [pd_or] at hE; exact hE)
      have h1 := ih ψ hψ true ((pd_le_or hψ).trans hE)
        (fun g hg => h g ((mem_trL_or_true l g).2 ⟨ψ, hψ, hg⟩))
      show 1 - (1 - val p ψ) ∈ CD A E
      rw [sub_sub_cancel]; exact h1
  · intro r l _ s _ h
    exact h _ (by rw [trL_mod]; simp)

/-- `1 - ∏ (1 - x)` from the `x`. -/
theorem one_sub_prod_list {A : Set (PP p)} {E d : ℕ} :
    ∀ xs : List (PP p), (∀ x ∈ xs, x ∈ CD A E ∧ x.totalDegree ≤ d) → d * xs.length ≤ E →
      1 - (xs.map fun x => 1 - x).prod ∈ CD A E ∧
        ((xs.map fun x => 1 - x).prod).totalDegree ≤ d * xs.length := by
  intro xs
  induction xs with
  | nil => intro _ _; simp
  | cons x xs ih =>
    intro h hE
    rw [List.length_cons, Nat.mul_succ] at hE ⊢
    obtain ⟨i1, i2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by omega)
    obtain ⟨hx, hxd⟩ := h x (by simp)
    rw [List.map_cons, List.prod_cons]
    have dx := (deg_one_sub x).trans hxd
    have d2 := deg_one_sub (xs.map fun x => 1 - x).prod
    refine ⟨?_, (totalDegree_mul _ _).trans (by omega)⟩
    have e : 1 - (1 - x) * (xs.map fun x => 1 - x).prod =
        x + (1 - x) * (1 - (xs.map fun x => 1 - x).prod) := by ring
    rw [e]
    exact add_mem hx (cd_mul i1 (by omega))

/-- A valid sequent with at most three formulas, each with `pd ≤ d`, is refuted in degree `3 d`. -/
theorem valid_refA {A : Set (PP p)} {S : Seq} {d D' : ℕ} (hval : ∀ a : Assignment, SeqSat p a S)
    (hpd : ∀ φ ∈ S.1 ++ S.2, pd p φ ≤ d) (hlen : (S.1 ++ S.2).length ≤ 3) (h3 : 3 * d ≤ D')
    (h2 : 2 ≤ D') : RefA A (trS p S) D' := by
  unfold RefA
  set B : Set (PP p) := A ∪ (↑(trS p S) : Set (PP p)) with hB
  set xs : List (PP p) := S.1.map (fun φ => sg false (val p φ)) ++
    S.2.map (fun φ => sg true (val p φ)) with hxs
  have hdD : d ≤ D' := by omega
  have hx : ∀ x ∈ xs, x ∈ CD B D' ∧ x.totalDegree ≤ d := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 h
      have hp := hpd φ (List.mem_append_left _ hφ)
      refine ⟨split_cd φ false (hp.trans hdD) fun g hg => ?_, (sg_deg _ _).trans hp⟩
      exact ax_memA (mem_trS.2 (Or.inl ⟨φ, hφ, hg⟩))
        (((deg_tr hg).trans (td_le_pd φ false)).trans (hp.trans hdD))
    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 h
      have hp := hpd φ (List.mem_append_right _ hφ)
      refine ⟨split_cd φ true (hp.trans hdD) fun g hg => ?_, (sg_deg _ _).trans hp⟩
      exact ax_memA (mem_trS.2 (Or.inr ⟨φ, hφ, hg⟩))
        (((deg_tr hg).trans (td_le_pd φ true)).trans (hp.trans hdD))
  have hl : xs.length ≤ 3 := by
    rw [hxs, List.length_append, List.length_map, List.length_map]
    rw [List.length_append] at hlen; exact hlen
  have hdl : d * xs.length ≤ D' := (Nat.mul_le_mul_left d hl).trans (by omega)
  obtain ⟨k1, k2⟩ := one_sub_prod_list xs hx hdl
  have hcube : ∀ a : Set ℕ, eval (indPt a) ((xs.map fun x => 1 - x).prod) = 0 := by
    intro a
    rw [C1.indPt_eq]
    set b : Assignment := fun i => decide (i ∈ a) with hb
    have hex : ∃ x ∈ xs, eval (boolPt (F := ZMod p) b) x = 1 := by
      by_cases hall : ∀ φ ∈ S.1, φ.eval p b = true
      · obtain ⟨ψ, hψ, he⟩ := hval b hall
        exact ⟨sg true (val p ψ), List.mem_append_right _ (List.mem_map.2 ⟨ψ, hψ, rfl⟩), by
          rw [eval_sg_val, if_pos he]⟩
      · push Not at hall
        obtain ⟨φ, hφ, he⟩ := hall
        have he' : φ.eval p b = false := by simpa using he
        exact ⟨sg false (val p φ), List.mem_append_left _ (List.mem_map.2 ⟨φ, hφ, rfl⟩), by
          rw [eval_sg_val, if_pos he']⟩
    obtain ⟨x, hxm, hx1⟩ := hex
    rw [map_list_prod, List.map_map]
    refine List.prod_eq_zero (List.mem_map.2 ⟨x, hxm, ?_⟩)
    simp [hx1]
  have k3 := cd_of_cube (Ax := B) (D := D') h2 (k2.trans hdl) hcube
  have := add_mem k1 k3
  rwa [sub_add_cancel] at this

/-- Variant of `PICT.ref_of_derive` with the degree of the term at hand. -/
theorem refA_of_derive' {A : Set (PP p)} {L₁ L' : PLine p} {D₁ D' : ℕ} (hD : D₁ ≤ D')
    (h : ∀ g ∈ L₁, g.totalDegree ≤ D₁ → g ∈ CD (A ∪ (↑L' : Set (PP p))) D')
    (h1 : RefA A L₁ D₁) : RefA A L' D' := by
  refine cd_subst hD ?_ h1
  rintro f (hf | hf) hd
  · exact mem_CD_of_pcd (PCD.ax (Or.inl hf) (hd.trans hD))
  · exact h f (Finset.mem_coe.1 hf) hd

/-- **Deduction on a line.**  If every term of `L₁` is a term of `L'` or implies the indicator `h`,
a refutation below `L₁` in degree `D₀` derives `1 - h` below `L'` in degree `max D₀ (2 d) + d`. -/
theorem ded_lineA {A : Set (PP p)} {L₁ L' : PLine p} {h : PP p} {d D₀ D' : ℕ} (hd1 : 1 ≤ d)
    (hcube : ∀ a : Assignment, eval (boolPt (F := ZMod p) a) h = 0 ∨
      eval (boolPt (F := ZMod p) a) h = 1)
    (hdeg : h.totalDegree ≤ d)
    (hL : ∀ g ∈ L₁, g ∈ L' ∨ (g.totalDegree ≤ d ∧ ∀ a : Assignment,
      eval (boolPt (F := ZMod p) a) g * (1 - eval (boolPt (F := ZMod p) a) h) = 0))
    (hD : D₀ + d ≤ D') (h3 : 3 * d ≤ D') (hr : RefA A L₁ D₀) :
    1 - h ∈ CD (A ∪ (↑L' : Set (PP p))) D' := by
  set A' : Set (PP p) := A ∪ (↑L' : Set (PP p)) with hA'
  have m1 : D₀ ≤ max D₀ (2 * d) := le_max_left _ _
  have m2 : 2 * d ≤ max D₀ (2 * d) := le_max_right _ _
  have key : (1 : PP p) ∈ CD (insert h A') (max D₀ (2 * d)) := by
    refine cd_subst m1 ?_ hr
    rintro f (hf | hf) hfd
    · exact mem_CD_of_pcd (PCD.ax (Or.inr (Or.inl hf)) (hfd.trans m1))
    · rcases hL f (Finset.mem_coe.1 hf) with h' | ⟨hfd', hc⟩
      · exact mem_CD_of_pcd (PCD.ax (Or.inr (Or.inr (Finset.mem_coe.2 h'))) (hfd.trans m1))
      · have hh : h ∈ CD (insert h A') (max D₀ (2 * d)) :=
          mem_CD_of_pcd (PCD.ax (Or.inl rfl) (by omega))
        have e : f = f * h + f * (1 - h) := by ring
        rw [e]
        have t1 := deg_one_sub h
        refine add_mem (cd_mul hh (by omega)) (cd_of_cube (by omega) ?_ fun a => ?_)
        · exact (totalDegree_mul _ _).trans (by omega)
        · rw [C1.indPt_eq, map_mul, map_sub, map_one]; exact hc _
  have hm : max D₀ (2 * d) + d ≤ D' := by
    have := max_le (show D₀ ≤ D' - d by omega) (show 2 * d ≤ D' - d by omega)
    omega
  have := cd_deduct (PIC.cube_set hcube) hdeg hm (by omega) key
  rwa [mul_one] at this

/-- **Cut with an indicator.**  Terms of `L₁` outside `L'` imply `h`, terms of `L₂` outside `L'`
exclude `h`.  Deduction on `L₁`. -/
theorem cut_coreA {A : Set (PP p)} {L₁ L₂ L' : PLine p} {h : PP p} {d D₀ D' : ℕ} (hd1 : 1 ≤ d)
    (hcube : ∀ a : Assignment, eval (boolPt (F := ZMod p) a) h = 0 ∨
      eval (boolPt (F := ZMod p) a) h = 1)
    (hdeg : h.totalDegree ≤ d)
    (hL₁ : ∀ g ∈ L₁, g ∈ L' ∨ (g.totalDegree ≤ d ∧ ∀ a : Assignment,
      eval (boolPt (F := ZMod p) a) g * (1 - eval (boolPt (F := ZMod p) a) h) = 0))
    (hL₂ : ∀ g ∈ L₂, g ∈ L' ∨ (g.totalDegree ≤ d ∧ ∀ a : Assignment,
      eval (boolPt (F := ZMod p) a) g * eval (boolPt (F := ZMod p) a) h = 0))
    (hD : D₀ + d ≤ D') (h3 : 3 * d ≤ D') (hr1 : RefA A L₁ D₀) (hr2 : RefA A L₂ D') :
    RefA A L' D' := by
  have hb := ded_lineA hd1 hcube hdeg hL₁ hD h3 hr1
  refine refA_of_derive' le_rfl (fun g hg hgd => ?_) hr2
  rcases hL₂ g hg with h' | ⟨hgd', hc⟩
  · exact ax_memA h' hgd
  · have e : g = g * (1 - h) + g * h := by ring
    rw [e]
    have t1 := deg_one_sub h
    refine add_mem (cd_mul hb (by omega)) (cd_of_cube (by omega) ?_ fun a => ?_)
    · exact (totalDegree_mul _ _).trans (by omega)
    · rw [C1.indPt_eq, map_mul]; exact hc _

/-- Absorption at a gate: `y (1 - ∏ x_ψ)` is derived if `1 - x_ψ` is derived for all members
except the pivot `ψs`, and `y` implies `x_ψs`. -/
theorem gate_absorb {A : Set (PP p)} {E d : ℕ} (s : Bool) (ψs : Fm) {y : PP p}
    (hy : y.totalDegree ≤ d) (h2 : 2 ≤ E) (h2d : 2 * d ≤ E) :
    ∀ l : List Fm, (l.map (pd p)).sum ≤ d →
      (∀ ψ ∈ l, ψ ≠ ψs → 1 - sg s (val p ψ) ∈ CD A E) →
      (ψs ∈ l → ∀ a : Assignment, eval (boolPt (F := ZMod p) a) y *
        (1 - eval (boolPt (F := ZMod p) a) (sg s (val p ψs))) = 0) →
      y * (1 - (l.map fun ψ => sg s (val p ψ)).prod) ∈ CD A E := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons ψ l ih =>
    intro hsum hsm hcb
    rw [List.map_cons, List.sum_cons] at hsum
    rw [List.map_cons, List.prod_cons]
    have dP : ((l.map fun ψ => sg s (val p ψ)).prod).totalDegree ≤ (l.map (pd p)).sum :=
      deg_list_prod l _ _ (fun χ _ => sg_deg s χ)
    have dx : (1 - sg s (val p ψ)).totalDegree ≤ pd p ψ := (deg_one_sub _).trans (sg_deg s ψ)
    have dyP := totalDegree_mul y ((l.map fun ψ => sg s (val p ψ)).prod)
    have e : y * (1 - sg s (val p ψ) * (l.map fun ψ => sg s (val p ψ)).prod) =
        y * (1 - (l.map fun ψ => sg s (val p ψ)).prod) +
          (y * (l.map fun ψ => sg s (val p ψ)).prod) * (1 - sg s (val p ψ)) := by ring
    rw [e]
    refine add_mem (ih (by omega) (fun χ hχ => hsm χ (List.mem_cons_of_mem _ hχ))
      (fun hm => hcb (List.mem_cons_of_mem _ hm))) ?_
    by_cases e' : ψ = ψs
    · refine cd_of_cube h2 ((totalDegree_mul _ _).trans (by omega)) fun a => ?_
      rw [C1.indPt_eq, map_mul, map_mul, map_sub, map_one]
      have := hcb (by rw [e']; exact List.mem_cons_self) (fun i => decide (i ∈ a))
      rw [← e'] at this
      linear_combination
        (eval (boolPt (F := ZMod p) fun i => decide (i ∈ a))
          ((l.map fun ψ => sg s (val p ψ)).prod)) * this
    · exact cd_mul (hsm ψ List.mem_cons_self e') (by omega)

/-- **Gate rule with many premises.**  The conclusion `L'` contains the product term of the gate;
the premise for the member `ψ` consists of terms of `L'` and terms of `ψ`.  All premises except
the pivot are refuted in degree `D₀`, the pivot in degree `D'`. -/
theorem gate_coreA {A : Set (PP p)} {L' : PLine p} {d D₀ D' : ℕ} (hd1 : 1 ≤ d) (s : Bool) (l : List Fm)
    (ψs : Fm) (Lψ : Fm → PLine p) (hsum : (l.map (pd p)).sum ≤ d)
    (hu : (l.map fun ψ => sg s (val p ψ)).prod ∈ L')
    (hL : ∀ ψ ∈ l, ∀ g ∈ Lψ ψ, g ∈ L' ∨ g ∈ trL p s ψ)
    (hD : D₀ + d ≤ D') (h3 : 3 * d ≤ D')
    (hsmall : ∀ ψ ∈ l, ψ ≠ ψs → RefA A (Lψ ψ) D₀) (hbig : ψs ∈ l → RefA A (Lψ ψs) D') :
    RefA A L' D' := by
  have hpdψ : ∀ ψ ∈ l, pd p ψ ≤ d := fun ψ hψ =>
    (le_sum_of_mem (List.mem_map.2 ⟨ψ, hψ, rfl⟩)).trans hsum
  have hterm : ∀ ψ ∈ l, ∀ g ∈ trL p s ψ, g.totalDegree ≤ d ∧ ∀ a : Assignment,
      eval (boolPt (F := ZMod p) a) g *
        (1 - eval (boolPt (F := ZMod p) a) (sg s (val p ψ))) = 0 := fun ψ hψ g hg =>
    ⟨((deg_tr hg).trans (td_le_pd ψ s)).trans (hpdψ ψ hψ), tr_imp hg⟩
  have h1 : ∀ ψ ∈ l, ψ ≠ ψs →
      1 - sg s (val p ψ) ∈ CD (A ∪ (↑L' : Set (PP p))) D' := fun ψ hψ hne =>
    ded_lineA hd1 (sg_cube s ψ) ((sg_deg s ψ).trans (hpdψ ψ hψ))
      (fun g hg => (hL ψ hψ g hg).imp id (hterm ψ hψ g)) hD h3 (hsmall ψ hψ hne)
  have du : ((l.map fun ψ => sg s (val p ψ)).prod).totalDegree ≤ d :=
    (deg_list_prod l _ _ (fun χ _ => sg_deg s χ)).trans hsum
  have hu' := ax_memA (A := A) (D := D') hu (du.trans (by omega))
  by_cases hm : ψs ∈ l
  · refine refA_of_derive' le_rfl (fun g hg hgd => ?_) (hbig hm)
    rcases hL ψs hm g hg with h' | h'
    · exact ax_memA h' hgd
    · obtain ⟨hgd', hc⟩ := hterm ψs hm g h'
      have e : g = g * (1 - (l.map fun ψ => sg s (val p ψ)).prod) +
          g * (l.map fun ψ => sg s (val p ψ)).prod := by ring
      rw [e]
      exact add_mem (gate_absorb s ψs hgd' (by omega) (by omega) l hsum h1 (fun _ => hc))
        (cd_mul hu' (by omega))
  · have := gate_absorb (A := A ∪ (↑L' : Set (PP p))) (E := D') s ψs (y := 1) (d := d)
      (by simp) (by omega) (by omega) l hsum h1 (fun h => absurd h hm)
    rw [one_mul] at this
    have h4 := add_mem this hu'
    unfold RefA
    rwa [sub_add_cancel] at h4

/-! ## One step of the sequent calculus -/

/-- **Step lemma.**  `S` follows from `prev` by a rule of the pinned calculus, all sequents in
`DegS p d`.  If every premise is refuted in degree `D'` and every premise except the pivot `Ts` in
degree `D₀ ≤ D' - d`, then `S` is refuted in degree `D'`. -/
theorem step_refA {F : CNF} {A : Set (PP p)} (hA : cnfAx F ⊆ A) {d w D₀ D' : ℕ} (hd1 : 1 ≤ d) (hw : ∀ C ∈ F, C.card ≤ w)
    (hwD : w ≤ D') (hD : D₀ + d ≤ D') (h3 : 3 * d ≤ D')
    {prev : List Seq} {S : Seq} (hstep : FStep p F prev S) (hdS : DegS p d S)
    (hdT : ∀ T ∈ prev, DegS p d T) (Ts : Seq)
    (hbig : ∀ T ∈ prev, RefA A (trS p T) D')
    (hsmall : ∀ T ∈ prev, T ≠ Ts → RefA A (trS p T) D₀) : RefA A (trS p S) D' := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h2 : 2 ≤ D' := by omega
  have hsat : ∀ {S' : Seq}, FStep p (∅ : CNF) [] S' → ∀ a : Assignment, SeqSat p a S' :=
    fun hS' a => fstep_sound hp0 (F := ∅) (a := a) (fun C hC => by simp at hC)
      (prev := []) (fun T hT => by simp at hT) hS'
  have hsubref : ∀ T ∈ prev, trS p T ⊆ trS p S → RefA A (trS p S) D' := fun T hT hsub =>
    refA_of_derive' le_rfl (fun g hg hgd => ax_memA (hsub hg) hgd) (hbig T hT)
  rcases hstep with ⟨C, hC, rfl⟩ | ⟨φ, rfl⟩ | rfl | rfl | ⟨r0, hr0, rfl⟩ | ⟨r, hr, rfl⟩ |
      ⟨r, s, φ, l, hrs, rfl⟩ | ⟨r, φ, l, rfl⟩ | ⟨r, s, φ, l, hrs, rfl⟩ | ⟨r, φ, l, rfl⟩ |
      ⟨T, hT, h1, h2'⟩ | ⟨φ, h1, h2'⟩ |
      ⟨φ, Γ, Δ, rfl, h1⟩ | ⟨φ, Γ, Δ, rfl, h1⟩ | ⟨l, Γ, Δ, φ, hφ, rfl, h1⟩ | ⟨l, Γ, Δ, rfl, h1⟩ |
      ⟨l, Γ, Δ, rfl, h1⟩ | ⟨l, Γ, Δ, φ, hφ, rfl, h1⟩
  · -- clause axiom
    have hsub : (C.image litInd : PLine p) ⊆ trS p ([], [clauseFm C]) := by
      intro g hg
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hg
      refine mem_trS.2 (Or.inr ⟨clauseFm C, by simp, ?_⟩)
      exact (mem_trL_or_true _ _).2 ⟨litFm l, List.mem_map.2 ⟨l, Finset.mem_toList.2 hl, rfl⟩,
        litInd_mem l⟩
    exact refA_of_derive' le_rfl (fun g hg hgd => ax_memA (hsub hg) hgd)
      (refA_init (hA ⟨C, hC, rfl⟩) ((hw C hC).trans hwD) (by omega))
  · -- φ ⊢ φ
    refine valid_refA (hsat (Or.inr (Or.inl ⟨φ, rfl⟩))) ?_ (by simp) h3 h2
    intro ψ hψ
    have e : ψ = φ := by simpa using hψ
    subst e
    obtain ⟨s, hs, -⟩ := tr_single (p := p) ψ
    rw [← hs]
    cases s
    · exact hdS.1 ψ (by simp)
    · exact hdS.2 ψ (by simp)
  · -- ⊢ AND()
    refine valid_refA (hsat (Or.inr (Or.inr (Or.inl rfl)))) ?_ (by simp) h3 h2
    intro ψ hψ
    have e : ψ = .and [] := by simpa using hψ
    subst e; rw [pd_and]; simp
  · -- OR() ⊢
    refine valid_refA (hsat (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ?_ (by simp) h3 h2
    intro ψ hψ
    have e : ψ = .or [] := by simpa using hψ
    subst e; rw [pd_or]; simp
  · -- ⊢ MOD_0()
    refine valid_refA (hsat (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, hr0, rfl⟩)))))) ?_ (by simp) h3 h2
    intro ψ hψ
    have e : ψ = .mod r0 [] := by simpa using hψ
    subst e; rw [pd_mod]; simp
  · -- MOD_r() ⊢
    refine valid_refA (hsat (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))))))
      ?_ (by simp) h3 h2
    intro ψ hψ
    have e : ψ = .mod r [] := by simpa using hψ
    subst e; rw [pd_mod]; simp
  · -- MOD axiom 1
    refine valid_refA (hsat (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨r, s, φ, l, hrs, rfl⟩)))))))) ?_ (by simp) h3 h2
    have hA : pd p (.mod r (φ :: l)) ≤ d := by
      have := hdS.1 (.mod r (φ :: l)) (by simp); rwa [td_mod] at this
    have hB : pd p (.mod s l) ≤ d := by
      have := hdS.2 (.mod s l) (by simp); rwa [td_mod] at this
    intro ψ hψ
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at hψ
    rcases hψ with rfl | rfl | rfl
    · exact hA
    · exact (pd_le_mod (r := r) (l := ψ :: l) (by simp)).trans hA
    · exact hB
  · -- MOD axiom 2
    refine valid_refA (hsat (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨r, φ, l, rfl⟩))))))))) ?_ (by simp) h3 h2
    have hA : pd p (.mod r (φ :: l)) ≤ d := by
      have := hdS.1 (.mod r (φ :: l)) (by simp); rwa [td_mod] at this
    have hB : pd p (.mod r l) ≤ d := by
      have := hdS.2 (.mod r l) (by simp); rwa [td_mod] at this
    intro ψ hψ
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at hψ
    rcases hψ with rfl | rfl | rfl
    · exact hA
    · exact (pd_le_mod (r := r) (l := ψ :: l) (by simp)).trans hA
    · exact hB
  · -- MOD axiom 3
    refine valid_refA (hsat (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨r, s, φ, l, hrs, rfl⟩)))))))))) ?_ (by simp) h3 h2
    have hA : pd p (.mod r (φ :: l)) ≤ d := by
      have := hdS.2 (.mod r (φ :: l)) (by simp); rwa [td_mod] at this
    have hB : pd p (.mod s l) ≤ d := by
      have := hdS.1 (.mod s l) (by simp); rwa [td_mod] at this
    intro ψ hψ
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at hψ
    rcases hψ with rfl | rfl | rfl
    · exact (pd_le_mod (r := r) (l := ψ :: l) (by simp)).trans hA
    · exact hB
    · exact hA
  · -- MOD axiom 4
    refine valid_refA (hsat (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨r, φ, l, rfl⟩))))))))))) ?_ (by simp) h3 h2
    have hA : pd p (.mod r (φ :: l)) ≤ d := by
      have := hdS.2 (.mod r (φ :: l)) (by simp); rwa [td_mod] at this
    have hB : pd p (.mod r l) ≤ d := by
      have := hdS.1 (.mod r l) (by simp); rwa [td_mod] at this
    intro ψ hψ
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at hψ
    rcases hψ with rfl | rfl | rfl
    · exact hB
    · exact (pd_le_mod (r := r) (l := ψ :: l) (by simp)).trans hA
    · exact hA
  · -- weakening
    refine hsubref T hT fun g hg => ?_
    rcases mem_trS.1 hg with ⟨ψ, hψ, h⟩ | ⟨ψ, hψ, h⟩
    · exact mem_trS.2 (Or.inl ⟨ψ, h1 hψ, h⟩)
    · exact mem_trS.2 (Or.inr ⟨ψ, h2' hψ, h⟩)
  · -- cut
    have hpd : pd p φ ≤ d := by
      obtain ⟨s, hs, -⟩ := tr_single (p := p) φ
      rw [← hs]
      cases s
      · exact (hdT _ h2').1 φ (by simp)
      · exact (hdT _ h1).2 φ (by simp)
    have m1 : ∀ g ∈ trS p (S.1, φ :: S.2), g ∈ trS p S ∨ g ∈ trL p true φ := by
      intro g hg
      rcases mem_trS.1 hg with ⟨ψ, hψ, h⟩ | ⟨ψ, hψ, h⟩
      · exact Or.inl (mem_trS.2 (Or.inl ⟨ψ, hψ, h⟩))
      · rcases List.mem_cons.1 hψ with rfl | hψ'
        · exact Or.inr h
        · exact Or.inl (mem_trS.2 (Or.inr ⟨ψ, hψ', h⟩))
    have m2 : ∀ g ∈ trS p (φ :: S.1, S.2), g ∈ trS p S ∨ g ∈ trL p false φ := by
      intro g hg
      rcases mem_trS.1 hg with ⟨ψ, hψ, h⟩ | ⟨ψ, hψ, h⟩
      · rcases List.mem_cons.1 hψ with rfl | hψ'
        · exact Or.inr h
        · exact Or.inl (mem_trS.2 (Or.inl ⟨ψ, hψ', h⟩))
      · exact Or.inl (mem_trS.2 (Or.inr ⟨ψ, hψ, h⟩))
    have dg : ∀ (s : Bool) (g : PP p), g ∈ trL p s φ → g.totalDegree ≤ d := fun s g hg =>
      ((deg_tr hg).trans (td_le_pd φ s)).trans hpd
    have hne : (S.1, φ :: S.2) ≠ (φ :: S.1, S.2) := by
      intro e
      have := congrArg (fun T : Seq => T.1.length) e
      simp at this
    by_cases e1 : (S.1, φ :: S.2) = Ts
    · -- deduction on the second premise, with the indicator of "φ false"
      have e2 : (φ :: S.1, S.2) ≠ Ts := fun e => hne (e1.trans e.symm)
      refine cut_coreA hd1 (sg_cube false φ) ((sg_deg false φ).trans hpd) (L₁ := trS p (φ :: S.1, S.2))
        (L₂ := trS p (S.1, φ :: S.2)) ?_ ?_ hD h3 (hsmall _ h2' e2) (hbig _ h1)
      · intro g hg
        exact (m2 g hg).imp id fun h => ⟨dg false g h, tr_imp h⟩
      · intro g hg
        refine (m1 g hg).imp id fun h => ⟨dg true g h, fun a => ?_⟩
        have := tr_excl (s := false) (φ := φ) (g := g) h a
        simpa using this
    · refine cut_coreA hd1 (sg_cube true φ) ((sg_deg true φ).trans hpd) (L₁ := trS p (S.1, φ :: S.2))
        (L₂ := trS p (φ :: S.1, S.2)) ?_ ?_ hD h3 (hsmall _ h1 e1) (hbig _ h2')
      · intro g hg
        exact (m1 g hg).imp id fun h => ⟨dg true g h, tr_imp h⟩
      · intro g hg
        refine (m2 g hg).imp id fun h => ⟨dg false g h, fun a => ?_⟩
        have := tr_excl (s := true) (φ := φ) (g := g) h a
        simpa using this
  · -- NOT left
    refine hsubref _ h1 fun g hg => ?_
    rcases mem_trS.1 hg with ⟨ψ, hψ, h⟩ | ⟨ψ, hψ, h⟩
    · exact mem_trS.2 (Or.inl ⟨ψ, List.mem_cons_of_mem _ hψ, h⟩)
    · rcases List.mem_cons.1 hψ with rfl | hψ'
      · exact mem_trS.2 (Or.inl ⟨.neg ψ, List.mem_cons_self, by rw [trL_neg]; exact h⟩)
      · exact mem_trS.2 (Or.inr ⟨ψ, hψ', h⟩)
  · -- NOT right
    refine hsubref _ h1 fun g hg => ?_
    rcases mem_trS.1 hg with ⟨ψ, hψ, h⟩ | ⟨ψ, hψ, h⟩
    · rcases List.mem_cons.1 hψ with rfl | hψ'
      · exact mem_trS.2 (Or.inr ⟨.neg ψ, List.mem_cons_self, by rw [trL_neg]; exact h⟩)
      · exact mem_trS.2 (Or.inl ⟨ψ, hψ', h⟩)
    · exact mem_trS.2 (Or.inr ⟨ψ, List.mem_cons_of_mem _ hψ, h⟩)
  · -- AND left
    refine hsubref _ h1 fun g hg => ?_
    rcases mem_trS.1 hg with ⟨ψ, hψ, h⟩ | ⟨ψ, hψ, h⟩
    · rcases List.mem_cons.1 hψ with rfl | hψ'
      · exact mem_trS.2 (Or.inl ⟨.and l, List.mem_cons_self,
          (mem_trL_and_false l g).2 ⟨ψ, hφ, h⟩⟩)
      · exact mem_trS.2 (Or.inl ⟨ψ, List.mem_cons_of_mem _ hψ', h⟩)
    · exact mem_trS.2 (Or.inr ⟨ψ, hψ, h⟩)
  · -- AND right
    have hsum : (l.map (pd p)).sum ≤ d := by
      have := hdS.2 (.and l) (by simp)
      rwa [td_and_true, pd_and] at this
    refine gate_coreA hd1 true l (Ts.2.headD (.var 0)) (fun ψ => trS p (Γ, ψ :: Δ)) hsum ?_ ?_ hD
      h3 (fun ψ hψ hne => hsmall _ (h1 ψ hψ) (fun e => hne (by rw [← e]; rfl)))
      (fun hm => hbig _ (h1 _ hm))
    · refine mem_trS.2 (Or.inr ⟨.and l, List.mem_cons_self, ?_⟩)
      rw [trL_and_true, val_and]
      have e : (l.map fun ψ => sg true (val p ψ)) = l.map (val p) :=
        List.map_congr_left fun ψ _ => by simp [sg]
      rw [e]; simp
    · intro ψ hψ g hg
      rcases mem_trS.1 hg with ⟨χ, hχ, h⟩ | ⟨χ, hχ, h⟩
      · exact Or.inl (mem_trS.2 (Or.inl ⟨χ, hχ, h⟩))
      · rcases List.mem_cons.1 hχ with rfl | hχ'
        · exact Or.inr h
        · exact Or.inl (mem_trS.2 (Or.inr ⟨χ, List.mem_cons_of_mem _ hχ', h⟩))
  · -- OR left
    have hsum : (l.map (pd p)).sum ≤ d := by
      have := hdS.1 (.or l) (by simp)
      rwa [td_or_false, pd_or] at this
    refine gate_coreA hd1 false l (Ts.1.headD (.var 0)) (fun ψ => trS p (ψ :: Γ, Δ)) hsum ?_ ?_ hD
      h3 (fun ψ hψ hne => hsmall _ (h1 ψ hψ) (fun e => hne (by rw [← e]; rfl)))
      (fun hm => hbig _ (h1 _ hm))
    · refine mem_trS.2 (Or.inl ⟨.or l, List.mem_cons_self, ?_⟩)
      rw [trL_or_false, val_or]
      have e : (l.map fun ψ => sg false (val p ψ)) = l.map (fun ψ => 1 - val p ψ) :=
        List.map_congr_left fun ψ _ => by simp [sg]
      rw [e, sub_sub_cancel]; simp
    · intro ψ hψ g hg
      rcases mem_trS.1 hg with ⟨χ, hχ, h⟩ | ⟨χ, hχ, h⟩
      · rcases List.mem_cons.1 hχ with rfl | hχ'
        · exact Or.inr h
        · exact Or.inl (mem_trS.2 (Or.inl ⟨χ, List.mem_cons_of_mem _ hχ', h⟩))
      · exact Or.inl (mem_trS.2 (Or.inr ⟨χ, hχ, h⟩))
  · -- OR right
    refine hsubref _ h1 fun g hg => ?_
    rcases mem_trS.1 hg with ⟨ψ, hψ, h⟩ | ⟨ψ, hψ, h⟩
    · exact mem_trS.2 (Or.inl ⟨ψ, hψ, h⟩)
    · rcases List.mem_cons.1 hψ with rfl | hψ'
      · exact mem_trS.2 (Or.inr ⟨.or l, List.mem_cons_self,
          (mem_trL_or_true l g).2 ⟨ψ, hφ, h⟩⟩)
      · exact mem_trS.2 (Or.inr ⟨ψ, List.mem_cons_of_mem _ hψ', h⟩)

/-! ### The same lemmas over the clauses of `F` (the original statements) -/

/-- A valid sequent with at most three formulas, each with `pd ≤ d`, is refuted in degree `3 d`. -/
theorem valid_ref {Φ : CNF} {S : Seq} {d D' : ℕ} (hval : ∀ a : Assignment, SeqSat p a S)
    (hpd : ∀ φ ∈ S.1 ++ S.2, pd p φ ≤ d) (hlen : (S.1 ++ S.2).length ≤ 3) (h3 : 3 * d ≤ D')
    (h2 : 2 ≤ D') : Ref Φ (trS p S) D' :=
  valid_refA hval hpd hlen h3 h2

/-- Variant of `PICT.ref_of_derive` with the degree of the term at hand. -/
theorem ref_of_derive' {Φ : CNF} {L₁ L' : PLine p} {D₁ D' : ℕ} (hD : D₁ ≤ D')
    (h : ∀ g ∈ L₁, g.totalDegree ≤ D₁ → g ∈ CD (cnfAx Φ ∪ (↑L' : Set (PP p))) D')
    (h1 : Ref Φ L₁ D₁) : Ref Φ L' D' :=
  refA_of_derive' hD h h1

/-- **Deduction on a line.** -/
theorem ded_line {Φ : CNF} {L₁ L' : PLine p} {h : PP p} {d D₀ D' : ℕ} (hd1 : 1 ≤ d)
    (hcube : ∀ a : Assignment, eval (boolPt (F := ZMod p) a) h = 0 ∨
      eval (boolPt (F := ZMod p) a) h = 1)
    (hdeg : h.totalDegree ≤ d)
    (hL : ∀ g ∈ L₁, g ∈ L' ∨ (g.totalDegree ≤ d ∧ ∀ a : Assignment,
      eval (boolPt (F := ZMod p) a) g * (1 - eval (boolPt (F := ZMod p) a) h) = 0))
    (hD : D₀ + d ≤ D') (h3 : 3 * d ≤ D') (hr : Ref Φ L₁ D₀) :
    1 - h ∈ CD (cnfAx Φ ∪ (↑L' : Set (PP p))) D' :=
  ded_lineA hd1 hcube hdeg hL hD h3 hr

/-- **Cut with an indicator.** -/
theorem cut_core {Φ : CNF} {L₁ L₂ L' : PLine p} {h : PP p} {d D₀ D' : ℕ} (hd1 : 1 ≤ d)
    (hcube : ∀ a : Assignment, eval (boolPt (F := ZMod p) a) h = 0 ∨
      eval (boolPt (F := ZMod p) a) h = 1)
    (hdeg : h.totalDegree ≤ d)
    (hL₁ : ∀ g ∈ L₁, g ∈ L' ∨ (g.totalDegree ≤ d ∧ ∀ a : Assignment,
      eval (boolPt (F := ZMod p) a) g * (1 - eval (boolPt (F := ZMod p) a) h) = 0))
    (hL₂ : ∀ g ∈ L₂, g ∈ L' ∨ (g.totalDegree ≤ d ∧ ∀ a : Assignment,
      eval (boolPt (F := ZMod p) a) g * eval (boolPt (F := ZMod p) a) h = 0))
    (hD : D₀ + d ≤ D') (h3 : 3 * d ≤ D') (hr1 : Ref Φ L₁ D₀) (hr2 : Ref Φ L₂ D') :
    Ref Φ L' D' :=
  cut_coreA hd1 hcube hdeg hL₁ hL₂ hD h3 hr1 hr2

/-- **Gate rule with many premises.** -/
theorem gate_core {Φ : CNF} {L' : PLine p} {d D₀ D' : ℕ} (hd1 : 1 ≤ d) (s : Bool) (l : List Fm)
    (ψs : Fm) (Lψ : Fm → PLine p) (hsum : (l.map (pd p)).sum ≤ d)
    (hu : (l.map fun ψ => sg s (val p ψ)).prod ∈ L')
    (hL : ∀ ψ ∈ l, ∀ g ∈ Lψ ψ, g ∈ L' ∨ g ∈ trL p s ψ)
    (hD : D₀ + d ≤ D') (h3 : 3 * d ≤ D')
    (hsmall : ∀ ψ ∈ l, ψ ≠ ψs → Ref Φ (Lψ ψ) D₀) (hbig : ψs ∈ l → Ref Φ (Lψ ψs) D') :
    Ref Φ L' D' :=
  gate_coreA hd1 s l ψs Lψ hsum hu hL hD h3 hsmall hbig

/-- **Step lemma.** -/
theorem step_ref {F : CNF} {d w D₀ D' : ℕ} (hd1 : 1 ≤ d) (hw : ∀ C ∈ F, C.card ≤ w)
    (hwD : w ≤ D') (hD : D₀ + d ≤ D') (h3 : 3 * d ≤ D')
    {prev : List Seq} {S : Seq} (hstep : FStep p F prev S) (hdS : DegS p d S)
    (hdT : ∀ T ∈ prev, DegS p d T) (Ts : Seq)
    (hbig : ∀ T ∈ prev, Ref F (trS p T) D')
    (hsmall : ∀ T ∈ prev, T ≠ Ts → Ref F (trS p T) D₀) : Ref F (trS p S) D' :=
  step_refA (A := cnfAx F) subset_rfl hd1 hw hwD hD h3 hstep hdS hdT Ts hbig hsmall

/-! ## Tree-like proofs -/

/-- Tree-like derivations in the pinned sequent calculus.  One node: the sequent `S` follows by
`FStep p F prev S` from the sequents of the list `prev`, each with its own subtree of `sz T` nodes.
`P` holds for every sequent of the tree.  The last index is the number of nodes. -/
inductive TProof (p : ℕ) (F : CNF) (P : Seq → Prop) : Seq → ℕ → Prop
  | node {S : Seq} (prev : List Seq) (sz : Seq → ℕ)
      (hprev : ∀ T ∈ prev, TProof p F P T (sz T)) (hstep : FStep p F prev S) (hP : P S) :
      TProof p F P S ((prev.map sz).sum + 1)

theorem TProof.pos {F : CNF} {P : Seq → Prop} {S : Seq} {s : ℕ} (h : TProof p F P S s) :
    1 ≤ s := by
  cases h; omega

theorem TProof.prop {F : CNF} {P : Seq → Prop} {S : Seq} {s : ℕ} (h : TProof p F P S s) :
    P S := by
  cases h with
  | node _ _ _ _ hP => exact hP

theorem two_le_sum {α : Type} (f : α → ℕ) : ∀ (l : List α) {x y : α}, x ∈ l → y ∈ l → x ≠ y →
    f x + f y ≤ (l.map f).sum
  | [], _, _, hx, _, _ => by simp at hx
  | a :: l, x, y, hx, hy, hne => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with hxa | hx'
    · rcases List.mem_cons.1 hy with hya | hy'
      · exact absurd (hxa.trans hya.symm) hne
      · have := le_sum_of_mem (List.mem_map.2 ⟨y, hy', rfl⟩ : f y ∈ l.map f)
        rw [hxa]; omega
    · rcases List.mem_cons.1 hy with hya | hy'
      · have := le_sum_of_mem (List.mem_map.2 ⟨x, hx', rfl⟩ : f x ∈ l.map f)
        rw [hya]; omega
      · have := two_le_sum f l hx' hy' hne
        omega

/-- A pivot: every other member of the list has at most half of the total. -/
theorem exists_pivot (prev : List Seq) (sz : Seq → ℕ) :
    ∃ Ts : Seq, ∀ T ∈ prev, T ≠ Ts → 2 * sz T ≤ (prev.map sz).sum := by
  by_cases hne : prev.toFinset.Nonempty
  · obtain ⟨Ts, hTs, hmax⟩ := prev.toFinset.exists_max_image sz hne
    refine ⟨Ts, fun T hT hTne => ?_⟩
    have h1 := two_le_sum sz prev hT (List.mem_toFinset.1 hTs) hTne
    have h2 := hmax T (List.mem_toFinset.2 hT)
    omega
  · refine ⟨([], []), fun T hT _ => ?_⟩
    exact absurd ⟨T, List.mem_toFinset.2 hT⟩ hne

/-- **Degree of a sequent tree.** -/
theorem tproof_ref {F : CNF} {d w c : ℕ} (hd1 : 1 ≤ d) (hw : ∀ C ∈ F, C.card ≤ w)
    (hwc : w ≤ c) (hdc : 3 * d ≤ c) {S : Seq} {s : ℕ} (h : TProof p F (DegS p d) S s) :
    ∀ k, s ≤ 2 ^ k → Ref F (trS p S) (d * k + c) := by
  induction h with
  | @node S prev sz hprev hstep hP ih =>
    intro k hk
    have hszle : ∀ T ∈ prev, sz T ≤ (prev.map sz).sum := fun T hT =>
      le_sum_of_mem (List.mem_map.2 ⟨T, hT, rfl⟩)
    have hbig : ∀ T ∈ prev, Ref F (trS p T) (d * k + c) := fun T hT =>
      ih T hT k (by have := hszle T hT; omega)
    have hdT : ∀ T ∈ prev, DegS p d T := fun T hT => (hprev T hT).prop
    have hck : c ≤ d * k + c := Nat.le_add_left _ _
    cases k with
    | zero =>
      have hemp : ∀ T ∈ prev, False := fun T hT => by
        have := (hprev T hT).pos
        have := hszle T hT
        simp at hk
        omega
      exact step_ref hd1 hw (by omega) (D₀ := 0) (by omega) (by omega) hstep hP hdT S hbig
        (fun T hT _ => (hemp T hT).elim)
    | succ k =>
      obtain ⟨Ts, hTs⟩ := exists_pivot prev sz
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have e : d * (k + 1) + c = d * k + c + d := by ring
      have hck' : c ≤ d * k + c := Nat.le_add_left _ _
      exact step_ref hd1 hw (by omega) (D₀ := d * k + c) (by omega) (by omega) hstep hP hdT Ts
        hbig (fun T hT hne => ih T hT k (by have := hTs T hT hne; omega))

/-- **Tree-like degree-size relation for the pinned sequent calculus.**  A tree-like refutation
with at most `2^k` nodes, all sequents in `DegS p d`, of a CNF of width at most `w`, gives a
polynomial calculus refutation over `F_p` of degree `d k + max w (3 d)`.  No bound on the depth of
the formulas and no bound on `d`. -/
theorem tree_frege_pc_degree {F : CNF} {d w : ℕ} (hd1 : 1 ≤ d) (hw : ∀ C ∈ F, C.card ≤ w)
    {s : ℕ} (h : TProof p F (DegS p d) ([], []) s) {k : ℕ} (hk : s ≤ 2 ^ k) :
    PCD (cnfAx (F := ZMod p) F) (d * k + max w (3 * d)) 1 := by
  have h1 := tproof_ref hd1 hw (le_max_left _ _) (le_max_right _ _) h k hk
  unfold Ref RefA at h1
  rw [trS_empty, Finset.coe_empty, Set.union_empty] at h1
  rcases h1 with h0 | h1
  · exact absurd h0 one_ne_zero
  · exact h1

/-- **Size from degree** for tree-like refutations in the sequent calculus. -/
theorem tree_frege_size_of_degree {F : CNF} {d w D0 : ℕ} (hd1 : 1 ≤ d)
    (hw : ∀ C ∈ F, C.card ≤ w) (hno : ¬ PCD (cnfAx (F := ZMod p) F) D0 1) {s : ℕ}
    (h : TProof p F (DegS p d) ([], []) s) : 2 ^ ((D0 - max w (3 * d)) / d) ≤ s := by
  by_contra hlt
  push Not at hlt
  have hpc := tree_frege_pc_degree hd1 hw h hlt.le
  generalize max w (3 * d) = c at hlt hpc
  by_cases hc : c ≤ D0
  · refine hno (pcd_mono ?_ hpc)
    have := Nat.mul_div_le (D0 - c) d
    omega
  · have e : D0 - c = 0 := by omega
    rw [e, Nat.zero_div, pow_zero] at hlt
    have := h.pos
    omega

/-! ## Basic facts on tree-like proofs -/

/-- The fragment may be enlarged. -/
theorem TProof.mono {F : CNF} {P Q : Seq → Prop} (hPQ : ∀ S, P S → Q S) {S : Seq} {s : ℕ}
    (h : TProof p F P S s) : TProof p F Q S s := by
  induction h with
  | node prev sz _ hstep hP ih => exact TProof.node prev sz ih hstep (hPQ _ hP)

/-- A node from premises with trees of some sizes. -/
theorem tproof_node {F : CNF} {P : Seq → Prop} {prev : List Seq} {S : Seq}
    (hprev : ∀ T ∈ prev, ∃ s, TProof p F P T s) (hstep : FStep p F prev S) (hP : P S) :
    ∃ s, TProof p F P S s := by
  refine ⟨_, TProof.node prev
    (fun T => if h : ∃ s, TProof p F P T s then Classical.choose h else 0)
    (fun T hT => ?_) hstep hP⟩
  have h := hprev T hT
  show TProof p F P T (if h : ∃ s, TProof p F P T s then Classical.choose h else 0)
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem fproof_nil {F : CNF} : FProof p F [] := by
  intro k hk; simp at hk

/-- **Tree-like is a special case of dag-like.**  A tree-like derivation of `S` with `s` nodes
gives a proof `FProof p F L` (the pinned dag-like notion) with at most `s` lines, containing `S`,
all lines in the fragment. -/
theorem tproof_to_fproof {F : CNF} {P : Seq → Prop} {S : Seq} {s : ℕ} (h : TProof p F P S s) :
    ∃ L : List Seq, FProof p F L ∧ S ∈ L ∧ L.length ≤ s ∧ ∀ T ∈ L, P T := by
  induction h with
  | @node S prev sz hprev hstep hP ih =>
    have key : ∀ l : List Seq, (∀ T ∈ l, T ∈ prev) →
        ∃ L0 : List Seq, FProof p F L0 ∧ (∀ T ∈ l, T ∈ L0) ∧ L0.length ≤ (l.map sz).sum ∧
          ∀ T ∈ L0, P T := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], fproof_nil, by simp, by simp, by simp⟩
      | cons T l ihl =>
        intro hl
        obtain ⟨L0, h0, m0, n0, q0⟩ := ihl fun U hU => hl U (List.mem_cons_of_mem _ hU)
        obtain ⟨L1, h1, m1, n1, q1⟩ := ih T (hl T List.mem_cons_self)
        refine ⟨L1 ++ L0, fproof_append h1 h0, ?_, ?_, ?_⟩
        · intro U hU
          rcases List.mem_cons.1 hU with rfl | hU'
          · exact List.mem_append_left _ m1
          · exact List.mem_append_right _ (m0 U hU')
        · rw [List.length_append, List.map_cons, List.sum_cons]; omega
        · intro U hU
          rcases List.mem_append.1 hU with hU' | hU'
          · exact q1 U hU'
          · exact q0 U hU'
    obtain ⟨L0, h0, m0, n0, q0⟩ := key prev fun T hT => hT
    refine ⟨L0 ++ [S], fproof_snoc h0 (fstep_mono m0 hstep), by simp, ?_, ?_⟩
    · rw [List.length_append]; simp; omega
    · intro U hU
      rcases List.mem_append.1 hU with hU' | hU'
      · exact q0 U hU'
      · rw [List.mem_singleton] at hU'; subst hU'; exact hP

/-- Soundness of tree-like refutations. -/
theorem TProof.unsat {F : CNF} {P : Seq → Prop} {s : ℕ} (h : TProof p F P ([], []) s) :
    ¬ Satisfiable F := by
  obtain ⟨L, hL, hm, -, -⟩ := tproof_to_fproof h
  rintro ⟨a, ha⟩
  have := fproof_sound (Fact.out : p.Prime).pos ha hL _ hm
  obtain ⟨ψ, hψ, -⟩ := this (by simp)
  simp at hψ

/-! ## Hypothesis sequents: the relative version

`TProofH p F H P S s` allows, besides the 18 rules, any sequent of a set `H` as a leaf.  The
hypothesis `S ∈ H` is translated into the polynomial `∏ (1 - g)` over the terms `g` of `trS p S`
(`hypAx`); on the cube it vanishes exactly when some term of the translation is `1`.  With at most
`k` terms per hypothesis the leaf is refuted in degree `k d` (`hyp_refA`, by the telescoping
`one_sub_prod_list`), and the tree induction is unchanged (`tproofH_refA`). -/

/-- Tree-like derivations from the clauses of `F` and the hypothesis sequents `H`: as `TProof`,
with one more kind of leaf, a sequent of `H` (one node). -/
inductive TProofH (p : ℕ) (F : CNF) (H : Set Seq) (P : Seq → Prop) : Seq → ℕ → Prop
  | node {S : Seq} (prev : List Seq) (sz : Seq → ℕ)
      (hprev : ∀ T ∈ prev, TProofH p F H P T (sz T)) (hstep : FStep p F prev S) (hP : P S) :
      TProofH p F H P S ((prev.map sz).sum + 1)
  | hyp {S : Seq} (hS : S ∈ H) (hP : P S) : TProofH p F H P S 1

theorem TProofH.pos {F : CNF} {H : Set Seq} {P : Seq → Prop} {S : Seq} {s : ℕ}
    (h : TProofH p F H P S s) : 1 ≤ s := by
  cases h <;> omega

theorem TProofH.prop {F : CNF} {H : Set Seq} {P : Seq → Prop} {S : Seq} {s : ℕ}
    (h : TProofH p F H P S s) : P S := by
  cases h with
  | node _ _ _ _ hP => exact hP
  | hyp _ hP => exact hP

/-- A tree-like derivation without hypotheses is one with hypotheses `H`, for every `H`. -/
theorem TProof.toH {F : CNF} {P : Seq → Prop} (H : Set Seq) {S : Seq} {s : ℕ}
    (h : TProof p F P S s) : TProofH p F H P S s := by
  induction h with
  | node prev sz _ hstep hP ih => exact TProofH.node prev sz ih hstep hP

/-- Soundness: an assignment satisfying `F` and every sequent of `H` satisfies every sequent
derived from them. -/
theorem TProofH.sound {F : CNF} {H : Set Seq} {P : Seq → Prop} {a : Assignment}
    (ha : cnfSat a F) (hH : ∀ T ∈ H, SeqSat p a T) {S : Seq} {s : ℕ}
    (h : TProofH p F H P S s) : SeqSat p a S := by
  induction h with
  | node prev sz _ hstep _ ih =>
    exact fstep_sound (Fact.out : p.Prime).pos ha (fun T hT => ih T hT) hstep
  | hyp hS _ => exact hH _ hS

/-- Soundness of refutations with hypotheses: no assignment satisfies `F` and all of `H`. -/
theorem TProofH.unsat {F : CNF} {H : Set Seq} {P : Seq → Prop} {s : ℕ}
    (h : TProofH p F H P ([], []) s) : ¬ ∃ a : Assignment, cnfSat a F ∧ ∀ T ∈ H, SeqSat p a T := by
  rintro ⟨a, ha, hH⟩
  obtain ⟨ψ, hψ, -⟩ := h.sound ha hH (by simp)
  simp at hψ

/-- The polynomial of a hypothesis sequent: the product of `1 - g` over the terms `g` of its
translation. -/
def hypPoly (p : ℕ) [Fact p.Prime] (S : Seq) : PP p := ∏ g ∈ trS p S, (1 - g)

/-- The axioms of the hypothesis sequents `H`. -/
def hypAx (p : ℕ) [Fact p.Prime] (H : Set Seq) : Set (PP p) := {f | ∃ S ∈ H, f = hypPoly p S}

/-- On a cube point, the hypothesis polynomial vanishes iff some term of the translation is `1`
(the terms are `0/1` valued). -/
theorem eval_hypPoly_eq_zero {S : Seq} (a : Assignment) :
    eval (boolPt (F := ZMod p) a) (hypPoly p S) = 0 ↔
      ∃ g ∈ trS p S, eval (boolPt (F := ZMod p) a) g = 1 := by
  unfold hypPoly
  rw [map_prod, Finset.prod_eq_zero_iff]
  simp only [map_sub, map_one, sub_eq_zero]
  constructor
  · rintro ⟨g, hg, e⟩; exact ⟨g, hg, e.symm⟩
  · rintro ⟨g, hg, e⟩; exact ⟨g, hg, e.symm⟩

/-- **Hypothesis leaf.**  If `hypPoly p S` is a base axiom, `S ∈ DegS p d` and its translation has
at most `k` terms, then `S` is refuted in degree `k d`. -/
theorem hyp_refA {A : Set (PP p)} {S : Seq} {d k D : ℕ} (hA : hypPoly p S ∈ A)
    (hdS : DegS p d S) (hk : (trS p S).card ≤ k) (hD : k * d ≤ D) : RefA A (trS p S) D := by
  unfold RefA
  set B : Set (PP p) := A ∪ (↑(trS p S) : Set (PP p)) with hB
  have hlen : (trS p S).toList.length = (trS p S).card := Finset.length_toList _
  have hdl : d * (trS p S).toList.length ≤ D := by
    rw [hlen]
    exact (Nat.mul_le_mul_left d hk).trans (by rw [Nat.mul_comm]; exact hD)
  have hx : ∀ x ∈ (trS p S).toList, x ∈ CD B D ∧ x.totalDegree ≤ d := by
    intro x hx
    have hx' := Finset.mem_toList.1 hx
    have hpos : 0 < (trS p S).toList.length := List.length_pos_of_mem hx
    have hdD : d ≤ D := (Nat.le_mul_of_pos_right d hpos).trans hdl
    exact ⟨ax_memA hx' ((deg_trS hdS hx').trans hdD), deg_trS hdS hx'⟩
  obtain ⟨k1, k2⟩ := one_sub_prod_list _ hx hdl
  rw [Finset.prod_map_toList] at k1 k2
  have k3 : hypPoly p S ∈ CD B D := mem_CD_of_pcd (PCD.ax (Or.inl hA) (k2.trans hdl))
  have := add_mem k1 k3
  unfold hypPoly at this
  rwa [sub_add_cancel] at this

/-- **Degree of a sequent tree with hypotheses.**  Base axioms `A` containing the clauses of `F`
and the hypothesis polynomials of `H`, every hypothesis with at most `k` translated terms. -/
theorem tproofH_refA {F : CNF} {H : Set Seq} {A : Set (PP p)} (hF : cnfAx F ⊆ A)
    (hH : hypAx p H ⊆ A) {d w k c : ℕ} (hd1 : 1 ≤ d) (hw : ∀ C ∈ F, C.card ≤ w)
    (hk : ∀ S ∈ H, (trS p S).card ≤ k) (hwc : w ≤ c) (hkc : k * d ≤ c) (hdc : 3 * d ≤ c)
    {S : Seq} {s : ℕ} (h : TProofH p F H (DegS p d) S s) :
    ∀ K, s ≤ 2 ^ K → RefA A (trS p S) (d * K + c) := by
  induction h with
  | @node S prev sz hprev hstep hP ih =>
    intro k hk
    have hszle : ∀ T ∈ prev, sz T ≤ (prev.map sz).sum := fun T hT =>
      le_sum_of_mem (List.mem_map.2 ⟨T, hT, rfl⟩)
    have hbig : ∀ T ∈ prev, RefA A (trS p T) (d * k + c) := fun T hT =>
      ih T hT k (by have := hszle T hT; omega)
    have hdT : ∀ T ∈ prev, DegS p d T := fun T hT => (hprev T hT).prop
    have hck : c ≤ d * k + c := Nat.le_add_left _ _
    cases k with
    | zero =>
      have hemp : ∀ T ∈ prev, False := fun T hT => by
        have := (hprev T hT).pos
        have := hszle T hT
        simp at hk
        omega
      exact step_refA hF hd1 hw (by omega) (D₀ := 0) (by omega) (by omega) hstep hP hdT S hbig
        (fun T hT _ => (hemp T hT).elim)
    | succ k =>
      obtain ⟨Ts, hTs⟩ := exists_pivot prev sz
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have e : d * (k + 1) + c = d * k + c + d := by ring
      have hck' : c ≤ d * k + c := Nat.le_add_left _ _
      exact step_refA hF hd1 hw (by omega) (D₀ := d * k + c) (by omega) (by omega) hstep hP hdT Ts
        hbig (fun T hT hne => ih T hT k (by have := hTs T hT hne; omega))
  | @hyp S hS hP =>
    intro K _
    exact hyp_refA (hH ⟨S, hS, rfl⟩) hP (hk S hS) (hkc.trans (Nat.le_add_left _ _))

/-- **Relative tree-like degree-size relation for the pinned sequent calculus.**  A tree-like
refutation of `F` plus the hypothesis sequents `H`, with at most `2^K` nodes, all sequents in
`DegS p d`, `F` of width at most `w`, every hypothesis with at most `k` translated terms, gives a
polynomial calculus refutation over `F_p` of the clauses of `F` together with the polynomials
`∏ (1 - g)` of the hypotheses, of degree `d K + max w (max (k d) (3 d))`. -/
theorem tree_frege_pc_degree_hyp {F : CNF} {H : Set Seq} {d w k : ℕ} (hd1 : 1 ≤ d)
    (hw : ∀ C ∈ F, C.card ≤ w) (hk : ∀ S ∈ H, (trS p S).card ≤ k) {s : ℕ}
    (h : TProofH p F H (DegS p d) ([], []) s) {K : ℕ} (hK : s ≤ 2 ^ K) :
    PCD (cnfAx (F := ZMod p) F ∪ hypAx p H) (d * K + max w (max (k * d) (3 * d))) 1 := by
  have h1 := tproofH_refA (A := cnfAx (F := ZMod p) F ∪ hypAx p H) Set.subset_union_left
    Set.subset_union_right hd1 hw hk (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    h K hK
  unfold RefA at h1
  rw [trS_empty, Finset.coe_empty, Set.union_empty] at h1
  rcases h1 with h0 | h1
  · exact absurd h0 one_ne_zero
  · exact h1

/-- The same with the ceiling of the binary logarithm of the number of nodes. -/
theorem tree_frege_pc_degree_hyp_clog {F : CNF} {H : Set Seq} {d w k : ℕ} (hd1 : 1 ≤ d)
    (hw : ∀ C ∈ F, C.card ≤ w) (hk : ∀ S ∈ H, (trS p S).card ≤ k) {s : ℕ}
    (h : TProofH p F H (DegS p d) ([], []) s) :
    PCD (cnfAx (F := ZMod p) F ∪ hypAx p H) (d * Nat.clog 2 s + max w (max (k * d) (3 * d))) 1 :=
  tree_frege_pc_degree_hyp hd1 hw hk h (Nat.le_pow_clog one_lt_two s)

/-- **Size from degree, relative version.**  If polynomial calculus of degree `D0` does not refute
the clauses of `F` together with the hypothesis polynomials of `H`, every tree-like refutation of
`F` plus `H` inside `DegS p d` has at least `2 ^ ((D0 - max w (max (k d) (3 d))) / d)` nodes. -/
theorem tree_frege_size_of_degree_hyp {F : CNF} {H : Set Seq} {d w k D0 : ℕ} (hd1 : 1 ≤ d)
    (hw : ∀ C ∈ F, C.card ≤ w) (hk : ∀ S ∈ H, (trS p S).card ≤ k)
    (hno : ¬ PCD (cnfAx (F := ZMod p) F ∪ hypAx p H) D0 1) {s : ℕ}
    (h : TProofH p F H (DegS p d) ([], []) s) :
    2 ^ ((D0 - max w (max (k * d) (3 * d))) / d) ≤ s := by
  by_contra hlt
  push Not at hlt
  have hpc := tree_frege_pc_degree_hyp hd1 hw hk h hlt.le
  generalize max w (max (k * d) (3 * d)) = c at hlt hpc
  by_cases hc : c ≤ D0
  · refine hno (pcd_mono ?_ hpc)
    have := Nat.mul_div_le (D0 - c) d
    omega
  · have e : D0 - c = 0 := by omega
    rw [e, Nat.zero_div, pow_zero] at hlt
    have := h.pos
    omega

/-- With no hypotheses the relative statement is the original one: `hypAx p ∅` is empty. -/
theorem hypAx_empty : hypAx p (∅ : Set Seq) = ∅ := by
  ext f; simp [hypAx]

/-! ## Non-vacuity: resolution trees are sequent trees -/

theorem td_litFm (s : Bool) (l : Literal) : td p s (litFm l) = 1 := by
  unfold litFm
  split_ifs
  · rw [td_var]
  · rw [td_neg, td_var]

theorem pd_litFm (l : Literal) : pd p (litFm l) = 1 := by
  unfold litFm
  split_ifs
  · rw [pd_var]
  · rw [pd_neg, pd_var]

theorem sum_pd_lits (L : List Literal) : ((L.map litFm).map (pd p)).sum = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, pd_litFm, List.length_cons]; omega

/-- A sequent of variables that represents a subclause of `C`: negated variables on the left. -/
def Rep (C : Clause) (S : Seq) : Prop :=
  (∀ φ ∈ S.1, ∃ x, φ = .var x ∧ (⟨x, false⟩ : Literal) ∈ C) ∧
    (∀ φ ∈ S.2, ∃ x, φ = .var x ∧ (⟨x, true⟩ : Literal) ∈ C)

theorem degS_cons_left {d : ℕ} {φ : Fm} {Γ Δ : List Fm} (h : td p false φ ≤ d)
    (hS : DegS p d (Γ, Δ)) : DegS p d (φ :: Γ, Δ) := by
  refine ⟨fun ψ hψ => ?_, hS.2⟩
  rcases List.mem_cons.1 hψ with rfl | hψ'
  · exact h
  · exact hS.1 ψ hψ'

theorem degS_cons_right {d : ℕ} {φ : Fm} {Γ Δ : List Fm} (h : td p true φ ≤ d)
    (hS : DegS p d (Γ, Δ)) : DegS p d (Γ, φ :: Δ) := by
  refine ⟨hS.1, fun ψ hψ => ?_⟩
  rcases List.mem_cons.1 hψ with rfl | hψ'
  · exact h
  · exact hS.2 ψ hψ'

theorem degS_rep {d : ℕ} (hd1 : 1 ≤ d) {C : Clause} {S : Seq} (h : Rep C S) : DegS p d S := by
  refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
  · obtain ⟨x, rfl, -⟩ := h.1 φ hφ; rw [td_var]; exact hd1
  · obtain ⟨x, rfl, -⟩ := h.2 φ hφ; rw [td_var]; exact hd1

/-- A resolution derivation of `C` gives a tree-like derivation, inside `DegS p d` for every `d`
that is at least the width of the clauses of `F`, of a sequent of variables representing a
subclause of `C`. -/
theorem tproof_of_derivation {F : CNF} {d : ℕ} (hd1 : 1 ≤ d) (hw : ∀ C ∈ F, C.card ≤ d)
    {C : Clause} (D : Derivation F C) :
    ∃ S : Seq, Rep C S ∧ ∃ s, TProof p F (DegS p d) S s := by
  have tv : ∀ (s : Bool) (x : ℕ), td p s (.var x) ≤ d := fun s x => by rw [td_var]; exact hd1
  induction D with
  | hyp C hC =>
    set Γ : List Fm := (C.toList.filter fun ℓ => !ℓ.pos).map fun ℓ => Fm.var ℓ.var with hΓ
    set Δ : List Fm := (C.toList.filter fun ℓ => ℓ.pos).map fun ℓ => Fm.var ℓ.var with hΔ
    set l : List Fm := C.toList.map litFm with hl
    have memΓ : ∀ ℓ ∈ C, ℓ.pos = false → Fm.var ℓ.var ∈ Γ := fun ℓ hℓ hp =>
      List.mem_map.2 ⟨ℓ, List.mem_filter.2 ⟨Finset.mem_toList.2 hℓ, by simp [hp]⟩, rfl⟩
    have memΔ : ∀ ℓ ∈ C, ℓ.pos = true → Fm.var ℓ.var ∈ Δ := fun ℓ hℓ hp =>
      List.mem_map.2 ⟨ℓ, List.mem_filter.2 ⟨Finset.mem_toList.2 hℓ, by simp [hp]⟩, rfl⟩
    have hrep : Rep C (Γ, Δ) := by
      refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
      · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hφ
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hℓ
        refine ⟨ℓ.var, rfl, ?_⟩
        have e : (⟨ℓ.var, false⟩ : Literal) = ℓ := by
          cases ℓ; simp at h2; simp [h2]
        rw [e]; exact Finset.mem_toList.1 h1
      · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hφ
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hℓ
        refine ⟨ℓ.var, rfl, ?_⟩
        have e : (⟨ℓ.var, true⟩ : Literal) = ℓ := by
          cases ℓ; simp at h2; simp [h2]
        rw [e]; exact Finset.mem_toList.1 h1
    have dV : DegS p d (Γ, Δ) := degS_rep hd1 hrep
    have tdT : td p true (.or l) ≤ d := by
      rw [td_or_true]
      refine foldr_max_le fun x hx => ?_
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hx
      obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hψ
      rw [td_litFm]; exact hd1
    have tdF : td p false (.or l) ≤ d := by
      rw [td_or_false, pd_or, hl, sum_pd_lits, Finset.length_toList]; exact hw C hC
    -- the hypothesis sequent
    have A0 : ∃ s, TProof p F (DegS p d) ([], [.or l]) s :=
      tproof_node (prev := []) (by simp) (step_hyp hC)
        ⟨by simp, fun ψ hψ => by rw [List.mem_singleton] at hψ; subst hψ; exact tdT⟩
    have A1 : ∃ s, TProof p F (DegS p d) (Γ, .or l :: Δ) s :=
      tproof_node (prev := [([], [.or l])]) (by simpa using A0)
        (step_weak (T := ([], [.or l])) (by simp) (by simp) (by simp))
        (degS_cons_right tdT dV)
    -- identity axioms
    have ax : ∀ x : ℕ, ∃ s, TProof p F (DegS p d) ([.var x], [.var x]) s := fun x =>
      tproof_node (prev := []) (by simp) (step_ax _)
        ⟨fun ψ hψ => by rw [List.mem_singleton] at hψ; subst hψ; exact tv _ _,
          fun ψ hψ => by rw [List.mem_singleton] at hψ; subst hψ; exact tv _ _⟩
    have B : ∀ φ ∈ l, ∃ s, TProof p F (DegS p d) (φ :: Γ, Δ) s := by
      intro φ hφ
      obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hφ
      have hℓC := Finset.mem_toList.1 hℓ
      by_cases hp : ℓ.pos = true
      · have e : litFm ℓ = .var ℓ.var := by unfold litFm; rw [if_pos hp]
        rw [e]
        exact tproof_node (prev := [([.var ℓ.var], [.var ℓ.var])]) (by simpa using ax ℓ.var)
          (step_weak (T := ([.var ℓ.var], [.var ℓ.var])) (by simp) (by simp)
            (by simpa using memΔ ℓ hℓC hp))
          (degS_cons_left (tv _ _) dV)
      · have hp' : ℓ.pos = false := by simpa using hp
        have e : litFm ℓ = .neg (.var ℓ.var) := by unfold litFm; rw [if_neg hp]
        rw [e]
        have W : ∃ s, TProof p F (DegS p d) (Γ, .var ℓ.var :: Δ) s :=
          tproof_node (prev := [([.var ℓ.var], [.var ℓ.var])]) (by simpa using ax ℓ.var)
            (step_weak (T := ([.var ℓ.var], [.var ℓ.var])) (by simp)
              (by simpa using memΓ ℓ hℓC hp') (by simp))
            (degS_cons_right (tv _ _) dV)
        exact tproof_node (prev := [(Γ, .var ℓ.var :: Δ)]) (by simpa using W)
          (step_negL _ _ _ (by simp))
          (degS_cons_left (by rw [td_neg]; exact tv _ _) dV)
    have A2 : ∃ s, TProof p F (DegS p d) (.or l :: Γ, Δ) s := by
      refine tproof_node (prev := l.map fun φ => (φ :: Γ, Δ)) ?_
        (step_orL l Γ Δ fun φ hφ => List.mem_map.2 ⟨φ, hφ, rfl⟩) (degS_cons_left tdF dV)
      intro T hT
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hT
      exact B φ hφ
    refine ⟨(Γ, Δ), hrep, ?_⟩
    refine tproof_node (prev := [(Γ, .or l :: Δ), (.or l :: Γ, Δ)]) ?_
      (step_cut (S := (Γ, Δ)) (.or l) (by simp) (by simp)) dV
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact A1
    · exact A2
  | @res x C D dC dD hx hnx ihC ihD =>
    obtain ⟨⟨Γ₁, Δ₁⟩, r1, e1⟩ := ihC
    obtain ⟨⟨Γ₂, Δ₂⟩, r2, e2⟩ := ihD
    set Γ : List Fm := Γ₁ ++ Γ₂.filter (fun φ => decide (φ ≠ Fm.var x)) with hΓ
    set Δ : List Fm := Δ₁.filter (fun φ => decide (φ ≠ Fm.var x)) ++ Δ₂ with hΔ
    have hrep : Rep (SATurday.ProofComplexity.resolvent C D x) (Γ, Δ) := by
      unfold SATurday.ProofComplexity.resolvent
      refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
      · rcases List.mem_append.1 hφ with h | h
        · obtain ⟨y, rfl, hy⟩ := r1.1 φ h
          exact ⟨y, rfl, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by simp, hy⟩)⟩
        · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
          obtain ⟨y, rfl, hy⟩ := r2.1 φ h1
          have hne : y ≠ x := by
            intro e; subst e; simp at h2
          exact ⟨y, rfl, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨by simp [hne], hy⟩)⟩
      · rcases List.mem_append.1 hφ with h | h
        · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
          obtain ⟨y, rfl, hy⟩ := r1.2 φ h1
          have hne : y ≠ x := by
            intro e; subst e; simp at h2
          exact ⟨y, rfl, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by simp [hne], hy⟩)⟩
        · obtain ⟨y, rfl, hy⟩ := r2.2 φ h
          exact ⟨y, rfl, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨by simp, hy⟩)⟩
    have dV : DegS p d (Γ, Δ) := degS_rep hd1 hrep
    have W1 : ∃ s, TProof p F (DegS p d) (Γ, .var x :: Δ) s := by
      refine tproof_node (prev := [(Γ₁, Δ₁)]) (by simpa using e1)
        (step_weak (T := (Γ₁, Δ₁)) (by simp) (List.subset_append_left _ _) ?_)
        (degS_cons_right (tv _ _) dV)
      intro φ hφ
      by_cases e : φ = .var x
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_filter.2 ⟨hφ, by simpa using e⟩))
    have W2 : ∃ s, TProof p F (DegS p d) (.var x :: Γ, Δ) s := by
      refine tproof_node (prev := [(Γ₂, Δ₂)]) (by simpa using e2)
        (step_weak (T := (Γ₂, Δ₂)) (by simp) ?_ (List.subset_append_right _ _))
        (degS_cons_left (tv _ _) dV)
      intro φ hφ
      by_cases e : φ = .var x
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_filter.2 ⟨hφ, by simpa using e⟩))
    refine ⟨(Γ, Δ), hrep, ?_⟩
    refine tproof_node (prev := [(Γ, .var x :: Δ), (.var x :: Γ, Δ)]) ?_
      (step_cut (S := (Γ, Δ)) (.var x) (by simp) (by simp)) dV
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact W1
    · exact W2

/-- **Non-vacuity.**  An unsatisfiable CNF has a tree-like refutation in the sequent calculus inside
`DegS p d`, for every `d ≥ 1` that is at least the clause width (existence only). -/
theorem tproof_of_unsat {F : CNF} {d : ℕ} (hd1 : 1 ≤ d) (hw : ∀ C ∈ F, C.card ≤ d)
    (h : ¬ Satisfiable F) : ∃ s, TProof p F (DegS p d) ([], []) s := by
  obtain ⟨D⟩ := resolution_complete h
  obtain ⟨⟨Γ, Δ⟩, hrep, s, hs⟩ := tproof_of_derivation (p := p) hd1 hw D
  have e1 : Γ = [] := List.eq_nil_iff_forall_not_mem.2 fun φ hφ => by
    obtain ⟨x, -, hx⟩ := hrep.1 φ hφ; simp at hx
  have e2 : Δ = [] := List.eq_nil_iff_forall_not_mem.2 fun φ hφ => by
    obtain ⟨x, -, hx⟩ := hrep.2 φ hφ; simp at hx
  subst e1; subst e2
  exact ⟨s, hs⟩

/-! ## Tseitin -/

open SATurday.ProofComplexity.TseitinPC

/-- **Tree-like sequent calculus, Tseitin, natural number form.**  For `m ≥ tseitinFloor p q`,
every charge and every `d ≥ 1`: a tree-like refutation of one-hot Tseitin mod `q` on `cubFam m` in
the pinned sequent calculus with `MOD_p` gates, all sequents in `DegS p d` (formulas of any depth),
has at least `2 ^ ((D0 - max (q+3) (3 d)) / d)` nodes. -/
theorem frege_tree_tseitin_idx (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) {m : ℕ} (hm : tseitinFloor p q ≤ m) (b : Fin (m * m * 8) → ZMod q)
    {d : ℕ} (hd1 : 1 ≤ d) {s : ℕ}
    (h : TProof p (tcnf (cubFam m) q b) (DegS p d) ([], []) s) :
    2 ^ (((((m * m * 8) - 2) / 1312 - q * (q + 3)) / (q - 1) - max (q + 3) (3 * d)) / d) ≤ s := by
  obtain ⟨hreg, -, hdeg⟩ := tseitin_bool_degree_Fp_idx p hq hpq hm
  exact tree_frege_size_of_degree hd1 (fun C hC => (tcnf_clause_props hreg hC).2) (hdeg b) h

/-- **Tree-like sequent calculus, Tseitin, indexed family, real form.**  Primes `p ∤ q`, `δ > 0`.
There is `m0` such that for all `m ≥ m0`, with `n = 8 m^2`: one-hot Tseitin mod `q` on `cubFam m`
with the explicit charge is unsatisfiable; for every `d ≥ q + 3` it has a tree-like refutation in
the pinned sequent calculus with all sequents in `DegS p d`; and for every `d` with
`1 ≤ d ≤ n^(1-δ)` every tree-like refutation with all sequents in `DegS p d`, of any formula
depth, has at least `2 ^ (n^δ / (2624 q))` nodes. -/
theorem frege_tree_main_idx (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      ¬ Satisfiable (tcnf (cubFam m) q (tseitinCharge1 (m * m * 8) q)) ∧
      ∀ d : ℕ,
        (q + 3 ≤ d → ∃ s, TProof p (tcnf (cubFam m) q (tseitinCharge1 (m * m * 8) q))
          (DegS p d) ([], []) s) ∧
        (1 ≤ d → (d : ℝ) ≤ ((m * m * 8 : ℕ) : ℝ) ^ (1 - δ) →
          ∀ s : ℕ, TProof p (tcnf (cubFam m) q (tseitinCharge1 (m * m * 8) q))
            (DegS p d) ([], []) s →
            (2 : ℝ) ^ (((m * m * 8 : ℕ) : ℝ) ^ δ / (2624 * q)) ≤ s) := by
  obtain ⟨m1, H⟩ := tree_exp_arith hq δ hδ
  refine ⟨max (tseitinFloor p q) m1, fun m hm => ?_⟩
  have hmF : tseitinFloor p q ≤ m := (le_max_left _ _).trans hm
  obtain ⟨hreg, -, -⟩ := cubFam_props (cubFam_floor_le hmF).1
  obtain ⟨-, hunsat⟩ := tseitin_idx_explicit_unsat p hq hmF
  refine ⟨hunsat, fun d => ⟨fun hd => tproof_of_unsat (by omega) ?_ hunsat, fun hd1 hd s hs =>
    H m ((le_max_right _ _).trans hm) d hd1 hd s (frege_tree_tseitin_idx p hq hpq hmF _ hd1 hs)⟩⟩
  intro C hC
  exact ((tcnf_clause_props hreg hC).2).trans hd

end

end FTree
