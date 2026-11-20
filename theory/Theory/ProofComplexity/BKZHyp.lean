import Theory.ProofComplexity.FregeTree

/-!
# Weak surjective pigeonhole hypotheses (after Buss, Kolodziejczyk, Zdanowski, Theorem 45)

Source: S. Buss, L. Kolodziejczyk, K. Zdanowski, "Collapsing modular counting in bounded arithmetic
and constant depth propositional proofs", Trans. AMS 367 (2015), Theorem 45 and Section 6.  There a
constant depth proof with `MOD_p` gates is turned into a tree-like `PCK^0_p` refutation of the
cedents of the formula together with cedents `{f(u) ≠ c}_{u < t}`: `f` is a function computed in
polynomial time (in the logarithm of the size) with oracle access to the variables, `c` is an
element below `t^2` given by `2 log t` new variables for its bits, and the cedents say that `c` is
not in the range of `f` on `[0, t)` (the surjective weak pigeonhole principle for `f`).

This file defines the family for functions computed by *query trees* (`QT`): a binary tree whose
internal nodes query a formula and whose leaves carry the output value.

* Queries that are variables: decision trees, the level `PV_1(α)` of the paper (no parity queries,
  Theorem 46 (b)).
* Queries that are `MOD_p` gates of small conjunctions: the level `PV_1^{⊕_p P}(α)`.
* NOT covered: the level `PV_2^{⊕_p P}` of Theorem 45 itself (an `NP` type oracle on top).  There a
  cedent contains one formula for every possible witness of a negatively answered oracle query, so
  the number of terms `k` is quasipolynomial and the bound `d K + max w (k d) (3 d)` of
  `FTree.tree_frege_pc_degree_hyp` is void.  The paper makes the same point: Theorem 45 is stated
  for tree-like `PCK^0_p` and not for polynomial calculus because the negated principle is not a
  low degree polynomial system.

For a tree `T` and `B` bit variables `cv 0, ..., cv (B-1)` the hypothesis sequents are, for every
root to leaf path with label `m`:  queries answered "true" and the bit variables that are `1` in `m`
on the left, queries answered "false" and the bit variables that are `0` in `m` on the right
(`pathSeq`).  The sequent says: the path is not followed, or `c ≠ m` (on the first `B` bits).

Proved here:

* `eval_hypPoly_iff_seqSat`: on the cube, `FTree.hypPoly p S` vanishes iff the sequent holds
  (general; uses `tr_complete`).
* `treeHyp_sat`: an assignment satisfies all sequents of `T` iff `c ≠ T(a)` on the first `B` bits.
* `famHyp_conservative` (non vacuity): if `t < 2^B`, the bit variables are distinct and do not
  occur in the queries, then every assignment can be changed on the bit variables only so that all
  hypothesis sequents hold.  Hence `F` plus the hypotheses is satisfiable iff `F` is, for `F` not
  mentioning the bit variables (`famHyp_sat_iff`), and for satisfiable `F` no polynomial calculus
  refutation of `cnfAx F ∪ hypAx p H` exists in any degree (`famHyp_not_pcd_of_sat`).
* `famHyp_degS`, `famHyp_card`: the sequents lie in `DegS p d` if every query has `pd ≤ d`, and
  have at most `σ h + B` translated terms if every query has size at most `σ` and the trees have
  height at most `h`.
* `tree_size_of_degLB`: the conditional tree-like size bound from a degree lower bound.
* `SwphpTseitinDegLB`, `tseitin_tree_size_of_degLB`: the degree statement for one-hot Tseitin with
  decision tree hypotheses at the parameters of the paper (`t^2 ≤ 2^B`, height and `B`
  polylogarithmic), and its consequence.  The statement itself is pinned (not proved) in
  `BKZHypFrontier.lean`.

Known mathematics; the definitions follow the paper, no novelty is claimed.

LOG: R4 bkz-hyp session, weak pigeonhole hypothesis family
-/

open SATurday.ProofComplexity SATurday.ProofComplexity.PCL MvPolynomial PIC FDeg PICT FTree

namespace BKZ

set_option linter.unusedSectionVars false

noncomputable section
open Classical Pang

variable {p : ℕ} [Fact p.Prime]

/-! ## The translation of a sequent is exact on the cube -/

theorem eval_var (a : Assignment) (i : ℕ) : Fm.eval p a (.var i) = a i := by rw [Fm.eval]

theorem eval_neg' (a : Assignment) (φ : Fm) : Fm.eval p a (.neg φ) = !(Fm.eval p a φ) := by
  rw [Fm.eval]

/-- If the formula has truth value `s`, some term of `trL p s φ` is `1` at the cube point. -/
theorem tr_complete (a : Assignment) : ∀ (φ : Fm) (s : Bool), φ.eval p a = s →
    ∃ g ∈ trL p s φ, eval (boolPt (F := ZMod p) a) g = 1 := by
  refine Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i s h
    refine ⟨sg s (X i), by rw [trL_var]; exact List.mem_singleton_self _, ?_⟩
    have e := eval_sg_val (p := p) a s (.var i)
    rw [val_var, if_pos h] at e
    exact e
  · intro φ ih s h
    have h' : φ.eval p a = !s := by
      rw [eval_neg'] at h
      rw [← h]; simp
    obtain ⟨g, hg, e⟩ := ih (!s) h'
    exact ⟨g, by rw [trL_neg]; exact hg, e⟩
  · intro l ih s h
    cases s
    · have hn : ¬ ∀ ψ ∈ l, ψ.eval p a = true := fun hc => by
        rw [Fm.eval_and.2 hc] at h; exact absurd h (by simp)
      push Not at hn
      obtain ⟨ψ, hψ, hne⟩ := hn
      obtain ⟨g, hg, e⟩ := ih ψ hψ false (by simpa using hne)
      exact ⟨g, (mem_trL_and_false l g).2 ⟨ψ, hψ, hg⟩, e⟩
    · refine ⟨val p (.and l), by rw [trL_and_true]; exact List.mem_singleton_self _, ?_⟩
      have e := eval_sg_val (p := p) a true (.and l)
      rw [if_pos h] at e
      have e2 : sg true (val p (.and l)) = val p (.and l) := by simp [sg]
      rw [e2] at e
      exact e
  · intro l ih s h
    cases s
    · refine ⟨1 - val p (.or l), by rw [trL_or_false]; exact List.mem_singleton_self _, ?_⟩
      have e := eval_sg_val (p := p) a false (.or l)
      rw [if_pos h] at e
      have e2 : sg false (val p (.or l)) = 1 - val p (.or l) := by simp [sg]
      rw [e2] at e
      exact e
    · obtain ⟨ψ, hψ, ht⟩ := Fm.eval_or.1 h
      obtain ⟨g, hg, e⟩ := ih ψ hψ true ht
      exact ⟨g, (mem_trL_or_true l g).2 ⟨ψ, hψ, hg⟩, e⟩
  · intro r l _ s h
    refine ⟨sg s (val p (.mod r l)), by rw [trL_mod]; exact List.mem_singleton_self _, ?_⟩
    rw [eval_sg_val, if_pos h]

/-- A term of `trL p s φ` that is `1` at the cube point forces the truth value `s`. -/
theorem term_one_imp {φ : Fm} {s : Bool} {g : PP p} (hg : g ∈ trL p s φ) (a : Assignment)
    (e : eval (boolPt (F := ZMod p) a) g = 1) : φ.eval p a = s := by
  have h := tr_imp hg a
  rw [e, one_mul, eval_sg_val] at h
  by_contra hc
  rw [if_neg hc, sub_zero] at h
  exact one_ne_zero h

/-- On the cube the hypothesis polynomial of a sequent vanishes iff the sequent holds. -/
theorem eval_hypPoly_iff_seqSat (a : Assignment) (S : Seq) :
    eval (boolPt (F := ZMod p) a) (hypPoly p S) = 0 ↔ SeqSat p a S := by
  rw [eval_hypPoly_eq_zero]
  constructor
  · rintro ⟨g, hg, e⟩ hleft
    rcases mem_trS.1 hg with ⟨φ, hφ, hgφ⟩ | ⟨φ, hφ, hgφ⟩
    · have := term_one_imp hgφ a e
      rw [hleft φ hφ] at this
      exact absurd this (by simp)
    · exact ⟨φ, hφ, term_one_imp hgφ a e⟩
  · intro h
    by_cases hleft : ∀ φ ∈ S.1, φ.eval p a = true
    · obtain ⟨ψ, hψ, ht⟩ := h hleft
      obtain ⟨g, hg, e⟩ := tr_complete (p := p) a ψ true ht
      exact ⟨g, mem_trS.2 (Or.inr ⟨ψ, hψ, hg⟩), e⟩
    · push Not at hleft
      obtain ⟨φ, hφ, hne⟩ := hleft
      obtain ⟨g, hg, e⟩ := tr_complete (p := p) a φ false (by simpa using hne)
      exact ⟨g, mem_trS.2 (Or.inl ⟨φ, hφ, hg⟩), e⟩

/-- If an assignment satisfies `F` and every hypothesis sequent, polynomial calculus does not
refute `cnfAx F ∪ hypAx p H` in any degree. -/
theorem not_pcd_of_sat {F : CNF} {H : Set Seq} {a : Assignment} (ha : cnfSat a F)
    (hH : ∀ S ∈ H, SeqSat p a S) (D : ℕ) :
    ¬ PCD (cnfAx (F := ZMod p) F ∪ hypAx p H) D 1 := by
  refine pcd_sound (boolPt_bool a) ?_
  rintro f (⟨C, hC, rfl⟩ | ⟨S, hS, rfl⟩)
  · exact eval_clausePoly (ha C hC)
  · exact (eval_hypPoly_iff_seqSat a S).2 (hH S hS)

/-- The truth value of a formula depends only on its variables. -/
theorem eval_congr {a a' : Assignment} : ∀ φ : Fm, (∀ i ∈ fv φ, a i = a' i) →
    φ.eval p a = φ.eval p a' := by
  refine Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i h
    rw [eval_var, eval_var]
    exact h i (by rw [fv_var]; exact Finset.mem_singleton_self i)
  · intro φ ih h
    rw [eval_neg', eval_neg', ih (by rwa [fv_neg] at h)]
  · intro l ih h
    rw [Bool.eq_iff_iff, Fm.eval_and, Fm.eval_and]
    have key : ∀ ψ ∈ l, ψ.eval p a = ψ.eval p a' := fun ψ hψ =>
      ih ψ hψ fun i hi => h i ((mem_fv_and l i).2 ⟨ψ, hψ, hi⟩)
    constructor
    · intro h1 ψ hψ; rw [← key ψ hψ]; exact h1 ψ hψ
    · intro h1 ψ hψ; rw [key ψ hψ]; exact h1 ψ hψ
  · intro l ih h
    rw [Bool.eq_iff_iff, Fm.eval_or, Fm.eval_or]
    have key : ∀ ψ ∈ l, ψ.eval p a = ψ.eval p a' := fun ψ hψ =>
      ih ψ hψ fun i hi => h i ((mem_fv_or l i).2 ⟨ψ, hψ, hi⟩)
    constructor
    · rintro ⟨ψ, hψ, h1⟩; exact ⟨ψ, hψ, by rw [← key ψ hψ]; exact h1⟩
    · rintro ⟨ψ, hψ, h1⟩; exact ⟨ψ, hψ, by rw [key ψ hψ]; exact h1⟩
  · intro r l ih h
    have key : ∀ ψ ∈ l, ψ.eval p a = ψ.eval p a' := fun ψ hψ =>
      ih ψ hψ fun i hi => h i ((mem_fv_mod r l i).2 ⟨ψ, hψ, hi⟩)
    have hc : Fm.cnt p a l = Fm.cnt p a' l := by
      unfold Fm.cnt
      rw [List.map_congr_left key]
    rw [Bool.eq_iff_iff, Fm.eval_mod, Fm.eval_mod, hc]

/-! ## Query trees -/

/-- A query tree: leaves carry an output value, an internal node queries a formula and continues
in `t0` if it is false and in `t1` if it is true. -/
inductive QT where
  | leaf (m : ℕ)
  | node (φ : Fm) (t0 t1 : QT)

namespace QT

/-- The output of the tree under an assignment. -/
def eval (p : ℕ) (a : Assignment) : QT → ℕ
  | leaf m => m
  | node φ t0 t1 => if φ.eval p a = true then eval p a t1 else eval p a t0

/-- Largest number of queries on a path. -/
def height : QT → ℕ
  | leaf _ => 0
  | node _ t0 t1 => max (height t0) (height t1) + 1

/-- All queries of the tree. -/
def queries : QT → List Fm
  | leaf _ => []
  | node φ t0 t1 => φ :: (queries t0 ++ queries t1)

/-- Root to leaf paths: (queries answered true, queries answered false), and the leaf label. -/
def paths : QT → List (Seq × ℕ)
  | leaf m => [(([], []), m)]
  | node φ t0 t1 =>
      (paths t0).map (fun x => ((x.1.1, φ :: x.1.2), x.2)) ++
        (paths t1).map (fun x => ((φ :: x.1.1, x.1.2), x.2))

/-- A decision tree: every query is a variable. -/
def IsDT (T : QT) : Prop := ∀ φ ∈ T.queries, ∃ i, φ = Fm.var i

end QT

/-- Queries on a path are queries of the tree, and there are at most `height` of them. -/
theorem paths_props : ∀ (T : QT), ∀ x ∈ T.paths,
    (∀ φ ∈ x.1.1 ++ x.1.2, φ ∈ T.queries) ∧ x.1.1.length + x.1.2.length ≤ T.height := by
  intro T
  induction T with
  | leaf m =>
    intro x hx
    simp only [QT.paths, List.mem_singleton] at hx
    subst hx
    simp [QT.height]
  | node φ t0 t1 ih0 ih1 =>
    intro x hx
    simp only [QT.paths, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨h1, h2⟩ := ih0 y hy
      refine ⟨fun ψ hψ => ?_, ?_⟩
      · simp only [QT.queries, List.mem_cons, List.mem_append] at hψ ⊢
        rcases hψ with hψ | hψ | hψ
        · exact Or.inr (Or.inl (h1 ψ (List.mem_append_left _ hψ)))
        · exact Or.inl hψ
        · exact Or.inr (Or.inl (h1 ψ (List.mem_append_right _ hψ)))
      · simp only [QT.height, List.length_cons]
        have := le_max_left t0.height t1.height
        omega
    · obtain ⟨h1, h2⟩ := ih1 y hy
      refine ⟨fun ψ hψ => ?_, ?_⟩
      · simp only [QT.queries, List.mem_cons, List.mem_append] at hψ ⊢
        rcases hψ with (hψ | hψ) | hψ
        · exact Or.inl hψ
        · exact Or.inr (Or.inr (h1 ψ (List.mem_append_left _ hψ)))
        · exact Or.inr (Or.inr (h1 ψ (List.mem_append_right _ hψ)))
      · simp only [QT.height, List.length_cons]
        have := le_max_right t0.height t1.height
        omega

/-- The path followed by an assignment. -/
theorem paths_followed (a : Assignment) : ∀ T : QT, ∃ x ∈ T.paths,
    (∀ φ ∈ x.1.1, φ.eval p a = true) ∧ (∀ φ ∈ x.1.2, φ.eval p a = false) ∧
      x.2 = T.eval p a := by
  intro T
  induction T with
  | leaf m => exact ⟨(([], []), m), by simp [QT.paths], by simp, by simp, by simp [QT.eval]⟩
  | node φ t0 t1 ih0 ih1 =>
    by_cases hφ : φ.eval p a = true
    · obtain ⟨y, hy, h1, h2, h3⟩ := ih1
      refine ⟨((φ :: y.1.1, y.1.2), y.2), ?_, ?_, h2, ?_⟩
      · simp only [QT.paths, List.mem_append, List.mem_map]
        exact Or.inr ⟨y, hy, rfl⟩
      · intro ψ hψ
        rcases List.mem_cons.1 hψ with rfl | hψ
        · exact hφ
        · exact h1 ψ hψ
      · simp only [QT.eval, if_pos hφ]; exact h3
    · obtain ⟨y, hy, h1, h2, h3⟩ := ih0
      refine ⟨((y.1.1, φ :: y.1.2), y.2), ?_, h1, ?_, ?_⟩
      · simp only [QT.paths, List.mem_append, List.mem_map]
        exact Or.inl ⟨y, hy, rfl⟩
      · intro ψ hψ
        rcases List.mem_cons.1 hψ with rfl | hψ
        · simpa using hφ
        · exact h2 ψ hψ
      · simp only [QT.eval, if_neg hφ]; exact h3

/-- A path all of whose answers agree with the assignment carries the output of the tree. -/
theorem paths_unique (a : Assignment) : ∀ T : QT, ∀ x ∈ T.paths,
    (∀ φ ∈ x.1.1, φ.eval p a = true) → (∀ φ ∈ x.1.2, φ.eval p a = false) →
      x.2 = T.eval p a := by
  intro T
  induction T with
  | leaf m =>
    intro x hx _ _
    simp only [QT.paths, List.mem_singleton] at hx
    subst hx
    simp [QT.eval]
  | node φ t0 t1 ih0 ih1 =>
    intro x hx h1 h2
    simp only [QT.paths, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have hφ : φ.eval p a = false := h2 φ (List.mem_cons_self ..)
      have hφ' : ¬ φ.eval p a = true := by rw [hφ]; simp
      simp only [QT.eval, if_neg hφ']
      exact ih0 y hy h1 fun ψ hψ => h2 ψ (List.mem_cons_of_mem _ hψ)
    · have hφ : φ.eval p a = true := h1 φ (List.mem_cons_self ..)
      simp only [QT.eval, if_pos hφ]
      exact ih1 y hy (fun ψ hψ => h1 ψ (List.mem_cons_of_mem _ hψ)) h2

/-- The output of a tree depends only on the truth values of its queries. -/
theorem qt_eval_congr {a a' : Assignment} : ∀ T : QT,
    (∀ φ ∈ T.queries, φ.eval p a = φ.eval p a') → T.eval p a = T.eval p a' := by
  intro T
  induction T with
  | leaf m => intro _; rfl
  | node φ t0 t1 ih0 ih1 =>
    intro h
    have hφ := h φ (by simp [QT.queries])
    simp only [QT.eval, hφ]
    rw [ih0 fun ψ hψ => h ψ (by simp [QT.queries, hψ]),
      ih1 fun ψ hψ => h ψ (by simp [QT.queries, hψ])]

/-! ## The hypothesis sequents -/

/-- Bit variables of `c` that are `1` in `m` (they go to the left of the sequent). -/
def cL (cv : ℕ → ℕ) (B m : ℕ) : List Fm :=
  ((List.range B).filter fun j => m.testBit j).map fun j => Fm.var (cv j)

/-- Bit variables of `c` that are `0` in `m` (they go to the right of the sequent). -/
def cR (cv : ℕ → ℕ) (B m : ℕ) : List Fm :=
  ((List.range B).filter fun j => !m.testBit j).map fun j => Fm.var (cv j)

/-- The sequent of a path with label `m`: "the path is not followed or `c ≠ m`". -/
def pathSeq (cv : ℕ → ℕ) (B : ℕ) (x : Seq × ℕ) : Seq :=
  (x.1.1 ++ cL cv B x.2, x.1.2 ++ cR cv B x.2)

/-- The cedents `f(u) ≠ c` for one tree. -/
def treeHyp (cv : ℕ → ℕ) (B : ℕ) (T : QT) : List Seq := T.paths.map (pathSeq cv B)

/-- The cedents `{f(u) ≠ c}_{u < t}` for the family `T 0, ..., T (t-1)`. -/
def famHyp (cv : ℕ → ℕ) (B t : ℕ) (T : ℕ → QT) : Set Seq :=
  {S | ∃ u < t, S ∈ treeHyp cv B (T u)}

/-- The first `B` bits of `c` under the assignment `a` are those of `m`. -/
def CEq (cv : ℕ → ℕ) (B : ℕ) (a : Assignment) (m : ℕ) : Prop := ∀ j < B, a (cv j) = m.testBit j

theorem mem_cL {cv : ℕ → ℕ} {B m : ℕ} {φ : Fm} :
    φ ∈ cL cv B m ↔ ∃ j < B, m.testBit j = true ∧ φ = Fm.var (cv j) := by
  unfold cL
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hb⟩, rfl⟩; exact ⟨j, hj, hb, rfl⟩
  · rintro ⟨j, hj, hb, rfl⟩; exact ⟨j, ⟨hj, hb⟩, rfl⟩

theorem mem_cR {cv : ℕ → ℕ} {B m : ℕ} {φ : Fm} :
    φ ∈ cR cv B m ↔ ∃ j < B, m.testBit j = false ∧ φ = Fm.var (cv j) := by
  unfold cR
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hb⟩, rfl⟩; exact ⟨j, hj, by simpa using hb, rfl⟩
  · rintro ⟨j, hj, hb, rfl⟩; exact ⟨j, ⟨hj, by simpa using hb⟩, rfl⟩

/-- **Meaning of the cedents.**  An assignment satisfies all sequents of the tree `T` iff the value
of `c` (first `B` bits) differs from the output of `T`. -/
theorem treeHyp_sat (cv : ℕ → ℕ) (B : ℕ) (T : QT) (a : Assignment) :
    (∀ S ∈ treeHyp cv B T, SeqSat p a S) ↔ ¬ CEq cv B a (T.eval p a) := by
  constructor
  · intro h hc
    obtain ⟨x, hx, h1, h2, h3⟩ := paths_followed (p := p) a T
    have hs := h (pathSeq cv B x) (List.mem_map.2 ⟨x, hx, rfl⟩)
    have hleft : ∀ φ ∈ (pathSeq cv B x).1, φ.eval p a = true := by
      intro φ hφ
      rcases List.mem_append.1 hφ with hφ | hφ
      · exact h1 φ hφ
      · obtain ⟨j, hj, hb, rfl⟩ := mem_cL.1 hφ
        rw [eval_var, hc j hj, ← h3]; exact hb
    obtain ⟨ψ, hψ, ht⟩ := hs hleft
    rcases List.mem_append.1 hψ with hψ | hψ
    · rw [h2 ψ hψ] at ht; exact absurd ht (by simp)
    · obtain ⟨j, hj, hb, rfl⟩ := mem_cR.1 hψ
      rw [eval_var, hc j hj, ← h3, hb] at ht
      exact absurd ht (by simp)
  · intro hne S hS
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hS
    intro hleft
    by_cases hΔ : ∃ ψ ∈ x.1.2, ψ.eval p a = true
    · obtain ⟨ψ, hψ, ht⟩ := hΔ
      exact ⟨ψ, List.mem_append_left _ hψ, ht⟩
    · push Not at hΔ
      have h3 : x.2 = T.eval p a :=
        paths_unique a T x hx (fun φ hφ => hleft φ (List.mem_append_left _ hφ))
          (fun ψ hψ => by simpa using hΔ ψ hψ)
      unfold CEq at hne
      push Not at hne
      obtain ⟨j, hj, hjne⟩ := hne
      rw [← h3] at hjne
      cases hb : x.2.testBit j
      · rw [hb] at hjne
        refine ⟨Fm.var (cv j), List.mem_append_right _ (mem_cR.2 ⟨j, hj, hb, rfl⟩), ?_⟩
        rw [eval_var]; simpa using hjne
      · rw [hb] at hjne
        have := hleft (Fm.var (cv j)) (List.mem_append_right _ (mem_cL.2 ⟨j, hj, hb, rfl⟩))
        rw [eval_var] at this
        exact absurd this hjne

/-- **Non vacuity (conservativity over the bit variables).**  If `t < 2^B`, the bit variables are
pairwise distinct and occur in no query, every assignment can be changed on the bit variables only
so that every hypothesis sequent holds: some `B` bit value is not an output of the `t` trees. -/
theorem famHyp_conservative {cv : ℕ → ℕ} {B t : ℕ} {T : ℕ → QT}
    (hinj : ∀ j < B, ∀ j' < B, cv j = cv j' → j = j')
    (hfresh : ∀ u < t, ∀ φ ∈ (T u).queries, ∀ j < B, cv j ∉ fv φ) (ht : t < 2 ^ B)
    (a : Assignment) :
    ∃ a' : Assignment, (∀ i, (∀ j < B, cv j ≠ i) → a' i = a i) ∧
      ∀ S ∈ famHyp cv B t T, SeqSat p a' S := by
  -- a value outside the range
  obtain ⟨m, hm, hmI⟩ : ∃ m ∈ Finset.range (2 ^ B),
      m ∉ (Finset.range t).image fun u => (T u).eval p a % 2 ^ B := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    calc ((Finset.range t).image fun u => (T u).eval p a % 2 ^ B).card
        ≤ (Finset.range t).card := Finset.card_image_le
      _ = t := Finset.card_range t
      _ < 2 ^ B := ht
      _ = (Finset.range (2 ^ B)).card := (Finset.card_range _).symm
  rw [Finset.mem_range] at hm
  let a' : Assignment := fun i =>
    if h : ∃ j, j < B ∧ cv j = i then m.testBit (Classical.choose h) else a i
  have hoff : ∀ i, (∀ j < B, cv j ≠ i) → a' i = a i := by
    intro i hi
    have : ¬ ∃ j, j < B ∧ cv j = i := by rintro ⟨j, hj, e⟩; exact hi j hj e
    simp only [a', dif_neg this]
  have hceq : CEq cv B a' m := by
    intro j hj
    have hex : ∃ j', j' < B ∧ cv j' = cv j := ⟨j, hj, rfl⟩
    simp only [a', dif_pos hex]
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    rw [hinj _ h1 _ hj h2]
  refine ⟨a', hoff, ?_⟩
  rintro S ⟨u, hu, hS⟩
  have hev : (T u).eval p a' = (T u).eval p a := by
    refine qt_eval_congr (T u) fun φ hφ => eval_congr φ fun i hi => hoff i fun j hj e => ?_
    exact hfresh u hu φ hφ j hj (e ▸ hi)
  refine (treeHyp_sat cv B (T u) a').2 (fun hc => hmI ?_) S hS
  rw [Finset.mem_image]
  refine ⟨u, Finset.mem_range.2 hu, ?_⟩
  rw [← hev]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < B
  · rw [← hc i hi, hceq i hi]; simp [hi]
  · have : m.testBit i = false :=
      Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this]; simp [hi]

/-- Satisfaction of a CNF depends only on its variables. -/
theorem cnfSat_congr {F : CNF} {a a' : Assignment} (h : ∀ i ∈ cnfVars F, a' i = a i)
    (ha : cnfSat a F) : cnfSat a' F := by
  intro C hC
  obtain ⟨l, hl, hs⟩ := ha C hC
  refine ⟨l, hl, ?_⟩
  unfold litSat at hs ⊢
  rw [h l.var (mem_cnfVars.2 ⟨C, hC, l, hl, rfl⟩)]
  exact hs

/-- **Non vacuity for a formula.**  For `F` not mentioning the bit variables, `F` together with
the hypothesis family is satisfiable iff `F` is. -/
theorem famHyp_sat_iff {F : CNF} {cv : ℕ → ℕ} {B t : ℕ} {T : ℕ → QT}
    (hinj : ∀ j < B, ∀ j' < B, cv j = cv j' → j = j')
    (hfresh : ∀ u < t, ∀ φ ∈ (T u).queries, ∀ j < B, cv j ∉ fv φ) (ht : t < 2 ^ B)
    (hF : ∀ j < B, cv j ∉ cnfVars F) :
    (∃ a : Assignment, cnfSat a F ∧ ∀ S ∈ famHyp cv B t T, SeqSat p a S) ↔ Satisfiable F := by
  constructor
  · rintro ⟨a, ha, -⟩; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨a', hoff, hH⟩ := famHyp_conservative (p := p) hinj hfresh ht a
    refine ⟨a', cnfSat_congr (fun i hi => hoff i fun j hj e => hF j hj (e ▸ hi)) ha, hH⟩

/-- For satisfiable `F` not mentioning the bit variables, the hypothesis polynomials do not make
the system refutable, in any degree.  In particular (`F = ∅`) the hypothesis polynomials alone have
a common zero on the cube. -/
theorem famHyp_not_pcd_of_sat {F : CNF} {cv : ℕ → ℕ} {B t : ℕ} {T : ℕ → QT}
    (hinj : ∀ j < B, ∀ j' < B, cv j = cv j' → j = j')
    (hfresh : ∀ u < t, ∀ φ ∈ (T u).queries, ∀ j < B, cv j ∉ fv φ) (ht : t < 2 ^ B)
    (hF : ∀ j < B, cv j ∉ cnfVars F) (hsat : Satisfiable F) (D : ℕ) :
    ¬ PCD (cnfAx (F := ZMod p) F ∪ hypAx p (famHyp cv B t T)) D 1 := by
  obtain ⟨a, ha, hH⟩ := (famHyp_sat_iff (p := p) hinj hfresh ht hF).2 hsat
  exact not_pcd_of_sat ha hH D

/-! ## Fragment and number of terms -/

/-- The cedents lie in `DegS p d` when every query has syntactic degree at most `d`. -/
theorem treeHyp_degS {cv : ℕ → ℕ} {B d : ℕ} (hd1 : 1 ≤ d) {T : QT}
    (hq : ∀ φ ∈ T.queries, pd p φ ≤ d) : ∀ S ∈ treeHyp cv B T, DegS p d S := by
  intro S hS
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hS
  obtain ⟨hmem, -⟩ := paths_props T x hx
  refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rcases List.mem_append.1 hφ with hφ | hφ
    · exact (td_le_pd φ false).trans (hq φ (hmem φ (List.mem_append_left _ hφ)))
    · obtain ⟨j, -, -, rfl⟩ := mem_cL.1 hφ
      rw [td_var]; exact hd1
  · rcases List.mem_append.1 hφ with hφ | hφ
    · exact (td_le_pd φ true).trans (hq φ (hmem φ (List.mem_append_right _ hφ)))
    · obtain ⟨j, -, -, rfl⟩ := mem_cR.1 hφ
      rw [td_var]; exact hd1

theorem length_flatMap_trL (s : Bool) : ∀ l : List Fm,
    (l.flatMap (trL p s)).length ≤ (l.map Fm.size).sum
  | [] => by simp
  | φ :: l => by
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (length_trL φ s) (length_flatMap_trL s l)

/-- The translation of a sequent has at most as many terms as the total size of its formulas. -/
theorem card_trS_le (S : Seq) : (trS p S).card ≤ (S.1.map Fm.size).sum + (S.2.map Fm.size).sum := by
  unfold trS
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_append]
  exact Nat.add_le_add (length_flatMap_trL false S.1) (length_flatMap_trL true S.2)

theorem sum_size_le {σ : ℕ} : ∀ l : List Fm, (∀ φ ∈ l, φ.size ≤ σ) →
    (l.map Fm.size).sum ≤ σ * l.length
  | [], _ => by simp
  | φ :: l, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h φ (List.mem_cons_self ..)
    have h2 := sum_size_le l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
    rw [Nat.mul_succ]; omega

theorem sum_size_vars (cv : ℕ → ℕ) : ∀ l : List ℕ,
    ((l.map fun j => Fm.var (cv j)).map Fm.size).sum = l.length
  | [] => by simp
  | j :: l => by
    rw [List.map_cons, List.map_cons, List.sum_cons, sum_size_vars cv l, List.length_cons, Fm.size]
    omega

theorem filter_split_len (f : ℕ → Bool) : ∀ l : List ℕ,
    (l.filter f).length + (l.filter fun j => !f j).length = l.length
  | [] => rfl
  | x :: l => by
    have := filter_split_len f l
    cases h : f x <;> simp [h] <;> omega

/-- A cedent of a tree of height at most `h` with queries of size at most `σ` has at most
`σ h + B` translated terms. -/
theorem treeHyp_card {cv : ℕ → ℕ} {B σ h : ℕ} {T : QT} (hσ : ∀ φ ∈ T.queries, φ.size ≤ σ)
    (hh : T.height ≤ h) : ∀ S ∈ treeHyp cv B T, (trS p S).card ≤ σ * h + B := by
  intro S hS
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hS
  obtain ⟨hmem, hlen⟩ := paths_props T x hx
  refine (card_trS_le _).trans ?_
  unfold pathSeq
  simp only [List.map_append, List.sum_append]
  have e1 : ((cL cv B x.2).map Fm.size).sum =
      ((List.range B).filter fun j => x.2.testBit j).length := sum_size_vars cv _
  have e2 : ((cR cv B x.2).map Fm.size).sum =
      ((List.range B).filter fun j => !x.2.testBit j).length := sum_size_vars cv _
  have e3 := filter_split_len (fun j => x.2.testBit j) (List.range B)
  rw [List.length_range] at e3
  have s1 := sum_size_le (σ := σ) x.1.1 fun φ hφ => hσ φ (hmem φ (List.mem_append_left _ hφ))
  have s2 := sum_size_le (σ := σ) x.1.2 fun φ hφ => hσ φ (hmem φ (List.mem_append_right _ hφ))
  have s3 : σ * x.1.1.length + σ * x.1.2.length ≤ σ * h := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (hlen.trans hh)
  omega

theorem famHyp_degS {cv : ℕ → ℕ} {B t d : ℕ} {T : ℕ → QT} (hd1 : 1 ≤ d)
    (hq : ∀ u < t, ∀ φ ∈ (T u).queries, pd p φ ≤ d) : ∀ S ∈ famHyp cv B t T, DegS p d S := by
  rintro S ⟨u, hu, hS⟩
  exact treeHyp_degS hd1 (hq u hu) S hS

theorem famHyp_card {cv : ℕ → ℕ} {B t σ h : ℕ} {T : ℕ → QT}
    (hσ : ∀ u < t, ∀ φ ∈ (T u).queries, φ.size ≤ σ) (hh : ∀ u < t, (T u).height ≤ h) :
    ∀ S ∈ famHyp cv B t T, (trS p S).card ≤ σ * h + B := by
  rintro S ⟨u, hu, hS⟩
  exact treeHyp_card (hσ u hu) (hh u hu) S hS

/-- Queries of a decision tree have size `1` and syntactic degree `1`. -/
theorem isDT_props {T : QT} (hT : T.IsDT) : ∀ φ ∈ T.queries, pd p φ ≤ 1 ∧ φ.size ≤ 1 := by
  intro φ hφ
  obtain ⟨i, rfl⟩ := hT φ hφ
  rw [pd_var, Fm.size]
  exact ⟨le_rfl, le_rfl⟩

/-! ## Size from degree -/

/-- **Conditional tree-like size bound.**  If polynomial calculus of degree `D0` does not refute
the clauses of `F` together with the polynomials of the cedents `{f(u) ≠ c}_{u < t}`, every
tree-like refutation of `F` from these cedents inside `DegS p d` has at least
`2 ^ ((D0 - max w ((σ h + B) d) (3 d)) / d)` nodes. -/
theorem tree_size_of_degLB {F : CNF} {cv : ℕ → ℕ} {B t : ℕ} {T : ℕ → QT} {d w σ h D0 : ℕ}
    (hd1 : 1 ≤ d) (hw : ∀ C ∈ F, C.card ≤ w)
    (hσ : ∀ u < t, ∀ φ ∈ (T u).queries, φ.size ≤ σ) (hh : ∀ u < t, (T u).height ≤ h)
    (hno : ¬ PCD (cnfAx (F := ZMod p) F ∪ hypAx p (famHyp cv B t T)) D0 1) {s : ℕ}
    (hs : TProofH p F (famHyp cv B t T) (DegS p d) ([], []) s) :
    2 ^ ((D0 - max w (max ((σ * h + B) * d) (3 * d))) / d) ≤ s :=
  tree_frege_size_of_degree_hyp hd1 hw (famHyp_card hσ hh) hno hs

/-! ## Tseitin with decision tree hypotheses -/

open SATurday.ProofComplexity.TseitinPC

/-- The degree statement (pinned, not proved, in `BKZHypFrontier.lean`).  For every exponent `e`
there are `ε > 0` and `m0` such that for `m ≥ m0`, `n = 8 m^2`, every charge, every family of `t`
decision trees of height at most `h` with `t < 2^B`, `t^2 ≤ 2^B` (the paper's `c < t^2`),
`h, B ≤ (log2 n)^e`, and bit variables that are distinct, are not variables of the Tseitin formula
and are not queried: polynomial calculus over `F_p` of degree `⌈n^ε⌉` does not refute the one-hot
Tseitin formula mod `q` on `cubFam m` together with the polynomials of the cedents
`{f(u) ≠ c}_{u < t}`. -/
def SwphpTseitinDegLB (p : ℕ) [Fact p.Prime] (q : ℕ) [NeZero q] : Prop :=
  ∀ e : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
    ∀ (b : Fin (m * m * 8) → ZMod q) (cv : ℕ → ℕ) (B t h : ℕ) (T : ℕ → QT),
      (∀ j < B, ∀ j' < B, cv j = cv j' → j = j') →
      (∀ j < B, cv j ∉ tVars (cubFam m) q) →
      (∀ u < t, (T u).IsDT) →
      (∀ u < t, ∀ φ ∈ (T u).queries, ∀ j < B, cv j ∉ fv φ) →
      (∀ u < t, (T u).height ≤ h) →
      t < 2 ^ B → t * t ≤ 2 ^ B →
      h ≤ Nat.log 2 (m * m * 8) ^ e → B ≤ Nat.log 2 (m * m * 8) ^ e →
      ¬ PCD (cnfAx (F := ZMod p) (tcnf (cubFam m) q b) ∪ hypAx p (famHyp cv B t T))
        ⌈(((m * m * 8 : ℕ) : ℝ)) ^ ε⌉₊ 1

/-- **Consequence of the degree statement** (proved).  Under `SwphpTseitinDegLB p q`: for every `e`
there are `ε > 0` and `m0` such that for `m ≥ m0` and every family as in the statement, every
tree-like refutation of one-hot Tseitin from the cedents `{f(u) ≠ c}_{u < t}` in the pinned sequent
calculus, all sequents in `DegS p d`, has at least
`2 ^ ((⌈n^ε⌉ - max (q+3) ((h+B) d) (3 d)) / d)` nodes. -/
theorem tseitin_tree_size_of_degLB (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q]
    (hLB : SwphpTseitinDegLB p q) (e : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      ∀ (b : Fin (m * m * 8) → ZMod q) (cv : ℕ → ℕ) (B t h : ℕ) (T : ℕ → QT),
        (∀ j < B, ∀ j' < B, cv j = cv j' → j = j') →
        (∀ j < B, cv j ∉ tVars (cubFam m) q) →
        (∀ u < t, (T u).IsDT) →
        (∀ u < t, ∀ φ ∈ (T u).queries, ∀ j < B, cv j ∉ fv φ) →
        (∀ u < t, (T u).height ≤ h) →
        t < 2 ^ B → t * t ≤ 2 ^ B →
        h ≤ Nat.log 2 (m * m * 8) ^ e → B ≤ Nat.log 2 (m * m * 8) ^ e →
        ∀ d : ℕ, 1 ≤ d → ∀ s : ℕ,
          TProofH p (tcnf (cubFam m) q b) (famHyp cv B t T) (DegS p d) ([], []) s →
          2 ^ ((⌈(((m * m * 8 : ℕ) : ℝ)) ^ ε⌉₊ - max (q + 3) (max ((h + B) * d) (3 * d))) / d)
            ≤ s := by
  obtain ⟨ε, hε, m0, H⟩ := hLB e
  refine ⟨ε, hε, max m0 (tseitinFloor p q), fun m hm b cv B t h T h1 h2 h3 h4 h5 h6 h7 h8 h9
    d hd1 s hs => ?_⟩
  have hmF : tseitinFloor p q ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hreg, -, -⟩ := cubFam_props (cubFam_floor_le hmF).1
  have hno := H m ((le_max_left _ _).trans hm) b cv B t h T h1 h2 h3 h4 h5 h6 h7 h8 h9
  have key := tree_size_of_degLB (σ := 1) hd1 (fun C hC => (tcnf_clause_props hreg hC).2)
    (fun u hu φ hφ => (isDT_props (p := p) (h3 u hu) φ hφ).2) h5 hno hs
  rwa [one_mul] at key

end

end BKZ
