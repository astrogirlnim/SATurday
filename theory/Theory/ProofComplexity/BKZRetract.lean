import Theory.ProofComplexity.BKZHyp

/-!
# Retraction weak pigeonhole hypotheses (after Buss, Kolodziejczyk, Zdanowski, remark after Thm 45)

Source: S. Buss, L. Kolodziejczyk, K. Zdanowski, "Collapsing modular counting in bounded arithmetic
and constant depth propositional proofs", Trans. AMS 367 (2015), the paragraph after Theorem 45.
The paper says that polylogarithmic degree polynomial calculus with axioms for the retraction weak
pigeonhole principle rWPHP(`PV_2^{⊕_p P}`) (for `f : t^2 → t`, `g : t → t^2`, `g ∘ f` is not the
identity) quasipolynomially simulates constant depth proofs with `MOD_p` gates of `Σ_1(⊕_p^-)`
formulas, and leaves the axioms to the reader.  This file writes them out (derivation:
`docs/ladder/rungs/r4-bkz-retract-report.md`, Section 2; the derivation is a reconstruction, the
paper does not contain it).

A `PV_2^{⊕_p P}` function is modelled by a *witnessed query tree* `WT`: an internal node carries an
`NP` type query `∃ z < 2^ℓ, Q z`, where every `Q z` is a formula (a variable, a `MOD_p` gate over
small conjunctions, any formula of small syntactic degree `pd`); leaves carry the output.

New variables, through one injective naming function `nv : ℕ → ℕ → ℕ`:

* `nv 0 j`, `j < B`: the bits of the argument `c` (the point where `g ∘ f` differs from identity);
* `nv 1 k`: the claimed answer to the `k`-th query of the computation of `g (f c)`;
* `nv (k+2) j`, `j < ℓ`: the bits of the claimed witness of the `k`-th query.

For the tree `H v` computing `g (f v)` and the context "`c = v`" the hypothesis sequents are
(`wtHyp`), at a node at position `k` reached by the answers recorded in the context:

* for every `z < 2^ℓ`:  context, answer `k` is yes, witness `k` is `z`  `⊢`  `Q z`;
* for every `z < 2^ℓ`:  context, `Q z`  `⊢`  answer `k` is yes;

and at a leaf whose label is `v` (on `B` bits): context `⊢` (empty).  Every sequent has at most
`B + height + ℓ + τ` translated terms, each of degree at most `d`, where `d` bounds the syntactic
degree of the queries and `τ` their number of translated terms (`τ = 1` for variables and `MOD_p`
gates).  No sequent contains a disjunction over the witnesses; this is the difference from the
cedents of Theorem 45 (`BKZ.famHyp` with wide queries).

Proved here:

* `wtHyp_sat`, `retHyp_sat`: an assignment satisfies the sequents iff the answer and witness
  variables certify a computation of `H c` (`Good`) whose output is not `c`.
* `good_eval`, `retHyp_sound`: then the answers are the true ones and `H c` really differs from `c`.
* `good_answer`: the answer variables are forced; the axioms are not "almost always true".
* `retHyp_conservative`, `rwphp_conservative` (non vacuity): if all leaf labels of the trees of
  `f` are below `t < 2^B` and the new variables are fresh, every assignment can be changed on the
  new variables only so that all sequents hold.  `rwphp_not_pcd_of_sat`: no refutation, in any
  degree, with a satisfiable CNF.  `retr_fix_run`: for every way of answering the queries, true or
  not, some `v` is moved (counting on the labels; the range condition must be on the labels).
* `retHyp_degS`, `retHyp_card`, `retHyp_degree`: fragment `DegS p d`, at most `B + h + ℓ + τ`
  terms, polynomial degree at most `(B + h + ℓ + τ) d`.  `wtHyp_length`: one tree contributes
  fewer than `2^(height+1) 2^(ℓ+1)` sequents.
* `tree_size_of_degLB_ret`: conditional tree-like size bound.
* `RwphpTseitinDegLB` (the degree statement, pinned in `BKZRetractFrontier.lean`), `RwphpSim` (the
  simulation claimed in the paper, restated for the pinned calculus, NOT proved, a hypothesis) and
  `tseitin_superpoly_of_rwphp`: the two together give super polynomial size at every depth for
  one-hot Tseitin in the pinned AC0[p] Frege calculus.

Known mathematics as far as it is in the paper; the write-up of the axioms is a reconstruction and
the Lean lemmas are bookkeeping.  No novelty is claimed.

LOG: R4 bkz-retract session, retraction weak pigeonhole hypothesis family
-/

open SATurday.ProofComplexity SATurday.ProofComplexity.PCL MvPolynomial PIC FDeg PICT FTree

namespace BKZ

set_option linter.unusedSectionVars false

noncomputable section
open Classical Pang

variable {p : ℕ} [Fact p.Prime]

/-! ## Witnessed query trees -/

/-- A witnessed query tree: leaves carry an output value; an internal node asks whether some
witness `z < 2^ℓ` makes `Q z` true, and continues in `t1` if so and in `t0` if not. -/
inductive WT where
  | leaf (m : ℕ)
  | node (Q : ℕ → Fm) (t0 t1 : WT)

namespace WT

/-- The output of the tree under an assignment (witness length `ℓ`). -/
def eval (p ℓ : ℕ) (a : Assignment) : WT → ℕ
  | leaf m => m
  | node Q t0 t1 =>
      if ∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a = true then eval p ℓ a t1 else eval p ℓ a t0

/-- Largest number of queries on a path. -/
def height : WT → ℕ
  | leaf _ => 0
  | node _ t0 t1 => max (height t0) (height t1) + 1

/-- All formulas `Q z`, `z < 2^ℓ`, of the tree. -/
def queries (ℓ : ℕ) : WT → List Fm
  | leaf _ => []
  | node Q t0 t1 => (List.range (2 ^ ℓ)).map Q ++ (queries ℓ t0 ++ queries ℓ t1)

/-- The leaf labels of the tree. -/
def leaves : WT → List ℕ
  | leaf m => [m]
  | node _ t0 t1 => leaves t0 ++ leaves t1

/-- Composition: replace every leaf `m` by the tree `G m`. -/
def bind (G : ℕ → WT) : WT → WT
  | leaf m => G m
  | node Q t0 t1 => node Q (bind G t0) (bind G t1)

end WT

/-- The output of a tree is one of its leaf labels. -/
theorem eval_mem_leaves (ℓ : ℕ) (a : Assignment) : ∀ T : WT, T.eval p ℓ a ∈ T.leaves := by
  intro T
  induction T with
  | leaf m => simp [WT.eval, WT.leaves]
  | node Q t0 t1 ih0 ih1 =>
    by_cases h : ∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a = true
    · simp only [WT.eval, if_pos h, WT.leaves, List.mem_append]; exact Or.inr ih1
    · simp only [WT.eval, if_neg h, WT.leaves, List.mem_append]; exact Or.inl ih0

theorem eval_bind (ℓ : ℕ) (a : Assignment) (G : ℕ → WT) : ∀ T : WT,
    (T.bind G).eval p ℓ a = (G (T.eval p ℓ a)).eval p ℓ a := by
  intro T
  induction T with
  | leaf m => rfl
  | node Q t0 t1 ih0 ih1 =>
    by_cases h : ∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a = true
    · simp only [WT.bind, WT.eval, if_pos h]; exact ih1
    · simp only [WT.bind, WT.eval, if_neg h]; exact ih0

theorem wt_eval_congr {ℓ : ℕ} {a a' : Assignment} : ∀ T : WT,
    (∀ φ ∈ T.queries ℓ, φ.eval p a = φ.eval p a') → T.eval p ℓ a = T.eval p ℓ a' := by
  intro T
  induction T with
  | leaf m => intro _; rfl
  | node Q t0 t1 ih0 ih1 =>
    intro h
    have hQ : ∀ z, z < 2 ^ ℓ → (Q z).eval p a = (Q z).eval p a' := fun z hz =>
      h (Q z) (by
        simp only [WT.queries, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨z, hz, rfl⟩)
    have hiff : (∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a = true) ↔
        ∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a' = true := by
      constructor
      · rintro ⟨z, hz, e⟩; exact ⟨z, hz, by rw [← hQ z hz]; exact e⟩
      · rintro ⟨z, hz, e⟩; exact ⟨z, hz, by rw [hQ z hz]; exact e⟩
    have e0 := ih0 fun ψ hψ => h ψ (by simp [WT.queries, hψ])
    have e1 := ih1 fun ψ hψ => h ψ (by simp [WT.queries, hψ])
    by_cases hc : ∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a = true
    · simp only [WT.eval, if_pos hc, if_pos (hiff.1 hc)]; exact e1
    · simp only [WT.eval, if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]; exact e0

/-! ## Bits -/

/-- `CEq` in terms of the two lists of bit variables. -/
theorem ceq_iff (cv : ℕ → ℕ) (B : ℕ) (a : Assignment) (m : ℕ) :
    CEq cv B a m ↔ (∀ φ ∈ cL cv B m, φ.eval p a = true) ∧ (∀ ψ ∈ cR cv B m, ψ.eval p a = false) := by
  constructor
  · intro h
    refine ⟨fun φ hφ => ?_, fun ψ hψ => ?_⟩
    · obtain ⟨j, hj, hb, rfl⟩ := mem_cL.1 hφ
      rw [eval_var, h j hj, hb]
    · obtain ⟨j, hj, hb, rfl⟩ := mem_cR.1 hψ
      rw [eval_var, h j hj, hb]
  · rintro ⟨h1, h2⟩ j hj
    cases hb : m.testBit j
    · have := h2 _ (mem_cR.2 ⟨j, hj, hb, rfl⟩)
      rwa [eval_var] at this
    · have := h1 _ (mem_cL.2 ⟨j, hj, hb, rfl⟩)
      rwa [eval_var] at this

/-- The bit variables always spell some number below `2^B`. -/
theorem exists_ceq (cv : ℕ → ℕ) (B : ℕ) (a : Assignment) : ∃ z, z < 2 ^ B ∧ CEq cv B a z :=
  ⟨Nat.ofBits fun j : Fin B => a (cv j), Nat.ofBits_lt_two_pow _, fun j hj => by
    rw [Nat.testBit_ofBits_lt _ j hj]⟩

/-- The number spelled by the bit variables is unique below `2^B`. -/
theorem ceq_unique {cv : ℕ → ℕ} {B : ℕ} {a : Assignment} {z z' : ℕ} (h : CEq cv B a z)
    (h' : CEq cv B a z') (hz : z < 2 ^ B) (hz' : z' < 2 ^ B) : z = z' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < B
  · rw [← h i hi, ← h' i hi]
  · have hle : 2 ^ B ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (hz.trans_le hle), Nat.testBit_lt_two_pow (hz'.trans_le hle)]

/-! ## The hypothesis sequents of one tree -/

/-- The sequents of the tree `T`, whose root is the `k`-th query, under the context `ctx`
(the answers given so far and "`c = v`").  `bad` marks the forbidden outputs. -/
def wtHyp (nv : ℕ → ℕ → ℕ) (ℓ : ℕ) (bad : ℕ → Bool) : WT → ℕ → Seq → List Seq
  | .leaf m, _, ctx => if bad m = true then [ctx] else []
  | .node Q t0 t1, k, ctx =>
      (List.range (2 ^ ℓ)).map (fun z =>
        ((Fm.var (nv 1 k) :: (cL (nv (k + 2)) ℓ z ++ ctx.1),
          Q z :: (cR (nv (k + 2)) ℓ z ++ ctx.2)) : Seq)) ++
      ((List.range (2 ^ ℓ)).map (fun z => ((Q z :: ctx.1, Fm.var (nv 1 k) :: ctx.2) : Seq)) ++
      (wtHyp nv ℓ bad t0 (k + 1) (ctx.1, Fm.var (nv 1 k) :: ctx.2) ++
        wtHyp nv ℓ bad t1 (k + 1) (Fm.var (nv 1 k) :: ctx.1, ctx.2)))

/-- The answer and witness variables certify the computation of `T` (root at position `k`) and the
output is not forbidden: a yes answer comes with a valid witness, a no answer has no witness. -/
def Good (p ℓ : ℕ) (nv : ℕ → ℕ → ℕ) (a : Assignment) (bad : ℕ → Bool) : WT → ℕ → Prop
  | .leaf m, _ => bad m = false
  | .node Q t0 t1, k =>
      (a (nv 1 k) = true →
        (∀ z, z < 2 ^ ℓ → CEq (nv (k + 2)) ℓ a z → (Q z).eval p a = true) ∧
          Good p ℓ nv a bad t1 (k + 1)) ∧
      (a (nv 1 k) = false →
        (∀ z, z < 2 ^ ℓ → (Q z).eval p a = false) ∧ Good p ℓ nv a bad t0 (k + 1))

/-- The context holds: its left formulas are true and its right formulas are false. -/
def CtxT (p : ℕ) (a : Assignment) (ctx : Seq) : Prop :=
  (∀ φ ∈ ctx.1, φ.eval p a = true) ∧ (∀ ψ ∈ ctx.2, ψ.eval p a = false)

/-- Every sequent of the tree extends the context. -/
theorem wtHyp_ext (nv : ℕ → ℕ → ℕ) (ℓ : ℕ) (bad : ℕ → Bool) : ∀ (T : WT) (k : ℕ) (ctx : Seq),
    ∀ S ∈ wtHyp nv ℓ bad T k ctx, ctx.1 ⊆ S.1 ∧ ctx.2 ⊆ S.2 := by
  intro T
  induction T with
  | leaf m =>
    intro k ctx S hS
    by_cases hb : bad m = true
    · simp only [wtHyp, if_pos hb, List.mem_singleton] at hS
      subst hS
      exact ⟨List.Subset.refl _, List.Subset.refl _⟩
    · simp only [wtHyp, if_neg hb, List.not_mem_nil] at hS
  | node Q t0 t1 ih0 ih1 =>
    intro k ctx S hS
    simp only [wtHyp, List.mem_append, List.mem_map, List.mem_range] at hS
    rcases hS with ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩ | hS | hS
    · exact ⟨fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ hφ),
        fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ hφ)⟩
    · exact ⟨fun φ hφ => List.mem_cons_of_mem _ hφ, fun φ hφ => List.mem_cons_of_mem _ hφ⟩
    · obtain ⟨h1, h2⟩ := ih0 _ _ S hS
      exact ⟨h1, fun φ hφ => h2 (List.mem_cons_of_mem _ hφ)⟩
    · obtain ⟨h1, h2⟩ := ih1 _ _ S hS
      exact ⟨fun φ hφ => h1 (List.mem_cons_of_mem _ hφ), h2⟩

/-- A sequent that extends a context which does not hold is satisfied. -/
theorem seqSat_of_not_ctx {a : Assignment} {ctx S : Seq} (h : ¬ CtxT p a ctx)
    (h1 : ctx.1 ⊆ S.1) (h2 : ctx.2 ⊆ S.2) : SeqSat p a S := by
  intro hleft
  by_contra hno
  apply h
  refine ⟨fun φ hφ => hleft φ (h1 hφ), fun ψ hψ => ?_⟩
  by_contra hne
  exact hno ⟨ψ, h2 hψ, by simpa using hne⟩

/-- **Meaning of the sequents of one tree.**  Under a context that holds, the sequents of `T` are
satisfied iff the answer and witness variables certify the computation (`Good`). -/
theorem wtHyp_sat (nv : ℕ → ℕ → ℕ) (ℓ : ℕ) (bad : ℕ → Bool) (a : Assignment) :
    ∀ (T : WT) (k : ℕ) (ctx : Seq), CtxT p a ctx →
      ((∀ S ∈ wtHyp nv ℓ bad T k ctx, SeqSat p a S) ↔ Good p ℓ nv a bad T k) := by
  intro T
  induction T with
  | leaf m =>
    intro k ctx hctx
    by_cases hb : bad m = true
    · have hw : wtHyp nv ℓ bad (.leaf m) k ctx = [ctx] := by simp [wtHyp, hb]
      rw [hw]
      constructor
      · intro hs
        obtain ⟨ψ, hψ, ht⟩ := hs ctx (List.mem_singleton_self _) hctx.1
        rw [hctx.2 ψ hψ] at ht
        exact absurd ht (by simp)
      · intro h
        simp only [Good] at h
        rw [h] at hb
        exact absurd hb (by simp)
    · have hw : wtHyp nv ℓ bad (.leaf m) k ctx = [] := by simp [wtHyp, hb]
      rw [hw]
      constructor
      · intro _
        simp only [Good]
        simpa using hb
      · intro _ S hS; simp at hS
  | node Q t0 t1 ih0 ih1 =>
    intro k ctx hctx
    have hmem : ∀ S, S ∈ wtHyp nv ℓ bad (.node Q t0 t1) k ctx ↔
        (∃ z, z < 2 ^ ℓ ∧ S = ((Fm.var (nv 1 k) :: (cL (nv (k + 2)) ℓ z ++ ctx.1),
          Q z :: (cR (nv (k + 2)) ℓ z ++ ctx.2)) : Seq)) ∨
        (∃ z, z < 2 ^ ℓ ∧ S = ((Q z :: ctx.1, Fm.var (nv 1 k) :: ctx.2) : Seq)) ∨
        S ∈ wtHyp nv ℓ bad t0 (k + 1) (ctx.1, Fm.var (nv 1 k) :: ctx.2) ∨
        S ∈ wtHyp nv ℓ bad t1 (k + 1) (Fm.var (nv 1 k) :: ctx.1, ctx.2) := by
      intro S
      simp only [wtHyp, List.mem_append, List.mem_map, List.mem_range]
      constructor
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | h | h)
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | h | h)
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    cases hak : a (nv 1 k)
    · -- the answer variable says no
      have hctx0 : CtxT p a (ctx.1, Fm.var (nv 1 k) :: ctx.2) := by
        refine ⟨hctx.1, fun ψ hψ => ?_⟩
        rcases List.mem_cons.1 hψ with rfl | hψ
        · rw [eval_var, hak]
        · exact hctx.2 ψ hψ
      have hctx1 : ¬ CtxT p a (Fm.var (nv 1 k) :: ctx.1, ctx.2) := by
        intro hc
        have := hc.1 (Fm.var (nv 1 k)) (List.mem_cons_self ..)
        rw [eval_var, hak] at this
        exact absurd this (by simp)
      constructor
      · intro hs
        simp only [Good, hak]
        refine ⟨fun h => absurd h (by simp), fun _ => ⟨fun z hz => ?_, ?_⟩⟩
        · by_contra hne
          have hQ : (Q z).eval p a = true := by simpa using hne
          have hseq := hs _ ((hmem _).2 (Or.inr (Or.inl ⟨z, hz, rfl⟩)))
          have hleft : ∀ φ ∈ ((Q z :: ctx.1, Fm.var (nv 1 k) :: ctx.2) : Seq).1,
              φ.eval p a = true := by
            intro φ hφ
            rcases List.mem_cons.1 hφ with rfl | hφ
            · exact hQ
            · exact hctx.1 φ hφ
          obtain ⟨ψ, hψ, ht⟩ := hseq hleft
          rw [hctx0.2 ψ hψ] at ht
          exact absurd ht (by simp)
        · exact (ih0 (k + 1) _ hctx0).1 fun S hS =>
            hs S ((hmem S).2 (Or.inr (Or.inr (Or.inl hS))))
      · intro hg S hS
        simp only [Good, hak] at hg
        obtain ⟨hQ, hg0⟩ := hg.2 trivial
        rcases (hmem S).1 hS with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hS | hS
        · intro hleft
          have := hleft (Fm.var (nv 1 k)) (List.mem_cons_self ..)
          rw [eval_var, hak] at this
          exact absurd this (by simp)
        · intro hleft
          have := hleft (Q z) (List.mem_cons_self ..)
          rw [hQ z hz] at this
          exact absurd this (by simp)
        · exact (ih0 (k + 1) _ hctx0).2 hg0 S hS
        · obtain ⟨h1, h2⟩ := wtHyp_ext nv ℓ bad t1 (k + 1) _ S hS
          exact seqSat_of_not_ctx hctx1 h1 h2
    · -- the answer variable says yes
      have hctx1 : CtxT p a (Fm.var (nv 1 k) :: ctx.1, ctx.2) := by
        refine ⟨fun φ hφ => ?_, hctx.2⟩
        rcases List.mem_cons.1 hφ with rfl | hφ
        · rw [eval_var, hak]
        · exact hctx.1 φ hφ
      have hctx0 : ¬ CtxT p a (ctx.1, Fm.var (nv 1 k) :: ctx.2) := by
        intro hc
        have := hc.2 (Fm.var (nv 1 k)) (List.mem_cons_self ..)
        rw [eval_var, hak] at this
        exact absurd this (by simp)
      constructor
      · intro hs
        simp only [Good, hak]
        refine ⟨fun _ => ⟨fun z hz hce => ?_, ?_⟩, fun h => absurd h (by simp)⟩
        · obtain ⟨hc1, hc2⟩ := (ceq_iff (p := p) (nv (k + 2)) ℓ a z).1 hce
          have hseq := hs _ ((hmem _).2 (Or.inl ⟨z, hz, rfl⟩))
          have hleft : ∀ φ ∈ ((Fm.var (nv 1 k) :: (cL (nv (k + 2)) ℓ z ++ ctx.1),
              Q z :: (cR (nv (k + 2)) ℓ z ++ ctx.2)) : Seq).1, φ.eval p a = true := by
            intro φ hφ
            rcases List.mem_cons.1 hφ with rfl | hφ
            · rw [eval_var, hak]
            · rcases List.mem_append.1 hφ with hφ | hφ
              · exact hc1 φ hφ
              · exact hctx.1 φ hφ
          obtain ⟨ψ, hψ, ht⟩ := hseq hleft
          rcases List.mem_cons.1 hψ with rfl | hψ
          · exact ht
          · rcases List.mem_append.1 hψ with hψ | hψ
            · rw [hc2 ψ hψ] at ht; exact absurd ht (by simp)
            · rw [hctx.2 ψ hψ] at ht; exact absurd ht (by simp)
        · exact (ih1 (k + 1) _ hctx1).1 fun S hS =>
            hs S ((hmem S).2 (Or.inr (Or.inr (Or.inr hS))))
      · intro hg S hS
        simp only [Good, hak] at hg
        obtain ⟨hQ, hg1⟩ := hg.1 trivial
        rcases (hmem S).1 hS with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hS | hS
        · intro hleft
          by_cases hR : ∃ ψ ∈ cR (nv (k + 2)) ℓ z, ψ.eval p a = true
          · obtain ⟨ψ, hψ, ht⟩ := hR
            exact ⟨ψ, List.mem_cons_of_mem _ (List.mem_append_left _ hψ), ht⟩
          · push Not at hR
            have hce : CEq (nv (k + 2)) ℓ a z :=
              (ceq_iff (p := p) (nv (k + 2)) ℓ a z).2
                ⟨fun φ hφ => hleft φ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)),
                  fun ψ hψ => by simpa using hR ψ hψ⟩
            exact ⟨Q z, List.mem_cons_self .., hQ z hz hce⟩
        · intro _
          exact ⟨Fm.var (nv 1 k), List.mem_cons_self .., by rw [eval_var, hak]⟩
        · obtain ⟨h1, h2⟩ := wtHyp_ext nv ℓ bad t0 (k + 1) _ S hS
          exact seqSat_of_not_ctx hctx0 h1 h2
        · exact (ih1 (k + 1) _ hctx1).2 hg1 S hS

/-- **The answers are forced.**  In a certified computation the answer variable of a query is its
truth value.  (So for fixed old variables at most half of the assignments to the new variables
satisfy the axioms of a tree with a query: the axioms are not "almost always true".) -/
theorem good_answer {ℓ : ℕ} {nv : ℕ → ℕ → ℕ} {a : Assignment} {bad : ℕ → Bool} {Q : ℕ → Fm}
    {t0 t1 : WT} {k : ℕ} (h : Good p ℓ nv a bad (.node Q t0 t1) k) :
    a (nv 1 k) = true ↔ ∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a = true := by
  simp only [Good] at h
  constructor
  · intro hak
    obtain ⟨z, hz, hce⟩ := exists_ceq (nv (k + 2)) ℓ a
    exact ⟨z, hz, (h.1 hak).1 z hz hce⟩
  · rintro ⟨z, hz, hQ⟩
    by_contra hak
    have hak' : a (nv 1 k) = false := by simpa using hak
    rw [(h.2 hak').1 z hz] at hQ
    exact absurd hQ (by simp)

/-- **Soundness of the certificate.**  A certified computation follows the true path, so the
output of the tree is not forbidden. -/
theorem good_eval {ℓ : ℕ} {nv : ℕ → ℕ → ℕ} {a : Assignment} {bad : ℕ → Bool} : ∀ (T : WT) (k : ℕ),
    Good p ℓ nv a bad T k → bad (T.eval p ℓ a) = false := by
  intro T
  induction T with
  | leaf m => intro k h; exact h
  | node Q t0 t1 ih0 ih1 =>
    intro k h
    have hans := good_answer h
    simp only [Good] at h
    by_cases hc : ∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a = true
    · simp only [WT.eval, if_pos hc]
      exact ih1 (k + 1) (h.1 (hans.2 hc)).2
    · simp only [WT.eval, if_neg hc]
      have hak : a (nv 1 k) = false := by
        by_contra hne
        exact hc (hans.1 (by simpa using hne))
      exact ih0 (k + 1) (h.2 hak).2

/-- `Good` depends only on the truth values of the queries and on the answer and witness variables
from position `k` on. -/
theorem good_congr {ℓ : ℕ} {nv : ℕ → ℕ → ℕ} {a a' : Assignment} {bad : ℕ → Bool} :
    ∀ (T : WT) (k : ℕ), (∀ φ ∈ T.queries ℓ, φ.eval p a = φ.eval p a') →
      (∀ k', k ≤ k' → a (nv 1 k') = a' (nv 1 k') ∧ ∀ j, a (nv (k' + 2) j) = a' (nv (k' + 2) j)) →
      Good p ℓ nv a bad T k → Good p ℓ nv a' bad T k := by
  intro T
  induction T with
  | leaf m => intro k _ _ h; exact h
  | node Q t0 t1 ih0 ih1 =>
    intro k hq hv h
    have hQ : ∀ z, z < 2 ^ ℓ → (Q z).eval p a = (Q z).eval p a' := fun z hz =>
      hq (Q z) (by
        simp only [WT.queries, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨z, hz, rfl⟩)
    have hq0 : ∀ φ ∈ t0.queries ℓ, φ.eval p a = φ.eval p a' := fun ψ hψ =>
      hq ψ (by simp [WT.queries, hψ])
    have hq1 : ∀ φ ∈ t1.queries ℓ, φ.eval p a = φ.eval p a' := fun ψ hψ =>
      hq ψ (by simp [WT.queries, hψ])
    have hv' : ∀ k', k + 1 ≤ k' →
        a (nv 1 k') = a' (nv 1 k') ∧ ∀ j, a (nv (k' + 2) j) = a' (nv (k' + 2) j) :=
      fun k' hk' => hv k' (by omega)
    obtain ⟨hk1, hk2⟩ := hv k le_rfl
    simp only [Good] at h ⊢
    refine ⟨fun hak => ?_, fun hak => ?_⟩
    · obtain ⟨h1, h2⟩ := h.1 (by rw [hk1]; exact hak)
      refine ⟨fun z hz hce => ?_, ih1 (k + 1) hq1 hv' h2⟩
      rw [← hQ z hz]
      exact h1 z hz fun j hj => by rw [hk2 j]; exact hce j hj
    · obtain ⟨h1, h2⟩ := h.2 (by rw [hk1]; exact hak)
      exact ⟨fun z hz => by rw [← hQ z hz]; exact h1 z hz, ih0 (k + 1) hq0 hv' h2⟩

/-- Change an assignment at the answer variable and the witness variables of position `k`. -/
theorem exists_update {nv : ℕ → ℕ → ℕ}
    (hinj : ∀ i j i' j', nv i j = nv i' j' → i = i' ∧ j = j') (a1 : Assignment) (k : ℕ) (b : Bool)
    (z0 : ℕ) :
    ∃ a' : Assignment, a' (nv 1 k) = b ∧ (∀ j, a' (nv (k + 2) j) = z0.testBit j) ∧
      ∀ i, i ≠ nv 1 k → (∀ j, i ≠ nv (k + 2) j) → a' i = a1 i := by
  refine ⟨fun i => if i = nv 1 k then b else
    if h : ∃ j, i = nv (k + 2) j then z0.testBit (Classical.choose h) else a1 i, ?_, ?_, ?_⟩
  · simp
  · intro j
    have hne : nv (k + 2) j ≠ nv 1 k := fun e => by
      have := (hinj _ _ _ _ e).1; omega
    have hex : ∃ j', nv (k + 2) j = nv (k + 2) j' := ⟨j, rfl⟩
    simp only [if_neg hne, dif_pos hex]
    rw [← (hinj _ _ _ _ (Classical.choose_spec hex)).2]
  · intro i h1 h2
    have : ¬ ∃ j, i = nv (k + 2) j := fun ⟨j, e⟩ => h2 j e
    simp only [if_neg h1, dif_neg this]

/-- **Existence of the certificate.**  If the new variables are named injectively and occur in no
query, and the output of `T` is not forbidden, the assignment can be changed on the answer and
witness variables from position `k` on so that the computation is certified. -/
theorem exists_good {ℓ : ℕ} {nv : ℕ → ℕ → ℕ} {bad : ℕ → Bool}
    (hinj : ∀ i j i' j', nv i j = nv i' j' → i = i' ∧ j = j') :
    ∀ (T : WT) (k : ℕ) (a : Assignment), (∀ φ ∈ T.queries ℓ, ∀ i j, nv i j ∉ fv φ) →
      bad (T.eval p ℓ a) = false →
      ∃ a' : Assignment,
        (∀ i, (∀ k', k ≤ k' → i ≠ nv 1 k' ∧ ∀ j, i ≠ nv (k' + 2) j) → a' i = a i) ∧
          Good p ℓ nv a' bad T k := by
  intro T
  induction T with
  | leaf m => intro k a _ h; exact ⟨a, fun _ _ => rfl, h⟩
  | node Q t0 t1 ih0 ih1 =>
    intro k a hfresh hbad
    have hfQ : ∀ z, z < 2 ^ ℓ → ∀ i j, nv i j ∉ fv (Q z) := fun z hz =>
      hfresh (Q z) (by
        simp only [WT.queries, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨z, hz, rfl⟩)
    have hf0 : ∀ φ ∈ t0.queries ℓ, ∀ i j, nv i j ∉ fv φ := fun ψ hψ =>
      hfresh ψ (by simp [WT.queries, hψ])
    have hf1 : ∀ φ ∈ t1.queries ℓ, ∀ i j, nv i j ∉ fv φ := fun ψ hψ =>
      hfresh ψ (by simp [WT.queries, hψ])
    -- common part: from a certificate `a1` of the chosen subtree `ts` build the one of the node
    have build : ∀ (ts : WT) (b : Bool) (z0 : ℕ) (a1 : Assignment),
        (∀ φ ∈ ts.queries ℓ, ∀ i j, nv i j ∉ fv φ) →
        (∀ i, (∀ k', k + 1 ≤ k' → i ≠ nv 1 k' ∧ ∀ j, i ≠ nv (k' + 2) j) → a1 i = a i) →
        Good p ℓ nv a1 bad ts (k + 1) →
        ∃ a' : Assignment, a' (nv 1 k) = b ∧ (∀ j, a' (nv (k + 2) j) = z0.testBit j) ∧
          (∀ i, (∀ i' j, i ≠ nv i' j) → a' i = a i) ∧
          (∀ i, (∀ k', k ≤ k' → i ≠ nv 1 k' ∧ ∀ j, i ≠ nv (k' + 2) j) → a' i = a i) ∧
          Good p ℓ nv a' bad ts (k + 1) := by
      intro ts b z0 a1 hfs hoff1 hg1
      obtain ⟨a', e1, e2, e3⟩ := exists_update hinj a1 k b z0
      have hfreshvar : ∀ i, (∀ i' j, i ≠ nv i' j) → a' i = a i := fun i hi => by
        rw [e3 i (hi 1 k) (fun j => hi (k + 2) j)]
        exact hoff1 i fun k' _ => ⟨hi 1 k', fun j => hi (k' + 2) j⟩
      refine ⟨a', e1, e2, hfreshvar, fun i hi => ?_, ?_⟩
      · rw [e3 i (hi k le_rfl).1 (hi k le_rfl).2]
        exact hoff1 i fun k' hk' => hi k' (by omega)
      · refine good_congr ts (k + 1) (fun φ hφ => eval_congr φ fun i hi => ?_)
          (fun k' hk' => ⟨?_, fun j => ?_⟩) hg1
        · have hi' : ∀ i' j, i ≠ nv i' j := fun i' j e => hfs φ hφ i' j (e ▸ hi)
          rw [e3 i (hi' 1 k) (fun j => hi' (k + 2) j)]
        · refine (e3 _ (fun e => ?_) (fun j e => ?_)).symm
          · have := (hinj _ _ _ _ e).2; omega
          · have := (hinj _ _ _ _ e).1; omega
        · refine (e3 _ (fun e => ?_) (fun j' e => ?_)).symm
          · have := (hinj _ _ _ _ e).1; omega
          · have := (hinj _ _ _ _ e).1; omega
    by_cases hc : ∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a = true
    · obtain ⟨z0, hz0, hQ0⟩ := hc
      have hev : (WT.node Q t0 t1).eval p ℓ a = t1.eval p ℓ a := by
        simp only [WT.eval, if_pos (⟨z0, hz0, hQ0⟩ : ∃ z, z < 2 ^ ℓ ∧ (Q z).eval p a = true)]
      rw [hev] at hbad
      obtain ⟨a1, hoff1, hg1⟩ := ih1 (k + 1) a hf1 hbad
      obtain ⟨a', e1, e2, e3, e4, e5⟩ := build t1 true z0 a1 hf1 hoff1 hg1
      refine ⟨a', e4, ?_⟩
      simp only [Good]
      refine ⟨fun _ => ⟨fun z hz hce => ?_, e5⟩, fun h => ?_⟩
      · have hz : z = z0 := ceq_unique hce (fun j _ => e2 j) hz hz0
        subst hz
        rw [← hQ0]
        exact eval_congr (Q z) fun i hi => e3 i fun i' j e => hfQ z hz0 i' j (e ▸ hi)
      · rw [e1] at h; exact absurd h (by simp)
    · have hev : (WT.node Q t0 t1).eval p ℓ a = t0.eval p ℓ a := by
        simp only [WT.eval, if_neg hc]
      rw [hev] at hbad
      obtain ⟨a1, hoff1, hg1⟩ := ih0 (k + 1) a hf0 hbad
      obtain ⟨a', e1, e2, e3, e4, e5⟩ := build t0 false 0 a1 hf0 hoff1 hg1
      refine ⟨a', e4, ?_⟩
      simp only [Good]
      refine ⟨fun h => ?_, fun _ => ⟨fun z hz => ?_, e5⟩⟩
      · rw [e1] at h; exact absurd h (by simp)
      · have : (Q z).eval p a' = (Q z).eval p a :=
          eval_congr (Q z) fun i hi => e3 i fun i' j e => hfQ z hz i' j (e ▸ hi)
        rw [this]
        by_contra hne
        exact hc ⟨z, hz, by simpa using hne⟩

/-! ## The family: `g ∘ f` is not the identity at `c` -/

/-- The retraction weak pigeonhole hypotheses for the trees `H v`, `v < 2^B` (`H v` computes
`g (f v)`): for every `v`, under the context "`c = v`", the certificate sequents of `H v` with the
output `v` (on `B` bits) forbidden. -/
def retHyp (nv : ℕ → ℕ → ℕ) (B ℓ : ℕ) (H : ℕ → WT) : Set Seq :=
  {S | ∃ v, v < 2 ^ B ∧ S ∈ wtHyp nv ℓ (fun m => decide (m % 2 ^ B = v)) (H v) 0
    (cL (nv 0) B v, cR (nv 0) B v)}

/-- **Meaning of the family.**  All sequents hold iff for the value `v` spelled by the bits of `c`
the computation of `H v` is certified and its output is not `v`. -/
theorem retHyp_sat (nv : ℕ → ℕ → ℕ) (B ℓ : ℕ) (H : ℕ → WT) (a : Assignment) :
    (∀ S ∈ retHyp nv B ℓ H, SeqSat p a S) ↔
      ∀ v, v < 2 ^ B → CEq (nv 0) B a v →
        Good p ℓ nv a (fun m => decide (m % 2 ^ B = v)) (H v) 0 := by
  constructor
  · intro h v hv hce
    have hctx : CtxT p a (cL (nv 0) B v, cR (nv 0) B v) := (ceq_iff (p := p) (nv 0) B a v).1 hce
    exact (wtHyp_sat nv ℓ _ a (H v) 0 _ hctx).1 fun S hS => h S ⟨v, hv, hS⟩
  · rintro h S ⟨v, hv, hS⟩
    by_cases hce : CEq (nv 0) B a v
    · have hctx : CtxT p a (cL (nv 0) B v, cR (nv 0) B v) :=
        (ceq_iff (p := p) (nv 0) B a v).1 hce
      exact (wtHyp_sat nv ℓ _ a (H v) 0 _ hctx).2 (h v hv hce) S hS
    · obtain ⟨h1, h2⟩ := wtHyp_ext nv ℓ _ (H v) 0 _ S hS
      have hnc : ¬ CtxT p a (cL (nv 0) B v, cR (nv 0) B v) := fun hc =>
        hce ((ceq_iff (p := p) (nv 0) B a v).2 hc)
      exact seqSat_of_not_ctx hnc h1 h2

/-- **Soundness.**  If all sequents hold and the bits of `c` spell `v`, then `H v` does not
evaluate to `v` (on `B` bits): `c` is a point where `g ∘ f` is not the identity. -/
theorem retHyp_sound {nv : ℕ → ℕ → ℕ} {B ℓ : ℕ} {H : ℕ → WT} {a : Assignment}
    (h : ∀ S ∈ retHyp nv B ℓ H, SeqSat p a S) {v : ℕ} (hv : v < 2 ^ B) (hce : CEq (nv 0) B a v) :
    (H v).eval p ℓ a % 2 ^ B ≠ v := by
  have := good_eval (H v) 0 ((retHyp_sat nv B ℓ H a).1 h v hv hce)
  simpa using this

/-- **Non vacuity (conservativity over the new variables), general form.**  If the new variables
are named injectively and occur in no query, and some `v < 2^B` is not a fixed point of
`v ↦ H v` under `a`, then `a` can be changed on the new variables only so that every sequent of the
family holds. -/
theorem retHyp_conservative {nv : ℕ → ℕ → ℕ} {B ℓ : ℕ} {H : ℕ → WT}
    (hinj : ∀ i j i' j', nv i j = nv i' j' → i = i' ∧ j = j')
    (hfresh : ∀ v, v < 2 ^ B → ∀ φ ∈ (H v).queries ℓ, ∀ i j, nv i j ∉ fv φ) (a : Assignment)
    (hfix : ∃ v, v < 2 ^ B ∧ (H v).eval p ℓ a % 2 ^ B ≠ v) :
    ∃ a' : Assignment, (∀ i, (∀ i' j, i ≠ nv i' j) → a' i = a i) ∧
      ∀ S ∈ retHyp nv B ℓ H, SeqSat p a' S := by
  obtain ⟨v, hv, hne⟩ := hfix
  -- write `v` on the bits of `c`
  let a0 : Assignment := fun i =>
    if h : ∃ j, i = nv 0 j then v.testBit (Classical.choose h) else a i
  have ha0c : ∀ j, a0 (nv 0 j) = v.testBit j := by
    intro j
    have hex : ∃ j', nv 0 j = nv 0 j' := ⟨j, rfl⟩
    simp only [a0, dif_pos hex]
    rw [← (hinj _ _ _ _ (Classical.choose_spec hex)).2]
  have ha0off : ∀ i, (∀ j, i ≠ nv 0 j) → a0 i = a i := by
    intro i hi
    have : ¬ ∃ j, i = nv 0 j := fun ⟨j, e⟩ => hi j e
    simp only [a0, dif_neg this]
  have hev : (H v).eval p ℓ a0 = (H v).eval p ℓ a :=
    wt_eval_congr (H v) fun φ hφ => eval_congr φ fun i hi =>
      ha0off i fun j e => hfresh v hv φ hφ 0 j (e ▸ hi)
  have hbad : (fun m => decide (m % 2 ^ B = v)) ((H v).eval p ℓ a0) = false := by
    rw [hev]; simpa using hne
  obtain ⟨a', hoff, hgood⟩ := exists_good (p := p)
    (bad := fun m => decide (m % 2 ^ B = v)) hinj (H v) 0 a0 (hfresh v hv) hbad
  have hce : CEq (nv 0) B a' v := by
    intro j _
    rw [hoff (nv 0 j) fun k' _ => ⟨fun e => ?_, fun j' e => ?_⟩, ha0c j]
    · have := (hinj _ _ _ _ e).1; omega
    · have := (hinj _ _ _ _ e).1; omega
  refine ⟨a', fun i hi => ?_, ?_⟩
  · rw [hoff i fun k' _ => ⟨hi 1 k', fun j => hi (k' + 2) j⟩]
    exact ha0off i fun j => hi 0 j
  · refine (retHyp_sat nv B ℓ H a').2 fun v' hv' hce' => ?_
    have : v' = v := ceq_unique hce' hce hv' hv
    subst this
    exact hgood

/-- Pigeonhole: if `f` takes values below `t < 2^B`, then `g ∘ f` moves some `v < 2^B`. -/
theorem retr_fix {ℓ B t : ℕ} (F G : ℕ → WT) (a : Assignment)
    (hrange : ∀ v, v < 2 ^ B → (F v).eval p ℓ a < t) (ht : t < 2 ^ B) :
    ∃ v, v < 2 ^ B ∧ ((F v).bind G).eval p ℓ a % 2 ^ B ≠ v := by
  by_contra hno
  push Not at hno
  have hmaps : Set.MapsTo (fun v => (F v).eval p ℓ a) ↑(Finset.range (2 ^ B))
      ↑(Finset.range t) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_range] at hv ⊢
    exact hrange v hv
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range, Finset.card_range]; exact ht) hmaps
  rw [Finset.mem_range] at hx hy
  have e1 := hno x hx
  have e2 := hno y hy
  rw [eval_bind] at e1 e2
  have hf : (F x).eval p ℓ a = (F y).eval p ℓ a := hf
  rw [hf] at e1
  exact hxy (e1.symm.trans e2)

/-- The leaf reached when the queries are answered by an arbitrary function `ans` of the query,
true answers or not. -/
def WT.run (ans : (ℕ → Fm) → Bool) : WT → ℕ
  | .leaf m => m
  | .node Q t0 t1 => if ans Q = true then WT.run ans t1 else WT.run ans t0

theorem run_mem_leaves (ans : (ℕ → Fm) → Bool) : ∀ T : WT, T.run ans ∈ T.leaves := by
  intro T
  induction T with
  | leaf m => simp [WT.run, WT.leaves]
  | node Q t0 t1 ih0 ih1 =>
    by_cases h : ans Q = true
    · simp only [WT.run, if_pos h, WT.leaves, List.mem_append]; exact Or.inr ih1
    · simp only [WT.run, if_neg h, WT.leaves, List.mem_append]; exact Or.inl ih0

theorem run_bind (ans : (ℕ → Fm) → Bool) (G : ℕ → WT) : ∀ T : WT,
    (T.bind G).run ans = (G (T.run ans)).run ans := by
  intro T
  induction T with
  | leaf m => rfl
  | node Q t0 t1 ih0 ih1 =>
    by_cases h : ans Q = true
    · simp only [WT.bind, WT.run, if_pos h]; exact ih1
    · simp only [WT.bind, WT.run, if_neg h]; exact ih0

/-- **Counting on the labels.**  If all leaf labels of the trees `F v` are below `t < 2^B`, then
for every way of answering the queries (true or not) some `v < 2^B` is moved by `g ∘ f`.  This is
the property that the version with a range condition on the values lacks. -/
theorem retr_fix_run {B t : ℕ} (F G : ℕ → WT) (ans : (ℕ → Fm) → Bool)
    (hrange : ∀ v, v < 2 ^ B → ∀ m ∈ (F v).leaves, m < t) (ht : t < 2 ^ B) :
    ∃ v, v < 2 ^ B ∧ ((F v).bind G).run ans % 2 ^ B ≠ v := by
  by_contra hno
  push Not at hno
  have hmaps : Set.MapsTo (fun v => (F v).run ans) ↑(Finset.range (2 ^ B))
      ↑(Finset.range t) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_range] at hv ⊢
    exact hrange v hv _ (run_mem_leaves ans (F v))
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range, Finset.card_range]; exact ht) hmaps
  rw [Finset.mem_range] at hx hy
  have e1 := hno x hx
  have e2 := hno y hy
  rw [run_bind] at e1 e2
  have hf : (F x).run ans = (F y).run ans := hf
  rw [hf] at e1
  exact hxy (e1.symm.trans e2)

/-- **Non vacuity of the retraction weak pigeonhole hypotheses.**  `F v` computes `f(v)`, all its
leaf labels are below `t < 2^B` (a condition on the trees, not on the assignments), `G u` computes
`g(u)`; the new variables are named injectively and occur in no query of the trees `(F v).bind G`.
Then every assignment can be changed on the new variables only so that every hypothesis sequent
holds.  No formula is involved: the reason is counting.

The range condition must be on the leaves.  With the condition "`F v` evaluates below `t` under
every assignment" the family can be made to refute any unsatisfiable CNF in low degree: let the
only query of `F v` be "some clause is falsified" (always true, so the "no" leaf is never reached
and may carry the label `v`); see the report, Section 4. -/
theorem rwphp_conservative {nv : ℕ → ℕ → ℕ} {B ℓ t : ℕ} {F G : ℕ → WT}
    (hinj : ∀ i j i' j', nv i j = nv i' j' → i = i' ∧ j = j')
    (hfresh : ∀ v, v < 2 ^ B → ∀ φ ∈ ((F v).bind G).queries ℓ, ∀ i j, nv i j ∉ fv φ)
    (ht : t < 2 ^ B) (hrange : ∀ v, v < 2 ^ B → ∀ m ∈ (F v).leaves, m < t) (a : Assignment) :
    ∃ a' : Assignment, (∀ i, (∀ i' j, i ≠ nv i' j) → a' i = a i) ∧
      ∀ S ∈ retHyp nv B ℓ (fun v => (F v).bind G), SeqSat p a' S :=
  retHyp_conservative hinj hfresh a
    (retr_fix F G a (fun v hv => hrange v hv _ (eval_mem_leaves ℓ a (F v))) ht)

/-- For a satisfiable CNF `Φ` not mentioning the new variables, polynomial calculus does not refute
`Φ` together with the hypothesis polynomials, in any degree. -/
theorem rwphp_not_pcd_of_sat {Φ : CNF} {nv : ℕ → ℕ → ℕ} {B ℓ t : ℕ} {F G : ℕ → WT}
    (hinj : ∀ i j i' j', nv i j = nv i' j' → i = i' ∧ j = j')
    (hfresh : ∀ v, v < 2 ^ B → ∀ φ ∈ ((F v).bind G).queries ℓ, ∀ i j, nv i j ∉ fv φ)
    (ht : t < 2 ^ B) (hrange : ∀ v, v < 2 ^ B → ∀ m ∈ (F v).leaves, m < t)
    (hΦ : ∀ i j, nv i j ∉ cnfVars Φ) (hsat : Satisfiable Φ) (D : ℕ) :
    ¬ PCD (cnfAx (F := ZMod p) Φ ∪ hypAx p (retHyp nv B ℓ (fun v => (F v).bind G))) D 1 := by
  obtain ⟨a, ha⟩ := hsat
  obtain ⟨a', hoff, hH⟩ := rwphp_conservative (p := p) hinj hfresh ht hrange a
  exact not_pcd_of_sat (cnfSat_congr (fun i hi => hoff i fun i' j e => hΦ i' j (e ▸ hi)) ha) hH D

/-! ## Fragment, number of terms, degree -/

/-- The sequents of a tree lie in `DegS p d` when the context does and every query has syntactic
degree at most `d`. -/
theorem wtHyp_degS {nv : ℕ → ℕ → ℕ} {ℓ d : ℕ} {bad : ℕ → Bool} (hd1 : 1 ≤ d) :
    ∀ (T : WT) (k : ℕ) (ctx : Seq), (∀ φ ∈ T.queries ℓ, pd p φ ≤ d) → DegS p d ctx →
      ∀ S ∈ wtHyp nv ℓ bad T k ctx, DegS p d S := by
  intro T
  induction T with
  | leaf m =>
    intro k ctx _ hctx S hS
    by_cases hb : bad m = true
    · simp only [wtHyp, if_pos hb, List.mem_singleton] at hS
      subst hS; exact hctx
    · simp only [wtHyp, if_neg hb, List.not_mem_nil] at hS
  | node Q t0 t1 ih0 ih1 =>
    intro k ctx hq hctx S hS
    have hQ : ∀ z, z < 2 ^ ℓ → pd p (Q z) ≤ d := fun z hz =>
      hq (Q z) (by
        simp only [WT.queries, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨z, hz, rfl⟩)
    have hvar : ∀ (s : Bool) (i : ℕ), td p s (Fm.var i) ≤ d := fun s i => by
      rw [td_var]; exact hd1
    simp only [wtHyp, List.mem_append, List.mem_map, List.mem_range] at hS
    rcases hS with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hS | hS
    · refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
      · rcases List.mem_cons.1 hφ with rfl | hφ
        · exact hvar _ _
        · rcases List.mem_append.1 hφ with hφ | hφ
          · obtain ⟨j, -, -, rfl⟩ := mem_cL.1 hφ; exact hvar _ _
          · exact hctx.1 φ hφ
      · rcases List.mem_cons.1 hφ with rfl | hφ
        · exact (td_le_pd _ true).trans (hQ z hz)
        · rcases List.mem_append.1 hφ with hφ | hφ
          · obtain ⟨j, -, -, rfl⟩ := mem_cR.1 hφ; exact hvar _ _
          · exact hctx.2 φ hφ
    · exact degS_cons_left ((td_le_pd _ false).trans (hQ z hz))
        (degS_cons_right (hvar _ _) hctx)
    · exact ih0 (k + 1) _ (fun ψ hψ => hq ψ (by simp [WT.queries, hψ]))
        (degS_cons_right (hvar _ _) hctx) S hS
    · exact ih1 (k + 1) _ (fun ψ hψ => hq ψ (by simp [WT.queries, hψ]))
        (degS_cons_left (hvar _ _) hctx) S hS

/-- Number of translated terms of a sequent, with multiplicity. -/
def tlen (p : ℕ) [Fact p.Prime] (S : Seq) : ℕ :=
  (S.1.flatMap (trL p false)).length + (S.2.flatMap (trL p true)).length

theorem card_trS_le_tlen (S : Seq) : (trS p S).card ≤ tlen p S := by
  unfold trS tlen
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_append]

theorem len_flatMap_vars (cv : ℕ → ℕ) (s : Bool) : ∀ l : List ℕ,
    ((l.map fun j => Fm.var (cv j)).flatMap (trL p s)).length = l.length
  | [] => by simp
  | j :: l => by
    have ih := len_flatMap_vars cv s l
    simp only [List.map_cons, List.flatMap_cons, List.length_append, trL_var, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- The bit variables of a `B` bit value contribute `B` terms. -/
theorem tlen_bits (cv : ℕ → ℕ) (B m : ℕ) :
    ((cL cv B m).flatMap (trL p false)).length + ((cR cv B m).flatMap (trL p true)).length = B := by
  unfold cL cR
  rw [len_flatMap_vars, len_flatMap_vars]
  have := filter_split_len (fun j => m.testBit j) (List.range B)
  rwa [List.length_range] at this

/-- A sequent of a tree has at most `(terms of the context) + height + ℓ + τ` translated terms, if
the translation of every query (either sign) has at most `τ` terms. -/
theorem wtHyp_tlen {nv : ℕ → ℕ → ℕ} {ℓ τ : ℕ} {bad : ℕ → Bool} :
    ∀ (T : WT) (k : ℕ) (ctx : Seq), (∀ φ ∈ T.queries ℓ, ∀ s, (trL p s φ).length ≤ τ) →
      ∀ S ∈ wtHyp nv ℓ bad T k ctx, tlen p S ≤ tlen p ctx + T.height + ℓ + τ := by
  intro T
  induction T with
  | leaf m =>
    intro k ctx _ S hS
    by_cases hb : bad m = true
    · simp only [wtHyp, if_pos hb, List.mem_singleton] at hS
      subst hS; omega
    · simp only [wtHyp, if_neg hb, List.not_mem_nil] at hS
  | node Q t0 t1 ih0 ih1 =>
    intro k ctx hq S hS
    have hQ : ∀ z, z < 2 ^ ℓ → ∀ s, (trL p s (Q z)).length ≤ τ := fun z hz =>
      hq (Q z) (by
        simp only [WT.queries, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨z, hz, rfl⟩)
    have hh0 := le_max_left t0.height t1.height
    have hh1 := le_max_right t0.height t1.height
    simp only [wtHyp, List.mem_append, List.mem_map, List.mem_range] at hS
    rcases hS with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hS | hS
    · have hb := tlen_bits (p := p) (nv (k + 2)) ℓ z
      have h1 := hQ z hz true
      simp only [tlen, WT.height, List.flatMap_cons, List.flatMap_append, List.length_append,
        trL_var, List.length_singleton]
      omega
    · have h1 := hQ z hz false
      simp only [tlen, WT.height, List.flatMap_cons, List.length_append, trL_var,
        List.length_singleton]
      omega
    · have := ih0 (k + 1) _ (fun ψ hψ => hq ψ (by simp [WT.queries, hψ])) S hS
      simp only [tlen, WT.height, List.flatMap_cons, List.length_append, trL_var,
        List.length_singleton] at this ⊢
      omega
    · have := ih1 (k + 1) _ (fun ψ hψ => hq ψ (by simp [WT.queries, hψ])) S hS
      simp only [tlen, WT.height, List.flatMap_cons, List.length_append, trL_var,
        List.length_singleton] at this ⊢
      omega

/-- Variables and `MOD_p` gates translate to one term. -/
theorem trL_len_var (s : Bool) (i : ℕ) : (trL p s (Fm.var i)).length ≤ 1 := by
  rw [trL_var]; simp

theorem trL_len_mod (s : Bool) (r : ℕ) (l : List Fm) : (trL p s (Fm.mod r l)).length ≤ 1 := by
  rw [trL_mod]; simp

/-- The degree of the polynomial of a sequent in `DegS p d`. -/
theorem hypPoly_degree_le {d : ℕ} {S : Seq} (hd : DegS p d S) :
    (hypPoly p S).totalDegree ≤ (trS p S).card * d := by
  unfold hypPoly
  refine (totalDegree_finset_prod _ _).trans ?_
  have := Finset.sum_le_card_nsmul (trS p S) (fun g : PP p => (1 - g).totalDegree) d
    fun g hg => (deg_one_sub g).trans (deg_trS hd hg)
  simpa using this

theorem retHyp_degS {nv : ℕ → ℕ → ℕ} {B ℓ d : ℕ} {H : ℕ → WT} (hd1 : 1 ≤ d)
    (hq : ∀ v, v < 2 ^ B → ∀ φ ∈ (H v).queries ℓ, pd p φ ≤ d) :
    ∀ S ∈ retHyp nv B ℓ H, DegS p d S := by
  rintro S ⟨v, hv, hS⟩
  refine wtHyp_degS hd1 (H v) 0 _ (hq v hv) ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩ S hS
  · obtain ⟨j, -, -, rfl⟩ := mem_cL.1 hφ; rw [td_var]; exact hd1
  · obtain ⟨j, -, -, rfl⟩ := mem_cR.1 hφ; rw [td_var]; exact hd1

/-- Every hypothesis sequent has at most `B + h + ℓ + τ` translated terms. -/
theorem retHyp_card {nv : ℕ → ℕ → ℕ} {B ℓ τ h : ℕ} {H : ℕ → WT}
    (hτ : ∀ v, v < 2 ^ B → ∀ φ ∈ (H v).queries ℓ, ∀ s, (trL p s φ).length ≤ τ)
    (hh : ∀ v, v < 2 ^ B → (H v).height ≤ h) :
    ∀ S ∈ retHyp nv B ℓ H, (trS p S).card ≤ B + h + ℓ + τ := by
  rintro S ⟨v, hv, hS⟩
  have h1 := wtHyp_tlen (p := p) (H v) 0 _ (hτ v hv) S hS
  have h2 : tlen p (cL (nv 0) B v, cR (nv 0) B v) = B := tlen_bits (nv 0) B v
  have h3 := hh v hv
  have h4 := card_trS_le_tlen (p := p) S
  omega

/-- **Low degree.**  Every hypothesis polynomial has degree at most `(B + h + ℓ + τ) d`:
`B` bits of `c`, trees of height at most `h`, witnesses of `ℓ` bits, queries of syntactic degree at
most `d` whose translations have at most `τ` terms. -/
theorem retHyp_degree {nv : ℕ → ℕ → ℕ} {B ℓ τ h d : ℕ} {H : ℕ → WT} (hd1 : 1 ≤ d)
    (hq : ∀ v, v < 2 ^ B → ∀ φ ∈ (H v).queries ℓ, pd p φ ≤ d)
    (hτ : ∀ v, v < 2 ^ B → ∀ φ ∈ (H v).queries ℓ, ∀ s, (trL p s φ).length ≤ τ)
    (hh : ∀ v, v < 2 ^ B → (H v).height ≤ h) :
    ∀ f ∈ hypAx p (retHyp nv B ℓ H), f.totalDegree ≤ (B + h + ℓ + τ) * d := by
  rintro f ⟨S, hS, rfl⟩
  exact (hypPoly_degree_le (retHyp_degS hd1 hq S hS)).trans
    (Nat.mul_le_mul_right d (retHyp_card hτ hh S hS))

/-- **Number of sequents of one tree**: fewer than `2^(height+1) * 2^(ℓ+1)`. -/
theorem wtHyp_length {nv : ℕ → ℕ → ℕ} {ℓ : ℕ} {bad : ℕ → Bool} : ∀ (T : WT) (k : ℕ) (ctx : Seq),
    (wtHyp nv ℓ bad T k ctx).length + 2 ^ (ℓ + 1) ≤ 2 ^ (T.height + 1) * 2 ^ (ℓ + 1) := by
  intro T
  induction T with
  | leaf m =>
    intro k ctx
    have h1 : (wtHyp nv ℓ bad (.leaf m) k ctx).length ≤ 1 := by
      by_cases hb : bad m = true <;> simp [wtHyp, hb]
    have h2 : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_two_pow
    simp only [WT.height, zero_add, pow_one]
    omega
  | node Q t0 t1 ih0 ih1 =>
    intro k ctx
    have h0 := ih0 (k + 1) (ctx.1, Fm.var (nv 1 k) :: ctx.2)
    have h1 := ih1 (k + 1) (Fm.var (nv 1 k) :: ctx.1, ctx.2)
    have hm0 : 2 ^ (t0.height + 1) ≤ 2 ^ (max t0.height t1.height + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by have := le_max_left t0.height t1.height; omega)
    have hm1 : 2 ^ (t1.height + 1) ≤ 2 ^ (max t0.height t1.height + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by have := le_max_right t0.height t1.height; omega)
    have g0 := Nat.mul_le_mul_right (2 ^ (ℓ + 1)) hm0
    have g1 := Nat.mul_le_mul_right (2 ^ (ℓ + 1)) hm1
    have e : 2 ^ (max t0.height t1.height + 1 + 1) * 2 ^ (ℓ + 1) =
        2 ^ (max t0.height t1.height + 1) * 2 ^ (ℓ + 1) +
          2 ^ (max t0.height t1.height + 1) * 2 ^ (ℓ + 1) := by ring
    have e2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
    simp only [wtHyp, WT.height, List.length_append, List.length_map, List.length_range]
    omega

/-- **Conditional tree-like size bound.**  If polynomial calculus of degree `D0` does not refute
the clauses of `Φ` together with the retraction hypotheses, every tree-like refutation of `Φ` from
these hypotheses inside `DegS p d` has at least
`2 ^ ((D0 - max w ((B + h + ℓ + τ) d) (3 d)) / d)` nodes. -/
theorem tree_size_of_degLB_ret {Φ : CNF} {nv : ℕ → ℕ → ℕ} {B ℓ τ h d w D0 : ℕ} {H : ℕ → WT}
    (hd1 : 1 ≤ d) (hw : ∀ C ∈ Φ, C.card ≤ w)
    (hτ : ∀ v, v < 2 ^ B → ∀ φ ∈ (H v).queries ℓ, ∀ s, (trL p s φ).length ≤ τ)
    (hh : ∀ v, v < 2 ^ B → (H v).height ≤ h)
    (hno : ¬ PCD (cnfAx (F := ZMod p) Φ ∪ hypAx p (retHyp nv B ℓ H)) D0 1) {s : ℕ}
    (hs : TProofH p Φ (retHyp nv B ℓ H) (DegS p d) ([], []) s) :
    2 ^ ((D0 - max w (max ((B + h + ℓ + τ) * d) (3 * d))) / d) ≤ s :=
  tree_frege_size_of_degree_hyp hd1 hw (retHyp_card hτ hh) hno hs

/-! ## Tseitin with retraction hypotheses: the degree statement and what it would give -/

open SATurday.ProofComplexity.TseitinPC

/-- Admissible data for the degree statement at index `m` with parameter bound `L`: new variables
named injectively, outside the Tseitin variables and the queries; every leaf label of the trees
`F v` (computing `f`) is below `t`, `t < 2^B`, `t^2 ≤ 2^B` (the paper's `f : t^2 → t`); the trees
`(F v).bind G` computing `g (f v)` have height at most `h` and queries of syntactic degree at most
`d`; and `h, B, ℓ, d ≤ L`.  The range condition is on the leaves on purpose (see
`rwphp_conservative`): with a condition on the values only, the degree statement would be false. -/
def RetFam (p : ℕ) [Fact p.Prime] (q : ℕ) [NeZero q] (m L : ℕ) (nv : ℕ → ℕ → ℕ)
    (B ℓ t h d : ℕ) (F G : ℕ → WT) : Prop :=
  (∀ i j i' j', nv i j = nv i' j' → i = i' ∧ j = j') ∧
  (∀ i j, nv i j ∉ tVars (cubFam m) q) ∧
  (∀ v, v < 2 ^ B → ∀ φ ∈ ((F v).bind G).queries ℓ, (∀ i j, nv i j ∉ fv φ) ∧ pd p φ ≤ d) ∧
  (∀ v, v < 2 ^ B → ((F v).bind G).height ≤ h) ∧
  (∀ v, v < 2 ^ B → ∀ u ∈ (F v).leaves, u < t) ∧
  t < 2 ^ B ∧ t * t ≤ 2 ^ B ∧ 1 ≤ d ∧ h ≤ L ∧ B ≤ L ∧ ℓ ≤ L ∧ d ≤ L

/-- The degree statement (pinned, not proved, in `BKZRetractFrontier.lean`).  For every exponent
`e` there are `ε > 0` and `m0` such that for `m ≥ m0`, `n = 8 m^2`, every charge and all admissible
data with parameters at most `(log2 n)^e`: polynomial calculus over `F_p` of degree `⌈n^ε⌉` does
not refute the one-hot Tseitin formula mod `q` on `cubFam m` together with the polynomials of the
retraction weak pigeonhole hypotheses. -/
def RwphpTseitinDegLB (p : ℕ) [Fact p.Prime] (q : ℕ) [NeZero q] : Prop :=
  ∀ e : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
    ∀ (b : Fin (m * m * 8) → ZMod q) (nv : ℕ → ℕ → ℕ) (B ℓ t h d : ℕ) (F G : ℕ → WT),
      RetFam p q m (Nat.log 2 (m * m * 8) ^ e) nv B ℓ t h d F G →
      ¬ PCD (cnfAx (F := ZMod p) (tcnf (cubFam m) q b) ∪
          hypAx p (retHyp nv B ℓ (fun v => (F v).bind G))) ⌈(((m * m * 8 : ℕ) : ℝ)) ^ ε⌉₊ 1

/-- The simulation claimed in the paper (remark after Theorem 45), restated for the pinned
calculus and one-hot Tseitin.  NOT proved here and not proved in the paper for this calculus; it is
used only as an explicit hypothesis of `tseitin_superpoly_of_rwphp`.  For every depth `d` and
exponent `c` there are `e` and `m0` such that for `m ≥ m0`: a depth `d` refutation of size at most
`n^c` gives admissible data with parameters at most `(log2 n)^e` and a polynomial calculus
refutation of degree `(log2 n)^e` of the clauses together with the retraction hypotheses. -/
def RwphpSim (p : ℕ) [Fact p.Prime] (q : ℕ) [NeZero q] : Prop :=
  ∀ d c : ℕ, ∃ e m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
    ∀ (b : Fin (m * m * 8) → ZMod q) (L : List Seq),
      FRefutes p d (tcnf (cubFam m) q b) L → fSize L ≤ (m * m * 8) ^ c →
      ∃ (nv : ℕ → ℕ → ℕ) (B ℓ t h dq : ℕ) (F G : ℕ → WT),
        RetFam p q m (Nat.log 2 (m * m * 8) ^ e) nv B ℓ t h dq F G ∧
        PCD (cnfAx (F := ZMod p) (tcnf (cubFam m) q b) ∪
          hypAx p (retHyp nv B ℓ (fun v => (F v).bind G))) (Nat.log 2 (m * m * 8) ^ e) 1

/-- Polylogarithms are eventually below powers, in the form needed here. -/
theorem log_pow_le_ceil_rpow (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      Nat.log 2 (m * m * 8) ^ e ≤ ⌈(((m * m * 8 : ℕ) : ℝ)) ^ ε⌉₊ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < Real.log 2 ^ e := pow_pos hl2 e
  have hbound := (isLittleO_log_rpow_rpow_atTop (e : ℝ) hε).bound hc
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨X, hX⟩ := hbound
  refine ⟨⌈X⌉₊ + 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ m * m * 8 := by nlinarith
  set n := m * m * 8 with hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm1.trans hmn
  have hXn : X ≤ (n : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : ((⌈X⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈X⌉₊ ≤ n)
    exact h1.trans h2
  have hb := hX (n : ℝ) hXn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog0 e),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) ε)] at hb
  have hnl : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have := Real.natLog_le_logb n 2
    rw [Real.logb] at this
    exact_mod_cast this
  have hreal : ((Nat.log 2 n : ℝ)) ^ e ≤ (n : ℝ) ^ ε := by
    calc ((Nat.log 2 n : ℝ)) ^ e ≤ (Real.log (n : ℝ) / Real.log 2) ^ e :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hnl e
      _ = Real.log (n : ℝ) ^ e / Real.log 2 ^ e := div_pow _ _ _
      _ ≤ (n : ℝ) ^ ε := by
          rw [div_le_iff₀ hc]
          calc Real.log (n : ℝ) ^ e ≤ Real.log 2 ^ e * (n : ℝ) ^ ε := hb
            _ = (n : ℝ) ^ ε * Real.log 2 ^ e := mul_comm _ _
  have hceil : (n : ℝ) ^ ε ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) := Nat.le_ceil _
  have : ((Nat.log 2 n ^ e : ℕ) : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) := by
    push_cast
    exact hreal.trans hceil
  exact_mod_cast this

/-- **What the pinned degree statement would give** (proved).  The degree statement together with
the simulation `RwphpSim` (an unproved hypothesis, the paper's claim) gives super polynomial size
at every depth for one-hot Tseitin mod `q` on `cubFam m` in the pinned AC0[p] Frege calculus:
for all `d`, `c` there is `m0` such that for `m ≥ m0` every depth `d` refutation has size above
`n^c`, `n = 8 m^2`. -/
theorem tseitin_superpoly_of_rwphp (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q]
    (hLB : RwphpTseitinDegLB p q) (hsim : RwphpSim p q) (d c : ℕ) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ (b : Fin (m * m * 8) → ZMod q) (L : List Seq),
      FRefutes p d (tcnf (cubFam m) q b) L → (m * m * 8) ^ c < fSize L := by
  obtain ⟨e, m1, hS⟩ := hsim d c
  obtain ⟨ε, hε, m2, hP⟩ := hLB e
  obtain ⟨m3, hA⟩ := log_pow_le_ceil_rpow e hε
  refine ⟨max m1 (max m2 m3), fun m hm b L hL => ?_⟩
  by_contra hlt
  push Not at hlt
  have hm1 : m1 ≤ m := (le_max_left _ _).trans hm
  have hm2 : m2 ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm3 : m3 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  obtain ⟨nv, B, ℓ, t, h, dq, F, G, hfam, hpc⟩ := hS m hm1 b L hL hlt
  exact hP m hm2 b nv B ℓ t h dq F G hfam (pcd_mono (hA m hm3) hpc)

end

end BKZ
