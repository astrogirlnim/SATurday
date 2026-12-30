-- Derived from K. Braun's Noemesis, Copyright (c) 2026 Kamil Braun, MIT License. See THIRD_PARTY_NOTICES.md.
import Theory.ProofComplexity.BraunPCBoolean
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fresh ENS blocks, scalar cleanup and low rank specialization (R4 Phase 2.1, layer 3a)

Credit. Ported and adapted from the Noemesis development; many proofs follow the source closely and many lines are unchanged (see THIRD_PARTY_NOTICES.md). Source: K. Braun (arXiv 2609.23015, author's Lean development):
`FreshENSBlock.lean` (`freshENSFactor`, `freshENSProduct`, `freshENSCompanion`, exact total
degrees `2h` and `2h+1`, renaming compatibility), `FreshENSScalarCleanup.lean`
(`freshENS_scalar_cleanup`, `freshENS_zero_cleanup`, `freshENS_unit_cleanup`,
`freshENS_unitSpan_cleanup`) and `LowRankENS.lean` (`lowBinCoefficients_degree`,
`lowRankENS_specialization`: no retained core packing of an affine input span into bounded bins).

Statements keep his quantifier shape; they sit on our layer 2 (`BraunPC`, `BraunPCBoolean`).

LOG: R4 BraunENS module (Phase 2.1 layer 3a)
-/

namespace SATurday.ProofComplexity.BraunPC

noncomputable section

open MvPolynomial
open scoped BigOperators

section Fresh

variable {K σ ι : Type*} [Field K] [Fintype ι] {h : ℕ}

/-- Variables of a fresh ENS block: the old variables and one coefficient per (row, input). -/
abbrev FreshENSVars (σ ι : Type*) (h : ℕ) := σ ⊕ (Fin h × ι)

/-- The row factor `1 - sum_i y_{u,i} g_i`. -/
def freshENSFactor (g : ι → MvPolynomial σ K) (u : Fin h) :
    MvPolynomial (FreshENSVars σ ι h) K :=
  1 - ∑ i, X (Sum.inr (u, i)) * rename Sum.inl (g i)

/-- The product of the `h` row factors. -/
def freshENSProduct (g : ι → MvPolynomial σ K) (h : ℕ) :
    MvPolynomial (FreshENSVars σ ι h) K := ∏ u : Fin h, freshENSFactor g u

/-- The companion `g_i * product`. -/
def freshENSCompanion (g : ι → MvPolynomial σ K) (h : ℕ) (i : ι) :
    MvPolynomial (FreshENSVars σ ι h) K := rename Sum.inl (g i) * freshENSProduct g h

/-- A left inverse of an injective renaming, as substitution. -/
private def renamePullback {α β : Type*} (e : α ↪ β) (b : β) : MvPolynomial α K := by
  classical
  exact if hb : b ∈ Set.range e then X (Classical.choose hb) else 0

private theorem renamePullback_image {α β : Type*} (e : α ↪ β) (a : α) :
    renamePullback (K := K) e (e a) = X a := by
  rw [renamePullback, dif_pos (Set.mem_range_self a)]
  congr 1
  exact e.injective (Classical.choose_spec (Set.mem_range_self a))

/-- Injective renaming preserves total degree. -/
theorem totalDegree_rename_injective {α β : Type*} (e : α ↪ β) (p : MvPolynomial α K) :
    (rename e p).totalDegree = p.totalDegree := by
  apply le_antisymm (totalDegree_rename_le e p)
  have hr : aeval (renamePullback (K := K) e) (rename e p) = p := by
    rw [aeval_rename]
    have he : renamePullback (K := K) e ∘ e = X := funext (renamePullback_image e)
    rw [he]
    exact aeval_X_left_apply p
  have hg : ∀ b, (renamePullback (K := K) e b).totalDegree ≤ 1 := by
    intro b
    unfold renamePullback
    split <;> simp
  simpa only [Nat.one_mul, hr] using substitution_degree (renamePullback e) 1 hg (rename e p)

private theorem one_sub_degree {τ : Type*} (p : MvPolynomial τ K) (hp : 0 < p.totalDegree) :
    (1 - p).totalDegree = p.totalDegree := by
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt]
  · exact totalDegree_neg p
  · simpa using hp

/-- Keeps only the coefficient variable `(u, j)`. -/
private def selectENSCoefficient (u : Fin h) (j : ι) :
    FreshENSVars σ ι h → MvPolynomial (FreshENSVars σ ι h) K := by
  classical
  exact fun
    | Sum.inl x => X (Sum.inl x)
    | Sum.inr v => if v = (u, j) then X (Sum.inr v) else 0

omit [Fintype ι] in
private theorem selectENS_old (u : Fin h) (j : ι) (p : MvPolynomial σ K) :
    aeval (selectENSCoefficient u j) (rename Sum.inl p) = rename Sum.inl p := by
  rw [aeval_rename]
  apply AlgHom.congr_fun
  ext x
  simp [selectENSCoefficient, Function.comp_def]

private theorem selectENS_factor (g : ι → MvPolynomial σ K) (u : Fin h) (j : ι) :
    aeval (selectENSCoefficient u j) (freshENSFactor g u) =
      1 - X (Sum.inr (u, j)) * rename Sum.inl (g j) := by
  classical
  simp only [freshENSFactor, map_sub, map_one, map_sum, map_mul, aeval_X, selectENS_old]
  simp [selectENSCoefficient, Prod.mk.injEq]

theorem freshENSFactor_degree_le (g : ι → MvPolynomial σ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (u : Fin h) :
    (freshENSFactor g u).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · simp
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by
      have hgi := (totalDegree_rename_le (Sum.inl : σ → FreshENSVars σ ι h) (g i)).trans (hg i)
      simpa using Nat.add_le_add_left hgi 1)

theorem freshENSFactor_degree (g : ι → MvPolynomial σ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (j : ι) (hj : (g j).totalDegree = 1) (u : Fin h) :
    (freshENSFactor g u).totalDegree = 2 := by
  have hold : (rename Sum.inl (g j) : MvPolynomial (FreshENSVars σ ι h) K).totalDegree = 1 :=
    (totalDegree_rename_injective ⟨Sum.inl, Sum.inl_injective⟩ (g j)).trans hj
  have hn : (rename Sum.inl (g j) : MvPolynomial (FreshENSVars σ ι h) K) ≠ 0 := by
    intro hh
    simp [hh] at hold
  have hsel : (1 - X (Sum.inr (u, j)) * rename Sum.inl (g j) :
      MvPolynomial (FreshENSVars σ ι h) K).totalDegree = 2 := by
    have hd : (X (Sum.inr (u, j)) * rename Sum.inl (g j) :
        MvPolynomial (FreshENSVars σ ι h) K).totalDegree = 2 := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero _) hn, totalDegree_X, hold]
    rw [one_sub_degree _ (by rw [hd]; decide), hd]
  apply le_antisymm
  · exact freshENSFactor_degree_le g hg u
  · rw [← hsel, ← selectENS_factor g u j]
    have hs : ∀ v, (selectENSCoefficient (σ := σ) (K := K) u j v).totalDegree ≤ 1 := by
      intro v
      cases v with
      | inl x => simp [selectENSCoefficient]
      | inr v =>
        classical
        by_cases hv : v = (u, j) <;> simp [selectENSCoefficient, hv]
    simpa using substitution_degree _ 1 hs (freshENSFactor g u)

private theorem prod_degree_eq_sum {τ α : Type*} (s : Finset α) (f : α → MvPolynomial τ K)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [totalDegree_mul_of_isDomain (hf i (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj)))]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private theorem freshENSFactor_ne_zero (g : ι → MvPolynomial σ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (j : ι) (hj : (g j).totalDegree = 1) (u : Fin h) :
    freshENSFactor g u ≠ 0 := by
  intro hz
  have hd := freshENSFactor_degree g hg j hj u
  simp [hz] at hd

theorem freshENSProduct_degree (g : ι → MvPolynomial σ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (j : ι) (hj : (g j).totalDegree = 1) (h : ℕ) :
    (freshENSProduct g h).totalDegree = 2 * h := by
  rw [freshENSProduct, prod_degree_eq_sum _ _ (fun u _ => freshENSFactor_ne_zero g hg j hj u)]
  simp [freshENSFactor_degree g hg j hj, Nat.mul_comm]

theorem freshENSCompanion_degree (g : ι → MvPolynomial σ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (j : ι) (hj : (g j).totalDegree = 1) (h : ℕ) :
    (freshENSCompanion g h j).totalDegree = 2 * h + 1 := by
  have hn : g j ≠ 0 := by intro hz; simp [hz] at hj
  have hp : freshENSProduct g h ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun u _ => freshENSFactor_ne_zero g hg j hj u)
  rw [freshENSCompanion, totalDegree_mul_of_isDomain
    ((rename_eq_zero_iff_of_injective _ Sum.inl_injective).not.mpr hn) hp]
  have hr : (rename Sum.inl (g j) : MvPolynomial (FreshENSVars σ ι h) K).totalDegree =
      (g j).totalDegree := totalDegree_rename_injective ⟨Sum.inl, Sum.inl_injective⟩ (g j)
  rw [hr, freshENSProduct_degree g hg j hj, hj, Nat.add_comm]

theorem freshENSProduct_rename {τ : Type*} (g : ι → MvPolynomial σ K) (h : ℕ)
    (ρ : FreshENSVars σ ι h → τ) :
    rename ρ (freshENSProduct g h) =
      ∏ u : Fin h, (1 - ∑ i, X (ρ (Sum.inr (u, i))) * rename (ρ ∘ Sum.inl) (g i)) := by
  simp [freshENSProduct, freshENSFactor, rename_rename]

theorem freshENSProduct_degree_le (g : ι → MvPolynomial σ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (h : ℕ) :
    (freshENSProduct g h).totalDegree ≤ 2 * h := by
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ _u : Fin h, 2 := Finset.sum_le_sum (fun u _ => freshENSFactor_degree_le g hg u)
    _ = 2 * h := by simp [Nat.mul_comm]

theorem freshENSCompanion_degree_le (g : ι → MvPolynomial σ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (h : ℕ) (i : ι) :
    (freshENSCompanion g h i).totalDegree ≤ 2 * h + 1 := by
  apply (totalDegree_mul _ _).trans
  have hi := (totalDegree_rename_le (Sum.inl : σ → FreshENSVars σ ι h) (g i)).trans (hg i)
  have hp := freshENSProduct_degree_le g hg h
  omega

end Fresh

end

end SATurday.ProofComplexity.BraunPC
