import Theory.ProofComplexity.FregeDegBridge

/-!
# Depth-2 AC0[p] Frege into low degree polynomial calculus (Conneryd, arXiv 2610.40397, App. A)

The size-degree relation of Pang (arXiv 2610.00837, Section 8), in the form proved in full by
Conneryd (Appendix A, Theorem A.3), for refutations in the pinned sequent calculus `FRefutes p 1`.
In the literature's count these are depth-2 refutations: a line is a disjunction of literals,
conjunctions of literals and `MOD_p` gates of literals.

Two layers of Razborov-Smolensky approximation.
* Layer 1: a conjunction of literals in positive position (or a disjunction in negative position)
  is replaced by `apx c₁ t₁ G = ∏_{ν < t₁} (1 - (∑_{g ∈ G} c₁ ν g • g)^(p-1))`, where `G` is the
  set of indicators "member `j` is false".  Literals and `MOD_p` gates are exact.
* Layer 2: the line polynomial of a sequent with atom set `A` is `apx c₂ t₂ A`.
The coefficients are chosen layer by layer with `Pang.iterate_rank` (an averaging argument), and a
common multiplier `f ∉ C_D` of degree `≤ K` with `f · e ∈ C_D` for all error polynomials `e` of
both layers is obtained from `Pang.exists_common_kernel`.  Then every line polynomial `P_S`
satisfies `f P_S ∈ C_D` (rule by rule, in the submodule `{h | f P_S h ∈ C_D}`), and the empty
sequent has `P = 1`, a contradiction.

This file: the algebraic layer (submodules `{h | f h ∈ C_D}` and the step lemmas), the
approximator, the translation of depth one formulas into atoms.

LOG: R4 Conneryd depth-2 session, Appendix A simulation
-/

open SATurday.ProofComplexity MvPolynomial

namespace SATurday.ProofComplexity.ConnerydSim

set_option linter.unusedSectionVars false

noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime]

open Pang

/-! ## The submodule `{h | f h ∈ C_D}` -/

/-- `{h | f * h ∈ C_D}`. -/
def Ysub (Ax : Set (PP p)) (D : ℕ) (f : PP p) : Submodule (ZMod p) (PP p) :=
  (CD Ax D).comap (LinearMap.mulLeft (ZMod p) f)

theorem mem_Ysub {Ax : Set (PP p)} {D : ℕ} {f h : PP p} : h ∈ Ysub Ax D f ↔ f * h ∈ CD Ax D :=
  Iff.rfl

/-- A submodule closed under multiplication and containing cube-vanishing polynomials, both up to
degree `e`. -/
structure YG (Y : Submodule (ZMod p) (PP p)) (e : ℕ) : Prop where
  absorb : ∀ h ∈ Y, ∀ u : PP p, h.totalDegree + u.totalDegree ≤ e → u * h ∈ Y
  cube : ∀ h : PP p, h.totalDegree ≤ e → (∀ a : Assignment, eval (boolPt (F := ZMod p) a) h = 0) →
    h ∈ Y

theorem yg_Ysub {Ax : Set (PP p)} {D K : ℕ} (hD : 2 ≤ D) {f : PP p} (hf : f.totalDegree ≤ K) :
    YG (Ysub Ax D f) (D - K) := by
  refine ⟨fun h hh u hu => ?_, fun h hdeg hc => ?_⟩
  · rw [mem_Ysub] at hh ⊢
    have h1 : (f * h).totalDegree ≤ K + h.totalDegree :=
      (totalDegree_mul _ _).trans (by omega)
    by_cases hK : K ≤ D
    · have := cd_mul (g := u) hh (by omega)
      rw [show f * (u * h) = u * (f * h) by ring]; exact this
    · have : D - K = 0 := by omega
      rw [this] at hu
      have hd : (f * h).totalDegree ≤ D := totalDegree_le_of_mem_CD hh
      have := cd_mul (g := u) hh (by omega)
      rw [show f * (u * h) = u * (f * h) by ring]; exact this
  · rw [mem_Ysub]
    by_cases hK : K ≤ D
    · refine cd_of_cube hD ((totalDegree_mul _ _).trans (by omega)) fun a => ?_
      rw [map_mul, C1.indPt_eq, hc, mul_zero]
    · have hd0 : h.totalDegree = 0 := by omega
      -- a constant vanishing on the cube is zero
      have hc0 := hc (fun _ => false)
      obtain ⟨c, rfl⟩ : ∃ c, h = C c := ⟨h.coeff 0, (totalDegree_eq_zero_iff_eq_C).1 hd0⟩
      rw [eval_C] at hc0
      rw [hc0, map_zero, mul_zero]; exact Submodule.zero_mem _

theorem Ysub_mul {Ax : Set (PP p)} {D : ℕ} {f P h : PP p} :
    h ∈ Ysub Ax D (f * P) ↔ P * h ∈ Ysub Ax D f := by
  rw [mem_Ysub, mem_Ysub, mul_assoc]

/-! ## Step lemmas in a `YG` submodule -/

section Steps
variable {Y : Submodule (ZMod p) (PP p)} {e : ℕ}

theorem yg_mono {e' : ℕ} (G : YG Y e) (h : e' ≤ e) : YG Y e' :=
  ⟨fun x hx u hu => G.absorb x hx u (by omega), fun x hx hc => G.cube x (by omega) hc⟩

/-- Splitting along a premise: `h = h P_L + ∑ U_g (h g)`. -/
theorem y_of_prem (G : YG Y e) {PL h : PP p} {A : Finset (PP p)} {U : PP p → PP p} {Δ d e0 : ℕ}
    (hPL : PL ∈ Y) (hPLd : PL.totalDegree ≤ Δ) (hpref : 1 - PL = ∑ g ∈ A, U g * g)
    (hU : ∀ g ∈ A, (U g).totalDegree + d ≤ Δ) (hAd : ∀ g ∈ A, g.totalDegree ≤ d)
    (hh : h.totalDegree ≤ e0) (hb : e0 + Δ ≤ e) (hg : ∀ g ∈ A, h * g ∈ Y) : h ∈ Y := by
  have e1 : h = h * PL + ∑ g ∈ A, U g * (h * g) := by
    have : h * (1 - PL) = ∑ g ∈ A, U g * (h * g) := by
      rw [hpref, Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring
    linear_combination this
  rw [e1]
  refine Y.add_mem (G.absorb PL hPL h (by omega)) (Y.sum_mem fun g hgA => ?_)
  refine G.absorb _ (hg g hgA) _ ?_
  have := (totalDegree_mul h g).trans (Nat.add_le_add hh (hAd g hgA))
  have := hU g hgA
  omega

/-- `h ⇒ g₃` on the cube and `g₃ ∈ Y` give `h ∈ Y`. -/
theorem y_imp (G : YG Y e) {h g3 : PP p} (h3 : g3 ∈ Y)
    (hs : ∀ a : Assignment, eval (boolPt (F := ZMod p) a) h *
      (1 - eval (boolPt (F := ZMod p) a) g3) = 0)
    (hd : h.totalDegree + g3.totalDegree ≤ e) : h ∈ Y := by
  have e1 : h = h * g3 + h * (1 - g3) := by ring
  rw [e1]
  refine Y.add_mem (G.absorb g3 h3 h (by omega)) (G.cube _ ?_ fun a => ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have : (1 - g3).totalDegree ≤ g3.totalDegree := FDeg.deg_one_sub g3
    omega
  · rw [map_mul, map_sub, map_one]; exact hs a

/-- A cube-vanishing product. -/
theorem y_cube2 (G : YG Y e) {g1 g2 : PP p}
    (hs : ∀ a : Assignment, eval (boolPt (F := ZMod p) a) g1 * eval (boolPt (F := ZMod p) a) g2 = 0)
    (hd : g1.totalDegree + g2.totalDegree ≤ e) : g1 * g2 ∈ Y :=
  G.cube _ ((totalDegree_mul _ _).trans hd) fun a => by rw [map_mul]; exact hs a

/-- Tautology over a list of atoms: if `h ∏ (1 - g) ∈ Y` and every `g ∈ Y` then `h ∈ Y`. -/
theorem y_taut (G : YG Y e) {d : ℕ} : ∀ (gs : List (PP p)) (h : PP p) (e0 : ℕ),
    (∀ g ∈ gs, g ∈ Y) → (∀ g ∈ gs, g.totalDegree ≤ d) → h.totalDegree ≤ e0 →
    e0 + gs.length * d + d ≤ e →
    h * (gs.map fun g => 1 - g).prod ∈ Y → h ∈ Y
  | [], h, _, _, _, _, _, hb => by simpa using hb
  | g :: gs, h, e0, hY, hd, hh, he, hb => by
    have e1 : h = h * g + h * (1 - g) := by ring
    rw [e1]
    refine Y.add_mem (G.absorb g (hY g (by simp)) h ?_) ?_
    · have := hd g (by simp)
      simp only [List.length_cons] at he
      nlinarith
    · refine y_taut G gs (h * (1 - g)) (e0 + d) (fun x hx => hY x (by simp [hx]))
        (fun x hx => hd x (by simp [hx])) ?_ ?_ ?_
      · refine (totalDegree_mul _ _).trans ?_
        have := (FDeg.deg_one_sub g).trans (hd g (by simp))
        omega
      · simp only [List.length_cons] at he; nlinarith
      · simpa [List.map_cons, List.prod_cons, mul_assoc] using hb

end Steps

/-! ## The approximator -/

/-- `∏_{ν < t} (1 - (∑_{g ∈ G} c ν g • g)^(p-1))`: approximately `1` iff all `g ∈ G` vanish. -/
def apx (c : ℕ → PP p → ZMod p) (t : ℕ) (G : Finset (PP p)) : PP p :=
  ∏ ν ∈ Finset.range t, (1 - (∑ g ∈ G, c ν g • g) ^ (p - 1))

theorem apx_empty (c : ℕ → PP p → ZMod p) (t : ℕ) : apx c t (∅ : Finset (PP p)) = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold apx
  refine Finset.prod_eq_one fun ν _ => ?_
  rw [Finset.sum_empty, zero_pow (by omega), sub_zero]

theorem deg_lincomb (c : PP p → ZMod p) (G : Finset (PP p)) {d : ℕ}
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) : (∑ g ∈ G, c g • g).totalDegree ≤ d :=
  (totalDegree_finset_sum _ _).trans (Finset.sup_le fun g hg =>
    (totalDegree_smul_le _ _).trans (hG g hg))

theorem deg_apx (c : ℕ → PP p → ZMod p) (t : ℕ) (G : Finset (PP p)) {d : ℕ}
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) : (apx c t G).totalDegree ≤ t * ((p - 1) * d) := by
  unfold apx
  refine (totalDegree_finset_prod _ _).trans ?_
  calc ∑ ν ∈ Finset.range t, (1 - (∑ g ∈ G, c ν g • g) ^ (p - 1)).totalDegree
      ≤ ∑ _ν ∈ Finset.range t, (p - 1) * d :=
        Finset.sum_le_sum fun ν _ => totalDegree_one_sub_pow_le (deg_lincomb _ G hG) _
    _ = t * ((p - 1) * d) := by simp

theorem vars_apx (c : ℕ → PP p → ZMod p) (t : ℕ) (G : Finset (PP p)) {V : Finset ℕ}
    (hG : ∀ g ∈ G, ∀ v ∈ g.vars, v ∈ V) : ∀ v ∈ (apx c t G).vars, v ∈ V := by
  intro v hv
  unfold apx at hv
  obtain ⟨ν, _, hν⟩ := Finset.mem_biUnion.1
    (vars_prod (s := Finset.range t) (fun ν => (1 - (∑ g ∈ G, c ν g • g) ^ (p - 1) : PP p)) hv)
  have h1 := vars_sub_subset _ hν
  rw [vars_one, Finset.empty_union] at h1
  have h2 := vars_pow _ _ h1
  obtain ⟨g, hg, hvg⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ h2)
  rw [smul_eq_C_mul] at hvg
  have := vars_mul _ _ hvg
  rw [vars_C, Finset.empty_union] at this
  exact hG g hg v this

theorem pow_01 (x : ZMod p) : 1 - x ^ (p - 1) = 0 ∨ 1 - x ^ (p - 1) = 1 := by
  rw [FDeg.pow_ind]; split_ifs <;> simp

theorem prod_01 {ι : Type*} (S : Finset ι) (f : ι → ZMod p) (h : ∀ x ∈ S, f x = 0 ∨ f x = 1) :
    ∏ x ∈ S, f x = 0 ∨ ∏ x ∈ S, f x = 1 := by
  induction S using Finset.induction_on with
  | empty => right; simp
  | insert ν S hν ih =>
    rw [Finset.prod_insert hν]
    rcases h ν (Finset.mem_insert_self _ _) with h1 | h1 <;>
      rcases ih (fun x hx => h x (Finset.mem_insert_of_mem hx)) with h2 | h2 <;>
      simp [h1, h2]

theorem eval_apx_01 (c : ℕ → PP p → ZMod p) (t : ℕ) (G : Finset (PP p)) (a : Assignment) :
    eval (boolPt (F := ZMod p) a) (apx c t G) = 0 ∨ eval (boolPt (F := ZMod p) a) (apx c t G) = 1 := by
  unfold apx
  rw [map_prod]
  refine prod_01 _ _ fun ν _ => ?_
  rw [map_sub, map_one, map_pow]
  exact pow_01 _

/-- If all members vanish, the approximator is exactly `1` (no error in this direction). -/
theorem eval_apx_of_zero (c : ℕ → PP p → ZMod p) (t : ℕ) (G : Finset (PP p)) (a : Assignment)
    (h : ∀ g ∈ G, eval (boolPt (F := ZMod p) a) g = 0) :
    eval (boolPt (F := ZMod p) a) (apx c t G) = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold apx
  rw [map_prod]
  refine Finset.prod_eq_one fun ν _ => ?_
  rw [map_sub, map_one, map_pow, map_sum]
  rw [Finset.sum_eq_zero fun g hg => by rw [smul_eq_C_mul, map_mul, h g hg, mul_zero]]
  rw [zero_pow (by omega), sub_zero]

/-- The prefix identity `1 - apx = ∑ U_g g`. -/
theorem apx_prefix (c : ℕ → PP p → ZMod p) {t d : ℕ} (ht : 1 ≤ t) (G : Finset (PP p))
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) :
    ∃ U : PP p → PP p, (∀ g ∈ G, (U g).totalDegree + d ≤ t * ((p - 1) * d)) ∧
      1 - apx c t G = ∑ g ∈ G, U g * g := by
  obtain ⟨U, hU, he⟩ := prefix_identity G id c ht hG
  exact ⟨U, hU, by simpa [apx] using he⟩

/-! ## Translation of depth one formulas into atoms -/

open FDeg (val sg fv pd VarS)

/-- Key of a conjunction: the indicators "member is false". -/
def keyA (l : List Fm) : Finset (PP p) := (l.map fun ψ => 1 - val p ψ).toFinset

/-- Key of a disjunction in negative position: the indicators "member is true". -/
def keyO (l : List Fm) : Finset (PP p) := (l.map fun ψ => val p ψ).toFinset

/-- Atoms of a formula with a sign, with the layer-1 approximator `ap`. -/
def trA (ap : Finset (PP p) → PP p) : Bool → Fm → List (PP p)
  | s, .var i => [sg s (X i)]
  | s, .neg φ => trA ap (!s) φ
  | true, .and l => [ap (keyA l)]
  | false, .and l => (l.attach.map fun ⟨ψ, _⟩ => trA ap false ψ).flatten
  | true, .or l => (l.attach.map fun ⟨ψ, _⟩ => trA ap true ψ).flatten
  | false, .or l => [ap (keyO l)]
  | s, .mod r l => [sg s (val p (.mod r l))]

section Trans
variable (ap : Finset (PP p) → PP p)

theorem trA_var (s : Bool) (i : ℕ) : trA ap s (.var i) = [sg s (X i)] := by rw [trA]
theorem trA_neg (s : Bool) (φ : Fm) : trA ap s (.neg φ) = trA ap (!s) φ := by rw [trA]
theorem trA_and_true (l : List Fm) : trA ap true (.and l) = [ap (keyA l)] := by rw [trA]
theorem trA_or_false (l : List Fm) : trA ap false (.or l) = [ap (keyO l)] := by rw [trA]
theorem trA_mod (s : Bool) (r : ℕ) (l : List Fm) :
    trA ap s (.mod r l) = [sg s (val p (.mod r l))] := by rw [trA]

theorem mem_trA_and_false (l : List Fm) (g : PP p) :
    g ∈ trA ap false (.and l) ↔ ∃ ψ ∈ l, g ∈ trA ap false ψ := by
  rw [trA]
  have := Fm.attach_map l (trA ap false)
  simp only at this
  rw [this]
  simp [List.mem_flatten]

theorem mem_trA_or_true (l : List Fm) (g : PP p) :
    g ∈ trA ap true (.or l) ↔ ∃ ψ ∈ l, g ∈ trA ap true ψ := by
  rw [trA]
  have := Fm.attach_map l (trA ap true)
  simp only at this
  rw [this]
  simp [List.mem_flatten]

/-- Members of a gate have smaller depth. -/
theorem depth_lt_gate {ψ : Fm} {l : List Fm} (h : ψ ∈ l) :
    ψ.depth < (Fm.and l).depth ∧ ψ.depth < (Fm.or l).depth ∧ ∀ r, ψ.depth < (Fm.mod r l).depth := by
  have key : ψ.depth ≤ (l.map Fm.depth).foldr max 0 :=
    FDeg.le_foldr_max (List.mem_map_of_mem h)
  have ha : ∀ g : List Fm → Fm, (∀ l, (g l).depth = (l.map Fm.depth).foldr max 0 + 1) →
      ψ.depth < (g l).depth := fun g hg => by rw [hg]; omega
  refine ⟨ha Fm.and fun l => ?_, ha Fm.or fun l => ?_, fun r => ha (Fm.mod r) fun l => ?_⟩ <;>
  · rw [Fm.depth]
    have := Fm.attach_map l Fm.depth
    simp only at this
    rw [this]

theorem depth_gate_pos (l : List Fm) (r : ℕ) :
    (Fm.and l).depth ≠ 0 ∧ (Fm.or l).depth ≠ 0 ∧ (Fm.mod r l).depth ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Fm.depth] <;> omega

/-- Depth zero formulas are literals: one exact atom. -/
theorem trA_depth0 : ∀ φ : Fm, φ.depth = 0 → ∀ s, trA ap s φ = [sg s (val p φ)] := by
  refine FDeg.Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i _ s; rw [trA_var, FDeg.val_var]
  · intro φ ih h s
    rw [Fm.depth] at h
    rw [trA_neg, ih h, FDeg.val_neg]
    congr 1
    rw [← FDeg.sg_not_one_sub (!s), Bool.not_not]
  · intro l _ h; exact absurd h (depth_gate_pos l 0).1
  · intro l _ h; exact absurd h (depth_gate_pos l 0).2.1
  · intro r l _ h; exact absurd h (depth_gate_pos l r).2.2

theorem pd_depth0 : ∀ φ : Fm, φ.depth = 0 → pd p φ = 1 := by
  refine FDeg.Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i _; exact FDeg.pd_var i
  · intro φ ih h; rw [Fm.depth] at h; rw [FDeg.pd_neg]; exact ih h
  · intro l _ h; exact absurd h (depth_gate_pos l 0).1
  · intro l _ h; exact absurd h (depth_gate_pos l 0).2.1
  · intro r l _ h; exact absurd h (depth_gate_pos l r).2.2

theorem fv_mem_gate {ψ : Fm} {l : List Fm} (h : ψ ∈ l) :
    fv ψ ⊆ fv (.and l) ∧ fv ψ ⊆ fv (.or l) ∧ ∀ r, fv ψ ⊆ fv (.mod r l) := by
  refine ⟨fun v hv => (FDeg.mem_fv_and l v).2 ⟨ψ, h, hv⟩,
    fun v hv => (FDeg.mem_fv_or l v).2 ⟨ψ, h, hv⟩,
    fun r v hv => (FDeg.mem_fv_mod r l v).2 ⟨ψ, h, hv⟩⟩

/-- `ap` sends sets of degree one indicators over `V` to indicators of degree `≤ d` over `V`. -/
def ApOK (V : Finset ℕ) (d : ℕ) (ap : Finset (PP p) → PP p) : Prop :=
  ∀ G : Finset (PP p), (∀ g ∈ G, PIC.Ind V 1 g) → PIC.Ind V d (ap G)

theorem keyA_ind {V : Finset ℕ} {l : List Fm} (hl : ∀ ψ ∈ l, ψ.depth = 0)
    (hV : ∀ ψ ∈ l, fv ψ ⊆ V) : ∀ g ∈ (keyA l : Finset (PP p)), PIC.Ind V 1 g := by
  intro g hg
  unfold keyA at hg
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
  exact FDeg.ind_sg (le_of_eq (pd_depth0 ψ (hl ψ hψ))) (hV ψ hψ) false

theorem keyO_ind {V : Finset ℕ} {l : List Fm} (hl : ∀ ψ ∈ l, ψ.depth = 0)
    (hV : ∀ ψ ∈ l, fv ψ ⊆ V) : ∀ g ∈ (keyO l : Finset (PP p)), PIC.Ind V 1 g := by
  intro g hg
  unfold keyO at hg
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
  exact FDeg.ind_sg (le_of_eq (pd_depth0 ψ (hl ψ hψ))) (hV ψ hψ) true

/-- Every atom of a depth `≤ 1` formula over `V` is an indicator of degree `≤ d` over `V`. -/
theorem trA_ind {V : Finset ℕ} {d : ℕ} (hap : ApOK V d ap) (hd : p - 1 ≤ d) (hd1 : 1 ≤ d) :
    ∀ φ : Fm, φ.depth ≤ 1 → fv φ ⊆ V → ∀ s, ∀ g ∈ trA ap s φ, PIC.Ind V d g := by
  refine FDeg.Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i _ hV s g hg
    rw [trA_var, List.mem_singleton] at hg
    subst hg
    have := FDeg.ind_sg (p := p) (d := d) (φ := .var i) (by rw [FDeg.pd_var]; exact hd1) hV s
    simpa [FDeg.val_var] using this
  · intro φ ih h hV s g hg
    rw [Fm.depth] at h; rw [FDeg.fv_neg] at hV; rw [trA_neg] at hg
    exact ih h hV _ g hg
  · intro l _ h hV s g hg
    have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).1; omega
    have hlV : ∀ ψ ∈ l, fv ψ ⊆ V := fun ψ hψ => (fv_mem_gate hψ).1.trans hV
    cases s
    · obtain ⟨ψ, hψ, hg⟩ := (mem_trA_and_false ap l g).1 hg
      rw [trA_depth0 ap ψ (hl ψ hψ), List.mem_singleton] at hg
      subst hg
      exact FDeg.ind_sg (le_of_eq (pd_depth0 ψ (hl ψ hψ)) |>.trans hd1) (hlV ψ hψ) false
    · rw [trA_and_true, List.mem_singleton] at hg
      subst hg
      exact hap _ (keyA_ind hl hlV)
  · intro l _ h hV s g hg
    have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).2.1; omega
    have hlV : ∀ ψ ∈ l, fv ψ ⊆ V := fun ψ hψ => (fv_mem_gate hψ).2.1.trans hV
    cases s
    · rw [trA_or_false, List.mem_singleton] at hg
      subst hg
      exact hap _ (keyO_ind hl hlV)
    · obtain ⟨ψ, hψ, hg⟩ := (mem_trA_or_true ap l g).1 hg
      rw [trA_depth0 ap ψ (hl ψ hψ), List.mem_singleton] at hg
      subst hg
      exact FDeg.ind_sg (le_of_eq (pd_depth0 ψ (hl ψ hψ)) |>.trans hd1) (hlV ψ hψ) true
  · intro r l _ h hV s g hg
    have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).2.2 r; omega
    rw [trA_mod, List.mem_singleton] at hg
    subst hg
    refine FDeg.ind_sg ?_ hV s
    have := FDeg.td_mod_le (p := p) s r l 1 (fun ψ hψ => le_of_eq (pd_depth0 ψ (hl ψ hψ)))
    rw [FDeg.td_mod] at this
    omega

/-- Level-1 keys of a formula. -/
def keys : Fm → Finset (Finset (PP p))
  | .var _ => ∅
  | .neg φ => keys φ
  | .and l => {keyA l}
  | .or l => {keyO l}
  | .mod _ _ => ∅

/-- The pair condition for cuts: complementary atoms multiply to a cube-vanishing polynomial or
to a level-1 error `ap G * g`, `g ∈ G`. -/
def PairOK (ap : Finset (PP p) → PP p) (K : Finset (Finset (PP p))) (g1 g2 : PP p) : Prop :=
  (∀ a : Assignment, eval (boolPt (F := ZMod p) a) g1 * eval (boolPt (F := ZMod p) a) g2 = 0) ∨
    ∃ G ∈ K, ∃ g ∈ G, g1 * g2 = ap G * g

theorem PairOK.symm {K : Finset (Finset (PP p))} {g1 g2 : PP p} (h : PairOK ap K g1 g2) :
    PairOK ap K g2 g1 := by
  rcases h with h | ⟨G, hG, g, hg, e⟩
  · exact Or.inl fun a => by rw [mul_comm]; exact h a
  · exact Or.inr ⟨G, hG, g, hg, by rw [mul_comm, e]⟩

theorem eval_sg_mul (a : Assignment) (v : PP p)
    (hv : eval (boolPt (F := ZMod p) a) v = 0 ∨ eval (boolPt (F := ZMod p) a) v = 1) :
    eval (boolPt (F := ZMod p) a) (sg true v) * eval (boolPt (F := ZMod p) a) (sg false v) = 0 := by
  simp only [FDeg.sg, if_true, Bool.false_eq_true, if_false, map_sub, map_one]
  rcases hv with h | h <;> rw [h] <;> ring

theorem eval_val_01 (a : Assignment) (φ : Fm) :
    eval (boolPt (F := ZMod p) a) (val p φ) = 0 ∨ eval (boolPt (F := ZMod p) a) (val p φ) = 1 := by
  rw [FDeg.eval_val]; unfold FDeg.tv; split_ifs <;> simp

/-- **Cut pairs.** -/
theorem trA_pair : ∀ φ : Fm, φ.depth ≤ 1 → ∀ g1 ∈ trA ap true φ, ∀ g2 ∈ trA ap false φ,
    PairOK ap (keys φ) g1 g2 := by
  refine FDeg.Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i _ g1 h1 g2 h2
    rw [trA_var, List.mem_singleton] at h1 h2
    subst h1; subst h2
    refine Or.inl fun a => ?_
    have := eval_sg_mul a (X i : PP p) (by
      have := eval_val_01 (p := p) a (.var i); rwa [FDeg.val_var] at this)
    exact this
  · intro φ ih h g1 h1 g2 h2
    rw [Fm.depth] at h
    rw [trA_neg] at h1 h2
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    have : keys (p := p) (.neg φ) = keys φ := by rw [keys]
    rw [this]
    exact (ih h g2 h2 g1 h1).symm
  · intro l _ h g1 h1 g2 h2
    have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).1; omega
    rw [trA_and_true, List.mem_singleton] at h1
    obtain ⟨ψ, hψ, h2⟩ := (mem_trA_and_false ap l g2).1 h2
    rw [trA_depth0 ap ψ (hl ψ hψ), List.mem_singleton] at h2
    subst h1; subst h2
    refine Or.inr ⟨keyA l, by rw [keys]; exact Finset.mem_singleton_self _, sg false (val p ψ), ?_, rfl⟩
    unfold keyA; rw [List.mem_toFinset]; exact List.mem_map.2 ⟨ψ, hψ, rfl⟩
  · intro l _ h g1 h1 g2 h2
    have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).2.1; omega
    rw [trA_or_false, List.mem_singleton] at h2
    obtain ⟨ψ, hψ, h1⟩ := (mem_trA_or_true ap l g1).1 h1
    rw [trA_depth0 ap ψ (hl ψ hψ), List.mem_singleton] at h1
    subst h1; subst h2
    refine Or.inr ⟨keyO l, by rw [keys]; exact Finset.mem_singleton_self _, sg true (val p ψ), ?_,
      by ring⟩
    unfold keyO; rw [List.mem_toFinset]; exact List.mem_map.2 ⟨ψ, hψ, rfl⟩
  · intro r l _ _ g1 h1 g2 h2
    rw [trA_mod, List.mem_singleton] at h1 h2
    subst h1; subst h2
    exact Or.inl fun a => eval_sg_mul a _ (eval_val_01 a _)

end Trans

/-! ## More facts about atoms -/

section Atoms
variable (ap : Finset (PP p) → PP p)

/-- `ap` satisfies the prefix identity with multipliers of degree `≤ d - 1`. -/
def ApPre (d : ℕ) (ap : Finset (PP p) → PP p) : Prop :=
  ∀ G : Finset (PP p), (∀ g ∈ G, g.totalDegree ≤ 1) →
    ∃ U : PP p → PP p, (∀ g ∈ G, (U g).totalDegree + 1 ≤ d) ∧ 1 - ap G = ∑ g ∈ G, U g * g

theorem ap_empty {d : ℕ} {ap : Finset (PP p) → PP p} (h : ApPre d ap) : ap ∅ = 1 := by
  obtain ⟨U, _, e⟩ := h ∅ (by simp)
  rw [Finset.sum_empty, sub_eq_zero] at e
  exact e.symm

theorem keyA_nil : (keyA [] : Finset (PP p)) = ∅ := by simp [keyA]
theorem keyO_nil : (keyO [] : Finset (PP p)) = ∅ := by simp [keyO]

theorem deg_sg_le (s : Bool) {v : PP p} {d : ℕ} (h : v.totalDegree ≤ d) : (sg s v).totalDegree ≤ d := by
  cases s
  · exact (FDeg.deg_one_sub v).trans h
  · simpa [FDeg.sg] using h

theorem deg_val_depth0 {ψ : Fm} (h : ψ.depth = 0) : (val p ψ).totalDegree ≤ 1 :=
  (FDeg.deg_val ψ).trans (le_of_eq (pd_depth0 ψ h))

theorem keys_ind {V : Finset ℕ} : ∀ φ : Fm, φ.depth ≤ 1 → fv φ ⊆ V →
    ∀ G ∈ (keys φ : Finset (Finset (PP p))), ∀ g ∈ G, PIC.Ind V 1 g := by
  refine FDeg.Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i _ _ G hG; rw [keys] at hG; simp at hG
  · intro φ ih h hV G hG
    rw [Fm.depth] at h; rw [FDeg.fv_neg] at hV; rw [keys] at hG
    exact ih h hV G hG
  · intro l _ h hV G hG
    rw [keys, Finset.mem_singleton] at hG; subst hG
    exact keyA_ind (fun ψ hψ => by have := (depth_lt_gate hψ).1; omega)
      (fun ψ hψ => (fv_mem_gate hψ).1.trans hV)
  · intro l _ h hV G hG
    rw [keys, Finset.mem_singleton] at hG; subst hG
    exact keyO_ind (fun ψ hψ => by have := (depth_lt_gate hψ).2.1; omega)
      (fun ψ hψ => (fv_mem_gate hψ).2.1.trans hV)
  · intro r l _ _ _ G hG; rw [keys] at hG; simp at hG

theorem card_keys_le : ∀ φ : Fm, (keys φ : Finset (Finset (PP p))).card ≤ 1 := by
  refine FDeg.Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i; rw [keys]; simp
  · intro φ ih; rw [keys]; exact ih
  · intro l _; rw [keys]; simp
  · intro l _; rw [keys]; simp
  · intro r l _; rw [keys]; simp

/-- The identity axiom `φ ⊢ φ`: the atoms of both signs cover the cube. -/
theorem trA_cover {Y : Submodule (ZMod p) (PP p)} {e d : ℕ} (hpre : ApPre d ap) (G : YG Y e)
    (hde : d + 1 ≤ e) : ∀ φ : Fm, φ.depth ≤ 1 → (∀ g ∈ trA ap true φ, g ∈ Y) →
      (∀ g ∈ trA ap false φ, g ∈ Y) → (1 : PP p) ∈ Y := by
  have exact2 : ∀ v : PP p, sg true v ∈ Y → sg false v ∈ Y → (1 : PP p) ∈ Y := by
    intro v h1 h2
    have := Y.add_mem h1 h2
    simpa [FDeg.sg] using this
  refine FDeg.Fm_ind ?_ ?_ ?_ ?_ ?_
  · intro i _ h1 h2
    rw [trA_var] at h1 h2
    exact exact2 (X i) (h1 _ (by simp)) (h2 _ (by simp))
  · intro φ ih h h1 h2
    rw [Fm.depth] at h
    rw [trA_neg] at h1 h2
    exact ih h h2 h1
  · intro l _ h h1 h2
    have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).1; omega
    rw [trA_and_true] at h1
    have hK : ∀ g ∈ (keyA l : Finset (PP p)), g ∈ Y ∧ g.totalDegree ≤ 1 := by
      intro g hg
      unfold keyA at hg
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
      refine ⟨h2 _ ((mem_trA_and_false ap l _).2 ⟨ψ, hψ, ?_⟩), ?_⟩
      · rw [trA_depth0 ap ψ (hl ψ hψ)]; simp [FDeg.sg]
      · exact (FDeg.deg_one_sub _).trans (deg_val_depth0 (hl ψ hψ))
    obtain ⟨U, hU, e⟩ := hpre (keyA l) fun g hg => (hK g hg).2
    have e1 : (1 : PP p) = ap (keyA l) + ∑ g ∈ keyA l, U g * g := by rw [← e]; ring
    rw [e1]
    refine Y.add_mem (h1 _ (by simp)) (Y.sum_mem fun g hg => G.absorb g (hK g hg).1 _ ?_)
    have := hU g hg; have := (hK g hg).2; omega
  · intro l _ h h1 h2
    have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).2.1; omega
    rw [trA_or_false] at h2
    have hK : ∀ g ∈ (keyO l : Finset (PP p)), g ∈ Y ∧ g.totalDegree ≤ 1 := by
      intro g hg
      unfold keyO at hg
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
      refine ⟨h1 _ ((mem_trA_or_true ap l _).2 ⟨ψ, hψ, ?_⟩), deg_val_depth0 (hl ψ hψ)⟩
      rw [trA_depth0 ap ψ (hl ψ hψ)]; simp [FDeg.sg]
    obtain ⟨U, hU, e⟩ := hpre (keyO l) fun g hg => (hK g hg).2
    have e1 : (1 : PP p) = ap (keyO l) + ∑ g ∈ keyO l, U g * g := by rw [← e]; ring
    rw [e1]
    refine Y.add_mem (h2 _ (by simp)) (Y.sum_mem fun g hg => G.absorb g (hK g hg).1 _ ?_)
    have := hU g hg; have := (hK g hg).2; omega
  · intro r l _ _ h1 h2
    rw [trA_mod] at h1 h2
    exact exact2 (val p (.mod r l)) (h1 _ (by simp)) (h2 _ (by simp))

/-- Exact formulas: literals and `MOD_p` gates. -/
def IsEx (φ : Fm) : Prop := φ.depth = 0 ∨ ∃ r l, φ = .mod r l

theorem trA_exact {φ : Fm} (h : IsEx φ) (s : Bool) : trA ap s φ = [sg s (val p φ)] := by
  rcases h with h | ⟨r, l, rfl⟩
  · exact trA_depth0 ap φ h s
  · exact trA_mod ap s r l

theorem deg_val_exact {d : ℕ} (hd : p - 1 ≤ d) (hd1 : 1 ≤ d) {φ : Fm} (h1 : φ.depth ≤ 1)
    (h : IsEx φ) : (val p φ).totalDegree ≤ d := by
  rcases h with h | ⟨r, l, rfl⟩
  · exact (deg_val_depth0 h).trans hd1
  · have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).2.2 r; omega
    have := FDeg.td_mod_le (p := p) true r l 1 (fun ψ hψ => le_of_eq (pd_depth0 ψ (hl ψ hψ)))
    rw [FDeg.td_mod] at this
    exact (FDeg.deg_val _).trans (by omega)

end Atoms

/-! ## Sequents -/

/-- The atoms of a sequent. -/
def atomsS (ap : Finset (PP p) → PP p) (S : Seq) : Finset (PP p) :=
  (S.1.flatMap (trA ap false) ++ S.2.flatMap (trA ap true)).toFinset

theorem mem_atomsS {ap : Finset (PP p) → PP p} {S : Seq} {g : PP p} :
    g ∈ atomsS ap S ↔ (∃ φ ∈ S.1, g ∈ trA ap false φ) ∨ (∃ φ ∈ S.2, g ∈ trA ap true φ) := by
  simp [atomsS, List.mem_flatMap]

theorem atomsS_left {ap : Finset (PP p) → PP p} {S : Seq} {φ : Fm} {g : PP p} (hφ : φ ∈ S.1)
    (hg : g ∈ trA ap false φ) : g ∈ atomsS ap S := mem_atomsS.2 (Or.inl ⟨φ, hφ, hg⟩)

theorem atomsS_right {ap : Finset (PP p) → PP p} {S : Seq} {φ : Fm} {g : PP p} (hφ : φ ∈ S.2)
    (hg : g ∈ trA ap true φ) : g ∈ atomsS ap S := mem_atomsS.2 (Or.inr ⟨φ, hφ, hg⟩)

theorem atomsS_sub {ap : Finset (PP p) → PP p} {S T : Seq}
    (h1 : ∀ φ ∈ T.1, ∀ g ∈ trA ap false φ, g ∈ atomsS ap S)
    (h2 : ∀ φ ∈ T.2, ∀ g ∈ trA ap true φ, g ∈ atomsS ap S) : atomsS ap T ⊆ atomsS ap S := by
  intro g hg
  rcases mem_atomsS.1 hg with ⟨φ, hφ, hg⟩ | ⟨φ, hφ, hg⟩
  · exact h1 φ hφ g hg
  · exact h2 φ hφ g hg

/-- The line polynomial (layer 2). -/
def PS (ap : Finset (PP p) → PP p) (c2 : Finset (PP p) → ℕ → PP p → ZMod p) (t2 : ℕ) (S : Seq) :
    PP p :=
  apx (c2 (atomsS ap S)) t2 (atomsS ap S)

theorem PS_empty (ap : Finset (PP p) → PP p) (c2 : Finset (PP p) → ℕ → PP p → ZMod p) (t2 : ℕ) :
    PS ap c2 t2 (([], []) : Seq) = 1 := by
  unfold PS
  have : atomsS ap (([], []) : Seq) = ∅ := by simp [atomsS]
  rw [this, apx_empty]

theorem deg_list_prod_le {d : ℕ} : ∀ (gs : List (PP p)), (∀ g ∈ gs, g.totalDegree ≤ d) →
    gs.prod.totalDegree ≤ gs.length * d
  | [], _ => by simp
  | g :: gs, h => by
    rw [List.prod_cons, List.length_cons]
    refine (totalDegree_mul _ _).trans ?_
    have := h g (by simp)
    have := deg_list_prod_le gs (fun x hx => h x (by simp [hx]))
    nlinarith

/-! ## The simulation -/

/-- Hypotheses of the simulation. -/
structure SimH (Φ : CNF) (V : Finset ℕ) (D K d Δ w : ℕ) (ap : Finset (PP p) → PP p)
    (c2 : Finset (PP p) → ℕ → PP p → ZMod p) (t2 : ℕ) (f : PP p) (L : List Seq) : Prop where
  hD : 2 ≤ D
  hf : f.totalDegree ≤ K
  hd1 : 1 ≤ d
  hdp : p - 1 ≤ d
  ht2 : 1 ≤ t2
  hΔ : t2 * ((p - 1) * d) ≤ Δ
  hb : K + 2 * Δ + 4 * d + w ≤ D
  hw : ∀ C ∈ Φ, C.card ≤ w
  aok : ApOK V d ap
  apre : ApPre d ap
  dep : ∀ S ∈ L, ∀ φ ∈ S.1 ++ S.2, φ.depth ≤ 1
  var : ∀ S ∈ L, VarS V S
  e1 : ∀ S ∈ L, ∀ φ ∈ S.1 ++ S.2, ∀ G ∈ keys φ, ∀ g ∈ G, f * (ap G * g) ∈ CD (cnfAx Φ) D
  e2 : ∀ S ∈ L, ∀ g ∈ atomsS ap S, f * (PS ap c2 t2 S * g) ∈ CD (cnfAx Φ) D

section Sim
variable {Φ : CNF} {V : Finset ℕ} {D K d Δ w : ℕ} {ap : Finset (PP p) → PP p}
  {c2 : Finset (PP p) → ℕ → PP p → ZMod p} {t2 : ℕ} {f : PP p} {L : List Seq}

theorem atomsS_ind (hap : ApOK V d ap) (hdp : p - 1 ≤ d) (hd1 : 1 ≤ d) {S : Seq}
    (hdep : ∀ φ ∈ S.1 ++ S.2, φ.depth ≤ 1) (hvar : VarS V S) :
    ∀ g ∈ atomsS ap S, PIC.Ind V d g := by
  intro g hg
  rcases mem_atomsS.1 hg with ⟨φ, hφ, hg⟩ | ⟨φ, hφ, hg⟩
  · exact trA_ind ap hap hdp hd1 φ (hdep φ (by simp [hφ])) (hvar φ (by simp [hφ])) false g hg
  · exact trA_ind ap hap hdp hd1 φ (hdep φ (by simp [hφ])) (hvar φ (by simp [hφ])) true g hg

theorem SimH.atom_ind (H : SimH Φ V D K d Δ w ap c2 t2 f L) {S : Seq} (hS : S ∈ L) :
    ∀ g ∈ atomsS ap S, PIC.Ind V d g :=
  atomsS_ind H.aok H.hdp H.hd1 (H.dep S hS) (H.var S hS)

theorem SimH.deg_PS (H : SimH Φ V D K d Δ w ap c2 t2 f L) {S : Seq} (hS : S ∈ L) :
    (PS ap c2 t2 S).totalDegree ≤ Δ :=
  (deg_apx _ _ _ fun g hg => (H.atom_ind hS g hg).deg).trans H.hΔ

theorem SimH.fml_ind (H : SimH Φ V D K d Δ w ap c2 t2 f L) {S : Seq} (hS : S ∈ L) {φ : Fm}
    (hφ : φ ∈ S.1 ++ S.2) (s : Bool) : ∀ g ∈ trA ap s φ, PIC.Ind V d g :=
  trA_ind ap H.aok H.hdp H.hd1 φ (H.dep S hS φ hφ) (H.var S hS φ hφ) s

/-- **One step**: every `FStep` inference preserves `f P_S ∈ C_D`. -/
theorem sim_step (H : SimH Φ V D K d Δ w ap c2 t2 f L) {prev : List Seq} {S : Seq} (hS : S ∈ L)
    (hprev : ∀ T ∈ prev, T ∈ L) (hIH : ∀ T ∈ prev, f * PS ap c2 t2 T ∈ CD (cnfAx Φ) D)
    (hstep : FStep p Φ prev S) : f * PS ap c2 t2 S ∈ CD (cnfAx Φ) D := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hb := H.hb
  have hd1 := H.hd1
  set Ax := cnfAx (F := ZMod p) Φ
  set P := PS ap c2 t2 S with hPdef
  have hPd : P.totalDegree ≤ Δ := H.deg_PS hS
  set Y := Ysub Ax D (f * P) with hYdef
  set e := D - (K + Δ) with he
  have G : YG Y e := yg_Ysub H.hD ((totalDegree_mul _ _).trans (Nat.add_le_add H.hf hPd))
  suffices h1 : (1 : PP p) ∈ Y by rw [mem_Ysub, mul_one] at h1; exact h1
  have hatom : ∀ g ∈ atomsS ap S, g ∈ Y := fun g hg => by
    rw [mem_Ysub, mul_assoc]; exact H.e2 S hS g hg
  have hprem : ∀ T ∈ prev, PS ap c2 t2 T ∈ Y := fun T hT => by
    rw [mem_Ysub, show f * P * PS ap c2 t2 T = P * (f * PS ap c2 t2 T) by ring]
    refine cd_mul (hIH T hT) ?_
    have := (totalDegree_mul f (PS ap c2 t2 T)).trans
      (Nat.add_le_add H.hf (H.deg_PS (hprev T hT)))
    omega
  have herr : ∀ T ∈ L, ∀ φ ∈ T.1 ++ T.2, ∀ Gk ∈ keys φ, ∀ g ∈ Gk, ap Gk * g ∈ Y := by
    intro T hT φ hφ Gk hGk g hg
    rw [mem_Ysub, show f * P * (ap Gk * g) = P * (f * (ap Gk * g)) by ring]
    refine cd_mul (H.e1 T hT φ hφ Gk hGk g hg) ?_
    have hK := keys_ind φ (H.dep T hT φ hφ) (H.var T hT φ hφ) Gk hGk
    have h1 := (H.aok Gk hK).deg
    have h2 := (hK g hg).deg
    have := (totalDegree_mul f (ap Gk * g)).trans (Nat.add_le_add H.hf
      ((totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)))
    omega
  have hsplit : ∀ T ∈ prev, ∀ h : PP p, h.totalDegree ≤ d →
      (∀ g ∈ atomsS ap T, h * g ∈ Y) → h ∈ Y := by
    intro T hT h hh hg
    have hTL := hprev T hT
    obtain ⟨U, hU, hpre⟩ := apx_prefix (c2 (atomsS ap T)) H.ht2 (atomsS ap T)
      (fun g hg => (H.atom_ind hTL g hg).deg)
    exact y_of_prem G (hprem T hT) (H.deg_PS hTL) hpre (fun g hg => (hU g hg).trans H.hΔ)
      (fun g hg => (H.atom_ind hTL g hg).deg) hh (by omega) hg
  have hab : ∀ g ∈ Y, ∀ h : PP p, g.totalDegree ≤ d → h.totalDegree ≤ d → h * g ∈ Y :=
    fun g hg h h1 h2 => G.absorb g hg h (by omega)
  have hone : ∀ T ∈ prev, (∀ g ∈ atomsS ap T, g ∈ Y) → (1 : PP p) ∈ Y := fun T hT h =>
    hsplit T hT 1 (by simp) fun g hg => by rw [one_mul]; exact h g hg
  have hsub : ∀ T ∈ prev, atomsS ap T ⊆ atomsS ap S → (1 : PP p) ∈ Y := fun T hT h =>
    hone T hT fun g hg => hatom g (h hg)
  have hSdep := H.dep S hS
  -- exact zero premise sequents
  have hexact : (∀ φ ∈ S.1 ++ S.2, IsEx φ) → S.1.length + S.2.length ≤ 3 →
      (∀ a, SeqSat p a S) → (1 : PP p) ∈ Y := by
    intro hex hlen hsat
    set gs : List (PP p) := S.1.map (fun φ => sg false (val p φ)) ++
      S.2.map (fun φ => sg true (val p φ)) with hgs
    have hdeg : ∀ φ ∈ S.1 ++ S.2, (val p φ).totalDegree ≤ d := fun φ hφ =>
      deg_val_exact H.hdp H.hd1 (hSdep φ hφ) (hex φ hφ)
    have hgY : ∀ g ∈ gs, g ∈ Y := by
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hg
        exact hatom _ (atomsS_left hφ (by rw [trA_exact ap (hex φ (by simp [hφ]))]; simp))
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hg
        exact hatom _ (atomsS_right hφ (by rw [trA_exact ap (hex φ (by simp [hφ]))]; simp))
    have hgd : ∀ g ∈ gs, g.totalDegree ≤ d := by
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hg
        exact deg_sg_le false (hdeg φ (by simp [hφ]))
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hg
        exact deg_sg_le true (hdeg φ (by simp [hφ]))
    have hglen : gs.length ≤ 3 := by simp [hgs]; omega
    refine y_taut G gs 1 0 hgY hgd (by simp) ?_ ?_
    · have : gs.length * d ≤ 3 * d := Nat.mul_le_mul_right _ hglen
      omega
    · rw [one_mul]
      refine G.cube _ ?_ fun a => ?_
      · refine (deg_list_prod_le (d := d) _ fun x hx => ?_).trans ?_
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
          exact (FDeg.deg_one_sub g).trans (hgd g hg)
        · rw [List.length_map]
          have : gs.length * d ≤ 3 * d := Nat.mul_le_mul_right _ hglen
          omega
      · rw [map_list_prod]
        apply List.prod_eq_zero
        rw [List.map_map, List.mem_map]
        by_cases hall : ∀ φ ∈ S.1, φ.eval p a = true
        · obtain ⟨φ, hφ, hv⟩ := hsat a hall
          refine ⟨sg true (val p φ), List.mem_append_right _ (List.mem_map.2 ⟨φ, hφ, rfl⟩), ?_⟩
          simp only [Function.comp, map_sub, map_one]
          rw [FDeg.eval_sg_val, if_pos hv, sub_self]
        · push_neg at hall
          obtain ⟨φ, hφ, hv⟩ := hall
          refine ⟨sg false (val p φ), List.mem_append_left _ (List.mem_map.2 ⟨φ, hφ, rfl⟩), ?_⟩
          simp only [Function.comp, map_sub, map_one]
          rw [FDeg.eval_sg_val, if_pos (by simpa using hv), sub_self]
  have hsound : ∀ T : Seq, FStep p ∅ [] T → ∀ a, SeqSat p a T := fun T hT a =>
    fstep_sound (by omega) (fun C hC => absurd hC (Finset.notMem_empty C)) (by simp) hT
  rcases hstep with ⟨C, hC, rfl⟩ | ⟨φ, rfl⟩ | rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ |
      ⟨r, s, φ, l, hrs, rfl⟩ | ⟨r, φ, l, rfl⟩ | ⟨r, s, φ, l, hrs, rfl⟩ | ⟨r, φ, l, rfl⟩ |
      ⟨T, hT, h1, h2⟩ | ⟨φ, h1, h2⟩ |
      ⟨φ, Γ, Δ', rfl, h1⟩ | ⟨φ, Γ, Δ', rfl, h1⟩ | ⟨l, Γ, Δ', φ, hφ, rfl, h1⟩ | ⟨l, Γ, Δ', rfl, h1⟩ |
      ⟨l, Γ, Δ', rfl, h1⟩ | ⟨l, Γ, Δ', φ, hφ, rfl, h1⟩
  · -- input clause
    have hlit : ∀ l : Literal, (litFm l).depth = 0 := by
      intro l; unfold litFm; split_ifs <;> simp [Fm.depth]
    set gs : List (PP p) := C.toList.map (fun l => val p (litFm l)) with hgs
    have hmem : ∀ l ∈ C, val p (litFm l) ∈ atomsS ap (([], [clauseFm C]) : Seq) := by
      intro l hl
      refine atomsS_right (φ := clauseFm C) (by simp) ?_
      unfold clauseFm
      refine (mem_trA_or_true ap _ _).2
        ⟨litFm l, List.mem_map.2 ⟨l, Finset.mem_toList.2 hl, rfl⟩, ?_⟩
      rw [trA_depth0 ap _ (hlit l)]; simp [FDeg.sg]
    have hgY : ∀ g ∈ gs, g ∈ Y := by
      intro g hg; obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact hatom _ (hmem l (Finset.mem_toList.1 hl))
    have hgd : ∀ g ∈ gs, g.totalDegree ≤ 1 := by
      intro g hg; obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact deg_val_depth0 (hlit l)
    have hCw := H.hw C hC
    have hlen : gs.length = C.card := by simp [hgs]
    refine y_taut G gs 1 0 hgY hgd (by simp) (by rw [hlen]; omega) ?_
    have hprod : (gs.map fun g => 1 - g).prod = clausePoly C := by
      rw [hgs, List.map_map]
      unfold clausePoly
      rw [← Finset.prod_map_toList]
      congr 1
      apply List.map_congr_left
      intro l _
      simp only [Function.comp]
      unfold litFm litPoly
      by_cases h : l.pos <;> simp [h, FDeg.val_var, FDeg.val_neg]
    have hdc : (clausePoly C : PP p).totalDegree ≤ C.card := by
      unfold clausePoly
      refine (totalDegree_finset_prod _ _).trans ?_
      calc ∑ l ∈ C, (litPoly l : PP p).totalDegree ≤ ∑ _l ∈ C, 1 :=
            Finset.sum_le_sum fun l _ => totalDegree_litPoly l
        _ = C.card := by simp
    rw [one_mul, hprod, mem_Ysub]
    have hcd : (clausePoly C : PP p) ∈ CD Ax D :=
      mem_CD_of_pcd (PCD.ax ⟨C, hC, rfl⟩ (by omega))
    refine cd_mul hcd ?_
    have := (totalDegree_mul f P).trans (Nat.add_le_add H.hf hPd)
    omega
  · -- identity
    exact trA_cover ap H.apre G (by omega) φ (hSdep φ (by simp))
      (fun g hg => hatom g (atomsS_right (by simp) hg))
      (fun g hg => hatom g (atomsS_left (by simp) hg))
  · -- ⊢ AND()
    have : (1 : PP p) ∈ atomsS ap (([], [Fm.and []]) : Seq) :=
      atomsS_right (φ := .and []) (by simp) (by rw [trA_and_true, keyA_nil, ap_empty H.apre]; simp)
    exact hatom _ this
  · -- OR() ⊢
    have : (1 : PP p) ∈ atomsS ap (([Fm.or []], []) : Seq) :=
      atomsS_left (φ := .or []) (by simp) (by rw [trA_or_false, keyO_nil, ap_empty H.apre]; simp)
    exact hatom _ this
  · exact hexact (by simp [IsEx]) (by simp)
      (hsound _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))))
  · exact hexact (by simp [IsEx]) (by simp)
      (hsound _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))))))
  · have hφ0 : φ.depth = 0 := by
      have := (depth_lt_gate (List.mem_cons_self (a := φ) (l := l))).2.2 r
      have := hSdep (.mod r (φ :: l)) (by simp); omega
    exact hexact (by intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl | rfl <;> simp [IsEx, hφ0])
      (by simp)
      (hsound _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨r, s, φ, l, hrs, rfl⟩))))))))
  · have hφ0 : φ.depth = 0 := by
      have := (depth_lt_gate (List.mem_cons_self (a := φ) (l := l))).2.2 r
      have := hSdep (.mod r (φ :: l)) (by simp); omega
    exact hexact (by intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl | rfl <;> simp [IsEx, hφ0])
      (by simp)
      (hsound _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨r, φ, l, rfl⟩)))))))))
  · have hφ0 : φ.depth = 0 := by
      have := (depth_lt_gate (List.mem_cons_self (a := φ) (l := l))).2.2 r
      have := hSdep (.mod r (φ :: l)) (by simp); omega
    exact hexact (by intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl | rfl <;> simp [IsEx, hφ0])
      (by simp)
      (hsound _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨r, s, φ, l, hrs, rfl⟩))))))))))
  · have hφ0 : φ.depth = 0 := by
      have := (depth_lt_gate (List.mem_cons_self (a := φ) (l := l))).2.2 r
      have := hSdep (.mod r (φ :: l)) (by simp); omega
    exact hexact (by intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl | rfl <;> simp [IsEx, hφ0])
      (by simp)
      (hsound _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨r, φ, l, rfl⟩)))))))))))
  · -- weakening
    exact hsub T hT (atomsS_sub (fun ψ hψ g hg => atomsS_left (h1 hψ) hg)
      (fun ψ hψ g hg => atomsS_right (h2 hψ) hg))
  · -- cut
    have hT1 := hprev _ h1
    have hT2 := hprev _ h2
    refine hone _ h1 fun g1 hg1 => ?_
    rcases mem_atomsS.1 hg1 with ⟨ψ, hψ, hg⟩ | ⟨ψ, hψ, hg⟩
    · exact hatom g1 (atomsS_left hψ hg)
    · rcases List.mem_cons.1 hψ with rfl | hψ
      · have hφL : ψ ∈ (S.1, ψ :: S.2).1 ++ (S.1, ψ :: S.2).2 := by simp
        have hd1' := (H.fml_ind hT1 hφL true g1 hg).deg
        refine hsplit _ h2 g1 hd1' fun g2 hg2 => ?_
        rcases mem_atomsS.1 hg2 with ⟨χ, hχ, hg'⟩ | ⟨χ, hχ, hg'⟩
        · rcases List.mem_cons.1 hχ with rfl | hχ
          · have hd2' := (H.fml_ind hT1 hφL false g2 hg').deg
            rcases trA_pair ap χ (H.dep _ hT1 χ hφL) g1 hg g2 hg' with hc | ⟨Gk, hGk, g, hg0, e0⟩
            · exact y_cube2 G hc (by omega)
            · rw [e0]; exact herr _ hT1 χ hφL Gk hGk g hg0
          · exact hab g2 (hatom g2 (atomsS_left hχ hg'))
              g1 (H.atom_ind hS g2 (atomsS_left hχ hg')).deg hd1'
        · exact hab g2 (hatom g2 (atomsS_right hχ hg'))
            g1 (H.atom_ind hS g2 (atomsS_right hχ hg')).deg hd1'
      · exact hatom g1 (atomsS_right hψ hg)
  · -- ¬ left
    refine hsub _ h1 (atomsS_sub (fun ψ hψ g hg => atomsS_left (by simp [hψ]) hg) ?_)
    intro ψ hψ g hg
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact atomsS_left (φ := .neg ψ) (by simp) (by rw [trA_neg]; simpa using hg)
    · exact atomsS_right hψ hg
  · -- ¬ right
    refine hsub _ h1 (atomsS_sub ?_ fun ψ hψ g hg => atomsS_right (by simp [hψ]) hg)
    intro ψ hψ g hg
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact atomsS_right (φ := .neg ψ) (by simp) (by rw [trA_neg]; simpa using hg)
    · exact atomsS_left hψ hg
  · -- AND left
    refine hsub _ h1 (atomsS_sub ?_ fun ψ hψ g hg => atomsS_right hψ hg)
    intro ψ hψ g hg
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact atomsS_left (φ := .and l) (by simp) ((mem_trA_and_false ap l g).2 ⟨ψ, hφ, hg⟩)
    · exact atomsS_left (by simp [hψ]) hg
  · -- AND right
    have hand := hSdep (.and l) (by simp)
    have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).1; omega
    have hK : ∀ g ∈ (keyA l : Finset (PP p)), g ∈ Y ∧ g.totalDegree ≤ 1 := by
      intro g hg
      unfold keyA at hg
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
      have hdeg : (1 - val p ψ).totalDegree ≤ 1 :=
        (FDeg.deg_one_sub _).trans (deg_val_depth0 (hl ψ hψ))
      refine ⟨hsplit _ (h1 ψ hψ) _ (hdeg.trans hd1) fun g' hg' => ?_, hdeg⟩
      rcases mem_atomsS.1 hg' with ⟨χ, hχ, hg''⟩ | ⟨χ, hχ, hg''⟩
      · exact hab g' (hatom g' (atomsS_left hχ hg'')) _
          (H.atom_ind hS g' (atomsS_left hχ hg'')).deg (hdeg.trans hd1)
      · rcases List.mem_cons.1 hχ with hχe | hχ
        · subst hχe
          rw [trA_depth0 ap _ (hl χ hψ), List.mem_singleton] at hg''
          subst hg''
          refine y_cube2 G (fun a => ?_) ?_
          · rcases eval_val_01 (p := p) a χ with h | h <;> simp [FDeg.sg, h]
          · have := deg_val_depth0 (p := p) (hl χ hψ)
            have := deg_sg_le (p := p) true this
            omega
        · have hm : g' ∈ atomsS ap (Γ, Fm.and l :: Δ') := atomsS_right (by simp [hχ]) hg''
          exact hab g' (hatom g' hm) _ (H.atom_ind hS g' hm).deg (hdeg.trans hd1)
    obtain ⟨U, hU, e0⟩ := H.apre (keyA l) fun g hg => (hK g hg).2
    have e1 : (1 : PP p) = ap (keyA l) + ∑ g ∈ keyA l, U g * g := by rw [← e0]; ring
    rw [e1]
    refine Y.add_mem (hatom _ (atomsS_right (φ := .and l) (by simp) (by rw [trA_and_true]; simp)))
      (Y.sum_mem fun g hg => G.absorb g (hK g hg).1 _ ?_)
    have := hU g hg; have := (hK g hg).2; omega
  · -- OR left
    have hor := hSdep (.or l) (by simp)
    have hl : ∀ ψ ∈ l, ψ.depth = 0 := fun ψ hψ => by have := (depth_lt_gate hψ).2.1; omega
    have hK : ∀ g ∈ (keyO l : Finset (PP p)), g ∈ Y ∧ g.totalDegree ≤ 1 := by
      intro g hg
      unfold keyO at hg
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
      have hdeg : (val p ψ).totalDegree ≤ 1 := deg_val_depth0 (hl ψ hψ)
      refine ⟨hsplit _ (h1 ψ hψ) _ (hdeg.trans hd1) fun g' hg' => ?_, hdeg⟩
      rcases mem_atomsS.1 hg' with ⟨χ, hχ, hg''⟩ | ⟨χ, hχ, hg''⟩
      · rcases List.mem_cons.1 hχ with hχe | hχ
        · subst hχe
          rw [trA_depth0 ap _ (hl χ hψ), List.mem_singleton] at hg''
          subst hg''
          refine y_cube2 G (fun a => ?_) ?_
          · rcases eval_val_01 (p := p) a χ with h | h <;> simp [FDeg.sg, h]
          · have := deg_sg_le (p := p) false hdeg
            omega
        · have hm : g' ∈ atomsS ap (Fm.or l :: Γ, Δ') := atomsS_left (by simp [hχ]) hg''
          exact hab g' (hatom g' hm) _ (H.atom_ind hS g' hm).deg (hdeg.trans hd1)
      · exact hab g' (hatom g' (atomsS_right hχ hg'')) _
          (H.atom_ind hS g' (atomsS_right hχ hg'')).deg (hdeg.trans hd1)
    obtain ⟨U, hU, e0⟩ := H.apre (keyO l) fun g hg => (hK g hg).2
    have e1 : (1 : PP p) = ap (keyO l) + ∑ g ∈ keyO l, U g * g := by rw [← e0]; ring
    rw [e1]
    refine Y.add_mem (hatom _ (atomsS_left (φ := .or l) (by simp) (by rw [trA_or_false]; simp)))
      (Y.sum_mem fun g hg => G.absorb g (hK g hg).1 _ ?_)
    have := hU g hg; have := (hK g hg).2; omega
  · -- OR right
    refine hsub _ h1 (atomsS_sub (fun ψ hψ g hg => atomsS_left hψ hg) ?_)
    intro ψ hψ g hg
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact atomsS_right (φ := .or l) (by simp) ((mem_trA_or_true ap l g).2 ⟨ψ, hφ, hg⟩)
    · exact atomsS_right (by simp [hψ]) hg

/-- **Simulation**: every line `S` of the proof has `f P_S ∈ C_D`. -/
theorem sim_all (H : SimH Φ V D K d Δ w ap c2 t2 f L) (hL : FProof p Φ L) :
    ∀ S ∈ L, f * PS ap c2 t2 S ∈ CD (cnfAx Φ) D := by
  have key : ∀ k ≤ L.length, ∀ S ∈ L.take k, f * PS ap c2 t2 S ∈ CD (cnfAx Φ) D := by
    intro k
    induction k with
    | zero => intro _ S hS; simp at hS
    | succ k ih =>
      intro hk S hS
      rw [List.take_add_one] at hS
      rcases List.mem_append.1 hS with h | h
      · exact ih (by omega) S h
      · have hk' : k < L.length := by omega
        rw [List.getElem?_eq_getElem hk'] at h
        simp only [Option.toList_some, List.mem_singleton] at h
        subst h
        exact sim_step H (List.getElem_mem hk') (fun T hT => List.mem_of_mem_take hT)
          (ih (by omega)) (hL k hk')
  intro S hS
  exact key L.length le_rfl S (by rwa [List.take_length])

end Sim

/-! ## Ranks over finite sets of polynomials, and the choice of coefficients -/

section Rank
variable (Ax : Set (PP p)) (D : ℕ) (V : Finset ℕ) (K : ℕ)

/-- `x ↦ ([P g x])_{g ∈ G}`. -/
def Tm (P : PP p) (G : Finset (PP p)) :
    Vk (F := ZMod p) V K →ₗ[ZMod p] (PP p → PP p ⧸ CD Ax D) :=
  LinearMap.pi fun g =>
    if g ∈ G then (CD Ax D).mkQ ∘ₗ LinearMap.mulLeft (ZMod p) (P * g) ∘ₗ iotaV V K else 0

variable {Ax D V K}

theorem Tm_eq_zero_iff {P : PP p} {G : Finset (PP p)} {x : Vk (F := ZMod p) V K} :
    Tm Ax D V K P G x = 0 ↔ ∀ g ∈ G, P * g * iotaV V K x ∈ CD Ax D := by
  constructor
  · intro h g hg
    have := congrFun h g
    simp only [Tm, LinearMap.pi_apply, if_pos hg, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  · intro h
    funext g
    by_cases hg : g ∈ G
    · simp only [Tm, LinearMap.pi_apply, if_pos hg, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact h g hg
    · simp [Tm, hg]

theorem finrank_Tm (P : PP p) (G : Finset (PP p)) :
    Module.finrank (ZMod p) (LinearMap.range (Tm Ax D V K P G)) =
      cP Ax D V P (fun i : Fin G.card => ((G.equivFin.symm i : G) : PP p)) K := by
  have hk : LinearMap.ker (Tm Ax D V K P G) =
      LinearMap.ker (Tmap Ax D V P (fun i : Fin G.card => ((G.equivFin.symm i : G) : PP p)) K) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Tm_eq_zero_iff, Tmap_eq_zero_iff]
    constructor
    · intro h i; exact h _ (G.equivFin.symm i).2
    · intro h g hg
      have := h (G.equivFin ⟨g, hg⟩)
      simpa using this
  have h1 := LinearMap.finrank_range_add_finrank_ker (Tm Ax D V K P G)
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (Tmap Ax D V P (fun i : Fin G.card => ((G.equivFin.symm i : G) : PP p)) K)
  rw [hk] at h1
  unfold cP
  omega

/-- A good coefficient choice for one family (Pang Lemma 4.2 iterated). -/
theorem exists_good (hD : 2 ≤ D) (G : Finset (PP p)) {d t : ℕ}
    (hg : ∀ g ∈ G, g.totalDegree ≤ d) (hgV : ∀ g ∈ G, ∀ v ∈ g.vars, v ∈ V) (hdK : d ≤ K)
    (hKn : K ≤ V.card) (hbud : t * ((p - 1) * d) + K + d ≤ D) :
    ∃ c : ℕ → PP p → ZMod p,
      (p * Nn V.card K) ^ t * Module.finrank (ZMod p) (LinearMap.range (Tm Ax D V K (apx c t G) G)) ≤
        (p * Nn V.card K - (p - 1) * Nn V.card (K - d)) ^ t *
          Module.finrank (ZMod p) (LinearMap.range (hMap Ax D V K)) := by
  set gi : Fin G.card → PP p := fun i => ((G.equivFin.symm i : G) : PP p) with hgi
  obtain ⟨c', -, hc'⟩ := iterate_rank (Ax := Ax) (V := V) hD gi (fun i => hg _ (G.equivFin.symm i).2)
    (fun i => hgV _ (G.equivFin.symm i).2) hdK hKn hbud t le_rfl
  let c : ℕ → PP p → ZMod p := fun j x => if hx : x ∈ G then c' j (G.equivFin ⟨x, hx⟩) else 0
  have hsum : ∀ j, ∑ x ∈ G, c j x • x = ∑ i, c' j i • gi i := by
    intro j
    rw [← sum_equivFin G (fun x => c j x • x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, gi, dif_pos (G.equivFin.symm i).2]
    simp
  have happ : apx c t G = ∏ j ∈ Finset.range t, (1 - (∑ i, c' j i • gi i) ^ (p - 1)) := by
    unfold apx
    exact Finset.prod_congr rfl fun j _ => by rw [hsum j]
  refine ⟨c, ?_⟩
  rw [finrank_Tm, happ]
  exact hc'.trans (Nat.mul_le_mul_left _ (rank_one_le hD gi (fun i => hg _ (G.equivFin.symm i).2)
    (by omega)))

end Rank

/-- `exists_common_kernel` over an arbitrary finite index type with one codomain. -/
theorem exists_common_kernel' {X : Type*} [AddCommGroup X] [Module (ZMod p) X]
    [FiniteDimensional (ZMod p) X] {ι : Type*} [Fintype ι] {Y : Type*} [AddCommGroup Y]
    [Module (ZMod p) Y] (T : ι → X →ₗ[ZMod p] Y) (B : Submodule (ZMod p) X)
    (h : ∑ ν, Module.finrank (ZMod p) (LinearMap.range (T ν)) <
      Module.finrank (ZMod p) X - Module.finrank (ZMod p) B) :
    ∃ x, x ∉ B ∧ ∀ ν, T ν x = 0 := by
  let e := Fintype.equivFin ι
  obtain ⟨x, hx, h0⟩ := exists_common_kernel (p := p) (Y := fun _ => Y) (fun k => T (e.symm k)) B
    (by
      rw [Equiv.sum_comp e.symm (fun ν => Module.finrank (ZMod p) (LinearMap.range (T ν)))]
      exact h)
  exact ⟨x, hx, fun ν => by simpa using h0 (e ν)⟩

theorem sum_toFinset_le {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ L : List α, ∑ x ∈ L.toFinset, f x ≤ (L.map f).sum
  | [] => by simp
  | a :: L => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem ha]; have := sum_toFinset_le f L; omega
    · rw [Finset.sum_insert ha]; have := sum_toFinset_le f L; omega

/-! ## The size-degree relation at depth 2 -/

/-- **Depth-2 size-degree relation** (Pang, Section 8; Conneryd, Theorem A.3 at depth 2), for the
pinned sequent calculus at formula depth one (depth 2 in the literature's count).  If `Φ` has no
polynomial calculus refutation of degree `≤ D` over `F_p`, then every refutation `L` in
`FRefutes p 1` over the variables `V` satisfies, with `N = p N_n(K)`, `d = t₁ (p-1)`,
`θ_j = p N_n(K) - (p-1) N_n(K - j)`:
`N^{t₁} N^{t₂} ≤ fSize L · θ_1^{t₁} N^{t₂} + |L| · θ_d^{t₂} N^{t₁}`,
i.e. `fSize L · ρ_K(1)^{t₁} + |L| · ρ_K(d)^{t₂} ≥ 1`. -/
theorem depth2_size_degree {Φ : CNF} {V : Finset ℕ} {L : List Seq} {D K t1 t2 w : ℕ}
    (hL : FRefutes p 1 Φ L) (hV : ∀ S ∈ L, VarS V S) (hw : ∀ C ∈ Φ, C.card ≤ w)
    (hD : 2 ≤ D) (h1 : (1 : PP p) ∉ CD (cnfAx Φ) D) (ht1 : 1 ≤ t1) (ht2 : 1 ≤ t2)
    (hdK : t1 * (p - 1) ≤ K) (hKn : K ≤ V.card)
    (hb : K + 2 * (t2 * ((p - 1) * (t1 * (p - 1)))) + 4 * (t1 * (p - 1)) + w ≤ D) :
    (p * Nn V.card K) ^ t1 * (p * Nn V.card K) ^ t2 ≤
      fSize L * (p * Nn V.card K - (p - 1) * Nn V.card (K - 1)) ^ t1 * (p * Nn V.card K) ^ t2 +
      L.length * (p * Nn V.card K - (p - 1) * Nn V.card (K - t1 * (p - 1))) ^ t2 *
        (p * Nn V.card K) ^ t1 := by
  obtain ⟨hP, hdep, hE⟩ := hL
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set d := t1 * (p - 1) with hd
  set Ax := cnfAx (F := ZMod p) Φ with hAx
  set N := p * Nn V.card K with hN
  set θ1 := p * Nn V.card K - (p - 1) * Nn V.card (K - 1) with hθ1
  set θ2 := p * Nn V.card K - (p - 1) * Nn V.card (K - d) with hθ2
  set hh := Module.finrank (ZMod p) (LinearMap.range (hMap Ax D V K)) with hhh
  have hd1 : 1 ≤ d := by rw [hd]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hdp : p - 1 ≤ d := by rw [hd]; exact Nat.le_mul_of_pos_left _ ht1
  have hdd : t1 * ((p - 1) * 1) = d := by rw [hd, mul_one]
  have hdΔ : d ≤ t2 * ((p - 1) * d) := by
    calc d = 1 * (1 * d) := by ring
      _ ≤ t2 * ((p - 1) * d) := Nat.mul_le_mul ht2 (Nat.mul_le_mul_right _ (by omega))
  -- stage 1
  have ex1 : ∀ G : Finset (PP p), ∃ c : ℕ → PP p → ZMod p,
      ((∀ g ∈ G, g.totalDegree ≤ 1) ∧ (∀ g ∈ G, ∀ v ∈ g.vars, v ∈ V)) →
        N ^ t1 * Module.finrank (ZMod p) (LinearMap.range (Tm Ax D V K (apx c t1 G) G)) ≤
          θ1 ^ t1 * hh := by
    intro G
    by_cases hG : (∀ g ∈ G, g.totalDegree ≤ 1) ∧ (∀ g ∈ G, ∀ v ∈ g.vars, v ∈ V)
    · obtain ⟨c, hc⟩ := exists_good (Ax := Ax) (V := V) (K := K) hD G hG.1 hG.2 (by omega) hKn
        (t := t1) (by rw [hdd]; omega)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hG⟩
  choose c1 hc1 using ex1
  set ap : Finset (PP p) → PP p := fun G => apx (c1 G) t1 G with hap
  have aok : ApOK V d ap := fun G hG =>
    ⟨fun a => eval_apx_01 _ _ _ a,
      (deg_apx (c1 G) t1 G (fun g hg => (hG g hg).deg)).trans (le_of_eq hdd),
      vars_apx _ _ _ fun g hg => (hG g hg).vars⟩
  have apre : ApPre d ap := fun G hG => by
    obtain ⟨U, hU, e⟩ := apx_prefix (c1 G) ht1 G hG
    exact ⟨U, fun g hg => (hU g hg).trans (le_of_eq hdd), e⟩
  have hatoms : ∀ S ∈ L, ∀ g ∈ atomsS ap S, PIC.Ind V d g := fun S hS =>
    atomsS_ind aok hdp hd1 (hdep S hS) (hV S hS)
  -- stage 2
  have ex2 : ∀ A : Finset (PP p), ∃ c : ℕ → PP p → ZMod p,
      ((∀ g ∈ A, g.totalDegree ≤ d) ∧ (∀ g ∈ A, ∀ v ∈ g.vars, v ∈ V)) →
        N ^ t2 * Module.finrank (ZMod p) (LinearMap.range (Tm Ax D V K (apx c t2 A) A)) ≤
          θ2 ^ t2 * hh := by
    intro A
    by_cases hA : (∀ g ∈ A, g.totalDegree ≤ d) ∧ (∀ g ∈ A, ∀ v ∈ g.vars, v ∈ V)
    · obtain ⟨c, hc⟩ := exists_good (Ax := Ax) (V := V) (K := K) hD A hA.1 hA.2 hdK hKn
        (t := t2) (by omega)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hA⟩
  choose c2 hc2 using ex2
  -- the families
  set E1 : Finset (Finset (PP p)) :=
    L.toFinset.biUnion fun S => (S.1 ++ S.2).toFinset.biUnion keys with hE1
  set E2 : Finset (Finset (PP p)) := L.toFinset.image (atomsS ap) with hE2
  have hE1c : E1.card ≤ fSize L := by
    refine (Finset.card_biUnion_le).trans ?_
    unfold fSize
    refine le_trans (Finset.sum_le_sum fun S _ => ?_) (sum_toFinset_le _ L)
    refine (Finset.card_biUnion_le).trans ?_
    refine le_trans (Finset.sum_le_sum fun φ _ => ?_) (sum_toFinset_le Fm.size _)
    exact (card_keys_le φ).trans (FBridge.size_pos φ)
  have hE2c : E2.card ≤ L.length :=
    Finset.card_image_le.trans (List.toFinset_card_le L)
  -- rank bounds
  set R1 := ∑ G ∈ E1, Module.finrank (ZMod p) (LinearMap.range (Tm Ax D V K (ap G) G)) with hR1
  set R2 := ∑ A ∈ E2, Module.finrank (ZMod p)
    (LinearMap.range (Tm Ax D V K (apx (c2 A) t2 A) A)) with hR2
  have hb1 : N ^ t1 * R1 ≤ fSize L * θ1 ^ t1 * hh := by
    rw [hR1, Finset.mul_sum]
    calc ∑ G ∈ E1, N ^ t1 * Module.finrank (ZMod p) (LinearMap.range (Tm Ax D V K (ap G) G))
        ≤ ∑ _G ∈ E1, θ1 ^ t1 * hh := Finset.sum_le_sum fun G hG => by
          refine hc1 G ?_
          obtain ⟨S, hS, hG⟩ := Finset.mem_biUnion.1 hG
          obtain ⟨φ, hφ, hG⟩ := Finset.mem_biUnion.1 hG
          have hSL := List.mem_toFinset.1 hS
          have hφ' := List.mem_toFinset.1 hφ
          have hK := keys_ind φ (hdep S hSL φ hφ') (hV S hSL φ hφ') G hG
          exact ⟨fun g hg => (hK g hg).deg, fun g hg => (hK g hg).vars⟩
      _ = E1.card * (θ1 ^ t1 * hh) := by simp
      _ ≤ fSize L * (θ1 ^ t1 * hh) := Nat.mul_le_mul_right _ hE1c
      _ = fSize L * θ1 ^ t1 * hh := by ring
  have hb2 : N ^ t2 * R2 ≤ L.length * θ2 ^ t2 * hh := by
    rw [hR2, Finset.mul_sum]
    calc ∑ A ∈ E2, N ^ t2 * Module.finrank (ZMod p)
          (LinearMap.range (Tm Ax D V K (apx (c2 A) t2 A) A))
        ≤ ∑ _A ∈ E2, θ2 ^ t2 * hh := Finset.sum_le_sum fun A hA => by
          refine hc2 A ?_
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA
          have hSL := List.mem_toFinset.1 hS
          exact ⟨fun g hg => (hatoms S hSL g hg).deg, fun g hg => (hatoms S hSL g hg).vars⟩
      _ = E2.card * (θ2 ^ t2 * hh) := by simp
      _ ≤ L.length * (θ2 ^ t2 * hh) := Nat.mul_le_mul_right _ hE2c
      _ = L.length * θ2 ^ t2 * hh := by ring
  -- h > 0
  have hone_mem : (Finsupp.single ∅ 1 : PCL.ML (ZMod p)) ∈ Vk (F := ZMod p) V K := by
    rw [mem_Vk]; intro T hT
    have := Finsupp.support_single_subset hT
    rw [Finset.mem_singleton] at this
    subst this; simp
  have hiota : iotaV V K ⟨Finsupp.single ∅ 1, hone_mem⟩ = (1 : PP p) := by
    show polyOf (Finsupp.single ∅ 1) = 1
    rw [polyOf_single]; simp
  have hhpos : 0 < hh := by
    rw [hhh, Nat.pos_iff_ne_zero]
    intro h0
    have hbot : LinearMap.range (hMap Ax D V K) = ⊥ := by
      rw [← Submodule.finrank_eq_zero]; exact h0
    have hx : (⟨Finsupp.single ∅ 1, hone_mem⟩ : Vk (F := ZMod p) V K) ∈
        LinearMap.ker (hMap Ax D V K) := by
      rw [LinearMap.mem_ker]
      have hmem : hMap Ax D V K ⟨Finsupp.single ∅ 1, hone_mem⟩ ∈ LinearMap.range (hMap Ax D V K) :=
        ⟨_, rfl⟩
      rw [hbot] at hmem
      exact hmem
    rw [mem_ker_hMap, hiota] at hx
    exact h1 hx
  by_contra hcon
  push_neg at hcon
  have hRsum : R1 + R2 < hh := by
    by_contra hge
    push_neg at hge
    have hA : 0 < N ^ t1 * N ^ t2 := by
      have : 0 < N := Nat.mul_pos (by omega) (Nn_pos V _)
      positivity
    have e1 : N ^ t1 * N ^ t2 * hh ≤ N ^ t1 * N ^ t2 * (R1 + R2) := Nat.mul_le_mul_left _ hge
    have e2 : N ^ t1 * N ^ t2 * (R1 + R2) =
        N ^ t2 * (N ^ t1 * R1) + N ^ t1 * (N ^ t2 * R2) := by ring
    have e3 : N ^ t2 * (N ^ t1 * R1) ≤ N ^ t2 * (fSize L * θ1 ^ t1 * hh) :=
      Nat.mul_le_mul_left _ hb1
    have e4 : N ^ t1 * (N ^ t2 * R2) ≤ N ^ t1 * (L.length * θ2 ^ t2 * hh) :=
      Nat.mul_le_mul_left _ hb2
    have e5 : (fSize L * θ1 ^ t1 * N ^ t2 + L.length * θ2 ^ t2 * N ^ t1) * hh <
        N ^ t1 * N ^ t2 * hh := Nat.mul_lt_mul_of_pos_right hcon hhpos
    nlinarith
  -- common kernel
  let ι := {G // G ∈ E1} ⊕ {A // A ∈ E2}
  let T : ι → (Vk (F := ZMod p) V K →ₗ[ZMod p] (PP p → PP p ⧸ CD Ax D)) := fun ν =>
    Sum.elim (fun G => Tm Ax D V K (ap G.1) G.1) (fun A => Tm Ax D V K (apx (c2 A.1) t2 A.1) A.1) ν
  have hTsum : ∑ ν, Module.finrank (ZMod p) (LinearMap.range (T ν)) = R1 + R2 := by
    rw [Fintype.sum_sum_type]
    simp only [T, Sum.elim_inl, Sum.elim_inr]
    exact congrArg₂ (· + ·) (Finset.sum_coe_sort E1 (fun G => Module.finrank (ZMod p)
      (LinearMap.range (Tm Ax D V K (ap G) G)))) (Finset.sum_coe_sort E2 (fun A =>
      Module.finrank (ZMod p) (LinearMap.range (Tm Ax D V K (apx (c2 A) t2 A) A))))
  have hB : Module.finrank (ZMod p) (Vk (F := ZMod p) V K) -
      Module.finrank (ZMod p) (LinearMap.ker (hMap Ax D V K)) = hh := by
    have := LinearMap.finrank_range_add_finrank_ker (hMap Ax D V K)
    omega
  obtain ⟨x, hxB, hx0⟩ := exists_common_kernel' T (LinearMap.ker (hMap Ax D V K))
    (by rw [hTsum, hB]; exact hRsum)
  set f := iotaV V K x with hfdef
  have hfK : f.totalDegree ≤ K :=
    (totalDegree_polyOf_le _).trans (deg_le_of_mem_Vk V x.2)
  have hfCD : f ∉ CD Ax D := fun h => hxB (mem_ker_hMap.2 h)
  -- the simulation hypotheses
  have H : SimH Φ V D K d (t2 * ((p - 1) * d)) w ap c2 t2 f L := by
    refine ⟨hD, hfK, hd1, hdp, ht2, le_rfl, by omega, hw, aok, apre, hdep, hV, ?_, ?_⟩
    · intro S hS φ hφ G hG g hg
      have hGE : G ∈ E1 := Finset.mem_biUnion.2 ⟨S, List.mem_toFinset.2 hS,
        Finset.mem_biUnion.2 ⟨φ, List.mem_toFinset.2 hφ, hG⟩⟩
      have := Tm_eq_zero_iff.1 (hx0 (Sum.inl ⟨G, hGE⟩)) g hg
      rw [show f * (ap G * g) = ap G * g * iotaV V K x by rw [hfdef]; ring]
      exact this
    · intro S hS g hg
      have hAE : atomsS ap S ∈ E2 := Finset.mem_image.2 ⟨S, List.mem_toFinset.2 hS, rfl⟩
      have := Tm_eq_zero_iff.1 (hx0 (Sum.inr ⟨atomsS ap S, hAE⟩)) g hg
      rw [show f * (PS ap c2 t2 S * g) = PS ap c2 t2 S * g * iotaV V K x by rw [hfdef]; ring]
      exact this
  have := sim_all H hP _ hE
  rw [PS_empty, mul_one] at this
  exact hfCD this

end

end SATurday.ProofComplexity.ConnerydSim
