import Theory.ProofComplexity.FregeModLib
import Theory.ProofComplexity.PangDag
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# `Pang.Refutation` (dag-like `Res(lin F_p)`) into the repaired AC0[p] Frege calculus

Dossier Section 17, item 1 (Pang direction), for the repaired pin `FStep`.

Translation.  `vs` lists the variables `V` (sorted, no repetition).  A linear polynomial
`h = c + Σ_v c_v x_v` over `F_p` becomes `trF vs h = MOD_{p,(-c).val}(x_v repeated c_v.val times,
v in vs)`, a depth-1 formula with at most `p |V|` arguments; this holds at a Boolean point iff
`h = 0` there.  A Pang line `L` becomes the sequent `trS vs L = ⊢ trF h₁, …, trF h_m`.

Simulation, rule by rule (`sim_*`, each a bounded relative derivation `FModLib.DR` from the
translated premises):
* `init` (`sim_init`): the clause axiom `⊢ OR(literals)`, `OR`-left from `literal ⊢ trF(litPoly)`
  (`sim_lit`: `x ⊢ MOD_{p-1}(x^{p-1})` by `rep_true`, `¬x ⊢ MOD_0(x)`), and a cut;
* `zero`, `bool` (`sim_zeroL`, `sim_bool`): `⊢ MOD_0()` and `⊢ MOD_0(x), MOD_1(x)`;
* `weak`, `falseConst` (`sim_weak`, `sim_false`): weakening; a cut with `MOD_{p,-c}() ⊢`;
* `comb` (`sim_comb`, core `comb_core`): `MOD(f), MOD(g) ⊢ MOD(a f + c g)` by scaling both gates
  (`mod_scale`), additivity (`mod_add`), a permutation (`mod_perm`) of the result into
  `p` copies of a block `Q` followed by the canonical arguments of `a f + c g`, and subtraction
  (`mod_split`) of `⊢ MOD_0(Q, …, Q)` (`zero_rpt`, from `mod_cases` and `mod_scale`); two cuts
  with the premises;
* `mul` (`sim_mul`): `f g` of degree `≤ 1` means `g` or `f` is a constant; a constant `g = c`
  is `comb` with `(c, 0)`, a nonzero constant `f` is `falseConst`, `f g = 0` is `zero`.

Main result `pang_to_frefutes`: a `Pang.Refutation Φ V p` with `S` nodes, all lines of at most `W`
equations and all clauses of `Φ` of width at most `W`, gives `FRefutes p 1 Φ L` (depth 1, hence
also depth 2) with `|L| ≤ S · stepC p (2 p² |V|) W` and
`fSize L ≤ S · stepC p (2 p² |V|) W · (W + 2 p + 6)(2 p² |V| + 2 W + p + 1)`, where
`stepC p N W = combC p N + W (4 p + 8) + 20` and `combC p N = O(p (N + 1)² + p⁴ (N + 1))`
(explicit in `combC`).  So per node `O(p⁵ |V|² + p⁶ |V| + p W)` lines.

Direction and strength.  This is the expected simulation (Res(lin F_p) lines are depth-1
`MOD_p` disjunctions); it is not new mathematics.  It goes from Pang's system into `FRefutes`, so
a lower bound for `FRefutes p 1` (in particular for the R4 pin) gives one for `Pang.Refutation`,
not conversely: the proved Pang/`R_ρ^p` lower bounds say nothing about `FRefutes`.  Its use is as a
fidelity and non-vacuity check of the repaired pin: everything Pang's system refutes in polynomial
size, `FRefutes p 1` refutes in polynomial size (for fixed `p`, polynomial in `S`, `|V|`, `W`).
-/

open SATurday.ProofComplexity SATurday.ProofComplexity.FModLib MvPolynomial

namespace FModPang

noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime] {F : CNF} {b : Bd}

/-! ## The translation -/

/-- Coefficient of `x_v`. -/
def cf (h : Pang.Poly p) (v : ℕ) : ZMod p := coeff (Finsupp.single v 1) h

/-- `x_v` repeated `n v` times, for `v` in `vs` in order. -/
def blk (vs : List ℕ) (n : ℕ → ℕ) : List Fm :=
  vs.flatMap (fun v => List.replicate (n v) (Fm.var v))

/-- The arguments of the `MOD_p` gate of `h`. -/
def mlt (vs : List ℕ) (h : Pang.Poly p) : List Fm := blk vs (fun v => (cf h v).val)

/-- The residue of the `MOD_p` gate of `h` (`h = c + Σ c_v x_v = 0` iff `Σ c_v x_v ≡ -c`). -/
def res (h : Pang.Poly p) : ℕ := (-(coeff 0 h)).val

/-- The translation of the equation `h = 0`: `MOD_{p, -c}` of the multiset with `x_v` repeated
`c_v` times (`c_v ∈ {0, …, p-1}`). -/
def trF (vs : List ℕ) (h : Pang.Poly p) : Fm := .mod (res h) (mlt vs h)

/-- The translation of a line: the sequent `⊢ trF h₁, …, trF h_m`. -/
def trS (vs : List ℕ) (L : Pang.Line p) : Seq := ([], L.toList.map (trF vs))

theorem mem_trS {vs : List ℕ} {L : Pang.Line p} {h : Pang.Poly p} (hh : h ∈ L) :
    trF vs h ∈ (trS vs L).2 :=
  List.mem_map.2 ⟨h, Finset.mem_toList.2 hh, rfl⟩

theorem length_trS (vs : List ℕ) (L : Pang.Line p) : (trS vs L).2.length = L.card := by
  simp [trS]

theorem trS_sub {vs : List ℕ} {L L' : Pang.Line p} (h : L ⊆ L') : (trS vs L).2 ⊆ (trS vs L').2 := by
  intro ψ hψ
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hψ
  exact mem_trS (h (Finset.mem_toList.1 hq))

/-- Inclusion of the translations when `L ⊆ insert f L'`. -/
theorem trS_sub_erase {vs : List ℕ} {L L' : Pang.Line p} {f : Pang.Poly p}
    (h : L.erase f ⊆ L') : (trS vs L).2 ⊆ trF vs f :: (trS vs L').2 := by
  intro ψ hψ
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hψ
  by_cases e : q = f
  · subst e; exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (mem_trS (h (Finset.mem_erase.2 ⟨e, Finset.mem_toList.1 hq⟩)))

/-! ## Lists of variables -/

theorem blk_cons (v : ℕ) (vs : List ℕ) (n : ℕ → ℕ) :
    blk (v :: vs) n = List.replicate (n v) (Fm.var v) ++ blk vs n := by
  simp [blk]

theorem mem_blk {vs : List ℕ} {n : ℕ → ℕ} {ψ : Fm} (h : ψ ∈ blk vs n) : ∃ v, ψ = .var v := by
  simp only [blk, List.mem_flatMap, List.mem_replicate] at h
  obtain ⟨v, _, _, rfl⟩ := h
  exact ⟨v, rfl⟩

theorem length_blk_le {vs : List ℕ} {n : ℕ → ℕ} {c : ℕ} (hn : ∀ v, n v ≤ c) :
    (blk vs n).length ≤ c * vs.length := by
  induction vs with
  | nil => simp [blk]
  | cons v vs ih =>
      rw [blk_cons, List.length_append, List.length_replicate, List.length_cons]
      have := hn v; nlinarith

theorem blk_zero (vs : List ℕ) : blk vs (fun _ => 0) = [] := by
  simp [blk]

theorem count_blk (vs : List ℕ) (n : ℕ → ℕ) (ψ : Fm) :
    (blk vs n).count ψ = (vs.map fun v => if Fm.var v = ψ then n v else 0).sum := by
  induction vs with
  | nil => simp [blk]
  | cons v vs ih =>
      rw [blk_cons, List.count_append, ih, List.count_replicate]
      simp only [List.map_cons, List.sum_cons, beq_iff_eq]

theorem count_rpt (c : ℕ) (l : List Fm) (ψ : Fm) : (rpt c l).count ψ = c * l.count ψ := by
  induction c with
  | zero => simp [rpt]
  | succ c ih => rw [rpt_succ, List.count_append, ih]; ring

omit [Fact p.Prime] in
theorem sum_ite_lin (vs : List ℕ) (ψ : Fm) (A B : ℕ) (n1 n2 n3 n4 : ℕ → ℕ)
    (h : ∀ v, A * n1 v + B * n2 v = p * n3 v + n4 v) :
    A * (vs.map fun v => if Fm.var v = ψ then n1 v else 0).sum +
      B * (vs.map fun v => if Fm.var v = ψ then n2 v else 0).sum =
    p * (vs.map fun v => if Fm.var v = ψ then n3 v else 0).sum +
      (vs.map fun v => if Fm.var v = ψ then n4 v else 0).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases e : Fm.var v = ψ
      · simp only [e, if_true]; have := h v; nlinarith
      · simp only [e, if_false]; nlinarith

omit [Fact p.Prime] in
theorem perm_comb (vs : List ℕ) (A B : ℕ) (n1 n2 n3 n4 : ℕ → ℕ)
    (h : ∀ v, A * n1 v + B * n2 v = p * n3 v + n4 v) :
    (rpt A (blk vs n1) ++ rpt B (blk vs n2)).Perm (rpt p (blk vs n3) ++ blk vs n4) := by
  rw [List.perm_iff_count]
  intro ψ
  simp only [List.count_append, count_rpt, count_blk]
  exact sum_ite_lin vs ψ A B n1 n2 n3 n4 h

theorem sizeL_vars {l : List Fm} (h : ∀ ψ ∈ l, ∃ v, ψ = .var v) : sizeL l = l.length := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
      obtain ⟨v, rfl⟩ := h φ (List.mem_cons_self ..)
      rw [sizeL_cons, ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))]
      simp [Fm.size]; omega

theorem depthL_vars {l : List Fm} (h : ∀ ψ ∈ l, ∃ v, ψ = .var v) : depthL l = 0 := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
      obtain ⟨v, rfl⟩ := h φ (List.mem_cons_self ..)
      rw [depthL_cons, ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))]
      simp [Fm.depth]

theorem good_vars {l : List Fm} {r : ℕ} (h : ∀ ψ ∈ l, ∃ v, ψ = .var v) (hd : 1 ≤ b.d)
    (hw : l.length + 1 ≤ b.w) : Good b (.mod r l) :=
  ⟨by rw [depth_mod, depthL_vars h]; omega, by rw [size_mod, sizeL_vars h]; omega⟩

theorem vars_rpt {c : ℕ} {l : List Fm} (h : ∀ ψ ∈ l, ∃ v, ψ = .var v) :
    ∀ ψ ∈ rpt c l, ∃ v, ψ = .var v := by
  intro ψ hψ
  simp only [rpt, List.mem_flatten, List.mem_replicate] at hψ
  obtain ⟨_, ⟨_, rfl⟩, h2⟩ := hψ
  exact h ψ h2

theorem vars_append {l l' : List Fm} (h : ∀ ψ ∈ l, ∃ v, ψ = .var v)
    (h' : ∀ ψ ∈ l', ∃ v, ψ = .var v) : ∀ ψ ∈ l ++ l', ∃ v, ψ = .var v := by
  intro ψ hψ
  rcases List.mem_append.1 hψ with h1 | h1
  · exact h ψ h1
  · exact h' ψ h1

theorem vars_blk (vs : List ℕ) (n : ℕ → ℕ) : ∀ ψ ∈ blk vs n, ∃ v, ψ = .var v :=
  fun _ h => mem_blk h

/-! ## Residue arithmetic -/

theorem val_lin (a c x y : ZMod p) :
    (a * x + c * y).val = (a.val * x.val + c.val * y.val) % p := by
  rw [ZMod.val_add, ZMod.val_mul, ZMod.val_mul, ← Nat.add_mod]

theorem cf_lin (a c : ZMod p) (f g : Pang.Poly p) (v : ℕ) :
    cf (C a * f + C c * g) v = a * cf f v + c * cf g v := by
  simp [cf, coeff_add, coeff_C_mul]

theorem coeff0_lin (a c : ZMod p) (f g : Pang.Poly p) :
    coeff 0 (C a * f + C c * g) = a * coeff 0 f + c * coeff 0 g := by
  simp [coeff_add, coeff_C_mul]

theorem res_lin (a c : ZMod p) (f g : Pang.Poly p) :
    res (C a * f + C c * g) = (a.val * res f + c.val * res g) % p := by
  rw [res, coeff0_lin, show -(a * coeff 0 f + c * coeff 0 g) = a * (-coeff 0 f) + c * (-coeff 0 g)
    by ring, val_lin]; rfl

theorem length_mlt (vs : List ℕ) (h : Pang.Poly p) : (mlt vs h).length ≤ p * vs.length :=
  length_blk_le (fun _ => (ZMod.val_lt _).le)

/-! ## The core `MOD_p` derivation for linear combination -/

/-- Scaling cost (`mod_scale` with `c ≤ p` and lists of length `≤ N`). -/
def scaleC (p N : ℕ) : ℕ := 2 + p * (p * (19 * N + 2) + 17 * (p + 2) * (N + 1) + 43)

/-- Additivity / subtraction cost (lists of length `≤ N`). -/
def addC (p N : ℕ) : ℕ := p * (19 * N + 2) + 34 * N + 17 * N + 40

/-- Permutation cost (lists of length `≤ N`). -/
def permC (p N : ℕ) : ℕ := 100 * p * (N + 1) ^ 2 + 34 * N + 40

/-- Cost of `⊢ MOD_0(Q, …, Q)` (`p` copies, `|Q| ≤ N`). -/
def zeroC (p N : ℕ) : ℕ := 2 + N * (10 * p + 5) + 1 + p * (scaleC p N + 17 * (N + 1) + 3 + 3)

/-- Cost of `MOD(f), MOD(g) ⊢ MOD(a f + c g)`. -/
def combC (p N : ℕ) : ℕ := scaleC p N + scaleC p N + addC p N + permC p N + zeroC p N + addC p N + 15

theorem good_rpt_le {Q : List Fm} {N : ℕ} (hQ : (rpt p Q).length ≤ N) : Q.length ≤ N := by
  rw [length_rpt] at hQ
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  nlinarith

/-- `⊢ MOD_0(rpt p Q)` for a list of variables `Q`. -/
theorem zero_rpt (hk : 2 * p + 1 ≤ b.k) (hk5 : 5 ≤ b.k) (hd : 1 ≤ b.d) {H : List Seq}
    {Q : List Fm} (hQ : ∀ ψ ∈ Q, ∃ v, ψ = .var v) {N : ℕ} (hN : (rpt p Q).length ≤ N)
    (hw : N + 1 ≤ b.w) : DR p F b H (zeroC p N) ([], [.mod 0 (rpt p Q)]) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hQN := good_rpt_le hN
  have gQ : Good b (.mod 0 Q) := good_vars hQ hd (by omega)
  have gZ : Good b (.mod 0 (rpt p Q)) := good_vars (vars_rpt hQ) hd (by omega)
  have Z0 := mod_cases (H := H) (F := F) hp hk (by omega) Q gQ
  have Rg := good_resL (p := p) gQ
  have o : Ok b ([], resL p Q ++ [.mod 0 (rpt p Q)]) := ⟨by simp [length_resL]; omega, by
    intro ψ hψ; simp only [List.nil_append, List.mem_append, List.mem_singleton] at hψ
    rcases hψ with h | rfl
    · exact Rg ψ h
    · exact gZ⟩
  have Z1 := dr_weak (S := ([], resL p Q ++ [.mod 0 (rpt p Q)])) Z0 (by simp)
    (List.subset_append_left _ _) o
  have := dr_cuts (m := scaleC p N + 17 * (N + 1) + 3) (Γ := []) (Δ := [.mod 0 (rpt p Q)])
    (resL p Q) Z1 o (fun χ hχ => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hχ
      have sc := mod_scale (H := H) (F := F) (r := r) hp hk5 Q p gQ gZ
      have cg := mod_congr (H := H) (F := F) hp hk5 (rpt p Q) (r := p * r) (r' := 0)
        (by simp [Nat.mul_mod_right]) gZ
      have := dr_cut (Γ := [.mod r Q]) (Δ := [.mod 0 (rpt p Q)]) (.mod (p * r) (rpt p Q)) sc cg
        (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
      refine dr_le this ?_
      have e1 : 2 + p * (p * (19 * Q.length + 2) + 17 * (p + 2) * (Q.length + 1) + 43) ≤
          scaleC p N := by unfold scaleC; gcongr
      have e2 : 17 * ((rpt p Q).length + 1) ≤ 17 * (N + 1) := by gcongr
      omega)
  refine dr_le this ?_
  rw [length_resL]
  have e3 : 2 + Q.length * (10 * p + 5) ≤ 2 + N * (10 * p + 5) := by gcongr
  unfold zeroC; nlinarith

set_option maxHeartbeats 1000000 in
/-- **`MOD(f), MOD(g) ⊢ MOD(a f + c g)`** for the translations of linear equations. -/
theorem comb_core (hk : 2 * p + 1 ≤ b.k) (hk5 : 5 ≤ b.k) (hd : 1 ≤ b.d) {H : List Seq}
    (vs : List ℕ) {N : ℕ} (hN : 2 * p * p * vs.length ≤ N) (hw : N + 1 ≤ b.w)
    (f g : Pang.Poly p) (a c : ZMod p) :
    DR p F b H (combC p N) ([trF vs f, trF vs g], [trF vs (C a * f + C c * g)]) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set A := a.val
  set B := c.val
  have hA : A ≤ p := (ZMod.val_lt a).le
  have hB : B ≤ p := (ZMod.val_lt c).le
  set nf : ℕ → ℕ := fun v => (cf f v).val
  set ng : ℕ → ℕ := fun v => (cf g v).val
  set nh : ℕ → ℕ := fun v => (cf (C a * f + C c * g) v).val
  set kk : ℕ → ℕ := fun v => (A * nf v + B * ng v) / p
  have hlin : ∀ v, A * nf v + B * ng v = p * kk v + nh v := by
    intro v
    simp only [nh, kk, cf_lin, val_lin]
    exact (Nat.div_add_mod _ _).symm
  set Lf := blk vs nf
  set Lg := blk vs ng
  set X := rpt A Lf
  set Y := rpt B Lg
  set Q := blk vs kk
  set Z := rpt p Q
  set E := blk vs nh
  have hperm : (X ++ Y).Perm (Z ++ E) := perm_comb vs A B nf ng kk nh hlin
  have hLf : Lf.length ≤ p * vs.length := length_blk_le (fun _ => (ZMod.val_lt _).le)
  have hLg : Lg.length ≤ p * vs.length := length_blk_le (fun _ => (ZMod.val_lt _).le)
  have hX : X.length ≤ p * (p * vs.length) := by
    simp only [X, length_rpt]; exact Nat.mul_le_mul hA hLf
  have hY : Y.length ≤ p * (p * vs.length) := by
    simp only [Y, length_rpt]; exact Nat.mul_le_mul hB hLg
  have hXY : (X ++ Y).length ≤ N := by rw [List.length_append]; nlinarith
  have hZE : (Z ++ E).length ≤ N := hperm.length_eq ▸ hXY
  have hZ : Z.length ≤ N := by rw [List.length_append] at hZE; omega
  have hE : E.length ≤ N := by rw [List.length_append] at hZE; omega
  have hQ : Q.length ≤ N := good_rpt_le hZ
  have hXN : X.length ≤ N := by have := hXY; rw [List.length_append] at this; omega
  have hYN : Y.length ≤ N := by have := hXY; rw [List.length_append] at this; omega
  have hLfN : Lf.length ≤ N := by nlinarith
  have hLgN : Lg.length ≤ N := by nlinarith
  have vLf := vars_blk vs nf
  have vLg := vars_blk vs ng
  have vX : ∀ ψ ∈ X, ∃ v, ψ = .var v := vars_rpt vLf
  have vY : ∀ ψ ∈ Y, ∃ v, ψ = .var v := vars_rpt vLg
  have vQ := vars_blk vs kk
  have vZ : ∀ ψ ∈ Z, ∃ v, ψ = .var v := vars_rpt vQ
  have vE := vars_blk vs nh
  have gLf : Good b (.mod 0 Lf) := good_vars vLf hd (by omega)
  have gLg : Good b (.mod 0 Lg) := good_vars vLg hd (by omega)
  have gX : Good b (.mod 0 X) := good_vars vX hd (by omega)
  have gY : Good b (.mod 0 Y) := good_vars vY hd (by omega)
  have gXY : Good b (.mod 0 (X ++ Y)) := good_vars (vars_append vX vY) hd (by omega)
  have gZE : Good b (.mod 0 (Z ++ E)) := good_vars (vars_append vZ vE) hd (by omega)
  have gZ : Good b (.mod 0 Z) := good_vars vZ hd (by omega)
  have gE : Good b (.mod 0 E) := good_vars vE hd (by omega)
  set rf := res f
  set rg := res g
  set R := A * rf + B * rg
  have hres : res (C a * f + C c * g) = R % p := res_lin a c f g
  -- the pieces
  have s1 := mod_scale (H := H) (F := F) (r := rf) hp hk5 Lf A gLf gX
  have s2 := mod_scale (H := H) (F := F) (r := rg) hp hk5 Lg B gLg gY
  have s3 := mod_add (H := H) (F := F) (r := A * rf) (s := B * rg) (u := R) hp hk5 X Y rfl gXY
  have s4 := mod_perm (H := H) (F := F) (r := R) hp hk5 hperm gXY
  have s5 := zero_rpt (H := H) (F := F) hk hk5 hd vQ hZ hw
  have s6 := mod_split (H := H) (F := F) (r := R) (s := 0) (t := R % p) hp hk5 Z E
    (by simp) gZE
  have c1 := dr_cut (Γ := [.mod rf Lf, .mod (B * rg) Y]) (Δ := [.mod R (X ++ Y)])
    (.mod (A * rf) X) s1 s3 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have c2 := dr_cut (Γ := [.mod rf Lf, .mod rg Lg]) (Δ := [.mod R (X ++ Y)])
    (.mod (B * rg) Y) s2 c1 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have c3 := dr_cut (Γ := [.mod rf Lf, .mod rg Lg]) (Δ := [.mod R (Z ++ E)])
    (.mod R (X ++ Y)) c2 s4 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have c4 := dr_cut (Γ := [.mod R (Z ++ E)]) (Δ := [.mod (R % p) E])
    (.mod 0 Z) s5 s6 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have c5 := dr_cut (Γ := [.mod rf Lf, .mod rg Lg]) (Δ := [.mod (R % p) E])
    (.mod R (Z ++ E)) c3 c4 (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have e : trF vs (C a * f + C c * g) = .mod (R % p) E := by rw [trF, hres]; rfl
  rw [e]
  refine dr_le c5 ?_
  have e1 : 2 + A * (p * (19 * Lf.length + 2) + 17 * (A + 2) * (Lf.length + 1) + 43) ≤
      scaleC p N := by unfold scaleC; gcongr
  have e2 : 2 + B * (p * (19 * Lg.length + 2) + 17 * (B + 2) * (Lg.length + 1) + 43) ≤
      scaleC p N := by unfold scaleC; gcongr
  have e3 : p * (19 * X.length + 2) + 34 * X.length + 17 * Y.length + 40 ≤ addC p N := by
    unfold addC; gcongr
  have e4 : 100 * p * ((X ++ Y).length + 1) ^ 2 + 34 * (X ++ Y).length + 40 ≤ permC p N := by
    unfold permC; gcongr
  have e6 : p * (19 * Z.length + 2) + 34 * Z.length + 17 * E.length + 40 ≤ addC p N := by
    unfold addC; gcongr
  unfold combC; omega

/-! ## Translations of special equations -/

theorem blk_nil_of {vs : List ℕ} {n : ℕ → ℕ} (h : ∀ v ∈ vs, n v = 0) : blk vs n = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      rw [blk_cons, h v (List.mem_cons_self ..), List.replicate_zero, List.nil_append]
      exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem blk_single {vs : List ℕ} (hnd : vs.Nodup) {i k : ℕ} (hi : i ∈ vs) {n : ℕ → ℕ}
    (hn : ∀ v, n v = if v = i then k else 0) : blk vs n = List.replicate k (Fm.var i) := by
  induction vs with
  | nil => simp at hi
  | cons v vs ih =>
      rw [blk_cons]
      rw [List.nodup_cons] at hnd
      by_cases e : v = i
      · subst e
        rw [hn v, if_pos rfl, blk_nil_of (fun w hw => by
          rw [hn w, if_neg (show ¬ (w = v) from fun h => hnd.1 (h ▸ hw))]), List.append_nil]
      · rw [hn v, if_neg e, List.replicate_zero, List.nil_append]
        exact ih hnd.2 (by simpa [Ne.symm e] using hi)

theorem one_lt_p : 1 < p := (Fact.out : p.Prime).one_lt

theorem val_one' : (1 : ZMod p).val = 1 := by
  haveI : Fact (1 < p) := ⟨one_lt_p⟩
  exact ZMod.val_one p

theorem val_neg_one' : (-1 : ZMod p).val = p - 1 := by
  rw [ZMod.neg_val, if_neg one_ne_zero, val_one']

theorem cf_C (c : ZMod p) (v : ℕ) : cf (C c) v = 0 := by
  rw [cf, coeff_C, if_neg]
  intro h; have := congrArg (fun f => f v) h; simp at this

theorem cf_X (i v : ℕ) : cf (X i : Pang.Poly p) v = if v = i then 1 else 0 := by
  rw [cf, coeff_X']
  by_cases e : v = i
  · subst e; simp
  · rw [if_neg, if_neg e]
    intro h; exact e (Finsupp.single_left_injective one_ne_zero h).symm

theorem coeff0_X (i : ℕ) : coeff 0 (X i : Pang.Poly p) = 0 := by
  rw [coeff_X', if_neg]
  intro h; have := congrArg (fun f => f i) h; simp at this

theorem mlt_C (vs : List ℕ) (c : ZMod p) : mlt vs (C c) = [] := by
  unfold mlt; simp only [cf_C, ZMod.val_zero]; exact blk_zero vs

theorem trF_C (vs : List ℕ) (c : ZMod p) : trF vs (C c) = .mod (-c).val [] := by
  rw [trF, mlt_C, res, coeff_C, if_pos rfl]

theorem trF_zero (vs : List ℕ) : trF vs (0 : Pang.Poly p) = .mod 0 [] := by
  have := trF_C (p := p) vs 0
  rw [map_zero] at this; rw [this]; simp

theorem trF_X {vs : List ℕ} (hnd : vs.Nodup) {i : ℕ} (hi : i ∈ vs) :
    trF vs (X i : Pang.Poly p) = .mod 0 [.var i] := by
  rw [trF, res, coeff0_X, neg_zero, ZMod.val_zero, mlt,
    blk_single hnd hi (k := 1) (fun v => by rw [cf_X]; split_ifs <;> simp [val_one'])]
  rfl

theorem trF_Xsub {vs : List ℕ} (hnd : vs.Nodup) {i : ℕ} (hi : i ∈ vs) :
    trF vs (X i - 1 : Pang.Poly p) = .mod 1 [.var i] := by
  have hc : ∀ v, cf (X i - 1 : Pang.Poly p) v = if v = i then 1 else 0 := by
    intro v
    have : cf (X i - 1 : Pang.Poly p) v = cf (X i) v - cf (C 1) v := by
      simp [cf, coeff_sub]
    rw [this, cf_C, sub_zero, cf_X]
  rw [trF, res, mlt, blk_single hnd hi (k := 1) (fun v => by rw [hc]; split_ifs <;> simp [val_one'])]
  have : coeff 0 (X i - 1 : Pang.Poly p) = -1 := by
    rw [coeff_sub, coeff0_X, coeff_one, if_pos rfl]; ring
  rw [this, neg_neg, val_one']; rfl

theorem trF_oneSub {vs : List ℕ} (hnd : vs.Nodup) {i : ℕ} (hi : i ∈ vs) :
    trF vs (1 - X i : Pang.Poly p) = .mod (p - 1) (List.replicate (p - 1) (.var i)) := by
  have hc : ∀ v, cf (1 - X i : Pang.Poly p) v = if v = i then -1 else 0 := by
    intro v
    have : cf (1 - X i : Pang.Poly p) v = cf (C 1) v - cf (X i) v := by
      simp [cf, coeff_sub]
    rw [this, cf_C, zero_sub, cf_X]; split_ifs <;> simp
  rw [trF, res, mlt, blk_single hnd hi (k := p - 1) (fun v => by
    rw [hc]; split_ifs <;> simp [val_neg_one'])]
  have : coeff 0 (1 - X i : Pang.Poly p) = 1 := by
    rw [coeff_sub, coeff0_X, coeff_one, if_pos rfl]; ring
  rw [this, val_neg_one']

theorem single_sub {a : Fm} {l : List Fm} (h : a ∈ l) : [a] ⊆ l := by simpa using h

/-! ## Simulation of the rules -/

theorem good_trF (hd : 1 ≤ b.d) (vs : List ℕ) {N : ℕ} (hN : p * vs.length ≤ N) (hw : N + 1 ≤ b.w)
    (h : Pang.Poly p) : Good b (trF vs h) :=
  good_vars (vars_blk _ _) hd (by have := length_mlt vs h; omega)

theorem good_var (hw : 1 ≤ b.w) (i : ℕ) : Good b (.var i) :=
  ⟨by simp [Fm.depth], by simp [Fm.size]; omega⟩

theorem ok_trS {vs : List ℕ} {L : Pang.Line p} {Γ : List Fm} {Δ0 : List Fm}
    (hg : ∀ h : Pang.Poly p, Good b (trF vs h)) (hΓ : ∀ φ ∈ Γ ++ Δ0, Good b φ)
    (hl : Γ.length + Δ0.length + L.card ≤ b.k) : Ok b (Γ, Δ0 ++ (trS vs L).2) := by
  refine ⟨by simp [trS]; omega, fun φ hφ => ?_⟩
  simp only [List.mem_append] at hφ
  rcases hφ with h | h | h
  · exact hΓ φ (List.mem_append_left _ h)
  · exact hΓ φ (List.mem_append_right _ h)
  · obtain ⟨q, _, rfl⟩ := List.mem_map.1 h; exact hg q

theorem sim_weak {H : List Seq} {vs : List ℕ} {L L' : Pang.Line p} (hL : trS vs L ∈ H)
    (h : L ⊆ L') (hg : ∀ h : Pang.Poly p, Good b (trF vs h)) (hc : L'.card ≤ b.k) :
    DR p F b H 1 (trS vs L') :=
  dr_weak (dr_hyp hL) (by simp [trS]) (trS_sub h)
    (ok_trS (Γ := []) (Δ0 := []) (L := L') hg (by simp) (by simp only [List.length_cons, List.length_nil]; omega))

theorem sim_false {H : List Seq} {vs : List ℕ} {L L' : Pang.Line p} (hL : trS vs L ∈ H)
    {c : ZMod p} (hc : c ≠ 0) (_hmem : (C c : Pang.Poly p) ∈ L) (h : L.erase (C c) ⊆ L')
    (hg : ∀ h : Pang.Poly p, Good b (trF vs h)) (hk : L'.card + 1 ≤ b.k) :
    DR p F b H 4 (trS vs L') := by
  have hr : (-c).val % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
    intro h0; exact hc (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 h0))
  have nf : DR p F b H 1 ([trF vs (C c)], []) := by
    rw [trF_C]; exact dr_nilF hr (by have := hg (C c); rwa [trF_C] at this) (by omega)
  have := dr_cut (Γ := []) (Δ := (trS vs L').2) (trF vs (C c)) (dr_hyp hL) nf
    (by simp [trS]) (trS_sub_erase h) (by simp) (by simp)
    (ok_trS (Γ := []) (Δ0 := [trF vs (C c)]) (L := L') hg (by simp [hg])
      (by simp only [List.length_cons, List.length_nil]; omega))
    (ok_trS (Γ := [trF vs (C c)]) (Δ0 := []) (L := L') hg (by simp [hg])
      (by simp only [List.length_cons, List.length_nil]; omega))
  exact dr_le this (by omega)

theorem sim_zeroL {H : List Seq} {vs : List ℕ} {L' : Pang.Line p} (h0 : (0 : Pang.Poly p) ∈ L')
    (hg : ∀ h : Pang.Poly p, Good b (trF vs h)) (hc : L'.card ≤ b.k) (hk : 1 ≤ b.k) :
    DR p F b H 2 (trS vs L') := by
  have n0 : DR p F b H 1 ([], [trF vs (0 : Pang.Poly p)]) := by
    rw [trF_zero]; exact dr_nil (Nat.zero_mod p) (by have := hg 0; rwa [trF_zero] at this) hk
  exact dr_weak n0 (by simp) (single_sub (mem_trS h0))
    (ok_trS (Γ := []) (Δ0 := []) (L := L') hg (by simp) (by simp only [List.length_cons, List.length_nil]; omega))

theorem sim_bool {H : List Seq} {vs : List ℕ} (hnd : vs.Nodup) {i : ℕ} (hi : i ∈ vs)
    (_hd : 1 ≤ b.d) (hw : 2 ≤ b.w) (hg : ∀ h : Pang.Poly p, Good b (trF vs h)) (hk : 5 ≤ b.k) :
    DR p F b H 14 (trS vs ({X i, X i - 1} : Pang.Line p)) := by
  have gx : Good b (.var i) := good_var (by omega) i
  have g0 : Good b (.mod 0 [.var i]) := by have := hg (X i); rwa [trF_X hnd hi] at this
  have gn : Good b (.mod 0 ([] : List Fm)) := good_mod_sub (List.nil_sublist _) g0
  have n0 := dr_nil (p := p) (F := F) (H := H) (r := 0) (Nat.zero_mod p) gn (by omega)
  have a6 := dr_a6 (p := p) (F := F) (H := H) 0 (.var i) [] g0 (by omega)
  have t1 := dr_cut (Γ := []) (Δ := [.var i, .mod 0 [.var i]]) (.mod 0 []) n0 a6
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have a5 := dr_a5 (p := p) (F := F) (H := H) (r := 1) (s := 0) (.var i) [] (by simp)
    (good_mod_r g0) (by omega)
  have t2 := dr_cut (Γ := [.var i]) (Δ := [.mod 1 [.var i]]) (.mod 0 []) n0 a5
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  have t3 := dr_cut (Γ := []) (Δ := [.mod 0 [.var i], .mod 1 [.var i]]) (.var i) t1 t2
    (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
  refine dr_weak t3 (by simp) ?_ ?_
  · intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl
    · rw [← trF_X (p := p) hnd hi]; exact mem_trS (by simp)
    · rw [← trF_Xsub (p := p) hnd hi]; exact mem_trS (by simp)
  · have := ok_trS (Γ := []) (Δ0 := []) (L := ({X i, X i - 1} : Pang.Line p)) hg (by simp)
      (by simp; exact (Finset.card_le_two).trans (by omega))
    simpa using this

theorem sim_comb {H : List Seq} {vs : List ℕ} {N : ℕ} (hN : 2 * p * p * vs.length ≤ N)
    (hw : N + 1 ≤ b.w) (hd : 1 ≤ b.d) (hk2 : 2 * p + 1 ≤ b.k) (hk5 : 5 ≤ b.k)
    {L1 L2 L' : Pang.Line p} (h1 : trS vs L1 ∈ H) (h2 : trS vs L2 ∈ H)
    {f g : Pang.Poly p} (a c : ZMod p)
    (hL' : insert (C a * f + C c * g) (L1.erase f ∪ L2.erase g) ⊆ L')
    (hg : ∀ h : Pang.Poly p, Good b (trF vs h)) (hk : L'.card + 2 ≤ b.k) :
    DR p F b H (combC p N + 6) (trS vs L') := by
  have core := comb_core (H := H) (F := F) hk2 hk5 hd vs hN hw f g a c
  have hmem : trF vs (C a * f + C c * g) ∈ (trS vs L').2 :=
    mem_trS (hL' (Finset.mem_insert_self _ _))
  have s1 : L1.erase f ⊆ L' := fun x hx =>
    hL' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have s2 : L2.erase g ⊆ L' := fun x hx =>
    hL' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
  have x1 := dr_cut (Γ := [trF vs g]) (Δ := (trS vs L').2) (trF vs f) (dr_hyp h1) core
    (by simp [trS]) (trS_sub_erase s1) (by sbt) (single_sub hmem)
    (ok_trS (Γ := [trF vs g]) (Δ0 := [trF vs f]) (L := L') hg (by simp [hg])
      (by simp only [List.length_cons, List.length_nil]; omega))
    (ok_trS (Γ := [trF vs f, trF vs g]) (Δ0 := []) (L := L') hg (by simp [hg])
      (by simp only [List.length_cons, List.length_nil]; omega))
  have x2 := dr_cut (Γ := []) (Δ := (trS vs L').2) (trF vs g) (dr_hyp h2) x1
    (by simp [trS]) (trS_sub_erase s2) (by simp) (List.Subset.refl _)
    (ok_trS (Γ := []) (Δ0 := [trF vs g]) (L := L') hg (by simp [hg])
      (by simp only [List.length_cons, List.length_nil]; omega))
    (ok_trS (Γ := [trF vs g]) (Δ0 := []) (L := L') hg (by simp [hg])
      (by simp only [List.length_cons, List.length_nil]; omega))
  exact dr_le x2 (by omega)

theorem sim_mul {H : List Seq} {vs : List ℕ} {N : ℕ} (hN : 2 * p * p * vs.length ≤ N)
    (hw : N + 1 ≤ b.w) (hd : 1 ≤ b.d) (hk2 : 2 * p + 1 ≤ b.k) (hk5 : 5 ≤ b.k)
    {L L' : Pang.Line p} (hL : trS vs L ∈ H) {f g : Pang.Poly p} (hf : f ∈ L)
    (hdeg : (f * g).totalDegree ≤ 1) (hL' : insert (f * g) (L.erase f) ⊆ L')
    (hg : ∀ h : Pang.Poly p, Good b (trF vs h)) (hk : L'.card + 2 ≤ b.k) :
    DR p F b H (combC p N + 6) (trS vs L') := by
  by_cases h0 : f * g = 0
  · have hm : (0 : Pang.Poly p) ∈ L' := h0 ▸ hL' (Finset.mem_insert_self _ _)
    exact dr_le (sim_zeroL hm hg (by omega) (by omega)) (by omega)
  have hf0 : f ≠ 0 := fun e => h0 (by rw [e, zero_mul])
  have hg0 : g ≠ 0 := fun e => h0 (by rw [e, mul_zero])
  have hsum := totalDegree_mul_of_isDomain hf0 hg0
  have h1 : L.erase f ⊆ L' := fun x hx => hL' (Finset.mem_insert_of_mem hx)
  rcases Nat.eq_zero_or_pos g.totalDegree with hg1 | hg1
  · have eg := totalDegree_eq_zero_iff_eq_C.mp hg1
    have e : f * g = C (coeff 0 g) * f + C 0 * f := by
      rw [map_zero, zero_mul, add_zero, mul_comm]
      exact congrArg (fun x => x * f) eg
    rw [e] at hL'
    exact sim_comb hN hw hd hk2 hk5 hL hL (coeff 0 g) 0 (by rwa [Finset.union_self]) hg hk
  · have hf1 : f.totalDegree = 0 := by omega
    have ef := totalDegree_eq_zero_iff_eq_C.mp hf1
    have hc : coeff 0 f ≠ 0 := fun e => hf0 (by rw [ef, e, map_zero])
    rw [ef] at h1 hf
    exact dr_le (sim_false hL hc hf h1 hg (by omega)) (by omega)

omit [Fact p.Prime] in
/-- Families indexed by a list of any type. -/
theorem db_familyA {α : Type} {H : List Seq} {m : ℕ} (S : α → Seq) :
    ∀ R : List α, (∀ r ∈ R, DB p F b H m [S r]) → DB p F b H (R.length * m) (R.map S)
  | [], _ => db_mono (db_hyp (T := []) (by simp)) (Nat.zero_le _) (by simp) (fun _ h => h)
  | r :: R, h => by
      have h1 := h r (by simp)
      have h2 := db_familyA S R (fun r' hr' => h r' (by simp [hr']))
      have := db_seq h1 (db_mono h2 le_rfl (fun _ h => h) (fun _ h => List.mem_append_left _ h))
      refine db_mono this (by simp; ring_nf; omega) (fun _ h => h) (fun _ h => h)

theorem cf_oneSub (i v : ℕ) : cf (1 - X i : Pang.Poly p) v = if v = i then -1 else 0 := by
  have : cf (1 - X i : Pang.Poly p) v = cf (C 1) v - cf (X i) v := by
    simp [cf, coeff_sub]
  rw [this, cf_C, zero_sub, cf_X]; split_ifs <;> simp

theorem var_mem_vars (l : Literal) : l.var ∈ (litPoly l : Pang.Poly p).vars := by
  rw [mem_vars]
  refine ⟨Finsupp.single l.var 1, ?_, by simp⟩
  rw [mem_support_iff]
  show cf (litPoly l : Pang.Poly p) l.var ≠ 0
  unfold litPoly
  split_ifs
  · rw [cf_oneSub, if_pos rfl]; exact neg_ne_zero.2 one_ne_zero
  · rw [cf_X, if_pos rfl]; exact one_ne_zero

theorem good_litFm (hw : 2 ≤ b.w) (l : Literal) : Good b (litFm l) := by
  unfold litFm; split_ifs
  · exact ⟨by simp [Fm.depth], by simp [Fm.size]; omega⟩
  · exact ⟨by simp [Fm.depth], by simp [Fm.size]; omega⟩

theorem good_clauseFm (hd : 1 ≤ b.d) {C : Clause} (hw : 2 * C.card + 1 ≤ b.w) :
    Good b (clauseFm C) := by
  refine ⟨(depth_clauseFm C).trans hd, ?_⟩
  unfold clauseFm; rw [size_or]
  have : sizeL (C.toList.map litFm) ≤ C.toList.length * 2 := by
    have h := List.sum_le_card_nsmul ((C.toList.map litFm).map Fm.size) 2 (by
      intro x hx
      simp only [List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨l, _, rfl⟩ := hx
      unfold litFm; split_ifs <;> simp [Fm.size])
    simpa [sizeL] using h
  rw [Finset.length_toList] at this
  omega

/-- A literal implies the translation of its equation, in `4 p + 7` lines. -/
theorem sim_lit {H : List Seq} {vs : List ℕ} (hnd : vs.Nodup) (l : Literal) (hl : l.var ∈ vs)
    (hd : 1 ≤ b.d) (hw : p + 1 ≤ b.w) (hk : 5 ≤ b.k) :
    DR p F b H (4 * p + 7) ([litFm l], [trF vs (litPoly l : Pang.Poly p)]) := by
  have hp1 := (one_lt_p (p := p))
  obtain ⟨x, pos⟩ := l
  have gx : Good b (.var x) := good_var (by omega) x
  cases pos
  · have e1 : litFm ⟨x, false⟩ = .neg (.var x) := by simp [litFm]
    have e2 : (litPoly ⟨x, false⟩ : Pang.Poly p) = X x := by simp [litPoly]
    rw [e1, e2, trF_X hnd hl]
    have g0 : Good b (.mod 0 [.var x]) :=
      good_vars (by simp) hd (by simp; omega)
    have gn : Good b (.mod 0 ([] : List Fm)) := good_mod_sub (List.nil_sublist _) g0
    have n0 := dr_nil (p := p) (F := F) (H := H) (r := 0) (Nat.zero_mod p) gn (by omega)
    have a6 := dr_a6 (p := p) (F := F) (H := H) 0 (.var x) [] g0 (by omega)
    have t1 := dr_cut (Γ := []) (Δ := [.var x, .mod 0 [.var x]]) (.mod 0 []) n0 a6
      (by sbt) (by sbt) (by sbt) (by sbt) (by okt) (by okt)
    have gneg : Good b (.neg (.var x)) := ⟨by simp [Fm.depth], by simp [Fm.size]; omega⟩
    have t2 := db_trans t1 (db_line (p := p) (F := F) (H := [([], [.var x, .mod 0 [.var x]])])
      (step_negL (.var x) [] [.mod 0 [.var x]] (by simp)) (by okt))
      (fun _ h => List.mem_append_right _ h) le_rfl
    exact dr_le t2 (by omega)
  · have e1 : litFm ⟨x, true⟩ = .var x := by simp [litFm]
    have e2 : (litPoly ⟨x, true⟩ : Pang.Poly p) = 1 - X x := by simp [litPoly]
    rw [e1, e2, trF_oneSub hnd hl]
    have g : Good b (.mod 0 (List.replicate (p - 1) (.var x))) :=
      good_vars (fun ψ hψ => ⟨x, (List.mem_replicate.1 hψ).2⟩) hd (by simp; omega)
    have := rep_true (p := p) (F := F) (H := H) (by omega) gx g (p - 1) le_rfl
    rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)] at this
    exact dr_le this (by omega)

theorem sim_init {H : List Seq} {vs : List ℕ} (hnd : vs.Nodup) {C : Clause} (hC : C ∈ F)
    (hV : ∀ l ∈ C, l.var ∈ vs) (hd : 1 ≤ b.d) (hw2 : 2 * C.card + 1 ≤ b.w) (hw : p + 1 ≤ b.w)
    (hg : ∀ h : Pang.Poly p, Good b (trF vs h)) (hk : C.card + 2 ≤ b.k) (hk5 : 5 ≤ b.k) :
    DR p F b H (C.card * (4 * p + 8) + 6) (trS vs (Pang.clauseLine C : Pang.Line p)) := by
  have hp1 := one_lt_p (p := p)
  set Δ := (trS vs (Pang.clauseLine C : Pang.Line p)).2 with hΔ
  have hcard : (Pang.clauseLine C : Pang.Line p).card ≤ C.card := Finset.card_image_le
  have gcl := good_clauseFm (b := b) hd hw2
  have okl : ∀ φ : Fm, Good b φ → Ok b ([φ], Δ) := fun φ gφ =>
    ok_trS (Γ := [φ]) (Δ0 := []) hg (by simp [gφ])
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hD : ∀ l ∈ C.toList, DR p F b H (4 * p + 8) ([litFm l], Δ) := fun l hl =>
    dr_weak (sim_lit hnd l (hV l (Finset.mem_toList.1 hl)) hd hw hk5) (List.Subset.refl _)
      (single_sub (mem_trS (Finset.mem_image_of_mem _ (Finset.mem_toList.1 hl))))
      (okl _ (good_litFm (by omega) l))
  have fam := db_familyA (p := p) (F := F) (b := b) (H := H) (m := 4 * p + 8)
    (fun l => ([litFm l], Δ)) C.toList hD
  have orL : DB p F b (H ++ C.toList.map (fun l => ([litFm l], Δ))) 1 [([clauseFm C], Δ)] :=
    db_line (step_orL (C.toList.map litFm) [] Δ (fun φ hφ => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hφ
      exact List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩))) (okl _ gcl)
  have t := db_trans fam orL (fun _ h => h) le_rfl
  have hcl : DR p F b H 1 ([], [clauseFm C]) :=
    db_line (step_hyp hC) ⟨by simp; omega, by simp [gcl]⟩
  have := dr_cut (Γ := []) (Δ := Δ) (clauseFm C) hcl t (by simp) (by simp) (by simp)
    (List.Subset.refl _)
    (ok_trS (Γ := []) (Δ0 := [clauseFm C]) hg (by simp [gcl])
      (by simp only [List.length_cons, List.length_nil]; omega))
    (okl _ gcl)
  refine dr_le this ?_
  rw [Finset.length_toList]; omega

/-- Cost of one Pang node. -/
def stepC (p N W : ℕ) : ℕ := combC p N + W * (4 * p + 8) + 20

theorem sim_step {Φ : CNF} {V : Finset ℕ} {H : List Seq} {vs : List ℕ}
    (hvs : ∀ v, v ∈ vs ↔ v ∈ V) (hnd : vs.Nodup) {N W : ℕ} (hN : 2 * p * p * vs.length ≤ N)
    (hw : N + 2 * W + p + 1 ≤ b.w) (hd : 1 ≤ b.d) (hk : W + 2 * p + 6 ≤ b.k)
    (hΦ : ∀ C ∈ Φ, C.card ≤ W) {Ls : List (Pang.Line p)} {L : Pang.Line p}
    (hinf : Pang.Infer Φ V Ls L) (hprem : ∀ M ∈ Ls, trS vs M ∈ H) (hcard : L.card ≤ W)
    (hwf : Pang.WF V L) : DR p Φ b H (stepC p N W) (trS vs L) := by
  have hpN : p * vs.length ≤ N := by
    have h1 : p * vs.length ≤ (2 * p) * (p * vs.length) :=
      Nat.le_mul_of_pos_left _ (by have := one_lt_p (p := p); omega)
    have h2 : (2 * p) * (p * vs.length) = 2 * p * p * vs.length := by ring
    omega
  have hg : ∀ h : Pang.Poly p, Good b (trF vs h) := good_trF hd vs hpN (by omega)
  have hp1 := one_lt_p (p := p)
  have hpw : p + 1 ≤ b.w := by omega
  unfold stepC
  cases hinf with
  | init C hC =>
      have hV : ∀ l ∈ C, l.var ∈ vs := fun l hl =>
        (hvs _).2 ((hwf _ (Finset.mem_image_of_mem _ hl)).2 _ (var_mem_vars l))
      have hcC := hΦ C hC
      exact dr_le (sim_init hnd hC hV hd (by omega) hpw hg (by omega) (by omega))
        (by nlinarith)
  | zero => exact dr_le (sim_zeroL (by simp) hg (by omega) (by omega)) (by omega)
  | bool i hi => exact dr_le (sim_bool hnd ((hvs i).2 hi) hd (by omega) hg (by omega)) (by omega)
  | weak L' h => exact dr_le (sim_weak (hprem _ (by simp)) h hg (by omega)) (by omega)
  | falseConst c hc hmem L' h =>
      exact dr_le (sim_false (hprem _ (by simp)) hc hmem h hg (by omega)) (by omega)
  | comb hf hg' α β L' h =>
      exact dr_le (sim_comb hN (by omega) hd (by omega) (by omega) (hprem _ (by simp))
        (hprem _ (by simp)) α β h hg (by omega)) (by omega)
  | mul hf g' hdeg _ L' h =>
      exact dr_le (sim_mul hN (by omega) hd (by omega) (by omega) (hprem _ (by simp)) hf hdeg h
        hg (by omega)) (by omega)

/-! ## The embedding -/

/-- The line bound used for a refutation with `|V|` variables and line width `W`. -/
def pangBd (p n W : ℕ) : Bd := ⟨1, 2 * p * p * n + 2 * W + p + 1, W + 2 * p + 6⟩

/-- **`Pang.Refutation` into `FRefutes p 1`.**  A dag-like `Res(lin F_p)` refutation of `Φ` with
`S` nodes over the variables `V`, all of whose lines have at most `W` equations, and with every
clause of `Φ` of width at most `W`, gives a depth-1 AC0[p] Frege refutation of `Φ` (each equation
`c + Σ c_v x_v = 0` becomes the gate `MOD_{p,-c}` over `x_v` repeated `c_v` times; a line becomes
the succedent of a sequent) with at most `S · stepC p (2 p² |V|) W` lines, each of at most
`W + 2 p + 6` formulas of size at most `2 p² |V| + 2 W + p + 1`. -/
theorem pang_to_frefutes {Φ : CNF} {V : Finset ℕ} (R : Pang.Refutation Φ V p) (W : ℕ)
    (hW : ∀ i < R.S, (R.line i).card ≤ W) (hΦ : ∀ C ∈ Φ, C.card ≤ W) :
    ∃ L, FRefutes p 1 Φ L ∧ L.length ≤ R.S * stepC p (2 * p * p * V.card) W ∧
      fSize L ≤ R.S * stepC p (2 * p * p * V.card) W *
        ((W + 2 * p + 6) * (2 * p * p * V.card + 2 * W + p + 1)) := by
  set vs := V.sort (· ≤ ·) with hvsdef
  have hvs : ∀ v, v ∈ vs ↔ v ∈ V := fun v => Finset.mem_sort _
  have hnd : vs.Nodup := Finset.sort_nodup _ _
  have hlen : vs.length = V.card := Finset.length_sort _
  set N := 2 * p * p * V.card
  set b := pangBd p V.card W
  set K := stepC p N W
  have key : ∀ i ≤ R.S, DB p Φ b [] (i * K) ((List.range i).map (fun j => trS vs (R.line j))) := by
    intro i
    induction i with
    | zero => intro _; exact db_mono (db_hyp (T := []) (by simp)) (by simp) (by simp) (fun _ h => h)
    | succ i ih =>
        intro hi
        have hi' : i < R.S := by omega
        have st := sim_step (b := b) (H := [] ++ (List.range i).map (fun j => trS vs (R.line j)))
          hvs hnd (N := N) (W := W) (by rw [hlen]) (by simp [b, pangBd, N])
          (by simp [b, pangBd]) (by simp [b, pangBd]) hΦ (R.infer i hi')
          (fun M hM => by
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hM
            have := R.prem_lt i hi' j hj
            exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 this, rfl⟩))
          (hW i hi') (R.wf i hi')
        have := db_seq (ih (by omega)) st
        refine db_mono this (by ring_nf; omega) (fun S hS => ?_) (fun _ h => h)
        rw [List.range_succ, List.map_append] at hS
        simpa using hS
  obtain ⟨L, hP, hT, hl, hdep, hsize⟩ := db_proof (key R.S le_rfl)
  have hS := R.S_pos
  have hmem : trS vs (R.line (R.S - 1)) ∈ L :=
    hT _ (List.mem_map.2 ⟨R.S - 1, List.mem_range.2 (by omega), rfl⟩)
  rw [R.last] at hmem
  have e : trS vs (∅ : Pang.Line p) = ([], []) := by simp [trS]
  rw [e] at hmem
  exact ⟨L, ⟨hP, hdep, hmem⟩, hl, hsize⟩

end

end FModPang
