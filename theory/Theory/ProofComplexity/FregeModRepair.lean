import Theory.ProofComplexity.FregeModArith
import Theory.ProofComplexity.FregeModElim

/-!
# Sanity checks for the repaired `MOD_p` axioms of `FStep`

On 2026-11-20 the `MOD_p` defining axioms of the pinned calculus `FStep` (`AC0pFrege.lean`) were
repaired so that residues are read modulo `p`:
* `⊢ MOD_{p,r}()` for every `r ≡ 0` (was: only `r = 0`);
* `MOD_{p,r}(φ, l), φ ⊢ MOD_{p,s}(l)` and `φ, MOD_{p,s}(l) ⊢ MOD_{p,r}(φ, l)` for every `s` with
  `s + 1 ≡ r` (was: only `s = r + p - 1`);
* `MOD_{p,r}() ⊢` for `r ≢ 0`, `MOD_{p,r}(φ, l) ⊢ φ, MOD_{p,r}(l)` and
  `MOD_{p,r}(l) ⊢ φ, MOD_{p,r}(φ, l)` (unchanged).
The pre-repair calculus is kept as `FStepLegacy`; the defect results (`FModArith.nd_*`,
`FModElim.ac0pFregeLBLegacy_iff`) are about it.

This file shows that the defect is gone:
* `d_mod_p_nil`, `d_true_arg`, `d_insert`: the sequents of the legacy non-derivability results
  `FModArith.nd_mod_p_nil`, `FModArith.nd_true_arg` (for the residue `1` and `l = []`, from the
  unit clause `x_i`) and `FModArith.nd_insert` are derivable;
* `d_mod_congr`: `MOD_{p,r}(l) ⊢ MOD_{p,r'}(l)` whenever `r ≡ r'`, so the choice of natural
  number representatives of residues is immaterial and the calculus is the standard one with
  residues in `ℤ/p` (each instance of the standard axioms is an instance here, and conversely up
  to these derivable conversions);
* `g0_not_model`, `sig_fails`: the `G = {0}` model behind MOD elimination is not a model of the
  repaired calculus, and its syntactic form `FModElim.sig` sends the axiom `⊢ MOD_{p,p}()` to the
  false sequent `⊢ OR()`; so the proof of `FModElim.ac0pFregeLBLegacy_iff` does not transfer.
  Only the trivial direction `FModElim.ac0pFregeLB_bd : AC0pFregeLB p → BDFregeLB p` holds for the
  repaired target; the converse is the content of R4 and is not claimed either way.
-/

namespace SATurday.ProofComplexity

namespace FModRepair

open Fm

variable {p : ℕ} {F : CNF}

/-- `S` is a line of some `FProof p F`. -/
def Der (p : ℕ) (F : CNF) (S : Seq) : Prop := ∃ L, FProof p F L ∧ S ∈ L

theorem der_of_step {S : Seq} (h : FStep p F [] S) : Der p F S :=
  ⟨[S], fun k hk => by simp at hk; subst hk; exact h, by simp⟩

theorem der_weak {T S : Seq} (hT : Der p F T) (h1 : T.1 ⊆ S.1) (h2 : T.2 ⊆ S.2) : Der p F S := by
  obtain ⟨L, hL, hm⟩ := hT
  exact ⟨L ++ [S], fproof_snoc hL (step_weak hm h1 h2), by simp⟩

theorem der_cut {Γ Δ : List Fm} (χ : Fm) (h1 : Der p F (Γ, χ :: Δ)) (h2 : Der p F (χ :: Γ, Δ)) :
    Der p F (Γ, Δ) := by
  obtain ⟨L1, hL1, m1⟩ := h1
  obtain ⟨L2, hL2, m2⟩ := h2
  exact ⟨L1 ++ L2 ++ [(Γ, Δ)], fproof_snoc (fproof_append hL1 hL2)
    (step_cut χ (List.mem_append_left _ m1) (List.mem_append_right _ m2)), by simp⟩

/-- Cut on `χ` with weakening of both premises. -/
theorem der_cutw {Γ Δ : List Fm} (χ : Fm) {T U : Seq} (hT : Der p F T) (hU : Der p F U)
    (h1 : T.1 ⊆ Γ) (h2 : T.2 ⊆ χ :: Δ) (h3 : U.1 ⊆ χ :: Γ) (h4 : U.2 ⊆ Δ) : Der p F (Γ, Δ) :=
  der_cut χ (der_weak hT h1 h2) (der_weak hU h3 h4)

theorem der_ax (φ : Fm) : Der p F ([φ], [φ]) := der_of_step (step_ax φ)

theorem der_nil {r : ℕ} (hr : r % p = 0) : Der p F ([], [.mod r []]) :=
  der_of_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))))

theorem der_nilF {r : ℕ} (hr : r % p ≠ 0) : Der p F ([.mod r []], []) :=
  der_of_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))))

theorem der_a3 {r s : ℕ} (φ : Fm) (l : List Fm) (h : (s + 1) % p = r % p) :
    Der p F ([.mod r (φ :: l), φ], [.mod s l]) :=
  der_of_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, s, φ, l, h, rfl⟩)))))))

theorem der_a4 (r : ℕ) (φ : Fm) (l : List Fm) : Der p F ([.mod r (φ :: l)], [φ, .mod r l]) :=
  der_of_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨r, φ, l, rfl⟩))))))))

theorem der_a5 {r s : ℕ} (φ : Fm) (l : List Fm) (h : (s + 1) % p = r % p) :
    Der p F ([φ, .mod s l], [.mod r (φ :: l)]) :=
  der_of_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨r, s, φ, l, h, rfl⟩)))))))))

theorem der_a6 (r : ℕ) (φ : Fm) (l : List Fm) : Der p F ([.mod r l], [φ, .mod r (φ :: l)]) :=
  der_of_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨r, φ, l, rfl⟩))))))))))

/-! ## The legacy non-derivable sequents are derivable -/

/-- `⊢ MOD_{p,p}()` is an axiom (contrast `FModArith.nd_mod_p_nil`). -/
theorem d_mod_p_nil : Der p F ([], [.mod p []]) := der_nil (Nat.mod_self p)

/-- From `⊢ ψ`, derive `⊢ MOD_{p,1}(ψ)`. -/
theorem der_mod_one {ψ : Fm} (h : Der p F ([], [ψ])) : Der p F ([], [.mod 1 [ψ]]) := by
  have a := der_a5 (F := F) (p := p) (r := 1) (s := 0) ψ [] rfl
  have b : Der p F ([ψ], [.mod 1 [ψ]]) :=
    der_cutw (.mod 0 []) (der_nil (Nat.zero_mod p)) a (by simp) (by simp) (by simp)
      (by simp)
  exact der_cutw ψ h b (by simp) (by simp) (by simp) (by simp)

/-- A `MOD` gate with a true argument is derivable in the succedent: from the unit clause `x_i`,
`⊢ MOD_{p,1}(x_i)` (contrast `FModArith.nd_true_arg`, which rules this out for the legacy
calculus for every residue whenever `F` is satisfiable with `x_i` true, e.g. `F = {{x_i}}`). -/
theorem d_true_arg {i : ℕ} (hC : ({⟨i, true⟩} : Clause) ∈ F) :
    Der p F ([], [.mod 1 [.var i]]) := by
  have e : clauseFm ({⟨i, true⟩} : Clause) = .or [.var i] := by
    simp [clauseFm, litFm]
  have h0 : Der p F ([], [.or [.var i]]) := by
    rw [← e]; exact der_of_step (step_hyp hC)
  have h1 : Der p F ([.or [.var i]], [.var i]) := by
    obtain ⟨L, hL, hm⟩ := der_ax (p := p) (F := F) (.var i)
    exact ⟨L ++ [([.or [.var i]], [.var i])], fproof_snoc hL
      (step_orL [.var i] [] [.var i] (fun φ hφ => by simp at hφ; subst hφ; exact hm)), by simp⟩
  exact der_mod_one (der_cutw (.or [.var i]) h0 h1 (by simp) (by simp) (by simp) (by simp))

theorem der_rep_true (φ : Fm) :
    ∀ k, Der p F ([φ], [.mod (k % p) (List.replicate k φ)])
  | 0 => der_weak (T := ([], [.mod (0 % p) []])) (der_nil (by simp)) (by simp) (by simp)
  | k + 1 => by
      have a := der_a5 (F := F) (r := (k + 1) % p) (s := k % p) φ (List.replicate k φ)
        (by rw [Nat.mod_add_mod, Nat.mod_mod])
      rw [List.replicate_succ]
      exact der_cutw (.mod (k % p) (List.replicate k φ)) (der_rep_true φ k) a (by simp)
        (by simp) (by simp) (by simp)

theorem der_rep_false (φ : Fm) : ∀ k, Der p F ([], [φ, .mod 0 (List.replicate k φ)])
  | 0 => der_weak (der_nil (Nat.zero_mod p)) (by simp) (by simp)
  | k + 1 => by
      rw [List.replicate_succ]
      exact der_cutw (.mod 0 (List.replicate k φ)) (der_rep_false φ k) (der_a6 0 φ (List.replicate k φ)) (by simp)
        (by simp) (by simp) (by simp)

/-- Insertion of `p` copies: `⊢ MOD_{p,0}(φ, …, φ)` (`p` copies) for every `φ`. -/
theorem der_insert (φ : Fm) : Der p F ([], [.mod 0 (List.replicate p φ)]) := by
  have a := der_rep_true (p := p) (F := F) φ p
  rw [Nat.mod_self] at a
  exact der_cutw φ (der_rep_false φ p) a (by simp) (by simp) (by simp) (by simp)

/-- `⊢ MOD_{p,0}(X)`, `X` = `p` copies of `x_i`, is derivable (contrast `FModArith.nd_insert`). -/
theorem d_insert (i : ℕ) : Der p F ([], [.mod 0 (FModArith.reps p i)]) := der_insert _

/-! ## Residues are read modulo `p` -/

/-- `MOD_{p,r}(l) ⊢ MOD_{p,r'}(l)` whenever `r ≡ r' (mod p)`. -/
theorem d_mod_congr (hp : 0 < p) :
    ∀ (l : List Fm) {r r' : ℕ}, r % p = r' % p → Der p F ([.mod r l], [.mod r' l])
  | [], r, r', h => by
      by_cases h0 : r % p = 0
      · exact der_weak (der_nil (h ▸ h0)) (by simp) (by simp)
      · exact der_weak (der_nilF h0) (by simp) (by simp)
  | φ :: l, r, r', h => by
      have hs : (r + p - 1 + 1) % p = r % p := by
        rw [show r + p - 1 + 1 = r + p by omega, Nat.add_mod_right]
      have hs' : (r' + p - 1 + 1) % p = r' % p := by
        rw [show r' + p - 1 + 1 = r' + p by omega, Nat.add_mod_right]
      have hss : (r + p - 1) % p = (r' + p - 1) % p :=
        Nat.ModEq.add_right_cancel' 1 (hs.trans (h.trans hs'.symm))
      -- φ true
      have t1 := der_a3 (F := F) φ l hs
      have t2 := d_mod_congr hp l hss
      have t3 := der_a5 (F := F) φ l hs'
      have t12 : Der p F ([.mod r (φ :: l), φ], [.mod (r' + p - 1) l]) :=
        der_cutw (.mod (r + p - 1) l) t1 t2 (by simp) (by simp) (by simp) (by simp)
      have tT : Der p F ([φ, .mod r (φ :: l)], [.mod r' (φ :: l)]) :=
        der_cutw (.mod (r' + p - 1) l) t12 t3 (fun x hx => by simp at hx ⊢; tauto) (by simp)
          (by simp) (by simp)
      -- φ false
      have f1 := der_a4 (p := p) (F := F) r φ l
      have f2 := d_mod_congr hp l h
      have f3 := der_a6 (p := p) (F := F) r' φ l
      have f12 : Der p F ([.mod r (φ :: l)], [φ, .mod r' l]) :=
        der_cutw (.mod r l) f1 f2 (by simp) (fun x hx => by simp at hx ⊢; tauto) (by simp)
          (by simp)
      have fT : Der p F ([.mod r (φ :: l)], [φ, .mod r' (φ :: l)]) :=
        der_cutw (.mod r' l) f12 f3 (by simp) (fun x hx => by simp at hx ⊢; tauto) (by simp)
          (by simp)
      exact der_cutw φ fT tT (by simp) (by simp) (by simp) (by simp)

/-! ## The collapse argument no longer applies -/

/-- The `G = {0}` model of `FModArith` (the model behind MOD elimination) is not a model of the
repaired calculus: for `p ≥ 2` and every assignment, some line of some `FProof p F` is false in it. -/
theorem g0_not_model (hp : 2 ≤ p) (a : Assignment) :
    ∃ L, FProof p F L ∧ ∃ S ∈ L, ¬ FModArith.SeqSatG p FModArith.g0 a S := by
  obtain ⟨L, hL, hm⟩ := d_mod_p_nil (p := p) (F := F)
  refine ⟨L, hL, _, hm, FModArith.not_satG_nil ?_⟩
  rw [FModArith.evalG_mod, FModArith.cntG_nil]; simp [FModArith.g0]; omega

/-- The syntactic form `FModElim.sig` of the `G = {0}` model sends the repaired axiom
`⊢ MOD_{p,p}()` to `⊢ OR()`, which no assignment satisfies; so MOD elimination by `sig` fails for
the repaired calculus. -/
theorem sig_fails (hp : 2 ≤ p) :
    FStep p F [] ([], [.mod p []]) ∧ FModElim.sigS ([], [.mod p []]) = ([], [.or []]) ∧
      ∀ a, ¬ SeqSat p a ([], [.or []]) := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, Nat.mod_self p, rfl⟩)))), ?_, ?_⟩
  · simp [FModElim.sigS, FModElim.sig_modr (show p ≠ 0 by omega)]
  · intro a h
    obtain ⟨ψ, hψ, hv⟩ := h (by simp)
    rw [List.mem_singleton] at hψ; subst hψ
    rw [Fm.eval_or] at hv; simp at hv

end FModRepair

end SATurday.ProofComplexity
