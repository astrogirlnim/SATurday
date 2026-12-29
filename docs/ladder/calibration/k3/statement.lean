import Mathlib

namespace SATurday.ProofComplexity
structure Literal where
  var : ℕ
  pos : Bool
deriving DecidableEq, Repr

abbrev Clause := Finset Literal

abbrev CNF := Finset Clause

abbrev Assignment := ℕ → Bool

def litSat (a : Assignment) (l : Literal) : Prop := a l.var = l.pos

def clauseSat (a : Assignment) (C : Clause) : Prop := ∃ l ∈ C, litSat a l

def cnfSat (a : Assignment) (F : CNF) : Prop := ∀ C ∈ F, clauseSat a C

def Satisfiable (F : CNF) : Prop := ∃ a, cnfSat a F

inductive Fm where
  | var (i : ℕ)
  | neg (φ : Fm)
  | and (l : List Fm)
  | or (l : List Fm)
  | mod (r : ℕ) (l : List Fm)

namespace Fm

def eval (p : ℕ) (a : Assignment) : Fm → Bool
  | .var i => a i
  | .neg φ => !(eval p a φ)
  | .and l => (l.attach.map fun ⟨φ, _⟩ => eval p a φ).all id
  | .or l => (l.attach.map fun ⟨φ, _⟩ => eval p a φ).any id
  | .mod r l => decide (((l.attach.map fun ⟨φ, _⟩ => eval p a φ).count true) % p = r % p)

def depth : Fm → ℕ
  | .var _ => 0
  | .neg φ => depth φ
  | .and l => (l.attach.map fun ⟨φ, _⟩ => depth φ).foldr max 0 + 1
  | .or l => (l.attach.map fun ⟨φ, _⟩ => depth φ).foldr max 0 + 1
  | .mod _ l => (l.attach.map fun ⟨φ, _⟩ => depth φ).foldr max 0 + 1

def size : Fm → ℕ
  | .var _ => 1
  | .neg φ => size φ + 1
  | .and l => (l.attach.map fun ⟨φ, _⟩ => size φ).sum + 1
  | .or l => (l.attach.map fun ⟨φ, _⟩ => size φ).sum + 1
  | .mod _ l => (l.attach.map fun ⟨φ, _⟩ => size φ).sum + 1

end Fm

abbrev Seq := List Fm × List Fm

def SeqSat (p : ℕ) (a : Assignment) (S : Seq) : Prop :=
  (∀ φ ∈ S.1, φ.eval p a = true) → ∃ ψ ∈ S.2, ψ.eval p a = true

def litFm (l : Literal) : Fm := if l.pos then .var l.var else .neg (.var l.var)

noncomputable def clauseFm (C : Clause) : Fm := .or (C.toList.map litFm)

def FStep (p : ℕ) (F : CNF) (prev : List Seq) (S : Seq) : Prop :=
  
  (∃ C ∈ F, S = ([], [clauseFm C])) ∨
  (∃ φ, S = ([φ], [φ])) ∨
  S = ([], [.and []]) ∨
  S = ([.or []], []) ∨
  
  (∃ r, r % p = 0 ∧ S = ([], [.mod r []])) ∨
  (∃ r, r % p ≠ 0 ∧ S = ([.mod r []], [])) ∨
  (∃ r s φ l, (s + 1) % p = r % p ∧ S = ([.mod r (φ :: l), φ], [.mod s l])) ∨
  (∃ r φ l, S = ([.mod r (φ :: l)], [φ, .mod r l])) ∨
  (∃ r s φ l, (s + 1) % p = r % p ∧ S = ([φ, .mod s l], [.mod r (φ :: l)])) ∨
  (∃ r φ l, S = ([.mod r l], [φ, .mod r (φ :: l)])) ∨
  
  (∃ T ∈ prev, T.1 ⊆ S.1 ∧ T.2 ⊆ S.2) ∨
  (∃ φ, (S.1, φ :: S.2) ∈ prev ∧ (φ :: S.1, S.2) ∈ prev) ∨
  
  (∃ φ Γ Δ, S = (.neg φ :: Γ, Δ) ∧ (Γ, φ :: Δ) ∈ prev) ∨
  (∃ φ Γ Δ, S = (Γ, .neg φ :: Δ) ∧ (φ :: Γ, Δ) ∈ prev) ∨
  (∃ l Γ Δ φ, φ ∈ l ∧ S = (.and l :: Γ, Δ) ∧ (φ :: Γ, Δ) ∈ prev) ∨
  (∃ l Γ Δ, S = (Γ, .and l :: Δ) ∧ ∀ φ ∈ l, (Γ, φ :: Δ) ∈ prev) ∨
  (∃ l Γ Δ, S = (.or l :: Γ, Δ) ∧ ∀ φ ∈ l, (φ :: Γ, Δ) ∈ prev) ∨
  (∃ l Γ Δ φ, φ ∈ l ∧ S = (Γ, .or l :: Δ) ∧ (Γ, φ :: Δ) ∈ prev)

def FProof (p : ℕ) (F : CNF) (L : List Seq) : Prop :=
  ∀ k (hk : k < L.length), FStep p F (L.take k) (L.get ⟨k, hk⟩)

def FDepthLe (d : ℕ) (L : List Seq) : Prop := ∀ S ∈ L, ∀ φ ∈ S.1 ++ S.2, φ.depth ≤ d

def fSize (L : List Seq) : ℕ := (L.map fun S => ((S.1 ++ S.2).map Fm.size).sum).sum

def FRefutes (p d : ℕ) (F : CNF) (L : List Seq) : Prop :=
  FProof p F L ∧ FDepthLe d L ∧ ([], []) ∈ L

def cnfSize (F : CNF) : ℕ := ∑ C ∈ F, C.card

def AC0pFregeLB (p : ℕ) : Prop :=
  ∃ Fam : ℕ → CNF, (∃ c0 : ℕ, ∀ n, cnfSize (Fam n) ≤ (n + 1) ^ c0) ∧
    (∀ n, ¬ Satisfiable (Fam n)) ∧
    ∀ d c : ℕ, ∃ N, ∀ n ≥ N, ∀ L, FRefutes p d (Fam n) L → n ^ c < fSize L

theorem r4_target : ∀ p : ℕ, p.Prime → AC0pFregeLB p

end SATurday.ProofComplexity
