import Mathlib

namespace SATurday.Circuits

inductive GateType where
  | andGate : GateType   
  | orGate : GateType    
  | notGate : GateType   
  deriving DecidableEq, Repr

def GateType.apply : GateType → Bool → Bool → Bool
  | andGate, a, b => a && b
  | orGate, a, b => a || b
  | notGate, a, _ => !a  

inductive InputSource (num_inputs : ℕ) (gate_id : ℕ) where
  | inputVar : Fin num_inputs → InputSource num_inputs gate_id
  | prevGate : (g : ℕ) → g < gate_id → InputSource num_inputs gate_id
  deriving Repr

structure Gate (num_inputs : ℕ) (gate_id : ℕ) where
  
  gateType : GateType
  
  leftInput : InputSource num_inputs gate_id
  
  rightInput : InputSource num_inputs gate_id
  deriving Repr

structure Circuit where
  
  num_inputs : ℕ
  
  num_gates : ℕ
  
  gates : (i : Fin num_gates) → Gate num_inputs i.val
  
  nonempty : 0 < num_gates

def isMonotone (C : Circuit) : Bool :=
  ∀ (i : Fin C.num_gates), (C.gates i).gateType ≠ GateType.notGate

def evalSource {num_inputs gate_id : ℕ}
    (inputs : Fin num_inputs → Bool)
    (gate_values : (g : ℕ) → g < gate_id → Bool)
    (src : InputSource num_inputs gate_id) : Bool :=
  match src with
  | .inputVar i => inputs i
  | .prevGate g h => gate_values g h

def evalGate {num_inputs gate_id : ℕ}
    (inputs : Fin num_inputs → Bool)
    (gate_values : (g : ℕ) → g < gate_id → Bool)
    (gate : Gate num_inputs gate_id) : Bool :=
  let left := evalSource inputs gate_values gate.leftInput
  let right := evalSource inputs gate_values gate.rightInput
  gate.gateType.apply left right

def evalGatesUpTo (C : Circuit) (inputs : Fin C.num_inputs → Bool) :
    (k : ℕ) → (h : k ≤ C.num_gates) → (g : ℕ) → g < k → Bool
  | 0, _, g, h => absurd h (Nat.not_lt_zero g)
  | k + 1, hk, g, hg => by
    
    if h : g < k then
      
      exact evalGatesUpTo C inputs k (Nat.le_of_succ_le hk) g h
    else
      
      have : g = k := Nat.eq_of_lt_succ_of_not_lt hg h
      have : k < k + 1 := Nat.lt_succ_self k
      have hk_gates : k < C.num_gates := Nat.lt_of_succ_le hk
      let gate_k := C.gates ⟨k, hk_gates⟩
      
      exact evalGate inputs (evalGatesUpTo C inputs k (Nat.le_of_succ_le hk)) gate_k

def evalCircuit (C : Circuit) (inputs : Fin C.num_inputs → Bool) : Bool :=
  let last_gate_id := C.num_gates - 1
  have h1 : last_gate_id < C.num_gates := Nat.sub_lt C.nonempty (by omega)
  have h2 : last_gate_id < C.num_gates := h1
  evalGatesUpTo C inputs C.num_gates (Nat.le_refl _) last_gate_id h2

def Circuit.computes (C : Circuit) (f : (Fin C.num_inputs → Bool) → Bool) : Prop :=
  ∀ (inputs : Fin C.num_inputs → Bool), evalCircuit C inputs = f inputs

def Circuit.size (C : Circuit) : ℕ := C.num_gates

def parityAux (n : ℕ) (inputs : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => if h : k < n then (parityAux n inputs k) ^^ inputs ⟨k, h⟩ else parityAux n inputs k

def parity (n : ℕ) (inputs : Fin n → Bool) : Bool :=
  parityAux n inputs n

theorem monotone_parity_exponential_lower_bound_v12 (n : ℕ) (hn : 2 ≤ n) :
    ∀ (C : Circuit),
      C.num_inputs = n →
      isMonotone C = true →
      
      
      
      C.computes (parity C.num_inputs) →
      2^(n / 4) ≤ C.size

end SATurday.Circuits
