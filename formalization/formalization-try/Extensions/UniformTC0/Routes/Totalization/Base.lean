module

public import Extensions.UniformTC0.Model.Unroll

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Totalization
open Model

/-- An actual constant-output DAG for every input length, including zero. -/
def constantCircuit (n : Nat) (value : Bool) : IndexedCircuit n where
  gateCount := 1
  kind _ := .const value
  edge _ _ := false
  output := ⟨0, by omega⟩
  edge_lt := by simp

@[simp] theorem constantCircuit_wellFormed (n : Nat) (value : Bool) :
    (constantCircuit n value).WellFormed := by
  simp [IndexedCircuit.WellFormed, constantCircuit]

@[simp] theorem constantCircuit_depth (n d : Nat) (value : Bool) :
    (constantCircuit n value).DepthAtMost d := by
  intro parent child path
  cases path with
  | cons hedge _ => simp [constantCircuit] at hedge

@[simp] theorem constantCircuit_evaluation (n : Nat) (value : Bool)
    (input : Fin n → Bool) (gate : Fin (constantCircuit n value).gateCount) :
    (constantCircuit n value).evaluation input gate = value := by
  rw [IndexedCircuit.evaluation_eq]
  rfl

@[simp] theorem constantCircuit_accepts (n : Nat) (value : Bool)
    (input : Fin n → Bool) :
    (constantCircuit n value).Accepts input ↔ value = true := by
  rw [IndexedCircuit.accepts_iff_evaluation_output, constantCircuit_evaluation]

/-- Transport the input index type along an exact equality of lengths. -/
def castInput {m n : Nat} (h : m = n) (C : IndexedCircuit m) : IndexedCircuit n := h ▸ C

@[simp] theorem castInput_rfl {n : Nat} (C : IndexedCircuit n) : castInput rfl C = C := rfl

@[simp] theorem castInput_gateCount {m n : Nat} (h : m = n) (C : IndexedCircuit m) :
    (castInput h C).gateCount = C.gateCount := by cases h; rfl

@[simp] theorem castInput_wellFormed {m n : Nat} (h : m = n) (C : IndexedCircuit m) :
    (castInput h C).WellFormed ↔ C.WellFormed := by cases h; rfl

@[simp] theorem castInput_depth {m n : Nat} (h : m = n) (C : IndexedCircuit m) (d : Nat) :
    (castInput h C).DepthAtMost d ↔ C.DepthAtMost d := by cases h; rfl

@[simp] theorem castInput_accepts {m n : Nat} (h : m = n) (C : IndexedCircuit m)
    (input : Fin n → Bool) :
    (castInput h C).Accepts input ↔ C.Accepts (fun i => input (Fin.cast h i)) := by
  cases h
  rfl

/-- Complete local table for the actual constant circuit. Invalid lengths must
still report its one structural gate, rather than falsifying every query. -/
def constantLocalAnswer (value : Bool) : LocalQuery → Bool
  | .gateExists _ gate => decide (gate < 1)
  | .isOutput _ gate => decide (gate = 0)
  | .isInput _ _ _ => false
  | .isConst _ gate bit => decide (gate = 0 ∧ value = bit)
  | .isNeg _ _ => false
  | .isThreshold _ _ _ => false
  | .edge _ _ _ => false

theorem localAnswer_constant (value : Bool) (query : LocalQuery) :
    localAnswer (fun n => constantCircuit n value) query = constantLocalAnswer value query := by
  cases query <;>
    simp [localAnswer, constantLocalAnswer, constantCircuit, Fin.ext_iff] <;> omega

end RV.Extensions.UniformTC0.Routes.Totalization
