module

public import Extensions.UniformTC0.Model.Timed.FieldCompare
public import Extensions.UniformTC0.Model.Evaluation

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.Timed

open RV.Extensions.UniformTC0.Model

/-- The canonical depth-one unbounded OR family.  Gates `0, ..., n-1` are
inputs and gate `n` is a threshold-one output connected to every input. -/
def orFamily (n : Nat) : IndexedCircuit n where
  gateCount := n + 1
  kind gate :=
    if h : gate.val < n then .input ⟨gate.val, h⟩ else .threshold 1
  edge parent child := decide (parent.val = n ∧ child.val < n)
  output := ⟨n, by omega⟩
  edge_lt := by
    intro parent child hedge
    have hconn : parent.val = n ∧ child.val < n := of_decide_eq_true hedge
    omega

@[simp] theorem orFamily_gateCount (n : Nat) :
    (orFamily n).gateCount = n + 1 := rfl

@[simp] theorem orFamily_output_val (n : Nat) :
    (orFamily n).output.val = n := rfl

@[simp] theorem orFamily_kind_input (n : Nat) (gate : Fin (n + 1))
    (h : gate.val < n) :
    (orFamily n).kind gate = .input ⟨gate.val, h⟩ := by
  simp [orFamily, h]

@[simp] theorem orFamily_kind_output (n : Nat) :
    (orFamily n).kind (orFamily n).output = .threshold 1 := by
  simp [orFamily]

@[simp] theorem orFamily_edge (n : Nat)
    (parent child : Fin (n + 1)) :
    (orFamily n).edge parent child =
      decide (parent.val = n ∧ child.val < n) := rfl

/-- Closed arithmetic specification of every local query for `orFamily`. -/
def orLocalAnswer : LocalQuery → Bool
  | .gateExists n gate => decide (gate < n + 1)
  | .isOutput n gate => decide (gate = n)
  | .isInput n gate input => decide (gate < n ∧ input = gate)
  | .isConst _ _ _ => false
  | .isNeg _ _ => false
  | .isThreshold n gate cutoff => decide (gate = n ∧ cutoff = 1)
  | .edge n parent child => decide (parent = n ∧ child < n)

theorem localAnswer_orFamily (query : LocalQuery) :
    localAnswer orFamily query = orLocalAnswer query := by
  cases query with
  | gateExists n gate => simp [localAnswer, orLocalAnswer, orFamily]
  | isOutput n gate => simp [localAnswer, orLocalAnswer, orFamily, Fin.ext_iff] <;> omega
  | isInput n gate input =>
      by_cases hg : gate < n + 1
      · by_cases hn : gate < n
        · by_cases hi : input = gate <;>
            simp [localAnswer, orLocalAnswer, orFamily, hg, hn, hi] <;> omega
        · have heq : gate = n := by omega
          simp [localAnswer, orLocalAnswer, orFamily, hg, hn, heq]
      · have hn : ¬gate < n := by omega
        simp [localAnswer, orLocalAnswer, hg, hn]
  | isConst n gate value =>
      by_cases hg : gate < n + 1
      · by_cases hn : gate < n <;> simp [localAnswer, orLocalAnswer, orFamily, hg, hn]
      · simp [localAnswer, orLocalAnswer, hg]
  | isNeg n gate =>
      by_cases hg : gate < n + 1
      · by_cases hn : gate < n <;> simp [localAnswer, orLocalAnswer, orFamily, hg, hn]
      · simp [localAnswer, orLocalAnswer, hg]
  | isThreshold n gate cutoff =>
      by_cases hg : gate < n + 1
      · by_cases hn : gate < n
        · have hne : gate ≠ n := by omega
          simp [localAnswer, orLocalAnswer, orFamily, hg, hn, hne]
        · have heq : gate = n := by omega
          by_cases hc : cutoff = 1 <;>
            simp [localAnswer, orLocalAnswer, orFamily, hg, hn, heq, hc] <;> omega
      · have hne : gate ≠ n := by omega
        simp [localAnswer, orLocalAnswer, hg, hne]
  | edge n parent child =>
      by_cases hp : parent = n
      · subst parent
        by_cases hc : child < n
        · simp [localAnswer, orLocalAnswer, orFamily, hc] <;> omega
        · simp [localAnswer, orLocalAnswer, orFamily, hc]
      · simp [localAnswer, orLocalAnswer, orFamily, hp]

end RV.Extensions.UniformTC0.Model.Timed
