module

public import Extensions.UniformTC0.Model.Timed.FieldCompare
public import Extensions.UniformTC0.Model.Evaluation

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.Timed

open RV.Extensions.UniformTC0.Model

/-- A one-gate baseline family: for nonempty inputs it projects bit zero; at
length zero it is the constant-false circuit. -/
def projectionFamily (n : Nat) : IndexedCircuit n where
  gateCount := 1
  kind _ := if h : 0 < n then .input ⟨0, h⟩ else .const false
  edge _ _ := false
  output := ⟨0, by simp⟩
  edge_lt := by simp

/-- Closed specification of all seven local-query forms for the projection
baseline. -/
def projectionLocalAnswer : LocalQuery → Bool
  | .gateExists _ gate => decide (gate = 0)
  | .isOutput _ gate => decide (gate = 0)
  | .isInput n gate input => decide (0 < n ∧ gate = 0 ∧ input = 0)
  | .isConst n gate value => decide (n = 0 ∧ gate = 0 ∧ value = false)
  | .isNeg _ _ => false
  | .isThreshold _ _ _ => false
  | .edge _ _ _ => false

@[simp] theorem projectionFamily_gateCount (n : Nat) :
    (projectionFamily n).gateCount = 1 := rfl

@[simp] theorem projectionFamily_output_val (n : Nat) :
    (projectionFamily n).output.val = 0 := rfl

@[simp] theorem projectionFamily_edge (n : Nat)
    (parent child : Fin (projectionFamily n).gateCount) :
    (projectionFamily n).edge parent child = false := rfl

theorem localAnswer_projectionFamily (query : LocalQuery) :
    localAnswer projectionFamily query = projectionLocalAnswer query := by
  cases query with
  | gateExists n gate => simp [localAnswer, projectionLocalAnswer, projectionFamily]
  | isOutput n gate => simp [localAnswer, projectionLocalAnswer, projectionFamily, Fin.ext_iff]
  | isInput n gate input =>
      by_cases hn : 0 < n
      · by_cases hg : gate = 0
        · subst gate
          by_cases hi : input = 0
          · simp [localAnswer, projectionLocalAnswer, projectionFamily, hn, hi]
          · have h0i : 0 ≠ input := by omega
            simp [localAnswer, projectionLocalAnswer, projectionFamily, hn, hi, h0i]
        · simp [localAnswer, projectionLocalAnswer, projectionFamily, hn, hg]
      · have hn0 : n = 0 := by omega
        simp [localAnswer, projectionLocalAnswer, projectionFamily, hn, hn0]
  | isConst n gate value =>
      by_cases hn : 0 < n
      · have hn0 : n ≠ 0 := by omega
        simp [localAnswer, projectionLocalAnswer, projectionFamily, hn, hn0]
      · have hn0 : n = 0 := by omega
        simp [localAnswer, projectionLocalAnswer, projectionFamily, hn, hn0, Fin.ext_iff]
  | isNeg n gate =>
      by_cases hn : 0 < n <;> simp [localAnswer, projectionLocalAnswer, projectionFamily, hn]
  | isThreshold n gate cutoff =>
      by_cases hn : 0 < n <;> simp [localAnswer, projectionLocalAnswer, projectionFamily, hn]
  | edge n parent child => simp [localAnswer, projectionLocalAnswer, projectionFamily]

theorem projectionFamily_wellFormed (n : Nat) :
    (projectionFamily n).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gate index hkind child
    rfl
  · intro gate value hkind child
    rfl
  · intro gate hkind
    by_cases hn : 0 < n <;> simp [projectionFamily, hn] at hkind
  · intro gate cutoff hkind
    by_cases hn : 0 < n <;> simp [projectionFamily, hn] at hkind

theorem projectionFamily_depthZero (n : Nat) :
    (projectionFamily n).DepthAtMost 0 := by
  intro parent child path
  cases path with
  | cons hedge tail => simp [projectionFamily] at hedge

end RV.Extensions.UniformTC0.Model.Timed
