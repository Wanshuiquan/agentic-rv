module

public import Extensions.UniformTC0.Model.Timed.ORComplete
public import Extensions.UniformTC0.Model.Timed.ORFinish

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

/-- Numeric meaning of the primary answer, independent of parser bookkeeping. -/
theorem primaryAnswer_gateExists_state (s : State) (n gate : Nat)
    (ht : s.tags = ⟨false, false, false⟩)
    (hp : s.primaryData.relation = .equal) :
    primaryAnswer (numericPrimaryState s gate n) = decide (gate < n + 1) := by
  simp [primaryAnswer, isGateExists, isOutput, isThreshold, numericPrimaryState,
    primaryScanState_relation, ht, hp, Nat.lt_succ_iff]

theorem primaryAnswer_isOutput_state (s : State) (n gate : Nat)
    (ht : s.tags = ⟨false, false, true⟩)
    (hp : s.primaryData.relation = .equal) :
    primaryAnswer (numericPrimaryState s gate n) = decide (gate = n) := by
  simp [primaryAnswer, isGateExists, isOutput, isThreshold, numericPrimaryState,
    primaryScanState_relation, ht, hp]

theorem primaryAnswer_isThreshold_state (s : State) (n gate cutoff : Nat)
    (ht : s.tags = ⟨true, false, true⟩)
    (hp : s.primaryData.relation = .equal)
    (ha : s.argClass = .one ↔ cutoff = 1) :
    primaryAnswer (numericPrimaryState s gate n) = decide (gate = n ∧ cutoff = 1) := by
  simp [primaryAnswer, isGateExists, isOutput, isThreshold, numericPrimaryState,
    primaryScanState_relation, ht, hp, ha]

theorem secondaryAnswer_isInput_state (s : State) (n gate index : Nat)
    (ht : s.tags = ⟨false, true, false⟩)
    (hp : s.primaryData.relation = .equal)
    (hs : s.secondaryData.relation = .equal) :
    secondaryAnswer (numericSecondaryState (numericPrimaryState s gate n) index gate) =
      decide (gate < n ∧ index = gate) := by
  simp [secondaryAnswer, isInput, numericSecondaryState, numericPrimaryState,
    secondaryScanState_relation, primaryScanState_relation, ht, hp, hs]

theorem secondaryAnswer_edge_state (s : State) (n parent child : Nat)
    (ht : s.tags = ⟨true, true, false⟩)
    (hp : s.primaryData.relation = .equal)
    (hs : s.secondaryData.relation = .equal) :
    secondaryAnswer (numericSecondaryState (numericPrimaryState s parent n) child n) =
      decide (parent = n ∧ child < n) := by
  simp [secondaryAnswer, isInput, numericSecondaryState, numericPrimaryState,
    secondaryScanState_relation, primaryScanState_relation, ht, hp, hs]

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
