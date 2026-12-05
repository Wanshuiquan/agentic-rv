module

public import Extensions.UniformTC0.Model.Timed.CompareNumeric
public import Extensions.UniformTC0.Model.Timed.ORCleanup

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open Computability StateTransition Turing
open RV.Extensions.UniformTC0.Model

/-- Control state after reading one of the fixed three-bit query tags. -/
def taggedState (tag0 tag1 tag2 : Bool) : State :=
  { initialState with tags := { tag0 := tag0, tag1 := tag1, tag2 := tag2 } }

/-- Canonical primary comparison state for two natural-number fields. -/
def numericPrimaryState (s : State) (left right : Nat) : State :=
  primaryScanState s (Computability.encodeNat left).reverse
    (Computability.encodeNat right).reverse

/-- Canonical secondary comparison state for two natural-number fields. -/
def numericSecondaryState (s : State) (left right : Nat) : State :=
  secondaryScanState s (Computability.encodeNat left).reverse
    (Computability.encodeNat right).reverse

@[simp] theorem numericPrimaryState_relation (s : State) (left right : Nat)
    (h : s.primaryData.relation = .equal) :
    (numericPrimaryState s left right).primaryData.relation = .less ↔ left < right := by
  rw [numericPrimaryState, primaryScanState_relation, h]
  exact LocalCompare.resultFrom_encodeNat_reverse_lt left right

@[simp] theorem numericPrimaryState_relation_eq (s : State) (left right : Nat)
    (h : s.primaryData.relation = .equal) :
    (numericPrimaryState s left right).primaryData.relation = .equal ↔ left = right := by
  rw [numericPrimaryState, primaryScanState_relation, h]
  exact LocalCompare.resultFrom_encodeNat_reverse_eq left right

@[simp] theorem numericPrimaryState_relation_le (s : State) (left right : Nat)
    (h : s.primaryData.relation = .equal) :
    (numericPrimaryState s left right).primaryData.relation ≠ .greater ↔ left ≤ right := by
  rw [numericPrimaryState, primaryScanState_relation, h]
  exact LocalCompare.resultFrom_encodeNat_reverse_le left right

@[simp] theorem numericSecondaryState_relation (s : State) (left right : Nat)
    (h : s.secondaryData.relation = .equal) :
    (numericSecondaryState s left right).secondaryData.relation = .less ↔ left < right := by
  rw [numericSecondaryState, secondaryScanState_relation, h]
  exact LocalCompare.resultFrom_encodeNat_reverse_lt left right

@[simp] theorem numericSecondaryState_relation_eq (s : State) (left right : Nat)
    (h : s.secondaryData.relation = .equal) :
    (numericSecondaryState s left right).secondaryData.relation = .equal ↔ left = right := by
  rw [numericSecondaryState, secondaryScanState_relation, h]
  exact LocalCompare.resultFrom_encodeNat_reverse_eq left right

@[simp] theorem numericPrimaryState_tags (s : State) (left right : Nat) :
    (numericPrimaryState s left right).tags = s.tags :=
  primaryScanState_tags _ _ _

@[simp] theorem numericPrimaryState_secondaryData (s : State) (left right : Nat) :
    (numericPrimaryState s left right).secondaryData = s.secondaryData :=
  primaryScanState_secondaryData _ _ _

@[simp] theorem numericSecondaryState_tags (s : State) (left right : Nat) :
    (numericSecondaryState s left right).tags = s.tags :=
  secondaryScanState_tags _ _ _

@[simp] theorem numericSecondaryState_primaryData (s : State) (left right : Nat) :
    (numericSecondaryState s left right).primaryData = s.primaryData :=
  secondaryScanState_primaryData _ _ _

/-- Gate-existence queries emit the closed OR-family answer. -/
theorem primaryAnswer_gateExists (n gate : Nat) :
    primaryAnswer (numericPrimaryState (taggedState false false false) gate n) =
      decide (gate < n + 1) := by
  simp only [primaryAnswer]
  rw [show isGateExists (numericPrimaryState (taggedState false false false) gate n) = true by
    simp [isGateExists, taggedState]]
  simp only [Bool.if_true_left]
  apply Bool.decide_congr
  rw [numericPrimaryState_relation_le (taggedState false false false) gate n (by rfl)]
  exact Nat.le_iff_lt_add_one

/-- Output-gate queries emit equality with the unique OR output gate. -/
theorem primaryAnswer_isOutput (n gate : Nat) :
    primaryAnswer (numericPrimaryState (taggedState false false true) gate n) =
      decide (gate = n) := by
  simp only [primaryAnswer]
  rw [show isGateExists (numericPrimaryState (taggedState false false true) gate n) = false by
    simp [isGateExists, taggedState]]
  rw [show isOutput (numericPrimaryState (taggedState false false true) gate n) = true by
    simp [isOutput, taggedState]]
  simp only [Bool.if_false_left, Bool.if_true_left]
  apply Bool.decide_congr
  exact numericPrimaryState_relation_eq (taggedState false false true) gate n (by rfl)

/-- Input queries compare the gate with `n`, then the requested input index
with that gate. -/
theorem secondaryAnswer_isInput (n gate index : Nat) :
    let primary := numericPrimaryState (taggedState false true false) gate n
    secondaryAnswer (numericSecondaryState primary index gate) =
      decide (gate < n ∧ index = gate) := by
  simp only [secondaryAnswer]
  rw [show isInput
      (numericSecondaryState (numericPrimaryState (taggedState false true false) gate n)
        index gate) = true by simp [isInput, taggedState]]
  simp only [Bool.if_true_left]
  rw [numericSecondaryState_primaryData]
  apply Bool.decide_congr
  have hsec :
      (numericPrimaryState (taggedState false true false) gate n).secondaryData.relation =
        .equal := by rw [numericPrimaryState_secondaryData]; rfl
  constructor
  · rintro ⟨hp, hs⟩
    exact ⟨(numericPrimaryState_relation (taggedState false true false) gate n (by rfl)).mp hp,
      (numericSecondaryState_relation_eq
        (numericPrimaryState (taggedState false true false) gate n) index gate hsec).mp hs⟩
  · rintro ⟨hp, hs⟩
    exact ⟨(numericPrimaryState_relation (taggedState false true false) gate n (by rfl)).mpr hp,
      (numericSecondaryState_relation_eq
        (numericPrimaryState (taggedState false true false) gate n) index gate hsec).mpr hs⟩

/-- Edge queries compare the parent with the unique output and the child with
`n`. -/
theorem secondaryAnswer_edge (n parent child : Nat) :
    let primary := numericPrimaryState (taggedState true true false) parent n
    secondaryAnswer (numericSecondaryState primary child n) =
      decide (parent = n ∧ child < n) := by
  simp only [secondaryAnswer]
  rw [show isInput
      (numericSecondaryState (numericPrimaryState (taggedState true true false) parent n)
        child n) = false by simp [isInput, taggedState]]
  rw [numericSecondaryState_primaryData]
  apply Bool.decide_congr
  have hsec :
      (numericPrimaryState (taggedState true true false) parent n).secondaryData.relation =
        .equal := by rw [numericPrimaryState_secondaryData]; rfl
  constructor
  · rintro ⟨hp, hs⟩
    exact ⟨(numericPrimaryState_relation_eq (taggedState true true false) parent n (by rfl)).mp hp,
      (numericSecondaryState_relation
        (numericPrimaryState (taggedState true true false) parent n) child n hsec).mp hs⟩
  · rintro ⟨hp, hs⟩
    exact ⟨(numericPrimaryState_relation_eq (taggedState true true false) parent n (by rfl)).mpr hp,
      (numericSecondaryState_relation
        (numericPrimaryState (taggedState true true false) parent n) child n hsec).mpr hs⟩

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
