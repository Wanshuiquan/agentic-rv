module

public import Extensions.UniformTC0.Model.Timed.ORRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open RV.Extensions.UniformTC0.Model

/-- Complete execution for an input-gate query. -/
def runInputQuery (n gate index : Nat) :
    EvalsToInTime machine.step
      (initList machine (LocalQuery.isInput n gate index).encode)
      (some (haltList machine [orLocalAnswer (.isInput n gate index)]))
      (8 * ((LocalQuery.isInput n gate index).encode.length + 1)) := by
  let s := tagState false true false
  let t := argumentState (nextField (afterGate s)) (bits index)
  have htag := readNonconstTag3 false true false
    (LocalQuery.encodeField n ++ LocalQuery.encodeField gate ++
      LocalQuery.encodeField index) (by rfl)
  have hfields := readThreeFields s n gate index (by rfl) (by rfl) (by rfl)
  have hfinish := finishInput t (bits gate).reverse (bits n).reverse
    (bits index).reverse
    (by simp [t, s, needsInputCompare, isInput, afterGate, afterN, tagState])
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ htag
    (EvalsToInTime.trans machine.step _ _ _ _ _ hfields hfinish)
  have hans : secondaryAnswer (secondaryScanState
      (primaryScanState t (bits gate).reverse (bits n).reverse)
      (bits index).reverse (bits gate).reverse) =
      orLocalAnswer (.isInput n gate index) := by
    simpa [numericPrimaryState, numericSecondaryState, bits, orLocalAnswer] using
      secondaryAnswer_isInput_state t n gate index
        (by simp [t, s, afterGate, afterN, tagState])
        (by simp [t, s, afterGate, afterN, tagState, initialState])
        (by simp [t, s, afterGate, afterN, tagState, initialState])
  have h' : EvalsToInTime machine.step
      (initList machine (LocalQuery.isInput n gate index).encode)
      (some (haltList machine [orLocalAnswer (.isInput n gate index)]))
      (3 + ((2 * (bits n).length + 1) + (2 * (bits gate).length + 1) +
        (2 * (bits index).length + 1)) +
        (3 * ((bits n).length + (bits gate).length + (bits index).length) + 3)) := by
    simpa [LocalQuery.encode, s, t, hans, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h
  refine { h' with steps_le_m := ?_ }
  have hle := h'.steps_le_m
  simp [LocalQuery.encode, LocalQuery.encodeField_length, bits] at *
  omega

/-- Complete execution for an edge query. -/
def runEdgeQuery (n parent child : Nat) :
    EvalsToInTime machine.step
      (initList machine (LocalQuery.edge n parent child).encode)
      (some (haltList machine [orLocalAnswer (.edge n parent child)]))
      (8 * ((LocalQuery.edge n parent child).encode.length + 1)) := by
  let s := tagState true true false
  let t := argumentState (nextField (afterGate s)) (bits child)
  have htag := readNonconstTag3 true true false
    (LocalQuery.encodeField n ++ LocalQuery.encodeField parent ++
      LocalQuery.encodeField child) (by rfl)
  have hfields := readThreeFields s n parent child (by rfl) (by rfl) (by rfl)
  have hfinish := finishEdge t (bits parent).reverse (bits n).reverse
    (bits child).reverse
    (by simp [t, s, needsInputCompare, isInput, afterGate, afterN, tagState])
    (by simp [t, s, needsEdgeCompare, afterGate, afterN, tagState])
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ htag
    (EvalsToInTime.trans machine.step _ _ _ _ _ hfields hfinish)
  have hans : secondaryAnswer (secondaryScanState
      (primaryScanState t (bits parent).reverse (bits n).reverse)
      (bits child).reverse (bits n).reverse) =
      orLocalAnswer (.edge n parent child) := by
    simpa [numericPrimaryState, numericSecondaryState, bits, orLocalAnswer] using
      secondaryAnswer_edge_state t n parent child
        (by simp [t, s, afterGate, afterN, tagState])
        (by simp [t, s, afterGate, afterN, tagState, initialState])
        (by simp [t, s, afterGate, afterN, tagState, initialState])
  have h' : EvalsToInTime machine.step
      (initList machine (LocalQuery.edge n parent child).encode)
      (some (haltList machine [orLocalAnswer (.edge n parent child)]))
      (3 + ((2 * (bits n).length + 1) + (2 * (bits parent).length + 1) +
        (2 * (bits child).length + 1)) +
        (3 * ((bits n).length + (bits parent).length + (bits child).length) + 3)) := by
    simpa [LocalQuery.encode, s, t, hans, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h
  refine { h' with steps_le_m := ?_ }
  have hle := h'.steps_le_m
  simp [LocalQuery.encode, LocalQuery.encodeField_length, bits] at *
  omega

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
