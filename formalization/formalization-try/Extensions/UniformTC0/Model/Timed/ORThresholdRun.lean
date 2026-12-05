module

public import Extensions.UniformTC0.Model.Timed.ORRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open RV.Extensions.UniformTC0.Model

@[simp] theorem argumentState_primaryData (s : State) (xs : List Bool) :
    (argumentState s xs).primaryData = s.primaryData := by
  induction xs generalizing s with
  | nil => simp [argumentState, remember]
  | cons x xs ih =>
      simpa [argumentState, updateArgClass] using ih (s := updateArgClass s x)

/-- Complete execution for a threshold-gate query. -/
def runThresholdQuery (n gate cutoff : Nat) :
    EvalsToInTime machine.step
      (initList machine (LocalQuery.isThreshold n gate cutoff).encode)
      (some (haltList machine [orLocalAnswer (.isThreshold n gate cutoff)]))
      (8 * ((LocalQuery.isThreshold n gate cutoff).encode.length + 1)) := by
  let s := tagState true false true
  let t := argumentState (nextField (afterGate s)) (bits cutoff)
  have htag := readNonconstTag3 true false true
    (LocalQuery.encodeField n ++ LocalQuery.encodeField gate ++
      LocalQuery.encodeField cutoff) (by rfl)
  have hfields := readThreeFields s n gate cutoff (by rfl) (by rfl) (by rfl)
  have hfinish := finishPrimary t (bits gate).reverse (bits n).reverse
    (bits cutoff).reverse
    (by simp [t, s, needsInputCompare, isInput, afterGate, afterN, tagState])
    (by simp [t, s, needsEdgeCompare, afterGate, afterN, tagState])
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ htag
    (EvalsToInTime.trans machine.step _ _ _ _ _ hfields hfinish)
  have hans : primaryAnswer
      (primaryScanState t (bits gate).reverse (bits n).reverse) =
      orLocalAnswer (.isThreshold n gate cutoff) := by
    simpa [numericPrimaryState, bits, orLocalAnswer] using
      primaryAnswer_isThreshold_state t n gate cutoff
        (by simp [t, s, afterGate, afterN, tagState])
        (by simp [t, s, afterGate, afterN, tagState, initialState])
        (by
          apply argumentState_encodeNat_argClass_one_iff
          simp [s, afterGate, afterN, tagState, initialState])
  have h' : EvalsToInTime machine.step
      (initList machine (LocalQuery.isThreshold n gate cutoff).encode)
      (some (haltList machine [orLocalAnswer (.isThreshold n gate cutoff)]))
      (3 + ((2 * (bits n).length + 1) + (2 * (bits gate).length + 1) +
        (2 * (bits cutoff).length + 1)) +
        (2 * ((bits n).length + (bits gate).length + (bits cutoff).length) + 2)) := by
    simpa [LocalQuery.encode, s, t, hans, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h
  refine { h' with steps_le_m := ?_ }
  have hle := h'.steps_le_m
  simp [LocalQuery.encode, LocalQuery.encodeField_length, bits] at *
  omega

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
