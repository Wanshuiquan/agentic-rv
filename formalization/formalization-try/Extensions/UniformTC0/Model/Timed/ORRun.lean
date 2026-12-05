module

public import Extensions.UniformTC0.Model.Timed.ORTags
public import Extensions.UniformTC0.Model.Timed.ORFields
public import Extensions.UniformTC0.Model.Timed.ORFinish
public import Extensions.UniformTC0.Model.Timed.ORAnswers
public import Extensions.UniformTC0.Model.Timed.ORImmediate

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open RV.Extensions.UniformTC0.Model

def bits (n : Nat) := Computability.encodeNat n

def afterN (s : State) := nextField (remember s none)
def afterGate (s : State) := remember (afterN s) none

@[simp] theorem remember_tags (s : State) (x : Option Bool) :
    (remember s x).tags = s.tags := rfl

@[simp] theorem nextField_tags (s : State) : (nextField s).tags = s.tags := by
  cases hp : s.pos <;> simp [nextField, hp]

@[simp] theorem remember_primaryData (s : State) (x : Option Bool) :
    (remember s x).primaryData = s.primaryData := rfl
@[simp] theorem remember_secondaryData (s : State) (x : Option Bool) :
    (remember s x).secondaryData = s.secondaryData := rfl
@[simp] theorem remember_argClass (s : State) (x : Option Bool) :
    (remember s x).argClass = s.argClass := rfl

@[simp] theorem nextField_primaryData (s : State) : (nextField s).primaryData = s.primaryData := by
  cases hp : s.pos <;> simp [nextField, hp]
@[simp] theorem nextField_secondaryData (s : State) : (nextField s).secondaryData = s.secondaryData := by
  cases hp : s.pos <;> simp [nextField, hp]
@[simp] theorem nextField_argClass (s : State) : (nextField s).argClass = s.argClass := by
  cases hp : s.pos <;> simp [nextField, hp]

@[simp] theorem hasThird_remember' (s : State) (x : Option Bool) :
    hasThird (remember s x) = hasThird s := rfl

@[simp] theorem hasThird_nextField (s : State) : hasThird (nextField s) = hasThird s := by
  cases hp : s.pos <;> simp [nextField, hasThird, hp]

@[simp] theorem immediateFalse_remember' (s : State) (x : Option Bool) :
    immediateFalse (remember s x) = immediateFalse s := rfl

@[simp] theorem immediateFalse_nextField (s : State) :
    immediateFalse (nextField s) = immediateFalse s := by
  cases hp : s.pos <;> simp [nextField, immediateFalse, hp]

@[simp] theorem argumentState_tags (s : State) (xs : List Bool) :
    (argumentState s xs).tags = s.tags := by
  induction xs generalizing s with
  | nil => simp [argumentState, remember]
  | cons x xs ih => simpa [argumentState, updateArgClass] using ih (s := updateArgClass s x)

@[simp] theorem argumentState_primaryData_run (s : State) (xs : List Bool) :
    (argumentState s xs).primaryData = s.primaryData := by
  induction xs generalizing s with
  | nil => simp [argumentState, remember]
  | cons x xs ih => simpa [argumentState, updateArgClass] using ih (s := updateArgClass s x)

@[simp] theorem argumentState_secondaryData_run (s : State) (xs : List Bool) :
    (argumentState s xs).secondaryData = s.secondaryData := by
  induction xs generalizing s with
  | nil => simp [argumentState, remember]
  | cons x xs ih => simpa [argumentState, updateArgClass] using ih (s := updateArgClass s x)

@[simp] theorem argumentState_pos (s : State) (xs : List Bool) :
    (argumentState s xs).pos = s.pos := by
  induction xs generalizing s with
  | nil => simp [argumentState, remember]
  | cons x xs ih => simpa [argumentState, updateArgClass] using ih (s := updateArgClass s x)

@[simp] theorem immediateFalse_argumentState (s : State) (xs : List Bool) :
    immediateFalse (argumentState s xs) = immediateFalse s := by
  simp [immediateFalse]

def readTwoFields (s : State) (n gate : Nat)
    (hpos : s.pos = .first) (hthird : hasThird s = false)
    (hfalse : immediateFalse s = false) :
    EvalsToInTime machine.step
      (cfg (some .unary) s (LocalQuery.encodeField n ++ LocalQuery.encodeField gate)
        [] [] [] [] [] [] [])
      (some (cfg (some .comparePrimary) (afterGate s) [] []
        (bits n).reverse (bits n).reverse (bits gate).reverse (bits gate).reverse [] []))
      ((2 * (bits n).length + 1) + (2 * (bits gate).length + 1)) := by
  have hn := consumeFieldN (bits n) s hpos (LocalQuery.encodeField gate)
    [] [] [] [] [] []
  have hn' : EvalsToInTime machine.step
      (cfg (some .unary) s (LocalQuery.encodeField n ++ LocalQuery.encodeField gate)
        [] [] [] [] [] [] [])
      (some (cfg (some .unary) (afterN s) (LocalQuery.encodeField gate)
        [] (bits n).reverse (bits n).reverse [] [] [] []))
      (2 * (bits n).length + 1) := by
    simpa [LocalQuery.encodeField, bits, afterN, afterFieldCfg, finalField,
      nextField, hpos, List.append_assoc] using hn
  have hg := consumeFieldGate (bits gate) (afterN s)
    (by simp [afterN, nextField, hpos]) []
    (bits n).reverse (bits n).reverse [] [] [] []
  have hh : hasThird (remember (afterN s) none) = false := by
    simpa [afterN] using hthird
  have hf : immediateFalse (remember (afterN s) none) = false := by
    simpa [afterN] using hfalse
  have hposGate : (remember (afterN s) none).pos = .second := by
    simp [afterN, nextField, remember, hpos]
  have hfin : finalField (remember (afterN s) none) = true := by
    rw [finalField, hposGate, hh]
    decide
  have hg' : EvalsToInTime machine.step
      (cfg (some .unary) (afterN s) (LocalQuery.encodeField gate)
        [] (bits n).reverse (bits n).reverse [] [] [] [])
      (some (cfg (some .comparePrimary) (afterGate s) [] []
        (bits n).reverse (bits n).reverse (bits gate).reverse (bits gate).reverse [] []))
      (2 * (bits gate).length + 1) := by
    simpa [LocalQuery.encodeField, bits, afterGate, afterFieldCfg, hfin, hf,
      List.append_assoc] using hg
  convert EvalsToInTime.trans machine.step (2 * (bits n).length + 1)
    (2 * (bits gate).length + 1) _ _ _ hn' hg' using 1 <;> omega

def readThreeFields (s : State) (n gate arg : Nat)
    (hpos : s.pos = .first) (hthird : hasThird s = true)
    (hfalse : immediateFalse s = false) :
    EvalsToInTime machine.step
      (cfg (some .unary) s
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate ++ LocalQuery.encodeField arg)
        [] [] [] [] [] [] [])
      (some (cfg (some .comparePrimary) (argumentState (nextField (afterGate s)) (bits arg))
        [] [] (bits n).reverse (bits n).reverse (bits gate).reverse (bits gate).reverse
        (bits arg).reverse []))
      ((2 * (bits n).length + 1) + (2 * (bits gate).length + 1) +
        (2 * (bits arg).length + 1)) := by
  have hn := consumeFieldN (bits n) s hpos
    (LocalQuery.encodeField gate ++ LocalQuery.encodeField arg) [] [] [] [] [] []
  have hn' : EvalsToInTime machine.step
      (cfg (some .unary) s
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate ++ LocalQuery.encodeField arg)
        [] [] [] [] [] [] [])
      (some (cfg (some .unary) (afterN s)
        (LocalQuery.encodeField gate ++ LocalQuery.encodeField arg)
        [] (bits n).reverse (bits n).reverse [] [] [] []))
      (2 * (bits n).length + 1) := by
    simpa [LocalQuery.encodeField, bits, afterN, afterFieldCfg, finalField,
      nextField, hpos, List.append_assoc] using hn
  have hg := consumeFieldGate (bits gate) (afterN s)
    (by simp [afterN, nextField, hpos]) (LocalQuery.encodeField arg)
    (bits n).reverse (bits n).reverse [] [] [] []
  have hh : hasThird (remember (afterN s) none) = true := by
    simpa [afterN] using hthird
  have hposGate : (remember (afterN s) none).pos = .second := by
    simp [afterN, nextField, remember, hpos]
  have hfinGate : finalField (remember (afterN s) none) = false := by
    rw [finalField, hposGate, hh]
    decide
  have hg' : EvalsToInTime machine.step
      (cfg (some .unary) (afterN s)
        (LocalQuery.encodeField gate ++ LocalQuery.encodeField arg)
        [] (bits n).reverse (bits n).reverse [] [] [] [])
      (some (cfg (some .unary) (nextField (afterGate s)) (LocalQuery.encodeField arg)
        [] (bits n).reverse (bits n).reverse (bits gate).reverse (bits gate).reverse [] []))
      (2 * (bits gate).length + 1) := by
    simpa [LocalQuery.encodeField, bits, afterGate, afterFieldCfg, hfinGate,
      List.append_assoc] using hg
  have ha := consumeFieldArg (bits arg) (nextField (afterGate s))
    (by simp [afterGate, afterN, nextField, hpos]) []
    (bits n).reverse (bits n).reverse (bits gate).reverse (bits gate).reverse [] []
  have hfbase : immediateFalse (afterGate s) = false := by
    simpa [afterGate, afterN] using hfalse
  have hfa : immediateFalse (argumentState (nextField (afterGate s)) (bits arg)) = false := by
    simpa using hfbase
  have hposArg : (argumentState (nextField (afterGate s)) (bits arg)).pos = .third := by
    simp [afterGate, afterN, nextField, remember, hpos]
  have hfinArg : finalField (argumentState (nextField (afterGate s)) (bits arg)) = true := by
    rw [finalField, hposArg]
  have ha' : EvalsToInTime machine.step
      (cfg (some .unary) (nextField (afterGate s)) (LocalQuery.encodeField arg)
        [] (bits n).reverse (bits n).reverse (bits gate).reverse (bits gate).reverse [] [])
      (some (cfg (some .comparePrimary) (argumentState (nextField (afterGate s)) (bits arg))
        [] [] (bits n).reverse (bits n).reverse (bits gate).reverse (bits gate).reverse
        (bits arg).reverse []))
      (2 * (bits arg).length + 1) := by
    simp only [afterFieldCfg, hfinArg, hfa, Bool.true_eq, Bool.false_eq_true,
      if_true, if_false] at ha
    simpa [LocalQuery.encodeField, bits, List.append_assoc] using ha
  have hng : EvalsToInTime machine.step
      (cfg (some .unary) s
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate ++ LocalQuery.encodeField arg)
        [] [] [] [] [] [] [])
      (some (cfg (some .unary) (nextField (afterGate s)) (LocalQuery.encodeField arg)
        [] (bits n).reverse (bits n).reverse (bits gate).reverse (bits gate).reverse [] []))
      ((2 * (bits n).length + 1) + (2 * (bits gate).length + 1)) := by
    convert EvalsToInTime.trans machine.step (2 * (bits n).length + 1)
      (2 * (bits gate).length + 1) _ _ _ hn' hg' using 1 <;> omega
  convert EvalsToInTime.trans machine.step
    ((2 * (bits n).length + 1) + (2 * (bits gate).length + 1))
    (2 * (bits arg).length + 1) _ _ _ hng ha' using 1 <;> omega

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open RV.Extensions.UniformTC0.Model

/-- Complete execution for a gate-existence query. -/
def runGateExistsQuery (n gate : Nat) :
    EvalsToInTime machine.step
      (initList machine (LocalQuery.gateExists n gate).encode)
      (some (haltList machine [orLocalAnswer (.gateExists n gate)]))
      (8 * ((LocalQuery.gateExists n gate).encode.length + 1)) := by
  let s := tagState false false false
  let t := afterGate s
  have htag := readNonconstTag3 false false false
    (LocalQuery.encodeField n ++ LocalQuery.encodeField gate) (by rfl)
  have hfields := readTwoFields s n gate (by rfl) (by rfl) (by rfl)
  have hfinish := finishPrimary t (bits gate).reverse (bits n).reverse []
    (by simp [t, s, needsInputCompare, isInput, afterGate, afterN, tagState])
    (by simp [t, s, needsEdgeCompare, afterGate, afterN, tagState])
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ htag
    (EvalsToInTime.trans machine.step _ _ _ _ _ hfields hfinish)
  have hans : primaryAnswer
      (primaryScanState t (bits gate).reverse (bits n).reverse) =
      orLocalAnswer (.gateExists n gate) := by
    simpa [numericPrimaryState, bits, orLocalAnswer] using
      primaryAnswer_gateExists_state t n gate
        (by simp [t, s, afterGate, afterN, tagState])
        (by simp [t, s, afterGate, afterN, tagState, initialState])
  have h' : EvalsToInTime machine.step
      (initList machine (LocalQuery.gateExists n gate).encode)
      (some (haltList machine [orLocalAnswer (.gateExists n gate)]))
      (3 + ((2 * (bits n).length + 1) + (2 * (bits gate).length + 1)) +
        (2 * ((bits n).length + (bits gate).length) + 2)) := by
    simpa [LocalQuery.encode, s, t, hans, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h
  refine { h' with steps_le_m := ?_ }
  have hle := h'.steps_le_m
  simp [LocalQuery.encode, LocalQuery.encodeField_length, bits] at *
  omega


def runOutputQuery (n gate : Nat) :
    EvalsToInTime machine.step (initList machine (LocalQuery.isOutput n gate).encode)
      (some (haltList machine [orLocalAnswer (LocalQuery.isOutput n gate)]))
      (8 * ((LocalQuery.isOutput n gate).encode.length + 1)) := by
  let s := tagState false false true; let t := afterGate s
  have ht := readNonconstTag3 false false true (LocalQuery.encodeField n ++ LocalQuery.encodeField gate) (by rfl)
  have hf := readTwoFields s n gate (by rfl) (by rfl) (by rfl)
  have hz := finishPrimary t (bits gate).reverse (bits n).reverse []
    (by simp [t,s,needsInputCompare,isInput,afterGate,afterN,tagState])
    (by simp [t,s,needsEdgeCompare,afterGate,afterN,tagState])
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ ht
    (EvalsToInTime.trans machine.step _ _ _ _ _ hf hz)
  have ha : primaryAnswer (primaryScanState t (bits gate).reverse (bits n).reverse) =
      orLocalAnswer (LocalQuery.isOutput n gate) := by
    simpa [numericPrimaryState,bits,orLocalAnswer] using
      primaryAnswer_isOutput_state t n gate
        (by simp [t,s,afterGate,afterN,tagState])
        (by simp [t,s,afterGate,afterN,tagState,initialState])
  have h' : EvalsToInTime machine.step (initList machine (LocalQuery.isOutput n gate).encode)
      (some (haltList machine [orLocalAnswer (LocalQuery.isOutput n gate)]))
      (3 + ((2*(bits n).length+1)+(2*(bits gate).length+1)) +
        (2*((bits n).length+(bits gate).length)+2)) := by
    simpa [LocalQuery.encode,s,t,ha,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  refine {h' with steps_le_m := ?_}
  have hx:=h'.steps_le_m
  simp [LocalQuery.encode,LocalQuery.encodeField_length,bits] at *
  omega

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
