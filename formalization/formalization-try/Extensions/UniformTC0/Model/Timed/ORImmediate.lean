module

public import Extensions.UniformTC0.Model.Timed.ORTags
public import Extensions.UniformTC0.Model.Timed.ORFields
public import Extensions.UniformTC0.Model.Timed.ORCleanup
public import Extensions.UniformTC0.Model.BinaryDirectConnection

@[expose] public section

open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
open RV.Extensions.UniformTC0.Model

/-- Read both fields of a query whose answer is immediately false, then clean
all copies of the payloads. -/
def finishImmediateFields (s : State) (n gate : Nat)
    (hp : s.pos = .first) (ht : hasThird s = false)
    (hf : immediateFalse s = true) :
    EvalsToInTime machine.step
      (cfg (some .unary) s (LocalQuery.encodeField n ++ LocalQuery.encodeField gate)
        [] [] [] [] [] [] [])
      (some (haltList machine [false]))
      (3 * ((Computability.encodeNat n).length + (Computability.encodeNat gate).length) + 3) := by
  let nb := Computability.encodeNat n
  let gb := Computability.encodeNat gate
  let s2 : State := { s with pos := .second, remembered := none }
  have hn := consumeFieldN nb s hp (LocalQuery.encodeField gate) [] [] [] [] [] []
  have hn' : EvalsToInTime machine.step
      (cfg (some .unary) s (LocalQuery.encodeField n ++ LocalQuery.encodeField gate)
        [] [] [] [] [] [] [])
      (some (cfg (some .unary) s2 (LocalQuery.encodeField gate)
        [] nb.reverse nb.reverse [] [] [] [])) (2 * nb.length + 1) := by
    simpa [LocalQuery.encodeField, nb, s2, afterFieldCfg, finalField,
      nextField, remember, hp, List.append_assoc] using hn
  have hg := consumeFieldGate gb s2 (by rfl) [] nb.reverse nb.reverse [] [] [] []
  have hfin : finalField (remember s2 none) = true := by
    simpa [finalField, remember, s2, hasThird] using congrArg Bool.not ht
  have hf' : immediateFalse (remember s2 none) = true := by
    simpa [immediateFalse, remember, s2] using hf
  have hg' : EvalsToInTime machine.step
      (cfg (some .unary) s2 (LocalQuery.encodeField gate)
        [] nb.reverse nb.reverse [] [] [] [])
      (some (cfg (some .cleanup) cleanupState [] [] nb.reverse nb.reverse
        gb.reverse gb.reverse [] [false])) (2 * gb.length + 1) := by
    simpa [LocalQuery.encodeField, gb, afterFieldCfg, hfin, hf'] using hg
  have hc := cleanupBounded (nb.length + gb.length)
    [] [] nb.reverse nb.reverse gb.reverse gb.reverse [] [false]
    (by simp) (by simp) (by simp only [List.length_reverse]; omega) (by simp only [List.length_reverse]; omega)
    (by simp only [List.length_reverse]; omega) (by simp only [List.length_reverse]; omega) (by simp)
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ hn'
    (EvalsToInTime.trans machine.step _ _ _ _ _ hg' hc)
  exact { h with steps_le_m := by have := h.steps_le_m; dsimp [nb, gb] at *; omega }

def runConstQuery (n gate : Nat) (value : Bool) :
    EvalsToInTime machine.step
      (initList machine (LocalQuery.isConst n gate value).encode)
      (some (haltList machine [false]))
      (8 * ((LocalQuery.isConst n gate value).encode.length + 1)) := by
  have hh := readConstTag4 value (LocalQuery.encodeField n ++ LocalQuery.encodeField gate)
  have hf := finishImmediateFields (tagState false true true) n gate
    (by rfl) (by rfl) (by rfl)
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ hh hf
  have h' : EvalsToInTime machine.step
      (initList machine (LocalQuery.isConst n gate value).encode)
      (some (haltList machine [false]))
      (4 + (3 * ((Computability.encodeNat n).length +
        (Computability.encodeNat gate).length) + 3)) := by
    simpa [LocalQuery.encode, List.append_assoc, Nat.add_comm] using h
  refine { h' with steps_le_m := ?_ }
  have := h'.steps_le_m
  simp only [LocalQuery.encode, List.length_append, List.length_cons,
    List.length_nil, LocalQuery.encodeField_length]
  omega

def runNegQuery (n gate : Nat) :
    EvalsToInTime machine.step
      (initList machine (LocalQuery.isNeg n gate).encode)
      (some (haltList machine [false]))
      (8 * ((LocalQuery.isNeg n gate).encode.length + 1)) := by
  have hh := readNonconstTag3 true false false
    (LocalQuery.encodeField n ++ LocalQuery.encodeField gate) (by rfl)
  have hf := finishImmediateFields (tagState true false false) n gate
    (by rfl) (by rfl) (by rfl)
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ hh hf
  have h' : EvalsToInTime machine.step
      (initList machine (LocalQuery.isNeg n gate).encode)
      (some (haltList machine [false]))
      (3 + (3 * ((Computability.encodeNat n).length +
        (Computability.encodeNat gate).length) + 3)) := by
    simpa [LocalQuery.encode, List.append_assoc, Nat.add_comm] using h
  refine { h' with steps_le_m := ?_ }
  have := h'.steps_le_m
  simp only [LocalQuery.encode, List.length_append, List.length_cons,
    List.length_nil, LocalQuery.encodeField_length]
  omega

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
