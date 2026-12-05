module

public import Extensions.UniformTC0.Routes.Machines.RecordProjection

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.RecordProjection
noncomputable section

abbrev encodeField (bits : List Bool) : List Bool :=
  List.replicate bits.length true ++ false :: bits

def encodeFields (fields : List (List Bool)) : List Bool :=
  (fields.map encodeField).flatten

theorem unary_cons (n : Nat) (tail : List Bool) :
    List.replicate n true ++ true :: tail = true :: (List.replicate n true ++ tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append] using congrArg (true :: ·) ih

@[simp] theorem encodeFields_nil : encodeFields [] = [] := rfl
@[simp] theorem encodeFields_cons (w : List Bool) (ws : List (List Bool)) :
    encodeFields (w::ws) = encodeField w ++ encodeFields ws := by
  simp [encodeFields]

/-- Scan the unary length header. -/
def readUnary (selected : Nat) (p : Nat) (hp : p ≤ selected) (k : Nat)
    (input markers buffer output : List Bool) :
    EvalsToInTime (machine selected).step
      (cfg selected (some .unary) (stateAt selected p hp)
        (List.replicate k true ++ false::input) markers buffer output)
      (some (cfg selected (some .payload) (stateAt selected p hp) input
        (List.replicate k true ++ markers) buffer output)) (k+1) := by
  induction k generalizing markers with
  | zero => exact oneStep (step_unary_false selected p hp input markers buffer output)
  | succ k ih =>
      have hs := oneStep (step_unary_true selected p hp
        (List.replicate k true ++ false::input) markers buffer output)
      have h := EvalsToInTime.trans (machine selected).step 1 (k+1) _ _ _ hs
        (ih (true::markers))
      convert h using 1 <;> simp [List.replicate_succ, unary_cons]

/-- Discard the payload of a field preceding the selected one. -/
def skipPayload (selected : Nat) (p : Nat) (hp : p < selected)
    (bits input buffer output : List Bool) :
    EvalsToInTime (machine selected).step
      (cfg selected (some .payload) (stateAt selected p (Nat.le_of_lt hp))
        (bits++input) (List.replicate bits.length true) buffer output)
      (some (cfg selected (some .unary) (stateAt selected (p+1) (by omega))
        input [] buffer output)) (bits.length+1) := by
  induction bits with
  | nil => exact oneStep (step_payload_next selected p hp input buffer output)
  | cons x bits ih =>
      have hs := oneStep (step_payload_skip selected p hp x
        (bits++input) (List.replicate bits.length true) buffer output)
      have h := EvalsToInTime.trans (machine selected).step 1 (bits.length+1) _ _ _ hs ih
      simpa [List.replicate_succ] using h

/-- Copy the selected payload into the reverse buffer. -/
def keepPayload (selected : Nat) (bits input buffer output : List Bool) :
    EvalsToInTime (machine selected).step
      (cfg selected (some .payload) (stateAt selected selected le_rfl)
        (bits++input) (List.replicate bits.length true) buffer output)
      (some (cfg selected (some .restore) (stateAt selected selected le_rfl)
        input [] (bits.reverse++buffer) output)) (bits.length+1) := by
  induction bits generalizing buffer with
  | nil => exact oneStep (step_payload_restore selected input buffer output)
  | cons x bits ih =>
      have hs := oneStep (step_payload_keep selected x
        (bits++input) (List.replicate bits.length true) buffer output)
      have h := EvalsToInTime.trans (machine selected).step 1 (bits.length+1) _ _ _ hs
        (ih (x::buffer))
      simpa [List.replicate_succ, List.reverse_cons, List.append_assoc] using h

/-- Restore the selected payload in its original order onto output. -/
def restorePayload (selected : Nat) (bits input markers output : List Bool) :
    EvalsToInTime (machine selected).step
      (cfg selected (some .restore) (stateAt selected selected le_rfl)
        input markers bits output)
      (some (cfg selected (some .cleanup) (stateAt selected selected le_rfl)
        input markers [] (bits.reverse++output))) (bits.length+1) := by
  induction bits generalizing output with
  | nil => exact oneStep (step_restore_nil selected input markers output)
  | cons x bits ih =>
      have hs := oneStep (step_restore_cons selected x input markers bits output)
      have h := EvalsToInTime.trans (machine selected).step 1 (bits.length+1) _ _ _ hs
        (ih (x::output))
      simpa [List.reverse_cons, List.append_assoc] using h

/-- Consume every bit after the selected field and halt with all work stacks empty. -/
def cleanupWord (selected : Nat) (suffix output : List Bool) :
    EvalsToInTime (machine selected).step
      (cfg selected (some .cleanup) (stateAt selected selected le_rfl)
        suffix [] [] output)
      (some (cfg selected none (initialState selected) [] [] [] output)) (suffix.length+2) := by
  induction suffix with
  | nil =>
      have h1 := oneStep (step_cleanup_nil selected [] [] output)
      have h2 := oneStep (step_done selected (initialState selected) [] [] [] output)
      simpa using EvalsToInTime.trans (machine selected).step 1 1 _ _ _ h1 h2
  | cons x suffix ih =>
      have hs := oneStep (step_cleanup_cons selected x suffix [] [] output)
      have h := EvalsToInTime.trans (machine selected).step 1 (suffix.length+2) _ _ _ hs ih
      simpa using h

/-- A complete preceding field costs exactly its encoded length plus one phase step. -/
def skipField (selected : Nat) (p : Nat) (hp : p < selected)
    (bits input buffer output : List Bool) :
    EvalsToInTime (machine selected).step
      (cfg selected (some .unary) (stateAt selected p (Nat.le_of_lt hp))
        (encodeField bits ++ input) [] buffer output)
      (some (cfg selected (some .unary) (stateAt selected (p+1) (by omega))
        input [] buffer output)) (2*bits.length+2) := by
  have hu := readUnary selected p (Nat.le_of_lt hp) bits.length (bits++input) [] buffer output
  have hpayload := skipPayload selected p hp bits input buffer output
  simp only [List.append_nil] at hu
  have h := EvalsToInTime.trans (machine selected).step (bits.length+1)
    (bits.length+1) _ _ _ hu hpayload
  convert h using 1
  · simp [encodeField, List.append_assoc]
  · omega

end
end RV.Extensions.UniformTC0.Routes.Machines.RecordProjection
