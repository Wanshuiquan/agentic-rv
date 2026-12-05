module

public import Extensions.UniformTC0.Model.Timed.ORPayload

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

/-- The exact configuration selected after the last payload bit of a field.
The supplied state and work stacks already include that payload bit. -/
def afterFieldCfg (s : State)
    (input nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.Cfg :=
  if finalField s then
    if immediateFalse s then
      cfg (some .cleanup) cleanupState input [] nPrimary nSecondary gatePrimary gateSecondary
        argument (false :: output)
    else
      cfg (some .comparePrimary) s input [] nPrimary nSecondary gatePrimary gateSecondary
        argument output
  else
    cfg (some .unary) (nextField s) input [] nPrimary nSecondary gatePrimary gateSecondary
      argument output

theorem remember_none_afterPrefix (s : State) (bits : List Bool) :
    remember (afterPrefix s bits) none = remember s none := by
  cases bits <;> rfl

@[simp] theorem finalField_remember (s : State) (value : Option Bool) :
    finalField (remember s value) = finalField s := by
  cases s.pos <;> rfl

@[simp] theorem immediateFalse_remember (s : State) (value : Option Bool) :
    immediateFalse (remember s value) = immediateFalse s := rfl

@[simp] theorem remember_remember (s : State) (first second : Option Bool) :
    remember (remember s first) second = remember s second := rfl

@[simp] theorem remember_pos (s : State) (value : Option Bool) :
    (remember s value).pos = s.pos := rfl

@[simp] theorem payloadLabel_remember (s : State) (value : Option Bool) :
    payloadLabel (remember s value) = payloadLabel s := by
  cases s.pos <;> rfl

theorem replicate_append_true_cons (n : Nat) (tail : List Bool) :
    List.replicate n true ++ true :: tail = true :: (List.replicate n true ++ tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using congrArg (true :: ·) ih

@[simp] theorem step_unary_marker (s : State)
    (input markers nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .unary) s (true :: input) markers
      nPrimary nSecondary gatePrimary gateSecondary argument output) =
      some (cfg (some .unary) (remember s (some true)) input (true :: markers)
        nPrimary nSecondary gatePrimary gateSecondary argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    rememberedTrue, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Read the unary width chunk, leaving the delimiter untouched. -/
def consumeUnaryPrefix (bits : List Bool) (s : State)
    (rest markers nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) s (List.replicate bits.length true ++ rest) markers
        nPrimary nSecondary gatePrimary gateSecondary argument output)
      (some (cfg (some .unary) (afterPrefix s bits) rest
        (List.replicate bits.length true ++ markers)
        nPrimary nSecondary gatePrimary gateSecondary argument output)) bits.length := by
  induction bits generalizing s markers with
  | nil =>
      simpa using EvalsToInTime.refl machine.step
        (cfg (some .unary) s rest markers nPrimary nSecondary gatePrimary gateSecondary
          argument output)
  | cons bit bits ih =>
      have hstep : EvalsToInTime machine.step
          (cfg (some .unary) s
            (List.replicate (bit :: bits).length true ++ rest) markers
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .unary) (remember s (some true))
            (List.replicate bits.length true ++ rest) (true :: markers)
            nPrimary nSecondary gatePrimary gateSecondary argument output)) 1 :=
        { steps := 1
          evals_in_steps := by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa [List.replicate_succ] using step_unary_marker s
              (List.replicate bits.length true ++ rest) markers nPrimary nSecondary
              gatePrimary gateSecondary argument output
          steps_le_m := le_rfl }
      have htail := ih (remember s (some true)) (true :: markers)
      have h := EvalsToInTime.trans machine.step 1 bits.length _ _ _ hstep htail
      rw [replicate_append_true_cons] at h
      simpa [List.replicate_succ, List.append_assoc, Nat.add_comm] using h

@[simp] theorem step_unary_delimiter_nonempty (s : State)
    (input markerTail nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .unary) s (false :: input) (true :: markerTail)
      nPrimary nSecondary gatePrimary gateSecondary argument output) =
      some (cfg (some (payloadLabel s)) (remember s (some true)) input
        (true :: markerTail) nPrimary nSecondary gatePrimary gateSecondary argument output) := by
  cases hp : s.pos <;>
    simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
      rememberedTrue, markerEmpty, payloadLabel, hp, Function.update] <;>
    congr 2 <;> funext stack <;> cases stack <;> rfl

@[simp] theorem step_payloadN_last (s : State) (bit : Bool)
    (input nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .payloadN) s (bit :: input) [true]
      nPrimary nSecondary gatePrimary gateSecondary argument output) =
      some (afterFieldCfg (remember s none) input (bit :: nPrimary) (bit :: nSecondary)
        gatePrimary gateSecondary argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, ignoreBit, remember, rememberedBit, markerEmpty, afterPayload, afterFinal, emit,
    afterFieldCfg, Function.update]
  split
  · split <;> simp_all
    <;> congr 2 <;> funext stack <;> cases stack <;> rfl
  · simp_all
    congr 2
    funext stack
    cases stack <;> rfl

@[simp] theorem step_payloadGate_last (s : State) (bit : Bool)
    (input nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .payloadGate) s (bit :: input) [true]
      nPrimary nSecondary gatePrimary gateSecondary argument output) =
      some (afterFieldCfg (remember s none) input nPrimary nSecondary
        (bit :: gatePrimary) (bit :: gateSecondary) argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, ignoreBit, remember, rememberedBit, markerEmpty, afterPayload, afterFinal, emit,
    afterFieldCfg, Function.update]
  split
  · split <;> simp_all
    <;> congr 2 <;> funext stack <;> cases stack <;> rfl
  · simp_all
    congr 2
    funext stack
    cases stack <;> rfl

@[simp] theorem step_unary_delimiter_empty (s : State)
    (input nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .unary) s (false :: input) []
      nPrimary nSecondary gatePrimary gateSecondary argument output) =
      some (afterFieldCfg (remember s none) input nPrimary nSecondary gatePrimary
        gateSecondary argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember, rememberedTrue, markerEmpty, afterFinal, emit,
    afterFieldCfg, Function.update]
  split
  · split <;> simp_all
    <;> congr 2 <;> funext stack <;> cases stack <;> rfl
  · simp_all
    congr 2
    funext stack
    cases stack <;> rfl

/-- Consume a nonempty N payload after its delimiter has been read. -/
def consumePayloadN (bits : List Bool) (hbits : bits ≠ []) (s : State)
    (rest nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .payloadN) s (bits ++ rest) (List.replicate bits.length true)
        nPrimary nSecondary gatePrimary gateSecondary argument output)
      (some (afterFieldCfg (remember s none) rest
        (bits.reverse ++ nPrimary) (bits.reverse ++ nSecondary)
        gatePrimary gateSecondary argument output)) bits.length :=
  match bits with
  | [] => False.elim (hbits rfl)
  | [bit] => by
      refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
      simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
      simpa using step_payloadN_last s bit rest nPrimary nSecondary gatePrimary
        gateSecondary argument output
  | bit :: next :: tail => by
      have hstep : EvalsToInTime machine.step
          (cfg (some .payloadN) s ((bit :: next :: tail) ++ rest)
            (List.replicate (bit :: next :: tail).length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .payloadN) (remember s (some true)) ((next :: tail) ++ rest)
            (List.replicate (next :: tail).length true)
            (bit :: nPrimary) (bit :: nSecondary) gatePrimary gateSecondary argument output)) 1 :=
        { steps := 1
          evals_in_steps := by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa [List.replicate_succ] using step_payloadN_more s bit
              ((next :: tail) ++ rest) (List.replicate tail.length true)
              nPrimary nSecondary gatePrimary gateSecondary argument output
          steps_le_m := le_rfl }
      have hrest := consumePayloadN (next :: tail) (by simp) (remember s (some true)) rest
        (bit :: nPrimary) (bit :: nSecondary) gatePrimary gateSecondary argument output
      have h := EvalsToInTime.trans machine.step 1 (next :: tail).length _ _ _ hstep hrest
      simpa [List.reverse_cons, List.append_assoc] using h
termination_by bits.length

/-- Consume a nonempty Gate payload after its delimiter has been read. -/
def consumePayloadGate (bits : List Bool) (hbits : bits ≠ []) (s : State)
    (rest nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .payloadGate) s (bits ++ rest) (List.replicate bits.length true)
        nPrimary nSecondary gatePrimary gateSecondary argument output)
      (some (afterFieldCfg (remember s none) rest nPrimary nSecondary
        (bits.reverse ++ gatePrimary) (bits.reverse ++ gateSecondary)
        argument output)) bits.length :=
  match bits with
  | [] => False.elim (hbits rfl)
  | [bit] => by
      refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
      simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
      simpa using step_payloadGate_last s bit rest nPrimary nSecondary gatePrimary
        gateSecondary argument output
  | bit :: next :: tail => by
      have hstep : EvalsToInTime machine.step
          (cfg (some .payloadGate) s ((bit :: next :: tail) ++ rest)
            (List.replicate (bit :: next :: tail).length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .payloadGate) (remember s (some true)) ((next :: tail) ++ rest)
            (List.replicate (next :: tail).length true)
            nPrimary nSecondary (bit :: gatePrimary) (bit :: gateSecondary) argument output)) 1 :=
        { steps := 1
          evals_in_steps := by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa [List.replicate_succ] using step_payloadGate_more s bit
              ((next :: tail) ++ rest) (List.replicate tail.length true)
              nPrimary nSecondary gatePrimary gateSecondary argument output
          steps_le_m := le_rfl }
      have hrest := consumePayloadGate (next :: tail) (by simp) (remember s (some true)) rest
        nPrimary nSecondary (bit :: gatePrimary) (bit :: gateSecondary) argument output
      have h := EvalsToInTime.trans machine.step 1 (next :: tail).length _ _ _ hstep hrest
      simpa [List.reverse_cons, List.append_assoc] using h
termination_by bits.length

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

/-- State after the argument payload has updated its one-bit shape classifier.
The remembered input bit is cleared by the final empty-marker peek. -/
def argumentState : State → List Bool → State
  | s, [] => remember s none
  | s, bit :: bits => argumentState (updateArgClass s bit) bits

@[simp] theorem argumentState_nil (s : State) : argumentState s [] = remember s none := rfl
@[simp] theorem argumentState_cons (s : State) (bit : Bool) (bits : List Bool) :
    argumentState s (bit :: bits) = argumentState (updateArgClass s bit) bits := rfl

@[simp] theorem updateArgClass_remember (s : State) (value : Option Bool) (bit : Bool) :
    updateArgClass (remember s value) bit = remember (updateArgClass s bit) value := by
  cases s.argClass <;> cases bit <;> rfl

@[simp] theorem argumentState_remember (s : State) (remembered : Option Bool)
    (bits : List Bool) : argumentState (remember s remembered) bits = argumentState s bits := by
  induction bits generalizing s with
  | nil => rfl
  | cons bit bits ih =>
      rw [argumentState_cons, argumentState_cons]
      exact ih (updateArgClass s bit)

@[simp] theorem step_payloadArg_more (s : State) (bit : Bool)
    (input markerTail nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .payloadArg) s (bit :: input) (true :: true :: markerTail)
      nPrimary nSecondary gatePrimary gateSecondary argument output) =
      some (cfg (some .payloadArg) (remember (updateArgClass s bit) (some true)) input
        (true :: markerTail) nPrimary nSecondary gatePrimary gateSecondary
        (bit :: argument) output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, ignoreBit, remember,
    rememberedBit, updateArgClass, markerEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_payloadArg_last (s : State) (bit : Bool)
    (input nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .payloadArg) s (bit :: input) [true]
      nPrimary nSecondary gatePrimary gateSecondary argument output) =
      some (afterFieldCfg (argumentState s [bit]) input nPrimary nSecondary
        gatePrimary gateSecondary (bit :: argument) output) := by
  cases s with
  | mk remembered tags pos primaryData secondaryData argClass =>
    cases tags with
    | mk tag0 tag1 tag2 =>
      cases tag0 <;> cases tag1 <;> cases tag2 <;> cases pos <;>
        cases argClass <;> cases bit <;>
        simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, ignoreBit, remember,
          rememberedBit, updateArgClass, markerEmpty, afterPayload, afterFinal, emit,
          afterFieldCfg, argumentState, finalField, immediateFalse, nextField,
          hasThird, Function.update] <;>
        congr 2 <;> funext stack <;> cases stack <;> rfl

/-- Consume a nonempty argument payload, updating both its bit stack and its
empty/one/bad classifier. -/
def consumePayloadArg (bits : List Bool) (hbits : bits ≠ []) (s : State)
    (rest nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .payloadArg) s (bits ++ rest) (List.replicate bits.length true)
        nPrimary nSecondary gatePrimary gateSecondary argument output)
      (some (afterFieldCfg (argumentState s bits) rest nPrimary nSecondary
        gatePrimary gateSecondary (bits.reverse ++ argument) output)) bits.length :=
  match bits with
  | [] => False.elim (hbits rfl)
  | [bit] => by
      simpa using (show EvalsToInTime machine.step
        (cfg (some .payloadArg) s (bit :: rest) [true]
          nPrimary nSecondary gatePrimary gateSecondary argument output)
        (some (afterFieldCfg (argumentState s [bit]) rest nPrimary nSecondary
          gatePrimary gateSecondary (bit :: argument) output)) 1 from
        { steps := 1
          evals_in_steps := step_payloadArg_last s bit rest nPrimary nSecondary
            gatePrimary gateSecondary argument output
          steps_le_m := le_rfl })
  | bit :: next :: tail => by
      let s' := remember (updateArgClass s bit) (some true)
      have hstep : EvalsToInTime machine.step
          (cfg (some .payloadArg) s ((bit :: next :: tail) ++ rest)
            (List.replicate (bit :: next :: tail).length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .payloadArg) s' ((next :: tail) ++ rest)
            (List.replicate (next :: tail).length true)
            nPrimary nSecondary gatePrimary gateSecondary (bit :: argument) output)) 1 :=
        { steps := 1
          evals_in_steps := by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa [s', List.replicate_succ] using step_payloadArg_more s bit
              ((next :: tail) ++ rest) (List.replicate tail.length true)
              nPrimary nSecondary gatePrimary gateSecondary argument output
          steps_le_m := le_rfl }
      have hrest := consumePayloadArg (next :: tail) (by simp) s' rest
        nPrimary nSecondary gatePrimary gateSecondary (bit :: argument) output
      have h := EvalsToInTime.trans machine.step 1 (next :: tail).length _ _ _ hstep hrest
      simpa [s', argumentState_remember, List.reverse_cons, List.append_assoc] using h
termination_by bits.length

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

/-- Consume one complete first (N) field, including its unary width chunk and
its delimiter. -/
def consumeFieldN (bits : List Bool) (s : State) (hpos : s.pos = .first)
    (rest nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) s
        (List.replicate bits.length true ++ false :: bits ++ rest) []
        nPrimary nSecondary gatePrimary gateSecondary argument output)
      (some (afterFieldCfg (remember s none) rest
        (bits.reverse ++ nPrimary) (bits.reverse ++ nSecondary)
        gatePrimary gateSecondary argument output)) (2 * bits.length + 1) := by
  cases bits with
  | nil =>
      exact
        { steps := 1
          evals_in_steps := (by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa using step_unary_delimiter_empty s rest nPrimary nSecondary
              gatePrimary gateSecondary argument output)
          steps_le_m := by simp }
  | cons bit bits =>
      let word := bit :: bits
      have hUnary : EvalsToInTime machine.step
          (cfg (some .unary) s
            (List.replicate word.length true ++ false :: word ++ rest) []
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .unary) (afterPrefix s word) (false :: word ++ rest)
            (List.replicate word.length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)) word.length := by
        simpa using consumeUnaryPrefix word s (false :: word ++ rest) []
          nPrimary nSecondary gatePrimary gateSecondary argument output
      have hDelimiter : EvalsToInTime machine.step
          (cfg (some .unary) (afterPrefix s word) (false :: word ++ rest)
            (List.replicate word.length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .payloadN) (afterPrefix s word) (word ++ rest)
            (List.replicate word.length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)) 1 :=
        { steps := 1
          evals_in_steps := by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa [word, hpos, payloadLabel, List.replicate_succ, Nat.add_comm] using
              step_unary_delimiter_nonempty (afterPrefix s word) (word ++ rest)
                (List.replicate bits.length true) nPrimary nSecondary gatePrimary
                gateSecondary argument output
          steps_le_m := le_rfl }
      have hPayload := consumePayloadN word (by simp [word]) (afterPrefix s word) rest
        nPrimary nSecondary gatePrimary gateSecondary argument output
      have hFirst := EvalsToInTime.trans machine.step word.length 1 _ _ _
        hUnary hDelimiter
      have h := EvalsToInTime.trans machine.step (1 + word.length) word.length _ _ _
        hFirst hPayload
      convert h using 1 <;>
        simp [word, remember_none_afterPrefix, Nat.add_comm, Nat.mul_add,
          Nat.add_assoc] <;> omega

/-- Consume one complete second (Gate) field. -/
def consumeFieldGate (bits : List Bool) (s : State) (hpos : s.pos = .second)
    (rest nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) s
        (List.replicate bits.length true ++ false :: bits ++ rest) []
        nPrimary nSecondary gatePrimary gateSecondary argument output)
      (some (afterFieldCfg (remember s none) rest nPrimary nSecondary
        (bits.reverse ++ gatePrimary) (bits.reverse ++ gateSecondary)
        argument output)) (2 * bits.length + 1) := by
  cases bits with
  | nil =>
      exact
        { steps := 1
          evals_in_steps := (by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa using step_unary_delimiter_empty s rest nPrimary nSecondary
              gatePrimary gateSecondary argument output)
          steps_le_m := by simp }
  | cons bit bits =>
      let word := bit :: bits
      have hUnary : EvalsToInTime machine.step
          (cfg (some .unary) s
            (List.replicate word.length true ++ false :: word ++ rest) []
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .unary) (afterPrefix s word) (false :: word ++ rest)
            (List.replicate word.length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)) word.length := by
        simpa using consumeUnaryPrefix word s (false :: word ++ rest) []
          nPrimary nSecondary gatePrimary gateSecondary argument output
      have hDelimiter : EvalsToInTime machine.step
          (cfg (some .unary) (afterPrefix s word) (false :: word ++ rest)
            (List.replicate word.length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .payloadGate) (afterPrefix s word) (word ++ rest)
            (List.replicate word.length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)) 1 :=
        { steps := 1
          evals_in_steps := by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa [word, hpos, payloadLabel, List.replicate_succ, Nat.add_comm] using
              step_unary_delimiter_nonempty (afterPrefix s word) (word ++ rest)
                (List.replicate bits.length true) nPrimary nSecondary gatePrimary
                gateSecondary argument output
          steps_le_m := le_rfl }
      have hPayload := consumePayloadGate word (by simp [word]) (afterPrefix s word) rest
        nPrimary nSecondary gatePrimary gateSecondary argument output
      have hFirst := EvalsToInTime.trans machine.step word.length 1 _ _ _
        hUnary hDelimiter
      have h := EvalsToInTime.trans machine.step (1 + word.length) word.length _ _ _
        hFirst hPayload
      convert h using 1 <;>
        simp [word, remember_none_afterPrefix, Nat.add_comm, Nat.mul_add,
          Nat.add_assoc] <;> omega

/-- Consume one complete third (argument) field. -/
def consumeFieldArg (bits : List Bool) (s : State) (hpos : s.pos = .third)
    (rest nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) s
        (List.replicate bits.length true ++ false :: bits ++ rest) []
        nPrimary nSecondary gatePrimary gateSecondary argument output)
      (some (afterFieldCfg (argumentState s bits) rest nPrimary nSecondary
        gatePrimary gateSecondary (bits.reverse ++ argument) output))
      (2 * bits.length + 1) := by
  cases bits with
  | nil =>
      exact
        { steps := 1
          evals_in_steps := (by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa using step_unary_delimiter_empty s rest nPrimary nSecondary
              gatePrimary gateSecondary argument output)
          steps_le_m := by simp }
  | cons bit bits =>
      let word := bit :: bits
      have hUnary : EvalsToInTime machine.step
          (cfg (some .unary) s
            (List.replicate word.length true ++ false :: word ++ rest) []
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .unary) (afterPrefix s word) (false :: word ++ rest)
            (List.replicate word.length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)) word.length := by
        simpa using consumeUnaryPrefix word s (false :: word ++ rest) []
          nPrimary nSecondary gatePrimary gateSecondary argument output
      have hDelimiter : EvalsToInTime machine.step
          (cfg (some .unary) (afterPrefix s word) (false :: word ++ rest)
            (List.replicate word.length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)
          (some (cfg (some .payloadArg) (afterPrefix s word) (word ++ rest)
            (List.replicate word.length true)
            nPrimary nSecondary gatePrimary gateSecondary argument output)) 1 :=
        { steps := 1
          evals_in_steps := by
            simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
            simpa [word, hpos, payloadLabel, List.replicate_succ, Nat.add_comm] using
              step_unary_delimiter_nonempty (afterPrefix s word) (word ++ rest)
                (List.replicate bits.length true) nPrimary nSecondary gatePrimary
                gateSecondary argument output
          steps_le_m := le_rfl }
      have hPayload := consumePayloadArg word (by simp [word]) (afterPrefix s word) rest
        nPrimary nSecondary gatePrimary gateSecondary argument output
      have hFirst := EvalsToInTime.trans machine.step word.length 1 _ _ _
        hUnary hDelimiter
      have h := EvalsToInTime.trans machine.step (1 + word.length) word.length _ _ _
        hFirst hPayload
      convert h using 1 <;>
        simp [word, argumentState_remember, Nat.add_comm, Nat.mul_add,
          Nat.add_assoc] <;> omega

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

/-- Once the argument-shape classifier is bad, consuming further payload bits
cannot recover it. -/
@[simp] theorem argumentState_argClass_bad (s : State) (bits : List Bool)
    (hbad : s.argClass = .bad) : (argumentState s bits).argClass = .bad := by
  induction bits generalizing s with
  | nil => simpa [argumentState, remember, hbad]
  | cons bit bits ih =>
      apply ih (updateArgClass s bit)
      simp [updateArgClass, hbad]

/-- Starting from the empty classifier, exactly the one-bit payload `[true]`
is classified as one. -/
theorem argumentState_argClass_one_iff (s : State) (bits : List Bool)
    (hempty : s.argClass = .empty) :
    (argumentState s bits).argClass = .one ↔ bits = [true] := by
  cases bits with
  | nil => simp [argumentState, remember, hempty]
  | cons bit bits =>
      cases bits with
      | nil => cases bit <;> simp [argumentState, updateArgClass, remember, hempty]
      | cons next tail =>
          have hbad : (updateArgClass (updateArgClass s bit) next).argClass = .bad := by
            cases bit <;> cases next <;> simp [updateArgClass, hempty]
          have hsticky := argumentState_argClass_bad
            (updateArgClass (updateArgClass s bit) next) tail hbad
          simp only [argumentState_cons]
          rw [hsticky]
          simp

private theorem eq_zero_of_bits_eq_nil (n : Nat) (hbits : n.bits = []) : n = 0 := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit bit n hn => simp [Nat.bits_append_bit n bit hn] at hbits

/-- The argument payload of the canonical natural encoding is the little-endian
`Nat.bits` component.  Its one-bit classifier therefore recognizes exactly
cutoff `1`. -/
@[simp] theorem argumentState_bits_argClass_one_iff (s : State) (cutoff : Nat)
    (hempty : s.argClass = .empty) :
    (argumentState s cutoff.bits).argClass = .one ↔ cutoff = 1 := by
  rw [argumentState_argClass_one_iff s cutoff.bits hempty]
  constructor
  · intro hbits
    have hbodd : cutoff.bodd = true := by
      rw [Nat.bodd_eq_bits_head, hbits]
      rfl
    have hdivBits : cutoff.div2.bits = [] := by
      rw [Nat.div2_bits_eq_tail, hbits]
      rfl
    have hdiv : cutoff.div2 = 0 := eq_zero_of_bits_eq_nil cutoff.div2 hdivBits
    rw [← Nat.bit_bodd_div2 cutoff, hbodd, hdiv]
    rfl
  · rintro rfl
    exact Nat.one_bits

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

/-- `ORRun` supplies argument payloads through Mathlib's canonical
`Computability.encodeNat`.  Starting from an empty shape classifier, this
payload is classified as one exactly for the natural number `1`. -/
@[simp] theorem argumentState_encodeNat_argClass_one_iff
    (s : State) (cutoff : Nat) (hempty : s.argClass = .empty) :
    (argumentState s (Computability.encodeNat cutoff)).argClass = .one ↔ cutoff = 1 := by
  rw [argumentState_argClass_one_iff s (Computability.encodeNat cutoff) hempty]
  constructor
  · intro henc
    calc
      cutoff = Computability.decodeNat (Computability.encodeNat cutoff) :=
        (Computability.decode_encodeNat cutoff).symm
      _ = Computability.decodeNat (Computability.encodeNat 1) := by
        rw [henc]
        rfl
      _ = 1 := Computability.decode_encodeNat 1
  · rintro rfl
    rfl

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
