module

public import Extensions.UniformTC0.Model.Timed.DFA

@[expose] public section

/-!
# Stack machines for self-delimiting binary fields

`LocalQuery.encodeField` writes `k` unary markers, a false delimiter, and then
`k` payload bits.  This file gives the concrete multitape phase used to read
such a field.  The unread suffix stays on the input stack, unary markers are
kept on a work stack, and payload bits are pushed onto a payload stack.
-/

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed

namespace FieldReader

inductive Stack where
  | input
  | markers
  | payload
deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.input, .markers, .payload] (by intro stack; cases stack <;> simp)
inductive Label where
  | unary
  | payload
deriving DecidableEq

instance : Fintype Label :=
  Fintype.ofList [.unary, .payload] (by intro label; cases label <;> simp)
/-- The first component holds the symbol most recently popped from the input;
the second records whether the marker stack is empty. -/
abbrev State := Option Bool × Bool

def initialState : State := (none, false)

def rememberInput (state : State) (symbol : Option Bool) : State :=
  (symbol, state.2)

def rememberMarkerEmpty (state : State) (symbol : Option Bool) : State :=
  (state.1, symbol.isNone)

def sawUnaryMarker (state : State) : Bool :=
  state.1 == some true

def markerStackEmpty (state : State) : Bool := state.2

def rememberedBit (state : State) : Bool := state.1.getD false

/-- Read a self-delimiting field.  Every stack uses the Boolean alphabet;
`true` is the sole marker symbol on `Stack.markers`.

The unary phase consumes one symbol per step.  On the delimiter it peeks at
the marker stack, immediately halting for the zero-width field.  The payload
phase pops one marker and one payload bit in a single TM2 step, pushes that bit
onto the payload stack, and halts precisely after consuming the last marker.
-/
def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .payload
  Γ _ := Bool
  Λ := Label
  main := .unary
  σ := State
  initialState := FieldReader.initialState
  m
    | .unary =>
        TM2.Stmt.pop .input rememberInput <|
          TM2.Stmt.branch sawUnaryMarker
            (TM2.Stmt.push .markers (fun _ => true) <|
              TM2.Stmt.load (fun _ => FieldReader.initialState) <|
                TM2.Stmt.goto (fun _ => .unary))
            (TM2.Stmt.peek .markers rememberMarkerEmpty <|
              TM2.Stmt.branch markerStackEmpty
                (TM2.Stmt.load (fun _ => FieldReader.initialState) TM2.Stmt.halt)
                (TM2.Stmt.goto (fun _ => .payload)))
    | .payload =>
        TM2.Stmt.pop .markers (fun state _ => state) <|
          TM2.Stmt.pop .input rememberInput <|
            TM2.Stmt.push .payload rememberedBit <|
              TM2.Stmt.peek .markers rememberMarkerEmpty <|
                TM2.Stmt.branch markerStackEmpty
                  (TM2.Stmt.load (fun _ => FieldReader.initialState) TM2.Stmt.halt)
                  (TM2.Stmt.goto (fun _ => .payload))

def cfg (label : Option Label) (state : State)
    (input markers payload : List Bool) : machine.Cfg where
  l := label
  var := state
  stk
    | .input => input
    | .markers => markers
    | .payload => payload

@[simp] theorem step_unary_marker (input markers payload : List Bool) :
    machine.step
      (cfg (some .unary) initialState (true :: input) markers payload) =
    some (cfg (some .unary) initialState input (true :: markers) payload) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberInput, rememberMarkerEmpty,
    sawUnaryMarker, markerStackEmpty, rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_delimiter_nonempty (input markerTail payload : List Bool) :
    machine.step
      (cfg (some .unary) initialState (false :: input)
        (true :: markerTail) payload) =
    some (cfg (some .payload) (some false, false) input
      (true :: markerTail) payload) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberInput, rememberMarkerEmpty,
    sawUnaryMarker, markerStackEmpty, rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_delimiter_empty (input payload : List Bool) :
    machine.step
      (cfg (some .unary) initialState (false :: input) [] payload) =
    some (cfg none initialState input [] payload) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberInput, rememberMarkerEmpty,
    sawUnaryMarker, markerStackEmpty, rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_payload_more (bit : Bool) (input markerTail payload : List Bool) :
    machine.step
      (cfg (some .payload) (some false, false) (bit :: input)
        (true :: true :: markerTail) payload) =
    some (cfg (some .payload) (some bit, false) input
      (true :: markerTail) (bit :: payload)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberInput, rememberMarkerEmpty,
    sawUnaryMarker, markerStackEmpty, rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_payload_more_after (previous bit : Bool)
    (input markerTail payload : List Bool) :
    machine.step
      (cfg (some .payload) (some previous, false) (bit :: input)
        (true :: true :: markerTail) payload) =
    some (cfg (some .payload) (some bit, false) input
      (true :: markerTail) (bit :: payload)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberInput, rememberMarkerEmpty,
    sawUnaryMarker, markerStackEmpty, rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_payload_last (previous bit : Bool)
    (input payload : List Bool) :
    machine.step
      (cfg (some .payload) (some previous, false) (bit :: input)
        [true] payload) =
    some (cfg none initialState input [] (bit :: payload)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberInput, rememberMarkerEmpty,
    sawUnaryMarker, markerStackEmpty, rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Consuming one unary marker is an exact one-step timed evaluation. -/
def consumeUnaryMarker (input markers payload : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) initialState (true :: input) markers payload)
      (some (cfg (some .unary) initialState input (true :: markers) payload)) 1 :=
  { steps := 1
    evals_in_steps := step_unary_marker input markers payload
    steps_le_m := le_rfl }

/-- A zero-width field (`[false]`) is consumed and halted in one exact step. -/
def consumeZeroWidth (rest payload : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) initialState (false :: rest) [] payload)
      (some (cfg none initialState rest [] payload)) 1 :=
  { steps := 1
    evals_in_steps := step_delimiter_empty rest payload
    steps_le_m := le_rfl }

def consumeUnary (k : Nat) (rest markers payload : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) initialState (List.replicate k true ++ rest) markers payload)
      (some (cfg (some .unary) initialState rest
        (List.replicate k true ++ markers) payload))
      k := by
  have replicate_true_cons_append :
      ∀ (k : Nat) (markers : List Bool),
        List.replicate k true ++ true :: markers =
          List.replicate (k + 1) true ++ markers := by
    intro k markers
    induction k with
    | zero => rfl
    | succ k ih =>
        calc
          List.replicate (Nat.succ k) true ++ true :: markers
              = true :: (List.replicate k true ++ true :: markers) := rfl
          _ = true :: (List.replicate (k + 1) true ++ markers) := by rw [ih]
          _ = List.replicate (Nat.succ k + 1) true ++ markers := rfl
  revert markers
  induction k with
  | zero =>
      intro markers
      simpa using EvalsToInTime.refl machine.step
        (cfg (some .unary) initialState rest markers payload)
  | succ k ih =>
      intro markers
      change EvalsToInTime machine.step
        (cfg (some .unary) initialState
          (true :: (List.replicate k true ++ rest)) markers payload)
        (some (cfg (some .unary) initialState rest
          (List.replicate (k + 1) true ++ markers) payload))
        (k + 1)
      have h₁ := consumeUnaryMarker (List.replicate k true ++ rest) markers payload
      have h₂ := ih (true :: markers)
      have h := EvalsToInTime.trans machine.step 1 k
        (cfg (some .unary) initialState
          (true :: (List.replicate k true ++ rest)) markers payload)
        (cfg (some .unary) initialState
          (List.replicate k true ++ rest) (true :: markers) payload)
        (some (cfg (some .unary) initialState rest
          (List.replicate k true ++ true :: markers) payload))
        h₁ h₂
      simpa [replicate_true_cons_append] using h
def consumePayloadMore (previous bit : Bool) (input markerTail payload : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .payload) (some previous, false) (bit :: input)
        (true :: true :: markerTail) payload)
      (some (cfg (some .payload) (some bit, false) input
        (true :: markerTail) (bit :: payload))) 1 :=
  { steps := 1
    evals_in_steps := step_payload_more_after previous bit input markerTail payload
    steps_le_m := le_rfl }

def consumePayloadLast (previous bit : Bool) (input payload : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .payload) (some previous, false) (bit :: input) [true] payload)
      (some (cfg none initialState input [] (bit :: payload))) 1 :=
  { steps := 1
    evals_in_steps := step_payload_last previous bit input payload
    steps_le_m := le_rfl }

def consumePayload (bits rest payload : List Bool) (hbits : bits ≠ [])
    (previous : Bool) :
    EvalsToInTime machine.step
      (cfg (some .payload) (some previous, false) (bits ++ rest)
        (List.replicate bits.length true) payload)
      (some (cfg none initialState rest [] (bits.reverse ++ payload)))
      bits.length :=
  match bits with
  | [] => False.elim (hbits rfl)
  | [bit] => by
      simpa [List.reverse_cons] using
        consumePayloadLast previous bit rest payload
  | bit :: next :: tail => by
      have hstep : EvalsToInTime machine.step
          (cfg (some .payload) (some previous, false)
            ((bit :: next :: tail) ++ rest)
            (List.replicate (bit :: next :: tail).length true) payload)
          (some (cfg (some .payload) (some bit, false)
            ((next :: tail) ++ rest)
            (List.replicate (next :: tail).length true)
            (bit :: payload))) 1 := by
        simpa [List.replicate_succ] using
          consumePayloadMore previous bit ((next :: tail) ++ rest)
            (List.replicate tail.length true) payload
      simpa [List.reverse_cons, List.append_assoc] using
        (EvalsToInTime.trans machine.step 1 (next :: tail).length
          (cfg (some .payload) (some previous, false)
            ((bit :: next :: tail) ++ rest)
            (List.replicate (bit :: next :: tail).length true) payload)
          (cfg (some .payload) (some bit, false)
            ((next :: tail) ++ rest)
            (List.replicate (next :: tail).length true)
            (bit :: payload))
          (some (cfg none initialState rest []
            ((next :: tail).reverse ++ (bit :: payload))))
          hstep
          (consumePayload (next :: tail) rest (bit :: payload) (by simp) bit))


/-- A complete self-delimited field is consumed in exactly `2k+1` macro-steps.
The payload is left reversed on its work stack, which is the useful orientation
for subsequent equality tests. -/
def consumeField (bits rest payload : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) initialState
        (List.replicate bits.length true ++ false :: bits ++ rest) [] payload)
      (some (cfg none initialState rest [] (bits.reverse ++ payload)))
      (2 * bits.length + 1) := by
  cases bits with
  | nil =>
      simpa using consumeZeroWidth rest payload
  | cons bit tail =>
      let bits := bit :: tail
      have hUnary := consumeUnary bits.length (false :: bits ++ rest) [] payload
      have hUnary' : EvalsToInTime machine.step
          (cfg (some .unary) initialState
            (List.replicate bits.length true ++ false :: bits ++ rest) [] payload)
          (some (cfg (some .unary) initialState (false :: bits ++ rest)
            (List.replicate bits.length true) payload)) bits.length := by
        simpa [List.append_assoc] using hUnary
      have hDelimiter : EvalsToInTime machine.step
          (cfg (some .unary) initialState (false :: bits ++ rest)
            (List.replicate bits.length true) payload)
          (some (cfg (some .payload) (some false, false) (bits ++ rest)
            (List.replicate bits.length true) payload)) 1 := by
        simpa [bits, List.replicate_succ] using
          (show EvalsToInTime machine.step
            (cfg (some .unary) initialState (false :: bits ++ rest)
              (true :: List.replicate tail.length true) payload)
            (some (cfg (some .payload) (some false, false) (bits ++ rest)
              (true :: List.replicate tail.length true) payload)) 1 from
            { steps := 1
              evals_in_steps := step_delimiter_nonempty (bits ++ rest)
                (List.replicate tail.length true) payload
              steps_le_m := le_rfl })
      have hPayload := consumePayload bits rest payload (by simp [bits]) false
      have hUnaryDelimiter := EvalsToInTime.trans machine.step bits.length 1
        (cfg (some .unary) initialState
          (List.replicate bits.length true ++ false :: bits ++ rest) [] payload)
        (cfg (some .unary) initialState (false :: bits ++ rest)
          (List.replicate bits.length true) payload)
        (some (cfg (some .payload) (some false, false) (bits ++ rest)
          (List.replicate bits.length true) payload))
        hUnary' hDelimiter
      have hFinal := EvalsToInTime.trans machine.step (1 + bits.length) bits.length
        (cfg (some .unary) initialState
          (List.replicate bits.length true ++ false :: bits ++ rest) [] payload)
        (cfg (some .payload) (some false, false) (bits ++ rest)
          (List.replicate bits.length true) payload)
        (some (cfg none initialState rest [] (bits.reverse ++ payload)))
        hUnaryDelimiter hPayload
      convert hFinal using 1 <;> simp [bits] <;> omega

end FieldReader

end RV.Extensions.UniformTC0.Model.Timed
