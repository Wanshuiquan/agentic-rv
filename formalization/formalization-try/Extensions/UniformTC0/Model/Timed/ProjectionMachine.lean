module

public import Extensions.UniformTC0.Model.Timed.ProjectionFamily

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed.ProjectionMachine

inductive Stack where | input | markers | output
deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.input, .markers, .output] (by intro s; cases s <;> simp)

inductive Label where | tag0 | tag1 | tag2 | constValue | unary | payload
deriving DecidableEq

instance : Fintype Label :=
  Fintype.ofList [.tag0, .tag1, .tag2, .constValue, .unary, .payload]
    (by intro l; cases l <;> simp)

inductive FieldPos where | first | second | third
deriving DecidableEq

instance : Fintype FieldPos :=
  Fintype.ofList [.first, .second, .third] (by intro p; cases p <;> simp)

structure TagBits where
  tag0 : Bool := false
  tag1 : Bool := false
  tag2 : Bool := false
  constValue : Bool := false
deriving DecidableEq, Fintype

structure ZeroBits where
  zeroN : Bool := false
  zeroGate : Bool := false
  zeroArg : Bool := false
  currentZero : Bool := true
deriving DecidableEq, Fintype

/-- Finite control for all seven projection-family query forms. -/
structure State where
  remembered : Option Bool := none
  tag : TagBits := {}
  pos : FieldPos := .first
  zeros : ZeroBits := {}
deriving DecidableEq, Fintype

namespace State

def tag0 (s : State) := s.tag.tag0
def tag1 (s : State) := s.tag.tag1
def tag2 (s : State) := s.tag.tag2
def constValue (s : State) := s.tag.constValue
def zeroN (s : State) := s.zeros.zeroN
def zeroGate (s : State) := s.zeros.zeroGate
def zeroArg (s : State) := s.zeros.zeroArg
def currentZero (s : State) := s.zeros.currentZero

end State

def initialState : State := {}

def remember (s : State) (bit : Option Bool) : State := { s with remembered := bit }
def rememberedTrue (s : State) : Bool := s.remembered.getD false

def setTag0 (s : State) (bit : Option Bool) : State :=
  { s with tag := { s.tag with tag0 := bit.getD false } }
def setTag1 (s : State) (bit : Option Bool) : State :=
  { s with tag := { s.tag with tag1 := bit.getD false } }
def setTag2 (s : State) (bit : Option Bool) : State :=
  { s with tag := { s.tag with tag2 := bit.getD false } }
def setConstValue (s : State) (bit : Option Bool) : State :=
  { s with tag := { s.tag with constValue := bit.getD false } }

def isConstTag (s : State) : Bool := !s.tag0 && s.tag1 && s.tag2

def hasThirdField (s : State) : Bool :=
  (!s.tag0 && s.tag1 && !s.tag2) ||
  (s.tag0 && !s.tag1 && s.tag2) ||
  (s.tag0 && s.tag1 && !s.tag2)

def markerEmpty (s : State) : Bool := s.remembered.isNone

def beginPayload (s : State) : State := { s with zeros := { s.zeros with currentZero := true } }

def readPayloadBit (s : State) (bit : Option Bool) : State :=
  { s with remembered := bit, zeros := { s.zeros with currentZero := s.currentZero && !bit.getD false } }

def recordCurrent (s : State) (zero : Bool) : State :=
  match s.pos with
  | .first => { s with zeros := { s.zeros with zeroN := zero, currentZero := true } }
  | .second => { s with zeros := { s.zeros with zeroGate := zero, currentZero := true } }
  | .third => { s with zeros := { s.zeros with zeroArg := zero, currentZero := true } }

def doneCurrent (s : State) : Bool :=
  match s.pos with
  | .first => false
  | .second => !hasThirdField s
  | .third => true

def advance (s : State) : State :=
  match s.pos with
  | .first => { s with pos := .second, remembered := none, zeros := { s.zeros with currentZero := true } }
  | .second => { s with pos := .third, remembered := none, zeros := { s.zeros with currentZero := true } }
  | .third => s

/-- Boolean answer after the final field has been recorded. -/
def answer (s : State) : Bool :=
  if !s.tag0 && !s.tag1 && !s.tag2 then s.zeroGate
  else if !s.tag0 && !s.tag1 && s.tag2 then s.zeroGate
  else if !s.tag0 && s.tag1 && !s.tag2 then
    !s.zeroN && s.zeroGate && s.zeroArg
  else if !s.tag0 && s.tag1 && s.tag2 then
    s.zeroN && s.zeroGate && !s.constValue
  else false

def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .tag0
  σ := State
  initialState := ProjectionMachine.initialState
  m
    | .tag0 => TM2.Stmt.pop .input setTag0 <| TM2.Stmt.goto (fun _ => .tag1)
    | .tag1 => TM2.Stmt.pop .input setTag1 <| TM2.Stmt.goto (fun _ => .tag2)
    | .tag2 => TM2.Stmt.pop .input setTag2 <|
        TM2.Stmt.branch isConstTag
          (TM2.Stmt.goto (fun _ => .constValue))
          (TM2.Stmt.goto (fun _ => .unary))
    | .constValue => TM2.Stmt.pop .input setConstValue <|
        TM2.Stmt.goto (fun _ => .unary)
    | .unary => TM2.Stmt.pop .input remember <|
        TM2.Stmt.branch rememberedTrue
          (TM2.Stmt.push .markers (fun _ => true) <|
            TM2.Stmt.goto (fun _ => .unary))
          (TM2.Stmt.peek .markers remember <|
            TM2.Stmt.branch markerEmpty
              (TM2.Stmt.load (fun s => recordCurrent s true) <|
                TM2.Stmt.branch doneCurrent
                  (TM2.Stmt.push .output answer <|
                    TM2.Stmt.load (fun _ => initialState) TM2.Stmt.halt)
                  (TM2.Stmt.load advance <| TM2.Stmt.goto (fun _ => .unary)))
              (TM2.Stmt.load beginPayload <| TM2.Stmt.goto (fun _ => .payload)))
    | .payload => TM2.Stmt.pop .markers (fun s _ => s) <|
        TM2.Stmt.pop .input readPayloadBit <|
          TM2.Stmt.peek .markers remember <|
            TM2.Stmt.branch markerEmpty
              (TM2.Stmt.load (fun s => recordCurrent s s.currentZero) <|
                TM2.Stmt.branch doneCurrent
                  (TM2.Stmt.push .output answer <|
                    TM2.Stmt.load (fun _ => initialState) TM2.Stmt.halt)
                  (TM2.Stmt.load advance <| TM2.Stmt.goto (fun _ => .unary)))
              (TM2.Stmt.goto (fun _ => .payload))

def alphabetEquiv (stack : Stack) : machine.Γ stack ≃ Bool where
  toFun bit := bit
  invFun bit := bit
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem alphabetEquiv_invFun (stack : Stack) (bit : Bool) :
    (alphabetEquiv stack).invFun bit = bit := rfl
@[simp] theorem alphabetEquiv_symm_apply (stack : Stack) (bit : Bool) :
    (alphabetEquiv stack).symm bit = bit := rfl
def inputEquiv : machine.Γ machine.k₀ ≃ Bool := alphabetEquiv .input
def outputEquiv : machine.Γ machine.k₁ ≃ Bool := alphabetEquiv .output
@[simp] theorem inputEquiv_symm (bit : Bool) : inputEquiv.symm bit = bit := rfl
@[simp] theorem outputEquiv_symm (bit : Bool) : outputEquiv.symm bit = bit := rfl
@[simp] theorem inputEquiv_invFun (bit : Bool) : inputEquiv.invFun bit = bit := rfl
@[simp] theorem outputEquiv_invFun (bit : Bool) : outputEquiv.invFun bit = bit := rfl
@[simp] theorem map_inputInvFun (bits : List Bool) :
    List.map inputEquiv.invFun bits = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [List.map, inputEquiv_invFun, ih]; rfl
@[simp] theorem map_outputInvFun (bits : List Bool) :
    List.map outputEquiv.invFun bits = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [List.map, outputEquiv_invFun, ih]; rfl

@[simp] theorem map_inputEquiv (bits : List Bool) :
    List.map inputEquiv.symm bits = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [List.map]; rw [ih]; rfl

@[simp] theorem map_outputEquiv (bits : List Bool) :
    List.map outputEquiv.symm bits = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [List.map]; rw [ih]; rfl

@[simp] theorem map_inputAlphabet (bits : List Bool) :
    List.map (alphabetEquiv .input).symm bits = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp only [List.map]
      rw [ih]
      rfl

@[simp] theorem map_outputAlphabet (bits : List Bool) :
    List.map (alphabetEquiv .output).symm bits = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp only [List.map]
      rw [ih]
      rfl

def cfg (label : Option Label) (state : State)
    (input markers output : List Bool) : machine.Cfg where
  l := label
  var := state
  stk
    | .input => input
    | .markers => markers
    | .output => output

/-- Each fixed tag bit costs exactly one TM2 macro-step. -/
@[simp] theorem step_tag0 (s : State) (bit : Bool) (rest markers output : List Bool) :
    machine.step (cfg (some .tag0) s (bit :: rest) markers output) =
      some (cfg (some .tag1) (setTag0 s (some bit)) rest markers output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, setTag0, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_tag1 (s : State) (bit : Bool) (rest markers output : List Bool) :
    machine.step (cfg (some .tag1) s (bit :: rest) markers output) =
      some (cfg (some .tag2) (setTag1 s (some bit)) rest markers output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, setTag1, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_tag2 (s : State) (bit : Bool)
    (rest markers output : List Bool) :
    machine.step (cfg (some .tag2) s (bit :: rest) markers output) =
      let next := setTag2 s (some bit)
      some (cfg (some (if isConstTag next then .constValue else .unary))
        next rest markers output) := by
  cases h : isConstTag (setTag2 s (some bit)) <;>
    simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, h, Function.update]
  all_goals congr 2; funext k; cases k <;> rfl

@[simp] theorem step_constValue (s : State) (bit : Bool)
    (rest markers output : List Bool) :
    machine.step (cfg (some .constValue) s (bit :: rest) markers output) =
      some (cfg (some .unary) (setConstValue s (some bit)) rest markers output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, setConstValue,
    Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_unary_marker (s : State) (rest markers output : List Bool) :
    machine.step (cfg (some .unary) s (true :: rest) markers output) =
      some (cfg (some .unary) (remember s (some true)) rest
        (true :: markers) output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    rememberedTrue, Function.update]
  congr 2
  funext k
  cases k <;> rfl



def afterMarkers (s : State) : Nat → State
  | 0 => s
  | k + 1 => afterMarkers (remember s (some true)) k

@[simp] theorem afterMarkers_eq (s : State) (k : Nat) :
    afterMarkers s k = if k = 0 then s else remember s (some true) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      simp [afterMarkers, ih, remember]

lemma replicate_true_push (k : Nat) (markers : List Bool) :
    List.replicate k true ++ true :: markers =
      true :: (List.replicate k true ++ markers) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using congrArg (List.cons true) ih

/-- Exact unary-prefix scan for the integrated query machine. -/
def consumeMarkers (s : State) (k : Nat) (rest markers output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) s (List.replicate k true ++ rest) markers output)
      (some (cfg (some .unary) (afterMarkers s k) rest
        (List.replicate k true ++ markers) output)) k := by
  revert s markers
  induction k with
  | zero =>
      intro s markers
      simpa [afterMarkers] using EvalsToInTime.refl machine.step
        (cfg (some .unary) s rest markers output)
  | succ k ih =>
      intro s markers
      have hStep : EvalsToInTime machine.step
          (cfg (some .unary) s
            (true :: (List.replicate k true ++ rest)) markers output)
          (some (cfg (some .unary) (remember s (some true))
            (List.replicate k true ++ rest) (true :: markers) output)) 1 :=
        { steps := 1
          evals_in_steps := step_unary_marker s
            (List.replicate k true ++ rest) markers output
          steps_le_m := le_rfl }
      have hRest := ih (remember s (some true)) (true :: markers)
      have h := EvalsToInTime.trans machine.step 1 k
        (cfg (some .unary) s
          (true :: (List.replicate k true ++ rest)) markers output)
        (cfg (some .unary) (remember s (some true))
          (List.replicate k true ++ rest) (true :: markers) output)
        (some (cfg (some .unary)
          (afterMarkers (remember s (some true)) k) rest
          (List.replicate k true ++ true :: markers) output)) hStep hRest
      rw [replicate_true_push k markers] at h
      simpa [afterMarkers, List.replicate_succ] using h

@[simp] theorem step_delimiter_nonempty (s : State)
    (rest markerTail output : List Bool) :
    machine.step (cfg (some .unary) s (false :: rest)
      (true :: markerTail) output) =
      some (cfg (some .payload)
        (beginPayload (remember (remember s (some false)) (some true)))
        rest (true :: markerTail) output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    rememberedTrue, markerEmpty, beginPayload, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_delimiter_next (s : State) (rest output : List Bool)
    (hdone : doneCurrent (recordCurrent ({ s with remembered := none } : State) true) = false) :
    machine.step (cfg (some .unary) s (false :: rest) [] output) =
      some (cfg (some .unary)
        (advance (recordCurrent ({ s with remembered := none } : State) true))
        rest [] output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    rememberedTrue, markerEmpty, hdone, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_delimiter_done (s : State) (rest output : List Bool)
    (hdone : doneCurrent (recordCurrent ({ s with remembered := none } : State) true) = true) :
    machine.step (cfg (some .unary) s (false :: rest) [] output) =
      some (cfg none initialState rest []
        (answer (recordCurrent ({ s with remembered := none } : State) true) :: output)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    rememberedTrue, markerEmpty, hdone, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_payload_more (s : State) (bit : Bool)
    (rest markerTail output : List Bool) :
    machine.step (cfg (some .payload) s (bit :: rest)
      (true :: true :: markerTail) output) =
      some (cfg (some .payload)
        (remember (readPayloadBit s (some bit)) (some true))
        rest (true :: markerTail) output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    readPayloadBit, markerEmpty, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_payload_last_next (s : State) (bit : Bool)
    (rest output : List Bool)
    (hdone : doneCurrent
      (recordCurrent ({ readPayloadBit s (some bit) with remembered := none } : State)
        (readPayloadBit s (some bit)).currentZero) = false) :
    machine.step (cfg (some .payload) s (bit :: rest) [true] output) =
      some (cfg (some .unary)
        (advance (recordCurrent ({ readPayloadBit s (some bit) with remembered := none } : State)
          (readPayloadBit s (some bit)).currentZero)) rest [] output) := by
  have hdone' : doneCurrent
      (recordCurrent
        { tag := s.tag, pos := s.pos,
          zeros := { s.zeros with currentZero := s.zeros.currentZero && !bit } }
        (s.zeros.currentZero && !bit)) = false := by
    simpa [readPayloadBit, State.currentZero] using hdone
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    readPayloadBit, State.currentZero, markerEmpty, hdone', Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_payload_last_done (s : State) (bit : Bool)
    (rest output : List Bool)
    (hdone : doneCurrent
      (recordCurrent ({ readPayloadBit s (some bit) with remembered := none } : State)
        (readPayloadBit s (some bit)).currentZero) = true) :
    machine.step (cfg (some .payload) s (bit :: rest) [true] output) =
      some (cfg none initialState rest []
        (answer (recordCurrent ({ readPayloadBit s (some bit) with remembered := none } : State)
          (readPayloadBit s (some bit)).currentZero) :: output)) := by
  have hdone' : doneCurrent
      (recordCurrent
        { tag := s.tag, pos := s.pos,
          zeros := { s.zeros with currentZero := s.zeros.currentZero && !bit } }
        (s.zeros.currentZero && !bit)) = true := by
    simpa [readPayloadBit, State.currentZero] using hdone
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    readPayloadBit, State.currentZero, markerEmpty, hdone', Function.update]
  congr 2
  funext k
  cases k <;> rfl



def accumulateZero (zero : Bool) : List Bool → Bool
  | [] => zero
  | bit :: bits => accumulateZero (zero && !bit) bits

theorem accumulateZero_eq_and_decide (z : Bool) (bits : List Bool) :
    accumulateZero z bits = (z && decide (∀ bit ∈ bits, bit = false)) := by
  induction bits generalizing z with
  | nil => simp [accumulateZero]
  | cons bit bits ih =>
      cases bit with
      | false => simpa [accumulateZero, List.forall_mem_cons] using ih z
      | true => simpa [accumulateZero, List.forall_mem_cons] using ih false

def fieldZero (bits : List Bool) : Bool := accumulateZero true bits

def fieldCompleted (s : State) (bits : List Bool) : State :=
  recordCurrent { s with remembered := none } (fieldZero bits)

def zeroAfter (s : State) : List Bool → Bool
  | [] => s.currentZero
  | bit :: bits => zeroAfter (readPayloadBit s (some bit)) bits


theorem zeroAfter_eq_accumulateZero (s : State) (bits : List Bool) :
    zeroAfter s bits = accumulateZero s.currentZero bits := by
  induction bits generalizing s with
  | nil => rfl
  | cons bit bits ih =>
      simpa [zeroAfter, accumulateZero, readPayloadBit, State.currentZero] using
        ih (readPayloadBit s (some bit))

def completedAfter (s : State) (bits : List Bool) : State :=
  let zero := zeroAfter s bits
  recordCurrent
    { s with remembered := none, zeros := { s.zeros with currentZero := zero } } zero

def finishCfg (completed : State) (rest output : List Bool) : machine.Cfg :=
  if doneCurrent completed then
    cfg none initialState rest [] (answer completed :: output)
  else
    cfg (some .unary) (advance completed) rest [] output

@[simp] theorem step_payload_last (s : State) (bit : Bool)
    (rest output : List Bool) :
    machine.step (cfg (some .payload) s (bit :: rest) [true] output) =
      some (finishCfg (completedAfter s [bit]) rest output) := by
  by_cases h : doneCurrent (completedAfter s [bit]) = true
  · rw [step_payload_last_done s bit rest output]
    · simp only [finishCfg, h, if_true]
      simp [completedAfter, zeroAfter, readPayloadBit, State.currentZero]
    · simpa [completedAfter, zeroAfter, readPayloadBit, State.currentZero] using h
  · have hf : doneCurrent (completedAfter s [bit]) = false := by
      cases hv : doneCurrent (completedAfter s [bit]) <;> simp_all
    rw [step_payload_last_next s bit rest output]
    · simp only [finishCfg, hf, Bool.false_eq_true, if_false]
      simp [completedAfter, zeroAfter, readPayloadBit, State.currentZero]
    · simpa [completedAfter, zeroAfter, readPayloadBit, State.currentZero] using hf

/-- Exact payload phase, including the final branch that either advances to the
next field or emits the answer and halts. -/
def consumePayload (s : State) (bits rest output : List Bool) (hbits : bits ≠ []) :
    EvalsToInTime machine.step
      (cfg (some .payload) s (bits ++ rest)
        (List.replicate bits.length true) output)
      (some (finishCfg (completedAfter s bits) rest output)) bits.length :=
  match bits with
  | [] => False.elim (hbits rfl)
  | [bit] => by
      have hs := step_payload_last s bit rest output
      exact { steps := 1, evals_in_steps := hs, steps_le_m := le_rfl }
  | bit :: next :: tail => by
      let s' := remember (readPayloadBit s (some bit)) (some true)
      have hStep : EvalsToInTime machine.step
          (cfg (some .payload) s ((bit :: next :: tail) ++ rest)
            (List.replicate (bit :: next :: tail).length true) output)
          (some (cfg (some .payload) s' ((next :: tail) ++ rest)
            (List.replicate (next :: tail).length true) output)) 1 := by
        simpa [s', List.replicate_succ] using
          (show EvalsToInTime machine.step
            (cfg (some .payload) s (bit :: ((next :: tail) ++ rest))
              (true :: true :: List.replicate tail.length true) output)
            (some (cfg (some .payload) s' ((next :: tail) ++ rest)
              (true :: List.replicate tail.length true) output)) 1 from
            let hs := step_payload_more s bit ((next :: tail) ++ rest)
              (List.replicate tail.length true) output
            { steps := 1, evals_in_steps := hs, steps_le_m := le_rfl })
      have hRest := consumePayload s' (next :: tail) rest output (by simp)
      have h := EvalsToInTime.trans machine.step 1 (next :: tail).length
        (cfg (some .payload) s ((bit :: next :: tail) ++ rest)
          (List.replicate (bit :: next :: tail).length true) output)
        (cfg (some .payload) s' ((next :: tail) ++ rest)
          (List.replicate (next :: tail).length true) output)
        (some (finishCfg (completedAfter s' (next :: tail)) rest output))
        hStep hRest
      simpa [s', completedAfter, zeroAfter, readPayloadBit, remember,
        State.currentZero] using h


def payloadStart (s : State) (width : Nat) : State :=
  beginPayload (remember (remember (afterMarkers s width) (some false)) (some true))

@[simp] theorem completedAfter_payloadStart (s : State) (bit : Bool)
    (bits : List Bool) :
    completedAfter (payloadStart s (bit :: bits).length) (bit :: bits) =
      fieldCompleted s (bit :: bits) := by
  cases s.pos <;>
    simp [completedAfter, payloadStart, fieldCompleted, fieldZero, recordCurrent,
      zeroAfter_eq_accumulateZero, afterMarkers_eq, beginPayload, remember,
      State.currentZero]

@[simp] theorem step_delimiter (s : State) (rest output : List Bool) :
    machine.step (cfg (some .unary) s (false :: rest) [] output) =
      some (finishCfg (fieldCompleted s []) rest output) := by
  by_cases h : doneCurrent (fieldCompleted s []) = true
  · rw [step_delimiter_done s rest output]
    · simp only [finishCfg, h, ite_true]
      simp [fieldCompleted, fieldZero, accumulateZero]
    · simpa [fieldCompleted, fieldZero, accumulateZero] using h
  · have hf : doneCurrent (fieldCompleted s []) = false := by
      cases hv : doneCurrent (fieldCompleted s []) <;> simp_all
    rw [step_delimiter_next s rest output]
    · simp only [finishCfg, hf, Bool.false_eq_true, ite_false]
      simp [fieldCompleted, fieldZero, accumulateZero]
    · simpa [fieldCompleted, fieldZero, accumulateZero] using hf

/-- One complete self-delimited field in the integrated projection parser. -/
def consumeField (s : State) (bits rest output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .unary) s
        (List.replicate bits.length true ++ false :: bits ++ rest) [] output)
      (some (finishCfg (fieldCompleted s bits) rest output))
      (2 * bits.length + 1) := by
  cases bits with
  | nil =>
      have hs := step_delimiter s rest output
      exact { steps := 1, evals_in_steps := hs, steps_le_m := by simp }
  | cons bit bits =>
      let word := bit :: bits
      have hMarkers := consumeMarkers s word.length (false :: word ++ rest) [] output
      have hDelimiter : EvalsToInTime machine.step
          (cfg (some .unary) (afterMarkers s word.length)
            (false :: word ++ rest) (List.replicate word.length true) output)
          (some (cfg (some .payload) (payloadStart s word.length)
            (word ++ rest) (List.replicate word.length true) output)) 1 := by
        have hs := step_delimiter_nonempty (afterMarkers s word.length)
          (word ++ rest) (List.replicate bits.length true) output
        have he : EvalsToInTime machine.step
            (cfg (some .unary) (afterMarkers s word.length)
              (false :: word ++ rest) (true :: List.replicate bits.length true) output)
            (some (cfg (some .payload)
              (beginPayload (remember
                (remember (afterMarkers s word.length) (some false)) (some true)))
              (word ++ rest) (true :: List.replicate bits.length true) output)) 1 :=
          { steps := 1, evals_in_steps := hs, steps_le_m := le_rfl }
        simpa [word, payloadStart, List.replicate_succ] using he
      have hPayload := consumePayload (payloadStart s word.length)
        word rest output (by simp [word])
      have hFirst := EvalsToInTime.trans machine.step word.length 1
        (cfg (some .unary) s
          (List.replicate word.length true ++ false :: word ++ rest) [] output)
        (cfg (some .unary) (afterMarkers s word.length)
          (false :: word ++ rest) (List.replicate word.length true) output)
        (some (cfg (some .payload) (payloadStart s word.length)
          (word ++ rest) (List.replicate word.length true) output))
        (by simpa [List.append_assoc] using hMarkers) hDelimiter
      have h := EvalsToInTime.trans machine.step (1 + word.length) word.length
        (cfg (some .unary) s
          (List.replicate word.length true ++ false :: word ++ rest) [] output)
        (cfg (some .payload) (payloadStart s word.length)
          (word ++ rest) (List.replicate word.length true) output)
        (some (finishCfg
          (completedAfter (payloadStart s word.length) word) rest output))
        hFirst hPayload
      rw [completedAfter_payloadStart] at h
      convert h using 1 <;> simp [word] <;> omega


theorem encodePosNum_contains_true (n : PosNum) :
    true ∈ Computability.encodePosNum n := by
  induction n with
  | one => simp [Computability.encodePosNum]
  | bit0 n ih => simp [Computability.encodePosNum, ih]
  | bit1 n ih => simp [Computability.encodePosNum]

theorem encodeNat_all_false_iff (n : Nat) :
    (∀ bit ∈ Computability.encodeNat n, bit = false) ↔ n = 0 := by
  constructor
  · intro hall
    by_contra hn
    have hnonempty : Computability.encodeNat n ≠ [] := by
      intro h
      apply hn
      rw [← Computability.decode_encodeNat n, h]
      rfl
    unfold Computability.encodeNat at hall hnonempty
    cases hnum : (n : Num) with
    | zero => simp [hnum, Computability.encodeNum] at hnonempty
    | pos p =>
        have ht := encodePosNum_contains_true p
        have hf := hall true (by simpa [hnum, Computability.encodeNum] using ht)
        simp at hf
  · rintro rfl
    simp [Computability.encodeNat, Computability.encodeNum]

@[simp] theorem fieldZero_encodeNat (n : Nat) :
    fieldZero (Computability.encodeNat n) = decide (n = 0) := by
  simp only [fieldZero, accumulateZero_eq_and_decide, Bool.true_and]
  exact Bool.decide_congr (encodeNat_all_false_iff n)


def taggedState (b0 b1 b2 : Bool) : State :=
  setTag2 (setTag1 (setTag0 initialState (some b0)) (some b1)) (some b2)

def oneStep {source target : machine.Cfg} (h : machine.step source = some target) :
    EvalsToInTime machine.step source (some target) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

def consumeTag (b0 b1 b2 : Bool) (rest : List Bool)
    (hconst : isConstTag (taggedState b0 b1 b2) = false) :
    EvalsToInTime machine.step
      (cfg (some .tag0) initialState (b0 :: b1 :: b2 :: rest) [] [])
      (some (cfg (some .unary) (taggedState b0 b1 b2) rest [] [])) 3 := by
  let s0 := setTag0 initialState (some b0)
  let s1 := setTag1 s0 (some b1)
  have h0 := oneStep (step_tag0 initialState b0 (b1 :: b2 :: rest) [] [])
  have h1 := oneStep (step_tag1 s0 b1 (b2 :: rest) [] [])
  have h2 : EvalsToInTime machine.step
      (cfg (some .tag2) s1 (b2 :: rest) [] [])
      (some (cfg (some .unary) (taggedState b0 b1 b2) rest [] [])) 1 := by
    have hs := step_tag2 s1 b2 rest [] []
    have hc : isConstTag (setTag2 s1 (some b2)) = false := by
      simpa [taggedState, s0, s1] using hconst
    simpa [taggedState, s0, s1, hc] using oneStep hs
  exact EvalsToInTime.trans machine.step 2 1 _ _ _
    (EvalsToInTime.trans machine.step 1 1 _ _ _ h0 h1) h2

def consumeConstTag (value : Bool) (rest : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .tag0) initialState (false :: true :: true :: value :: rest) [] [])
      (some (cfg (some .unary)
        (setConstValue (taggedState false true true) (some value)) rest [] [])) 4 := by
  let s0 := setTag0 initialState (some false)
  let s1 := setTag1 s0 (some true)
  let s2 := taggedState false true true
  have h0 := oneStep (step_tag0 initialState false (true :: true :: value :: rest) [] [])
  have h1 := oneStep (step_tag1 s0 true (true :: value :: rest) [] [])
  have h2 : EvalsToInTime machine.step
      (cfg (some .tag2) s1 (true :: value :: rest) [] [])
      (some (cfg (some .constValue) s2 (value :: rest) [] [])) 1 := by
    simpa [s0, s1, s2, taggedState, isConstTag, State.tag0, State.tag1,
      State.tag2, setTag0, setTag1, setTag2, initialState] using
      oneStep (step_tag2 s1 true (value :: rest) [] [])
  have h3 := oneStep (step_constValue s2 value rest [] [])
  exact EvalsToInTime.trans machine.step 3 1 _ _ _
    (EvalsToInTime.trans machine.step 2 1 _ _ _
      (EvalsToInTime.trans machine.step 1 1 _ _ _ h0 h1) h2) h3


def fieldBits (n : Nat) := Computability.encodeNat n

def completed1 (s : State) (n : Nat) := fieldCompleted s (fieldBits n)
def completed2 (s : State) (n gate : Nat) :=
  fieldCompleted (advance (completed1 s n)) (fieldBits gate)
def completed3 (s : State) (n gate arg : Nat) :=
  fieldCompleted (advance (completed2 s n gate)) (fieldBits arg)

def consumeTwoFields (s : State) (n gate : Nat)
    (hfirst : doneCurrent (completed1 s n) = false)
    (hsecond : doneCurrent (completed2 s n gate) = true) :
    EvalsToInTime machine.step
      (cfg (some .unary) s
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate) [] [])
      (some (cfg none initialState [] [] [answer (completed2 s n gate)]))
      ((2 * (fieldBits n).length + 1) +
        (2 * (fieldBits gate).length + 1)) := by
  have hn := consumeField s (fieldBits n) (LocalQuery.encodeField gate) []
  have hfirst' : doneCurrent (fieldCompleted s (fieldBits n)) = false := by
    simpa [completed1] using hfirst
  simp only [finishCfg, hfirst', Bool.false_eq_true, ite_false] at hn
  have hn' : EvalsToInTime machine.step
      (cfg (some .unary) s
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate) [] [])
      (some (cfg (some .unary) (advance (completed1 s n))
        (LocalQuery.encodeField gate) [] []))
      (2 * (fieldBits n).length + 1) := by
    simpa [LocalQuery.encodeField, fieldBits, completed1, finishCfg, hfirst,
      List.append_assoc] using hn
  have hg := consumeField (advance (completed1 s n)) (fieldBits gate) [] []
  have hsecond' : doneCurrent
      (fieldCompleted (advance (completed1 s n)) (fieldBits gate)) = true := by
    simpa [completed2] using hsecond
  simp only [finishCfg, hsecond', ite_true] at hg
  have hg' : EvalsToInTime machine.step
      (cfg (some .unary) (advance (completed1 s n))
        (LocalQuery.encodeField gate) [] [])
      (some (cfg none initialState [] [] [answer (completed2 s n gate)]))
      (2 * (fieldBits gate).length + 1) := by
    simpa [LocalQuery.encodeField, fieldBits, completed2, finishCfg, hsecond] using hg
  have h := EvalsToInTime.trans machine.step
    (2 * (fieldBits n).length + 1) (2 * (fieldBits gate).length + 1)
    _ _ _ hn' hg'
  simpa [Nat.add_comm] using h

def consumeThreeFields (s : State) (n gate arg : Nat)
    (hfirst : doneCurrent (completed1 s n) = false)
    (hsecond : doneCurrent (completed2 s n gate) = false)
    (hthird : doneCurrent (completed3 s n gate arg) = true) :
    EvalsToInTime machine.step
      (cfg (some .unary) s
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate ++
          LocalQuery.encodeField arg) [] [])
      (some (cfg none initialState [] [] [answer (completed3 s n gate arg)]))
      ((2 * (fieldBits n).length + 1) +
        (2 * (fieldBits gate).length + 1) +
        (2 * (fieldBits arg).length + 1)) := by
  have hn := consumeField s (fieldBits n)
    (LocalQuery.encodeField gate ++ LocalQuery.encodeField arg) []
  have hfirst' : doneCurrent (fieldCompleted s (fieldBits n)) = false := by
    simpa [completed1] using hfirst
  simp only [finishCfg, hfirst', Bool.false_eq_true, ite_false] at hn
  have hn' : EvalsToInTime machine.step
      (cfg (some .unary) s
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate ++
          LocalQuery.encodeField arg) [] [])
      (some (cfg (some .unary) (advance (completed1 s n))
        (LocalQuery.encodeField gate ++ LocalQuery.encodeField arg) [] []))
      (2 * (fieldBits n).length + 1) := by
    simpa [LocalQuery.encodeField, fieldBits, completed1, finishCfg, hfirst,
      List.append_assoc] using hn
  have hg := consumeField (advance (completed1 s n)) (fieldBits gate)
    (LocalQuery.encodeField arg) []
  have hsecond' : doneCurrent
      (fieldCompleted (advance (completed1 s n)) (fieldBits gate)) = false := by
    simpa [completed2] using hsecond
  simp only [finishCfg, hsecond', Bool.false_eq_true, ite_false] at hg
  have hg' : EvalsToInTime machine.step
      (cfg (some .unary) (advance (completed1 s n))
        (LocalQuery.encodeField gate ++ LocalQuery.encodeField arg) [] [])
      (some (cfg (some .unary) (advance (completed2 s n gate))
        (LocalQuery.encodeField arg) [] []))
      (2 * (fieldBits gate).length + 1) := by
    simpa [LocalQuery.encodeField, fieldBits, completed2, finishCfg, hsecond,
      List.append_assoc] using hg
  have ha := consumeField (advance (completed2 s n gate)) (fieldBits arg) [] []
  have hthird' : doneCurrent
      (fieldCompleted (advance (completed2 s n gate)) (fieldBits arg)) = true := by
    simpa [completed3] using hthird
  simp only [finishCfg, hthird', ite_true] at ha
  have ha' : EvalsToInTime machine.step
      (cfg (some .unary) (advance (completed2 s n gate))
        (LocalQuery.encodeField arg) [] [])
      (some (cfg none initialState [] [] [answer (completed3 s n gate arg)]))
      (2 * (fieldBits arg).length + 1) := by
    simpa [LocalQuery.encodeField, fieldBits, completed3, finishCfg, hthird] using ha
  have hng := EvalsToInTime.trans machine.step
    (2 * (fieldBits n).length + 1) (2 * (fieldBits gate).length + 1)
    _ _ _ hn' hg'
  have h := EvalsToInTime.trans machine.step
    ((2 * (fieldBits gate).length + 1) + (2 * (fieldBits n).length + 1))
    (2 * (fieldBits arg).length + 1) _ _ _ hng ha'
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h


def runGateExists (n gate : Nat) :
    EvalsToInTime machine.step
      (cfg (some .tag0) initialState
        (LocalQuery.encode (.gateExists n gate)) [] [])
      (some (cfg none initialState [] []
        [projectionLocalAnswer (.gateExists n gate)]))
      (LocalQuery.encode (.gateExists n gate)).length := by
  let s := taggedState false false false
  have ht := consumeTag false false false
    (LocalQuery.encodeField n ++ LocalQuery.encodeField gate) (by decide)
  have hf := consumeTwoFields s n gate (by rfl) (by rfl)
  have h := EvalsToInTime.trans machine.step 3
    ((2 * (fieldBits n).length + 1) + (2 * (fieldBits gate).length + 1))
    _ _ _ ht hf
  convert h using 1 <;> simp [LocalQuery.encode, LocalQuery.encodeField_length, projectionLocalAnswer,
    fieldBits, completed2, completed1, s, taggedState, fieldCompleted, advance,
    recordCurrent, initialState, setTag0, setTag1, setTag2, answer, State.tag0, State.tag1, State.tag2, State.zeroGate,
    State.zeroN, State.zeroArg, hasThirdField, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] <;> omega


def runQuery (query : LocalQuery) :
    EvalsToInTime machine.step
      (cfg (some .tag0) initialState query.encode [] [])
      (some (cfg none initialState [] [] [projectionLocalAnswer query]))
      query.encode.length := by
  cases query with
  | gateExists n gate => exact runGateExists n gate
  | isOutput n gate =>
      let s := taggedState false false true
      have ht := consumeTag false false true
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate) (by decide)
      have hf := consumeTwoFields s n gate (by rfl) (by rfl)
      have h := EvalsToInTime.trans machine.step 3
        ((2 * (fieldBits n).length + 1) + (2 * (fieldBits gate).length + 1))
        _ _ _ ht hf
      convert h using 1 <;> simp [LocalQuery.encode, LocalQuery.encodeField_length,
        projectionLocalAnswer, fieldBits, completed2, completed1, s, taggedState,
        fieldCompleted, advance, recordCurrent, initialState, setTag0, setTag1,
        setTag2, answer, State.tag0, State.tag1, State.tag2, State.zeroGate,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] <;> omega
  | isInput n gate arg =>
      let s := taggedState false true false
      have ht := consumeTag false true false
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate ++
          LocalQuery.encodeField arg) (by decide)
      have hf := consumeThreeFields s n gate arg (by rfl) (by rfl) (by rfl)
      have h := EvalsToInTime.trans machine.step 3
        ((2 * (fieldBits n).length + 1) + (2 * (fieldBits gate).length + 1) +
          (2 * (fieldBits arg).length + 1)) _ _ _ ht hf
      have hans : answer (completed3 s n gate arg) =
          projectionLocalAnswer (.isInput n gate arg) := by
        by_cases hn : n = 0 <;> by_cases hg : gate = 0 <;>
          by_cases ha : arg = 0 <;>
          simp [projectionLocalAnswer, fieldBits, completed3, completed2, completed1,
            s, taggedState, fieldCompleted, advance, recordCurrent, initialState,
            setTag0, setTag1, setTag2, answer, State.tag0, State.tag1, State.tag2,
            State.zeroN, State.zeroGate, State.zeroArg, hn, hg, ha] <;> omega
      rw [hans] at h
      convert h using 1 <;> simp [LocalQuery.encode, LocalQuery.encodeField_length,
        projectionLocalAnswer, fieldBits, completed3, completed2, completed1, s,
        taggedState, fieldCompleted, advance, recordCurrent, initialState, setTag0,
        setTag1, setTag2, answer, State.tag0, State.tag1, State.tag2, State.zeroN,
        State.zeroGate, State.zeroArg, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] <;> omega
  | isConst n gate value =>
      let s := setConstValue (taggedState false true true) (some value)
      have ht := consumeConstTag value
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate)
      have hf := consumeTwoFields s n gate (by rfl) (by rfl)
      have h := EvalsToInTime.trans machine.step 4
        ((2 * (fieldBits n).length + 1) + (2 * (fieldBits gate).length + 1))
        _ _ _ ht hf
      have hans : answer (completed2 s n gate) =
          projectionLocalAnswer (.isConst n gate value) := by
        by_cases hn : n = 0 <;> by_cases hg : gate = 0 <;> cases value <;>
          simp [projectionLocalAnswer, fieldBits, completed2, completed1, s,
            taggedState, fieldCompleted, advance, recordCurrent, initialState,
            setTag0, setTag1, setTag2, setConstValue, answer, State.tag0,
            State.tag1, State.tag2, State.constValue, State.zeroN, State.zeroGate,
            hn, hg]
      rw [hans] at h
      convert h using 1 <;> simp [LocalQuery.encode, LocalQuery.encodeField_length,
        projectionLocalAnswer, fieldBits, completed2, completed1, s, taggedState,
        fieldCompleted, advance, recordCurrent, initialState, setTag0, setTag1,
        setTag2, setConstValue, answer, State.tag0, State.tag1, State.tag2,
        State.constValue, State.zeroN, State.zeroGate, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] <;> omega
  | isNeg n gate =>
      let s := taggedState true false false
      have ht := consumeTag true false false
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate) (by decide)
      have hf := consumeTwoFields s n gate (by rfl) (by rfl)
      have h := EvalsToInTime.trans machine.step 3
        ((2 * (fieldBits n).length + 1) + (2 * (fieldBits gate).length + 1))
        _ _ _ ht hf
      convert h using 1 <;> simp [LocalQuery.encode, LocalQuery.encodeField_length,
        projectionLocalAnswer, fieldBits, completed2, completed1, s, taggedState,
        fieldCompleted, advance, recordCurrent, initialState, setTag0, setTag1,
        setTag2, answer, State.tag0, State.tag1, State.tag2, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] <;> omega
  | isThreshold n gate arg =>
      let s := taggedState true false true
      have ht := consumeTag true false true
        (LocalQuery.encodeField n ++ LocalQuery.encodeField gate ++
          LocalQuery.encodeField arg) (by decide)
      have hf := consumeThreeFields s n gate arg (by rfl) (by rfl) (by rfl)
      have h := EvalsToInTime.trans machine.step 3
        ((2 * (fieldBits n).length + 1) + (2 * (fieldBits gate).length + 1) +
          (2 * (fieldBits arg).length + 1)) _ _ _ ht hf
      convert h using 1 <;> simp [LocalQuery.encode, LocalQuery.encodeField_length,
        projectionLocalAnswer, fieldBits, completed3, completed2, completed1, s,
        taggedState, fieldCompleted, advance, recordCurrent, initialState, setTag0,
        setTag1, setTag2, answer, State.tag0, State.tag1, State.tag2,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] <;> omega
  | edge n parent child =>
      let s := taggedState true true false
      have ht := consumeTag true true false
        (LocalQuery.encodeField n ++ LocalQuery.encodeField parent ++
          LocalQuery.encodeField child) (by decide)
      have hf := consumeThreeFields s n parent child (by rfl) (by rfl) (by rfl)
      have h := EvalsToInTime.trans machine.step 3
        ((2 * (fieldBits n).length + 1) + (2 * (fieldBits parent).length + 1) +
          (2 * (fieldBits child).length + 1)) _ _ _ ht hf
      convert h using 1 <;> simp [LocalQuery.encode, LocalQuery.encodeField_length,
        projectionLocalAnswer, fieldBits, completed3, completed2, completed1, s,
        taggedState, fieldCompleted, advance, recordCurrent, initialState, setTag0,
        setTag1, setTag2, answer, State.tag0, State.tag1, State.tag2,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] <;> omega


@[simp] theorem initList_eq (word : List Bool) :
    initList machine word = cfg (some .tag0) initialState word [] [] := by
  unfold initList cfg
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem haltList_eq (word : List Bool) :
    haltList machine word = cfg none initialState [] [] word := by
  unfold haltList cfg
  congr 2
  funext k
  cases k <;> rfl

/-- The concrete parser computes every projection-family local answer in
exactly the encoded query length. -/
def computableInTime :
    TM2ComputableInTime LocalQuery.encode Computability.encodeBool
      projectionLocalAnswer where
  tm := machine
  inputAlphabet := inputEquiv
  outputAlphabet := outputEquiv
  time length := length
  outputsFun query := by
    simp only [TM2OutputsInTime, Computability.encodeBool, map_inputInvFun, map_outputInvFun, inputEquiv_invFun, outputEquiv_invFun, Option.map_some]
    rw [initList_eq]
    change EvalsToInTime machine.step
      (cfg (some .tag0) initialState query.encode [] [])
      (some (haltList machine [projectionLocalAnswer query])) query.encode.length
    have houtcfg : haltList machine [projectionLocalAnswer query] =
        cfg none initialState [] [] [projectionLocalAnswer query] :=
      haltList_eq [projectionLocalAnswer query]
    rw [houtcfg]
    exact runQuery query


/-- Actual finite-machine binary direct-connection uniformity of the
projection family. -/
theorem projectionFamily_uniform :
    IsBinaryDirectConnectionUniform projectionFamily := by
  unfold IsBinaryDirectConnectionUniform ComputableInLinearQueryTime
  let witness : TM2ComputableInTime LocalQuery.encode Computability.encodeBool
      (localAnswer projectionFamily) :=
    { computableInTime with
      outputsFun := by
        intro query
        simpa [localAnswer_projectionFamily] using computableInTime.outputsFun query }
  refine ⟨witness, 1, by decide, ?_⟩
  intro length
  change length ≤ 1 * (length + 1)
  omega


def projectionLanguage (word : List Bool) : Prop :=
  ∃ h : 0 < word.length, word.get ⟨0, h⟩ = true

theorem projectionFamily_accepts (n : Nat) (input : Fin n → Bool) :
    (projectionFamily n).Accepts input ↔
      ∃ h : 0 < n, input ⟨0, h⟩ = true := by
  by_cases hn : 0 < n
  · constructor
    · rintro ⟨valuation, heval, hout⟩
      have heq := heval (projectionFamily n).output
      simp [IndexedCircuit.GateEquation, projectionFamily, hn] at heq
      exact ⟨hn, by simpa [projectionFamily] using heq ▸ hout⟩
    · rintro ⟨h, hinput⟩
      refine ⟨fun _ => input ⟨0, hn⟩, ?_, ?_⟩
      · intro gate
        have hgate : gate = (⟨0, by simp [projectionFamily]⟩ :
            Fin (projectionFamily n).gateCount) := by
          apply Fin.ext
          have hlt := gate.isLt
          simp [projectionFamily] at hlt
          omega
        subst gate
        simp [IndexedCircuit.GateEquation, projectionFamily, hn]
      · simpa [projectionFamily] using hinput
  · have hn0 : n = 0 := by omega
    subst n
    constructor
    · rintro ⟨valuation, heval, hout⟩
      have heq := heval (projectionFamily 0).output
      simp [IndexedCircuit.GateEquation, projectionFamily] at heq
      simp [projectionFamily, heq] at hout
    · rintro ⟨h, _⟩
      omega

theorem projectionLanguage_ofFn (n : Nat) (input : Fin n → Bool) :
    projectionLanguage (List.ofFn input) ↔
      ∃ h : 0 < n, input ⟨0, h⟩ = true := by
  constructor
  · rintro ⟨h, hvalue⟩
    have hn : 0 < n := by simpa using h
    refine ⟨hn, ?_⟩
    simpa [projectionLanguage, List.get_ofFn, Fin.ext_iff] using hvalue
  · rintro ⟨h, hvalue⟩
    refine ⟨by simpa using h, ?_⟩
    simpa [List.get_ofFn, Fin.ext_iff] using hvalue

/-- A fully closed nontrivial instance of timed binary direct-connection
uniform TC0: the language of nonempty words whose first bit is true. -/
theorem projectionLanguage_inBinaryDirectConnectionUniformTC0 :
    InBinaryDirectConnectionUniformTC0 projectionLanguage := by
  refine ⟨projectionFamily, projectionFamily_uniform, 0, 0, 1, by decide,
    projectionFamily_wellFormed, projectionFamily_depthZero, ?_, ?_⟩
  · intro n
    simp [projectionFamily]
  · intro n input
    rw [projectionFamily_accepts, projectionLanguage_ofFn]

end RV.Extensions.UniformTC0.Model.Timed.ProjectionMachine
