module
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryMachine

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery

def headerStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one,flip,Option.bind_eq_bind,Option.bind_some] using h

def headerRejectEmpty (s : State) :
    EvalsToInTime machine.step (cfg (some .reject) s [] [] [])
      (some (haltList machine [false])) 1 := by
  apply headerStep
  simp [FinTM2.step,machine,program,cfg,store,TM2.step,TM2.stepAux,
    rememberInput,rememberMarker,bothEmpty,initialState,Function.update]
  congr 2
  funext k
  cases k <;> rfl

/-- Actual finite-state header update; the state stores only three tag bits. -/
def headerAdvance (s : State) (b : Bool) : State := addTag (rememberInput s (some b))

def headerState (a b c : Bool) : State :=
  headerAdvance (headerAdvance (headerAdvance initialState a) b) c

@[simp] theorem step_header_bit (p : Fin 3) (s : State) (b : Bool)
    (input : List Bool) :
    machine.step (cfg (some (.header p)) s (b::input) [] []) =
      some (cfg (some (if h : p.val < 2 then .header ⟨p.val+1,by omega⟩
        else afterHeader (headerAdvance s b))) (headerAdvance s b) input [] []) := by
  simp [FinTM2.step,machine,program,cfg,store,TM2.step,TM2.stepAux,
    headerAdvance,rememberInput,missing,Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_header_missing (p : Fin 3) (s : State) :
    machine.step (cfg (some (.header p)) s [] [] []) =
      some (cfg (some .reject) (rememberInput s none) [] [] []) := by
  simp [FinTM2.step,machine,program,cfg,store,TM2.step,TM2.stepAux,
    rememberInput,missing,Function.update]
  congr 2
  funext k
  cases k <;> rfl

/-- All eight three-bit tags are processed in exactly three transitions. -/
def headerRun (a b c : Bool) (rest : List Bool) :
    EvalsToInTime machine.step
      (cfg (some (.header 0)) initialState (a::b::c::rest) [] [])
      (some (cfg (some (afterHeader (headerState a b c)))
        (headerState a b c) rest [] [])) 3 := by
  have h0 := headerStep (step_header_bit 0 initialState a (b::c::rest))
  have h1 := headerStep (step_header_bit 1 (headerAdvance initialState a) b (c::rest))
  have h2 := headerStep (step_header_bit 2 (headerAdvance (headerAdvance initialState a) b) c rest)
  exact EvalsToInTime.trans machine.step 2 1 _ _ _
    (EvalsToInTime.trans machine.step 1 1 _ _ _ h0 h1) h2

@[simp] theorem headerState_tag (a b c : Bool) :
    (headerState a b c).tag.val = 4*a.toNat+2*b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp] theorem step_const_bit (s : State) (b : Bool) (input : List Bool) :
    machine.step (cfg (some .constBit) s (b::input) [] []) =
      some (cfg (some (.unary .two)) (rememberInput s (some b)) input [] []) := by
  simp [FinTM2.step,machine,program,cfg,store,TM2.step,TM2.stepAux,
    rememberInput,missing,Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_const_missing (s : State) :
    machine.step (cfg (some .constBit) s [] [] []) =
      some (cfg (some .reject) (rememberInput s none) [] [] []) := by
  simp [FinTM2.step,machine,program,cfg,store,TM2.step,TM2.stepAux,
    rememberInput,missing,Function.update]
  congr 2
  funext k
  cases k <;> rfl

def constBitRun (s : State) (b : Bool) (input : List Bool) :
    EvalsToInTime machine.step (cfg (some .constBit) s (b::input) [] [])
      (some (cfg (some (.unary .two)) (rememberInput s (some b)) input [] [])) 1 :=
  headerStep (step_const_bit s b input)

def headerMissingRun (p : Fin 3) (s : State) :
    EvalsToInTime machine.step (cfg (some (.header p)) s [] [] [])
      (some (haltList machine [false])) 2 :=
  EvalsToInTime.trans machine.step 1 1 _ _ _
    (headerStep (step_header_missing p s)) (headerRejectEmpty _)

def constMissingRun (s : State) :
    EvalsToInTime machine.step (cfg (some .constBit) s [] [] [])
      (some (haltList machine [false])) 2 :=
  EvalsToInTime.trans machine.step 1 1 _ _ _
    (headerStep (step_const_missing s)) (headerRejectEmpty _)

/-- An incomplete one-bit tag rejects with all work tapes cleaned. -/
def headerOneShortRun (a : Bool) :
    EvalsToInTime machine.step
      (cfg (some (.header 0)) initialState [a] [] [])
      (some (haltList machine [false])) 3 :=
  EvalsToInTime.trans machine.step 1 2 _ _ _
    (headerStep (step_header_bit 0 initialState a []))
    (headerMissingRun 1 (headerAdvance initialState a))

/-- An incomplete two-bit tag likewise rejects. -/
def headerTwoShortRun (a b : Bool) :
    EvalsToInTime machine.step
      (cfg (some (.header 0)) initialState [a,b] [] [])
      (some (haltList machine [false])) 4 :=
  EvalsToInTime.trans machine.step 1 3 _ _ _
    (headerStep (step_header_bit 0 initialState a [b]))
    (EvalsToInTime.trans machine.step 1 2 _ _ _
      (headerStep (step_header_bit 1 (headerAdvance initialState a) b []))
      (headerMissingRun 2 (headerAdvance (headerAdvance initialState a) b)))

end RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
