module

public import Extensions.UniformTC0.Model.BinaryDirectConnection

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.Replay

inductive Stack where | input | reverse | replay | markers | output
deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.input, .reverse, .replay, .markers, .output] (by intro s; cases s <;> simp)

inductive Label where | scan | restore | done
deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.scan, .restore, .done]
  (by intro l; cases l <;> simp)

structure State where
  remembered : Option Bool := none
  empty : Bool := false
deriving DecidableEq, Fintype

def initialState : State := {}
def remember (s : State) (symbol : Option Bool) : State :=
  { s with remembered := symbol, empty := symbol.isNone }
def rememberedBit (s : State) : Bool := s.remembered.getD false

def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .scan
  σ := State
  initialState := initialState
  m
    | .scan =>
        TM2.Stmt.pop .input remember <|
          TM2.Stmt.branch State.empty
            (TM2.Stmt.goto (fun _ => .restore))
            (TM2.Stmt.push .reverse rememberedBit <|
              TM2.Stmt.goto (fun _ => .scan))
    | .restore =>
        TM2.Stmt.pop .reverse remember <|
          TM2.Stmt.branch State.empty
            (TM2.Stmt.goto (fun _ => .done))
            (TM2.Stmt.push .input rememberedBit <|
              TM2.Stmt.push .replay rememberedBit <|
                TM2.Stmt.goto (fun _ => .restore))
    | .done => TM2.Stmt.halt

def cfg (label : Option Label) (state : State)
    (input reverse replay markers output : List Bool) : machine.Cfg where
  l := label
  var := state
  stk
    | .input => input
    | .reverse => reverse
    | .replay => replay
    | .markers => markers
    | .output => output

@[simp] theorem step_scan_cons (state : State) (bit : Bool)
    (input reverse replay markers output : List Bool) :
    machine.step (cfg (some .scan) state (bit :: input) reverse replay markers output) =
      some (cfg (some .scan) (remember state (some bit)) input
        (bit :: reverse) replay markers output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_scan_nil (state : State)
    (reverse replay markers output : List Bool) :
    machine.step (cfg (some .scan) state [] reverse replay markers output) =
      some (cfg (some .restore) (remember state none) [] reverse replay markers output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_restore_cons (state : State) (bit : Bool)
    (reverse input replay markers output : List Bool) :
    machine.step (cfg (some .restore) state input (bit :: reverse) replay markers output) =
      some (cfg (some .restore) (remember state (some bit))
        (bit :: input) reverse (bit :: replay) markers output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_restore_nil (state : State)
    (input replay markers output : List Bool) :
    machine.step (cfg (some .restore) state input [] replay markers output) =
      some (cfg (some .done) (remember state none) input [] replay markers output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, remember,
    Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Scan the source word into a reverse-order work stack. -/
def scanWord (state : State) (word reverse replay markers output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) state word reverse replay markers output)
      (some (cfg (some .restore) (remember state none) []
        (word.reverse ++ reverse) replay markers output))
      (word.length + 1) := by
  induction word generalizing state reverse with
  | nil =>
      exact
        { steps := 1
          evals_in_steps := step_scan_nil state reverse replay markers output
          steps_le_m := by simp }
  | cons bit word ih =>
      have hstep : EvalsToInTime machine.step
          (cfg (some .scan) state (bit :: word) reverse replay markers output)
          (some (cfg (some .scan) (remember state (some bit)) word
            (bit :: reverse) replay markers output)) 1 :=
        { steps := 1
          evals_in_steps := step_scan_cons state bit word reverse replay markers output
          steps_le_m := le_rfl }
      have hrest := ih (remember state (some bit)) (bit :: reverse)
      have h := EvalsToInTime.trans machine.step 1 (word.length + 1) _ _ _ hstep hrest
      convert h using 1 <;> simp [remember, List.reverse_cons, List.append_assoc]

/-- Restore a reverse-order stack simultaneously into the source and replay
stacks, preserving pre-existing tails on both. -/
def restoreWord (state : State) (reverse input replay markers output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .restore) state input reverse replay markers output)
      (some (cfg (some .done) (remember state none)
        (reverse.reverse ++ input) [] (reverse.reverse ++ replay) markers output))
      (reverse.length + 1) := by
  induction reverse generalizing state input replay with
  | nil =>
      exact
        { steps := 1
          evals_in_steps := step_restore_nil state input replay markers output
          steps_le_m := by simp }
  | cons bit reverse ih =>
      have hstep : EvalsToInTime machine.step
          (cfg (some .restore) state input (bit :: reverse) replay markers output)
          (some (cfg (some .restore) (remember state (some bit))
            (bit :: input) reverse (bit :: replay) markers output)) 1 :=
        { steps := 1,
          evals_in_steps := step_restore_cons state bit reverse input replay markers output,
          steps_le_m := le_rfl }
      have hrest := ih (remember state (some bit)) (bit :: input) (bit :: replay)
      have h := EvalsToInTime.trans machine.step 1 (reverse.length + 1) _ _ _ hstep hrest
      convert h using 1 <;> simp [remember, List.reverse_cons, List.append_assoc]

/-- Duplicate the complete input word in original reading order, restoring the
source stack and preserving markers and output.  This is the reusable replay
invariant required before sequential local-query simulations. -/
def duplicateWord (word markers output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) initialState word [] [] markers output)
      (some (cfg (some .done) (remember (remember initialState none) none)
        word [] word markers output))
      (2 * word.length + 2) := by
  have hs := scanWord initialState word [] [] markers output
  have hr := restoreWord (remember initialState none) word.reverse [] [] markers output
  have hs' : EvalsToInTime machine.step
      (cfg (some .scan) initialState word [] [] markers output)
      (some (cfg (some .restore) (remember initialState none) [] word.reverse [] markers output))
      (word.length + 1) := by simpa using hs
  have hr' : EvalsToInTime machine.step
      (cfg (some .restore) (remember initialState none) [] word.reverse [] markers output)
      (some (cfg (some .done) (remember (remember initialState none) none)
        word [] word markers output)) (word.length + 1) := by
    simpa using hr
  have h := EvalsToInTime.trans machine.step (word.length + 1) (word.length + 1)
    _ _ _ hs' hr'
  exact { h with steps_le_m := by have := h.steps_le_m; omega }

end RV.Extensions.UniformTC0.Routes.Machines.Replay
