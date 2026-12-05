module

public import Extensions.UniformTC0.Routes.Machines.WordLinearWitness

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.WordIdentity
open Embedding

inductive Stack where | input | reverse | markers | output
deriving DecidableEq
instance : Fintype Stack := Fintype.ofList [.input,.reverse,.markers,.output]
  (by intro s; cases s <;> simp)
inductive Label where | scan | restore | done
deriving DecidableEq
instance : Fintype Label := Fintype.ofList [.scan,.restore,.done]
  (by intro s; cases s <;> simp)
abbrev State := Replay.State
abbrev initialState := Replay.initialState
abbrev remember := Replay.remember
abbrev rememberedBit := Replay.rememberedBit

def program : BoolMachine where
  K := Stack
  k₀ := .input
  k₁ := .output
  Λ := Label
  main := .scan
  σ := State
  initialState := initialState
  m
    | .scan => .pop .input remember <| .branch Replay.State.empty
        (.goto (fun _ => .restore))
        (.push .reverse rememberedBit <|
          .goto (fun _ => .scan))
    | .restore => .pop .reverse remember <| .branch Replay.State.empty
        (.load (fun _ => initialState) <| .goto (fun _ => .done))
        (.push .output rememberedBit <| .goto (fun _ => .restore))
    | .done => .halt

abbrev machine := program.finTM2

def cfg (label : Option Label) (state : State)
    (input reverse markers output : List Bool) : machine.Cfg where
  l := label
  var := state
  stk
    | .input => input
    | .reverse => reverse
    | .markers => markers
    | .output => output

def oneStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

@[simp] theorem step_scan_cons (s : State) (b : Bool) (i r m o : List Bool) :
    machine.step (cfg (some .scan) s (b :: i) r m o) = some (cfg (some .scan) (remember s (some b)) i (b :: r) m o) := by
  simp [FinTM2.step, machine, program, BoolMachine.finTM2, cfg, TM2.step,
    TM2.stepAux, remember, rememberedBit, Replay.remember,
    Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_scan_nil (s : State) (r m o : List Bool) :
    machine.step (cfg (some .scan) s [] r m o) = some (cfg (some .restore) (remember s none) [] r m o) := by
  simp [FinTM2.step, machine, program, BoolMachine.finTM2, cfg, TM2.step,
    TM2.stepAux, remember, rememberedBit, Replay.remember,
    Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_restore_cons (s : State) (b : Bool) (i r m o : List Bool) :
    machine.step (cfg (some .restore) s i (b :: r) m o) = some (cfg (some .restore) (remember s (some b)) i r m (b :: o)) := by
  simp [FinTM2.step, machine, program, BoolMachine.finTM2, cfg, TM2.step,
    TM2.stepAux, remember, rememberedBit, Replay.remember,
    Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_restore_nil (s : State) (i m o : List Bool) :
    machine.step (cfg (some .restore) s i [] m o) = some (cfg (some .done) initialState i [] m o) := by
  simp [FinTM2.step, machine, program, BoolMachine.finTM2, cfg, TM2.step,
    TM2.stepAux, remember, rememberedBit, Replay.remember,
    Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_done (s : State) (i r m o : List Bool) :
    machine.step (cfg (some .done) s i r m o) = some (cfg none s i r m o) := by
  simp [FinTM2.step, machine, program, BoolMachine.finTM2, cfg, TM2.step,
    TM2.stepAux, remember, rememberedBit, Replay.remember,
    Replay.rememberedBit, Function.update]
  congr 2

end RV.Extensions.UniformTC0.Routes.Machines.WordIdentity
