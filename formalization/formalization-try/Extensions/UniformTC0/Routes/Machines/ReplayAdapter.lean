module

public import Extensions.UniformTC0.Routes.Machines.Replay
public import Extensions.UniformTC0.Routes.Machines.Embedding

@[expose] public section

open Turing

namespace RV.Extensions.UniformTC0.Routes.Machines

/-- The full-word replay transducer exposed through the generic Boolean-machine
interface, so it can be embedded without replacing its operational semantics. -/
abbrev replayProgram : Embedding.BoolMachine where
  K := Replay.Stack
  k₀ := .input
  k₁ := .output
  Λ := Replay.Label
  main := .scan
  σ := Replay.State
  initialState := Replay.initialState
  m := Replay.machine.m

@[simp] theorem replayProgram_finTM2 : replayProgram.finTM2 = Replay.machine := rfl
@[simp] theorem replayProgram_step : replayProgram.step = Replay.machine.step := rfl

/-- The generic interface retains the exact `2 * length + 2` replay theorem. -/
def replayProgram_duplicateWord (word markers output : List Bool) :
    StateTransition.EvalsToInTime replayProgram.step
      (Replay.cfg (some .scan) Replay.initialState word [] [] markers output)
      (some (Replay.cfg (some .done)
        (Replay.remember (Replay.remember Replay.initialState none) none)
        word [] word markers output))
      (2 * word.length + 2) :=
  Replay.duplicateWord word markers output

end RV.Extensions.UniformTC0.Routes.Machines
