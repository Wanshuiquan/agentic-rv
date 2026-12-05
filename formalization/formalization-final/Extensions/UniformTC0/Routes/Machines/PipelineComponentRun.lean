module

public import Extensions.UniformTC0.Routes.Machines.PipelineEmbedding
public import Extensions.UniformTC0.Routes.Machines.PositiveSimulation

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.Pipeline

open Embedding

/-- A positive bounded run of the left component embeds into the pipeline with
exactly the same witness length and time bound.  A terminal component step is
translated to the right component's entry label. -/
def runLeft (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (frame : State A B) (w m o : List Bool) (rs : B.K → List Bool)
    {a z : A.Cfg} {bound : Nat}
    (h : EvalsToInTime A.step a (some z) bound) (hpos : 0 < h.steps) :
    EvalsToInTime (machine A B combine).step
      (leftCfg A B combine a frame w m o rs)
      (some (leftFinishCfg A B combine z frame w m o rs)) bound := by
  apply positiveSimulationRun A.step (machine A B combine).step
    (fun c => leftCfg A B combine c frame w m o rs)
    (fun c => leftFinishCfg A B combine c frame w m o rs) _ _ h hpos
  · intro source target hstep
    cases source with
    | mk label state store =>
      cases label with
      | none =>
          simp [BoolMachine.step] at hstep
      | some label =>
          simp only [BoolMachine.step, TM2.step] at hstep
          rw [← Option.some.inj hstep]
          exact step_leftCfg A B combine label state store frame w m o rs
  · intro source target hstep
    cases source with
    | mk label state store =>
      cases label with
      | none =>
          simp [BoolMachine.step] at hstep
      | some label =>
          rfl

/-- Symmetric positive bounded embedding of the right component.  A terminal
component step is translated to the pipeline output reader. -/
def runRight (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (frame : State A B) (w m o : List Bool) (ls : A.K → List Bool)
    {a z : B.Cfg} {bound : Nat}
    (h : EvalsToInTime B.step a (some z) bound) (hpos : 0 < h.steps) :
    EvalsToInTime (machine A B combine).step
      (rightCfg A B combine a frame w m o ls)
      (some (rightFinishCfg A B combine z frame w m o ls)) bound := by
  apply positiveSimulationRun B.step (machine A B combine).step
    (fun c => rightCfg A B combine c frame w m o ls)
    (fun c => rightFinishCfg A B combine c frame w m o ls) _ _ h hpos
  · intro source target hstep
    cases source with
    | mk label state store =>
      cases label with
      | none =>
          simp [BoolMachine.step] at hstep
      | some label =>
          simp only [BoolMachine.step, TM2.step] at hstep
          rw [← Option.some.inj hstep]
          exact step_rightCfg A B combine label state store frame w m o ls
  · intro source target hstep
    cases source with
    | mk label state store =>
      cases label with
      | none =>
          simp [BoolMachine.step] at hstep
      | some label =>
          rfl

end RV.Extensions.UniformTC0.Routes.Machines.Pipeline
