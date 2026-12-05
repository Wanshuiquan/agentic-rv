module
public import Extensions.UniformTC0.Routes.Machines.OutputRelayEmbedding
@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
open Embedding

@[simp] theorem step_leftCfg (A B : BoolMachine) (l : A.Λ) (v : A.σ)
    (ls : A.K → List Bool) (frame : State A B) (w m o : List Bool)
    (rs : B.K → List Bool) :
    (machine A B).step (leftCfg A B ⟨some l,v,ls⟩ frame w m o rs) =
      some (leftFinishCfg A B (TM2.stepAux (A.m l) v ls) frame w m o rs) := by
  simp only [FinTM2.step, TM2.step, leftCfg, cfg, machine, leftLabel, Option.map_some]
  exact congrArg some (liftLeft_stepAux A B (A.m l) v ls frame w m o rs)

@[simp] theorem step_rightCfg (A B : BoolMachine) (l : B.Λ) (v : B.σ)
    (rs : B.K → List Bool) (frame : State A B) (w m o : List Bool)
    (ls : A.K → List Bool) :
    (machine A B).step (rightCfg A B ⟨some l,v,rs⟩ frame w m o ls) =
      some (rightFinishCfg A B (TM2.stepAux (B.m l) v rs) frame w m o ls) := by
  simp only [FinTM2.step, TM2.step, rightCfg, cfg, machine, rightLabel, Option.map_some]
  exact congrArg some (liftRight_stepAux A B (B.m l) v rs frame w m o ls)

def runLeft (A B : BoolMachine) (frame : State A B) (w m o : List Bool)
    (rs : B.K → List Bool) {a z : A.Cfg} {bound : Nat}
    (h : EvalsToInTime A.step a (some z) bound) (hpos : 0 < h.steps) :
    EvalsToInTime (machine A B).step (leftCfg A B a frame w m o rs)
      (some (leftFinishCfg A B z frame w m o rs)) bound := by
  apply positiveSimulationRun A.step (machine A B).step
    (fun c => leftCfg A B c frame w m o rs)
    (fun c => leftFinishCfg A B c frame w m o rs) _ _ h hpos
  · intro source target hs
    cases source with
    | mk label state stores =>
      cases label with
      | none => simp [BoolMachine.step] at hs
      | some l => simp only [BoolMachine.step, TM2.step] at hs; rw [← Option.some.inj hs]; exact step_leftCfg A B l state stores frame w m o rs
  · intro source target hs
    cases source with
    | mk label state stores =>
      cases label with
      | none => simp [BoolMachine.step] at hs
      | some l => rfl

def runRight (A B : BoolMachine) (frame : State A B) (w m o : List Bool)
    (ls : A.K → List Bool) {a z : B.Cfg} {bound : Nat}
    (h : EvalsToInTime B.step a (some z) bound) (hpos : 0 < h.steps) :
    EvalsToInTime (machine A B).step (rightCfg A B a frame w m o ls)
      (some (rightFinishCfg A B z frame w m o ls)) bound := by
  apply positiveSimulationRun B.step (machine A B).step
    (fun c => rightCfg A B c frame w m o ls)
    (fun c => rightFinishCfg A B c frame w m o ls) _ _ h hpos
  · intro source target hs
    cases source with
    | mk label state stores =>
      cases label with
      | none => simp [BoolMachine.step] at hs
      | some l => simp only [BoolMachine.step, TM2.step] at hs; rw [← Option.some.inj hs]; exact step_rightCfg A B l state stores frame w m o ls
  · intro source target hs
    cases source with
    | mk label state stores =>
      cases label with
      | none => simp [BoolMachine.step] at hs
      | some l => rfl

end RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
