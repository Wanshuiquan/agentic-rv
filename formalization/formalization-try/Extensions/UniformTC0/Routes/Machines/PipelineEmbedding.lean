module

public import Extensions.UniformTC0.Routes.Machines.Pipeline
public import Extensions.UniformTC0.Routes.Machines.PositiveSimulation

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.Pipeline

open Embedding

local instance pipelineEmbeddingFinK (A : BoolMachine) : Fintype A.K := A.kFin
local instance pipelineEmbeddingFinLabel (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance pipelineEmbeddingFinState (A : BoolMachine) : Fintype A.σ := A.σFin

def withLeft {A B : BoolMachine} (s : State A B) (v : A.σ) : State A B :=
  { s with left := v }

def withRight {A B : BoolMachine} (s : State A B) (v : B.σ) : State A B :=
  { s with right := v }

/-- A live left-component configuration inside the pipeline frame. -/
def leftCfg (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (c : A.Cfg) (frame : State A B) (w m o : List Bool)
    (rs : B.K → List Bool) : (machine A B combine).Cfg :=
  cfg A B combine (c.l.map leftLabel) (withLeft frame c.var) w m o c.stk rs

/-- The left step target: a component halt has already selected `B.main`. -/
def leftFinishCfg (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (c : A.Cfg) (frame : State A B) (w m o : List Bool)
    (rs : B.K → List Bool) : (machine A B combine).Cfg :=
  cfg A B combine (c.l.elim (some (rightLabel B.main)) (fun l => some (leftLabel l)))
    (withLeft frame c.var) w m o c.stk rs

/-- A live right-component configuration inside the pipeline frame. -/
def rightCfg (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (c : B.Cfg) (frame : State A B) (w m o : List Bool)
    (ls : A.K → List Bool) : (machine A B combine).Cfg :=
  cfg A B combine (c.l.map rightLabel) (withRight frame c.var) w m o ls c.stk

/-- The right step target: a component halt has selected the output reader. -/
def rightFinishCfg (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (c : B.Cfg) (frame : State A B) (w m o : List Bool)
    (ls : A.K → List Bool) : (machine A B combine).Cfg :=
  cfg A B combine (c.l.elim (some readLeft) (fun l => some (rightLabel l)))
    (withRight frame c.var) w m o ls c.stk

/-- Statement-level simulation for the left program, including the halt
rewrite into the right program's entry label. -/
theorem liftLeft_stepAux (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (q : TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ)
    (v : A.σ) (ls : A.K → List Bool) (frame : State A B)
    (w m o : List Bool) (rs : B.K → List Bool) :
    TM2.stepAux (liftLeftStmt A B q) (withLeft frame v) (store A B w m o ls rs) =
      leftFinishCfg A B combine (TM2.stepAux q v ls) frame w m o rs := by
  induction q generalizing v ls with
  | push k f q ih =>
      simp only [liftLeftStmt, TM2.stepAux, store_left, update_store_left]
      simpa [withLeft] using ih v (Function.update ls k (f v :: ls k))
  | peek k f q ih =>
      simpa [liftLeftStmt, TM2.stepAux, withLeft] using ih (f v (ls k).head?) ls
  | pop k f q ih =>
      simp only [liftLeftStmt, TM2.stepAux, store_left, update_store_left]
      simpa [withLeft] using ih (f v (ls k).head?) (Function.update ls k (ls k).tail)
  | load f q ih => simpa [liftLeftStmt, TM2.stepAux, withLeft] using ih (f v) ls
  | branch f q r ihq ihr =>
      cases h : f v with
      | false => simpa [liftLeftStmt, TM2.stepAux, withLeft, h] using ihr v ls
      | true => simpa [liftLeftStmt, TM2.stepAux, withLeft, h] using ihq v ls
  | goto f => rfl
  | halt => rfl

/-- Statement-level simulation for the right program, including the halt
rewrite into the fixed output controller. -/
theorem liftRight_stepAux (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (q : TM2.Stmt (fun _ : B.K => Bool) B.Λ B.σ)
    (v : B.σ) (rs : B.K → List Bool) (frame : State A B)
    (w m o : List Bool) (ls : A.K → List Bool) :
    TM2.stepAux (liftRightStmt A B q) (withRight frame v) (store A B w m o ls rs) =
      rightFinishCfg A B combine (TM2.stepAux q v rs) frame w m o ls := by
  induction q generalizing v rs with
  | push k f q ih =>
      simp only [liftRightStmt, TM2.stepAux, store_right, update_store_right]
      simpa [withRight] using ih v (Function.update rs k (f v :: rs k))
  | peek k f q ih =>
      simpa [liftRightStmt, TM2.stepAux, withRight] using ih (f v (rs k).head?) rs
  | pop k f q ih =>
      simp only [liftRightStmt, TM2.stepAux, store_right, update_store_right]
      simpa [withRight] using ih (f v (rs k).head?) (Function.update rs k (rs k).tail)
  | load f q ih => simpa [liftRightStmt, TM2.stepAux, withRight] using ih (f v) rs
  | branch f q r ihq ihr =>
      cases h : f v with
      | false => simpa [liftRightStmt, TM2.stepAux, withRight, h] using ihr v rs
      | true => simpa [liftRightStmt, TM2.stepAux, withRight, h] using ihq v rs
  | goto f => rfl
  | halt => rfl

@[simp] theorem step_leftCfg (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (l : A.Λ) (v : A.σ) (ls : A.K → List Bool) (frame : State A B)
    (w m o : List Bool) (rs : B.K → List Bool) :
    (machine A B combine).step
      (leftCfg A B combine ⟨some l, v, ls⟩ frame w m o rs) =
    some (leftFinishCfg A B combine (TM2.stepAux (A.m l) v ls) frame w m o rs) := by
  simp only [FinTM2.step, TM2.step, leftCfg, cfg, machine, leftLabel, Option.map_some]
  exact congrArg some (liftLeft_stepAux A B combine (A.m l) v ls frame w m o rs)

@[simp] theorem step_rightCfg (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (l : B.Λ) (v : B.σ) (rs : B.K → List Bool) (frame : State A B)
    (w m o : List Bool) (ls : A.K → List Bool) :
    (machine A B combine).step
      (rightCfg A B combine ⟨some l, v, rs⟩ frame w m o ls) =
    some (rightFinishCfg A B combine (TM2.stepAux (B.m l) v rs) frame w m o ls) := by
  simp only [FinTM2.step, TM2.step, rightCfg, cfg, machine, rightLabel, Option.map_some]
  exact congrArg some (liftRight_stepAux A B combine (B.m l) v rs frame w m o ls)

end RV.Extensions.UniformTC0.Routes.Machines.Pipeline
