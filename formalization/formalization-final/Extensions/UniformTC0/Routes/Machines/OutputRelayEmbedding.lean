module
public import Extensions.UniformTC0.Routes.Machines.OutputRelayRun
public import Extensions.UniformTC0.Routes.Machines.PositiveSimulation
@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
open Embedding
local instance (A : BoolMachine) : Fintype A.K := A.kFin
local instance (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance (A : BoolMachine) : Fintype A.σ := A.σFin

def withLeft {A B : BoolMachine} (s : State A B) (v : A.σ) := {s with left := v}
def withRight {A B : BoolMachine} (s : State A B) (v : B.σ) := {s with right := v}

def leftCfg (A B : BoolMachine) (c : A.Cfg) (frame : State A B)
    (w m o : List Bool) (rs : B.K → List Bool) : (machine A B).Cfg :=
  cfg A B (c.l.map leftLabel) (withLeft frame c.var) w m o c.stk rs

def leftFinishCfg (A B : BoolMachine) (c : A.Cfg) (frame : State A B)
    (w m o : List Bool) (rs : B.K → List Bool) : (machine A B).Cfg :=
  cfg A B (c.l.elim (some scan) (fun l => some (leftLabel l)))
    (withLeft frame c.var) w m o c.stk rs

def rightCfg (A B : BoolMachine) (c : B.Cfg) (frame : State A B)
    (w m o : List Bool) (ls : A.K → List Bool) : (machine A B).Cfg :=
  cfg A B (c.l.map rightLabel) (withRight frame c.var) w m o ls c.stk

def rightFinishCfg (A B : BoolMachine) (c : B.Cfg) (frame : State A B)
    (w m o : List Bool) (ls : A.K → List Bool) : (machine A B).Cfg :=
  cfg A B (c.l.map rightLabel)
    (c.l.elim (initialState A B) (fun _ => withRight frame c.var)) w m o ls c.stk

-- Statement-level simulation, including A halt -> relay scan.
theorem liftLeft_stepAux (A B : BoolMachine)
    (q : TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ) (v : A.σ)
    (ls : A.K → List Bool) (frame : State A B) (w m o : List Bool)
    (rs : B.K → List Bool) :
    TM2.stepAux (liftLeftStmt A B q) (withLeft frame v) (store A B w m o ls rs) =
      leftFinishCfg A B (TM2.stepAux q v ls) frame w m o rs := by
  induction q generalizing v ls with
  | push k f q ih => simp only [liftLeftStmt, TM2.stepAux, store_left, update_store_left]; simpa [withLeft] using ih v (Function.update ls k (f v :: ls k))
  | peek k f q ih => simpa [liftLeftStmt, TM2.stepAux, store_left, withLeft] using ih (f v (ls k).head?) ls
  | pop k f q ih => simp only [liftLeftStmt, TM2.stepAux, store_left, update_store_left]; simpa [withLeft] using ih (f v (ls k).head?) (Function.update ls k (ls k).tail)
  | load f q ih => simpa [liftLeftStmt, TM2.stepAux, withLeft] using ih (f v) ls
  | branch f q r ihq ihr =>
      cases h : f v with
      | false => simpa [liftLeftStmt, TM2.stepAux, withLeft, h] using ihr v ls
      | true => simpa [liftLeftStmt, TM2.stepAux, withLeft, h] using ihq v ls
  | goto f => rfl
  | halt => rfl

theorem liftRight_stepAux (A B : BoolMachine)
    (q : TM2.Stmt (fun _ : B.K => Bool) B.Λ B.σ) (v : B.σ)
    (rs : B.K → List Bool) (frame : State A B) (w m o : List Bool)
    (ls : A.K → List Bool) :
    TM2.stepAux (liftRightStmt A B q) (withRight frame v) (store A B w m o ls rs) =
      rightFinishCfg A B (TM2.stepAux q v rs) frame w m o ls := by
  induction q generalizing v rs with
  | push k f q ih => simp only [liftRightStmt, TM2.stepAux, store_right, update_store_right]; simpa [withRight] using ih v (Function.update rs k (f v :: rs k))
  | peek k f q ih => simpa [liftRightStmt, TM2.stepAux, store_right, withRight] using ih (f v (rs k).head?) rs
  | pop k f q ih => simp only [liftRightStmt, TM2.stepAux, store_right, update_store_right]; simpa [withRight] using ih (f v (rs k).head?) (Function.update rs k (rs k).tail)
  | load f q ih => simpa [liftRightStmt, TM2.stepAux, withRight] using ih (f v) rs
  | branch f q r ihq ihr =>
      cases h : f v with
      | false => simpa [liftRightStmt, TM2.stepAux, withRight, h] using ihr v rs
      | true => simpa [liftRightStmt, TM2.stepAux, withRight, h] using ihq v rs
  | goto f => rfl
  | halt => rfl

end RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
