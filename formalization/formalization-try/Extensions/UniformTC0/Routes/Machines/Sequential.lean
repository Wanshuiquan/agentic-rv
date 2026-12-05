module

public import Extensions.UniformTC0.Routes.Machines.Embedding

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.Embedding

local instance (A : BoolMachine) : Fintype A.K := A.kFin
local instance (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance (A : BoolMachine) : Fintype A.σ := A.σFin

/-- A left statement whose halt instruction transfers control to the right
machine rather than terminating the combined machine. -/
def liftLeftThenStmt (A B : BoolMachine) :
    TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ →
      TM2.Stmt (fun _ : Sum A.K B.K => Bool) (Sum A.Λ B.Λ) (A.σ × B.σ)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftLeftThenStmt A B q)
  | .peek k f q =>
      .peek (.inl k) (fun s x => (f s.1 x, s.2)) (liftLeftThenStmt A B q)
  | .pop k f q =>
      .pop (.inl k) (fun s x => (f s.1 x, s.2)) (liftLeftThenStmt A B q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftLeftThenStmt A B q)
  | .branch f q r =>
      .branch (fun s => f s.1) (liftLeftThenStmt A B q) (liftLeftThenStmt A B r)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr B.main)

/-- The target of an embedded left statement. A source halt is represented by
starting the right machine, with its state and stacks preserved. -/
def handoffCfg (A B : BoolMachine) (c : A.Cfg) (rightState : B.σ)
    (right : B.K → List Bool) : (sumMachine A B).Cfg where
  l := c.l.elim (some (.inr B.main)) (fun l => some (.inl l))
  var := (c.var, rightState)
  stk := combineStacks c.stk right

theorem liftLeftThen_stepAux (A B : BoolMachine)
    (q : TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ)
    (v : A.σ) (left : A.K → List Bool) (rightState : B.σ)
    (right : B.K → List Bool) :
    TM2.stepAux (liftLeftThenStmt A B q) (v, rightState) (combineStacks left right) =
      handoffCfg A B (TM2.stepAux q v left) rightState right := by
  induction q generalizing v left with
  | push k f q ih =>
      simp only [liftLeftThenStmt, TM2.stepAux, combineStacks]
      rw [update_left A B left right k (f v :: left k), ih]
  | peek k f q ih =>
      simpa [liftLeftThenStmt, TM2.stepAux, combineStacks] using ih (f v (left k).head?) left
  | pop k f q ih =>
      simp only [liftLeftThenStmt, TM2.stepAux, combineStacks]
      rw [update_left A B left right k (left k).tail, ih]
  | load f q ih => simpa [liftLeftThenStmt, TM2.stepAux] using ih (f v) left
  | branch f q r ihq ihr =>
      cases h : f v <;> simp [liftLeftThenStmt, TM2.stepAux, h, ihq, ihr]
  | goto f => rfl
  | halt => rfl

/-- Sequential control skeleton. The caller preloads the right input stack;
execution starts in `A`, and the rewritten halt starts `B`. -/
abbrev thenMachine (A B : BoolMachine) : BoolMachine where
  K := Sum A.K B.K
  k₀ := .inl A.k₀
  k₁ := .inr B.k₁
  Λ := Sum A.Λ B.Λ
  main := .inl A.main
  σ := A.σ × B.σ
  initialState := (A.initialState, B.initialState)
  m
    | .inl l => liftLeftThenStmt A B (A.m l)
    | .inr l => liftRightStmt A B (B.m l)

@[simp] theorem step_leftThenCfg (A B : BoolMachine) (l : A.Λ) (state : A.σ)
    (left : A.K → List Bool) (rightState : B.σ) (right : B.K → List Bool) :
    (thenMachine A B).step
      (leftCfg A B ⟨some l, state, left⟩ rightState right) =
      some (handoffCfg A B (TM2.stepAux (A.m l) state left) rightState right) := by
  simp [BoolMachine.step, thenMachine, leftCfg, liftLeftThen_stepAux]

/-- Once the left halt has transferred control, one right step is exactly a
right-machine step and leaves all left stacks fixed. -/
@[simp] theorem step_rightThenCfg (A B : BoolMachine) (state : A.σ)
    (left : A.K → List Bool) (c : B.Cfg) :
    (thenMachine A B).step (rightCfg A B c state left) =
      (B.step c).map (fun c' => rightCfg A B c' state left) := by
  cases c with
  | mk label rightState right =>
      cases label with
      | none => rfl
      | some l =>
          simp only [BoolMachine.step, thenMachine, rightCfg, TM2.step, Option.map_some]
          exact congrArg some (liftRight_stepAux A B (B.m l) rightState right state left)

end RV.Extensions.UniformTC0.Routes.Machines.Embedding
