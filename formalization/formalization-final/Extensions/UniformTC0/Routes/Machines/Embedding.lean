module

public import Extensions.UniformTC0.Model.BinaryDirectConnection

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.Embedding

/-- A finite multi-stack program whose every stack carries bits.  Local-query
machines in this development have precisely this alphabet. -/
structure BoolMachine where
  K : Type
  [kDecidableEq : DecidableEq K]
  [kFin : Fintype K]
  (k₀ k₁ : K)
  Λ : Type
  main : Λ
  [ΛFin : Fintype Λ]
  σ : Type
  initialState : σ
  [σFin : Fintype σ]
  m : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ

namespace BoolMachine

instance (A : BoolMachine) : DecidableEq A.K := A.kDecidableEq
local instance (A : BoolMachine) : Fintype A.K := A.kFin
local instance (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance (A : BoolMachine) : Fintype A.σ := A.σFin

abbrev Cfg (A : BoolMachine) := TM2.Cfg (fun _ : A.K => Bool) A.Λ A.σ

def step (A : BoolMachine) : A.Cfg → Option A.Cfg := TM2.step A.m

/-- Forget that all stack alphabets were definitionally the same. -/
abbrev finTM2 (A : BoolMachine) : FinTM2 where
  K := A.K
  k₀ := A.k₀
  k₁ := A.k₁
  Γ _ := Bool
  Λ := A.Λ
  main := A.main
  σ := A.σ
  initialState := A.initialState
  m := A.m

end BoolMachine

/-- Embed a left statement into a product state and disjoint stack collection. -/
def liftLeftStmt (A B : BoolMachine) :
    TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ →
      TM2.Stmt (fun _ : Sum A.K B.K => Bool) (Sum A.Λ B.Λ) (A.σ × B.σ)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftLeftStmt A B q)
  | .peek k f q => .peek (.inl k) (fun s x => (f s.1 x, s.2)) (liftLeftStmt A B q)
  | .pop k f q => .pop (.inl k) (fun s x => (f s.1 x, s.2)) (liftLeftStmt A B q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftLeftStmt A B q)
  | .branch f q₁ q₂ =>
      .branch (fun s => f s.1) (liftLeftStmt A B q₁) (liftLeftStmt A B q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .halt

/-- Embed a right statement symmetrically. -/
def liftRightStmt (A B : BoolMachine) :
    TM2.Stmt (fun _ : B.K => Bool) B.Λ B.σ →
      TM2.Stmt (fun _ : Sum A.K B.K => Bool) (Sum A.Λ B.Λ) (A.σ × B.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (liftRightStmt A B q)
  | .peek k f q => .peek (.inr k) (fun s x => (s.1, f s.2 x)) (liftRightStmt A B q)
  | .pop k f q => .pop (.inr k) (fun s x => (s.1, f s.2 x)) (liftRightStmt A B q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftRightStmt A B q)
  | .branch f q₁ q₂ =>
      .branch (fun s => f s.2) (liftRightStmt A B q₁) (liftRightStmt A B q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .halt

local instance (A : BoolMachine) : Fintype A.K := A.kFin
local instance (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance (A : BoolMachine) : Fintype A.σ := A.σFin

/-- Both programs embedded in one finite machine. Its entry point runs `A`;
the right labels are available to a sequential controller. -/
abbrev sumMachine (A B : BoolMachine) : BoolMachine where
  K := Sum A.K B.K
  k₀ := .inl A.k₀
  k₁ := .inl A.k₁
  Λ := Sum A.Λ B.Λ
  main := .inl A.main
  σ := A.σ × B.σ
  initialState := (A.initialState, B.initialState)
  m
    | .inl l => liftLeftStmt A B (A.m l)
    | .inr l => liftRightStmt A B (B.m l)

def combineStacks {A B : BoolMachine} (left : A.K → List Bool)
    (right : B.K → List Bool) : Sum A.K B.K → List Bool
  | .inl k => left k
  | .inr k => right k

def leftCfg (A B : BoolMachine) (c : A.Cfg) (rightState : B.σ)
    (rightStacks : B.K → List Bool) : (sumMachine A B).Cfg where
  l := c.l.map Sum.inl
  var := (c.var, rightState)
  stk := combineStacks c.stk rightStacks

def rightCfg (A B : BoolMachine) (c : B.Cfg) (leftState : A.σ)
    (leftStacks : A.K → List Bool) : (sumMachine A B).Cfg where
  l := c.l.map Sum.inr
  var := (leftState, c.var)
  stk := combineStacks leftStacks c.stk

theorem update_left (A B : BoolMachine) (left : A.K → List Bool)
    (right : B.K → List Bool) (k : A.K) (value : List Bool) :
    Function.update (combineStacks left right) (Sum.inl k) value =
      combineStacks (Function.update left k value) right := by
  funext stack
  cases stack with
  | inl j => simp [combineStacks, Function.update]
  | inr j => simp [combineStacks, Function.update]

theorem update_right (A B : BoolMachine) (left : A.K → List Bool)
    (right : B.K → List Bool) (k : B.K) (value : List Bool) :
    Function.update (combineStacks left right) (Sum.inr k) value =
      combineStacks left (Function.update right k value) := by
  funext stack
  cases stack with
  | inl j => simp [combineStacks, Function.update]
  | inr j => simp [combineStacks, Function.update]

theorem liftLeft_stepAux (A B : BoolMachine)
    (q : TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ)
    (v : A.σ) (left : A.K → List Bool) (rightState : B.σ)
    (right : B.K → List Bool) :
    TM2.stepAux (liftLeftStmt A B q) (v, rightState)
      (combineStacks left right) =
    leftCfg A B (TM2.stepAux q v left) rightState right := by
  induction q generalizing v left with
  | push k f q ih =>
      simp only [liftLeftStmt, TM2.stepAux, combineStacks]
      rw [update_left A B left right k (f v :: left k), ih]
  | peek k f q ih => simpa [liftLeftStmt, TM2.stepAux, combineStacks] using ih (f v (left k).head?) left
  | pop k f q ih =>
      simp only [liftLeftStmt, TM2.stepAux, combineStacks]
      rw [update_left A B left right k (left k).tail, ih]
  | load f q ih => simpa [liftLeftStmt, TM2.stepAux] using ih (f v) left
  | branch f q₁ q₂ ih₁ ih₂ => cases h : f v <;> simp [liftLeftStmt, TM2.stepAux, h, ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

theorem liftRight_stepAux (A B : BoolMachine)
    (q : TM2.Stmt (fun _ : B.K => Bool) B.Λ B.σ)
    (v : B.σ) (right : B.K → List Bool) (leftState : A.σ)
    (left : A.K → List Bool) :
    TM2.stepAux (liftRightStmt A B q) (leftState, v)
      (combineStacks left right) =
    rightCfg A B (TM2.stepAux q v right) leftState left := by
  induction q generalizing v right with
  | push k f q ih =>
      simp only [liftRightStmt, TM2.stepAux, combineStacks]
      rw [update_right A B left right k (f v :: right k), ih]
  | peek k f q ih => simpa [liftRightStmt, TM2.stepAux, combineStacks] using ih (f v (right k).head?) right
  | pop k f q ih =>
      simp only [liftRightStmt, TM2.stepAux, combineStacks]
      rw [update_right A B left right k (right k).tail, ih]
  | load f q ih => simpa [liftRightStmt, TM2.stepAux] using ih (f v) right
  | branch f q₁ q₂ ih₁ ih₂ => cases h : f v <;> simp [liftRightStmt, TM2.stepAux, h, ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

@[simp] theorem step_leftCfg (A B : BoolMachine) (c : A.Cfg) (rightState : B.σ)
    (right : B.K → List Bool) :
    (sumMachine A B).step (leftCfg A B c rightState right) =
      (A.step c).map (fun c' => leftCfg A B c' rightState right) := by
  cases c with
  | mk label state left =>
      cases label with
      | none => rfl
      | some label =>
          simp only [BoolMachine.step, TM2.step, Option.map_some]
          exact congrArg some (liftLeft_stepAux A B (A.m label) state left rightState right)

@[simp] theorem step_rightCfg (A B : BoolMachine) (c : B.Cfg) (leftState : A.σ)
    (left : A.K → List Bool) :
    (sumMachine A B).step (rightCfg A B c leftState left) =
      (B.step c).map (fun c' => rightCfg A B c' leftState left) := by
  cases c with
  | mk label state right =>
      cases label with
      | none => rfl
      | some label =>
          simp only [BoolMachine.step, TM2.step, Option.map_some]
          exact congrArg some (liftRight_stepAux A B (B.m label) state right leftState left)

theorem iterate_left (A B : BoolMachine) (n : Nat) (c : A.Cfg)
    (rightState : B.σ) (right : B.K → List Bool) :
    (flip bind (sumMachine A B).step)^[n]
        (some (leftCfg A B c rightState right)) =
      Option.map (fun c' => leftCfg A B c' rightState right) ((flip bind A.step)^[n] (some c)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      cases h : (flip bind A.step)^[n] (some c) with
      | none => rfl
      | some c' => simpa only [flip, Option.map_some, Option.bind_eq_bind, Option.bind_some] using step_leftCfg A B c' rightState right

theorem iterate_right (A B : BoolMachine) (n : Nat) (c : B.Cfg)
    (leftState : A.σ) (left : A.K → List Bool) :
    (flip bind (sumMachine A B).step)^[n]
        (some (rightCfg A B c leftState left)) =
      Option.map (fun c' => rightCfg A B c' leftState left) ((flip bind B.step)^[n] (some c)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      cases h : (flip bind B.step)^[n] (some c) with
      | none => rfl
      | some c' => simpa only [flip, Option.map_some, Option.bind_eq_bind, Option.bind_some] using step_rightCfg A B c' leftState left

/-- Exact bounded executions of the left program lift into the combined finite
machine while the right state and every right stack remain unchanged. -/
def evalsLeft {A B : BoolMachine} {a : A.Cfg} {b : Option A.Cfg} {bound : Nat}
    (rightState : B.σ) (right : B.K → List Bool)
    (h : EvalsToInTime A.step a b bound) :
    EvalsToInTime (sumMachine A B).step
      (leftCfg A B a rightState right)
      (b.map (fun c => leftCfg A B c rightState right)) bound := by
  refine { steps := h.steps, steps_le_m := h.steps_le_m, evals_in_steps := ?_ }
  rw [iterate_left, h.evals_in_steps]

/-- Symmetric exact bounded execution lift for the right program. -/
def evalsRight {A B : BoolMachine} {a : B.Cfg} {b : Option B.Cfg} {bound : Nat}
    (leftState : A.σ) (left : A.K → List Bool)
    (h : EvalsToInTime B.step a b bound) :
    EvalsToInTime (sumMachine A B).step
      (rightCfg A B a leftState left)
      (b.map (fun c => rightCfg A B c leftState left)) bound := by
  refine { steps := h.steps, steps_le_m := h.steps_le_m, evals_in_steps := ?_ }
  rw [iterate_right, h.evals_in_steps]

end RV.Extensions.UniformTC0.Routes.Machines.Embedding
