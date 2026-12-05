module

public import Extensions.UniformTC0.Routes.Machines.Pipeline

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
open Embedding RoutedReplay

local instance (A : BoolMachine) : Fintype A.K := A.kFin
local instance (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance (A : BoolMachine) : Fintype A.σ := A.σFin

abbrev Label (A B : BoolMachine) := Fin 2 ⊕ (A.Λ ⊕ B.Λ)
def scan {A B : BoolMachine} : Label A B := .inl 0
def restore {A B : BoolMachine} : Label A B := .inl 1
def leftLabel {A B : BoolMachine} (l : A.Λ) : Label A B := .inr (.inl l)
def rightLabel {A B : BoolMachine} (l : B.Λ) : Label A B := .inr (.inr l)

structure State (A B : BoolMachine) where
  replay : Replay.State
  left : A.σ
  right : B.σ
deriving Fintype

def initialState (A B : BoolMachine) : State A B :=
  ⟨Replay.initialState, A.initialState, B.initialState⟩
def remember {A B : BoolMachine} (s : State A B) (x : Option Bool) : State A B :=
  { s with replay := Replay.remember s.replay x }
def rememberedBit {A B : BoolMachine} (s : State A B) := Replay.rememberedBit s.replay

def liftLeftStmt (A B : BoolMachine) :
    TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ →
      TM2.Stmt (fun _ : RoutedReplay.Stack A B => Bool) (Label A B) (State A B)
  | .push k f q => .push (left k) (fun s => f s.left) (liftLeftStmt A B q)
  | .peek k f q => .peek (left k) (fun s x => {s with left := f s.left x}) (liftLeftStmt A B q)
  | .pop k f q => .pop (left k) (fun s x => {s with left := f s.left x}) (liftLeftStmt A B q)
  | .load f q => .load (fun s => {s with left := f s.left}) (liftLeftStmt A B q)
  | .branch f q r => .branch (fun s => f s.left) (liftLeftStmt A B q) (liftLeftStmt A B r)
  | .goto f => .goto (fun s => leftLabel (f s.left))
  | .halt => .goto (fun _ => scan)

def liftRightStmt (A B : BoolMachine) :
    TM2.Stmt (fun _ : B.K => Bool) B.Λ B.σ →
      TM2.Stmt (fun _ : RoutedReplay.Stack A B => Bool) (Label A B) (State A B)
  | .push k f q => .push (right k) (fun s => f s.right) (liftRightStmt A B q)
  | .peek k f q => .peek (right k) (fun s x => {s with right := f s.right x}) (liftRightStmt A B q)
  | .pop k f q => .pop (right k) (fun s x => {s with right := f s.right x}) (liftRightStmt A B q)
  | .load f q => .load (fun s => {s with right := f s.right}) (liftRightStmt A B q)
  | .branch f q r => .branch (fun s => f s.right) (liftRightStmt A B q) (liftRightStmt A B r)
  | .goto f => .goto (fun s => rightLabel (f s.right))
  | .halt => .load (fun _ => initialState A B) .halt

def machine (A B : BoolMachine) : FinTM2 where
  K := RoutedReplay.Stack A B
  k₀ := left A.k₀
  k₁ := right B.k₁
  Γ _ := Bool
  Λ := Label A B
  main := leftLabel A.main
  σ := State A B
  initialState := initialState A B
  m
    | .inl i => if i = 0 then
        .pop (left A.k₁) remember <| .branch (fun s => s.replay.empty)
          (.goto (fun _ => restore))
          (.push work rememberedBit (.goto (fun _ => scan)))
      else .pop work remember <| .branch (fun s => s.replay.empty)
          (.goto (fun _ => rightLabel B.main))
          (.push (right B.k₀) rememberedBit (.goto (fun _ => restore)))
    | .inr (.inl l) => liftLeftStmt A B (A.m l)
    | .inr (.inr l) => liftRightStmt A B (B.m l)

def store (A B : BoolMachine) (w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) : RoutedReplay.Stack A B → List Bool
  | .inl 0 => w
  | .inl 1 => m
  | .inl 2 => o
  | .inl ⟨n + 3, h⟩ => by omega
  | .inr (.inl k) => ls k
  | .inr (.inr k) => rs k

def cfg (A B : BoolMachine) (label : Option (Label A B)) (state : State A B)
    (workData markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) : (machine A B).Cfg where
  l := label
  var := state
  stk := store A B workData markersData outputData leftData rightData

@[simp] theorem store_left (A B : BoolMachine) (w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) (k : A.K) :
    store A B w m o ls rs (left k) = ls k := rfl
@[simp] theorem store_right (A B : BoolMachine) (w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) (k : B.K) :
    store A B w m o ls rs (right k) = rs k := rfl
@[simp] theorem update_store_left (A B : BoolMachine) (w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) (k : A.K) (v : List Bool) :
    Function.update (store A B w m o ls rs) (left k) v =
      store A B w m o (Function.update ls k v) rs := by
  funext stack; rcases stack with f | core
  · fin_cases f <;> simp [store, left, Function.update]
  · rcases core with j | j
    · by_cases h : j = k
      · subst j; simp [store, left, Function.update]
      · simp [store, left, Function.update, h]
    · simp [store, left, Function.update]
@[simp] theorem update_store_right (A B : BoolMachine) (w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) (k : B.K) (v : List Bool) :
    Function.update (store A B w m o ls rs) (right k) v =
      store A B w m o ls (Function.update rs k v) := by
  funext stack; rcases stack with f | core
  · fin_cases f <;> simp [store, right, Function.update]
  · rcases core with j | j
    · simp [store, right, Function.update]
    · by_cases h : j = k
      · subst j; simp [store, right, Function.update]
      · simp [store, right, Function.update, h]

end RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
