module

public import Extensions.UniformTC0.Routes.Machines.RoutedReplayRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.Pipeline

open Embedding RoutedReplay

local instance (A : BoolMachine) : Fintype A.K := A.kFin
local instance (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance (A : BoolMachine) : Fintype A.σ := A.σFin

/-- Six fixed controller labels, followed by the labels of the two programs. -/
abbrev Label (A B : BoolMachine) := Fin 6 ⊕ (A.Λ ⊕ B.Λ)

def scan {A B : BoolMachine} : Label A B := .inl 0
def restore {A B : BoolMachine} : Label A B := .inl 1
def readLeft {A B : BoolMachine} : Label A B := .inl 2
def readRight {A B : BoolMachine} : Label A B := .inl 3
def emit {A B : BoolMachine} : Label A B := .inl 4
def done {A B : BoolMachine} : Label A B := .inl 5
def leftLabel {A B : BoolMachine} (l : A.Λ) : Label A B := .inr (.inl l)
def rightLabel {A B : BoolMachine} (l : B.Λ) : Label A B := .inr (.inr l)

/-- State framed around the two component states. -/
structure State (A B : BoolMachine) where
  replay : Replay.State
  left : A.σ
  right : B.σ
  leftAnswer : Option Bool
  rightAnswer : Option Bool
deriving Fintype

def initialState (A B : BoolMachine) : State A B :=
  ⟨Replay.initialState, A.initialState, B.initialState, none, none⟩

def remember {A B : BoolMachine} (s : State A B) (x : Option Bool) : State A B :=
  { s with replay := Replay.remember s.replay x }

def rememberedBit {A B : BoolMachine} (s : State A B) : Bool :=
  Replay.rememberedBit s.replay

def saveLeft {A B : BoolMachine} (s : State A B) (x : Option Bool) : State A B :=
  { s with leftAnswer := x }

def saveRight {A B : BoolMachine} (s : State A B) (x : Option Bool) : State A B :=
  { s with rightAnswer := x }

def answer {A B : BoolMachine} (combine : Bool → Bool → Bool) (s : State A B) : Bool :=
  combine (s.leftAnswer.getD false) (s.rightAnswer.getD false)

/-- Embed a left statement and transfer its halt directly to the right entry. -/
def liftLeftStmt (A B : BoolMachine) :
    TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ →
      TM2.Stmt (fun _ : RoutedReplay.Stack A B => Bool) (Label A B) (State A B)
  | .push k f q => .push (RoutedReplay.left k) (fun s => f s.left) (liftLeftStmt A B q)
  | .peek k f q => .peek (RoutedReplay.left k)
      (fun s x => { s with left := f s.left x }) (liftLeftStmt A B q)
  | .pop k f q => .pop (RoutedReplay.left k)
      (fun s x => { s with left := f s.left x }) (liftLeftStmt A B q)
  | .load f q => .load (fun s => { s with left := f s.left }) (liftLeftStmt A B q)
  | .branch f q r => .branch (fun s => f s.left) (liftLeftStmt A B q) (liftLeftStmt A B r)
  | .goto f => .goto (fun s => leftLabel (f s.left))
  | .halt => .goto (fun _ => rightLabel B.main)

/-- Embed a right statement and transfer its halt to the result controller. -/
def liftRightStmt (A B : BoolMachine) :
    TM2.Stmt (fun _ : B.K => Bool) B.Λ B.σ →
      TM2.Stmt (fun _ : RoutedReplay.Stack A B => Bool) (Label A B) (State A B)
  | .push k f q => .push (RoutedReplay.right k) (fun s => f s.right) (liftRightStmt A B q)
  | .peek k f q => .peek (RoutedReplay.right k)
      (fun s x => { s with right := f s.right x }) (liftRightStmt A B q)
  | .pop k f q => .pop (RoutedReplay.right k)
      (fun s x => { s with right := f s.right x }) (liftRightStmt A B q)
  | .load f q => .load (fun s => { s with right := f s.right }) (liftRightStmt A B q)
  | .branch f q r => .branch (fun s => f s.right) (liftRightStmt A B q) (liftRightStmt A B r)
  | .goto f => .goto (fun s => rightLabel (f s.right))
  | .halt => .goto (fun _ => readLeft)

/-- One actual finite machine: copy the query, run both programs, and combine
their one-bit canonical outputs. The replay work stack and final output stack
are distinct and both are empty before the programs start. -/
def machine (A B : BoolMachine) (combine : Bool → Bool → Bool) : FinTM2 where
  K := RoutedReplay.Stack A B
  k₀ := RoutedReplay.left A.k₀
  k₁ := RoutedReplay.output
  Γ _ := Bool
  Λ := Label A B
  main := scan
  σ := State A B
  initialState := initialState A B
  m
    | .inl i =>
        if h0 : i = 0 then
          .pop (RoutedReplay.left A.k₀) remember <|
            .branch (fun s => s.replay.empty)
              (.goto (fun _ => restore))
              (.push RoutedReplay.work rememberedBit (.goto (fun _ => scan)))
        else if h1 : i = 1 then
          .pop RoutedReplay.work remember <|
            .branch (fun s => s.replay.empty)
              (.goto (fun _ => leftLabel A.main))
              (.push (RoutedReplay.left A.k₀) rememberedBit <|
                .push (RoutedReplay.right B.k₀) rememberedBit <|
                  .goto (fun _ => restore))
        else if h2 : i = 2 then
          .pop (RoutedReplay.left A.k₁) saveLeft (.goto (fun _ => readRight))
        else if h3 : i = 3 then
          .pop (RoutedReplay.right B.k₁) saveRight (.goto (fun _ => emit))
        else if h4 : i = 4 then
          .push RoutedReplay.output (answer combine) <|
            .load (fun _ => initialState A B) (.goto (fun _ => done))
        else .halt
    | .inr (.inl l) => liftLeftStmt A B (A.m l)
    | .inr (.inr l) => liftRightStmt A B (B.m l)


def store (A B : BoolMachine) (workData markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    RoutedReplay.Stack A B → List Bool
  | .inl 0 => workData
  | .inl 1 => markersData
  | .inl 2 => outputData
  | .inl ⟨n + 3, h⟩ => by omega
  | .inr (.inl k) => leftData k
  | .inr (.inr k) => rightData k

/-- A configuration exposing the controller and both framed component stores. -/
def cfg (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (label : Option (Label A B)) (state : State A B)
    (workData markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B combine).Cfg where
  l := label
  var := state
  stk := store A B workData markersData outputData leftData rightData

@[simp] theorem store_left (A B : BoolMachine) (w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) (k : A.K) :
    store A B w m o ls rs (RoutedReplay.left k) = ls k := rfl

@[simp] theorem store_right (A B : BoolMachine) (w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) (k : B.K) :
    store A B w m o ls rs (RoutedReplay.right k) = rs k := rfl

@[simp] theorem update_store_left (A B : BoolMachine) (w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) (k : A.K) (v : List Bool) :
    Function.update (store A B w m o ls rs) (RoutedReplay.left k) v =
      store A B w m o (Function.update ls k v) rs := by
  funext stack
  rcases stack with f | core
  · fin_cases f <;> simp [store, RoutedReplay.left, Function.update]
  · rcases core with j | j
    · by_cases h : j = k
      · subst j; simp [store, RoutedReplay.left, Function.update]
      · simp [store, RoutedReplay.left, Function.update, h]
    · simp [store, RoutedReplay.left, Function.update]

@[simp] theorem update_store_right (A B : BoolMachine) (w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) (k : B.K) (v : List Bool) :
    Function.update (store A B w m o ls rs) (RoutedReplay.right k) v =
      store A B w m o ls (Function.update rs k v) := by
  funext stack
  rcases stack with f | core
  · fin_cases f <;> simp [store, RoutedReplay.right, Function.update]
  · rcases core with j | j
    · simp [store, RoutedReplay.right, Function.update]
    · by_cases h : j = k
      · subst j; simp [store, RoutedReplay.right, Function.update]
      · simp [store, RoutedReplay.right, Function.update, h]


end RV.Extensions.UniformTC0.Routes.Machines.Pipeline
