module
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
public import Extensions.UniformTC0.Routes.Machines.LinearClosure

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Machines.Embedding

inductive Stack where | input | markers | output
  deriving DecidableEq
instance : Fintype Stack := Fintype.ofList [.input,.markers,.output]
  (by intro k; cases k <;> simp)

inductive Remaining where | one | two | three
  deriving DecidableEq
instance : Fintype Remaining := Fintype.ofList [.one,.two,.three]
  (by intro r; cases r <;> simp)

inductive Label where
  | header (position : Fin 3)
  | constBit
  | unary (remaining : Remaining)
  | payload (remaining : Remaining)
  | finish
  | reject
  deriving DecidableEq
instance : Fintype Label := Fintype.ofList
  ([.header 0,.header 1,.header 2,.constBit,
    .unary .one,.unary .two,.unary .three,
    .payload .one,.payload .two,.payload .three,.finish,.reject])
  (by intro l; cases l with
      | header p => fin_cases p <;> simp
      | constBit => simp
      | unary r => cases r <;> simp
      | payload r => cases r <;> simp
      | finish => simp
      | reject => simp)

structure State where
  tag : Fin 8
  current : Option Bool
  markerEmpty : Bool
  deriving DecidableEq
instance : Fintype State := Fintype.ofList
  ((List.finRange 8).flatMap fun tag =>
    [none, some false, some true].flatMap fun current =>
      [false,true].map fun markerEmpty => ⟨tag,current,markerEmpty⟩)
  (by
    intro s
    rcases s with ⟨tag,current,markerEmpty⟩
    cases current with
    | none => cases markerEmpty <;> simp
    | some b => cases b <;> cases markerEmpty <;> simp)


def initialState : State := ⟨0,none,true⟩
def rememberInput (s : State) (b : Option Bool) : State := {s with current := b}
def rememberMarker (s : State) (b : Option Bool) : State := {s with markerEmpty := b.isNone}
def missing (s : State) : Bool := s.current.isNone
def currentTrue (s : State) : Bool := s.current == some true
def markersEmpty (s : State) : Bool := s.markerEmpty

def addTag (s : State) : State :=
  {s with tag := ⟨(2*s.tag.val + if s.current = some true then 1 else 0) % 8,
    Nat.mod_lt _ (by decide)⟩}

def afterHeader (s : State) : Label :=
  match s.tag.val with
  | 0 | 1 | 4 => .unary .two
  | 2 | 5 | 6 => .unary .three
  | 3 => .constBit
  | _ => .reject

def afterField : Remaining → Label
  | .one => .finish
  | .two => .unary .one
  | .three => .unary .two

def bothEmpty (s : State) : Bool := s.current.isNone && s.markerEmpty

def program : Embedding.BoolMachine where
  K := Stack
  k₀ := .input
  k₁ := .output
  Λ := Label
  main := .header 0
  σ := State
  initialState := initialState
  m
    | .header p =>
        .pop .input rememberInput <| .branch missing
          (.goto fun _ => .reject)
          (.load addTag <| .goto fun s =>
            if h : p.val < 2 then .header ⟨p.val+1,by omega⟩ else afterHeader s)
    | .constBit =>
        .pop .input rememberInput <| .branch missing
          (.goto fun _ => .reject) (.goto fun _ => .unary .two)
    | .unary r =>
        .pop .input rememberInput <| .branch missing
          (.goto fun _ => .reject)
          (.branch currentTrue
            (.push .markers (fun _ => true) <| .goto fun _ => .unary r)
            (.peek .markers rememberMarker <| .branch markersEmpty
              (.goto fun _ => afterField r) (.goto fun _ => .payload r)))
    | .payload r =>
        .pop .markers (fun s _ => s) <| .pop .input rememberInput <|
          .peek .markers rememberMarker <| .branch missing
            (.goto fun _ => .reject)
            (.branch markersEmpty
              (.branch currentTrue (.goto fun _ => afterField r) (.goto fun _ => .reject))
              (.goto fun _ => .payload r))
    | .finish =>
        .pop .input rememberInput <| .branch missing
          (.push .output (fun _ => true) <| .load (fun _ => initialState) .halt)
          (.goto fun _ => .reject)
    | .reject =>
        .pop .markers rememberMarker <| .pop .input rememberInput <|
          .branch bothEmpty
            (.push .output (fun _ => false) <| .load (fun _ => initialState) .halt)
            (.goto fun _ => .reject)

abbrev machine := program.finTM2

def store (input markers output : List Bool) : Stack → List Bool
  | .input => input | .markers => markers | .output => output

def cfg (label : Option Label) (state : State)
    (input markers output : List Bool) : machine.Cfg :=
  ⟨label,state,store input markers output⟩

@[simp] theorem init_eq (word : List Bool) :
    initList machine word = cfg (some (.header 0)) initialState word [] [] := by
  simp [initList,cfg,machine,program,initialState]
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem halt_eq (answer : Bool) :
    haltList machine [answer] = cfg none initialState [] [] [answer] := by
  simp [haltList,cfg,machine,program,initialState]
  congr 1
  funext k
  cases k <;> rfl

end RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
