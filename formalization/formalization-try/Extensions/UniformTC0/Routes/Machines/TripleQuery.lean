module

public import Extensions.UniformTC0.Routes.Machines.AdditionScanner

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.TripleQuery

open TripleScanner

inductive Stack where | input | markers | buffer | left | middle | right | output
deriving DecidableEq
instance : Fintype Stack := Fintype.ofList
  [.input, .markers, .buffer, .left, .middle, .right, .output]
  (by intro k; cases k <;> simp)

inductive Label where
  | unary (field : Fin 3)
  | payload (field : Fin 3)
  | restore (field : Fin 3)
  | scan
deriving DecidableEq

instance : Fintype Label := Fintype.ofList
  ([.unary 0, .unary 1, .unary 2, .payload 0, .payload 1, .payload 2,
    .restore 0, .restore 1, .restore 2, .scan])
  (by intro l; cases l with
      | unary p => fin_cases p <;> simp
      | payload p => fin_cases p <;> simp
      | restore p => fin_cases p <;> simp
      | scan => simp)

def fieldStack (p : Fin 3) : Stack := if p = 0 then .left else if p = 1 then .middle else .right
def afterField (p : Fin 3) : Label :=
  if h : p.val < 2 then .unary ⟨p.val+1, by omega⟩ else .scan

def program (A : Automaton) : Embedding.BoolMachine where
  K := Stack
  k₀ := .input
  k₁ := .output
  Λ := Label
  main := .unary 0
  σ := TripleScanner.State A
  initialState := initialState A
  m
    | .unary p => .pop .input rememberLeft <|
        .branch (fun s => s.2.1 == some true)
          (.push .markers (fun _ => true) <| .load (fun _ => initialState A) <|
            .goto (fun _ => .unary p))
          (.load (fun _ => initialState A) <| .goto (fun _ => .payload p))
    | .payload p => .pop .markers rememberLeft <|
        .branch (fun s => s.2.1.isNone)
          (.load (fun _ => initialState A) <| .goto (fun _ => .restore p))
          (.pop .input rememberLeft <| .push .buffer (fun s => s.2.1.getD false) <|
            .load (fun _ => initialState A) <| .goto (fun _ => .payload p))
    | .restore p => .pop .buffer rememberLeft <|
        .branch (fun s => s.2.1.isNone)
          (.load (fun _ => initialState A) <| .goto (fun _ => afterField p))
          (.push (fieldStack p) (fun s => s.2.1.getD false) <|
            .load (fun _ => initialState A) <| .goto (fun _ => .restore p))
    | .scan => .pop .left rememberLeft <| .pop .middle rememberMiddle <|
        .pop .right rememberRight <| .branch TripleScanner.empty
          (.push .output (fun s => A.accept s.1) <|
            .load (fun _ => initialState A) .halt)
          (.load (advance A) <| .goto (fun _ => .scan))

abbrev machine (A : Automaton) := (program A).finTM2

def store (input markers buffer : List Bool) (fields : Fin 3 → List Bool)
    (output : List Bool) : Stack → List Bool
  | .input => input
  | .markers => markers
  | .buffer => buffer
  | .left => fields 0
  | .middle => fields 1
  | .right => fields 2
  | .output => output

def cfg (A : Automaton) (l : Option Label) (q : A.Q)
    (input markers buffer : List Bool) (fields : Fin 3 → List Bool)
    (output : List Bool) : (machine A).Cfg where
  l := l
  var := (q, none, none, none)
  stk := store input markers buffer fields output

theorem step_unary_bit (A : Automaton) (p : Fin 3)
    (input markers buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A).step (cfg A (some (.unary p)) A.initial
      (true :: input) markers buffer fields out) =
    some (cfg A (some (.unary p)) A.initial input (true :: markers) buffer fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_delimiter (A : Automaton) (p : Fin 3)
    (input markers buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A).step (cfg A (some (.unary p)) A.initial
      (false :: input) markers buffer fields out) =
    some (cfg A (some (.payload p)) A.initial input markers buffer fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_payload_bit (A : Automaton) (p : Fin 3) (b : Bool)
    (input markers buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A).step (cfg A (some (.payload p)) A.initial
      (b :: input) (true :: markers) buffer fields out) =
    some (cfg A (some (.payload p)) A.initial input markers (b :: buffer) fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_payload_done (A : Automaton) (p : Fin 3)
    (input buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A).step (cfg A (some (.payload p)) A.initial input [] buffer fields out) =
    some (cfg A (some (.restore p)) A.initial input [] buffer fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_restore_bit (A : Automaton) (p : Fin 3) (b : Bool)
    (input buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A).step (cfg A (some (.restore p)) A.initial input [] (b :: buffer) fields out) =
    some (cfg A (some (.restore p)) A.initial input [] buffer
      (Function.update fields p (b :: fields p)) out) := by
  fin_cases p <;>
    simp [machine, program, cfg, store, fieldStack, FinTM2.step, TM2.step, TM2.stepAux,
      rememberLeft, initialState, Function.update]
  all_goals congr 2; funext k; cases k <;> rfl

theorem step_restore_done (A : Automaton) (p : Fin 3)
    (input : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A).step (cfg A (some (.restore p)) A.initial input [] [] fields out) =
    some (cfg A (some (afterField p)) A.initial input [] [] fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.TripleQuery
