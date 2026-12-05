module

public import Extensions.UniformTC0.Routes.Machines.TripleQueryComplete

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.FlexibleQuery
open TripleScanner
abbrev Stack := TripleQuery.Stack
abbrev Label := TripleQuery.Label
abbrev fieldStack := TripleQuery.fieldStack
abbrev afterField := TripleQuery.afterField
abbrev Scan (A : Automaton) := TM2.Stmt (fun _ : Stack => Bool) Label (TripleScanner.State A)

/-- The verified three-field parser with an arbitrary finite scanner
continuation. All numeric payloads arrive on Boolean stacks in LSB order. -/
def program (A : Automaton) (scan : Scan A) : Embedding.BoolMachine where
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
    | .scan => scan

abbrev machine (A : Automaton) (scan : Scan A) := (program A scan).finTM2

def store (input markers buffer : List Bool) (fields : Fin 3 → List Bool)
    (output : List Bool) : Stack → List Bool
  | .input => input
  | .markers => markers
  | .buffer => buffer
  | .left => fields 0
  | .middle => fields 1
  | .right => fields 2
  | .output => output

def cfg (A : Automaton) (scan : Scan A) (l : Option Label) (q : A.Q)
    (input markers buffer : List Bool) (fields : Fin 3 → List Bool)
    (output : List Bool) : (machine A scan).Cfg where
  l := l
  var := (q, none, none, none)
  stk := store input markers buffer fields output

theorem step_unary_bit (A : Automaton) (scan : Scan A) (p : Fin 3)
    (input markers buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A scan).step (cfg A scan (some (.unary p)) A.initial
      (true :: input) markers buffer fields out) =
    some (cfg A scan (some (.unary p)) A.initial input (true :: markers) buffer fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_delimiter (A : Automaton) (scan : Scan A) (p : Fin 3)
    (input markers buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A scan).step (cfg A scan (some (.unary p)) A.initial
      (false :: input) markers buffer fields out) =
    some (cfg A scan (some (.payload p)) A.initial input markers buffer fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_payload_bit (A : Automaton) (scan : Scan A) (p : Fin 3) (b : Bool)
    (input markers buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A scan).step (cfg A scan (some (.payload p)) A.initial
      (b :: input) (true :: markers) buffer fields out) =
    some (cfg A scan (some (.payload p)) A.initial input markers (b :: buffer) fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_payload_done (A : Automaton) (scan : Scan A) (p : Fin 3)
    (input buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A scan).step (cfg A scan (some (.payload p)) A.initial input [] buffer fields out) =
    some (cfg A scan (some (.restore p)) A.initial input [] buffer fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_restore_bit (A : Automaton) (scan : Scan A) (p : Fin 3) (b : Bool)
    (input buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A scan).step (cfg A scan (some (.restore p)) A.initial input [] (b :: buffer) fields out) =
    some (cfg A scan (some (.restore p)) A.initial input [] buffer
      (Function.update fields p (b :: fields p)) out) := by
  fin_cases p <;>
    simp [machine, program, cfg, store, fieldStack, FinTM2.step, TM2.step, TM2.stepAux,
      rememberLeft, initialState, Function.update]
  all_goals congr 2; funext k; cases k <;> rfl

theorem step_restore_done (A : Automaton) (scan : Scan A) (p : Fin 3)
    (input : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    (machine A scan).step (cfg A scan (some (.restore p)) A.initial input [] [] fields out) =
    some (cfg A scan (some (afterField p)) A.initial input [] [] fields out) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.FlexibleQuery
