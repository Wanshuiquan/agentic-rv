module

public import Extensions.UniformTC0.Routes.Machines.LengthMask

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.PowerAffine
open Embedding

abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)

def store (input output : List Bool) : Bool → List Bool :=
  fun k => if k then output else input

def dropStmt : Nat → Stmt → Stmt
  | 0, next => next
  | n+1, next => .pop false (fun s _ => s) (dropStmt n next)

def pushZeros : Nat → Stmt → Stmt
  | 0, next => next
  | n+1, next => .push true (fun _ => false) (pushZeros n next)

theorem update_input (input output word : List Bool) :
    Function.update (store input output) false word = store word output := by
  funext k; cases k <;> rfl

theorem update_output (input output word : List Bool) :
    Function.update (store input output) true word = store input word := by
  funext k; cases k <;> rfl

theorem dropStmt_run (n : Nat) (next : Stmt) (s : Option Bool) (input output : List Bool) :
    TM2.stepAux (dropStmt n next) s (store input output) =
      TM2.stepAux next s (store (input.drop n) output) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
      simp only [dropStmt, TM2.stepAux]
      change TM2.stepAux (dropStmt n next) s
        (Function.update (store input output) false input.tail) = _
      rw [update_input, ih]
      congr 2
      cases input <;> simp [List.drop_succ_cons]

theorem pushZeros_run (n : Nat) (next : Stmt) (s : Option Bool) (input output : List Bool) :
    TM2.stepAux (pushZeros n next) s (store input output) =
      TM2.stepAux next s (store input (List.replicate n false ++ output)) := by
  induction n generalizing output with
  | zero => rfl
  | succ n ih =>
      simp only [pushZeros, TM2.stepAux]
      change TM2.stepAux (pushZeros n next) s
        (Function.update (store input output) true (false::output)) = _
      rw [update_output, ih]
      simp [List.replicate_succ, LengthMask.zero_cons]

/-- Fixed-size statements consume blocks of `c+1` zeroes and emit `a` zeroes.
The parameters are constants of the program; runtime state is only one bit. -/
abbrev program (c d a b : Nat) : BoolMachine where
  K := Bool
  k₀ := false
  k₁ := true
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m
    | false => dropStmt d <| .push true (fun _ => true) <|
        pushZeros b (.goto (fun _ => true))
    | true => .pop false (fun _ x => x) <| .branch (fun s => s.getD true)
        (.load (fun _ => none) .halt)
        (dropStmt c <| pushZeros a (.goto (fun _ => true)))

abbrev machine (c d a b : Nat) := (program c d a b).finTM2

def cfg (l : Option Bool) (s : Option Bool) (input output : List Bool) :
    TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool) where
  l := l
  var := s
  stk := store input output

theorem step_start (c d a b : Nat) (input : List Bool) :
    (machine c d a b).step
      (cfg (some false) none (List.replicate d false ++ input) []) =
      some (cfg (some true) none input (List.replicate b false ++ [true])) := by
  change some (TM2.stepAux (dropStmt d _) none
    (store (List.replicate d false ++ input) [])) = _
  rw [dropStmt_run]
  simp only [TM2.stepAux]
  rw [update_output, pushZeros_run]
  simp [List.drop_append, store, TM2.stepAux, cfg]

theorem step_block (c d a b : Nat) (s : Option Bool) (input output : List Bool) :
    (machine c d a b).step
      (cfg (some true) s (List.replicate (c+1) false ++ input) output) =
      some (cfg (some true) (some false) input (List.replicate a false ++ output)) := by
  simp only [FinTM2.step, machine, program, cfg, TM2.step, TM2.stepAux,
    List.replicate_succ, List.cons_append]
  change some (TM2.stepAux (dropStmt c (pushZeros a (.goto (fun _ => true))))
    (some false) (Function.update (store _ output) false (List.replicate c false ++ input))) = _
  rw [update_input, dropStmt_run]
  rw [pushZeros_run]
  simp [List.drop_append, TM2.stepAux, cfg]

theorem step_end (c d a b : Nat) (s : Option Bool) (output : List Bool) :
    (machine c d a b).step (cfg (some true) s [true] output) =
      some (cfg none none [] output) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux, Function.update]
  congr 2
  funext k
  cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.PowerAffine
