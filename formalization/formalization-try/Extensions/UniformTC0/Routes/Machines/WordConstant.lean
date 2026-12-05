module

public import Extensions.UniformTC0.Routes.Machines.WordPairWitness

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.WordConstant
open Embedding

/-- Literal output is a fixed finite statement, independent of the input. -/
def emit : List Bool → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | [] => .load (fun _ => none) .halt
  | b :: bs => .push true (fun _ => b) (emit bs)

abbrev program (bits : List Bool) : BoolMachine where
  K := Bool
  k₀ := false
  k₁ := true
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ := .pop false (fun _ x => x) <| .branch Option.isNone
    (emit bits.reverse) (.goto (fun _ => ()))

def cfg (bits : List Bool) (l : Option Unit) (s : Option Bool)
    (input output : List Bool) : TM2.Cfg (fun _ : Bool => Bool) Unit (Option Bool) where
  l := l
  var := s
  stk k := if k = true then output else input

theorem emit_run (bits input output : List Bool) (s : Option Bool) :
    TM2.stepAux (emit bits) s (fun k : Bool => if k then output else input) =
      (⟨none, none, fun k : Bool => if k then bits.reverse ++ output else input⟩ :
        TM2.Cfg (fun _ : Bool => Bool) Unit (Option Bool)) := by
  induction bits generalizing output with
  | nil => rfl
  | cons b bs ih =>
      simp only [emit, TM2.stepAux]
      have hu : Function.update (fun k : Bool => if k then output else input) true
          (b :: output) = (fun k : Bool => if k then b :: output else input) := by
        funext k; cases k <;> rfl
      simp only [↓reduceIte]
      rw [hu, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem step_cons (bits : List Bool) (s : Option Bool) (b : Bool)
    (input output : List Bool) :
    (program bits).finTM2.step (cfg bits (some ()) s (b::input) output) =
      some (cfg bits (some ()) (some b) input output) := by
  simp [FinTM2.step, program, BoolMachine.finTM2, cfg, TM2.step, TM2.stepAux,
    Function.update]
  congr 2
  funext k
  cases k <;> rfl

theorem step_nil (bits : List Bool) (s : Option Bool) (output : List Bool) :
    (program bits).finTM2.step (cfg bits (some ()) s [] output) =
      some (cfg bits none none [] (bits ++ output)) := by
  simp only [FinTM2.step, program, BoolMachine.finTM2, cfg, TM2.step, TM2.stepAux]
  have hu : Function.update (fun k : Bool => if k then output else ([] : List Bool))
      false [] = (fun k : Bool => if k then output else []) := by
    funext k; cases k <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, List.head?_nil, List.tail_nil,
    Option.isNone_none, Bool.cond_true]
  rw [hu, emit_run, List.reverse_reverse]

def consume (bits : List Bool) (s : Option Bool) (input output : List Bool) :
    EvalsToInTime (program bits).finTM2.step
      (cfg bits (some ()) s input output)
      (some (cfg bits none none [] (bits ++ output))) (input.length+1) := by
  induction input generalizing s with
  | nil =>
      exact
        { steps := 1
          evals_in_steps := step_nil bits s output
          steps_le_m := le_rfl }
  | cons b input ih =>
      have hs : EvalsToInTime (program bits).finTM2.step
          (cfg bits (some ()) s (b::input) output)
          (some (cfg bits (some ()) (some b) input output)) 1 :=
        { steps := 1
          evals_in_steps := step_cons bits s b input output
          steps_le_m := le_rfl }
      exact EvalsToInTime.trans (program bits).finTM2.step 1 (input.length+1)
        _ _ _ hs (ih (some b))

def witness {X : Type} (ix : X → List Bool) (bits : List Bool) :
    WordLinearWitness ix id (fun _ => bits) where
  program := program bits
  coefficient := 1
  coefficient_pos := by decide
  outputCoefficient := bits.length
  output_length x := by dsimp; nlinarith
  run x := by
    have hi : initList (program bits).finTM2 (ix x) = cfg bits (some ()) none (ix x) [] := by
      unfold initList cfg
      congr 2
      funext k; cases k <;> rfl
    have ho : haltList (program bits).finTM2 bits = cfg bits none none [] bits := by
      unfold haltList cfg
      congr 2
    simpa only [hi, ho, id_eq, Nat.one_mul, List.append_nil] using consume bits none (ix x) []

end WordConstant
namespace WordLinearWitness

def appendConst {X Y : Type} {ix : X → List Bool} {iy : Y → List Bool}
    {f : X → Y} (A : WordLinearWitness ix iy f) (bits : List Bool) :
    WordLinearWitness ix (fun y => iy y ++ bits) f where
  program := (A.fork (WordConstant.witness ix bits)).program
  coefficient := (A.fork (WordConstant.witness ix bits)).coefficient
  coefficient_pos := (A.fork (WordConstant.witness ix bits)).coefficient_pos
  outputCoefficient := (A.fork (WordConstant.witness ix bits)).outputCoefficient
  output_length := (A.fork (WordConstant.witness ix bits)).output_length
  run := (A.fork (WordConstant.witness ix bits)).run

end WordLinearWitness
end RV.Extensions.UniformTC0.Routes.Machines
