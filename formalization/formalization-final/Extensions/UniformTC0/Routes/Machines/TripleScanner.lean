module

public import Extensions.UniformTC0.Routes.Machines.Embedding

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.TripleScanner

/-- Finite control for a synchronized scan of three independently stored words.
An exhausted word supplies `none`, never an unbounded object in the control. -/
structure Automaton where
  Q : Type
  [finiteQ : Fintype Q]
  initial : Q
  transition : Q → Option Bool → Option Bool → Option Bool → Q
  accept : Q → Bool

attribute [instance] Automaton.finiteQ

inductive Stack where | left | middle | right | output
deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.left, .middle, .right, .output] (by intro k; cases k <;> simp)

abbrev State (A : Automaton) := A.Q × (Option Bool × Option Bool × Option Bool)

def initialState (A : Automaton) : State A := (A.initial, none, none, none)
def rememberLeft (s : State A) (b : Option Bool) : State A := (s.1, b, s.2.2)
def rememberMiddle (s : State A) (b : Option Bool) : State A :=
  (s.1, s.2.1, b, s.2.2.2)
def rememberRight (s : State A) (b : Option Bool) : State A :=
  (s.1, s.2.1, s.2.2.1, b)
def empty (s : State A) : Bool := s.2.1.isNone && s.2.2.1.isNone && s.2.2.2.isNone
def advance (A : Automaton) (s : State A) : State A :=
  (A.transition s.1 s.2.1 s.2.2.1 s.2.2.2, none, none, none)

def program (A : Automaton) : Embedding.BoolMachine where
  K := Stack
  k₀ := .left
  k₁ := .output
  Λ := Unit
  main := ()
  σ := State A
  initialState := initialState A
  m _ := .pop .left rememberLeft <| .pop .middle rememberMiddle <|
    .pop .right rememberRight <|
    .branch empty
      (.push .output (fun s => A.accept s.1) <|
        .load (fun _ => initialState A) .halt)
      (.load (advance A) <| .goto (fun _ => ()))

abbrev machine (A : Automaton) := (program A).finTM2

def cfg (A : Automaton) (l : Option Unit) (q : A.Q)
    (left middle right output : List Bool) : (machine A).Cfg where
  l := l
  var := (q, none, none, none)
  stk
    | .left => left
    | .middle => middle
    | .right => right
    | .output => output

theorem step_nonempty (A : Automaton) (q : A.Q)
    (left middle right output : List Bool)
    (hne : left ≠ [] ∨ middle ≠ [] ∨ right ≠ []) :
    (machine A).step (cfg A (some ()) q left middle right output) =
      some (cfg A (some ())
        (A.transition q left.head? middle.head? right.head?)
        left.tail middle.tail right.tail output) := by
  cases left <;> cases middle <;> cases right <;>
    simp_all [machine, program, cfg, FinTM2.step, TM2.step, TM2.stepAux,
      rememberLeft, rememberMiddle, rememberRight, empty, advance, Function.update]
  all_goals congr 2; funext k; cases k <;> rfl

theorem step_empty (A : Automaton) (q : A.Q) (output : List Bool) :
    (machine A).step (cfg A (some ()) q [] [] [] output) =
      some (cfg A none A.initial [] [] [] (A.accept q :: output)) := by
  simp [machine, program, cfg, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, rememberMiddle, rememberRight, empty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

/-- The mathematical synchronous fold, with missing bits explicitly marked. -/
def result (A : Automaton) (q : A.Q) (left middle right : List Bool) : A.Q :=
  if h : left = [] ∧ middle = [] ∧ right = [] then q
  else result A (A.transition q left.head? middle.head? right.head?)
    left.tail middle.tail right.tail
termination_by left.length + middle.length + right.length
decreasing_by
  cases left <;> cases middle <;> cases right <;> simp_all <;> omega

theorem result_empty (A : Automaton) (q : A.Q) : result A q [] [] [] = q := by
  rw [result]
  simp

/-- Exact canonical cleanup after a synchronized scan; the time bound is
linear in the total payload length, including unequal and empty fields. -/
def run (A : Automaton) (q : A.Q) (left middle right output : List Bool) :
    EvalsToInTime (machine A).step (cfg A (some ()) q left middle right output)
      (some (cfg A none A.initial [] [] []
        (A.accept (result A q left middle right) :: output)))
      (left.length + middle.length + right.length + 1) := by
  by_cases h : left = [] ∧ middle = [] ∧ right = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    simpa only [result_empty, List.length_nil, Nat.zero_add] using (show EvalsToInTime (machine A).step
      (cfg A (some ()) q [] [] [] output)
      (some (cfg A none A.initial [] [] [] (A.accept q :: output))) 1 from
      { steps := 1, evals_in_steps := step_empty A q output, steps_le_m := le_rfl })
  · have hne : left ≠ [] ∨ middle ≠ [] ∨ right ≠ [] := by tauto
    have hs : EvalsToInTime (machine A).step
        (cfg A (some ()) q left middle right output)
        (some (cfg A (some ())
          (A.transition q left.head? middle.head? right.head?)
          left.tail middle.tail right.tail output)) 1 :=
      { steps := 1, evals_in_steps := step_nonempty A q left middle right output hne,
        steps_le_m := le_rfl }
    have ht := run A (A.transition q left.head? middle.head? right.head?)
      left.tail middle.tail right.tail output
    have hc := EvalsToInTime.trans (machine A).step 1
      (left.tail.length + middle.tail.length + right.tail.length + 1) _ _ _ hs ht
    have hr : result A q left middle right =
        result A (A.transition q left.head? middle.head? right.head?)
          left.tail middle.tail right.tail := by rw [result]; simp only [h, ↓reduceDIte]
    rw [hr]
    exact { hc with
      steps_le_m := by
        apply le_trans hc.steps_le_m
        cases left <;> cases middle <;> cases right <;> simp_all <;> omega }
termination_by left.length + middle.length + right.length
decreasing_by cases left <;> cases middle <;> cases right <;> simp_all <;> omega

end RV.Extensions.UniformTC0.Routes.Machines.TripleScanner
