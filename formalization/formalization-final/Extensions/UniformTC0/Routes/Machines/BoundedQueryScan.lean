module

public import Extensions.UniformTC0.Routes.Machines.WordConditional
public import Extensions.UniformTC0.Routes.Machines.LocalCasesWitness

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines
namespace BoolLinearWitness

/-- Run a computed branch test, preserving the original input for the chosen
Boolean machine. Both branches have genuine clean execution bounds. -/
def choose {X : Type} {ix : X → List Bool} {condition yes no : X → Bool}
    (C : BoolLinearWitness ix condition) (Y : BoolLinearWitness ix yes)
    (N : BoolLinearWitness ix no) :
    BoolLinearWitness ix (fun x => if condition x then yes x else no x) :=
  (WordLinearWitness.ite C (WordLinearWitness.ofBool Y)
    (WordLinearWitness.ofBool N)).toBool

end BoolLinearWitness
namespace BoundedQueryScan

/-- A fixed-depth local query either answers at this node or follows one
computed child. The natural argument is formula-fixed, never input-dependent. -/
def evaluate {State : Type} (base : State → Bool)
    (stop answer : Nat → State → Bool) (next : Nat → State → State) : Nat → State → Bool
  | 0, state => base state
  | depth+1, state =>
      if stop depth state then answer depth state
      else evaluate base stop answer next depth (next depth state)

/-- Compile single-child bounded descent. Crucially, every child descriptor
and local address is produced by `stepMachine` from the original serialized
state, and its output is charged before the next stage starts. -/
def witness {State : Type} {encoding : State → List Bool}
    {base : State → Bool} {stop answer : Nat → State → Bool}
    {next : Nat → State → State}
    (baseMachine : BoolLinearWitness encoding base)
    (stopMachine : ∀ depth, BoolLinearWitness encoding (stop depth))
    (answerMachine : ∀ depth, BoolLinearWitness encoding (answer depth))
    (stepMachine : ∀ depth, WordLinearWitness encoding encoding (next depth))
    (depth : Nat) :
    BoolLinearWitness encoding (evaluate base stop answer next depth) := by
  induction depth with
  | zero => exact baseMachine
  | succ depth ih =>
      exact BoolLinearWitness.choose (stopMachine depth) (answerMachine depth)
        ((stepMachine depth).thenBool ih)

/-- A local step contract proves the compiled scan agrees with the desired
numeric table. It is purely semantic; the independent `witness` theorem
requires concrete machines for every operation in the contract. -/
theorem correct {State : Type} {base : State → Bool}
    {stop answer : Nat → State → Bool} {next : Nat → State → State}
    (table : Nat → State → Bool)
    (zero : ∀ state, base state = table 0 state)
    (step : ∀ depth state, table (depth+1) state =
      if stop depth state then answer depth state else table depth (next depth state))
    (depth : Nat) (state : State) :
    evaluate base stop answer next depth state = table depth state := by
  induction depth generalizing state with
  | zero => exact zero state
  | succ depth ih => rw [evaluate, step, ih]

end BoundedQueryScan
end RV.Extensions.UniformTC0.Routes.Machines
