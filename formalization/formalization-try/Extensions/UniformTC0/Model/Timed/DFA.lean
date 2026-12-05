module

public import Extensions.UniformTC0.Model.BinaryDirectConnection

@[expose] public section

/-!
# Timed finite-state word machines

This file turns a finite left-to-right Boolean scanner into an actual Mathlib
`FinTM2`.  The machine consumes one input symbol per TM2 step.  One final step
detects the empty input stack, writes the scanner's Boolean result, restores
the distinguished initial state required by `haltList`, and halts.  Thus its
running time is exactly `input.length + 1` in Mathlib's step-counted semantics.

The compiler is useful for fixed tags, fixed-width fields, and streaming
checks on variable-width fields.  Predicates requiring storage of an
unbounded field need a separate multitape compiler rather than being hidden
inside the finite control.
-/

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed

/-- A deterministic finite-state scanner for Boolean words. -/
structure BoolDFA where
  State : Type
  [stateDecidableEq : DecidableEq State]
  [stateFintype : Fintype State]
  start : State
  transition : State → Bool → State
  accept : State → Bool

attribute [instance] BoolDFA.stateDecidableEq BoolDFA.stateFintype

namespace BoolDFA

variable (A : BoolDFA)

/-- State reached after scanning a word from left to right. -/
def runFrom (state : A.State) (word : List Bool) : A.State :=
  word.foldl A.transition state

/-- Boolean recognized by the scanner. -/
def recognizes (word : List Bool) : Bool :=
  A.accept (A.runFrom A.start word)

@[simp] theorem runFrom_nil (state : A.State) : A.runFrom state [] = state := rfl

@[simp] theorem runFrom_cons (state : A.State) (bit : Bool) (word : List Bool) :
    A.runFrom state (bit :: word) = A.runFrom (A.transition state bit) word := rfl

def updateState (state : A.State × Bool) (symbol : Option Bool) :
    A.State × Bool :=
  match symbol with
  | some bit => (A.transition state.1 bit, false)
  | none => (state.1, true)

/-- The one-stack TM2 implementing `A`.  The second state component records
that the input stack was empty on the current step. -/
def machine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := A.State × Bool
  initialState := (A.start, false)
  m _ :=
    TM2.Stmt.pop () A.updateState <|
      TM2.Stmt.branch Prod.snd
        (TM2.Stmt.push () (fun state => A.accept state.1) <|
          TM2.Stmt.load (fun _ => (A.start, false)) TM2.Stmt.halt)
        (TM2.Stmt.goto (fun _ => ()))

/-- The input and output alphabets of `machine` are definitionally Boolean. -/
def alphabetEquiv : A.machine.Γ A.machine.k₀ ≃ Bool where
  toFun bit := bit
  invFun bit := bit
  left_inv _ := rfl
  right_inv _ := rfl

def loopCfg (state : A.State) (word : List Bool) : A.machine.Cfg where

  l := some ()
  var := (state, false)
  stk _ := word

@[simp] theorem step_loopCfg_cons (state : A.State) (bit : Bool)
    (word : List Bool) :
    A.machine.step (A.loopCfg state (bit :: word)) =
      some (A.loopCfg (A.transition state bit) word) := by
  rfl

@[simp] theorem step_loopCfg_nil (state : A.State) :
    A.machine.step (A.loopCfg state []) =
      some (haltList A.machine [A.accept state]) := by
  rfl

def runsFrom (state : A.State) (word : List Bool) :
    EvalsToInTime A.machine.step (A.loopCfg state word)
      (some (haltList A.machine [A.accept (A.runFrom state word)]))
      (word.length + 1) := by
  induction word generalizing state with
  | nil =>
      refine { steps := 1, evals_in_steps := ?_, steps_le_m := by simp }
      change A.machine.step (A.loopCfg state []) = _
      exact A.step_loopCfg_nil state
  | cons bit word ih =>
      refine EvalsToInTime.trans A.machine.step 1 (word.length + 1)
        (A.loopCfg state (bit :: word))
        (A.loopCfg (A.transition state bit) word)
        (some (haltList A.machine
          [A.accept (A.runFrom state (bit :: word))])) ?_ ?_
      · refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
        change A.machine.step (A.loopCfg state (bit :: word)) = _
        exact A.step_loopCfg_cons state bit word
      · simpa using ih (A.transition state bit)

@[simp] theorem initList_eq_loopCfg (word : List Bool) :
    initList A.machine word = A.loopCfg A.start word := by
  simp [initList, loopCfg, machine]
  rfl

/-- The compiled scanner, with the exact time bound `length + 1`. -/
def computableInTime :
    TM2ComputableInTime id Computability.encodeBool A.recognizes where
  tm := A.machine
  inputAlphabet := A.alphabetEquiv
  outputAlphabet := A.alphabetEquiv
  time length := length + 1
  outputsFun word := by
    unfold TM2OutputsInTime
    dsimp only [alphabetEquiv, id, Computability.encodeBool]
    have hmap : List.map (fun bit : Bool => bit) word = word := by
      induction word <;> simp_all
    erw [hmap]
    simp only [Option.map_some]
    rw [A.initList_eq_loopCfg]

    exact A.runsFrom A.start word
/-- Transport the scanner compiler across an arbitrary encoding whose desired
answer agrees with the scanner result. -/
def computableInTimeOfCorrect {X : Type} (encoding : X → List Bool)
    (answer : X → Bool)
    (correct : ∀ x, A.recognizes (encoding x) = answer x) :
    TM2ComputableInTime encoding Computability.encodeBool answer := by
  let base := A.computableInTime
  exact
    { base with
      outputsFun := fun x => by
        simpa [correct x] using base.outputsFun (encoding x) }

/-- A finite-state direct-connection procedure automatically satisfies the
linear-query-time interface, with coefficient one. -/
theorem computableInLinearQueryTimeOfCorrect {X : Type}
    (encoding : X → List Bool) (answer : X → Bool)
    (correct : ∀ x, A.recognizes (encoding x) = answer x) :
    ComputableInLinearQueryTime encoding answer := by
  refine ⟨A.computableInTimeOfCorrect encoding answer correct, 1, by simp, ?_⟩
  intro length
  simp [computableInTimeOfCorrect, computableInTime]

end BoolDFA

end RV.Extensions.UniformTC0.Model.Timed
