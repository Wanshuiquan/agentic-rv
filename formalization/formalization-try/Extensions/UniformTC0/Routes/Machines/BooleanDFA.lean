module

public import Extensions.UniformTC0.Model.Timed.DFA

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.Timed.BoolDFA

open RV.Extensions.UniformTC0.Model
open Computability Turing

/-- Negate the accepting output of a finite-state word machine. -/
def complement (A : BoolDFA) : BoolDFA where
  State := A.State
  start := A.start
  transition := A.transition
  accept state := !A.accept state

@[simp] theorem complement_runFrom (A : BoolDFA) (state : A.State) (word : List Bool) :
    (A.complement.runFrom state word) = A.runFrom state word := by
  induction word generalizing state with
  | nil => rfl
  | cons bit word ih => exact ih (A.transition state bit)

@[simp] theorem complement_recognizes (A : BoolDFA) (word : List Bool) :
    A.complement.recognizes word = !A.recognizes word := by
  unfold BoolDFA.recognizes
  change Bool.not (A.accept ((complement A).runFrom A.start word)) =
    Bool.not (A.accept (A.runFrom A.start word))
  rw [complement_runFrom]

/-- Run two finite-state machines synchronously and combine their answers. -/
def product (combine : Bool → Bool → Bool) (A B : BoolDFA) : BoolDFA where
  State := A.State × B.State
  start := (A.start, B.start)
  transition state bit := (A.transition state.1 bit, B.transition state.2 bit)
  accept state := combine (A.accept state.1) (B.accept state.2)

@[simp] theorem product_runFrom (combine : Bool → Bool → Bool) (A B : BoolDFA)
    (left : A.State) (right : B.State) (word : List Bool) :
    ((product combine A B).runFrom (left, right) word) =
      (A.runFrom left word, B.runFrom right word) := by
  induction word generalizing left right with
  | nil => rfl
  | cons bit word ih => exact ih (A.transition left bit) (B.transition right bit)

@[simp] theorem product_recognizes (combine : Bool → Bool → Bool) (A B : BoolDFA)
    (word : List Bool) :
    (product combine A B).recognizes word = combine (A.recognizes word) (B.recognizes word) := by
  change combine
      (A.accept (((product combine A B).runFrom (A.start, B.start) word).1))
      (B.accept (((product combine A B).runFrom (A.start, B.start) word).2)) = _
  rw [product_runFrom]
  rfl

/-- Synchronous conjunction of two finite-state predicates. -/
def conjunction (A B : BoolDFA) : BoolDFA := product (· && ·) A B

/-- Synchronous disjunction of two finite-state predicates. -/
def disjunction (A B : BoolDFA) : BoolDFA := product (· || ·) A B

@[simp] theorem conjunction_recognizes (A B : BoolDFA) (word : List Bool) :
    (conjunction A B).recognizes word = (A.recognizes word && B.recognizes word) := by
  simp [conjunction]

@[simp] theorem disjunction_recognizes (A B : BoolDFA) (word : List Bool) :
    (disjunction A B).recognizes word = (A.recognizes word || B.recognizes word) := by
  simp [disjunction]

/-- Negation is witnessed by an actual fixed finite TM with the same exact
`length + 1` bound. -/
def complementComputableInTime (A : BoolDFA) :
    TM2ComputableInTime id Computability.encodeBool
      (fun word => !A.recognizes word) := by
  let base := A.complement.computableInTime
  exact { base with
    outputsFun := by
      intro word
      simpa only [complement_recognizes] using base.outputsFun word }

/-- Conjunction is witnessed by one synchronous product TM, hence still costs
exactly `length + 1` steps. -/
def conjunctionComputableInTime (A B : BoolDFA) :
    TM2ComputableInTime id Computability.encodeBool
      (fun word => A.recognizes word && B.recognizes word) := by
  let base := (conjunction A B).computableInTime
  exact { base with
    outputsFun := by
      intro word
      simpa only [conjunction_recognizes] using base.outputsFun word }

/-- Disjunction is witnessed by one synchronous product TM, hence still costs
exactly `length + 1` steps. -/
def disjunctionComputableInTime (A B : BoolDFA) :
    TM2ComputableInTime id Computability.encodeBool
      (fun word => A.recognizes word || B.recognizes word) := by
  let base := (disjunction A B).computableInTime
  exact { base with
    outputsFun := by
      intro word
      simpa only [disjunction_recognizes] using base.outputsFun word }

/-- Encoded predicates recognized by finite-state scanners are closed under
negation with a genuine linear-time finite-machine witness. -/
theorem complementComputableInLinearQueryTime {X : Type} (encoding : X → List Bool)
    (answer : X → Bool) (A : BoolDFA)
    (correct : ∀ x, A.recognizes (encoding x) = answer x) :
    ComputableInLinearQueryTime encoding (fun x => !answer x) := by
  apply A.complement.computableInLinearQueryTimeOfCorrect
  intro x
  simp [correct x]

/-- Encoded finite-state predicates are closed under conjunction. -/
theorem conjunctionComputableInLinearQueryTime {X : Type} (encoding : X → List Bool)
    (left right : X → Bool) (A B : BoolDFA)
    (left_correct : ∀ x, A.recognizes (encoding x) = left x)
    (right_correct : ∀ x, B.recognizes (encoding x) = right x) :
    ComputableInLinearQueryTime encoding (fun x => left x && right x) := by
  apply (conjunction A B).computableInLinearQueryTimeOfCorrect
  intro x
  simp [left_correct x, right_correct x]

/-- Encoded finite-state predicates are closed under disjunction. -/
theorem disjunctionComputableInLinearQueryTime {X : Type} (encoding : X → List Bool)
    (left right : X → Bool) (A B : BoolDFA)
    (left_correct : ∀ x, A.recognizes (encoding x) = left x)
    (right_correct : ∀ x, B.recognizes (encoding x) = right x) :
    ComputableInLinearQueryTime encoding (fun x => left x || right x) := by
  apply (disjunction A B).computableInLinearQueryTimeOfCorrect
  intro x
  simp [left_correct x, right_correct x]

end RV.Extensions.UniformTC0.Model.Timed.BoolDFA
