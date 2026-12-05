module

public import Extensions.UniformTC0.Routes.Arithmetic.WordComparisonDescriptor
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.WordComparisonMachine

open RV.Extensions
open WordComparisonDescriptor
open Machines Machines.NumericExpression

noncomputable section

/-- Numeric constructor codes, side bit, and bit position. -/
def code : Node w → Fin 3 → Nat
  | .equal => ![0,0,0]
  | .less => ![1,0,0]
  | .lessAt i => ![2,0,i.val]
  | .differing i => ![3,0,i.val]
  | .higher i => ![4,0,i.val]
  | .equalAt i => ![5,0,i.val]
  | .positivePair i => ![6,0,i.val]
  | .negativePair i => ![7,0,i.val]
  | .negated s i => ![8,if s then 1 else 0,i.val]
  | .input s i => ![9,if s then 1 else 0,i.val]
  | .truth => ![10,0,0]

/-- Width and all coordinates are read from the tape; no semantic index is
available to the transition machine. -/
def record (d : Node w) (slot : Nat) : Fin 5 → Nat :=
  ![w, code d 0, code d 1, code d 2, slot]

abbrev E := Expr 5 0

def onTag (t : Nat) (yes no : E) : E :=
  .ifEqual (.field 1) (.literal t) yes no

def onFirst (yes no : E) : E := .ifEqual (.field 4) (.literal 0) yes no

def childTag : E :=
  onTag 0 (.literal 5) <|
  onTag 1 (.literal 2) <|
  onTag 2 (onFirst (.literal 3) (.literal 4)) <|
  onTag 3 (onFirst (.literal 8) (.literal 9)) <|
  onTag 4 (.ifLess (.field 3) (.field 4) (.literal 5) (.literal 10)) <|
  onTag 5 (onFirst (.literal 6) (.literal 7)) <|
  onTag 6 (.literal 9) <|
  onTag 7 (.literal 8) <|
  onTag 8 (.literal 9) (.literal 10)

def childSide : E :=
  onTag 3 (onFirst (.literal 0) (.literal 1)) <|
  onTag 6 (onFirst (.literal 0) (.literal 1)) <|
  onTag 7 (onFirst (.literal 0) (.literal 1)) <|
  onTag 8 (.field 2) (.literal 0)

def childIndex : E :=
  onTag 0 (.field 4) <|
  onTag 1 (.field 4) <|
  onTag 4 (.ifLess (.field 3) (.field 4) (.field 4) (.literal 0)) <|
  onTag 9 (.literal 0) <|
  onTag 10 (.literal 0) (.field 3)

/-- Retain the width and reset the selected slot; a caller supplies the next
path digit through a further fixed record construction. -/
def childRecord : Fin 5 → E :=
  ![.field 0,childTag,childSide,childIndex,.literal 0]

def arityExpr : E :=
  onTag 0 (.field 0) <| onTag 1 (.field 0) <|
  onTag 4 (.field 0) <| onTag 8 (.literal 1) <|
  onTag 9 (.literal 0) <| onTag 10 (.literal 0) (.literal 2)

def cutoffExpr : E :=
  onTag 0 (.field 0) <| onTag 4 (.field 0) <|
  onTag 1 (.literal 1) <| onTag 5 (.literal 1) <|
  onTag 8 (.literal 0) <| onTag 9 (.literal 0) <|
  onTag 10 (.literal 0) (.literal 2)

/-- Tag codes here describe the circuit constructor: input 0, constant 1,
negation 2 and threshold 3. -/
def kindExpr : E :=
  onTag 9 (.literal 0) <| onTag 10 (.literal 1) <|
  onTag 8 (.literal 2) (.literal 3)

def inputIndexExpr : E :=
  .ifEqual (.field 2) (.literal 0) (.field 3) (.add (.field 0) (.field 3))

def legal : Predicate 5 0 := .less (.field 4) arityExpr

def environment : Environment (RecordProjection.encodeRecord (n := 5)) 5 0 where
  value := fun i x => x i
  exponent := Fin.elim0
  valueMachine := fun i => RecordProjection.witness i
  powerMachine := fun i => Fin.elim0 i

def stepWitness : WordLinearWitness RecordProjection.encodeRecord
    RecordProjection.encodeRecord (fun x i => environment.evaluate (childRecord i) x) :=
  environment.compileRecord 5 childRecord

def legalWitness : BoolLinearWitness RecordProjection.encodeRecord
    (environment.evaluatePredicate legal) := environment.compilePredicate legal

def arityWitness : WordLinearWitness RecordProjection.encodeRecord Computability.encodeNat
    (environment.evaluate arityExpr) := environment.compile arityExpr

def cutoffWitness : WordLinearWitness RecordProjection.encodeRecord Computability.encodeNat
    (environment.evaluate cutoffExpr) := environment.compile cutoffExpr

def kindWitness : WordLinearWitness RecordProjection.encodeRecord Computability.encodeNat
    (environment.evaluate kindExpr) := environment.compile kindExpr

def inputIndexWitness : WordLinearWitness RecordProjection.encodeRecord Computability.encodeNat
    (environment.evaluate inputIndexExpr) := environment.compile inputIndexExpr

@[simp] theorem evaluate_arity (d : Node w) (slot : Nat) :
    environment.evaluate arityExpr (record d slot) = arity d := by
  cases d <;> simp [Environment.evaluate, environment, Expr.eval, arityExpr,
    onTag, record, code, arity]

@[simp] theorem evaluate_cutoff (d : Node w) (slot : Nat) :
    environment.evaluate cutoffExpr (record d slot) = cutoff d := by
  cases d <;> simp [Environment.evaluate, environment, Expr.eval, cutoffExpr,
    onTag, record, code, cutoff]

@[simp] theorem evaluate_legal (d : Node w) (slot : Nat) :
    environment.evaluatePredicate legal (record d slot) = decide (slot < arity d) := by
  change decide (slot < environment.evaluate arityExpr (record d slot)) = _
  rw [evaluate_arity]

/-- Every accepted numeric transition emits exactly the selected semantic
child, including the canonical zero fields and width preservation. -/
theorem evaluate_childRecord (d : Node w) (slot : Fin (arity d)) :
    (fun i => environment.evaluate (childRecord i) (record d slot.val)) =
      record (children d slot) 0 := by
  cases d with
  | equal =>
    funext i; fin_cases i <;>
      simp [Environment.evaluate, environment, Expr.eval, childRecord, childTag,
        childSide, childIndex, onTag, onFirst, record, code, children]
  | less =>
    funext i; fin_cases i <;>
      simp [Environment.evaluate, environment, Expr.eval, childRecord, childTag,
        childSide, childIndex, onTag, onFirst, record, code, children]
  | higher j =>
    by_cases h : j.val < slot.val <;>
      simp [children, h] <;> funext i <;> fin_cases i <;>
      simp [Environment.evaluate, environment, Expr.eval, childRecord, childTag,
        childSide, childIndex, onTag, onFirst, record, code, h]
  | lessAt j | differing j | equalAt j | positivePair j | negativePair j =>
    fin_cases slot <;> funext i <;> fin_cases i <;>
      simp [Environment.evaluate, environment, Expr.eval, childRecord, childTag,
        childSide, childIndex, onTag, onFirst, record, code, children] <;> rfl
  | negated s j =>
    funext i; fin_cases i <;>
      simp [Environment.evaluate, environment, Expr.eval, childRecord, childTag,
        childSide, childIndex, onTag, onFirst, record, code, children]
  | input s j => exact Fin.elim0 slot
  | truth => exact Fin.elim0 slot

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.WordComparisonMachine
