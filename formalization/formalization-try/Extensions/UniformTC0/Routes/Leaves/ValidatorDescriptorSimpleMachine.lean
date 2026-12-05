module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorWireAddressExpr
public import Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptor
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorSimpleMachine

open Model Machines
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Machines.NumericExpression
open RV.Extensions.UniformTC0.Routes.Leaves

noncomputable section

/-- Runtime record: dyadic capacity, constructor tag, relation/time/row
coordinates, and the selected child slot. -/
structure Query where
  level : Nat
  tag : Nat
  relation : Nat
  first : Nat
  second : Nat
  slot : Nat

def values (q : Query) : Fin 6 → Nat :=
  ![2^q.level, q.tag, q.relation, q.first, q.second, q.slot]

def encoding (q : Query) : List Bool := RecordProjection.encodeRecord (values q)

abbrev E := Expr 6 1

def field (i : Fin 6) : E := .field i
def tag : E := field 1
def relation : E := field 2
def first : E := field 3
def second : E := field 4
def slot : E := field 5

def onTag (code : Nat) (yes no : E) : E :=
  .ifEqual tag (.literal code) yes no

def childTag : E :=
  onTag 0 (.ifEqual slot (.literal 0) (.literal 1) (.literal 2)) <|
  onTag 1 (.literal 4) <|
  onTag 2 (.literal 3) <|
  onTag 3 (.literal 4) <|
  onTag 5 (.literal 6) <|
  onTag 7 (.literal 8) <|
  onTag 8 (.literal 9) <|
  onTag 9 (.literal 10) <|
  onTag 10 (.ifEqual slot (.literal 0) (.literal 11) (.literal 6)) <|
  onTag 11 (.literal 12) <|
  onTag 13 (.literal 14) <|
  onTag 14 (.ifEqual slot (.literal 0) (.literal 4) (.literal 6)) tag

def childRelation : E :=
  onTag 7 slot <|
  onTag 10 (.ifEqual slot (.literal 0) relation (.literal 0)) relation

def childFirst : E :=
  onTag 1 slot <|
  onTag 3 slot <|
  onTag 5 slot <|
  onTag 8 slot <|
  onTag 13 slot first

def childSecond : E :=
  onTag 9 slot <|
  onTag 10 (.ifEqual slot (.literal 0) second (.literal 0)) second

/-- Canonical descriptor record emitted for the selected child. -/
def childRecord : Fin 5 → E :=
  ![childTag, childRelation, childFirst, childSecond, .literal 0]

def environment : NumericExpression.Environment encoding 6 1 where
  value := fun i q => values q i
  exponent := fun _ q => q.level
  valueMachine := fun i => (RecordProjection.witness i).reindex encoding values
    (by intro q; rfl)
  powerMachine := fun _ =>
    let P := (RecordProjection.witness (0 : Fin 6)).reindex encoding values
      (by intro q; rfl)
    P.outputCongr Computability.encodeNat (fun q : Query => 2^q.level)
      (by intro q; rfl)

/-- Actual finite-machine compilation of one descriptor transition. -/
def witness : WordLinearWitness encoding RecordProjection.encodeRecord
    (fun q i => (environment.evaluate (childRecord i)) q) :=
  environment.compileRecord 5 childRecord

/-- Numeric encoding of the finite simple descriptor constructors. -/
def code {σ : Vocabulary} {n N : Nat} :
    ValidatorDescriptorSimple.Node σ n N → Fin 4 → Nat
  | .uniqueRoot => ![0,0,0,0]
  | .uniqueAtLeast => ![1,0,0,0]
  | .uniqueAtMostNeg => ![2,0,0,0]
  | .uniqueAtMost => ![3,0,0,0]
  | .queryInput i => ![4,0,i.val,0]
  | .nonemptyRoot => ![5,0,0,0]
  | .timestampInput i => ![6,0,i.val,0]
  | .rowRel => ![7,0,0,0]
  | .rowI ri => ![8,ri.val,0,0]
  | .rowJ ri i => ![9,ri.val,i.val,0]
  | .rowAt ri i j => ![10,ri.val,i.val,j.val]
  | .rowPresenceNeg ri i j => ![11,ri.val,i.val,j.val]
  | .rowPresence ri i j => ![12,ri.val,i.val,j.val]
  | .activeRoot => ![13,0,0,0]
  | .activeAt i => ![14,0,i.val,0]

def queryOf {σ : Vocabulary} {n k : Nat}
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k)) (s : Nat) : Query where
  level := k
  tag := code d 0
  relation := code d 1
  first := code d 2
  second := code d 3
  slot := s

/-- For every legal child, the compiled expression record is exactly the
canonical code of the selected child descriptor. -/
theorem evaluate_childRecord {σ : Vocabulary} {n k : Nat}
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k))
    (s : Fin (ValidatorDescriptorSimple.arity d)) (i : Fin 4) :
    (environment.evaluate (childRecord (Fin.castSucc i)) (queryOf d s.val)) =
      code (ValidatorDescriptorSimple.children d s) i := by
  cases d <;> simp [ValidatorDescriptorSimple.arity, Layout.capacity] at s
  all_goals try { fin_cases s }
  all_goals fin_cases i <;>
    simp [environment, childRecord, childTag, childRelation, childFirst, childSecond,
      onTag, tag, relation, first, second, slot, field, values, queryOf, code,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      ValidatorDescriptorSimple.children]
  all_goals fin_cases s <;> rfl

/-- The fifth output field is fixed padding zero. -/
@[simp] theorem evaluate_childRecord_padding (q : Query) :
    environment.evaluate (childRecord 4) q = 0 := by
  simp [environment, childRecord, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval]


/-- Actual numeric arity and cutoff tables for every simple constructor. -/
def arityExpr (relationCount : Nat) : E :=
  onTag 0 (.literal 2) <|
  onTag 1 (.power 0) <| onTag 2 (.literal 1) <| onTag 3 (.power 0) <|
  onTag 4 (.literal 0) <| onTag 5 (.power 0) <| onTag 6 (.literal 0) <|
  onTag 7 (.literal relationCount) <| onTag 8 (.power 0) <|
  onTag 9 (.power 0) <| onTag 10 (.literal 2) <| onTag 11 (.literal 1) <|
  onTag 12 (.literal 0) <| onTag 13 (.power 0) <| onTag 14 (.literal 2) (.literal 0)

def cutoffExpr (relationCount : Nat) : E :=
  onTag 0 (.literal 2) <|
  onTag 1 (.literal 1) <| onTag 2 (.literal 0) <| onTag 3 (.literal 2) <|
  onTag 4 (.literal 0) <| onTag 5 (.literal 1) <| onTag 6 (.literal 0) <|
  onTag 7 (.literal relationCount) <| onTag 8 (.power 0) <|
  onTag 9 (.power 0) <| onTag 10 (.literal 1) <| onTag 11 (.literal 0) <|
  onTag 12 (.literal 0) <| onTag 13 (.literal 1) <| onTag 14 (.literal 2) (.literal 0)

def arityWitness (relationCount : Nat) :
    WordLinearWitness encoding Computability.encodeNat
      (environment.evaluate (arityExpr relationCount)) :=
  environment.compile (arityExpr relationCount)

def cutoffWitness (relationCount : Nat) :
    WordLinearWitness encoding Computability.encodeNat
      (environment.evaluate (cutoffExpr relationCount)) :=
  environment.compile (cutoffExpr relationCount)

@[simp] theorem evaluate_arityExpr {σ : Vocabulary} {n k : Nat}
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k)) (s : Nat) :
    environment.evaluate (arityExpr (Fintype.card σ.Rel)) (queryOf d s) =
      ValidatorDescriptorSimple.arity d := by
  cases d <;> simp [environment, arityExpr, onTag, tag, field, values, queryOf,
    code, NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    ValidatorDescriptorSimple.arity, Layout.capacity]

@[simp] theorem evaluate_cutoffExpr {σ : Vocabulary} {n k : Nat}
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k)) (s : Nat) :
    environment.evaluate (cutoffExpr (Fintype.card σ.Rel)) (queryOf d s) =
      ValidatorDescriptorSimple.cutoff d := by
  cases d <;> simp [environment, cutoffExpr, onTag, tag, field, values, queryOf,
    code, NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    ValidatorDescriptorSimple.cutoff, Layout.capacity]


/-- Exact rectangular input-wire rank for terminal constructors. -/
def inputIndexExpr (relationSlots argumentSlots variableSlots : Nat) : E :=
  let addressTag := onTag 4 (.literal 4) <| onTag 6 (.literal 0) <|
    onTag 12 (.literal 2) (.literal 0)
  let addressTime := onTag 4 first <| onTag 6 first <| onTag 12 first (.literal 0)
  let addressRelation := onTag 12 relation (.literal 0)
  let addressRow := onTag 12 second (.literal 0)
  ValidatorWireAddressExpr.rank relationSlots argumentSlots variableSlots 0
    addressTag addressTime addressRelation addressRow (.literal 0) (.literal 0)
    (.literal 0) (.literal 0)

def inputIndexWitness (relationSlots argumentSlots variableSlots : Nat) :
    WordLinearWitness encoding Computability.encodeNat
      (environment.evaluate (inputIndexExpr relationSlots argumentSlots variableSlots)) :=
  environment.compile (inputIndexExpr relationSlots argumentSlots variableSlots)

def inputIndexNode {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ValidatorDescriptorSimple.Node σ n (Layout.capacity k) → Nat
  | .queryInput i => (Layout.rank (Layout.wireAddress (n := n) (k := k) order (.inr (.inr (.inr i))))).val
  | .timestampInput i => (Layout.rank (Layout.wireAddress (n := n) (k := k) order (.inl i))).val
  | .rowPresence ri i j =>
      (Layout.rank (Layout.wireAddress (n := n) (k := k) order (.inr (.inr (.inl ⟨order ri, i, j⟩))))).val
  | _ => 0

set_option maxHeartbeats 500000 in
@[simp] theorem evaluate_inputIndexExpr {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k)) (s : Nat) :
    environment.evaluate (inputIndexExpr (Layout.relationSlots σ)
      (Layout.argumentSlots σ) (Layout.variableSlots n)) (queryOf d s) =
      inputIndexNode order d := by
  cases d <;> simp [environment, inputIndexExpr, inputIndexNode,
    ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
    onTag, tag, relation, first, second, field, values, queryOf, code,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    Layout.rank_val, Layout.wireAddress, Layout.baseAddress,
    Layout.relationIndex, Layout.capacity]
  all_goals simp [Layout.zRelation, Layout.zCapacity, Layout.zArgument, Layout.zVariable]
  all_goals ring

/-- Same-width state record for repeated bounded descent: preserve the dyadic
capacity, install the selected child code, and consume the child slot. -/
def nextRecord : Fin 6 → E :=
  ![.power 0, childTag, childRelation, childFirst, childSecond, .literal 0]

def stepWitness : WordLinearWitness encoding RecordProjection.encodeRecord
    (fun q i => environment.evaluate (nextRecord i) q) :=
  environment.compileRecord 6 nextRecord

theorem evaluate_nextRecord {σ : Vocabulary} {n k : Nat}
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k))
    (s : Fin (ValidatorDescriptorSimple.arity d)) (i : Fin 6) :
    environment.evaluate (nextRecord i) (queryOf d s.val) =
      values (queryOf (ValidatorDescriptorSimple.children d s) 0) i := by
  fin_cases i
  · simp [environment, nextRecord, values, queryOf,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval]
  · simpa [nextRecord, childRecord, values, queryOf] using evaluate_childRecord d s (0 : Fin 4)
  · simpa [nextRecord, childRecord, values, queryOf] using evaluate_childRecord d s (1 : Fin 4)
  · simpa [nextRecord, childRecord, values, queryOf] using evaluate_childRecord d s (2 : Fin 4)
  · simpa [nextRecord, childRecord, values, queryOf] using evaluate_childRecord d s (3 : Fin 4)
  · simp [environment, nextRecord, values, queryOf,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval]


def kindTagExpr : E :=
  onTag 4 (.literal 0) <| onTag 6 (.literal 0) <| onTag 12 (.literal 0) <|
  onTag 2 (.literal 2) <| onTag 11 (.literal 2) (.literal 3)

def kindTagNode {σ : Vocabulary} {n N : Nat} :
    ValidatorDescriptorSimple.Node σ n N → Nat
  | .queryInput _ | .timestampInput _ | .rowPresence _ _ _ => 0
  | .uniqueAtMostNeg | .rowPresenceNeg _ _ _ => 2
  | _ => 3

@[simp] theorem evaluate_kindTagExpr {σ : Vocabulary} {n k : Nat}
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k)) (s : Nat) :
    environment.evaluate kindTagExpr (queryOf d s) = kindTagNode d := by
  cases d <;> simp [environment, kindTagExpr, kindTagNode, onTag, tag, field,
    values, queryOf, code, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval]

/-- Numeric tag and constant-bit metadata, both backed by actual machines. -/
def constructorTagWitness : WordLinearWitness encoding Computability.encodeNat
    (environment.evaluate tag) := environment.compile tag

def tagWitness : WordLinearWitness encoding Computability.encodeNat
    (environment.evaluate kindTagExpr) := environment.compile kindTagExpr

def constBitExpr : E := .literal 0

def constBitWitness : WordLinearWitness encoding Computability.encodeNat
    (environment.evaluate constBitExpr) := environment.compile constBitExpr

/-- Total child step: invalid slots leave the full state unchanged. -/
def totalNextRecord (relationCount : Nat) (i : Fin 6) : E :=
  .ifLess slot (arityExpr relationCount) (nextRecord i) (field i)

def totalStepWitness (relationCount : Nat) :
    WordLinearWitness encoding RecordProjection.encodeRecord
      (fun q i => environment.evaluate (totalNextRecord relationCount i) q) :=
  environment.compileRecord 6 (totalNextRecord relationCount)

@[simp] theorem evaluate_totalNextRecord {σ : Vocabulary} {n k : Nat}
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k))
    (s : Fin (ValidatorDescriptorSimple.arity d)) (i : Fin 6) :
    environment.evaluate (totalNextRecord (Fintype.card σ.Rel) i) (queryOf d s.val) =
      environment.evaluate (nextRecord i) (queryOf d s.val) := by
  unfold totalNextRecord
  change (if environment.evaluate slot (queryOf d s.val) <
      environment.evaluate (arityExpr (Fintype.card σ.Rel)) (queryOf d s.val) then _ else _) = _
  rw [evaluate_arityExpr]
  simp [environment, slot, queryOf, values, field, s.isLt,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval]

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorSimpleMachine
