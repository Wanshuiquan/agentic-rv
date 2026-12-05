module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorWireAddressExpr
public import Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorAllCells
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorAllCellsMachine

open Model Machines
open Structured
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Machines.NumericExpression
open RV.Extensions.UniformTC0.Routes.Leaves

noncomputable section

/-- A canonical finite numeric description of an `allCells` node.  The
`relationArity` field is part of the fixed-vocabulary relation table entry;
it makes the padded argument branch an ordinary numeric comparison. -/
structure Query where
  level : Nat
  tag : Nat
  relation : Nat
  first : Nat
  second : Nat
  argument : Nat
  cellKind : Nat
  variableIndex : Nat
  bit : Nat
  slot : Nat
  relationArity : Nat

def values (q : Query) : Fin 11 → Nat :=
  ![2^q.level, q.tag, q.relation, q.first, q.second, q.argument,
    q.cellKind, q.variableIndex, q.bit, q.slot, q.relationArity]

def encoding (q : Query) : List Bool := RecordProjection.encodeRecord (values q)

abbrev E := Expr 11 1

def field (i : Fin 11) : E := .field i
def tag : E := field 1
def relation : E := field 2
def first : E := field 3
def second : E := field 4
def argument : E := field 5
def cellKind : E := field 6
def variableIndex : E := field 7
def bit : E := field 8
def slot : E := field 9
def relationArity : E := field 10

def onTag (code : Nat) (yes no : E) : E :=
  .ifEqual tag (.literal code) yes no

def validArgument : E := .ifLess slot relationArity (.literal 1) (.literal 0)

def childTag : E :=
  onTag 0 (.ifEqual slot (.literal 0) (.literal 2) (.literal 1)) <|
  onTag 1 (.ifEqual slot (.literal 0) (.literal 3) (.literal 7)) <|
  onTag 2 (.literal 8) <|
  onTag 3 (.literal 4) <|
  onTag 4 (.literal 5) <|
  onTag 5 (.literal 6) <|
  onTag 6 (.ifLess slot relationArity (.literal 8) (.literal 16)) <|
  onTag 7 (.literal 8) <|
  onTag 8 (.ifEqual slot (.literal 0) (.literal 9) (.literal 11)) <|
  onTag 9 (.literal 10) <|
  onTag 11 (.ifEqual slot (.literal 0) (.literal 12) (.literal 14)) <|
  onTag 12 (.literal 13) <|
  onTag 14 (.literal 15) tag

def zeroUnlessValid (x : E) : E :=
  onTag 6 (.ifLess slot relationArity x (.literal 0)) x

def childRelation : E := zeroUnlessValid <|
  onTag 3 slot relation

def childFirst : E := zeroUnlessValid <|
  onTag 2 slot <| onTag 4 slot first

def childSecond : E := zeroUnlessValid <|
  onTag 5 slot second

def childArgument : E := zeroUnlessValid <|
  onTag 6 slot argument

def childCellKind : E := zeroUnlessValid <|
  onTag 2 (.literal 0) <| onTag 6 (.literal 1) <| onTag 7 (.literal 2) cellKind

def childVariable : E := zeroUnlessValid <|
  onTag 7 slot variableIndex

def childBit : E := zeroUnlessValid <|
  onTag 9 slot <| onTag 14 slot bit

/-- Canonical code of the selected child, plus fixed zero padding. -/
def childRecord : Fin 9 → E :=
  ![childTag, childRelation, childFirst, childSecond, childArgument,
    childCellKind, childVariable, childBit, .literal 0]

def environment : NumericExpression.Environment encoding 11 1 where
  value := fun i q => values q i
  exponent := fun _ q => q.level
  valueMachine := fun i => (RecordProjection.witness i).reindex encoding values
    (by intro q; rfl)
  powerMachine := fun _ =>
    let P := (RecordProjection.witness (0 : Fin 11)).reindex encoding values
      (by intro q; rfl)
    P.outputCongr Computability.encodeNat (fun q : Query => 2^q.level)
      (by intro q; rfl)

/-- Actual clean finite-machine compilation of an `allCells` transition. -/
def witness : WordLinearWitness encoding RecordProjection.encodeRecord
    (fun q i => environment.evaluate (childRecord i) q) :=
  environment.compileRecord 9 childRecord

def cellCode {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    RatCell σ n N → Fin 7 → Nat
  | .inl i => ![0, 0, i.val, 0, 0, 0, 0]
  | .inr (.inl ⟨r, i, j, a⟩) =>
      ![↑(order.symm r), 1, i.val, j.val, a.val, 0, 0]
  | .inr (.inr v) => ![0, 2, 0, 0, 0, v.val, 0]

/-- Numeric encoding of every constructor and every direct-input coordinate. -/
def code {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ValidatorDescriptorAllCells.Node σ n N → Fin 8 → Nat
  | .root => ![0,0,0,0,0,0,0,0]
  | .rest => ![1,0,0,0,0,0,0,0]
  | .timestamps => ![2,0,0,0,0,0,0,0]
  | .relations => ![3,0,0,0,0,0,0,0]
  | .relationI ri => ![4,ri.val,0,0,0,0,0,0]
  | .relationJ ri i => ![5,ri.val,i.val,0,0,0,0,0]
  | .relationArg ri i j => ![6,ri.val,i.val,j.val,0,0,0,0]
  | .free => ![7,0,0,0,0,0,0,0]
  | .cell c => ![8, cellCode order c 0, cellCode order c 2, cellCode order c 3,
      cellCode order c 4, cellCode order c 1, cellCode order c 5, cellCode order c 6]
  | .denomOr c => ![9, cellCode order c 0, cellCode order c 2, cellCode order c 3,
      cellCode order c 4, cellCode order c 1, cellCode order c 5, cellCode order c 6]
  | .denomInput c b => ![10, cellCode order c 0, cellCode order c 2, cellCode order c 3,
      cellCode order c 4, cellCode order c 1, cellCode order c 5, b.val]
  | .signOr c => ![11, cellCode order c 0, cellCode order c 2, cellCode order c 3,
      cellCode order c 4, cellCode order c 1, cellCode order c 5, cellCode order c 6]
  | .signNeg c => ![12, cellCode order c 0, cellCode order c 2, cellCode order c 3,
      cellCode order c 4, cellCode order c 1, cellCode order c 5, cellCode order c 6]
  | .signInput c => ![13, cellCode order c 0, cellCode order c 2, cellCode order c 3,
      cellCode order c 4, cellCode order c 1, cellCode order c 5, cellCode order c 6]
  | .numeratorOr c => ![14, cellCode order c 0, cellCode order c 2, cellCode order c 3,
      cellCode order c 4, cellCode order c 1, cellCode order c 5, cellCode order c 6]
  | .numeratorInput c b => ![15, cellCode order c 0, cellCode order c 2, cellCode order c 3,
      cellCode order c 4, cellCode order c 1, cellCode order c 5, b.val]
  | .trueLeaf => ![16,0,0,0,0,0,0,0]

def relationArityOf {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ValidatorDescriptorAllCells.Node σ n N → Nat
  | .relationI ri | .relationJ ri _ | .relationArg ri _ _ => σ.arity (order ri)
  | _ => 0

/-- The `relations` node carries the fixed table entry for its selected child;
subsequent relation-loop nodes retain it until the cell node is reached. -/
def queryRelationArity {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n N) (selected : Nat) : Nat :=
  match d with
  | .relations => if h : selected < Fintype.card σ.Rel then
      σ.arity (order ⟨selected, h⟩) else 0
  | _ => relationArityOf order d

def queryOf {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k)) (s : Nat) : Query where
  level := k
  tag := code order d 0
  relation := code order d 1
  first := code order d 2
  second := code order d 3
  argument := code order d 4
  cellKind := code order d 5
  variableIndex := code order d 6
  bit := code order d 7
  slot := s
  relationArity := queryRelationArity order d s


/-- Canonical state between steps.  Selection of the next child subsequently
fills `slot` and, only at the relation-table node, its fixed arity entry. -/
def stateOf {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k)) : Query where
  level := k
  tag := code order d 0
  relation := code order d 1
  first := code order d 2
  second := code order d 3
  argument := code order d 4
  cellKind := code order d 5
  variableIndex := code order d 6
  bit := code order d 7
  slot := 0
  relationArity := relationArityOf order d



/-- Actual numeric constructor metadata used by the generic fixed-dyadic query
lifting layer. -/
def arityExpr (relationCount variableCount argumentCount : Nat) : E :=
  onTag 0 (.literal 2) <| onTag 1 (.literal 2) <| onTag 2 (.power 0) <|
  onTag 3 (.literal relationCount) <| onTag 4 (.power 0) <| onTag 5 (.power 0) <|
  onTag 6 (.literal argumentCount) <| onTag 7 (.literal variableCount) <|
  onTag 8 (.literal 2) <| onTag 9 (.power 0) <| onTag 10 (.literal 0) <|
  onTag 11 (.literal 2) <| onTag 12 (.literal 1) <| onTag 13 (.literal 0) <|
  onTag 14 (.power 0) <| onTag 15 (.literal 0) <| onTag 16 (.literal 0) (.literal 0)

def cutoffExpr (relationCount variableCount argumentCount : Nat) : E :=
  onTag 0 (.literal 2) <| onTag 1 (.literal 2) <| onTag 2 (.power 0) <|
  onTag 3 (.literal relationCount) <| onTag 4 (.power 0) <| onTag 5 (.power 0) <|
  onTag 6 (.literal argumentCount) <| onTag 7 (.literal variableCount) <|
  onTag 8 (.literal 2) <| onTag 9 (.literal 1) <| onTag 10 (.literal 0) <|
  onTag 11 (.literal 1) <| onTag 12 (.literal 0) <| onTag 13 (.literal 0) <|
  onTag 14 (.literal 1) <| onTag 15 (.literal 0) <| onTag 16 (.literal 0) (.literal 0)

def arityWitness (relationCount variableCount argumentCount : Nat) :
    WordLinearWitness encoding Computability.encodeNat
      (environment.evaluate (arityExpr relationCount variableCount argumentCount)) :=
  environment.compile (arityExpr relationCount variableCount argumentCount)

def cutoffWitness (relationCount variableCount argumentCount : Nat) :
    WordLinearWitness encoding Computability.encodeNat
      (environment.evaluate (cutoffExpr relationCount variableCount argumentCount)) :=
  environment.compile (cutoffExpr relationCount variableCount argumentCount)

@[simp] theorem evaluate_arityExpr {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k)) (s : Nat) :
    environment.evaluate (arityExpr (Fintype.card σ.Rel) n (Layout.argumentSlots σ))
      (queryOf order d s) = ValidatorDescriptorAllCells.arity d := by
  cases d <;> simp [environment, arityExpr, onTag, tag, field, values, queryOf,
    queryRelationArity, relationArityOf, code, cellCode,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    ValidatorDescriptorAllCells.arity, Layout.capacity]

@[simp] theorem evaluate_cutoffExpr {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k)) (s : Nat) :
    environment.evaluate (cutoffExpr (Fintype.card σ.Rel) n (Layout.argumentSlots σ))
      (queryOf order d s) = ValidatorDescriptorAllCells.cutoff d := by
  cases d <;> simp [environment, cutoffExpr, onTag, tag, field, values, queryOf,
    queryRelationArity, relationArityOf, code, cellCode,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    ValidatorDescriptorAllCells.cutoff, Layout.capacity]


/-- Exact rectangular input-wire rank for denominator, sign, and numerator
terminal constructors. -/
def inputIndexExpr (relationSlots argumentSlots variableSlots : Nat) : E :=
  let addressTag := .ifEqual cellKind (.literal 0) (.literal 1) <|
    .ifEqual cellKind (.literal 1) (.literal 3) (.literal 5)
  let addressTime := .ifEqual cellKind (.literal 2) (.literal 0) first
  let addressRelation := .ifEqual cellKind (.literal 1) relation (.literal 0)
  let addressRow := .ifEqual cellKind (.literal 1) second (.literal 0)
  let addressArgument := .ifEqual cellKind (.literal 1) argument (.literal 0)
  let addressPart := onTag 10 (.literal 2) <| onTag 15 (.literal 1) (.literal 0)
  let addressBit := onTag 10 bit <| onTag 15 bit (.literal 0)
  let addressFree := .ifEqual cellKind (.literal 2) variableIndex (.literal 0)
  let address := ValidatorWireAddressExpr.rank relationSlots argumentSlots variableSlots 0
    addressTag addressTime addressRelation addressRow addressArgument addressPart
    addressBit addressFree
  onTag 10 address <| onTag 13 address <| onTag 15 address (.literal 0)

def inputIndexWitness (relationSlots argumentSlots variableSlots : Nat) :
    WordLinearWitness encoding Computability.encodeNat
      (environment.evaluate (inputIndexExpr relationSlots argumentSlots variableSlots)) :=
  environment.compile (inputIndexExpr relationSlots argumentSlots variableSlots)

def inputIndexNode {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ValidatorDescriptorAllCells.Node σ n (Layout.capacity k) → Nat
  | .denomInput c b =>
      (Layout.rank (Layout.wireAddress (n := n) (k := k) order
        (.inr (.inl (c, .inr (.inr b)))))).val
  | .signInput c =>
      (Layout.rank (Layout.wireAddress (n := n) (k := k) order
        (.inr (.inl (c, .inl ()))))).val
  | .numeratorInput c b =>
      (Layout.rank (Layout.wireAddress (n := n) (k := k) order
        (.inr (.inl (c, .inr (.inl b)))))).val
  | _ => 0

set_option maxHeartbeats 800000 in
@[simp] theorem evaluate_inputIndexExpr {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k)) (s : Nat) :
    environment.evaluate (inputIndexExpr (Layout.relationSlots σ)
      (Layout.argumentSlots σ) (Layout.variableSlots n)) (queryOf order d s) =
      inputIndexNode order d := by
  cases d
  case denomInput c b =>
    rcases c with i | c
    · simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]
      ring
    · rcases c with rc | v
      · rcases rc with ⟨r, i, j, a⟩
        simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]
        ring
      · simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]
        ring
  case signInput c =>
    rcases c with i | c
    · simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]
      ring
    · rcases c with rc | v
      · rcases rc with ⟨r, i, j, a⟩
        simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]
        ring
      · simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]
        ring
  case numeratorInput c b =>
    rcases c with i | c
    · simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]
      ring
    · rcases c with rc | v
      · rcases rc with ⟨r, i, j, a⟩
        simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]
        ring
      · simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]
        ring
  all_goals simp [environment, inputIndexExpr, inputIndexNode,
      ValidatorWireAddressExpr.rank, ValidatorWireAddressExpr.scale,
      onTag, tag, relation, first, second, argument, cellKind, variableIndex, bit,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.argumentIndex,
      Layout.variableIndex, Layout.capacity, Layout.zRelation, Layout.zCapacity,
      Layout.zArgument, Layout.zVariable]


/-- The fixed relation table entry is consumed after leaving the padded
relation-argument loop. -/
def childRelationArity : E := onTag 6 (.literal 0) relationArity

/-- Same-width state record for repeated bounded descent. -/
def nextRecord : Fin 11 → E :=
  ![.power 0, childTag, childRelation, childFirst, childSecond, childArgument,
    childCellKind, childVariable, childBit, .literal 0, childRelationArity]

def stepWitness : WordLinearWitness encoding RecordProjection.encodeRecord
    (fun q i => environment.evaluate (nextRecord i) q) :=
  environment.compileRecord 11 nextRecord

@[simp] theorem code_relationArg_child {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ri : Fin (Fintype.card σ.Rel)) (i j : Fin N)
    (s : Fin (ValidatorDescriptorAllCells.arity
      (ValidatorDescriptorAllCells.Node.relationArg (n := n) ri i j))) :
    code order (ValidatorDescriptorAllCells.children order
      (.relationArg ri i j) s) =
      if s.val < σ.arity (order ri) then
        ![8, ri.val, i.val, j.val, s.val, 1, 0, 0]
      else ![16,0,0,0,0,0,0,0] := by
  funext x
  by_cases h : s.val < σ.arity (order ri)
  · simp [ValidatorDescriptorAllCells.children, h, code, cellCode]
  · simp [ValidatorDescriptorAllCells.children, h, code, cellCode]

set_option maxHeartbeats 800000 in
/-- For every legal child, the compiled output record is exactly its canonical
constructor and coordinate code, including the padded true branch. -/
theorem evaluate_childRecord {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k))
    (s : Fin (ValidatorDescriptorAllCells.arity d)) (i : Fin 8) :
    environment.evaluate (childRecord (Fin.castSucc i)) (queryOf order d s.val) =
      code order (ValidatorDescriptorAllCells.children order d s) i := by
  cases d
  case relationArg ri ii jj =>
    rw [code_relationArg_child]
    fin_cases i <;> simp [environment, childRecord, childTag, childRelation, childFirst, childSecond,
      childArgument, childCellKind, childVariable, childBit, zeroUnlessValid,
      validArgument, onTag, tag, relation, first, second, argument, cellKind,
      variableIndex, bit, slot, relationArity, field, values, queryOf, relationArityOf, queryRelationArity,
      code, cellCode, NumericExpression.Environment.evaluate,
      NumericExpression.Expr.eval] <;> by_cases h : s.val < σ.arity (order ri) <;> simp [h]
  all_goals simp [ValidatorDescriptorAllCells.arity] at s
  all_goals try { fin_cases s }
  all_goals fin_cases i <;>
    simp [environment, childRecord, childTag, childRelation, childFirst, childSecond,
      childArgument, childCellKind, childVariable, childBit, zeroUnlessValid,
      validArgument, onTag, tag, relation, first, second, argument, cellKind,
      variableIndex, bit, slot, relationArity, field, values, queryOf, relationArityOf, queryRelationArity,
      code, cellCode, NumericExpression.Environment.evaluate,
      NumericExpression.Expr.eval, ValidatorDescriptorAllCells.children]
  all_goals try { fin_cases s <;> rfl }


theorem evaluate_childRelationArity {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k))
    (s : Fin (ValidatorDescriptorAllCells.arity d)) :
    environment.evaluate childRelationArity (queryOf order d s.val) =
      relationArityOf order (ValidatorDescriptorAllCells.children order d s) := by
  cases d
  case relationArg ri ii jj =>
    by_cases h : s.val < σ.arity (order ri)
    · simp [environment, childRelationArity, onTag, tag, relationArity,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      ValidatorDescriptorAllCells.children, h]
    · simp [environment, childRelationArity, onTag, tag, relationArity,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      ValidatorDescriptorAllCells.children, h]
  all_goals simp [ValidatorDescriptorAllCells.arity] at s
  all_goals try { fin_cases s }
  all_goals simp [environment, childRelationArity, onTag, tag, relationArity,
      field, values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      ValidatorDescriptorAllCells.children]
  all_goals try { fin_cases s <;> simp [queryRelationArity, relationArityOf,
    ValidatorDescriptorAllCells.children, code] }


/-- The actual step witness emits precisely the canonical same-format state of
its selected child, preserving the dyadic capacity and consuming the slot. -/
theorem evaluate_nextRecord {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k))
    (s : Fin (ValidatorDescriptorAllCells.arity d)) (i : Fin 11) :
    environment.evaluate (nextRecord i) (queryOf order d s.val) =
      values (stateOf order (ValidatorDescriptorAllCells.children order d s)) i := by
  fin_cases i
  · simp [environment, nextRecord, values, queryOf, stateOf,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval]
  · simpa [nextRecord, childRecord, values, stateOf] using
      evaluate_childRecord order d s (0 : Fin 8)
  · simpa [nextRecord, childRecord, values, stateOf] using
      evaluate_childRecord order d s (1 : Fin 8)
  · simpa [nextRecord, childRecord, values, stateOf] using
      evaluate_childRecord order d s (2 : Fin 8)
  · simpa [nextRecord, childRecord, values, stateOf] using
      evaluate_childRecord order d s (3 : Fin 8)
  · simpa [nextRecord, childRecord, values, stateOf] using
      evaluate_childRecord order d s (4 : Fin 8)
  · simpa [nextRecord, childRecord, values, stateOf] using
      evaluate_childRecord order d s (5 : Fin 8)
  · simpa [nextRecord, childRecord, values, stateOf] using
      evaluate_childRecord order d s (6 : Fin 8)
  · simpa [nextRecord, childRecord, values, stateOf] using
      evaluate_childRecord order d s (7 : Fin 8)
  · simp [environment, nextRecord, values, queryOf, stateOf,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval]
  · simpa [nextRecord, values, stateOf] using evaluate_childRelationArity order d s

@[simp] theorem evaluate_childRecord_padding (q : Query) :
    environment.evaluate (childRecord 8) q = 0 := by
  simp [environment, childRecord, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval]


def kindTagExpr : E :=
  onTag 10 (.literal 0) <| onTag 13 (.literal 0) <| onTag 15 (.literal 0) <|
  onTag 16 (.literal 1) <| onTag 12 (.literal 2) (.literal 3)

def kindTagNode {σ : Vocabulary} {n N : Nat} :
    ValidatorDescriptorAllCells.Node σ n N → Nat
  | .denomInput _ _ | .signInput _ | .numeratorInput _ _ => 0
  | .trueLeaf => 1
  | .signNeg _ => 2
  | _ => 3

@[simp] theorem evaluate_kindTagExpr {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k)) (s : Nat) :
    environment.evaluate kindTagExpr (queryOf order d s) = kindTagNode d := by
  cases d <;> simp [environment, kindTagExpr, kindTagNode, onTag, tag, field,
    values, queryOf, queryRelationArity, relationArityOf, code, cellCode,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval]

/-- Numeric tag and constant-bit metadata, both backed by actual machines. -/
def constructorTagWitness : WordLinearWitness encoding Computability.encodeNat
    (environment.evaluate tag) := environment.compile tag

def tagWitness : WordLinearWitness encoding Computability.encodeNat
    (environment.evaluate kindTagExpr) := environment.compile kindTagExpr

def constBitExpr : E := onTag 16 (.literal 1) (.literal 0)

def constBitWitness : WordLinearWitness encoding Computability.encodeNat
    (environment.evaluate constBitExpr) := environment.compile constBitExpr

/-- Total child step: invalid slots leave the full state unchanged. -/
def totalNextRecord (relationCount variableCount argumentCount : Nat)
    (i : Fin 11) : E :=
  .ifLess slot (arityExpr relationCount variableCount argumentCount)
    (nextRecord i) (field i)

def totalStepWitness (relationCount variableCount argumentCount : Nat) :
    WordLinearWitness encoding RecordProjection.encodeRecord
      (fun q i => environment.evaluate
        (totalNextRecord relationCount variableCount argumentCount i) q) :=
  environment.compileRecord 11
    (totalNextRecord relationCount variableCount argumentCount)

@[simp] theorem evaluate_totalNextRecord {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k))
    (s : Fin (ValidatorDescriptorAllCells.arity d)) (i : Fin 11) :
    environment.evaluate (totalNextRecord (Fintype.card σ.Rel) n
      (Layout.argumentSlots σ) i) (queryOf order d s.val) =
      environment.evaluate (nextRecord i) (queryOf order d s.val) := by
  unfold totalNextRecord
  change (if environment.evaluate slot (queryOf order d s.val) <
      environment.evaluate (arityExpr (Fintype.card σ.Rel) n (Layout.argumentSlots σ))
        (queryOf order d s.val) then _ else _) = _
  rw [evaluate_arityExpr]
  simp [environment, slot, queryOf, values, field, s.isLt,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval]

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorAllCellsMachine
