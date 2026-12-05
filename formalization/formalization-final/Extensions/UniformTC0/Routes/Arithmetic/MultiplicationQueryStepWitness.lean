module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryCodeTable
public import Extensions.UniformTC0.Routes.Machines.BoundedPowerTwoRun
public import Extensions.UniformTC0.Routes.Machines.LayoutMask
public import Extensions.UniformTC0.Routes.Machines.LengthCountComplete
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicMultiplicationNumeric



def nodeTagCode : NodeTag → Nat
  | .select => 0 | .selectBranch => 1 | .negCarry => 2 | .carry => 3
  | .carryTerm => 4 | .truth1 => 5 | .truth2 => 6 | .truth2Inner => 7
  | .pair => 8 | .eq => 9 | .negUpper => 10 | .weighted => 11
  | .feed => 12 | .rawInput => 13 | .constant => 14

def nodeTagOfCode : Nat → Option NodeTag
  | 0 => some .select | 1 => some .selectBranch | 2 => some .negCarry
  | 3 => some .carry | 4 => some .carryTerm | 5 => some .truth1
  | 6 => some .truth2 | 7 => some .truth2Inner | 8 => some .pair
  | 9 => some .eq | 10 => some .negUpper | 11 => some .weighted
  | 12 => some .feed | 13 => some .rawInput | 14 => some .constant
  | _ => none

@[simp] theorem nodeTagOfCode_code (tag : NodeTag) :
    nodeTagOfCode (nodeTagCode tag) = some tag := by
  cases tag <;> rfl

def tableTagCode : TableTag → Nat
  | .zero => 0 | .generate => 1 | .propagate => 2 | .output => 3

def tableTagOfCode : Nat → Option TableTag
  | 0 => some .zero | 1 => some .generate | 2 => some .propagate
  | 3 => some .output | _ => none

@[simp] theorem tableTagOfCode_code (tag : TableTag) :
    tableTagOfCode (tableTagCode tag) = some tag := by
  cases tag <;> rfl

def flagCode (flag : Bool) : Nat := if flag then 1 else 0

def flagOfCode : Nat → Option Bool
  | 0 => some false | 1 => some true | _ => none

@[simp] theorem flagOfCode_code (flag : Bool) :
    flagOfCode (flagCode flag) = some flag := by
  cases flag <;> rfl

def nodeRecord (code : NodeCode) : Fin 7 → Nat :=
  ![nodeTagCode code.tag, tableTagCode code.tableTag, code.first, code.second,
    code.third, code.fourth, flagCode code.flag]

def encodeNodeRecord (code : NodeCode) : List Bool :=
  RecordProjection.encodeRecord (nodeRecord code)

def decodeNodeRecord (fields : Fin 7 → Nat) : Option NodeCode := do
  let tag ← nodeTagOfCode (fields 0)
  let tableTag ← tableTagOfCode (fields 1)
  let flag ← flagOfCode (fields 6)
  pure ⟨tag, tableTag, fields 2, fields 3, fields 4, fields 5, flag⟩

@[simp] theorem decodeNodeRecord_nodeRecord (code : NodeCode) :
    decodeNodeRecord (nodeRecord code) = some code := by
  cases code
  simp [decodeNodeRecord, nodeRecord]

@[simp] theorem nodeRecord_tag (code : NodeCode) :
    nodeRecord code 0 = nodeTagCode code.tag := rfl

@[simp] theorem nodeRecord_tableTag (code : NodeCode) :
    nodeRecord code 1 = tableTagCode code.tableTag := rfl

@[simp] theorem nodeRecord_first (code : NodeCode) :
    nodeRecord code 2 = code.first := rfl

@[simp] theorem nodeRecord_second (code : NodeCode) :
    nodeRecord code 3 = code.second := rfl

@[simp] theorem nodeRecord_third (code : NodeCode) :
    nodeRecord code 4 = code.third := rfl

@[simp] theorem nodeRecord_fourth (code : NodeCode) :
    nodeRecord code 5 = code.fourth := rfl

@[simp] theorem nodeRecord_flag (code : NodeCode) :
    nodeRecord code 6 = flagCode code.flag := rfl

/-- Canonical step input: actual layout width, seven node fields, and the
requested child slot.  No derived mask or radix is serialized for free. -/
def stepRecord (σ : Vocabulary) (n k : Nat) (code : NodeCode) (slot : Nat) :
    Fin 9 → Nat :=
  ![Layout.width σ n k, nodeTagCode code.tag, tableTagCode code.tableTag,
    code.first, code.second, code.third, code.fourth, flagCode code.flag, slot]

def stepInputEncoding (σ : Vocabulary) (n : Nat)
    (q : Nat × NodeCode × Nat) : List Bool :=
  RecordProjection.encodeRecord (stepRecord σ n q.1 q.2.1 q.2.2)

@[simp] theorem stepRecord_width (σ : Vocabulary) (n k : Nat)
    (code : NodeCode) (slot : Nat) :
    stepRecord σ n k code slot 0 = Layout.width σ n k := rfl

@[simp] theorem stepRecord_node (σ : Vocabulary) (n k : Nat)
    (code : NodeCode) (slot : Nat) (i : Fin 7) :
    stepRecord σ n k code slot ⟨i.val + 1, by omega⟩ = nodeRecord code i := by
  fin_cases i <;> rfl

@[simp] theorem stepRecord_slot (σ : Vocabulary) (n k : Nat)
    (code : NodeCode) (slot : Nat) :
    stepRecord σ n k code slot 8 = slot := rfl


noncomputable def stepFieldWitness (σ : Vocabulary) (n : Nat) (j : Fin 9) :
    WordLinearWitness (stepInputEncoding σ n) Computability.encodeNat
      (fun q => stepRecord σ n q.1 q.2.1 q.2.2 j) :=
  (RecordProjection.witness j).reindex (stepInputEncoding σ n)
    (fun q => stepRecord σ n q.1 q.2.1 q.2.2) (by intro q; rfl)

noncomputable def stepValueEnvironment (σ : Vocabulary) (n : Nat) :
    NumericExpression.Environment (stepInputEncoding σ n) 9 0 where
  value := fun i q => stepRecord σ n q.1 q.2.1 q.2.2 i
  exponent := Fin.elim0
  valueMachine := stepFieldWitness σ n
  powerMachine := fun i => Fin.elim0 i


/-- Reinterpret the parsed width field as the concrete layout word expected by
layout-level transducers. -/
noncomputable def stepLevelWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (stepInputEncoding σ n)
      (fun k => Computability.encodeNat (Layout.width σ n k)) (fun q => q.1) :=
  (stepFieldWitness σ n 0).outputCongr
    (fun k => Computability.encodeNat (Layout.width σ n k)) (fun q => q.1)
    (by intro q; rfl)

/-- Compute 2k+2 from the actual width field.  The affine machine first emits
2^(2k+1); LengthCount then returns the length of that concrete word. -/
noncomputable def stepTwiceSuccWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (stepInputEncoding σ n) Computability.encodeNat
      (fun q => 2*q.1+2) := by
  let W := (stepLevelWitness σ n).comp (LayoutMask.affine σ n 2 1)
  let count : WordLinearWitness Computability.encodeNat Computability.encodeNat
      (fun m => (Computability.encodeNat m).length) :=
    LengthCount.witness.reindex Computability.encodeNat Computability.encodeNat
      (by intro m; rfl)
  exact (W.comp count).outputCongr Computability.encodeNat
    (fun q => 2*q.1+2) (by
      intro q
      simp only [Function.comp_apply]
      rw [Model.Timed.encodeNat_pow_two]
      simp)

noncomputable def stepOperandWidthWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (stepInputEncoding σ n) Computability.encodeNat
      (fun q => operandWidth q.1) :=
  (stepLevelWitness σ n).comp (LayoutMask.operandWidth σ n)

noncomputable def stepBitSlotsWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (stepInputEncoding σ n) Computability.encodeNat
      (fun q => bitSlots q.1) := by
  let levelInput := (stepTwiceSuccWitness σ n).outputCongr
    (fun k => Computability.encodeNat (2*k+2)) (fun q => q.1) (by intro q; rfl)
  exact levelInput.comp LayoutMask.bitSlots

/-- The nested base is emitted by the bounded countdown machine.  Its budget
and exponent both come from actual machines over the same nine-field input. -/
noncomputable def stepBaseWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (stepInputEncoding σ n) Computability.encodeNat
      (fun q => base q.1) := by
  let budget := stepFieldWitness σ n 0
  let exponent := stepBitSlotsWitness σ n
  have hb (q : Nat × NodeCode × Nat) :
      bitSlots q.1 ≤
        4 * ((Computability.encodeNat (Layout.width σ n q.1)).length + 1) := by
    have h := bitSlots_le q.1
    rw [Model.Timed.width_eq_pow, Model.Timed.encodeNat_pow_two]
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.add_zero]
    omega
  exact (BoundedPowerTwo.lift (fun q : Nat × NodeCode × Nat =>
      Layout.width σ n q.1) (fun q => bitSlots q.1) budget exponent hb
    ).outputCongr Computability.encodeNat (fun q => base q.1) (by intro q; rfl)

def stepRadixExponents (q : Nat × NodeCode × Nat) : Fin 3 → Nat :=
  ![q.1, bitSlotExponent q.1, bitSlots q.1]

/-- Canonical arithmetic environment.  All powers are computed from the
serialized width field; no derived arithmetic field occurs in the input. -/
noncomputable def stepRadixEnvironment (σ : Vocabulary) (n : Nat) :
    NumericExpression.Environment (stepInputEncoding σ n) 9 3 where
  value := fun i q => stepRecord σ n q.1 q.2.1 q.2.2 i
  exponent := fun i q => stepRadixExponents q i
  valueMachine := stepFieldWitness σ n
  powerMachine := fun i =>
    Fin.cases (stepOperandWidthWitness σ n)
      (fun j => Fin.cases (stepBitSlotsWitness σ n)
        (fun j => (stepBaseWitness σ n).outputCongr Computability.encodeNat
          (fun q => 2 ^ stepRadixExponents q j.succ.succ) (by
            intro q
            fin_cases j
            rfl)) j) i


namespace StepPower

open NumericExpression

def clamp (term : Expr 9 3) : Expr 9 3 :=
  .ifLess term (.power 1) term (.literal 0)

theorem clamp_le (σ : Vocabulary) (n : Nat) (term : Expr 9 3)
    (q : Nat × NodeCode × Nat) :
    (stepRadixEnvironment σ n).evaluate (clamp term) q ≤ bitSlots q.1 := by
  change (if term.eval (stepRecord σ n q.1 q.2.1 q.2.2)
      (stepRadixExponents q) < bitSlots q.1 then
      term.eval (stepRecord σ n q.1 q.2.1 q.2.2) (stepRadixExponents q)
      else 0) ≤ bitSlots q.1
  split <;> omega


noncomputable def bounded (σ : Vocabulary) (n : Nat) (term : Expr 9 3) :
    WordLinearWitness (stepInputEncoding σ n) Computability.encodeNat
      (fun q => 2 ^ (stepRadixEnvironment σ n).evaluate (clamp term) q) := by
  let exponent := (stepRadixEnvironment σ n).compile (clamp term)
  let budget := stepFieldWitness σ n 0
  have hb (q : Nat × NodeCode × Nat) :
      (stepRadixEnvironment σ n).evaluate (clamp term) q ≤
        4 * ((Computability.encodeNat (Layout.width σ n q.1)).length + 1) := by
    apply (clamp_le σ n term q).trans
    have h := bitSlots_le q.1
    rw [Model.Timed.width_eq_pow, Model.Timed.encodeNat_pow_two]
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.add_zero]
    omega
  exact BoundedPowerTwo.lift
    (fun q : Nat × NodeCode × Nat => Layout.width σ n q.1)
    (fun q => (stepRadixEnvironment σ n).evaluate (clamp term) q)
    budget exponent hb

end StepPower

def stepFullExponents (q : Nat × NodeCode × Nat) : Fin 6 → Nat :=
  ![q.1, bitSlotExponent q.1, bitSlots q.1, 1,
    if q.2.1.first < bitSlots q.1 then q.2.1.first else 0,
    if q.2.1.second < bitSlots q.1 then q.2.1.second else 0]

/-- Adds constant base two and the two table-bit powers.  Oversized malformed
bit fields are clamped to exponent zero before bounded expansion. -/
noncomputable def stepFullEnvironment (σ : Vocabulary) (n : Nat) :
    NumericExpression.Environment (stepInputEncoding σ n) 9 6 where
  value := fun i q => stepRecord σ n q.1 q.2.1 q.2.2 i
  exponent := fun i q => stepFullExponents q i
  valueMachine := stepFieldWitness σ n
  powerMachine := fun i =>
    let W0 := (stepOperandWidthWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ stepFullExponents q 0) (by intro q; rfl)
    let W1 := (stepBitSlotsWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ stepFullExponents q 1) (by intro q; rfl)
    let W2 := (stepBaseWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ stepFullExponents q 2) (by intro q; rfl)
    let W3 := (WordConstant.witness (stepInputEncoding σ n)
        (Computability.encodeNat 2)).outputCongr Computability.encodeNat
      (fun q => 2 ^ stepFullExponents q 3) (by intro q; simp [stepFullExponents])
    let W4 := (StepPower.bounded σ n (.field 3)).outputCongr
      Computability.encodeNat (fun q => 2 ^ stepFullExponents q 4) (by
        intro q
        rfl)
    let W5 := (StepPower.bounded σ n (.field 4)).outputCongr
      Computability.encodeNat (fun q => 2 ^ stepFullExponents q 5) (by
        intro q
        rfl)
    Fin.cases W0 (fun i => Fin.cases W1 (fun i =>
      Fin.cases W2 (fun i => Fin.cases W3 (fun i =>
        Fin.cases W4 (fun j => Fin.cases W5 (fun j => Fin.elim0 j) j) i) i) i) i) i


namespace TableStepExpr

open NumericExpression
abbrev E := Expr 9 6
abbrev P := Predicate 9 6

def tableTag : E := .field 2
def first : E := .field 3
def second : E := .field 4
def third : E := .field 5
def fourth : E := .field 6
def flag : E := .field 7
def slot : E := .field 8
def zero : E := .literal 0
def one : E := .literal 1
def base : E := .power 2
def smallSucc : E := .shift 2 base
def small : E := .predecessor smallSucc
def canonicalSecond : E :=
  .ifEqual tableTag (.literal (tableTagCode .output)) second zero
def canonicalFlag : E :=
  .ifEqual tableTag (.literal (tableTagCode .output)) flag zero
def firstColumn : E :=
  .ifEqual tableTag (.literal (tableTagCode .zero)) zero
    (.ifEqual tableTag (.literal (tableTagCode .output)) (.add first one) first)
def secondColumn : E :=
  .ifEqual tableTag (.literal (tableTagCode .zero)) zero
    (.ifEqual tableTag (.literal (tableTagCode .output)) first
      (.predecessor first))
def bitFirst (value : E) : E := .low 3 (.high 4 value)
def bitSecond (value : E) : E := .low 3 (.high 5 value)
def blockSum (s prev : E) : E := .add (.low 2 s) (.high 2 prev)
def blockOutput (s prev : E) : E := .low 2 (.add (blockSum s prev) flag)
def tableTruth (s prev : E) : E :=
  .ifEqual tableTag (.literal (tableTagCode .zero))
    (bitFirst (.low 2 s))
    (.ifEqual tableTag (.literal (tableTagCode .generate))
      (.ifLess (blockSum s prev) base zero one)
      (.ifEqual tableTag (.literal (tableTagCode .propagate))
        (.ifEqual (blockSum s prev) (.predecessor base) one zero)
        (bitSecond (blockOutput s prev))))

def truth1 : Fin 7 → E :=
  let truth := tableTruth slot zero
  ![.ifEqual truth one (.literal (nodeTagCode .eq))
      (.literal (nodeTagCode .constant)),
    zero, .ifEqual truth one firstColumn zero,
    .ifEqual truth one slot zero, zero, zero, zero]

def truth2Inner : Fin 7 → E :=
  let truth := tableTruth third slot
  ![.ifEqual truth one (.literal (nodeTagCode .pair))
      (.literal (nodeTagCode .constant)),
    .ifEqual truth one tableTag zero,
    .ifEqual truth one first zero,
    .ifEqual truth one canonicalSecond zero,
    .ifEqual truth one third zero,
    .ifEqual truth one slot zero,
    .ifEqual truth one canonicalFlag zero]

def pair : Fin 7 → E :=
  let truth := tableTruth third fourth
  let selectedColumn := .ifEqual slot zero firstColumn secondColumn
  let selectedValue := .ifEqual slot zero third fourth
  ![.ifEqual truth one (.literal (nodeTagCode .eq))
      (.literal (nodeTagCode .constant)),
    zero, .ifEqual truth one selectedColumn zero,
    .ifEqual truth one selectedValue zero, zero, zero, zero]

def belowSmallSucc : P := .less slot smallSucc
def truth1True : P := .equal (tableTruth slot zero) one
def truth2InnerTrue : P := .equal (tableTruth third slot) one
def pairTrue : P := .equal (tableTruth third fourth) one

end TableStepExpr



theorem testBitNat (value bit : Nat) :
    (if value.testBit bit then 1 else 0) = (value / 2^bit) % 2 := by
  cases h : value.testBit bit <;>
    simp_all [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]

theorem decideNat (p : Prop) [Decidable p] :
    (if decide p then 1 else 0) = (if p then 1 else 0) := by
  by_cases h : p <;> simp [h]




def tableTruthNat (B : Nat) : Table → Nat → Nat → Nat
  | .zero bit, s, _ => (s % B / 2^bit) % 2
  | .generate _, s, prev => if s % B + prev / B < B then 0 else 1
  | .propagate _, s, prev => if s % B + prev / B = B - 1 then 1 else 0
  | .output _ bit carry, s, prev =>
      (RV.Extensions.Structured.Arithmetic.blockOutput B s prev carry / 2^bit) % 2

theorem tableTruthNat_eq (B : Nat) (table : Table) (s prev : Nat) :
    tableTruthNat B table s prev =
      if tableValue B table s prev then 1 else 0 := by
  cases table with
  | zero bit =>
      rw [show tableTruthNat B (.zero bit) s prev = (s % B / 2^bit) % 2 by rfl]
      rw [← testBitNat]
      rfl
  | generate column =>
      by_cases h : s % B + prev / B < B
      · simp [tableTruthNat, tableValue, h]
      · have hb : B ≤ s % B + prev / B := Nat.le_of_not_gt h
        simp [tableTruthNat, tableValue, h, hb]
  | propagate column =>
      by_cases h : s % B + prev / B = B - 1 <;>
        simp [tableTruthNat, tableValue, h]
  | output column bit carry =>
      rw [show tableTruthNat B (.output column bit carry) s prev =
        (RV.Extensions.Structured.Arithmetic.blockOutput B s prev carry / 2^bit) % 2 by rfl]
      rw [← testBitNat]
      rfl

noncomputable def compileTableStepRecord (σ : Vocabulary) (n : Nat)
    (terms : Fin 7 → NumericExpression.Expr 9 6) :=
  (stepFullEnvironment σ n).compileRecord 7 terms

noncomputable def truth1StepWitness (σ : Vocabulary) (n : Nat) :=
  compileTableStepRecord σ n TableStepExpr.truth1
noncomputable def truth2InnerStepWitness (σ : Vocabulary) (n : Nat) :=
  compileTableStepRecord σ n TableStepExpr.truth2Inner
noncomputable def pairStepWitness (σ : Vocabulary) (n : Nat) :=
  compileTableStepRecord σ n TableStepExpr.pair
noncomputable def tableSmallGuardWitness (σ : Vocabulary) (n : Nat) :=
  (stepFullEnvironment σ n).compilePredicate TableStepExpr.belowSmallSucc
noncomputable def truth1ValueWitness (σ : Vocabulary) (n : Nat) :=
  (stepFullEnvironment σ n).compilePredicate TableStepExpr.truth1True
noncomputable def truth2InnerValueWitness (σ : Vocabulary) (n : Nat) :=
  (stepFullEnvironment σ n).compilePredicate TableStepExpr.truth2InnerTrue
noncomputable def pairValueWitness (σ : Vocabulary) (n : Nat) :=
  (stepFullEnvironment σ n).compilePredicate TableStepExpr.pairTrue


namespace WeightedStep

open NumericExpression

def bitTerm : Expr 9 3 := .low 1 (.high 2 (.field 8))

noncomputable def columnSlotsWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (stepInputEncoding σ n) Computability.encodeNat
      (fun q => columnSlots q.1) := by
  let two := (WordConstant.witness (stepInputEncoding σ n)
      (Computability.encodeNat 2)).outputCongr Computability.encodeNat
        (fun _ : Nat × NodeCode × Nat => 2) (by intro q; rfl)
  exact (NumericAdapter.shift (stepOperandWidthWitness σ n) two).outputCongr
    Computability.encodeNat (fun q => columnSlots q.1) (by
      intro q
      simp [columnSlots, operandWidth]
      ring)

def exponents (q : Nat × NodeCode × Nat) : Fin 5 → Nat :=
  ![q.1, bitSlotExponent q.1, bitSlots q.1, q.1+1,
    (q.2.2 / base q.1) % bitSlots q.1]


noncomputable def environment (σ : Vocabulary) (n : Nat) :
    NumericExpression.Environment (stepInputEncoding σ n) 9 5 where
  value := fun i q => stepRecord σ n q.1 q.2.1 q.2.2 i
  exponent := fun i q => exponents q i
  valueMachine := stepFieldWitness σ n
  powerMachine := fun i =>
    let W0 := (stepOperandWidthWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ exponents q 0) (by intro q; rfl)
    let W1 := (stepBitSlotsWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ exponents q 1) (by intro q; rfl)
    let W2 := (stepBaseWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ exponents q 2) (by intro q; rfl)
    let W3 := (columnSlotsWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ exponents q 3) (by
        intro q
        simp only [exponents]
        apply congrArg Computability.encodeNat
        change 2 ^ q.1 + 2 ^ q.1 = 2 ^ (q.1 + 1)
        rw [pow_succ]
        omega)
    let W4 := (StepPower.bounded σ n bitTerm).outputCongr
      Computability.encodeNat (fun q => 2 ^ exponents q 4) (by
        intro q
        change Computability.encodeNat
          (2 ^ (if q.2.2 / base q.1 % bitSlots q.1 < bitSlots q.1 then
            q.2.2 / base q.1 % bitSlots q.1 else 0)) =
          Computability.encodeNat (2 ^ (q.2.2 / base q.1 % bitSlots q.1))
        have hp : 0 < bitSlots q.1 := Nat.two_pow_pos _
        rw [if_pos (Nat.mod_lt _ hp)])
    Fin.cases W0 (fun i => Fin.cases W1 (fun i =>
      Fin.cases W2 (fun i => Fin.cases W3 (fun i =>
        Fin.cases W4 (fun i => Fin.elim0 i) i) i) i) i) i

def source : Expr 9 5 := .high 2 (.field 8)
def sourceBit : Expr 9 5 := .low 2 (.field 8)
def sourceColumn : Expr 9 5 := .low 3 (.high 1 source)
def sourceRow : Expr 9 5 := .high 3 (.high 1 source)
def sourceWidthExpr : Expr 9 5 :=
  .shift 0 (.shift 0 (.shift 1 (.add (.power 0) (.power 0))))
def weightedArity : Expr 9 5 := .shift 2 sourceWidthExpr
def selectedWeight : Expr 9 5 :=
  .ifEqual sourceColumn (.field 3) (.power 4) (.literal 0)
def weightedRecord : Fin 7 → Expr 9 5 :=
  let ok := .ifLess sourceBit selectedWeight (.literal 1) (.literal 0)
  ![.ifEqual ok (.literal 1) (.literal (nodeTagCode .feed))
      (.literal (nodeTagCode .constant)),
    .literal 0, .ifEqual ok (.literal 1) source (.literal 0),
    .literal 0, .literal 0, .literal 0, .literal 0]
def weightedGuard : Predicate 9 5 := .less (.field 8) weightedArity

def feedSource : Expr 9 5 := .field 3
def feedSourceColumn : Expr 9 5 := .low 3 (.high 1 feedSource)
def feedSourceRow : Expr 9 5 := .high 3 (.high 1 feedSource)
def feedLeft : Expr 9 5 := .high 0 feedSourceRow
def feedRight : Expr 9 5 := .add (.power 0) (.low 0 feedSourceRow)
def feedSelectedExpr : Expr 9 5 :=
  .ifEqual (.add (.shift 1 feedSourceColumn) (.low 1 feedSource))
    (.add feedLeft (.low 0 feedSourceRow)) (.literal 1) (.literal 0)
def feedRecord : Fin 7 → Expr 9 5 :=
  ![.literal (nodeTagCode .rawInput), .literal 0,
    .ifEqual (.field 8) (.literal 0) feedLeft feedRight,
    .literal 0, .literal 0, .literal 0, .literal 0]
def feedGuard : Predicate 9 5 :=
  .and (.less (.field 3) sourceWidthExpr)
    (.equal feedSelectedExpr (.literal 1))

noncomputable def weightedStepWitness (σ : Vocabulary) (n : Nat) :=
  (environment σ n).compileRecord 7 weightedRecord
noncomputable def weightedGuardWitness (σ : Vocabulary) (n : Nat) :=
  (environment σ n).compilePredicate weightedGuard
noncomputable def feedStepWitness (σ : Vocabulary) (n : Nat) :=
  (environment σ n).compileRecord 7 feedRecord
noncomputable def feedGuardWitness (σ : Vocabulary) (n : Nat) :=
  (environment σ n).compilePredicate feedGuard

end WeightedStep
namespace StepBranchExpr
open NumericExpression
abbrev E := Expr 9 0
abbrev P := Predicate 9 0
def tag : E := .field 1
def tableTag : E := .field 2
def first : E := .field 3
def second : E := .field 4
def flag : E := .field 7
def slot : E := .field 8
def outputTable : E := .literal (tableTagCode .output)
def canonicalSecond : E := .ifEqual tableTag outputTable second (.literal 0)
def canonicalFlag : E := .ifEqual tableTag outputTable flag (.literal 0)
def zero : E := .literal 0
def one : E := .literal 1
def succ (a : E) : E := .add a one
def tagIs (t : NodeTag) : P := .equal tag (.literal (nodeTagCode t))
def slotIs (i : Nat) : P := .equal slot (.literal i)
def slotBelowFirst : P := .less slot first
def secondBelowFirst : P := .less second first
def slotBelowFirstSucc : P := .less slot (succ first)
def select : Fin 7 → E :=
  ![.literal (nodeTagCode .selectBranch), zero, first, second, zero, zero, slot]
def selectBranch0 : Fin 7 → E :=
  ![.ifEqual flag one (.literal (nodeTagCode .carry))
      (.literal (nodeTagCode .negCarry)), zero, first, zero, zero, zero, zero]
def selectBranch1 : Fin 7 → E :=
  ![.literal (nodeTagCode .truth2), .literal (tableTagCode .output),
    first, second, zero, zero, flag]
def negCarry : Fin 7 → E :=
  ![.literal (nodeTagCode .carry), zero, first, zero, zero, zero, zero]
def carry : Fin 7 → E :=
  ![.literal (nodeTagCode .carryTerm), zero, first, slot, zero, zero, zero]
def carryTerm : Fin 7 → E :=
  ![.ifEqual slot zero (.literal (nodeTagCode .truth2))
      (.ifLess (succ second) slot (.literal (nodeTagCode .truth2))
        (.literal (nodeTagCode .constant))),
    .ifEqual slot zero (.literal (tableTagCode .generate))
      (.ifLess (succ second) slot (.literal (tableTagCode .propagate)) zero),
    .ifEqual slot zero (succ second) (.ifLess (succ second) slot slot zero),
    zero, zero, zero,
    .ifEqual slot zero zero (.ifLess (succ second) slot zero one)]
def truth2 : Fin 7 → E :=
  ![.literal (nodeTagCode .truth2Inner), tableTag, first, canonicalSecond, slot, zero, canonicalFlag]
def eq : Fin 7 → E :=
  ![.ifEqual slot zero (.literal (nodeTagCode .weighted))
      (.literal (nodeTagCode .negUpper)), zero, first, second, zero, zero, zero]
def negUpper : Fin 7 → E :=
  ![.literal (nodeTagCode .weighted), zero, first, succ second, zero, zero, zero]
end StepBranchExpr

noncomputable def compileStepRecord (σ : Vocabulary) (n : Nat)
    (terms : Fin 7 → NumericExpression.Expr 9 0) :
    WordLinearWitness (stepInputEncoding σ n) RecordProjection.encodeRecord
      (fun q i => (stepValueEnvironment σ n).evaluate (terms i) q) :=
  (stepValueEnvironment σ n).compileRecord 7 terms

noncomputable def selectStepWitness (σ : Vocabulary) (n : Nat) :=
  compileStepRecord σ n StepBranchExpr.select
noncomputable def selectBranch0StepWitness (σ : Vocabulary) (n : Nat) :=
  compileStepRecord σ n StepBranchExpr.selectBranch0
noncomputable def selectBranch1StepWitness (σ : Vocabulary) (n : Nat) :=
  compileStepRecord σ n StepBranchExpr.selectBranch1
noncomputable def negCarryStepWitness (σ : Vocabulary) (n : Nat) :=
  compileStepRecord σ n StepBranchExpr.negCarry
noncomputable def carryStepWitness (σ : Vocabulary) (n : Nat) :=
  compileStepRecord σ n StepBranchExpr.carry
noncomputable def carryTermStepWitness (σ : Vocabulary) (n : Nat) :=
  compileStepRecord σ n StepBranchExpr.carryTerm
noncomputable def truth2StepWitness (σ : Vocabulary) (n : Nat) :=
  compileStepRecord σ n StepBranchExpr.truth2
noncomputable def eqStepWitness (σ : Vocabulary) (n : Nat) :=
  compileStepRecord σ n StepBranchExpr.eq
noncomputable def negUpperStepWitness (σ : Vocabulary) (n : Nat) :=
  compileStepRecord σ n StepBranchExpr.negUpper

noncomputable def tagGuardWitness (σ : Vocabulary) (n : Nat) (t : NodeTag) :=
  (stepValueEnvironment σ n).compilePredicate (StepBranchExpr.tagIs t)
noncomputable def slotGuardWitness (σ : Vocabulary) (n i : Nat) :=
  (stepValueEnvironment σ n).compilePredicate (StepBranchExpr.slotIs i)
noncomputable def carryGuardWitness (σ : Vocabulary) (n : Nat) :=
  (stepValueEnvironment σ n).compilePredicate StepBranchExpr.slotBelowFirst
noncomputable def carryTermGuardWitness (σ : Vocabulary) (n : Nat) :=
  (stepValueEnvironment σ n).compilePredicate
    (.and StepBranchExpr.secondBelowFirst StepBranchExpr.slotBelowFirstSucc)


theorem selectStep_zero_exact (σ : Vocabulary) (n k : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.select i)
      (k, code, 0)) =
    nodeRecord (encodeNode (.selectBranch code.first code.second false : Node k)) := by
  funext i
  fin_cases i <;> simp [StepBranchExpr.select, StepBranchExpr.first,
    StepBranchExpr.second, StepBranchExpr.slot, StepBranchExpr.zero,
    stepValueEnvironment, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval, stepRecord, nodeRecord, encodeNode, flagCode, tableTagCode]

theorem selectStep_one_exact (σ : Vocabulary) (n k : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.select i)
      (k, code, 1)) =
    nodeRecord (encodeNode (.selectBranch code.first code.second true : Node k)) := by
  funext i
  fin_cases i <;> simp [StepBranchExpr.select, StepBranchExpr.first,
    StepBranchExpr.second, StepBranchExpr.slot, StepBranchExpr.zero,
    stepValueEnvironment, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval, stepRecord, nodeRecord, encodeNode, flagCode, tableTagCode]


theorem selectBranch0Step_exact (σ : Vocabulary) (n k : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.selectBranch0 i)
      (k, code, 0)) =
    nodeRecord (encodeNode
      (if code.flag then .carry code.first else .negCarry code.first : Node k)) := by
  cases code with
  | mk tag table first second third fourth flag =>
    cases flag <;>
      funext i <;> fin_cases i <;>
      simp [StepBranchExpr.selectBranch0, StepBranchExpr.first,
        StepBranchExpr.flag, StepBranchExpr.one, StepBranchExpr.zero,
        stepValueEnvironment, NumericExpression.Environment.evaluate,
        NumericExpression.Expr.eval, stepRecord, nodeRecord, encodeNode,
        flagCode, tableTagCode]

theorem selectBranch1Step_exact (σ : Vocabulary) (n k : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.selectBranch1 i)
      (k, code, 1)) =
    nodeRecord (encodeNode
      (.truth2 (.output code.first code.second code.flag) : Node k)) := by
  funext i
  fin_cases i <;> simp [StepBranchExpr.selectBranch1, StepBranchExpr.first,
    StepBranchExpr.second, StepBranchExpr.flag, StepBranchExpr.zero,
    stepValueEnvironment, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval, stepRecord, nodeRecord, encodeNode,
    encodeTable, flagCode, tableTagCode]
  all_goals rfl

theorem negCarryStep_exact (σ : Vocabulary) (n k : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.negCarry i)
      (k, code, 0)) =
    nodeRecord (encodeNode (.carry code.first : Node k)) := by
  funext i
  fin_cases i <;> simp [StepBranchExpr.negCarry, StepBranchExpr.first,
    StepBranchExpr.zero, stepValueEnvironment, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval, stepRecord, nodeRecord, encodeNode, flagCode, tableTagCode]

theorem carryStep_exact (σ : Vocabulary) (n k slot : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.carry i)
      (k, code, slot)) =
    nodeRecord (encodeNode (.carryTerm code.first slot : Node k)) := by
  funext i
  fin_cases i <;> simp [StepBranchExpr.carry, StepBranchExpr.first,
    StepBranchExpr.slot, StepBranchExpr.zero, stepValueEnvironment,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    stepRecord, nodeRecord, encodeNode, flagCode, tableTagCode]


theorem carryTermStep_exact (σ : Vocabulary) (n k slot : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.carryTerm i)
      (k, code, slot)) =
    nodeRecord (encodeNode
      (if slot = 0 then .truth2 (.generate (code.second + 1))
       else if code.second + 1 < slot then .truth2 (.propagate slot)
       else .constant true : Node k)) := by
  by_cases h0 : slot = 0
  · subst slot
    funext i
    fin_cases i <;> simp [StepBranchExpr.carryTerm, StepBranchExpr.first,
      StepBranchExpr.second, StepBranchExpr.slot, StepBranchExpr.succ,
      StepBranchExpr.one, StepBranchExpr.zero, stepValueEnvironment,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      stepRecord, nodeRecord, encodeNode, encodeTable, flagCode, tableTagCode]
  · by_cases hl : code.second + 1 < slot
    · funext i
      fin_cases i <;> simp [StepBranchExpr.carryTerm, StepBranchExpr.first,
        StepBranchExpr.second, StepBranchExpr.slot, StepBranchExpr.succ,
        StepBranchExpr.one, StepBranchExpr.zero, stepValueEnvironment,
        NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
        stepRecord, nodeRecord, encodeNode, encodeTable, flagCode, tableTagCode,
        h0, hl]
    · funext i
      fin_cases i <;> simp [StepBranchExpr.carryTerm, StepBranchExpr.first,
        StepBranchExpr.second, StepBranchExpr.slot, StepBranchExpr.succ,
        StepBranchExpr.one, StepBranchExpr.zero, stepValueEnvironment,
        NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
        stepRecord, nodeRecord, encodeNode, encodeTable, flagCode, tableTagCode,
        h0, hl]

theorem truth2Step_exact (σ : Vocabulary) (n k slot : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.truth2 i)
      (k, code, slot)) =
    nodeRecord (encodeNode (.truth2Inner (codedTable code) slot : Node k)) := by
  cases code with
  | mk tag tableTag first second third fourth flag =>
    cases tableTag <;>
      funext i <;> fin_cases i <;>
      simp [StepBranchExpr.truth2, StepBranchExpr.tableTag,
        StepBranchExpr.first, StepBranchExpr.second, StepBranchExpr.flag,
        StepBranchExpr.canonicalSecond, StepBranchExpr.canonicalFlag,
        StepBranchExpr.outputTable, StepBranchExpr.slot, StepBranchExpr.zero,
        stepValueEnvironment, NumericExpression.Environment.evaluate,
        NumericExpression.Expr.eval, stepRecord, nodeRecord, codedTable,
        encodeNode, encodeTable, decodeTable, flagCode, tableTagCode]
    all_goals rfl


theorem eqStep_zero_exact (σ : Vocabulary) (n k : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.eq i)
      (k, code, 0)) =
    nodeRecord (encodeNode (.weighted code.first code.second : Node k)) := by
  funext i
  fin_cases i <;> simp [StepBranchExpr.eq, StepBranchExpr.first,
    StepBranchExpr.second, StepBranchExpr.slot, StepBranchExpr.zero,
    stepValueEnvironment, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval, stepRecord, nodeRecord, encodeNode,
    flagCode, tableTagCode]

theorem eqStep_one_exact (σ : Vocabulary) (n k : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.eq i)
      (k, code, 1)) =
    nodeRecord (encodeNode (.negUpper code.first code.second : Node k)) := by
  funext i
  fin_cases i <;> simp [StepBranchExpr.eq, StepBranchExpr.first,
    StepBranchExpr.second, StepBranchExpr.slot, StepBranchExpr.zero,
    stepValueEnvironment, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval, stepRecord, nodeRecord, encodeNode,
    flagCode, tableTagCode]

theorem negUpperStep_exact (σ : Vocabulary) (n k : Nat) (code : NodeCode) :
    (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.negUpper i)
      (k, code, 0)) =
    nodeRecord (encodeNode (.weighted code.first (code.second + 1) : Node k)) := by
  funext i
  fin_cases i <;> simp [StepBranchExpr.negUpper, StepBranchExpr.first,
    StepBranchExpr.second, StepBranchExpr.succ, StepBranchExpr.one,
    StepBranchExpr.zero, stepValueEnvironment, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval, stepRecord, nodeRecord, encodeNode, flagCode, tableTagCode]




theorem nodeTagCode_injective : Function.Injective nodeTagCode := by
  intro a b h
  cases a <;> cases b <;> simp [nodeTagCode] at h ⊢

@[simp] theorem evaluate_tagIs (σ : Vocabulary) (n k slot : Nat)
    (code : NodeCode) (tag : NodeTag) :
    (stepValueEnvironment σ n).evaluatePredicate (StepBranchExpr.tagIs tag)
      (k, code, slot) = decide (code.tag = tag) := by
  change decide (nodeTagCode code.tag = nodeTagCode tag) =
    decide (code.tag = tag)
  simp only [nodeTagCode_injective.eq_iff]

@[simp] theorem evaluate_slotIs (σ : Vocabulary) (n k slot i : Nat)
    (code : NodeCode) :
    (stepValueEnvironment σ n).evaluatePredicate (StepBranchExpr.slotIs i)
      (k, code, slot) = decide (slot = i) := by
  change decide (slot = i) = decide (slot = i)
  rfl

noncomputable def stepDispatchRecord (σ : Vocabulary) (n : Nat)
    (q : Nat × NodeCode × Nat) : Fin 7 → Nat :=
  let k := q.1
  let code := q.2.1
  let slot := q.2.2
  match code.tag with
  | .select => fun i =>
      (stepValueEnvironment σ n).evaluate (StepBranchExpr.select i) q
  | .selectBranch =>
      if slot = 0 then fun i =>
        (stepValueEnvironment σ n).evaluate (StepBranchExpr.selectBranch0 i) q
      else fun i =>
        (stepValueEnvironment σ n).evaluate (StepBranchExpr.selectBranch1 i) q
  | .negCarry => fun i =>
      (stepValueEnvironment σ n).evaluate (StepBranchExpr.negCarry i) q
  | .carry => fun i =>
      (stepValueEnvironment σ n).evaluate (StepBranchExpr.carry i) q
  | .carryTerm => fun i =>
      (stepValueEnvironment σ n).evaluate (StepBranchExpr.carryTerm i) q
  | .truth1 => fun i =>
      (stepFullEnvironment σ n).evaluate (TableStepExpr.truth1 i) q
  | .truth2 => fun i =>
      (stepValueEnvironment σ n).evaluate (StepBranchExpr.truth2 i) q
  | .truth2Inner => fun i =>
      (stepFullEnvironment σ n).evaluate (TableStepExpr.truth2Inner i) q
  | .pair => fun i =>
      (stepFullEnvironment σ n).evaluate (TableStepExpr.pair i) q
  | .eq => fun i =>
      (stepValueEnvironment σ n).evaluate (StepBranchExpr.eq i) q
  | .negUpper => fun i =>
      (stepValueEnvironment σ n).evaluate (StepBranchExpr.negUpper i) q
  | .weighted => fun i =>
      (WeightedStep.environment σ n).evaluate (WeightedStep.weightedRecord i) q
  | .feed => fun i =>
      (WeightedStep.environment σ n).evaluate (WeightedStep.feedRecord i) q
  | .rawInput | .constant =>
      nodeRecord (encodeNode (.constant false : Node k))

/-- Canonical false-node fallback used after a failed guard or at a leaf. -/
noncomputable def falseNodeStepWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (stepInputEncoding σ n) RecordProjection.encodeRecord
      (fun _ => nodeRecord (encodeNode (.constant false : Node 0))) :=
  (WordConstant.witness (stepInputEncoding σ n)
    (encodeNodeRecord (encodeNode (.constant false : Node 0)))).outputCongr
      RecordProjection.encodeRecord
      (fun _ => nodeRecord (encodeNode (.constant false : Node 0))) (by
        intro q
        rfl)

/-- Actual finite constructor dispatch.  Branch-local guards are exposed
separately above; this total word machine uses the canonical false record for
leaf/unknown tags.  On the valid-state invariant, each selected branch is the
corresponding successful stepCode transition. -/
noncomputable def stepDispatchWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (stepInputEncoding σ n) RecordProjection.encodeRecord
      (stepDispatchRecord σ n) := by
  let fallback := falseNodeStepWitness σ n
  let selectBranchW := WordLinearWitness.ite (slotGuardWitness σ n 0)
    (selectBranch0StepWitness σ n) (selectBranch1StepWitness σ n)
  let W := WordLinearWitness.ite (tagGuardWitness σ n .negUpper)
    (negUpperStepWitness σ n) fallback
  let W := WordLinearWitness.ite (tagGuardWitness σ n .feed)
    (WeightedStep.feedStepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .weighted)
    (WeightedStep.weightedStepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .eq)
    (eqStepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .pair)
    (pairStepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .truth2Inner)
    (truth2InnerStepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .truth2)
    (truth2StepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .truth1)
    (truth1StepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .carryTerm)
    (carryTermStepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .carry)
    (carryStepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .negCarry)
    (negCarryStepWitness σ n) W
  let W := WordLinearWitness.ite (tagGuardWitness σ n .selectBranch)
    selectBranchW W
  let result := WordLinearWitness.ite (tagGuardWitness σ n .select)
    (selectStepWitness σ n) W
  exact result.outputCongr RecordProjection.encodeRecord
    (stepDispatchRecord σ n) (by
      intro q
      rcases q with ⟨k, code, slot⟩
      congr 1
      funext i
      cases code with
      | mk tag tableTag first second third fourth flag =>
        cases tag <;> simp [stepDispatchRecord, evaluate_tagIs, evaluate_slotIs] <;> rfl)

@[simp] theorem codedTable_encodeNode_truth1 {k : Nat} (table : Table) :
    codedTable (encodeNode (.truth1 table : Node k)) = table := by
  cases table <;> rfl
@[simp] theorem codedTable_encodeNode_truth2 {k : Nat} (table : Table) :
    codedTable (encodeNode (.truth2 table : Node k)) = table := by
  cases table <;> rfl
@[simp] theorem codedTable_encodeNode_truth2Inner {k : Nat} (table : Table) (first : Nat) :
    codedTable (encodeNode (.truth2Inner table first : Node k)) = table := by
  cases table <;> rfl
@[simp] theorem codedTable_encodeNode_pair {k : Nat} (table : Table) (first second : Nat) :
    codedTable (encodeNode (.pair table first second : Node k)) = table := by
  cases table <;> rfl

def TableBounded (k : Nat) : Table → Prop
  | .zero bit => bit < bitSlots k
  | .output _ bit _ => bit < bitSlots k
  | _ => True

def NodeBounded {k : Nat} : Node k → Prop
  | .select _ bit | .selectBranch _ bit _ => bit < bitSlots k
  | .truth1 table | .truth2 table | .truth2Inner table _ | .pair table _ _ =>
      TableBounded k table
  | _ => True

theorem nodeBounded_childTotal {k : Nat} (node : Node k) (slot : Nat)
    (hb : NodeBounded node) : NodeBounded (childTotal node slot) := by
  cases node with
  | select column bit =>
      have hbBit : bit < bitSlots k := hb
      by_cases h0 : slot = 0 <;> by_cases h1 : slot = 1 <;>
        simp [childTotal, child?, h0, h1, NodeBounded, hbBit]
  | selectBranch column bit carry =>
      have hbBit : bit < bitSlots k := hb
      cases carry <;> by_cases h0 : slot = 0 <;> by_cases h1 : slot = 1 <;>
        simp [childTotal, child?, h0, h1, NodeBounded, TableBounded, hbBit]
  | negCarry column =>
      by_cases h0 : slot = 0 <;> simp [childTotal, child?, h0, NodeBounded]
  | carry column =>
      by_cases hs : slot < column <;> simp [childTotal, child?, hs, NodeBounded]
  | carryTerm column witness =>
      by_cases hcol : witness < column <;> by_cases hle : slot ≤ column <;>
      by_cases h0 : slot = 0 <;> by_cases hl : witness + 1 < slot <;>
        simp [childTotal, child?, hcol, hle, h0, hl, NodeBounded, TableBounded]
  | truth1 table =>
      by_cases hs : slot < small k + 1
      · by_cases hv : tableValue (base k) table slot 0
        · have hc : child? (.truth1 table : Node k) slot =
              some (.eq (firstColumn table) slot) := by
            simp only [child?]
            rw [if_pos hs, if_pos hv]
          simp [childTotal, hc, NodeBounded]
        · have hc : child? (.truth1 table : Node k) slot = some (.constant false) := by
            simp only [child?]
            rw [if_pos hs, if_neg hv]
          simp [childTotal, hc, NodeBounded]
      · have hc : child? (.truth1 table : Node k) slot = none := by
          simp only [child?]
          rw [if_neg hs]
        simp [childTotal, hc, NodeBounded]
  | truth2 table =>
      have hbTable : TableBounded k table := hb
      by_cases hs : slot < small k + 1 <;>
        simp [childTotal, child?, hs, NodeBounded, hbTable]
  | truth2Inner table first =>
      have hbTable : TableBounded k table := hb
      by_cases hs : slot < small k + 1
      · by_cases hv : tableValue (base k) table first slot
        · have hc : child? (.truth2Inner table first : Node k) slot =
              some (.pair table first slot) := by
            simp only [child?]
            rw [if_pos hs, if_pos hv]
          simp [childTotal, hc, NodeBounded, hbTable]
        · have hc : child? (.truth2Inner table first : Node k) slot =
              some (.constant false) := by
            simp only [child?]
            rw [if_pos hs, if_neg hv]
          simp [childTotal, hc, NodeBounded]
      · have hc : child? (.truth2Inner table first : Node k) slot = none := by
          simp only [child?]
          rw [if_neg hs]
        simp [childTotal, hc, NodeBounded]
  | pair table first second =>
      by_cases hv : tableValue (base k) table first second
      · by_cases h0 : slot = 0
        · have hc : child? (.pair table first second : Node k) slot =
              some (.eq (firstColumn table) first) := by
            simp only [child?]
            rw [if_pos hv, if_pos h0]
          simp [childTotal, hc, NodeBounded]
        · by_cases h1 : slot = 1
          · have hc : child? (.pair table first second : Node k) slot =
                some (.eq (secondColumn table) second) := by
              simp only [child?]
              rw [if_pos hv, if_neg h0, if_pos h1]
            simp [childTotal, hc, NodeBounded]
          · have hc : child? (.pair table first second : Node k) slot = none := by
              simp only [child?]
              rw [if_pos hv, if_neg h0, if_neg h1]
            simp [childTotal, hc, NodeBounded]
      · have hc : child? (.pair table first second : Node k) slot = none := by
          simp only [child?]
          rw [if_neg hv]
        simp [childTotal, hc, NodeBounded]
  | eq column value =>
      by_cases h0 : slot = 0 <;> by_cases h1 : slot = 1 <;>
        simp [childTotal, child?, h0, h1, NodeBounded]
  | negUpper column value =>
      by_cases h0 : slot = 0 <;> simp [childTotal, child?, h0, NodeBounded]
  | weighted column cutoff =>
      by_cases hs : slot < sourceWidth k * base k
      · let p : Fin (sourceWidth k) × Fin (base k) := finProdFinEquiv.symm ⟨slot, hs⟩
        by_cases hw : p.2.val < weight k column p.1
        · have hc : child? (.weighted column cutoff : Node k) slot = some (.feed p.1.val) := by
            rw [child_weighted_eq k column cutoff slot hs]
            change (if p.2.val < weight k column p.1 then some (Node.feed p.1.val)
              else some (Node.constant false)) = some (Node.feed p.1.val)
            rw [if_pos hw]
          simp [childTotal, hc, NodeBounded]
        · have hc : child? (.weighted column cutoff : Node k) slot = some (.constant false) := by
            rw [child_weighted_eq k column cutoff slot hs]
            change (if p.2.val < weight k column p.1 then some (Node.feed p.1.val)
              else some (Node.constant false)) = some (Node.constant false)
            rw [if_neg hw]
          simp [childTotal, hc, NodeBounded]
      · simp [childTotal, child?, hs, NodeBounded]
  | feed source =>
      by_cases hg : source < sourceWidth k ∧ feedSelected k source <;>
      by_cases h0 : slot = 0 <;> by_cases h1 : slot = 1 <;>
        simp [childTotal, child?, hg, h0, h1, NodeBounded]
  | rawInput index => simp [childTotal, child?, NodeBounded]
  | constant value => simp [childTotal, child?, NodeBounded]

theorem evaluate_tableTruth (σ : Vocabulary) (n k s prev : Nat) (table : Table)
    (hb : TableBounded k table) :
    (stepFullEnvironment σ n).evaluate (TableStepExpr.tableTruth TableStepExpr.third TableStepExpr.slot)
      (k, encodeNode (.truth2Inner table s : Node k), prev) =
      tableTruthNat (base k) table s prev := by
  cases table <;>
    simp_all [TableBounded, TableStepExpr.tableTruth, TableStepExpr.tableTag,
      TableStepExpr.first, TableStepExpr.second, TableStepExpr.third,
      TableStepExpr.slot, TableStepExpr.flag,
      TableStepExpr.base, TableStepExpr.zero, TableStepExpr.one,
      TableStepExpr.bitFirst, TableStepExpr.bitSecond, TableStepExpr.blockSum,
      TableStepExpr.blockOutput, stepFullEnvironment,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      stepRecord, stepFullExponents, encodeNode, encodeTable, tableTagCode,
      tableTruthNat, DyadicMultiplicationNumeric.base,
      RV.Extensions.Structured.Arithmetic.blockOutput] <;> try rfl
  all_goals cases ‹Bool› <;> rfl

theorem evaluate_tableTruth_truth1 (σ : Vocabulary) (n k slot : Nat)
    (table : Table) (hb : TableBounded k table) :
    (stepFullEnvironment σ n).evaluate
      (TableStepExpr.tableTruth TableStepExpr.slot TableStepExpr.zero)
      (k, encodeNode (.truth1 table : Node k), slot) =
      tableTruthNat (base k) table slot 0 :=  by
  cases table <;>
    simp_all [TableBounded, TableStepExpr.tableTruth, TableStepExpr.tableTag,
      TableStepExpr.first, TableStepExpr.second, TableStepExpr.third,
      TableStepExpr.fourth, TableStepExpr.slot, TableStepExpr.flag,
      TableStepExpr.base, TableStepExpr.zero, TableStepExpr.one,
      TableStepExpr.bitFirst, TableStepExpr.bitSecond, TableStepExpr.blockSum,
      TableStepExpr.blockOutput, stepFullEnvironment,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      stepRecord, stepFullExponents, encodeNode, encodeTable, tableTagCode,
      tableTruthNat, DyadicMultiplicationNumeric.base,
      RV.Extensions.Structured.Arithmetic.blockOutput] <;> try rfl
  all_goals cases ‹Bool› <;> rfl

theorem evaluate_tableTruth_inner (σ : Vocabulary) (n k first slot : Nat)
    (table : Table) (hb : TableBounded k table) :
    (stepFullEnvironment σ n).evaluate
      (TableStepExpr.tableTruth TableStepExpr.third TableStepExpr.slot)
      (k, encodeNode (.truth2Inner table first : Node k), slot) =
      tableTruthNat (base k) table first slot :=
  evaluate_tableTruth σ n k first slot table hb

theorem evaluate_tableTruth_pair (σ : Vocabulary) (n k first second slot : Nat)
    (table : Table) (hb : TableBounded k table) :
    (stepFullEnvironment σ n).evaluate
      (TableStepExpr.tableTruth TableStepExpr.third TableStepExpr.fourth)
      (k, encodeNode (.pair table first second : Node k), slot) =
      tableTruthNat (base k) table first second :=  by
  cases table <;>
    simp_all [TableBounded, TableStepExpr.tableTruth, TableStepExpr.tableTag,
      TableStepExpr.first, TableStepExpr.second, TableStepExpr.third,
      TableStepExpr.fourth, TableStepExpr.slot, TableStepExpr.flag,
      TableStepExpr.base, TableStepExpr.zero, TableStepExpr.one,
      TableStepExpr.bitFirst, TableStepExpr.bitSecond, TableStepExpr.blockSum,
      TableStepExpr.blockOutput, stepFullEnvironment,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      stepRecord, stepFullExponents, encodeNode, encodeTable, tableTagCode,
      tableTruthNat, DyadicMultiplicationNumeric.base,
      RV.Extensions.Structured.Arithmetic.blockOutput] <;> try rfl
  all_goals cases ‹Bool› <;> rfl

theorem weight_quotient_eq (k slot column : Nat) (q : Fin (sourceWidth k))
    (hq : q.val = slot / base k) :
    weight k column q =
      if slot / base k / bitSlots k % columnSlots k = column then
        2 ^ (slot / base k % bitSlots k) else 0 := by
  simp [weight, ExplicitBinaryRows.columnWeight,
    ExplicitBinaryRows.position_column_val, ExplicitBinaryRows.position_bit_val,
    Nat.mod_mul_left_div_self, hq]

theorem weightedRecord_exact (σ : Vocabulary) (n k slot column cutoff : Nat)
    (hs : slot < sourceWidth k * base k) :
    (fun i => (WeightedStep.environment σ n).evaluate (WeightedStep.weightedRecord i)
      (k, encodeNode (.weighted column cutoff : Node k), slot)) =
    nodeRecord (encodeNode
      (if slot % base k < weight k column ⟨slot / base k, by
        have hp := (weighted_source_index k column cutoff slot hs).1
        simpa [hp] using (finProdFinEquiv.symm ⟨slot, hs⟩).1.isLt⟩
       then .feed (slot / base k) else .constant false : Node k)) := by
  let sourceIndex : Fin (sourceWidth k) := ⟨slot / base k, by
    have hp := (weighted_source_index k column cutoff slot hs).1
    simpa [hp] using (finProdFinEquiv.symm ⟨slot, hs⟩).1.isLt⟩
  change (fun i => (WeightedStep.environment σ n).evaluate (WeightedStep.weightedRecord i)
      (k, encodeNode (.weighted column cutoff : Node k), slot)) =
    nodeRecord (encodeNode (if slot % base k < weight k column sourceIndex then
      .feed (slot / base k) else .constant false : Node k))
  rw [weight_quotient_eq k slot column sourceIndex rfl]
  have hbit : 2 ^ (2 + k * 2).log2 * 2 = bitSlots k := by
    simp only [bitSlots, bitSlotExponent, pow_succ]
    rw [show 2 + k * 2 = 2 * k + 2 by omega]
  have hbase : 2 ^ (2 ^ (2 + k * 2).log2 * 2) = base k := by
    exact congrArg (fun e : Nat => 2 ^ e) hbit
  have hcol : 2 ^ k * 2 = columnSlots k := by
    simp only [columnSlots, operandWidth]
    omega
  have hsource : (WeightedStep.environment σ n).evaluate WeightedStep.source
      (k, encodeNode (.weighted column cutoff : Node k), slot) = slot / base k := by
    simp [WeightedStep.source, WeightedStep.environment,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      WeightedStep.exponents, stepRecord, encodeNode, hbase, hbit, hcol]
  by_cases hok : slot % base k <
      (if slot / base k / bitSlots k % columnSlots k = column then
        2 ^ (slot / base k % bitSlots k) else 0)
  ·
    have hokMachine := hok
    rw [← hbase, ← hbit, ← hcol] at hokMachine
    have hokMachineCode : (if _ then (1 : Nat) else 0) = 1 := if_pos hokMachine
    have hokCode : (WeightedStep.environment σ n).evaluate
        (.ifLess WeightedStep.sourceBit WeightedStep.selectedWeight
          (.literal 1) (.literal 0))
        (k, encodeNode (.weighted column cutoff : Node k), slot) = 1 := by
      simp [WeightedStep.sourceBit, WeightedStep.source,
        WeightedStep.sourceColumn, WeightedStep.selectedWeight,
        WeightedStep.environment, NumericExpression.Environment.evaluate,
        NumericExpression.Expr.eval, WeightedStep.exponents, stepRecord,
        encodeNode, hbase, hbit, hcol]
      simpa [base, bitSlots, bitSlotExponent, columnSlots, operandWidth, pow_succ, Nat.mul_two] using hok
    have hlt : NumericExpression.Expr.eval
        (fun i => (WeightedStep.environment σ n).value i
          (k, encodeNode (.weighted column cutoff : Node k), slot))
        (fun i => (WeightedStep.environment σ n).exponent i
          (k, encodeNode (.weighted column cutoff : Node k), slot))
        WeightedStep.sourceBit <
      NumericExpression.Expr.eval
        (fun i => (WeightedStep.environment σ n).value i
          (k, encodeNode (.weighted column cutoff : Node k), slot))
        (fun i => (WeightedStep.environment σ n).exponent i
          (k, encodeNode (.weighted column cutoff : Node k), slot))
        WeightedStep.selectedWeight := by
      change (if _ then 1 else 0) = 1 at hokCode
      by_contra hn
      simp [hn] at hokCode
    simp only [if_pos hok]
    have hltExpanded := hlt
    simp only [encodeNode] at hltExpanded
    have hsourceExpanded := hsource
    simp only [encodeNode] at hsourceExpanded
    funext i
    fin_cases i <;>
      simp [WeightedStep.weightedRecord, NumericExpression.Environment.evaluate,
        NumericExpression.Expr.eval, hltExpanded, hsourceExpanded, hlt, hokCode, hsource, nodeRecord, encodeNode,
        tableTagCode, flagCode, nodeTagCode] <;> try exact hsourceExpanded
  · have hokMachine := hok
    rw [← hbase, ← hbit, ← hcol] at hokMachine
    have hokMachineCode : (if _ then (1 : Nat) else 0) = 0 := if_neg hokMachine
    have hokCode : (WeightedStep.environment σ n).evaluate
        (.ifLess WeightedStep.sourceBit WeightedStep.selectedWeight
          (.literal 1) (.literal 0))
        (k, encodeNode (.weighted column cutoff : Node k), slot) = 0 := by
      simp [WeightedStep.sourceBit, WeightedStep.source,
        WeightedStep.sourceColumn, WeightedStep.selectedWeight,
        WeightedStep.environment, NumericExpression.Environment.evaluate,
        NumericExpression.Expr.eval, WeightedStep.exponents, stepRecord,
        encodeNode, hbase, hbit, hcol]
      simpa [base, bitSlots, bitSlotExponent, columnSlots, operandWidth, pow_succ, Nat.mul_two] using hok
    have hlt : ¬ NumericExpression.Expr.eval
        (fun i => (WeightedStep.environment σ n).value i
          (k, encodeNode (.weighted column cutoff : Node k), slot))
        (fun i => (WeightedStep.environment σ n).exponent i
          (k, encodeNode (.weighted column cutoff : Node k), slot))
        WeightedStep.sourceBit <
      NumericExpression.Expr.eval
        (fun i => (WeightedStep.environment σ n).value i
          (k, encodeNode (.weighted column cutoff : Node k), slot))
        (fun i => (WeightedStep.environment σ n).exponent i
          (k, encodeNode (.weighted column cutoff : Node k), slot))
        WeightedStep.selectedWeight := by
      intro hp
      change (if _ then 1 else 0) = 0 at hokCode
      simp [hp] at hokCode
    simp only [if_neg hok]
    have hltExpanded := hlt
    simp only [encodeNode] at hltExpanded
    have hsourceExpanded := hsource
    simp only [encodeNode] at hsourceExpanded
    funext i
    fin_cases i <;>
      simp [WeightedStep.weightedRecord, NumericExpression.Environment.evaluate,
        NumericExpression.Expr.eval, hltExpanded, hsourceExpanded, hlt, hokCode, hsource, nodeRecord, encodeNode,
        tableTagCode, flagCode, nodeTagCode]

theorem feedRecord_zero_exact (σ : Vocabulary) (n k source : Nat) :
    (fun i => (WeightedStep.environment σ n).evaluate (WeightedStep.feedRecord i)
      (k, encodeNode (.feed source : Node k), 0)) =
    nodeRecord (encodeNode (.rawInput (leftInput k source) : Node k)) := by
  funext i
  fin_cases i <;>
    simp [WeightedStep.feedRecord, WeightedStep.feedLeft, WeightedStep.feedRight,
      WeightedStep.feedSource, WeightedStep.feedSourceRow, WeightedStep.environment,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      WeightedStep.exponents, stepRecord, nodeRecord, encodeNode, leftInput,
      DyadicMultiplicationNumeric.base, sourceWidth, rowSlots, columnSlots,
      operandWidth, bitSlots, tableTagCode, flagCode, Nat.div_div_eq_div_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, pow_add] <;> ring_nf

theorem feedRecord_one_exact (σ : Vocabulary) (n k source : Nat) :
    (fun i => (WeightedStep.environment σ n).evaluate (WeightedStep.feedRecord i)
      (k, encodeNode (.feed source : Node k), 1)) =
    nodeRecord (encodeNode (.rawInput (rightInput k source) : Node k)) := by
  funext i
  fin_cases i <;>
    simp [WeightedStep.feedRecord, WeightedStep.feedLeft, WeightedStep.feedRight,
      WeightedStep.feedSource, WeightedStep.feedSourceRow, WeightedStep.environment,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
      WeightedStep.exponents, stepRecord, nodeRecord, encodeNode, rightInput,
      DyadicMultiplicationNumeric.base, sourceWidth, rowSlots, columnSlots,
      operandWidth, bitSlots, tableTagCode, flagCode, Nat.div_div_eq_div_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, pow_add] <;> ring_nf

set_option maxHeartbeats 1000000 in
/-- The finite dispatch agrees with the semantic child table on every
canonical node and every valid child slot. -/
theorem stepDispatchRecord_exact (σ : Vocabulary) (n k slot : Nat)
    (node : Node k) (next : NodeCode) (hb : NodeBounded node)
    (h : stepCode? k (encodeNode node) slot = some next) :
    stepDispatchRecord σ n (k, encodeNode node, slot) = nodeRecord next := by
  rw [stepCode?_eq, nextCode?_encodeNode] at h
  rcases Option.map_eq_some_iff.mp h with ⟨child, hchild, hcode⟩
  subst next
  cases node with
  | select column bit =>
      by_cases h0 : slot = 0
      · subst slot
        simp [child?, encodeNode] at hchild
        subst child
        exact selectStep_zero_exact σ n k (encodeNode (.select column bit))
      · have h1 : slot = 1 := by
          by_contra h1
          simp [child?, encodeNode, h0, h1] at hchild
        subst slot
        simp [child?, encodeNode, h0] at hchild
        subst child
        exact selectStep_one_exact σ n k (encodeNode (.select column bit))
  | selectBranch column bit carry =>
      by_cases h0 : slot = 0
      · subst slot
        simp [child?, encodeNode] at hchild
        subst child
        exact selectBranch0Step_exact σ n k (encodeNode (.selectBranch column bit carry))
      · have h1 : slot = 1 := by
          by_contra h1
          simp [child?, encodeNode, h0, h1] at hchild
        subst slot
        simp [child?, encodeNode, h0] at hchild
        subst child
        exact selectBranch1Step_exact σ n k (encodeNode (.selectBranch column bit carry))
  | negCarry column =>
      have h0 : slot = 0 := by
        by_contra h0
        simp [child?, encodeNode, h0] at hchild
      subst slot
      simp [child?, encodeNode] at hchild
      subst child
      exact negCarryStep_exact σ n k (encodeNode (.negCarry column))
  | carry column =>
      have hs : slot < column := by
        by_contra hs
        simp [child?, encodeNode, hs] at hchild
      simp [child?, encodeNode, hs] at hchild
      subst child
      exact carryStep_exact σ n k slot (encodeNode (.carry column))
  | carryTerm column witness =>
      have hw : witness < column ∧ slot ≤ column := by
        by_contra hw
        simp [child?, encodeNode, hw] at hchild
      by_cases h0 : slot = 0
      · subst slot
        simp [child?, encodeNode, hw] at hchild
        subst child
        simpa [stepDispatchRecord, encodeNode] using carryTermStep_exact σ n k 0 (encodeNode (.carryTerm column witness : Node k))
      · by_cases hl : witness + 1 < slot
        · simp [child?, encodeNode, hw, h0, hl] at hchild
          subst child
          simpa [stepDispatchRecord, encodeNode, h0, hl] using carryTermStep_exact σ n k slot (encodeNode (.carryTerm column witness : Node k))
        · simp [child?, encodeNode, hw, h0, hl] at hchild
          subst child
          simpa [stepDispatchRecord, encodeNode, h0, hl] using carryTermStep_exact σ n k slot (encodeNode (.carryTerm column witness : Node k))
  | truth2 table =>
      have hs : slot < small k + 1 := by
        by_contra hs
        simp [child?, encodeNode, hs] at hchild
      simp [child?, encodeNode, hs] at hchild
      subst child
      have H := truth2Step_exact σ n k slot (encodeNode (.truth2 table : Node k))
      rw [codedTable_encodeNode_truth2] at H
      change (fun i => (stepValueEnvironment σ n).evaluate (StepBranchExpr.truth2 i)
        (k, encodeNode (.truth2 table : Node k), slot)) =
          nodeRecord (encodeNode (.truth2Inner table slot : Node k))
      exact H
  | eq column value =>
      by_cases h0 : slot = 0
      · subst slot
        simp [child?, encodeNode] at hchild
        subst child
        exact eqStep_zero_exact σ n k (encodeNode (.eq column value))
      · have h1 : slot = 1 := by
          by_contra h1
          simp [child?, encodeNode, h0, h1] at hchild
        subst slot
        simp [child?, encodeNode, h0] at hchild
        subst child
        exact eqStep_one_exact σ n k (encodeNode (.eq column value))
  | negUpper column value =>
      have h0 : slot = 0 := by
        by_contra h0
        simp [child?, encodeNode, h0] at hchild
      subst slot
      simp [child?, encodeNode] at hchild
      subst child
      exact negUpperStep_exact σ n k (encodeNode (.negUpper column value))
  | rawInput index => simp [child?, encodeNode] at hchild
  | constant value => simp [child?, encodeNode] at hchild
  | truth1 table =>
      have hs : slot < small k + 1 := by
        by_contra hs
        simp [child?, tableValue, hs] at hchild
      have ht := evaluate_tableTruth_truth1 σ n k slot table hb
      rw [tableTruthNat_eq] at ht
      by_cases hv : tableValue (base k) table slot 0
      · simp only [child?] at hchild
        rw [if_pos hs, if_pos hv] at hchild
        simp only [Option.some.injEq] at hchild
        subst child
        clear h
        cases table <;> funext i <;> fin_cases i <;>
          simp_all [TableStepExpr.truth1, TableStepExpr.truth2Inner, TableStepExpr.pair, TableStepExpr.tableTag, TableStepExpr.first, TableStepExpr.second, TableStepExpr.third, TableStepExpr.fourth, TableStepExpr.flag, TableStepExpr.slot, TableStepExpr.zero, TableStepExpr.one, TableStepExpr.canonicalSecond, TableStepExpr.canonicalFlag, TableStepExpr.firstColumn, TableStepExpr.secondColumn, stepDispatchRecord, stepFullEnvironment, NumericExpression.Environment.evaluate, NumericExpression.Expr.eval, stepRecord, stepFullExponents, nodeRecord, encodeNode, encodeTable, tableTagCode, nodeTagCode, codedTable, flagCode] <;> rfl
      · simp only [child?] at hchild
        rw [if_pos hs, if_neg hv] at hchild
        simp only [Option.some.injEq] at hchild
        subst child
        clear h
        cases table <;> funext i <;> fin_cases i <;>
          simp_all [TableStepExpr.truth1, TableStepExpr.truth2Inner, TableStepExpr.pair, TableStepExpr.tableTag, TableStepExpr.first, TableStepExpr.second, TableStepExpr.third, TableStepExpr.fourth, TableStepExpr.flag, TableStepExpr.slot, TableStepExpr.zero, TableStepExpr.one, TableStepExpr.canonicalSecond, TableStepExpr.canonicalFlag, TableStepExpr.firstColumn, TableStepExpr.secondColumn, stepDispatchRecord, stepFullEnvironment, NumericExpression.Environment.evaluate, NumericExpression.Expr.eval, stepRecord, stepFullExponents, nodeRecord, encodeNode, encodeTable, tableTagCode, nodeTagCode, codedTable, flagCode] <;> rfl
  | truth2Inner table first =>
      have hs : slot < small k + 1 := by
        by_contra hs
        simp [child?, tableValue, hs] at hchild
      have ht := evaluate_tableTruth_inner σ n k first slot table hb
      rw [tableTruthNat_eq] at ht
      by_cases hv : tableValue (base k) table first slot
      · simp only [child?] at hchild
        rw [if_pos hs, if_pos hv] at hchild
        simp only [Option.some.injEq] at hchild
        subst child
        clear h
        cases table <;> funext i <;> fin_cases i <;>
          simp_all [TableStepExpr.truth1, TableStepExpr.truth2Inner, TableStepExpr.pair, TableStepExpr.tableTag, TableStepExpr.first, TableStepExpr.second, TableStepExpr.third, TableStepExpr.fourth, TableStepExpr.flag, TableStepExpr.slot, TableStepExpr.zero, TableStepExpr.one, TableStepExpr.canonicalSecond, TableStepExpr.canonicalFlag, TableStepExpr.firstColumn, TableStepExpr.secondColumn, stepDispatchRecord, stepFullEnvironment, NumericExpression.Environment.evaluate, NumericExpression.Expr.eval, stepRecord, stepFullExponents, nodeRecord, encodeNode, encodeTable, tableTagCode, nodeTagCode, codedTable, flagCode] <;> rfl
      · simp only [child?] at hchild
        rw [if_pos hs, if_neg hv] at hchild
        simp only [Option.some.injEq] at hchild
        subst child
        clear h
        cases table <;> funext i <;> fin_cases i <;>
          simp_all [TableStepExpr.truth1, TableStepExpr.truth2Inner, TableStepExpr.pair, TableStepExpr.tableTag, TableStepExpr.first, TableStepExpr.second, TableStepExpr.third, TableStepExpr.fourth, TableStepExpr.flag, TableStepExpr.slot, TableStepExpr.zero, TableStepExpr.one, TableStepExpr.canonicalSecond, TableStepExpr.canonicalFlag, TableStepExpr.firstColumn, TableStepExpr.secondColumn, stepDispatchRecord, stepFullEnvironment, NumericExpression.Environment.evaluate, NumericExpression.Expr.eval, stepRecord, stepFullExponents, nodeRecord, encodeNode, encodeTable, tableTagCode, nodeTagCode, codedTable, flagCode] <;> rfl
  | pair table first second =>
      have ht := evaluate_tableTruth_pair σ n k first second slot table hb
      rw [tableTruthNat_eq] at ht
      have hv : tableValue (base k) table first second := by
        by_contra hv
        simp only [child?] at hchild
        rw [if_neg hv] at hchild
        contradiction
      by_cases h0 : slot = 0
      · subst slot
        simp only [child?] at hchild
        rw [if_pos hv] at hchild
        simp only [ite_true, Option.some.injEq] at hchild
        subst child
        clear h
        cases table <;> funext i <;> fin_cases i <;>
          simp_all [TableStepExpr.truth1, TableStepExpr.truth2Inner, TableStepExpr.pair, TableStepExpr.tableTag, TableStepExpr.first, TableStepExpr.second, TableStepExpr.third, TableStepExpr.fourth, TableStepExpr.flag, TableStepExpr.slot, TableStepExpr.zero, TableStepExpr.one, TableStepExpr.canonicalSecond, TableStepExpr.canonicalFlag, TableStepExpr.firstColumn, TableStepExpr.secondColumn, stepDispatchRecord, stepFullEnvironment, NumericExpression.Environment.evaluate, NumericExpression.Expr.eval, stepRecord, stepFullExponents, nodeRecord, encodeNode, encodeTable, tableTagCode, nodeTagCode, codedTable, flagCode] <;> rfl
      · have h1 : slot = 1 := by
          by_contra h1
          simp only [child?] at hchild
          rw [if_pos hv, if_neg h0, if_neg h1] at hchild
          contradiction
        subst slot
        simp only [child?] at hchild
        rw [if_pos hv, if_neg h0] at hchild
        simp only [if_true, Option.some.injEq] at hchild
        subst child
        clear h
        cases table <;> funext i <;> fin_cases i <;>
          simp_all [TableStepExpr.truth1, TableStepExpr.truth2Inner, TableStepExpr.pair, TableStepExpr.tableTag, TableStepExpr.first, TableStepExpr.second, TableStepExpr.third, TableStepExpr.fourth, TableStepExpr.flag, TableStepExpr.slot, TableStepExpr.zero, TableStepExpr.one, TableStepExpr.canonicalSecond, TableStepExpr.canonicalFlag, TableStepExpr.firstColumn, TableStepExpr.secondColumn, stepDispatchRecord, stepFullEnvironment, NumericExpression.Environment.evaluate, NumericExpression.Expr.eval, stepRecord, stepFullExponents, nodeRecord, encodeNode, encodeTable, tableTagCode, nodeTagCode, codedTable, flagCode] <;> rfl
  | weighted column cutoff =>
      have hs : slot < sourceWidth k * base k := by
        by_contra hs
        simp [child?, hs] at hchild
      rw [child_weighted_eq k column cutoff slot hs] at hchild
      let p : Fin (sourceWidth k) × Fin (base k) := finProdFinEquiv.symm ⟨slot, hs⟩
      have hp := weighted_source_index k column cutoff slot hs
      let q : Fin (sourceWidth k) := ⟨slot / base k, by
        simpa [p, hp.1] using p.1.isLt⟩
      have hq : q = p.1 := Fin.ext (by simpa only [q] using hp.1.symm)
      by_cases hw : p.2.val < weight k column p.1
      · rw [if_pos hw] at hchild
        simp only [Option.some.injEq] at hchild
        subst child
        have hwPrime : slot % base k < weight k column q := by
          rw [← hp.2, hq]
          exact hw
        have W := weightedRecord_exact σ n k slot column cutoff hs
        have hcond : slot % base k < weight k column
            ⟨slot / base k, by
              have hpi := (weighted_source_index k column cutoff slot hs).1
              simpa [hpi] using (finProdFinEquiv.symm ⟨slot, hs⟩).1.isLt⟩ := by
          convert hwPrime using 1
        rw [if_pos hcond] at W
        simpa [stepDispatchRecord, encodeNode] using W
      · rw [if_neg hw] at hchild
        simp only [Option.some.injEq] at hchild
        subst child
        have hwPrime : ¬ slot % base k < weight k column q := by
          rw [← hp.2, hq]
          exact hw
        have W := weightedRecord_exact σ n k slot column cutoff hs
        have hcond : ¬ slot % base k < weight k column
            ⟨slot / base k, by
              have hpi := (weighted_source_index k column cutoff slot hs).1
              simpa [hpi] using (finProdFinEquiv.symm ⟨slot, hs⟩).1.isLt⟩ := by
          intro hc
          apply hwPrime
          convert hc using 1
        rw [if_neg hcond] at W
        simpa [stepDispatchRecord, encodeNode] using W
  | feed source =>
      have hg : source < sourceWidth k ∧ feedSelected k source := by
        by_contra hg
        simp [child?, hg] at hchild
      by_cases h0 : slot = 0
      · subst slot
        simp [child?, hg] at hchild
        subst child
        simpa [stepDispatchRecord, encodeNode] using feedRecord_zero_exact σ n k source
      · have h1 : slot = 1 := by
          by_contra h1
          simp [child?, hg, h0, h1] at hchild
        subst slot
        simp [child?, hg, h0] at hchild
        subst child
        simpa [stepDispatchRecord, encodeNode] using feedRecord_one_exact σ n k source

/-- Concrete three-field source for the nested dyadic base.  Its first field is
the actual normalized-input width and therefore supplies the linear output
budget; the second is the arithmetic input of the bit-slot mask machine. -/
def baseFields (σ : Vocabulary) (n k : Nat) : Fin 3 → Nat :=
  ![Layout.width σ n k, 2*k+2, 0]

def baseInputEncoding (σ : Vocabulary) (n k : Nat) : List Bool :=
  RecordProjection.encodeRecord (baseFields σ n k)

noncomputable def baseFieldWitness (σ : Vocabulary) (n : Nat) (j : Fin 3) :
    WordLinearWitness (baseInputEncoding σ n) Computability.encodeNat
      (fun k => baseFields σ n k j) :=
  (RecordProjection.witness j).reindex (baseInputEncoding σ n)
    (baseFields σ n) (by intro k; rfl)

/-- The nested block base is generated from fields actually parsed from the
same input.  The exponent is computed by LengthMask; its power is then emitted
by the bounded countdown machine using the retained layout-width field. -/
noncomputable def baseWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (baseInputEncoding σ n) Computability.encodeNat
      (fun k => base k) := by
  let budgetMachine := baseFieldWitness σ n 0
  let twiceValueMachine := baseFieldWitness σ n 1
  let twiceEncoding := fun k => Computability.encodeNat (2*k+2)
  let twiceMachine : WordLinearWitness (baseInputEncoding σ n) twiceEncoding id :=
    twiceValueMachine.outputCongr twiceEncoding id (by intro k; rfl)
  let exponentMachine :=
    (twiceMachine.comp LayoutMask.bitSlots).outputCongr Computability.encodeNat
      bitSlots (by intro k; rfl)
  have hbound (k : Nat) :
      bitSlots k ≤
        4 * ((Computability.encodeNat (Layout.width σ n k)).length + 1) := by
    have hs := bitSlots_le k
    rw [Model.Timed.width_eq_pow, Model.Timed.encodeNat_pow_two]
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.add_zero]
    omega
  exact (BoundedPowerTwo.lift
    (fun k => Layout.width σ n k) bitSlots budgetMachine exponentMachine hbound
    ).outputCongr Computability.encodeNat (fun k => base k) (by intro k; rfl)


noncomputable def operandWidthWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (baseInputEncoding σ n) Computability.encodeNat
      operandWidth := by
  let layoutValueMachine := baseFieldWitness σ n 0
  let layoutEncoding := fun k => Computability.encodeNat (Layout.width σ n k)
  let layoutMachine :
      WordLinearWitness (baseInputEncoding σ n) layoutEncoding id :=
    layoutValueMachine.outputCongr layoutEncoding id (by intro k; rfl)
  exact (layoutMachine.comp (LayoutMask.operandWidth σ n)).outputCongr
    Computability.encodeNat operandWidth (by intro k; rfl)

def radixExponents (k : Nat) : Fin 3 → Nat :=
  ![k, bitSlotExponent k, bitSlots k]

/-- Actual numeric-expression environment for the three multiplication
radices: operand width, padded bit-slot width, and the nested block base. -/
noncomputable def radixEnvironment (σ : Vocabulary) (n : Nat) :
    NumericExpression.Environment (baseInputEncoding σ n) 3 3 where
  value := fun i k => baseFields σ n k i
  exponent := fun i k => radixExponents k i
  valueMachine := fun i => baseFieldWitness σ n i
  powerMachine := fun i =>
    Fin.cases (operandWidthWitness σ n)
      (fun j => Fin.cases
        ((baseFieldWitness σ n 1).outputCongr
          (fun k => Computability.encodeNat (2*k+2)) id (by intro k; rfl)
          |>.comp LayoutMask.bitSlots
          |>.outputCongr Computability.encodeNat
            (fun k => 2 ^ bitSlotExponent k) (by intro k; rfl))
        (fun j => (baseWitness σ n).outputCongr Computability.encodeNat
          (fun k => 2 ^ radixExponents k j.succ.succ) (by
            intro k
            fin_cases j
            rfl)) j) i


namespace StepExpr

open NumericExpression

def operand : Expr 3 3 := .power 0
def bitWidth : Expr 3 3 := .power 1
def blockBase : Expr 3 3 := .power 2
def columns : Expr 3 3 := .add operand operand
def rows : Expr 3 3 := .shift 0 operand
def source : Expr 3 3 := .shift 0 (.shift 0 (.shift 1 columns))
def output : Expr 3 3 := .shift 1 (.add columns (.literal 1))
def weightedArity : Expr 3 3 := .shift 2 source

end StepExpr

noncomputable def columnSlotsWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (baseInputEncoding σ n) Computability.encodeNat
      columnSlots :=
  ((radixEnvironment σ n).compile StepExpr.columns).outputCongr
    Computability.encodeNat columnSlots (by
      intro k
      simp [NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
        StepExpr.columns, StepExpr.operand, radixEnvironment, radixExponents,
        columnSlots, operandWidth])

noncomputable def rowSlotsWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (baseInputEncoding σ n) Computability.encodeNat rowSlots :=
  ((radixEnvironment σ n).compile StepExpr.rows).outputCongr
    Computability.encodeNat rowSlots (by
      intro k
      simp [NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
        StepExpr.rows, StepExpr.operand, radixEnvironment, radixExponents,
        rowSlots, operandWidth])

noncomputable def sourceWidthWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (baseInputEncoding σ n) Computability.encodeNat sourceWidth :=
  ((radixEnvironment σ n).compile StepExpr.source).outputCongr
    Computability.encodeNat sourceWidth (by
      intro k
      simp [NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
        StepExpr.source, StepExpr.columns, StepExpr.operand, radixEnvironment,
        radixExponents, sourceWidth, rowSlots, columnSlots, operandWidth,
        bitSlots]
      ring)

noncomputable def outputWidthWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (baseInputEncoding σ n) Computability.encodeNat outputWidth :=
  ((radixEnvironment σ n).compile StepExpr.output).outputCongr
    Computability.encodeNat outputWidth (by
      intro k
      simp [NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
        StepExpr.output, StepExpr.columns, StepExpr.operand, radixEnvironment,
        radixExponents, outputWidth, columnSlots, operandWidth, bitSlots])

noncomputable def weightedArityWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (baseInputEncoding σ n) Computability.encodeNat
      (fun k => sourceWidth k * base k) :=
  ((radixEnvironment σ n).compile StepExpr.weightedArity).outputCongr
    Computability.encodeNat (fun k => sourceWidth k * base k) (by
      intro k
      simp [NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
        StepExpr.weightedArity, StepExpr.source, StepExpr.columns,
        StepExpr.operand, radixEnvironment, radixExponents, sourceWidth,
        rowSlots, columnSlots, operandWidth, bitSlots,
        DyadicMultiplicationNumeric.base]
      ring)

end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery
