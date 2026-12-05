module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryStepWitness
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationAffineIndexed
public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryDescriptor

open RV.Extensions
open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Machines.NumericExpression
open RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
open Arithmetic.MultiplicationQuery
open Arithmetic.DyadicExplicitMultiplication
open Arithmetic.DyadicMultiplicationNumeric
open ArithmeticSourceDescriptor

noncomputable section

set_option maxHeartbeats 5000000

structure State where
  level : Nat
  node : Node level
  bounded : NodeBounded node

variable (σ : Vocabulary) (n : Nat)

def fields (s : State) : Fin 8 → Nat :=
  ![Layout.width σ n s.level, nodeTagCode (encodeNode s.node).tag,
    tableTagCode (encodeNode s.node).tableTag, (encodeNode s.node).first,
    (encodeNode s.node).second, (encodeNode s.node).third,
    (encodeNode s.node).fourth, flagCode (encodeNode s.node).flag]

def stateEncoding (s : State) : List Bool :=
  nodeEncoding (fields σ n) s

@[simp] theorem stateEncoding_eq (s : State) :
    stateEncoding σ n s = RecordProjection.encodeRecord
      (Fin.cons (Layout.width σ n s.level) (nodeRecord (encodeNode s.node))) := by
  rfl

@[simp] theorem childEncoding_eq (s : State) (slot : Nat) :
    childEncoding (fields σ n) (s,slot) =
      stepInputEncoding σ n (s.level,encodeNode s.node,slot) := by
  rfl

namespace MetadataExpr

abbrev E := Expr 9 6

def tagField : E := .field 1
def tableTag : E := .field 2
def first : E := .field 3
def second : E := .field 4
def third : E := .field 5
def fourth : E := .field 6
def flag : E := .field 7
def zero : E := .literal 0
def one : E := .literal 1
def two : E := .literal 2
def succ (x : E) : E := .add x one
def tagIs (tag : NodeTag) (yes no : E) : E :=
  .ifEqual tagField (.literal (nodeTagCode tag)) yes no

def operand : E := .power 0
def bitWidth : E := .power 1
def blockBase : E := .power 2
def columns : E := .add operand operand
def sourceWidth : E := .shift 0 (.shift 0 (.shift 1 columns))
def weightedArity : E := .shift 2 sourceWidth
def smallSucc : E := .shift 2 blockBase

def sourceQuot : E := .high 1 first
def sourceColumn : E :=
  .add (.low 0 sourceQuot) (.shift 0 (.low 3 (.high 0 sourceQuot)))
def sourceRow : E := .high 3 (.high 0 sourceQuot)
def feedLeft : E := .high 0 sourceRow
def feedSelected : E :=
  .ifEqual (.add (.shift 1 sourceColumn) (.low 1 first))
    (.add feedLeft (.low 0 sourceRow)) one zero
def validFeed (yes no : E) : E :=
  .ifLess first sourceWidth (.ifEqual feedSelected one yes no) no

def tableTruth : E := TableStepExpr.tableTruth third fourth

def tagCode : E :=
  tagIs .select (.literal 3)
  (tagIs .selectBranch (.literal 3)
  (tagIs .negCarry (.literal 2)
  (tagIs .carry (.literal 3)
  (tagIs .carryTerm (.ifLess second first (.literal 3) (.literal 1))
  (tagIs .truth1 (.literal 3)
  (tagIs .truth2 (.literal 3)
  (tagIs .truth2Inner (.literal 3)
  (tagIs .pair (.ifEqual tableTruth one (.literal 3) (.literal 1))
  (tagIs .eq (.literal 3)
  (tagIs .negUpper (.literal 2)
  (tagIs .weighted (.literal 3)
  (tagIs .feed (validFeed (.literal 3) (.literal 1))
  (tagIs .rawInput (.ifLess first columns zero one)
  one)))))))))))))

def arity : E :=
  tagIs .select two
  (tagIs .selectBranch two
  (tagIs .negCarry one
  (tagIs .carry first
  (tagIs .carryTerm (.ifLess second first (succ first) zero)
  (tagIs .truth1 smallSucc
  (tagIs .truth2 smallSucc
  (tagIs .truth2Inner smallSucc
  (tagIs .pair (.ifEqual tableTruth one two zero)
  (tagIs .eq two
  (tagIs .negUpper one
  (tagIs .weighted weightedArity
  (tagIs .feed (validFeed two zero)
  zero))))))))))))

def cutoff : E :=
  tagIs .select one
  (tagIs .selectBranch two
  (tagIs .carry one
  (tagIs .carryTerm (.ifLess second first (succ first) zero)
  (tagIs .truth1 one
  (tagIs .truth2 one
  (tagIs .truth2Inner one
  (tagIs .pair (.ifEqual tableTruth one two zero)
  (tagIs .eq two
  (tagIs .weighted second
  (tagIs .feed (validFeed two zero)
  zero))))))))))

def inputIndex : E := tagIs .rawInput first zero
def constantBit : E := tagIs .constant flag zero

end MetadataExpr


def queryOfState (s : State) : Nat × NodeCode × Nat :=
  (s.level, encodeNode s.node, 0)

def metadataValue (term : Expr 9 6) (s : State) : Nat :=
  (stepFullEnvironment σ n).evaluate term (queryOfState s)

noncomputable def appendZeroWitness :
    WordLinearWitness (stateEncoding σ n) (stepInputEncoding σ n) queryOfState := by
  let f : Fin 9 → State → Nat := fun i s => Fin.append (fields σ n s) ![0] i
  have W : ∀ i, WordLinearWitness (stateEncoding σ n) Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (m := 8) (n := 1) (fun j => ?_) (fun j => ?_) i
    · exact ((RecordProjection.witness j).reindex (stateEncoding σ n)
        (fields σ n) (by intro s; rfl)).outputCongr Computability.encodeNat
          (f (j.castAdd 1)) (by intro s; simp [f])
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      exact (WordConstant.witness (stateEncoding σ n) (Computability.encodeNat 0)).outputCongr
        Computability.encodeNat (f (Fin.natAdd 8 (0 : Fin 1))) (by intro s; change Computability.encodeNat 0 = Computability.encodeNat 0; rfl)
  exact (WordLinearWitness.record 9 f W).outputCongr (stepInputEncoding σ n)
    queryOfState (by
      intro s
      congr 1
      funext i
      fin_cases i <;> rfl)


@[simp] theorem metadataValue_field (i : Fin 9) (s : State) :
    metadataValue σ n (.field i) s =
      stepRecord σ n s.level (encodeNode s.node) 0 i := rfl

@[simp] theorem metadataValue_power (i : Fin 6) (s : State) :
    metadataValue σ n (.power i) s = 2 ^ stepFullExponents (queryOfState s) i := rfl

@[simp] theorem metadataValue_literal (v : Nat) (s : State) :
    metadataValue σ n (.literal v) s = v := rfl

@[simp] theorem metadataValue_add (a b : Expr 9 6) (s : State) :
    metadataValue σ n (.add a b) s = metadataValue σ n a s + metadataValue σ n b s := rfl

@[simp] theorem metadataValue_predecessor (a : Expr 9 6) (s : State) :
    metadataValue σ n (.predecessor a) s = metadataValue σ n a s - 1 := rfl

@[simp] theorem metadataValue_low (i : Fin 6) (a : Expr 9 6) (s : State) :
    metadataValue σ n (.low i a) s = metadataValue σ n a s % 2 ^ stepFullExponents (queryOfState s) i := rfl

@[simp] theorem metadataValue_high (i : Fin 6) (a : Expr 9 6) (s : State) :
    metadataValue σ n (.high i a) s = metadataValue σ n a s / 2 ^ stepFullExponents (queryOfState s) i := rfl

@[simp] theorem metadataValue_shift (i : Fin 6) (a : Expr 9 6) (s : State) :
    metadataValue σ n (.shift i a) s = metadataValue σ n a s * 2 ^ stepFullExponents (queryOfState s) i := rfl

@[simp] theorem metadataValue_ifEqual (a b yes no : Expr 9 6) (s : State) :
    metadataValue σ n (.ifEqual a b yes no) s =
      if metadataValue σ n a s = metadataValue σ n b s then
        metadataValue σ n yes s else metadataValue σ n no s := rfl

@[simp] theorem metadataValue_ifLess (a b yes no : Expr 9 6) (s : State) :
    metadataValue σ n (.ifLess a b yes no) s =
      if metadataValue σ n a s < metadataValue σ n b s then
        metadataValue σ n yes s else metadataValue σ n no s := rfl

@[simp] theorem metadataValue_tagField (s : State) :
    metadataValue σ n MetadataExpr.tagField s = nodeTagCode (encodeNode s.node).tag := rfl

@[simp] theorem metadataValue_tagIs (tag : NodeTag) (yes no : Expr 9 6) (s : State) :
    metadataValue σ n (MetadataExpr.tagIs tag yes no) s =
      if (encodeNode s.node).tag = tag then metadataValue σ n yes s
      else metadataValue σ n no s := by
  simp [MetadataExpr.tagIs, nodeTagCode_injective.eq_iff]

@[simp] theorem metadataValue_tableTag (s : State) :
    metadataValue σ n MetadataExpr.tableTag s = tableTagCode (encodeNode s.node).tableTag := rfl

@[simp] theorem metadataValue_first (s : State) :
    metadataValue σ n MetadataExpr.first s = (encodeNode s.node).first := rfl

@[simp] theorem metadataValue_second (s : State) :
    metadataValue σ n MetadataExpr.second s = (encodeNode s.node).second := rfl

@[simp] theorem metadataValue_third (s : State) :
    metadataValue σ n MetadataExpr.third s = (encodeNode s.node).third := rfl

@[simp] theorem metadataValue_fourth (s : State) :
    metadataValue σ n MetadataExpr.fourth s = (encodeNode s.node).fourth := rfl

@[simp] theorem metadataValue_flag (s : State) :
    metadataValue σ n MetadataExpr.flag s = flagCode (encodeNode s.node).flag := rfl

@[simp] theorem metadataValue_operand (s : State) :
    metadataValue σ n MetadataExpr.operand s = operandWidth s.level := rfl

@[simp] theorem metadataValue_bitWidth (s : State) :
    metadataValue σ n MetadataExpr.bitWidth s = bitSlots s.level := rfl

@[simp] theorem metadataValue_blockBase (s : State) :
    metadataValue σ n MetadataExpr.blockBase s = base s.level := rfl

@[simp] theorem stepFullExponents_query_zero (s : State) :
    stepFullExponents (queryOfState s) 0 = s.level := rfl

@[simp] theorem stepFullExponents_query_one (s : State) :
    stepFullExponents (queryOfState s) 1 = bitSlotExponent s.level := rfl

@[simp] theorem stepFullExponents_query_two (s : State) :
    stepFullExponents (queryOfState s) 2 = bitSlots s.level := rfl

@[simp] theorem stepFullExponents_query_three (s : State) :
    stepFullExponents (queryOfState s) 3 = 1 := rfl

@[simp] theorem metadataValue_columns (s : State) :
    metadataValue σ n MetadataExpr.columns s = columnSlots s.level := by
  simp [MetadataExpr.columns, columnSlots]

@[simp] theorem metadataValue_sourceWidth (s : State) :
    metadataValue σ n MetadataExpr.sourceWidth s = sourceWidth s.level := by
  simp [MetadataExpr.sourceWidth, MetadataExpr.columns, sourceWidth, columnSlots,
    rowSlots, operandWidth, pow_add]
  ring

@[simp] theorem metadataValue_validFeed_feed (yes no : Expr 9 6)
    (k source : Nat) (hb : NodeBounded (.feed source : Node k)) :
    metadataValue σ n (MetadataExpr.validFeed yes no)
        { level := k, node := .feed source, bounded := hb } =
      if source < sourceWidth k ∧ feedSelected k source then
        metadataValue σ n yes { level := k, node := .feed source, bounded := hb }
      else metadataValue σ n no { level := k, node := .feed source, bounded := hb } := by
  have hcolumn (q : Nat) :
      q % operandWidth k + (q / operandWidth k % 2) * operandWidth k =
        q % (operandWidth k * 2) := by
    simpa [Nat.mul_comm] using (Nat.mod_mul (x := q) (a := operandWidth k) (b := 2)).symm
  have hquot :
      (source % (columnSlots k * bitSlots k)) / bitSlots k =
        source / bitSlots k % columnSlots k := by
    rw [Nat.mod_mul_left_div_self]
  have hrem :
      (source % (columnSlots k * bitSlots k)) % bitSlots k =
        source % bitSlots k := by
    rw [Nat.mod_mul_left_mod]
  have hflat :
      ((source % (columnSlots k * bitSlots k)) / bitSlots k) * bitSlots k +
          (source % (columnSlots k * bitSlots k)) % bitSlots k =
        (source / bitSlots k % columnSlots k) * bitSlots k + source % bitSlots k := by
    rw [hquot, hrem]
  have hrow :
      source / bitSlots k / columnSlots k =
        source / (columnSlots k * bitSlots k) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hcolValue :
      metadataValue σ n MetadataExpr.sourceColumn
          { level := k, node := .feed source, bounded := hb } =
        (source % (columnSlots k * bitSlots k)) / bitSlots k := by
    simp [MetadataExpr.sourceColumn, MetadataExpr.sourceQuot, encodeNode,
      queryOfState, operandWidth, stepFullExponents]
    rw [hcolumn]
    rw [show operandWidth k * 2 = columnSlots k by simp [columnSlots]; omega]
    exact hquot.symm
  have hrowValue :
      metadataValue σ n MetadataExpr.sourceRow
          { level := k, node := .feed source, bounded := hb } =
        source / (columnSlots k * bitSlots k) := by
    simp [MetadataExpr.sourceRow, MetadataExpr.sourceQuot, encodeNode,
      queryOfState, operandWidth, stepFullExponents, Nat.div_div_eq_div_mul]
    congr 1
    simp [operandWidth, bitSlots, columnSlots]
    ring
  have hfeedValue :
      metadataValue σ n MetadataExpr.feedSelected
          { level := k, node := .feed source, bounded := hb } =
        if feedSelected k source then 1 else 0 := by
    simp [MetadataExpr.feedSelected, MetadataExpr.feedLeft, hcolValue, hrowValue,
      MetadataExpr.one, MetadataExpr.zero, feedSelected, encodeNode,
      queryOfState, stepFullExponents, decide_eq_true_eq]
  by_cases hs : source < sourceWidth k
  · simp [MetadataExpr.validFeed, hs, hfeedValue, encodeNode, MetadataExpr.one]
  · simp [MetadataExpr.validFeed, hs, encodeNode]

theorem feed_eq_false_of_not_selected (k source : Nat)
    (hs : source < sourceWidth k) (hf : feedSelected k source ≠ true) :
    feed k (⟨source, hs⟩ : Fin (sourceWidth k)) = .const false := by
  let addr : Fin (sourceWidth k) := ⟨source, hs⟩
  let p := ExplicitBinaryRows.position addr
  have ho : ¬((finProdFinEquiv p.2).val =
      (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val) := by
    intro h
    exact hf ((feedSelected_iff k source hs).mpr (by simpa [p, addr] using h))
  simp only [feed]
  rw [if_neg]
  simpa [p, addr] using ho

theorem small_succ_eq_base_sq (k : Nat) :
    small k + 1 = base k * base k := by
  apply Nat.sub_add_cancel
  have hp : 0 < base k := Nat.two_pow_pos _
  nlinarith

@[simp] theorem metadataValue_tableTruth_pair (k : Nat) (table : Table)
    (first second : Nat) (hb : NodeBounded (.pair table first second)) :
    metadataValue σ n MetadataExpr.tableTruth
        { level := k, node := .pair table first second, bounded := hb } =
      if tableValue (base k) table first second then 1 else 0 := by
  have ht := evaluate_tableTruth_pair σ n k first second 0 table hb
  rw [tableTruthNat_eq] at ht
  exact ht

noncomputable def metadataWitness (term : Expr 9 6) :
    WordLinearWitness (stateEncoding σ n) Computability.encodeNat
      (metadataValue σ n term) :=
  (appendZeroWitness σ n).comp ((stepFullEnvironment σ n).compile term)

def sourceTag (s : State) : Nat := metadataValue σ n MetadataExpr.tagCode s
def sourceArity (s : State) : Nat := metadataValue σ n MetadataExpr.arity s
def sourceCutoff (s : State) : Nat := metadataValue σ n MetadataExpr.cutoff s
def sourceInput (s : State) : Nat := metadataValue σ n MetadataExpr.inputIndex s
def sourceConstant (s : State) : Nat := metadataValue σ n MetadataExpr.constantBit s
theorem sourceArity_eq (s : State) :
    sourceArity σ n s = arity s.node := by
  rcases s with ⟨k,node,hb⟩
  cases node <;>
    simp only [sourceArity, MetadataExpr.arity, metadataValue_tagIs] <;>
    simp [                   MetadataExpr.zero, MetadataExpr.one, MetadataExpr.two, MetadataExpr.succ,
      MetadataExpr.smallSucc, MetadataExpr.weightedArity,
      
                  encodeNode, encodeTable, nodeTagCode,
      tableTagCode, flagCode,
      DyadicMultiplicationNumeric.arity, DyadicMultiplicationNumeric.base,
      sourceWidth, rowSlots, columnSlots, operandWidth, bitSlots,
      small_succ_eq_base_sq, Nat.div_div_eq_div_mul, pow_add,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  all_goals try ring_nf
  all_goals try { split <;> simp_all [DyadicMultiplicationNumeric.nodeTag, nodeValue] }
  all_goals try omega
  all_goals split <;> simp_all

@[simp] theorem thresholdTagCode_ite (p : Prop) [Decidable p] :
    (if p then 3 else 1) =
      match (if p then ArithmeticSourceDescriptor.Tag.threshold else .constant) with
      | .input => 0 | .constant => 1 | .negation => 2 | .threshold => 3 := by
  by_cases h : p <;> simp [h]

@[simp] theorem inputTagCode_ite (p : Prop) [Decidable p] :
    (if p then 0 else 1) =
      match (if p then ArithmeticSourceDescriptor.Tag.input else .constant) with
      | .input => 0 | .constant => 1 | .negation => 2 | .threshold => 3 := by
  by_cases h : p <;> simp [h]

theorem sourceTag_eq (s : State) :
    sourceTag σ n s = match nodeTag s.node with | .input => 0 | .constant => 1 | .negation => 2 | .threshold => 3 := by
  rcases s with ⟨k,node,hb⟩
  cases node <;>
    simp only [sourceTag, MetadataExpr.tagCode, metadataValue_tagIs] <;>
    simp [queryOfState, stepFullExponents, MetadataExpr.zero,
      MetadataExpr.one, MetadataExpr.two, MetadataExpr.succ,
      MetadataExpr.smallSucc, MetadataExpr.weightedArity,
      
                  encodeNode, encodeTable, nodeTagCode,
      tableTagCode, flagCode,
      DyadicMultiplicationNumeric.arity, DyadicMultiplicationNumeric.cutoff,
      DyadicMultiplicationNumeric.nodeTag, DyadicMultiplicationNumeric.base,
      sourceWidth, rowSlots, columnSlots, operandWidth, bitSlots,
      small_succ_eq_base_sq, Nat.div_div_eq_div_mul, pow_add,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      thresholdTagCode_ite, inputTagCode_ite]
  all_goals try ring_nf
  all_goals try { split <;> simp_all [DyadicMultiplicationNumeric.nodeTag, nodeValue] }
  all_goals try omega
  all_goals try { split <;> simp_all }
  case carryTerm column witness =>
    by_cases h : witness < column <;> simp [h]

theorem sourceCutoff_eq (s : State) :
    sourceCutoff σ n s = cutoff s.node := by
  rcases s with ⟨k,node,hb⟩
  cases node <;>
    simp only [sourceCutoff, MetadataExpr.cutoff, metadataValue_tagIs] <;>
    simp [queryOfState, stepFullExponents, MetadataExpr.zero,
      MetadataExpr.one, MetadataExpr.two, MetadataExpr.succ,
      MetadataExpr.smallSucc, MetadataExpr.weightedArity,
      
                  encodeNode, encodeTable, nodeTagCode,
      tableTagCode, flagCode,
      DyadicMultiplicationNumeric.arity, DyadicMultiplicationNumeric.cutoff,
      DyadicMultiplicationNumeric.nodeTag, DyadicMultiplicationNumeric.base,
      sourceWidth, rowSlots, columnSlots, operandWidth, bitSlots,
      small_succ_eq_base_sq, Nat.div_div_eq_div_mul, pow_add,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  all_goals try ring_nf
  all_goals try { split <;> simp_all [DyadicMultiplicationNumeric.nodeTag, nodeValue] }
  all_goals try omega
  all_goals split <;> simp_all

theorem sourceInput_eq (s : State) :
    sourceInput σ n s = match s.node with | .rawInput index => index | _ => 0 := by
  rcases s with ⟨k,node,hb⟩
  cases node <;>
    simp only [sourceInput, MetadataExpr.inputIndex, metadataValue_tagIs] <;>
    simp [queryOfState, stepFullExponents, MetadataExpr.zero,
      MetadataExpr.one, MetadataExpr.two, MetadataExpr.succ,
      MetadataExpr.smallSucc, MetadataExpr.weightedArity,
      
                  encodeNode, encodeTable, nodeTagCode,
      tableTagCode, flagCode,
      DyadicMultiplicationNumeric.arity, DyadicMultiplicationNumeric.cutoff,
      DyadicMultiplicationNumeric.nodeTag, DyadicMultiplicationNumeric.base,
      sourceWidth, rowSlots, columnSlots, operandWidth, bitSlots,
      small_succ_eq_base_sq, Nat.div_div_eq_div_mul, pow_add,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  all_goals try ring_nf
  all_goals try { split <;> simp_all [DyadicMultiplicationNumeric.nodeTag, nodeValue] }
  all_goals try omega

theorem sourceConstant_eq (s : State) :
    sourceConstant σ n s = if h : nodeTag s.node = .constant then (if nodeValue s.node then 1 else 0) else 0 := by
  rcases s with ⟨k,node,hb⟩
  cases node <;>
    simp only [sourceConstant, MetadataExpr.constantBit, metadataValue_tagIs] <;>
    simp [queryOfState, stepFullExponents, MetadataExpr.zero,
      MetadataExpr.one, MetadataExpr.two, MetadataExpr.succ,
      MetadataExpr.smallSucc, MetadataExpr.weightedArity,
      
                  encodeNode, encodeTable, nodeTagCode,
      tableTagCode, flagCode,
      DyadicMultiplicationNumeric.arity, DyadicMultiplicationNumeric.cutoff,
      DyadicMultiplicationNumeric.nodeTag, DyadicMultiplicationNumeric.base,
      sourceWidth, rowSlots, columnSlots, operandWidth, bitSlots,
      small_succ_eq_base_sq, Nat.div_div_eq_div_mul, pow_add,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  all_goals try ring_nf
  all_goals try { split <;> simp_all [DyadicMultiplicationNumeric.nodeTag, nodeValue] }
  all_goals try omega
  all_goals simp [nodeValue]
  all_goals rfl

def exponent (s : State) : Nat := 64 + 32*s.level

def child (s : State) (slot : Nat) : State :=
  ⟨s.level, childTotal s.node slot, nodeBounded_childTotal s.node slot s.bounded⟩

noncomputable def childStateWitness :
    WordLinearWitness (childEncoding (fields σ n))
      (stateEncoding σ n) Prod.fst := by
  let f : Fin 8 → (State × Nat) → Nat := fun i q => fields σ n q.1 i
  have W : ∀ i, WordLinearWitness (childEncoding (fields σ n))
      Computability.encodeNat (f i) := by
    intro i
    exact ((RecordProjection.witness (i.castAdd 1)).reindex
      (childEncoding (fields σ n))
      (fun q : State × Nat => Fin.append (fields σ n q.1) ![q.2])
      (by intro q; rfl)).outputCongr Computability.encodeNat (f i) (by intro q; simp [f])
  exact (WordLinearWitness.record 8 f W).outputCongr
    (stateEncoding σ n) Prod.fst (by intro q; rfl)

noncomputable def childArityWitness :
    WordLinearWitness (childEncoding (fields σ n))
      Computability.encodeNat (fun q => sourceArity σ n q.1) :=
  (childStateWitness σ n).comp (metadataWitness σ n MetadataExpr.arity)

noncomputable def childSlotWitness :
    WordLinearWitness (childEncoding (fields σ n))
      Computability.encodeNat Prod.snd := by
  exact ((RecordProjection.witness (8 : Fin 9)).reindex
    (childEncoding (fields σ n))
    (fun q : State × Nat => Fin.append (fields σ n q.1) ![q.2])
    (by intro q; rfl)).outputCongr Computability.encodeNat Prod.snd (by intro q; rfl)

noncomputable def childGuardWitness :
    BoolLinearWitness (childEncoding (fields σ n))
      (fun q => decide (q.2 < sourceArity σ n q.1)) :=
  NumericAdapter.less (childSlotWitness σ n) (childArityWitness σ n)

noncomputable def rawDispatchWitness :
    WordLinearWitness (childEncoding (fields σ n))
      RecordProjection.encodeRecord
      (fun q => stepDispatchRecord σ n (q.1.level,encodeNode q.1.node,q.2)) :=
  (stepDispatchWitness σ n).reindex
    (childEncoding (fields σ n))
    (fun q : State × Nat => (q.1.level,encodeNode q.1.node,q.2)) (by
      intro q
      exact childEncoding_eq σ n q.1 q.2)

noncomputable def falseChildWitness :
    WordLinearWitness (childEncoding (fields σ n))
      RecordProjection.encodeRecord
      (fun _ => nodeRecord (encodeNode (.constant false : Node 0))) :=
  (falseNodeStepWitness σ n).reindex
    (childEncoding (fields σ n))
    (fun q : State × Nat => (q.1.level,encodeNode q.1.node,q.2)) (by
      intro q
      exact childEncoding_eq σ n q.1 q.2)

noncomputable def childNodeWitness :
    WordLinearWitness (childEncoding (fields σ n))
      RecordProjection.encodeRecord
      (fun q => nodeRecord (encodeNode (childTotal q.1.node q.2))) := by
  let W := WordLinearWitness.ite (childGuardWitness σ n)
    (rawDispatchWitness σ n) (falseChildWitness σ n)
  exact W.outputCongr RecordProjection.encodeRecord
    (fun q => nodeRecord (encodeNode (childTotal q.1.node q.2))) (by
      intro q
      by_cases hs : q.2 < sourceArity σ n q.1
      · rw [if_pos (by simpa [hs])]
        have ha := sourceArity_eq σ n q.1
        have hsNode : q.2 < arity q.1.node := by simpa [ha] using hs
        obtain ⟨next, hn⟩ := child?_exists_of_lt q.1.node hsNode
        have hcode : stepCode? q.1.level (encodeNode q.1.node) q.2 =
            some (encodeNode next) := by
          rw [stepCode?_eq, nextCode?_encodeNode, hn]
          rfl
        have hd := stepDispatchRecord_exact σ n q.1.level q.2 q.1.node
          (encodeNode next) q.1.bounded hcode
        have htotal : childTotal q.1.node q.2 = next := by simp [childTotal, hn]
        simpa [htotal] using congrArg RecordProjection.encodeRecord hd
      · rw [if_neg (by simpa [hs])]
        have ha := sourceArity_eq σ n q.1
        have hsNode : ¬ q.2 < arity q.1.node := by simpa [ha] using hs
        have hn : child? q.1.node q.2 = none := by
          cases hc : child? q.1.node q.2 with
          | none => rfl
          | some next =>
              have hlt := child?_some_lt hc
              exact (hsNode hlt).elim
        simp [childTotal, hn, encodeNode, nodeRecord])


noncomputable def childMachine :
    WordLinearWitness (childEncoding (fields σ n))
      (nodeEncoding (fields σ n))
      (fun q => child q.1 q.2) := by
  let N := childNodeWitness σ n
  let f : Fin 8 → (State × Nat) → Nat := fun i q => fields σ n (child q.1 q.2) i
  have W : ∀ i, WordLinearWitness
      (childEncoding (fields σ n)) Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ((RecordProjection.witness (0 : Fin 9)).reindex
        (childEncoding (fields σ n))
        (fun q : State × Nat => Fin.append (fields σ n q.1) ![q.2])
        (by intro q; rfl)).outputCongr Computability.encodeNat (f 0) (by intro q; rfl)
    · exact (N.comp ((RecordProjection.witness j).reindex
        RecordProjection.encodeRecord id (by intro r; rfl))).outputCongr
        Computability.encodeNat (f j.succ) (by intro q; rfl)
  exact (WordLinearWitness.record 8 f W).outputCongr
    (nodeEncoding (fields σ n))
    (fun q => child q.1 q.2) (by intro q; rfl)

noncomputable def powerMachine (d : Nat) :
    WordLinearWitness (stateEncoding σ n) Computability.encodeNat
      (fun s => 2 ^ (exponent s * d)) := by
  let L := ((RecordProjection.witness (0 : Fin 8)).reindex
    (stateEncoding σ n) (fields σ n) (by intro s; rfl)).outputCongr
      (fun k => Computability.encodeNat (Layout.width σ n k)) State.level (by intro s; rfl)
  exact (L.comp (LayoutMask.affine σ n (32*d) (64*d))).outputCongr
    Computability.encodeNat (fun s => 2 ^ (exponent s * d)) (by
      intro s
      apply congrArg Computability.encodeNat
      apply congrArg (fun e : Nat => 2 ^ e)
      simp only [exponent, Nat.add_mul]
      ring)

noncomputable def descriptor : Descriptor State 8 where
  fields := fields σ n
  tag := sourceTag σ n
  arity := sourceArity σ n
  cutoff := sourceCutoff σ n
  inputIndex := sourceInput σ n
  constantBit := sourceConstant σ n
  child := child
  exponent := exponent
  tagMachine := metadataWitness σ n MetadataExpr.tagCode
  arityMachine := metadataWitness σ n MetadataExpr.arity
  cutoffMachine := metadataWitness σ n MetadataExpr.cutoff
  inputMachine := metadataWitness σ n MetadataExpr.inputIndex
  constantMachine := metadataWitness σ n MetadataExpr.constantBit
  childMachine := childMachine σ n
  powerMachine := powerMachine σ n



def RelatedAt (k : Nat) (C : ThresholdCircuit (columnSlots k)) (s : State) : Prop :=
  s.level = k ∧ HEq C (realize s.node)

theorem relatedAt_child (k : Nat) {C : ThresholdCircuit (columnSlots k)} {s : State}
    (h : RelatedAt k C s) (i : Fin (ArithmeticSourceDescriptor.arity C)) :
    RelatedAt k (ArithmeticSourceDescriptor.child C i)
      ((descriptor σ n).child s i.val) := by
  rcases h with ⟨rfl, hC⟩
  cases hC
  have hiNode : i.val < arity s.node := by
    rw [← arity_realize]
    exact i.isLt
  obtain ⟨v, hv⟩ := child?_exists_of_lt s.node hiNode
  have htotal : childTotal s.node i.val = v := by simp [childTotal, hv]
  constructor
  · rfl
  · apply heq_of_eq
    change ArithmeticSourceDescriptor.child (realize s.node) i =
      realize (childTotal s.node i.val)
    rw [htotal]
    convert child?_realize hv using 1 <;> apply Fin.ext <;> rfl

noncomputable def sourceContract (k : Nat) :
    SourceContract (descriptor σ n) (columnSlots k) where
  Related C s := RelatedAt k C s
  tag := by
    intro C s h
    rcases h with ⟨rfl, rfl⟩
    change sourceTag σ n s = _
    rw [sourceTag_eq, ← tag_realize]
    cases realize s.node <;> rfl
  arity := by
    intro C s h
    rcases h with ⟨rfl, rfl⟩
    change sourceArity σ n s = _
    rw [sourceArity_eq, ← arity_realize]
  cutoff := by
    intro C s h
    rcases h with ⟨rfl, rfl⟩
    change sourceCutoff σ n s = _
    rw [sourceCutoff_eq, ← cutoff_realize]
  input := by
    intro i s h
    rcases h with ⟨rfl, h⟩
    change sourceInput σ n s = _
    rw [sourceInput_eq]
    have hEq : ThresholdCircuit.input i = realize s.node := eq_of_heq h
    have ht := tag_realize s.node
    rw [← hEq] at ht
    have hn : nodeTag s.node = ArithmeticSourceDescriptor.Tag.input := ht.symm
    cases node : s.node <;>
      simp_all [realize, nodeTag, nodeValue]
    all_goals split at ht <;> simp_all
    all_goals split at ht <;> simp_all
  constant := by
    intro b s h
    rcases h with ⟨rfl, h⟩
    change sourceConstant σ n s = _
    rw [sourceConstant_eq]
    have hEq : ThresholdCircuit.const b = realize s.node := eq_of_heq h
    have ht := tag_realize s.node
    rw [← hEq] at ht
    have hn : nodeTag s.node = ArithmeticSourceDescriptor.Tag.constant := ht.symm
    cases node : s.node <;>
      simp_all [realize, nodeTag, nodeValue, feedSelected, tableValue]
    all_goals first
      | omega
      | rfl
      | (split at hEq <;> (try omega) <;>
          (try simp_all [feedSelected, feed_eq_false_of_not_selected]) <;> rfl)
  child := relatedAt_child σ n k
  exponent_child := fun {_} {_} _ _ => rfl
end
end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryDescriptor
