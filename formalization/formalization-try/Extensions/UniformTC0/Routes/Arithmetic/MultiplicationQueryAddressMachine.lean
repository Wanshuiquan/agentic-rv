module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryEncoding
public import Extensions.UniformTC0.Routes.Machines.BoundedPowerTwoRun
public import Extensions.UniformTC0.Routes.Machines.LayoutMask
public import Extensions.UniformTC0.Routes.Machines.LengthCountComplete
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryAddress

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicMultiplicationNumeric
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication
open RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery

def nodeTagCode : NodeTag → Nat
  | .select => 0 | .selectBranch => 1 | .negCarry => 2 | .carry => 3
  | .carryTerm => 4 | .truth1 => 5 | .truth2 => 6 | .truth2Inner => 7
  | .pair => 8 | .eq => 9 | .negUpper => 10 | .weighted => 11
  | .feed => 12 | .rawInput => 13 | .constant => 14

/-- Semantic query index.  The first component is the normalized level; its
serialized field is the actual input width. -/
abbrev Query := Nat × Nat × Nat

def encoding (σ : Vocabulary) (n : Nat) (q : Query) : List Bool :=
  NumericQueries.encoding (Layout.width σ n q.1, q.2.1, q.2.2)

def fields (σ : Vocabulary) (n : Nat) (q : Query) : Fin 3 → Nat :=
  ![Layout.width σ n q.1, q.2.1, q.2.2]

@[simp] theorem encode_fields (σ : Vocabulary) (n : Nat) (q : Query) :
    RecordProjection.encodeRecord (fields σ n q) = encoding σ n q := by
  simp [RecordProjection.encodeRecord, fields, encoding, NumericQueries.encoding,
    List.ofFn_succ]

noncomputable def fieldWitness (σ : Vocabulary) (n : Nat) (j : Fin 3) :
    WordLinearWitness (encoding σ n) Computability.encodeNat
      (fun q => fields σ n q j) :=
  (RecordProjection.witness j).reindex (encoding σ n) (fields σ n)
    (by intro q; exact (encode_fields σ n q).symm)

noncomputable def levelWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (encoding σ n)
      (fun k => Computability.encodeNat (Layout.width σ n k)) (fun q => q.1) :=
  (fieldWitness σ n 0).outputCongr
    (fun k => Computability.encodeNat (Layout.width σ n k)) (fun q => q.1)
    (by intro q; rfl)

noncomputable def twiceSuccWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (encoding σ n) Computability.encodeNat
      (fun q => 2*q.1+2) := by
  let W := (levelWitness σ n).comp (LayoutMask.affine σ n 2 1)
  let count : WordLinearWitness Computability.encodeNat Computability.encodeNat
      (fun m => (Computability.encodeNat m).length) :=
    LengthCount.witness.reindex Computability.encodeNat Computability.encodeNat
      (by intro m; rfl)
  exact (W.comp count).outputCongr Computability.encodeNat (fun q => 2*q.1+2) (by
    intro q
    simp only [Function.comp_apply]
    rw [Model.Timed.encodeNat_pow_two]
    simp)

noncomputable def operandWidthWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (encoding σ n) Computability.encodeNat
      (fun q => operandWidth q.1) :=
  (levelWitness σ n).comp (LayoutMask.operandWidth σ n)

noncomputable def bitSlotsWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (encoding σ n) Computability.encodeNat
      (fun q => bitSlots q.1) := by
  let levelInput := (twiceSuccWitness σ n).outputCongr
    (fun k => Computability.encodeNat (2*k+2)) (fun q => q.1) (by intro q; rfl)
  exact levelInput.comp LayoutMask.bitSlots

noncomputable def baseWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (encoding σ n) Computability.encodeNat
      (fun q => base q.1) := by
  let budget := fieldWitness σ n 0
  let exponent := bitSlotsWitness σ n
  have hb (q : Query) : bitSlots q.1 ≤
      4 * ((Computability.encodeNat (Layout.width σ n q.1)).length + 1) := by
    have h := bitSlots_le q.1
    rw [Model.Timed.width_eq_pow, Model.Timed.encodeNat_pow_two]
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.add_zero]
    omega
  exact (BoundedPowerTwo.lift (fun q : Query => Layout.width σ n q.1)
    (fun q => bitSlots q.1) budget exponent hb).outputCongr
      Computability.encodeNat (fun q => base q.1) (by intro q; rfl)

def exponents (q : Query) : Fin 3 → Nat :=
  ![q.1, bitSlotExponent q.1, bitSlots q.1]

/-- Powers used by the address parser are all obtained from the actual width
field.  In particular the output quotient and remainder below use the real
dyadic `HIGH` and `LOW` transducers. -/
noncomputable def environment (σ : Vocabulary) (n : Nat) :
    NumericExpression.Environment (encoding σ n) 3 3 where
  value := fun i q => fields σ n q i
  exponent := fun i q => exponents q i
  valueMachine := fieldWitness σ n
  powerMachine := fun i =>
    let W0 := (operandWidthWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ exponents q 0) (by intro q; rfl)
    let W1 := (bitSlotsWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ exponents q 1) (by intro q; rfl)
    let W2 := (baseWitness σ n).outputCongr Computability.encodeNat
      (fun q => 2 ^ exponents q 2) (by intro q; rfl)
    Fin.cases W0 (fun i => Fin.cases W1
      (fun i => Fin.cases W2 (fun j => Fin.elim0 j) i) i) i


namespace Expr

open NumericExpression
abbrev E := NumericExpression.Expr 3 3
abbrev P := NumericExpression.Predicate 3 3

def width : E := .field 0
def gate : E := .field 1
def port : E := .field 2
def column : E := .high 1 port
def bit : E := .low 1 port
def zero : E := .literal 0
def depth : E := .literal 12
def rootTag : E := .ifEqual column zero
  (.literal (nodeTagCode .truth1)) (.literal (nodeTagCode .select))
def rootFirst : E := .ifEqual column zero bit (.predecessor column)
def rootSecond : E := .ifEqual column zero zero bit

def rootNode : Fin 7 → E :=
  ![rootTag, zero, rootFirst, rootSecond, zero, zero, zero]

/-- Stable handoff record for the bounded structural walk: actual width,
original gate, output port, current remainder, remaining depth, and node. -/
def initialState : Fin 12 → E :=
  ![width, gate, port, gate, depth, rootTag, zero, rootFirst, rootSecond,
    zero, zero, zero]

def outputWidth : E := .shift 1 (.add (.add (.power 0) (.power 0)) (.literal 1))
def portInRange : P := .less port outputWidth

end Expr

noncomputable def rootNodeWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (encoding σ n) RecordProjection.encodeRecord
      (fun q i => (environment σ n).evaluate (Expr.rootNode i) q) :=
  (environment σ n).compileRecord 7 Expr.rootNode

noncomputable def initialStateWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (encoding σ n) RecordProjection.encodeRecord
      (fun q i => (environment σ n).evaluate (Expr.initialState i) q) :=
  (environment σ n).compileRecord 12 Expr.initialState

noncomputable def portInRangeWitness (σ : Vocabulary) (n : Nat) :
    BoolLinearWitness (encoding σ n)
      (fun q => (environment σ n).evaluatePredicate Expr.portInRange q) :=
  (environment σ n).compilePredicate Expr.portInRange


def decodedRootCode (k port : Nat) : NodeCode :=
  let column := port / bitSlots k
  let bit := port % bitSlots k
  if port < bitSlots k then
    ⟨.truth1, .zero, bit, 0, 0, 0, false⟩
  else
    ⟨.select, .zero, column - 1, bit, 0, 0, false⟩



/-- The numeric quotient/remainder decoder is the semantic multiplication root
for every in-range output port. -/
theorem decodedRootCode_eq_root (k port : Nat) (h : port < outputWidth k) :
    decodedRootCode k port = encodeNode (root k ⟨port, h⟩) := by
  by_cases hz : port < bitSlots k
  · have hdiv : port / bitSlots k = 0 := Nat.div_eq_of_lt hz
    simp [decodedRootCode, root, finProdFinEquiv, encodeNode, encodeTable, hz, hdiv,
      bitSlots, bitSlotExponent, outputWidth, columnSlots, operandWidth]
  · have hdiv : port / bitSlots k ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨by simp [bitSlots], Nat.le_of_not_gt hz⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hdiv
    simp [decodedRootCode, root, finProdFinEquiv, encodeNode, hz, hj,
      bitSlots, bitSlotExponent, outputWidth, columnSlots, operandWidth]

def decodedRootFields (k port : Nat) : Fin 7 → Nat :=
  ![if port < bitSlots k then nodeTagCode .truth1 else nodeTagCode .select,
    0,
    if port < bitSlots k then port % bitSlots k else port / bitSlots k - 1,
    if port < bitSlots k then 0 else port % bitSlots k,
    0, 0, 0]

/-- Exact arithmetic meaning of the root-record machine. -/
theorem rootNode_exact (σ : Vocabulary) (n : Nat) (q : Query) :
    (fun i => (environment σ n).evaluate (Expr.rootNode i) q) =
      decodedRootFields q.1 q.2.2 := by
  by_cases h : q.2.2 < bitSlots q.1
  · funext i
    fin_cases i <;>
      simp [environment, NumericExpression.Environment.evaluate,
        NumericExpression.Expr.eval, Expr.rootNode, Expr.rootTag,
        Expr.rootFirst, Expr.rootSecond, Expr.column, Expr.bit, Expr.port,
        Expr.zero, fields, exponents, decodedRootFields,
        bitSlots, bitSlotExponent, nodeTagCode, h]
  · have hd : q.2.2 / bitSlots q.1 ≠ 0 := by
      exact Nat.div_ne_zero_iff.mpr ⟨by simp [bitSlots], Nat.le_of_not_gt h⟩
    funext i
    fin_cases i <;>
      simp [environment, NumericExpression.Environment.evaluate,
        NumericExpression.Expr.eval, Expr.rootNode, Expr.rootTag,
        Expr.rootFirst, Expr.rootSecond, Expr.column, Expr.bit, Expr.port,
        Expr.zero, fields, exponents, decodedRootFields,
        bitSlots, bitSlotExponent, nodeTagCode, h, hd]


/-- The range guard tests the actual multiplication output-port count. -/
theorem portInRange_exact (σ : Vocabulary) (n : Nat) (q : Query) :
    (environment σ n).evaluatePredicate Expr.portInRange q =
      decide (q.2.2 < outputWidth q.1) := by
  simp [NumericExpression.Environment.evaluatePredicate,
    NumericExpression.Predicate.eval, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval, Expr.portInRange, Expr.port, Expr.outputWidth,
    environment, fields, exponents, outputWidth, columnSlots, operandWidth,
    bitSlots, bitSlotExponent]

end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryAddress
