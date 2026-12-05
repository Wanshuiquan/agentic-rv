module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryDispatch
public import Extensions.UniformTC0.Routes.Arithmetic.RationalBundle

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.RationalDescriptor

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Arithmetic
open ArithmeticSourceDescriptor
open SignedRationalSource
open DyadicExplicitMultiplication

noncomputable section

/-- Exact input-wire coordinates of two signed rationals.  Coordinates are
kept as data, so the descriptor exposes the physical source wire at every
terminal node. -/
structure Inputs (inputWidth k : Nat) where
  leftSign : Fin inputWidth
  rightSign : Fin inputWidth
  leftMagnitude : Fin (operandWidth k) → Fin inputWidth
  rightMagnitude : Fin (operandWidth k) → Fin inputWidth
  leftDenominator : Fin (operandWidth k) → Fin inputWidth
  rightDenominator : Fin (operandWidth k) → Fin inputWidth

inductive ProductSide where
  | left | right
  deriving DecidableEq, Repr

inductive EqualityKey (k : Nat) where
  | sign
  | product (bit : Fin (outputWidth k))
  deriving DecidableEq

inductive EqualitySide where
  | left | right
  deriving DecidableEq, Repr

/-- Finite constructor set for exact signed-rational equality.  Multiplication
nodes are the already closed numeric dyadic multiplication descriptor. -/
inductive Node (inputWidth k : Nat) where
  | root
  | products
  | equality (key : EqualityKey k)
  | equalityBranch (key : EqualityKey k) (equalValue : Bool)
  | negated (key : EqualityKey k) (side : EqualitySide)
  | multiplication (side : ProductSide) (bit : Fin (outputWidth k))
      (node : DyadicMultiplicationNumeric.Node k)
  | input (index : Fin inputWidth)
  | constant (value : Bool)

/-- The two multiplier feeds are the two required cross products. -/
def productFeed {inputWidth k : Nat} (I : Inputs inputWidth k) :
    ProductSide → Fin (columnSlots k) → Fin inputWidth
  | .left, i => Fin.append I.leftMagnitude I.rightDenominator i
  | .right, i => Fin.append I.rightMagnitude I.leftDenominator i

@[simp] theorem productFeed_left_left {inputWidth k : Nat} (I : Inputs inputWidth k)
    (i : Fin (operandWidth k)) :
    productFeed I .left (i.castAdd (operandWidth k)) = I.leftMagnitude i := by
  simp [productFeed]

@[simp] theorem productFeed_left_right {inputWidth k : Nat} (I : Inputs inputWidth k)
    (i : Fin (operandWidth k)) :
    productFeed I .left (Fin.natAdd (operandWidth k) i) = I.rightDenominator i := by
  exact Fin.append_right _ _ i

@[simp] theorem productFeed_right_left {inputWidth k : Nat} (I : Inputs inputWidth k)
    (i : Fin (operandWidth k)) :
    productFeed I .right (i.castAdd (operandWidth k)) = I.rightMagnitude i := by
  simp [productFeed]

@[simp] theorem productFeed_right_right {inputWidth k : Nat} (I : Inputs inputWidth k)
    (i : Fin (operandWidth k)) :
    productFeed I .right (Fin.natAdd (operandWidth k) i) = I.leftDenominator i := by
  exact Fin.append_right _ _ i

/-- Substitution of physical wires into one closed multiplication node. -/
def multiplicationRealize {inputWidth k : Nat} (I : Inputs inputWidth k)
    (side : ProductSide) (node : DyadicMultiplicationNumeric.Node k) :
    ThresholdCircuit inputWidth :=
  subst (fun i => .input (productFeed I side i))
    (DyadicMultiplicationNumeric.realize node)

/-- Operand selected by one equality gadget. -/
def operand {inputWidth k : Nat} (I : Inputs inputWidth k) :
    EqualityKey k → EqualitySide → ThresholdCircuit inputWidth
  | .sign, .left => .input I.leftSign
  | .sign, .right => .input I.rightSign
  | .product bit, .left => multiplicationRealize I .left
      (DyadicMultiplicationNumeric.root k bit)
  | .product bit, .right => multiplicationRealize I .right
      (DyadicMultiplicationNumeric.root k bit)

/-- Exact threshold source denoted by a numeric descriptor state. -/
def realize {inputWidth k : Nat} (I : Inputs inputWidth k) :
    Node inputWidth k → ThresholdCircuit inputWidth
  | .root => and2 (realize I (.equality .sign)) (realize I .products)
  | .products => andMany fun bit : Fin (outputWidth k) =>
      realize I (.equality (.product bit))
  | .equality key => or2 (realize I (.equalityBranch key true))
      (realize I (.equalityBranch key false))
  | .equalityBranch key true => and2 (operand I key .left) (operand I key .right)
  | .equalityBranch key false => and2 (realize I (.negated key .left))
      (realize I (.negated key .right))
  | .negated key side => .neg (operand I key side)
  | .multiplication side _ node => multiplicationRealize I side node
  | .input index => .input index
  | .constant value => .const value
termination_by node => match node with
  | .root => 4
  | .products => 3
  | .equality _ => 2
  | .equalityBranch _ _ => 1
  | .negated _ _ => 0
  | .multiplication _ _ _ | .input _ | .constant _ => 0

/-- State whose realization is the selected equality operand. -/
def operandNode {inputWidth k : Nat} (I : Inputs inputWidth k) :
    EqualityKey k → EqualitySide → Node inputWidth k
  | .sign, .left => .input I.leftSign
  | .sign, .right => .input I.rightSign
  | .product bit, .left => .multiplication .left bit
      (DyadicMultiplicationNumeric.root k bit)
  | .product bit, .right => .multiplication .right bit
      (DyadicMultiplicationNumeric.root k bit)

@[simp] theorem realize_operandNode {inputWidth k : Nat} (I : Inputs inputWidth k)
    (key : EqualityKey k) (side : EqualitySide) :
    realize I (operandNode I key side) = operand I key side := by
  cases key <;> cases side <;> simp [operandNode, operand, realize]

@[simp] def arity {inputWidth k : Nat} : Node inputWidth k → Nat
  | .root => 2
  | .products => outputWidth k
  | .equality _ => 2
  | .equalityBranch _ _ => 2
  | .negated _ _ => 1
  | .multiplication _ _ node => DyadicMultiplicationNumeric.arity node
  | .input _ | .constant _ => 0

@[simp] def cutoff {inputWidth k : Nat} : Node inputWidth k → Nat
  | .root => 2
  | .products => outputWidth k
  | .equality _ => 1
  | .equalityBranch _ _ => 2
  | .negated _ _ => 0
  | .multiplication _ _ node => DyadicMultiplicationNumeric.cutoff node
  | .input _ | .constant _ => 0

@[simp] def nodeTag {inputWidth k : Nat} : Node inputWidth k → Tag
  | .root | .products | .equality _ | .equalityBranch _ _ => .threshold
  | .negated _ _ => .negation
  | .multiplication _ _ node => DyadicMultiplicationNumeric.nodeTag node
  | .input _ => .input
  | .constant _ => .constant

/-- Total child transition. Invalid slots go to a canonical false leaf. -/
def child {inputWidth k : Nat} (I : Inputs inputWidth k) :
    Node inputWidth k → Nat → Node inputWidth k
  | .root, i => if i = 0 then .equality .sign else if i = 1 then .products else .constant false
  | .products, i => if h : i < outputWidth k then .equality (.product ⟨i,h⟩) else .constant false
  | .equality key, i => if i = 0 then .equalityBranch key true
      else if i = 1 then .equalityBranch key false else .constant false
  | .equalityBranch key true, i => if i = 0 then operandNode I key .left
      else if i = 1 then operandNode I key .right else .constant false
  | .equalityBranch key false, i => if i = 0 then .negated key .left
      else if i = 1 then .negated key .right else .constant false
  | .negated key side, _ => operandNode I key side
  | .multiplication side bit node, i =>
      .multiplication side bit (MultiplicationQuery.childTotal node i)
  | .input _, _ | .constant _, _ => .constant false


def leftBits {inputWidth k : Nat} (I : Inputs inputWidth k) : Bits inputWidth k where
  sign := .input I.leftSign
  magnitude i := .input (I.leftMagnitude i)
  denominator i := .input (I.leftDenominator i)

def rightBits {inputWidth k : Nat} (I : Inputs inputWidth k) : Bits inputWidth k where
  sign := .input I.rightSign
  magnitude i := .input (I.rightMagnitude i)
  denominator i := .input (I.rightDenominator i)


@[simp] theorem multiplicationRealize_root {inputWidth k : Nat}
    (I : Inputs inputWidth k) (side : ProductSide)
    (bit : Fin (outputWidth k)) :
    multiplicationRealize I side (DyadicMultiplicationNumeric.root k bit) =
      match side with
      | .left => productBit (leftBits I).magnitude (rightBits I).denominator bit
      | .right => productBit (rightBits I).magnitude (leftBits I).denominator bit := by
  cases side
  · rw [multiplicationRealize, DyadicMultiplicationNumeric.realize_root]
    apply congrArg (subst · (DyadicExplicitMultiplication.uniformBit k bit))
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [productFeed, SignedRationalSource.multiplierFeed, leftBits, rightBits]
    · change (.input (productFeed I .left (Fin.natAdd (operandWidth k) j)) :
          ThresholdCircuit inputWidth) =
          SignedRationalSource.multiplierFeed (leftBits I).magnitude
            (rightBits I).denominator (Fin.natAdd (operandWidth k) j)
      rw [productFeed_left_right]
      change (.input (I.rightDenominator j) : ThresholdCircuit inputWidth) =
        Fin.append (fun i => .input (I.leftMagnitude i))
          (fun i => .input (I.rightDenominator i)) (Fin.natAdd (operandWidth k) j)
      rw [Fin.append_right]
  · rw [multiplicationRealize, DyadicMultiplicationNumeric.realize_root]
    apply congrArg (subst · (DyadicExplicitMultiplication.uniformBit k bit))
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [productFeed, SignedRationalSource.multiplierFeed, leftBits, rightBits]
    · change (.input (productFeed I .right (Fin.natAdd (operandWidth k) j)) :
          ThresholdCircuit inputWidth) =
          SignedRationalSource.multiplierFeed (rightBits I).magnitude
            (leftBits I).denominator (Fin.natAdd (operandWidth k) j)
      rw [productFeed_right_right]
      change (.input (I.leftDenominator j) : ThresholdCircuit inputWidth) =
        Fin.append (fun i => .input (I.rightMagnitude i))
          (fun i => .input (I.leftDenominator i)) (Fin.natAdd (operandWidth k) j)
      rw [Fin.append_right]

/-- The descriptor root is definitionally the explicit signed-rational
cross-product equality source, after exposing the multiplier roots. -/
theorem realize_root_eq {inputWidth k : Nat} (I : Inputs inputWidth k) :
    realize I .root = SignedRationalSource.equality (leftBits I) (rightBits I) := by
  rw [realize.eq_1]
  unfold SignedRationalSource.equality
  congr 1
  · simp [realize, operand, leftBits, rightBits, SignedRationalSource.circuitEq]
  · rw [realize.eq_2]
    apply congrArg andMany
    funext bit
    simp [realize, operand, multiplicationRealize_root,
      SignedRationalSource.circuitEq]

/-- Exact real semantics of the descriptor root. -/
theorem eval_root_iff {inputWidth k : Nat} (I : Inputs inputWidth k)
    (input : Fin inputWidth → Bool) (a b : BinaryRat)
    (ha : Structured.Fits (operandWidth k) a) (hb : Structured.Fits (operandWidth k) b)
    (hleft : Represents input (leftBits I) a)
    (hright : Represents input (rightBits I) b) :
    (realize I .root).eval input = true ↔ (a.value : ℝ) = (b.value : ℝ) := by
  rw [realize_root_eq]
  exact eval_equality_iff (leftBits I) (rightBits I) input a b ha hb hleft hright

@[simp] theorem arity_subst_inputs {n m : Nat} (f : Fin m → Fin n)
    (C : ThresholdCircuit m) :
    ArithmeticSourceDescriptor.arity (subst (fun i => .input (f i)) C) =
      ArithmeticSourceDescriptor.arity C := by
  cases C <;> rfl

@[simp] theorem cutoff_subst_inputs {n m : Nat} (f : Fin m → Fin n)
    (C : ThresholdCircuit m) :
    ArithmeticSourceDescriptor.cutoff (subst (fun i => .input (f i)) C) =
      ArithmeticSourceDescriptor.cutoff C := by
  cases C <;> rfl

@[simp] theorem tag_subst_inputs {n m : Nat} (f : Fin m → Fin n)
    (C : ThresholdCircuit m) :
    ArithmeticSourceDescriptor.tag (subst (fun i => .input (f i)) C) =
      ArithmeticSourceDescriptor.tag C := by
  cases C <;> rfl

@[simp] theorem arity_realize {inputWidth k : Nat} (I : Inputs inputWidth k)
    (d : Node inputWidth k) :
    ArithmeticSourceDescriptor.arity (realize I d) = arity d := by
  cases d with
  | multiplication side bit node =>
      rw [realize.eq_7]
      unfold multiplicationRealize
      rw [arity_subst_inputs, DyadicMultiplicationNumeric.arity_realize]
      rfl
  | input index => simp [realize]
  | constant value => simp [realize]
  | root => simp [realize, and2, andMany]
  | products => simp [realize, andMany]
  | equality key => simp [realize, or2, orMany]
  | equalityBranch key value => cases value <;> simp [realize, and2, andMany]
  | negated key side => simp [realize]

@[simp] theorem cutoff_realize {inputWidth k : Nat} (I : Inputs inputWidth k)
    (d : Node inputWidth k) :
    ArithmeticSourceDescriptor.cutoff (realize I d) = cutoff d := by
  cases d with
  | multiplication side bit node =>
      rw [realize.eq_7]
      unfold multiplicationRealize
      rw [cutoff_subst_inputs, DyadicMultiplicationNumeric.cutoff_realize]
      rfl
  | input index => simp [realize]
  | constant value => simp [realize]
  | root => simp [realize, and2, andMany]
  | products => simp [realize, andMany]
  | equality key => simp [realize, or2, orMany]
  | equalityBranch key value => cases value <;> simp [realize, and2, andMany]
  | negated key side => simp [realize]

@[simp] theorem tag_realize {inputWidth k : Nat} (I : Inputs inputWidth k)
    (d : Node inputWidth k) :
    ArithmeticSourceDescriptor.tag (realize I d) = nodeTag d := by
  cases d with
  | multiplication side bit node =>
      rw [realize.eq_7]
      unfold multiplicationRealize
      rw [tag_subst_inputs, DyadicMultiplicationNumeric.tag_realize]
      rfl
  | input index => simp [realize]
  | constant value => simp [realize]
  | root => simp [realize, and2, andMany]
  | products => simp [realize, andMany]
  | equality key => simp [realize, or2, orMany]
  | equalityBranch key value => cases value <;> simp [realize, and2, andMany]
  | negated key side => simp [realize]



private theorem circuit_child_congr {w : Nat} {C D : ThresholdCircuit w} (h : C = D)
    (i : Nat) (hi : i < ArithmeticSourceDescriptor.arity C)
    (hj : i < ArithmeticSourceDescriptor.arity D) :
    ArithmeticSourceDescriptor.child C ⟨i,hi⟩ =
      ArithmeticSourceDescriptor.child D ⟨i,hj⟩ := by
  subst D
  rfl

@[simp] theorem child_subst_inputs {n m : Nat} (f : Fin m → Fin n)
    (C : ThresholdCircuit m) (i : Fin (ArithmeticSourceDescriptor.arity C)) :
    ArithmeticSourceDescriptor.child (subst (fun j => .input (f j)) C)
      ⟨i.val, by rw [arity_subst_inputs]; exact i.isLt⟩ =
      subst (fun j => .input (f j)) (ArithmeticSourceDescriptor.child C i) := by
  cases C with
  | input j => exact Fin.elim0 i
  | const b => exact Fin.elim0 i
  | neg C => fin_cases i; rfl
  | threshold a t cs => rfl

/-- Every valid numeric child is exactly the corresponding source-circuit
child.  This is the semantic contract consumed by the generic fixed-dyadic
query compiler. -/
theorem child_realize {inputWidth k : Nat} (I : Inputs inputWidth k)
    (d : Node inputWidth k) (i : Fin (arity d)) :
    ArithmeticSourceDescriptor.child (realize I d)
      ⟨i.val, by rw [arity_realize]; exact i.isLt⟩ =
      realize I (child I d i.val) := by
  cases d with
  | root =>
      have hD := realize.eq_1 I
      fin_cases i
      · calc
          _ = ArithmeticSourceDescriptor.child
              (and2 (realize I (.equality .sign)) (realize I .products))
              ⟨0, by simp [and2, andMany]⟩ := circuit_child_congr hD _ _ _
          _ = _ := by simp [and2, andMany, child]
      · calc
          _ = ArithmeticSourceDescriptor.child
              (and2 (realize I (.equality .sign)) (realize I .products))
              ⟨1, by simp [and2, andMany]⟩ := circuit_child_congr hD _ _ _
          _ = _ := by simp [and2, andMany, child]
  | products =>
      have hD := realize.eq_2 I
      let D := andMany fun bit : Fin (outputWidth k) =>
        realize I (.equality (.product bit))
      have hi : i.val < outputWidth k := by simpa only [arity] using i.isLt
      have hiD : i.val < ArithmeticSourceDescriptor.arity D := by simpa [D, andMany]
      calc
        _ = ArithmeticSourceDescriptor.child D ⟨i.val, hiD⟩ :=
          circuit_child_congr hD _ _ _
        _ = realize I (.equality (.product i)) := by rfl
        _ = realize I (child I .products i.val) := by
          simp [child, hi]
          congr
  | equality key =>
      have hD := realize.eq_3 I key
      fin_cases i
      · calc
          _ = ArithmeticSourceDescriptor.child
              (or2 (realize I (.equalityBranch key true))
                (realize I (.equalityBranch key false)))
              ⟨0, by simp [or2, orMany]⟩ := circuit_child_congr hD _ _ _
          _ = _ := by simp [or2, orMany, child]
      · calc
          _ = ArithmeticSourceDescriptor.child
              (or2 (realize I (.equalityBranch key true))
                (realize I (.equalityBranch key false)))
              ⟨1, by simp [or2, orMany]⟩ := circuit_child_congr hD _ _ _
          _ = _ := by simp [or2, orMany, child]
  | equalityBranch key value =>
      cases value with
      | false =>
          have hD := realize.eq_5 I key
          fin_cases i
          · calc
              _ = ArithmeticSourceDescriptor.child
                  (and2 (realize I (.negated key .left))
                    (realize I (.negated key .right)))
                  ⟨0, by simp [and2, andMany]⟩ := circuit_child_congr hD _ _ _
              _ = _ := by simp [and2, andMany, child]
          · calc
              _ = ArithmeticSourceDescriptor.child
                  (and2 (realize I (.negated key .left))
                    (realize I (.negated key .right)))
                  ⟨1, by simp [and2, andMany]⟩ := circuit_child_congr hD _ _ _
              _ = _ := by simp [and2, andMany, child]
      | true =>
          have hD := realize.eq_4 I key
          fin_cases i
          · calc
              _ = ArithmeticSourceDescriptor.child
                  (and2 (operand I key .left) (operand I key .right))
                  ⟨0, by simp [and2, andMany]⟩ := circuit_child_congr hD _ _ _
              _ = operand I key .left := by rfl
              _ = _ := by simp [child]
          · calc
              _ = ArithmeticSourceDescriptor.child
                  (and2 (operand I key .left) (operand I key .right))
                  ⟨1, by simp [and2, andMany]⟩ := circuit_child_congr hD _ _ _
              _ = operand I key .right := by rfl
              _ = _ := by simp [child]
  | negated key side =>
      have hD := realize.eq_6 I key side
      fin_cases i
      calc
        _ = ArithmeticSourceDescriptor.child (.neg (operand I key side))
            ⟨0, by simp⟩ := circuit_child_congr hD _ _ _
        _ = operand I key side := rfl
        _ = _ := by simp [child]
  | input index => exact Fin.elim0 i
  | constant value => exact Fin.elim0 i
  | multiplication side bit node =>
      have hD := realize.eq_7 I side bit node
      let C := DyadicMultiplicationNumeric.realize node
      let S := subst (fun x => .input (productFeed I side x)) C
      have hn : i.val < DyadicMultiplicationNumeric.arity node := by
        simpa only [arity] using i.isLt
      have har : ArithmeticSourceDescriptor.arity C =
          DyadicMultiplicationNumeric.arity node := by
        exact DyadicMultiplicationNumeric.arity_realize node
      have hiC : i.val < ArithmeticSourceDescriptor.arity C := by
        exact har.symm ▸ hn
      have hsub : ArithmeticSourceDescriptor.arity S =
          ArithmeticSourceDescriptor.arity C := by
        exact arity_subst_inputs (productFeed I side) C
      have hiS : i.val < ArithmeticSourceDescriptor.arity S := by
        exact hsub.symm ▸ hiC
      let j : Fin (ArithmeticSourceDescriptor.arity C) := ⟨i.val, hiC⟩
      calc
        _ = ArithmeticSourceDescriptor.child S ⟨i.val, hiS⟩ :=
          circuit_child_congr hD _ _ _
        _ = subst (fun x => .input (productFeed I side x))
            (ArithmeticSourceDescriptor.child C j) := by
              exact child_subst_inputs (productFeed I side) C j
        _ = subst (fun x => .input (productFeed I side x))
            (DyadicMultiplicationNumeric.realize
              (MultiplicationQuery.childTotal node i.val)) := by
              congr 1
              exact MultiplicationQuery.childTotal_realize node hn
        _ = realize I (.multiplication side bit
              (MultiplicationQuery.childTotal node i.val)) :=
                (realize.eq_7 I side bit _).symm
        _ = realize I (child I (.multiplication side bit node) i.val) := by rfl

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.RationalDescriptor
