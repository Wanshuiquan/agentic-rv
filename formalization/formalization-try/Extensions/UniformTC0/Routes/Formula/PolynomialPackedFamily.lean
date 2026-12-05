module
public import Extensions.UniformTC0.Routes.Formula.WordOperations
public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSourcePolyBound

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
open RV.Extensions Structured Machines RefEnvironmentMachine Arithmetic
open Arithmetic.PolynomialSource Arithmetic.DyadicExplicitMultiplication
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

structure Packed (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) where
  shape : Env σ n V → Shape
  positive : BoundedWordFamily.Word order vars (fun s => (shape s).positiveWidth)
  negative : BoundedWordFamily.Word order vars (fun s => (shape s).negativeWidth)
  denominator : BoundedWordFamily.Word order vars (fun s => (shape s).denominatorWidth)

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

def toPacked (F : Packed (n := n) order vars) (s : Env σ n V) :
    PolynomialSource.Packed (Layout.width σ n s.level) :=
  ⟨(F.shape s).positiveWidth,(F.shape s).negativeWidth,(F.shape s).denominatorWidth,
    F.positive.toWord order vars s,F.negative.toWord order vars s,F.denominator.toWord order vars s⟩

def shapeWitness (F : Packed (n := n) order vars) :
    PolynomialRootMachine.ShapeWitness (encoding order vars) F.shape :=
  ⟨F.positive.widthWitness,F.negative.widthWitness,F.denominator.widthWitness⟩

def maxBudget (F : Packed (n := n) order vars) (N : Nat) :=
  max (max (F.positive.widthBudget N) (F.negative.widthBudget N)) (F.denominator.widthBudget N)

theorem maxBudget_poly (F : Packed (n := n) order vars) : Arithmetic.PolyBound (maxBudget order vars F) :=
  PolynomialSource.PolyBound.max
    (PolynomialSource.PolyBound.max F.positive.widthPolynomial F.negative.widthPolynomial)
    F.denominator.widthPolynomial

theorem maxWidth_le (F : Packed (n := n) order vars) (s : Env σ n V) :
    (F.shape s).maxWidth ≤ maxBudget order vars F (Layout.capacity s.level) := by
  unfold Shape.maxWidth maxBudget
  exact max_le_max (max_le_max (F.positive.width_le s) (F.negative.width_le s)) (F.denominator.width_le s)

def operandBudget (F G : Packed (n := n) order vars) (N : Nat) :=
  2*(max (maxBudget order vars F N) (maxBudget order vars G N)+1)

theorem operandBudget_poly (F G : Packed (n := n) order vars) :
    Arithmetic.PolyBound (operandBudget order vars F G) :=
  Arithmetic.PolyBound.scale 2 (Arithmetic.PolyBound.succ
    (PolynomialSource.PolyBound.max (maxBudget_poly order vars F) (maxBudget_poly order vars G)))

theorem operand_le (F G : Packed (n := n) order vars) (s : Env σ n V) :
    (F.shape s).operand (G.shape s) ≤ operandBudget order vars F G (Layout.capacity s.level) := by
  apply (operand_le_twice_maxWidth_succ _ _).trans
  unfold operandBudget
  gcongr <;> apply maxWidth_le

def padded (F G : Packed (n := n) order vars) {w : Env σ n V → Nat}
    (H : BoundedWordFamily.Word order vars w) :
    BoundedWordFamily.Word order vars (fun s => (F.shape s).operand (G.shape s)) :=
  BoundedWordFamily.pad order vars H
    (PolynomialRootMachine.operand (shapeWitness order vars F) (shapeWitness order vars G))
    (operandBudget order vars F G) (operandBudget_poly order vars F G) (operand_le order vars F G)

def product (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) {u w : Env σ n V → Nat}
    (H : BoundedWordFamily.Word order vars u) (K : BoundedWordFamily.Word order vars w) :=
  O.mul (padded order vars F G H) (padded order vars F G K)

theorem product_value (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) {u w : Env σ n V → Nat}
    (H : BoundedWordFamily.Word order vars u) (K : BoundedWordFamily.Word order vars w)
    (s : Env σ n V) (input : Fin (Layout.width σ n s.level) → Bool)
    (hu : u s ≤ (F.shape s).operand (G.shape s))
    (hw : w s ≤ (F.shape s).operand (G.shape s)) :
    ((product order vars O F G H K).toWord order vars s).value input =
      (H.toWord order vars s).value input*(K.toWord order vars s).value input := by
  rw [product,O.mul_value]
  rw [show ((padded order vars F G H).toWord order vars s).value input =
      (H.toWord order vars s).value input from BoundedWordFamily.pad_value _ _ _ _ _ _ _ _ hu input]
  rw [show ((padded order vars F G K).toWord order vars s).value input =
      (K.toWord order vars s).value input from BoundedWordFamily.pad_value _ _ _ _ _ _ _ _ hw input]

theorem fits_left (F G : Packed (n := n) order vars) (s : Env σ n V) :
    (F.shape s).positiveWidth ≤ (F.shape s).operand (G.shape s) ∧
    (F.shape s).negativeWidth ≤ (F.shape s).operand (G.shape s) ∧
    (F.shape s).denominatorWidth ≤ (F.shape s).operand (G.shape s) :=
  field_le_operandWidth_left (toPacked order vars F s) (toPacked order vars G s)

theorem fits_right (F G : Packed (n := n) order vars) (s : Env σ n V) :
    (G.shape s).positiveWidth ≤ (F.shape s).operand (G.shape s) ∧
    (G.shape s).negativeWidth ≤ (F.shape s).operand (G.shape s) ∧
    (G.shape s).denominatorWidth ≤ (F.shape s).operand (G.shape s) :=
  field_le_operandWidth_right (toPacked order vars F s) (toPacked order vars G s)

def neg (F : Packed (n := n) order vars) : Packed (n := n) order vars :=
  ⟨fun s => (F.shape s).neg,F.negative,F.positive,F.denominator⟩

def add (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) : Packed (n := n) order vars where
  shape s := (F.shape s).add (G.shape s)
  positive := O.add
    (product order vars O F G F.positive G.denominator)
    (product order vars O F G G.positive F.denominator)
  negative := O.add
    (product order vars O F G F.negative G.denominator)
    (product order vars O F G G.negative F.denominator)
  denominator := product order vars O F G F.denominator G.denominator

def mul (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) : Packed (n := n) order vars where
  shape s := (F.shape s).mul (G.shape s)
  positive := O.add
    (product order vars O F G F.positive G.positive)
    (product order vars O F G F.negative G.negative)
  negative := O.add
    (product order vars O F G F.positive G.negative)
    (product order vars O F G F.negative G.positive)
  denominator := product order vars O F G F.denominator G.denominator

def sub (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) := add order vars O F (neg order vars G)

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
