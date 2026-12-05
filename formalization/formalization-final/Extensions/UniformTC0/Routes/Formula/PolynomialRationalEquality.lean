module

public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSourcePolyBound
public import Extensions.UniformTC0.Routes.Formula.ExplicitRelationalLeaves

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialRationalEquality
open RV.Extensions Structured ThresholdCircuit
open Arithmetic.PolynomialSource
open Arithmetic.DyadicExplicitMultiplication
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- Equality with an explicit polynomial rational source, including unreduced
fractions. This does not select an arithmetic circuit from an existence theorem. -/
def equality (a b : ValueRef σ n (operandWidth k)) :
    StructuredCircuit σ n (operandWidth k) :=
  compileAtomConcrete (fun r => ofValueRef r)
    (ArithAtom.rename ![a,b] Structured.equalityAtom)

theorem equality_correct (a b : ValueRef σ n (operandWidth k))
    (x : FixedInput σ n (operandWidth k)) (hx : x.Valid) :
    (equality a b).eval x.wireBits = true ↔ x.refValue a = x.refValue b := by
  simpa [equality, Structured.equalityAtom, ArithAtom.rename, ArithAtom.eval, Poly.rename,
    Poly.eval] using compileAtomConcrete_correct (fun r => ofValueRef r) x.wireBits
      x.refValue (fun r => represents_ofValueRef x hx r)
      (ArithAtom.rename ![a,b] Structured.equalityAtom)

theorem equality_correct_of_fits (a b : ValueRef σ n (operandWidth k))
    (x : FixedInput σ n (operandWidth k))
    (hf : ∀ r, Fits (operandWidth k) (x.refRat r)) :
    (equality a b).eval x.wireBits = true ↔ x.refValue a = x.refValue b := by
  have hr (r : ValueRef σ n (operandWidth k)) :
      (ofValueRef r).Represents x.wireBits (x.refValue r) :=
    represents_ofSignedBits (Arithmetic.SignedRationalSource.ofValueRef r) x.wireBits
      (x.refRat r) (hf r) (Arithmetic.SignedRationalSource.represents_ofValueRef x r)
  simpa [equality, Structured.equalityAtom, ArithAtom.rename, ArithAtom.eval, Poly.rename,
    Poly.eval] using compileAtomConcrete_correct (fun r => ofValueRef r) x.wireBits
      x.refValue hr (ArithAtom.rename ![a,b] Structured.equalityAtom)

theorem equality_spec : RationalEqualitySpec (equality (σ := σ) (n := n) (k := k)) :=
  fun x hx a b => equality_correct a b x hx

def equalityDepth : Nat := 32

theorem depth_equality_le (a b : ValueRef σ n (operandWidth k)) :
    (equality a b).depth ≤ equalityDepth := by
  exact depth_compileAtomValueRef (ArithAtom.rename ![a,b] Structured.equalityAtom)

def equalitySize (N : Nat) : Nat := uniformAtomSize Structured.equalityAtom N

theorem size_equality_le (a b : ValueRef σ n (operandWidth k)) :
    (equality a b).size ≤ equalitySize (operandWidth k) := by
  have h := size_compileAtomValueRef (ArithAtom.rename ![a,b] Structured.equalityAtom)
  rw [atomSize_ofValueRef_eq_uniform, uniformAtomSize_rename] at h
  exact h

theorem equalitySize_poly : Arithmetic.PolyBound equalitySize :=
  uniformAtomSize_poly Structured.equalityAtom

def timeLeafSizeBudget (N : Nat) : Nat := 1 + N * (equalitySize N + 2)
def dataLeafSizeBudget (σ : Vocabulary) (N : Nat) : Nat :=
  1 + ExplicitOccurrenceSlots.slotCount σ N * (equalitySize N + 4)
def relationLeafSizeBudget (σ : Vocabulary) (r : σ.Rel) (N : Nat) : Nat :=
  1 + N * (4 + equalitySize N + N * (3 + σ.arity r * equalitySize N))
def databaseLeafSizeBudget (σ : Vocabulary) (N : Nat) : Nat :=
  3 + timeLeafSizeBudget N + dataLeafSizeBudget σ N +
    ∑ r : σ.Rel, relationLeafSizeBudget σ r N

theorem timeLeafSizeBudget_poly : Arithmetic.PolyBound timeLeafSizeBudget :=
  Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul Arithmetic.PolyBound.id
    (Arithmetic.PolyBound.add equalitySize_poly (Arithmetic.PolyBound.const 2)))

theorem dataLeafSizeBudget_poly (σ : Vocabulary) : Arithmetic.PolyBound (dataLeafSizeBudget σ) :=
  Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul (ExplicitOccurrenceSlots.slotCount_poly σ)
    (Arithmetic.PolyBound.add equalitySize_poly (Arithmetic.PolyBound.const 4)))

theorem relationLeafSizeBudget_poly (σ : Vocabulary) (r : σ.Rel) :
    Arithmetic.PolyBound (relationLeafSizeBudget σ r) := by
  exact Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul Arithmetic.PolyBound.id
    (Arithmetic.PolyBound.add
      (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 4) equalitySize_poly)
      (Arithmetic.PolyBound.mul Arithmetic.PolyBound.id
        (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 3)
          (Arithmetic.PolyBound.scale (σ.arity r) equalitySize_poly)))))

theorem databaseLeafSizeBudget_poly (σ : Vocabulary) :
    Arithmetic.PolyBound (databaseLeafSizeBudget σ) :=
  Arithmetic.PolyBound.add
    (Arithmetic.PolyBound.add
      (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 3) timeLeafSizeBudget_poly)
      (dataLeafSizeBudget_poly σ))
    (Arithmetic.PolyBound.fintypeSum (relationLeafSizeBudget σ) (relationLeafSizeBudget_poly σ))

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialRationalEquality
