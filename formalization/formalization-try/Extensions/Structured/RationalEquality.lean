module

public import Extensions.Structured.ArithmeticAtoms

@[expose] public section

namespace RV.Extensions.Structured

open Arithmetic

def equalityAtom : ArithAtom (Fin 2) :=
  .eq (.var 0) (.var 1)

/-- Equality of rational values, including different unreduced fractions. -/
noncomputable def rationalEquality {σ : Vocabulary} {n N : Nat}
    (a b : ValueRef σ n N) : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  compileAtom equalityAtom ![a,b]

theorem rationalEquality_correct {σ : Vocabulary} {n N : Nat}
    (a b : ValueRef σ n N) (x : FixedInput σ n N) (h : x.Valid) :
    (rationalEquality a b).eval x.wireBits = true ↔ x.refValue a = x.refValue b := by
  simpa [rationalEquality, equalityAtom, ArithAtom.eval, Poly.eval] using
    compileAtom_correct equalityAtom ![a,b] x h

noncomputable def rationalEqualityDepth : Nat := (atomFamily equalityAtom).depthBound + 4

noncomputable def rationalEqualitySize (N : Nat) : Nat :=
  (atomFamily equalityAtom).sizeBound N * (4+6*N)

theorem depth_rationalEquality_le {σ : Vocabulary} {n N : Nat}
    (a b : ValueRef σ n N) : (rationalEquality a b).depth ≤ rationalEqualityDepth :=
  depth_compileAtom_le equalityAtom ![a,b]

theorem size_rationalEquality_le {σ : Vocabulary} {n N : Nat}
    (a b : ValueRef σ n N) : (rationalEquality a b).size ≤ rationalEqualitySize N :=
  size_compileAtom_le equalityAtom ![a,b]

theorem rationalEqualitySize_poly : PolyBound rationalEqualitySize :=
  compileAtom_size_poly equalityAtom

end RV.Extensions.Structured
