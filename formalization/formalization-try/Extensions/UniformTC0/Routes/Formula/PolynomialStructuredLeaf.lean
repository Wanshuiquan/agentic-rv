module

public import Extensions.UniformTC0.Routes.Formula.ExplicitStructuredFO
public import Extensions.UniformTC0.Routes.Formula.PolynomialRationalEquality

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialStructuredLeaf

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.ThresholdCircuit
open ExplicitOccurrenceSlots
open ExplicitRelationalLeaves
open Arithmetic.PolynomialSource

noncomputable section

/-- Explicit structured leaf whose arithmetic branch uses the explicit
dyadic rational-bundle compiler. -/
def leaf {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    IndexedAtom σ (ValueRef σ n (Arithmetic.DyadicExplicitMultiplication.operandWidth k))
      (slotCount σ (Arithmetic.DyadicExplicitMultiplication.operandWidth k)) →
      StructuredCircuit σ n (Arithmetic.DyadicExplicitMultiplication.operandWidth k)
  | .arith a => compileAtomConcrete (fun r => ofValueRef r) a
  | .rel r z xs => Structured.relationLeaf PolynomialRationalEquality.equality r z xs
  | .time q => Structured.timeLeaf PolynomialRationalEquality.equality q
  | .data q => ExplicitRelationalLeaves.dataLeaf order PolynomialRationalEquality.equality q
  | .active i => ExplicitStructuredFO.activeCircuit order i

theorem eval_leaf {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (Arithmetic.DyadicExplicitMultiplication.operandWidth k))
    (hx : x.Valid)
    (a : IndexedAtom σ
      (ValueRef σ n (Arithmetic.DyadicExplicitMultiplication.operandWidth k))
      (slotCount σ (Arithmetic.DyadicExplicitMultiplication.operandWidth k))) :
    (leaf order a).eval x.wireBits = true ↔
      IndexedAtom.Holds (x.toEvent hx) x.refValue
        (slotActive order x) a := by
  cases a with
  | arith a =>
      simpa [leaf, IndexedAtom.Holds] using
        (compileAtomConcrete_correct (fun r => ofValueRef r) x.wireBits x.refValue
          (fun r => represents_ofValueRef x hx r) a)
  | rel r z xs =>
      simpa [leaf, IndexedAtom.Holds] using
        (Structured.eval_relationLeaf PolynomialRationalEquality.equality PolynomialRationalEquality.equality_spec x hx r z xs)
  | time q =>
      simpa [leaf, IndexedAtom.Holds] using
        (Structured.eval_timeLeaf PolynomialRationalEquality.equality PolynomialRationalEquality.equality_spec x hx q)
  | data q =>
      simpa [leaf, IndexedAtom.Holds] using
        (ExplicitRelationalLeaves.eval_dataLeaf order PolynomialRationalEquality.equality PolynomialRationalEquality.equality_spec x hx q)
  | active i =>
      simpa [leaf, IndexedAtom.Holds] using
        ExplicitStructuredFO.eval_activeCircuit order x i

/-- Concrete source tree obtained by switching the arithmetic branch of the
explicit structured descriptor to the dyadic rational polynomial compiler. -/
def sourceTree {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) :
    StructuredCircuit σ n (Arithmetic.DyadicExplicitMultiplication.operandWidth k) :=
  RealSourceDescriptor.realize (leaf order)
    (RealSourceDescriptor.describe (slotRef (n := n) order) ψ
      (environmentRef (σ := σ)
        (N := Arithmetic.DyadicExplicitMultiplication.operandWidth k)))

theorem eval_sourceTree_iff_sat {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ)
    (x : FixedInput σ n (Arithmetic.DyadicExplicitMultiplication.operandWidth k))
    (hx : x.Valid) :
    (sourceTree order ψ).eval x.wireBits = true ↔
      FOFormula.sat (x.toEvent hx) 0
        (extend x.realValuation x.queryTime) ψ := by
  exact eval_descriptor_iff_sat order (leaf order) x hx
    x.wireBits (eval_leaf order x hx) ψ hψ

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialStructuredLeaf
