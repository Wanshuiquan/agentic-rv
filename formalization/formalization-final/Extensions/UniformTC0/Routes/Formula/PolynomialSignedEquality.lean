module
public import Extensions.UniformTC0.Routes.Formula.PolynomialPackedComparison

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialSignedEquality
open RV.Extensions Structured Arithmetic RationalBundle ThresholdCircuit
open PolynomialPackedFamily DyadicExplicitMultiplication
noncomputable section

def magnitude {w k : Nat} (A : SignedRationalSource.Bits w k) (bits : Fin w → Bool) : Nat :=
  Structured.Arithmetic.binaryValue (fun i => (A.magnitude i).eval bits)
def denominator {w k : Nat} (A : SignedRationalSource.Bits w k) (bits : Fin w → Bool) : Nat :=
  Structured.Arithmetic.binaryValue (fun i => (A.denominator i).eval bits)

theorem gate_value {w z : Nat} (gate : ThresholdCircuit w) (A : Fin z → ThresholdCircuit w)
    (bits : Fin w → Bool) :
    Structured.Arithmetic.binaryValue (fun i => (and2 gate (A i)).eval bits) =
      if gate.eval bits then Structured.Arithmetic.binaryValue (fun i => (A i).eval bits) else 0 := by
  have he (i : Fin z) : (and2 gate (A i)).eval bits = (gate.eval bits && (A i).eval bits) := by
    apply Bool.eq_iff_iff.mpr
    simp only [eval_and2,Bool.and_eq_true]
  simp only [he]
  cases h : gate.eval bits <;> simp [Structured.Arithmetic.binaryValue]

theorem signed_values {w k : Nat} (A : SignedRationalSource.Bits w k) (bits : Fin w → Bool) :
    values (PolynomialSource.ofSignedBits A) bits =
      ⟨if A.sign.eval bits then 0 else magnitude A bits,
        if A.sign.eval bits then magnitude A bits else 0,denominator A bits⟩ := by
  apply Values.ext
  · change Structured.Arithmetic.binaryValue (fun i => (and2 (.neg A.sign) (A.magnitude i)).eval bits) = _
    rw [gate_value]
    cases h : A.sign.eval bits <;> simp [ThresholdCircuit.eval,h,magnitude]
  · change Structured.Arithmetic.binaryValue (fun i => (and2 A.sign (A.magnitude i)).eval bits) = _
    exact gate_value A.sign A.magnitude bits
  · rfl

/-- Exact signed equality on every bitstring. In particular the zero-product
case covers malformed zero denominators as well as either encoding of zero. -/
theorem equal_iff {w k l : Nat} (A : SignedRationalSource.Bits w k)
    (B : SignedRationalSource.Bits w l) (bits : Fin w → Bool) :
    ((PolynomialSource.ofSignedBits A).equal (PolynomialSource.ofSignedBits B)).eval bits = true ↔
      magnitude A bits*denominator B bits = magnitude B bits*denominator A bits ∧
      (A.sign.eval bits = B.sign.eval bits ∨ magnitude A bits*denominator B bits = 0) := by
  rw [old_equal_values,signed_values,signed_values]
  cases ha : A.sign.eval bits <;> cases hb : B.sign.eval bits
  all_goals simp only [Values.leftSide,Values.rightSide,ite_true,ite_false,
    Bool.false_eq_true,Bool.true_eq_false,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    eq_self,true_or,false_or,and_true]
  all_goals omega


end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialSignedEquality
