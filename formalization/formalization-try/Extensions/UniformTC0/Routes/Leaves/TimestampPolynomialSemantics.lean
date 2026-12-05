module

public import Extensions.UniformTC0.Routes.Leaves.PolynomialValidator
public import Extensions.UniformTC0.Routes.Formula.PolynomialSignedEquality
public import Extensions.UniformTC0.Routes.Leaves.TimestampProductEquality

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampPolynomialSemantics
open RV.Extensions Structured Layout ThresholdCircuit
open RV.Extensions.UniformTC0.Routes
open Arithmetic DyadicExplicitMultiplication DyadicExplicitUniformIndexed
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

abbrev timestampBits (i : Fin (capacity k)) :=
  SignedRationalSource.ofValueRef
    (Sum.inl (.inl i) : ValueRef σ n (operandWidth k))

def magnitude (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) : Nat :=
  Structured.Arithmetic.binaryValue fun b : Fin (operandWidth k) =>
    bits (rank (wireAddress order
      (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inr (.inl b))))))

def denominator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) : Nat :=
  Structured.Arithmetic.binaryValue fun b : Fin (operandWidth k) =>
    bits (rank (wireAddress order
      (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inr (.inr b))))))

def sign (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) : Bool :=
  bits (rank (wireAddress order
    (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inl ())))))

@[simp] theorem projected_magnitude (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    Formula.PolynomialSignedEquality.magnitude (timestampBits i) (project order bits) =
      magnitude order i bits := by
  apply congrArg Structured.Arithmetic.binaryValue
  funext b
  simp [timestampBits,Formula.PolynomialSignedEquality.magnitude,magnitude,
    SignedRationalSource.ofValueRef,refBitCircuit,inputWire,project,ThresholdCircuit.eval,Layout.capacity,
    DyadicExplicitMultiplication.operandWidth]

@[simp] theorem projected_denominator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    Formula.PolynomialSignedEquality.denominator (timestampBits i) (project order bits) =
      denominator order i bits := by
  apply congrArg Structured.Arithmetic.binaryValue
  funext b
  simp [timestampBits,Formula.PolynomialSignedEquality.denominator,denominator,
    SignedRationalSource.ofValueRef,refBitCircuit,inputWire,project,ThresholdCircuit.eval,Layout.capacity,
    DyadicExplicitMultiplication.operandWidth]

@[simp] theorem projected_sign (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (timestampBits i).sign.eval (project order bits) = sign order i bits := by
  simp [timestampBits,sign,SignedRationalSource.ofValueRef,refBitCircuit,inputWire,
    project,ThresholdCircuit.eval,Layout.capacity,
    DyadicExplicitMultiplication.operandWidth]

@[simp] theorem eval_physicalFeed (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : TimestampProductFeed.Product) (i j : Fin (capacity k))
    (q : Fin (columnSlots k)) (bits : Fin (width σ n k) → Bool) :
    (TimestampProductRoot.physicalFeed order product i j q).eval bits =
      bits (rank (wireAddress order (.inr (.inl
        ((.inl (match product with
          | .left => if q.val < operandWidth k then i else j
          | .right => if q.val < operandWidth k then j else i) : RatCell σ n (capacity k)),
        if q.val < operandWidth k then .inr (.inl
          ⟨q.val % operandWidth k,Nat.mod_lt _ (by simp [Layout.capacity,operandWidth])⟩)
        else .inr (.inr
          ⟨q.val % operandWidth k,Nat.mod_lt _ (by simp [Layout.capacity,operandWidth])⟩)))))) := by
  simp only [TimestampProductRoot.physicalFeed,ThresholdCircuit.eval]
  apply congrArg bits
  apply Fin.ext
  exact TimestampProductFeed.value_eq order product i j q

theorem productSource_depth_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : TimestampProductFeed.Product) (i j : Fin (capacity k))
    (q : Fin (outputWidth k)) :
    (TimestampProductRoot.source (n := n) order product i j q).depth ≤ 12 := by
  unfold TimestampProductRoot.source
  have hs := ThresholdCircuit.depth_subst_le
    (TimestampProductRoot.physicalFeed (n := n) order product i j) (uniformBit k q) 0 (by
      intro x
      simp [TimestampProductRoot.physicalFeed,ThresholdCircuit.depth])
  simpa using hs.trans (depth_uniformBit_le k q)

 theorem productSource_size_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : TimestampProductFeed.Product) (i j : Fin (capacity k))
    (q : Fin (outputWidth k)) :
    (TimestampProductRoot.source (n := n) order product i j q).size ≤
      uniformSourceBudget k := by
  unfold TimestampProductRoot.source
  have hs := ThresholdCircuit.size_subst_le
    (TimestampProductRoot.physicalFeed (n := n) order product i j) (uniformBit k q) 1
    (by omega) (by
      intro x
      simp [TimestampProductRoot.physicalFeed,ThresholdCircuit.size])
  have hs' : (ThresholdCircuit.subst
      (TimestampProductRoot.physicalFeed (n := n) order product i j) (uniformBit k q)).size ≤
      (uniformBit k q).size := by simpa using hs
  exact hs'.trans (size_uniformBit_le k q)

theorem product_value (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : TimestampProductFeed.Product) (i j : Fin (capacity k))
    (bits : Fin (width σ n k) → Bool) :
    Structured.Arithmetic.binaryValue (fun q : Fin (outputWidth k) =>
      (TimestampProductRoot.source order product i j q).eval bits) =
      match product with
      | .left => magnitude order i bits * denominator order j bits
      | .right => magnitude order j bits * denominator order i bits := by
  simp only [TimestampProductRoot.source,ThresholdCircuit.eval_subst]
  rw [uniformBit_value]
  have hmod (q : Fin (operandWidth k)) : q.val % operandWidth k = q.val :=
    Nat.mod_eq_of_lt q.isLt
  cases product <;>
    simp [magnitude,denominator,Layout.capacity,operandWidth,hmod,Nat.add_mod]

@[simp] theorem productEquality_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (TimestampProductEquality.source order i j).eval bits = true ↔
      magnitude order i bits * denominator order j bits =
        magnitude order j bits * denominator order i bits := by
  rw [TimestampProductEquality.source,eval_andMany]
  constructor
  · intro h
    calc
      magnitude order i bits * denominator order j bits =
          Structured.Arithmetic.binaryValue (fun q : Fin (outputWidth k) =>
            (TimestampProductRoot.source order .left i j q).eval bits) :=
        (product_value order .left i j bits).symm
      _ = Structured.Arithmetic.binaryValue (fun q : Fin (outputWidth k) =>
            (TimestampProductRoot.source order .right i j q).eval bits) := by
        apply congrArg Structured.Arithmetic.binaryValue
        funext q
        exact (SignedRationalSource.eval_circuitEq _ _ bits).mp (h q)
      _ = magnitude order j bits * denominator order i bits :=
        product_value order .right i j bits
  · intro h q
    apply (SignedRationalSource.eval_circuitEq _ _ bits).mpr
    have hv : Structured.Arithmetic.binaryValue (fun q : Fin (outputWidth k) =>
        (TimestampProductRoot.source order .left i j q).eval bits) =
      Structured.Arithmetic.binaryValue (fun q : Fin (outputWidth k) =>
        (TimestampProductRoot.source order .right i j q).eval bits) := by
      rw [product_value order .left i j bits,product_value order .right i j bits]
      exact h
    exact congrFun (Structured.Arithmetic.binaryValue_injective (outputWidth k) hv) q

/-- Polynomial timestamp equality on arbitrary rectangular input bits is
exactly cross-product equality together with the signed-zero exception. -/
theorem timestampEquality_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (PolynomialValidator.timestampEquality order i j).eval bits = true ↔
      magnitude order i bits * denominator order j bits =
          magnitude order j bits * denominator order i bits ∧
        (sign order i bits = sign order j bits ∨
          magnitude order i bits * denominator order j bits = 0) := by
  simp only [PolynomialValidator.timestampEquality, Layout.eval_projectedEvaluator]
  change
    ((PolynomialSource.ofSignedBits (timestampBits i)).equal
      (PolynomialSource.ofSignedBits (timestampBits j))).eval (project order bits) = true ↔ _
  rw [Formula.PolynomialSignedEquality.equal_iff]
  simp only [projected_magnitude,projected_denominator,projected_sign]

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampPolynomialSemantics
