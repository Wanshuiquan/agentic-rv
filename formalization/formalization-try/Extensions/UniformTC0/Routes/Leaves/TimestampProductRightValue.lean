module
public import Extensions.UniformTC0.Routes.Leaves.TimestampProductRoot

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductRightValue
open RV.Extensions Structured Layout ThresholdCircuit Machines Machines.NumericExpression
open RV.Extensions.UniformTC0.Routes
open Arithmetic Arithmetic.DyadicExplicitMultiplication
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- The offset used for the second multiplier operand always lies in the
`columnSlots` word. -/
def denominatorSlot (q : Fin (operandWidth k)) : Fin (columnSlots k) :=
  Fin.cast (columnSlots_eq k).symm (Fin.natAdd (operandWidth k) q)

@[simp] theorem denominatorSlot_val (q : Fin (operandWidth k)) :
    (denominatorSlot q : Nat) = operandWidth k + q.val := rfl

@[simp] theorem denominatorSlot_not_lt (q : Fin (operandWidth k)) :
    ¬(denominatorSlot q).val < operandWidth k := by
  simp [denominatorSlot]

@[simp] theorem denominatorSlot_mod (q : Fin (operandWidth k)) :
    (denominatorSlot q).val % operandWidth k = q.val := by
  simp [denominatorSlot, Nat.add_mod, q.isLt, Nat.mod_eq_of_lt]

/-- In the right cross-product, the second multiplier operand is exactly the
left timestamp denominator bit, including all dependent casts. -/
theorem eval_right_denominator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) (q : Fin (operandWidth k))
    (bits : Fin (width σ n k) → Bool) :
    (TimestampProductRoot.physicalFeed order .right i j (denominatorSlot q)).eval bits =
      bits (rank (wireAddress order
        (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inr (.inr q)))))) := by
  unfold TimestampProductRoot.physicalFeed ThresholdCircuit.eval
  apply congrArg bits
  apply Fin.ext
  have hqmod : q.val % operandWidth k = q.val := Nat.mod_eq_of_lt q.isLt
  simp [TimestampProductFeed.value,TimestampProductFeed.env,
    TimestampProductFeed.rankExpr,TimestampProductFeed.componentRank,
    TimestampProductFeed.pairLeft,TimestampProductFeed.pairRight,
    TimestampProductFeed.inputSlot,TimestampProductFeed.inputHalf,
    TimestampProductFeed.inputBit,Environment.evaluate,Expr.eval,
    TimestampProductFeed.fields5,TimestampPairFanout.root,denominatorSlot,
    ValidatorWireAddressExpr.eval_rank,Layout.rank_val,Layout.wireAddress,
    Layout.cellAddress,Layout.ratAddress,Layout.baseAddress,Layout.capacity,
    Layout.zRelation,Layout.zCapacity,Layout.zArgument,Layout.zVariable,
    Layout.variableSlots_pos,TimestampWireRank.partCode,hqmod,q.isLt,Nat.add_mod]

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductRightValue
