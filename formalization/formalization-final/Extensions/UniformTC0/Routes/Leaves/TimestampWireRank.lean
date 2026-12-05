module
public import Extensions.UniformTC0.Routes.Leaves.TimestampPairFanout
public import Extensions.UniformTC0.Routes.Leaves.ValidatorWireAddressExpr

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampWireRank
open Structured Layout Machines Machines.NumericExpression
open TimestampPairFanout
noncomputable section
variable {σ : Vocabulary} {n : Nat}

inductive Side | left | right deriving DecidableEq
inductive Part | sign | magnitude | denominator deriving DecidableEq

def timeExpr : Side → Expr 3 1
  | .left => leftIndex
  | .right => rightIndex

def partCode : Part → Nat
  | .sign => 0
  | .magnitude => 1
  | .denominator => 2

@[simp] theorem childField_two (q : BaseState × Nat) :
    Fin.append (fields q.1) ![q.2] (2 : Fin 3) = q.2 := rfl

@[simp] theorem append2_two (a b x : Nat) :
    Fin.append ![a,b] ![x] (2 : Fin 3) = x := rfl

def rankExpr (side : Side) (part : Part) (bit : Expr 3 1) : Expr 3 1 :=
  let componentBit := match part with | .sign => .literal 0 | _ => bit
  ValidatorWireAddressExpr.rank (Layout.relationSlots σ) (Layout.argumentSlots σ)
    (Layout.variableSlots n) 0 (.literal 1) (timeExpr side) (.literal 0)
    (.literal 0) (.literal 0) (.literal (partCode part)) componentBit (.literal 0)

def value (side : Side) (part : Part) (bit : BaseState × Nat → Nat)
    (q : BaseState × Nat) : Nat :=
  childEnv.evaluate (rankExpr (σ := σ) (n := n) side part (.field 2))
    (q.1,bit q)

/-- Actual rank computation when the last input field is the component bit. -/
def witness (side : Side) (part : Part) :
    WordLinearWitness childEncoding Computability.encodeNat
      (fun q => childEnv.evaluate (rankExpr (σ := σ) (n := n) side part (.field 2)) q) :=
  childEnv.compile (rankExpr (σ := σ) (n := n) side part (.field 2))

/-- Exact physical timestamp-component rank. -/
theorem rank_eq {k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (side : Side) (part : Part)
    (i j : Fin (Layout.capacity k)) (b : Fin (Layout.capacity k)) :
    childEnv.evaluate (rankExpr (σ := σ) (n := n) side part (.literal b.val))
      (root σ n k, i.val * Layout.capacity k + j.val) =
    (Layout.rank (Layout.wireAddress (n := n) (k := k) order
      (.inr (.inl ((.inl (match side with | .left => i | .right => j) :
        RatCell σ n (Layout.capacity k)),
        match part with
        | .sign => .inl ()
        | .magnitude => .inr (.inl b)
        | .denominator => .inr (.inr b)))))).val := by
  have hN : 0 < 2^k := pow_pos (by omega) _
  have hdiv : (i.val * 2^k + j.val) / 2^k = i.val := by
    rw [Nat.add_comm, Nat.mul_comm i.val, Nat.add_mul_div_left, Nat.div_eq_of_lt]
    · simp
    · simpa [Layout.capacity] using j.isLt
    · exact hN
  have hmod : (i.val * 2^k + j.val) % 2^k = j.val := by
    rw [Nat.add_comm, Nat.mul_comm i.val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    simpa [Layout.capacity] using j.isLt
  cases side <;> cases part <;>
    simp [childEnv,rankExpr,timeExpr,leftIndex,rightIndex,root,
      Environment.evaluate,Expr.eval,ValidatorWireAddressExpr.eval_rank,
      Layout.rank_val,Layout.wireAddress,Layout.cellAddress,Layout.ratAddress,
      fields,childField_two,Layout.baseAddress,Layout.capacity,hdiv,hmod]
  all_goals simp [partCode,Layout.zRelation,Layout.zCapacity,Layout.zArgument,Layout.zVariable,hdiv,hmod]
  all_goals ring


end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampWireRank
