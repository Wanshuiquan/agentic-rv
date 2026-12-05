module
public import Extensions.UniformTC0.Routes.Leaves.TimestampWireRank
public import Extensions.UniformTC0.Routes.Machines.PowerAffineRun
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitNumericDescriptor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductFeed
open Structured Layout Machines Machines.NumericExpression
open TimestampPairFanout TimestampWireRank
open RV.Extensions.UniformTC0.Routes.Arithmetic
open Arithmetic.DyadicExplicitMultiplication Arithmetic.DyadicMultiplicationNumeric
noncomputable section
variable {σ : Vocabulary} {n : Nat}

inductive Product where | left | right deriving DecidableEq

abbrev Query := BaseState × Nat × Nat × Nat

def fields5 (q : Query) : Fin 5 → Nat :=
  ![2^q.1.level,q.1.widthValue,q.2.1,q.2.2.1,q.2.2.2]
def encoding (q : Query) : List Bool := RecordProjection.encodeRecord (fields5 q)

def fieldWitness (i : Fin 5) : WordLinearWitness encoding Computability.encodeNat
    (fun q => fields5 q i) :=
  (RecordProjection.witness i).reindex encoding fields5 (by intro q; rfl)

def env : Environment encoding 5 1 where
  value := fun i q => fields5 q i
  exponent := fun _ q => q.1.level
  valueMachine := fieldWitness
  powerMachine := fun _ => (fieldWitness 0).outputCongr Computability.encodeNat
    (fun q => 2^q.1.level) (by intro q; simp [fields5])

abbrev E := Expr 5 1
def pairLeft : E := .field 2
def pairRight : E := .field 3
def inputSlot : E := .field 4
def inputHalf : E := .high 0 inputSlot
def inputBit : E := .low 0 inputSlot

def componentRank (side : Side) (part : Part) : E :=
  ValidatorWireAddressExpr.rank (Layout.relationSlots σ) (Layout.argumentSlots σ)
    (Layout.variableSlots n) 0 (.literal 1)
    (match side with | .left => pairLeft | .right => pairRight)
    (.literal 0) (.literal 0) (.literal 0) (.literal (partCode part))
    (match part with | .sign => .literal 0 | _ => inputBit) (.literal 0)

/-- Physical feed of one multiplication product. Left product is
`leftMagnitude * rightDenominator`; right product is the converse. -/
def rankExpr : Product → E
  | .left => .ifEqual inputHalf (.literal 0)
      (componentRank (σ := σ) (n := n) .left .magnitude) (componentRank (σ := σ) (n := n) .right .denominator)
  | .right => .ifEqual inputHalf (.literal 0)
      (componentRank (σ := σ) (n := n) .right .magnitude) (componentRank (σ := σ) (n := n) .left .denominator)

def value (product : Product) (q : Query) : Nat := env.evaluate (rankExpr (σ := σ) (n := n) product) q

def witness (product : Product) :
    WordLinearWitness encoding Computability.encodeNat (value (σ := σ) (n := n) product) :=
  env.compile (rankExpr (σ := σ) (n := n) product)

@[simp] theorem fields5_pair (k : Nat) (i j : Fin (capacity k)) (slot : Nat) :
    fields5 (root σ n k,i.val,j.val,slot) =
      ![2^k,Layout.width σ n k,i.val,j.val,slot] := rfl

/-- Exact feed coordinate for every legal multiplication source slot. -/
theorem value_eq {k : Nat} (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : Product) (i j : Fin (capacity k)) (q : Fin (columnSlots k)) :
    value (σ := σ) (n := n) product
      (root σ n k,i.val,j.val,q.val) =
    (Layout.rank (Layout.wireAddress (n := n) (k := k) order (.inr (.inl
      ((.inl (match product with
          | .left => if q.val < operandWidth k then i else j
          | .right => if q.val < operandWidth k then j else i) : RatCell σ n (capacity k)),
       if q.val < operandWidth k then .inr (.inl
          ⟨q.val % operandWidth k,Nat.mod_lt _ (by simp [operandWidth])⟩)
       else .inr (.inr
          ⟨q.val % operandWidth k,Nat.mod_lt _ (by simp [operandWidth])⟩)))))).val := by
  -- The machine split is the dyadic high/low decomposition at operandWidth.
  have hpow : 2^k = operandWidth k := rfl
  have hN : 0 < 2^k := pow_pos (by omega) _
  have hdiv : (i.val * 2^k + j.val) / 2^k = i.val := by
    rw [Nat.add_comm, Nat.mul_comm i.val, Nat.add_mul_div_left, Nat.div_eq_of_lt]
    · simp
    · simpa [Layout.capacity] using j.isLt
    · exact hN
  have hjmod : j.val % 2^k = j.val := Nat.mod_eq_of_lt (by
    simpa [Layout.capacity] using j.isLt)
  by_cases h : q.val < operandWidth k
  · have hh : q.val / operandWidth k = 0 := Nat.div_eq_of_lt h
    have hm : q.val % operandWidth k = q.val := Nat.mod_eq_of_lt h
    cases product <;>
      simp [value,env,rankExpr,componentRank,pairLeft,pairRight,inputSlot,
        inputHalf,inputBit,Environment.evaluate,Expr.eval,fields5,TimestampPairFanout.root,hpow,h,hh,hm,hdiv,hjmod,
        ValidatorWireAddressExpr.eval_rank,Layout.rank_val,Layout.wireAddress,
        Layout.cellAddress,Layout.ratAddress,Layout.baseAddress,Layout.capacity,
        Layout.zRelation,Layout.zCapacity,Layout.zArgument,Layout.zVariable,
        Layout.variableSlots_pos,partCode] <;> ring
  · have hle : operandWidth k ≤ q.val := Nat.le_of_not_gt h
    have hlt : q.val < operandWidth k + operandWidth k := by
      simpa [columnSlots] using q.isLt
    have hh : q.val / operandWidth k = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    cases product <;>
      simp [value,env,rankExpr,componentRank,pairLeft,pairRight,inputSlot,
        inputHalf,inputBit,Environment.evaluate,Expr.eval,fields5,TimestampPairFanout.root,hpow,h,hh,hdiv,hjmod,
        ValidatorWireAddressExpr.eval_rank,Layout.rank_val,Layout.wireAddress,
        Layout.cellAddress,Layout.ratAddress,Layout.baseAddress,Layout.capacity,
        Layout.zRelation,Layout.zCapacity,Layout.zArgument,Layout.zVariable,
        Layout.variableSlots_pos,partCode] <;> ring

/-- Every legal physical product feed coordinate lies in the normalized layout. -/
theorem value_lt_width {k : Nat} (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : Product) (i j : Fin (capacity k)) (q : Fin (columnSlots k)) :
    value (σ := σ) (n := n) product (root σ n k,i.val,j.val,q.val) <
      Layout.width σ n k := by
  rw [value_eq order product i j q]
  exact (Layout.rank (Layout.wireAddress (n := n) (k := k) order (.inr (.inl
    ((.inl (match product with
      | .left => if q.val < operandWidth k then i else j
      | .right => if q.val < operandWidth k then j else i) : RatCell σ n (capacity k)),
    if q.val < operandWidth k then .inr (.inl
      ⟨q.val % operandWidth k,Nat.mod_lt _ (by simp [operandWidth])⟩)
    else .inr (.inr
      ⟨q.val % operandWidth k,Nat.mod_lt _ (by simp [operandWidth])⟩)))))).isLt

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductFeed
