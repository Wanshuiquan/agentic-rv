module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapEdgeCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
open RV.Extensions Machines.NumericExpression AdditionGapDescriptor
open RV.Extensions.UniformTC0.Layout.AdditionSpec
open Formula.DescriptorQueryMachine Arithmetic.ArithmeticSourceDescriptor
open AdditionSourceDescriptor
noncomputable section

/-- The unsubstituted adder's leaves are its physical input coordinates. -/
def directSystem (w : Nat) : AdditionSourceDescriptor.System w where
  State := Fin w
  realize := .input
  arity := fun _ => 0
  cutoff := fun _ => 0
  tag := fun _ => .input
  child? := fun _ _ => none
  arity_realize := by intro i; rfl
  cutoff_realize := by intro i; rfl
  tag_realize := by intro i; rfl
  child_some_lt := by simp
  child_realize := by simp

abbrev directLeaf (a b : Nat) : Fin (a+b) → (directSystem (a+b)).State := id

theorem evaluate_field (i : Fin 11) (s : State) :
    env.evaluate (.field i : E) s = fields s i := rfl

@[simp] theorem evaluate_level_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 0 : E) (ofGate level fuel g) = 2^level := rfl
@[simp] theorem evaluate_leftWidth_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 1 : E) (ofGate level fuel g) = a := rfl
@[simp] theorem evaluate_rightWidth_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 2 : E) (ofGate level fuel g) = b := rfl
@[simp] theorem evaluate_stage_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 3 : E) (ofGate level fuel g) = 0 := rfl
@[simp] theorem evaluate_fuel_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 4 : E) (ofGate level fuel g) = fuel := rfl
@[simp] theorem evaluate_tag_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 5 : E) (ofGate level fuel g) = g.tag.val := rfl
@[simp] theorem evaluate_column_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 6 : E) (ofGate level fuel g) = g.column.val := rfl
@[simp] theorem evaluate_source_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 7 : E) (ofGate level fuel g) = g.source.val := rfl
@[simp] theorem evaluate_variant_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 8 : E) (ofGate level fuel g) = g.variant.val := rfl
@[simp] theorem evaluate_gap_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 9 : E) (ofGate level fuel g) =
      truncatedGap g.column.val g.source.val := rfl
@[simp] theorem evaluate_power2_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.power 2 : E) (ofGate level fuel g) = 2^(3*level+6) := rfl
@[simp] theorem evaluate_value_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate (.field 10 : E) (ofGate level fuel g) = 0 := rfl

set_option maxRecDepth 5000 in
@[simp] theorem evaluate_inputSide_ofGate {a b level fuel : Nat} (g : Gate a b) :
    env.evaluate inputSide (ofGate level fuel g) =
      if g.tag = (0 : Fin 16) then (if g.column.val < a then 1 else 0)
      else if g.tag = (1 : Fin 16) then (if g.column.val < b then 2 else 0)
      else 0 := by
  rcases g with ⟨tag,column,source,variant⟩
  fin_cases tag <;> simp [inputSide, inputTag, Fin.ext_iff] <;> split_ifs <;> simp_all <;> exact if_neg (by omega)

def tagCode : ArithmeticSourceDescriptor.Tag → Nat
  | .input => 0
  | .constant => 1
  | .negation => 2
  | .threshold => 3

@[simp] theorem sourceTag_eq_tagCode {w : Nat} (C : ThresholdCircuit w) :
    sourceTag C = tagCode (ArithmeticSourceDescriptor.tag C) := by
  cases C <;> rfl

set_option maxHeartbeats 1000000 in
theorem tag_ofGate {a b cap level fuel : Nat} (hcap : columns a b ≤ cap) (g : Gate a b) :
    descriptor.tag (ofGate level fuel g) =
      sourceTag (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
        (.gate fuel g)) := by
  rw [sourceTag_eq_tagCode, AdditionGapDescriptor.tag_realize]
  cases fuel with
  | zero =>
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [descriptor, kindExpr, inputTag, activeTag, negTag,
          circuit_kind_gateIndex, gateKind, directSystem,
          directLeaf, tagCode, AdditionGapDescriptor.nodeTag, h] <;>
        split_ifs <;> simp_all <;> omega
  | succ fuel =>
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [descriptor, kindExpr, inputTag, activeTag, negTag,
          circuit_kind_gateIndex, gateKind, directSystem,
          directLeaf, tagCode, AdditionGapDescriptor.nodeTag, h] <;>
        split_ifs <;> simp_all <;> omega


theorem paddedGateCount_eq_power {cap level : Nat} (hpow : cap = 2^level) :
    paddedGateCount cap = 2^(3*level+6) := by
  subst cap
  simp [paddedGateCount, pow_add, ← pow_mul, Nat.mul_comm, Nat.mul_left_comm]

set_option maxHeartbeats 1000000 in
theorem arity_ofGate {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (g : Gate a b) :
    descriptor.arity (ofGate level fuel g) =
      ArithmeticSourceDescriptor.arity
        (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
          (.gate fuel g)) := by
  rw [AdditionGapDescriptor.arity_realize]
  cases fuel with
  | zero =>
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [descriptor, arityExpr, inputTag, activeTag, negTag,
          circuit_kind_gateIndex, gateKind, directSystem, directLeaf,
          AdditionGapDescriptor.arity, h, Fin.ext_iff, paddedGateCount_eq_power hpow] <;>
        split_ifs <;> simp_all <;> omega
  | succ fuel =>
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [descriptor, arityExpr, inputTag, activeTag, negTag,
          circuit_kind_gateIndex, gateKind, directSystem, directLeaf,
          AdditionGapDescriptor.arity, h, Fin.ext_iff, paddedGateCount_eq_power hpow] <;>
        (try split_ifs) <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
theorem cutoff_ofGate {a b cap level fuel : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) :
    descriptor.cutoff (ofGate level fuel g) =
      ArithmeticSourceDescriptor.cutoff
        (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
          (.gate fuel g)) := by
  rw [AdditionGapDescriptor.cutoff_realize]
  cases fuel with
  | zero =>
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [descriptor, cutoffExpr, kindExpr, cutoffGate, inputTag, activeTag, negTag,
          circuit_kind_gateIndex, gateKind, directSystem, directLeaf,
          AdditionGapDescriptor.cutoff, truncatedGap, h, Fin.ext_iff] <;>
        split_ifs <;> simp_all <;> omega
  | succ fuel =>
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [descriptor, cutoffExpr, kindExpr, cutoffGate, inputTag, activeTag, negTag,
          circuit_kind_gateIndex, gateKind, directSystem, directLeaf,
          AdditionGapDescriptor.cutoff, truncatedGap, h, Fin.ext_iff] <;>
        (try split_ifs) <;> simp_all <;> omega


set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem input_ofGate {a b cap level fuel : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) (i : Fin (a+b))
    (hinput : AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
      (.gate fuel g) = .input i) :
    descriptor.inputIndex (ofGate level fuel g) = i.val := by
  cases fuel with
  | zero =>
      rw [AdditionGapDescriptor.realize.eq_1, circuit_kind_gateIndex] at hinput
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [AdditionGapDescriptor.realize, circuit_kind_gateIndex, gateKind,
          directSystem, directLeaf, descriptor, inputExpr, inputTag, ThresholdCircuit.input.injEq, Fin.ext_iff, h]
          at hinput ⊢ <;> (try split_ifs at hinput ⊢) <;> (try change ThresholdCircuit.input _ = ThresholdCircuit.input i at hinput) <;> (try { injection hinput with hi; exact congrArg Fin.val hi }) <;> simp_all <;> omega
  | succ fuel =>
      rw [AdditionGapDescriptor.realize.eq_2, circuit_kind_gateIndex] at hinput
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [AdditionGapDescriptor.realize, circuit_kind_gateIndex, gateKind,
          directSystem, directLeaf, descriptor, inputExpr, inputTag, ThresholdCircuit.input.injEq, Fin.ext_iff, h]
          at hinput ⊢ <;> (try split_ifs at hinput ⊢) <;> (try change ThresholdCircuit.input _ = ThresholdCircuit.input i at hinput) <;> (try { injection hinput with hi; exact congrArg Fin.val hi }) <;> simp_all <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem constant_ofGate {a b cap level fuel : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) (value : Bool)
    (hconstant : AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
      (.gate fuel g) = .const value) :
    descriptor.constantBit (ofGate level fuel g) = if value then 1 else 0 := by
  cases fuel with
  | zero =>
      rw [AdditionGapDescriptor.realize.eq_1, circuit_kind_gateIndex] at hconstant
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [AdditionGapDescriptor.realize, circuit_kind_gateIndex, gateKind,
          directSystem, directLeaf, descriptor, constantExpr, inputTag, negTag,
          cutoffGate, truncatedGap, Fin.ext_iff, h]
          at hconstant ⊢ <;> (try split_ifs at hconstant ⊢) <;> (try change ThresholdCircuit.const _ = ThresholdCircuit.const value at hconstant) <;> (try injection hconstant) <;> simp_all <;> omega
  | succ fuel =>
      rw [AdditionGapDescriptor.realize.eq_2, circuit_kind_gateIndex] at hconstant
      have ht := g.tag.isLt
      interval_cases h : g.tag.val <;>
        simp [AdditionGapDescriptor.realize, circuit_kind_gateIndex, gateKind,
          directSystem, directLeaf, descriptor, constantExpr, inputTag, negTag,
          cutoffGate, truncatedGap, Fin.ext_iff, h]
          at hconstant ⊢ <;> (try split_ifs at hconstant ⊢) <;> (try change ThresholdCircuit.const _ = ThresholdCircuit.const value at hconstant) <;> (try injection hconstant) <;> simp_all <;> omega

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
