module

public import Extensions.UniformTC0.Routes.Formula.ThresholdPadding
public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceReplicaQueries
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitDescriptor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic

open RV.Extensions ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Arithmetic
open ArithmeticSourceDescriptor

noncomputable section

inductive Node (width pad modulus residue : Nat) where
  | root
  | equal (value : Nat)
  | lower (value : Nat)
  | upper (value : Nat)
  | negUpper (value : Nat)
  | input (index : Nat)
  | constant
  deriving DecidableEq

def weighted (width pad modulus cutoff : Nat) : ThresholdCircuit width :=
  .threshold (width * 2^pad) cutoff fun slot =>
    let i := slot.val / 2^pad
    let copy := slot.val % 2^pad
    if h : i < width ∧ copy < 2^i % modulus then .input ⟨i,h.1⟩ else .const false

def equalCircuit (width pad modulus value : Nat) : ThresholdCircuit width :=
  .threshold 2 2 fun slot =>
    if slot.val = 0 then weighted width pad modulus value
    else .neg (weighted width pad modulus (value+1))

@[simp] def realize (width pad modulus residue : Nat) :
    Node width pad modulus residue → ThresholdCircuit width
  | .root => .threshold (width * 2^pad + 1) 1 fun slot =>
      if slot.val % modulus = residue % modulus then equalCircuit width pad modulus slot.val
      else .const false
  | .equal value => equalCircuit width pad modulus value
  | .lower value => weighted width pad modulus value
  | .upper value => weighted width pad modulus (value+1)
  | .negUpper value => .neg (weighted width pad modulus (value+1))
  | .input index => if h : index < width then .input ⟨index,h⟩ else .const false
  | .constant => .const false

@[simp] def arity : Node width pad modulus residue → Nat
  | .root => width * 2^pad + 1
  | .equal _ => 2
  | .lower _ | .upper _ => width * 2^pad
  | .negUpper _ => 1
  | .input _ | .constant => 0

@[simp] def cutoff : Node width pad modulus residue → Nat
  | .root => 1
  | .equal _ => 2
  | .lower value => value
  | .upper value => value+1
  | _ => 0

@[simp] def tag : Node width pad modulus residue → ArithmeticSourceDescriptor.Tag
  | .root | .equal _ | .lower _ | .upper _ => .threshold
  | .negUpper _ => .negation
  | .input index => if index < width then .input else .constant
  | .constant => .constant

@[simp] def inputIndex : Node width pad modulus residue → Nat
  | .input index => index
  | _ => 0

@[simp] def constantBit (_ : Node width pad modulus residue) : Nat := 0

@[simp] def child (node : Node width pad modulus residue) (slot : Nat) :
    Node width pad modulus residue :=
  match node with
  | .root => if slot % modulus = residue % modulus then .equal slot else .constant
  | .equal value => if slot = 0 then .lower value else .negUpper value
  | .lower _ | .upper _ =>
      let i := slot / 2^pad
      let copy := slot % 2^pad
      if i < width ∧ copy < 2^i % modulus then .input i else .constant
  | .negUpper value => .upper value
  | .input _ | .constant => .constant

@[simp] theorem arity_realize (node : Node width pad modulus residue) :
    ArithmeticSourceDescriptor.arity (realize width pad modulus residue node) = arity node := by
  cases node <;> simp [realize, weighted, equalCircuit, ArithmeticSourceDescriptor.arity, arity]
  next index => by_cases h : index < width <;> simp [realize, h, ArithmeticSourceDescriptor.arity, ArithmeticSourceDescriptor.cutoff, ArithmeticSourceDescriptor.tag]

@[simp] theorem cutoff_realize (node : Node width pad modulus residue) :
    ArithmeticSourceDescriptor.cutoff (realize width pad modulus residue node) = cutoff node := by
  cases node <;> simp [realize, weighted, equalCircuit, ArithmeticSourceDescriptor.cutoff, cutoff]
  next index => by_cases h : index < width <;> simp [realize, h, ArithmeticSourceDescriptor.arity, ArithmeticSourceDescriptor.cutoff, ArithmeticSourceDescriptor.tag]

@[simp] theorem tag_realize (node : Node width pad modulus residue) :
    ArithmeticSourceDescriptor.tag (realize width pad modulus residue node) = tag node := by
  cases node <;> simp [realize, weighted, equalCircuit, ArithmeticSourceDescriptor.tag, tag]
  next index => by_cases h : index < width <;> simp [realize, h, ArithmeticSourceDescriptor.arity, ArithmeticSourceDescriptor.cutoff, ArithmeticSourceDescriptor.tag]

@[simp] theorem input_realize {index : Fin width} {node : Node width pad modulus residue}
    (h : realize width pad modulus residue node = .input index) : inputIndex node = index.val := by
  cases node <;> simp [realize, weighted, equalCircuit] at h ⊢
  next i =>
    split at h
    next hi =>
      injection h with hf
      exact congrArg Fin.val hf
    next => contradiction

@[simp] theorem constant_realize {b : Bool} {node : Node width pad modulus residue}
    (h : realize width pad modulus residue node = .const b) : constantBit node = if b then 1 else 0 := by
  cases node <;> simp [realize, weighted, equalCircuit] at h ⊢
  next i => split at h <;> simp_all
  next => simpa [h]

@[simp] theorem child_realize (node : Node width pad modulus residue)
    (slot : Fin (arity node)) :
    ArithmeticSourceDescriptor.child (realize width pad modulus residue node)
      ⟨slot.val, by rw [arity_realize]; exact slot.isLt⟩ =
      realize width pad modulus residue (child node slot.val) := by
  cases node with
  | root =>
      simp only [realize, weighted, equalCircuit, ArithmeticSourceDescriptor.child]
      by_cases h : slot.val % modulus = residue % modulus <;> simp [child, h]
  | equal value =>
      simp only [realize, weighted, equalCircuit, ArithmeticSourceDescriptor.child]
      by_cases h : slot.val = 0 <;> simp [child, h]
  | lower value =>
      simp only [realize, weighted, equalCircuit, ArithmeticSourceDescriptor.child]
      by_cases h : slot.val / 2^pad < width ∧ slot.val % 2^pad < 2^(slot.val / 2^pad)%modulus
      · simp [child, h, realize]
      · simp [child, h, realize]
  | upper value =>
      simp only [realize, weighted, equalCircuit, ArithmeticSourceDescriptor.child]
      by_cases h : slot.val / 2^pad < width ∧ slot.val % 2^pad < 2^(slot.val / 2^pad)%modulus
      · simp [child, h, realize]
      · simp [child, h, realize]
  | negUpper value => simp [realize, weighted, equalCircuit, ArithmeticSourceDescriptor.child, child]
  | input index => exact Fin.elim0 slot
  | constant => exact Fin.elim0 slot


end
end RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
