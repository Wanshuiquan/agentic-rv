module

public import Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDescriptorQuery

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDescriptorQuery

open RV.Extensions Machines Machines.NumericExpression
open RV.Extensions.UniformTC0.Routes.Arithmetic
open Formula.DescriptorQueryMachine
open ConstantCongruenceDyadic ArithmeticSourceDescriptor

noncomputable section

@[simp] theorem tag_ofNode (pad : Nat) (exponent : Nat)
    (d : Node width pad modulus residue) :
    tag pad (ofNode exponent d) = Formula.DescriptorQueryMachine.sourceTag
      (realize width pad modulus residue d) := by
  cases d <;> simp [tag, nodeEnv, tagExpr, ofNode, codeOf, valueOf,
    Environment.evaluate, Expr.eval, fields, weighted, equalCircuit,
    Formula.DescriptorQueryMachine.sourceTag]
  next index => by_cases h : index < width <;> simp [h]

@[simp] theorem arity_ofNode (pad : Nat) (exponent : Nat)
    (d : Node width pad modulus residue) :
    arity pad (ofNode exponent d) = ConstantCongruenceDyadic.arity d := by
  cases d <;> simp [arity, nodeEnv, arityExpr, ofNode, codeOf, valueOf,
    Environment.evaluate, Expr.eval, fields, Nat.mul_comm]

@[simp] theorem cutoff_ofNode (pad : Nat) (exponent : Nat)
    (d : Node width pad modulus residue) :
    cutoff pad (ofNode exponent d) = ConstantCongruenceDyadic.cutoff d := by
  cases d <;> simp [cutoff, nodeEnv, cutoffExpr, ofNode, codeOf, valueOf,
    Environment.evaluate, Expr.eval, fields]

@[simp] theorem input_ofNode (pad : Nat) (exponent index : Nat) :
    inputIndex (ofNode exponent (.input index : Node width pad modulus residue)) = index := rfl

@[simp] theorem constant_ofNode (pad : Nat) (exponent : Nat)
    (d : Node width pad modulus residue) :
    constantBit (ofNode exponent d) = ConstantCongruenceDyadic.constantBit d := rfl

@[simp] theorem next_ofNode (pad modulus residue exponent : Nat)
    (d : Node width pad modulus residue) (slot : Nat) :
    next pad modulus residue (ofNode exponent d) slot =
      ofNode exponent (ConstantCongruenceDyadic.child d slot) := by
  cases d with
  | root =>
      by_cases h : slot % modulus = residue % modulus <;>
        simp [next, ofNode, codeOf, valueOf, ConstantCongruenceDyadic.child, h]
  | equal value =>
      by_cases h : slot = 0 <;>
        simp [next, ofNode, codeOf, valueOf, ConstantCongruenceDyadic.child, h]
  | lower value =>
      by_cases h : slot / 2^pad < width ∧ slot % 2^pad < 2^(slot / 2^pad)%modulus <;>
        simp [next, ofNode, codeOf, valueOf, ConstantCongruenceDyadic.child, h]
  | upper value =>
      by_cases h : slot / 2^pad < width ∧ slot % 2^pad < 2^(slot / 2^pad)%modulus <;>
        simp [next, ofNode, codeOf, valueOf, ConstantCongruenceDyadic.child, h]
  | negUpper value => simp [next, ofNode, codeOf, valueOf, ConstantCongruenceDyadic.child]
  | input index => simp [next, ofNode, codeOf, valueOf, ConstantCongruenceDyadic.child]
  | constant => simp [next, ofNode, codeOf, valueOf, ConstantCongruenceDyadic.child]

/-- Exact semantic relation between the actual four-field descriptor and the
padded congruence source tree at one width. -/
def related (pad modulus residue width exponent : Nat)
    (C : ThresholdCircuit width) (s : State) : Prop :=
  ∃ d : Node width pad modulus residue,
    C = realize width pad modulus residue d ∧ s = ofNode exponent d

def contract (pad modulus residue : Nat) (hm : 0 < modulus) (width exponent : Nat) :
    Formula.DescriptorQueryMachine.SourceContract (descriptor pad modulus residue hm) width where
  Related := related pad modulus residue width exponent
  tag := by
    rintro C s ⟨d,rfl,rfl⟩
    exact tag_ofNode pad exponent d
  arity := by
    rintro C s ⟨d,rfl,rfl⟩
    rw [ConstantCongruenceDyadic.arity_realize]
    exact arity_ofNode pad exponent d
  cutoff := by
    rintro C s ⟨d,rfl,rfl⟩
    rw [ConstantCongruenceDyadic.cutoff_realize]
    exact cutoff_ofNode pad exponent d
  input := by
    rintro i s ⟨d,hd,rfl⟩
    cases d <;> simp [realize, weighted, equalCircuit] at hd
    next index =>
      split at hd
      next h => injection hd with he; exact congrArg Fin.val he.symm
      next => contradiction
  constant := by
    rintro b s ⟨d,hd,rfl⟩
    cases d <;> simp [realize, weighted, equalCircuit, descriptor, constantBit] at hd ⊢
    next index => split at hd <;> simp_all [descriptor, constantBit]
    next => exact hd
  child := by
    rintro C s ⟨d,rfl,rfl⟩ i
    have hj : i.val < ConstantCongruenceDyadic.arity d := by
      rw [← ConstantCongruenceDyadic.arity_realize]
      exact i.isLt
    let j : Fin (ConstantCongruenceDyadic.arity d) := ⟨i.val, hj⟩
    refine ⟨ConstantCongruenceDyadic.child d j.val, ?_, ?_⟩
    · have hi : i = ⟨j.val, by rw [ConstantCongruenceDyadic.arity_realize]; exact j.isLt⟩ := by
        apply Fin.ext; rfl
      rw [hi]
      exact ConstantCongruenceDyadic.child_realize d j
    · simp [descriptor, next_ofNode, j]
  exponent_child := by
    rintro C s ⟨d,rfl,rfl⟩ i
    change (next pad modulus residue (ofNode exponent d) i.val).exponent = exponent
    rw [next_ofNode]
    rfl


def rootState (pad modulus residue exponent width : Nat) : State :=
  ofNode exponent (Node.root : Node width pad modulus residue)

@[simp] theorem related_root (pad modulus residue : Nat) (hm : 0 < modulus)
    (width exponent : Nat) :
    (contract pad modulus residue hm width exponent).Related
      (realize width pad modulus residue .root)
      (rootState pad modulus residue exponent width) :=
  ⟨.root,rfl,rfl⟩

/-- The only root inputs are the canonical dyadic radix and the actual width.
All constructor coordinates are fixed literals. -/
def rootWitness {X : Type} {ix : X → List Bool}
    (exponent width : X → Nat)
    (P : WordLinearWitness ix Computability.encodeNat (fun x => 2^(exponent x)))
    (W : WordLinearWitness ix Computability.encodeNat width) :
    WordLinearWitness ix nodeEncoding
      (fun x => rootState (pad := pad) (modulus := modulus) (residue := residue)
        (exponent x) (width x)) := by
  let f : Fin 4 → X → Nat := fun i x => fields
    (rootState (pad := pad) (modulus := modulus) (residue := residue)
      (exponent x) (width x)) i
  have F : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases P (Fin.cases W (Fin.cases (literal ix 0)
      (Fin.cases (literal ix 0) (fun j => Fin.elim0 j)))) i
  exact (WordLinearWitness.record 4 f F).outputCongr nodeEncoding _ (by intro; rfl)

end
end RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDescriptorQuery
