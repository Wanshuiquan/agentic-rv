module

public import Extensions.UniformTC0.Routes.LIA.SignedReferenceContext

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.SignedReferenceDescriptor

open RV.Extensions Structured Machines
open Formula Formula.DescriptorQueryMachine Formula.RefEnvironmentMachine
open SignedCongruenceDispatch SignedReferenceContext
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

abbrev SignedState := SignedCongruenceDispatch.State
abbrev ContextState (σ : Vocabulary) (n : Nat) := SignedReferenceContext.Context (σ := σ) (n := n)
abbrev State (σ : Vocabulary) (n : Nat) := DescriptorBinary.State SignedState (ContextState σ n)
abbrev SignedFieldCount : Nat := 3+(3+1)+(4+(3+1)+1)+(3+(4+(3+1)+1)+1)

def descriptor (a b pad modulus residue : Nat) (hm : 0 < modulus) :
    Descriptor (State σ n) (SignedFieldCount+(6+1)) :=
  DescriptorBinary.descriptor
    (SignedCongruenceDispatch.descriptor pad modulus residue hm)
    (SignedReferenceContext.descriptor (σ := σ) (n := n) order a b) 0

/-- The signed source is active (stage one), while the reference context is
parked and therefore retained unchanged by every signed-source child step. -/
def rootState (a b pad modulus residue : Nat) (s : Env σ n V) (x : V) : State σ n :=
  ⟨SignedCongruenceDispatch.rootState pad modulus residue (a+b*s.level)
      (Layout.capacity s.level),
    SignedReferenceContext.ofEnv x s,1⟩

noncomputable def signedRootWitness (vars : Fin v ≃ V) (a b pad modulus residue : Nat)
    (hm : 0 < modulus) :
    WordLinearWitness (RefEnvironmentMachine.encoding (n := n) order vars)
      (nodeEncoding (SignedCongruenceDispatch.descriptor pad modulus residue hm).fields)
      (fun s => SignedCongruenceDispatch.rootState pad modulus residue (a+b*s.level)
        (Layout.capacity s.level)) := by
  let L0 := RefEnvironmentMachine.fieldWitness (n := n) order vars 0
  let L := L0.outputCongr (fun k => Computability.encodeNat (2^k))
    (Env.level : Env σ n V → Nat) (by intro s; rfl)
  let A := (PowerAffine.witness 0 0 b a).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  let P : WordLinearWitness (RefEnvironmentMachine.encoding (n := n) order vars)
      Computability.encodeNat (fun s => 2^(a+b*s.level)) :=
    (L.comp A).outputCongr Computability.encodeNat
      (fun s => 2^(a+b*s.level)) (by intro s; simp only [Function.comp_apply,id_eq]; congr 2; omega)
  let W : WordLinearWitness (RefEnvironmentMachine.encoding (n := n) order vars)
      Computability.encodeNat (fun s => Layout.capacity s.level) :=
    (RefEnvironmentMachine.fieldWitness order vars 0).outputCongr Computability.encodeNat
      (fun s => Layout.capacity s.level) (by intro s; rfl)
  let FP := ConstantCongruenceDescriptorQuery.rootWitness
    (pad := pad) (modulus := modulus) (residue := residue)
    (fun s : Env σ n V => a+b*s.level) (fun s => Layout.capacity s.level) P W
  let FN := ConstantCongruenceDescriptorQuery.rootWitness
    (pad := pad) (modulus := modulus)
    (residue := RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
    (fun s : Env σ n V => a+b*s.level) (fun s => Layout.capacity s.level) P W
  exact SignedCongruenceDispatch.rootWitness (hm := hm)
    (fun s : Env σ n V => a+b*s.level) (fun s => Layout.capacity s.level) FP FN

noncomputable def rootWitness (vars : Fin v ≃ V) (x : V)
    (a b pad modulus residue : Nat) (hm : 0 < modulus) :
    WordLinearWitness (RefEnvironmentMachine.encoding (n := n) order vars)
      (nodeEncoding (descriptor order a b pad modulus residue hm).fields)
      (rootState (σ := σ) (n := n) a b pad modulus residue · x) := by
  exact DescriptorBinary.assemble
    (SignedCongruenceDispatch.descriptor pad modulus residue hm)
    (SignedReferenceContext.descriptor (σ := σ) (n := n) order a b)
    (signedRootWitness (σ := σ) (n := n) order vars a b pad modulus residue hm)
    (SignedReferenceContext.rootWitness (n := n) order vars x)
    (DescriptorBinary.literal _ 1)

@[simp] theorem exponent_root (a b pad modulus residue : Nat) (hm : 0 < modulus)
    (s : Env σ n V) (x : V) :
    (descriptor order a b pad modulus residue hm).exponent
      (rootState (σ := σ) (n := n) a b pad modulus residue s x) = a+b*s.level := by
  change (SignedCongruenceDispatch.descriptor pad modulus residue hm).exponent
    (SignedCongruenceDispatch.rootState pad modulus residue (a+b*s.level)
      (Layout.capacity s.level)) = a+b*s.level
  exact SignedCongruenceDispatch.descriptor_exponent_root
    pad modulus residue (a+b*s.level) (Layout.capacity s.level) hm

/-- Semantic contract before the input leaves are substituted by the retained
reference bits. -/
def contract (a b pad modulus residue : Nat) (hm : 0 < modulus) (k : Nat) :=
  DescriptorBinary.contract
    (SignedCongruenceDispatch.descriptor pad modulus residue hm)
    (SignedReferenceContext.descriptor (σ := σ) (n := n) order a b) 0
    (SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity k) (a+b*k))
    (SignedReferenceContext.contract (σ := σ) (n := n) order a b (Layout.capacity k+1))

@[simp] theorem related_root (a b pad modulus residue : Nat) (hm : 0 < modulus)
    (s : Env σ n V) (x : V) :
    (contract order a b pad modulus residue hm s.level).Related
      (SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue)
      (rootState (σ := σ) (n := n) a b pad modulus residue s x) := by
  change ∃ A B,
    (SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity s.level) (a+b*s.level)).Related A
        (rootState (σ := σ) (n := n) a b pad modulus residue s x).left ∧
    (SignedReferenceContext.contract (σ := σ) (n := n) order a b
      (Layout.capacity s.level+1)).Related B
        (rootState (σ := σ) (n := n) a b pad modulus residue s x).right ∧
    SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue =
      Formula.DescriptorBinary.source 0 A B
        (rootState (σ := σ) (n := n) a b pad modulus residue s x).stage
  refine ⟨SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue,
    .const false,?_,rfl,?_⟩
  · exact SignedCongruenceDispatch.related_root pad modulus residue hm
      (Layout.capacity s.level) (a+b*s.level)
  · change SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue =
      Formula.DescriptorBinary.source 0
        (SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue)
        (.const false) (1 : Fin 3)
    rfl

/-- A stage-one contract exposing that every signed-source child retains the
reference context.  This stronger relation is used by dynamic substitution. -/
def strictContract (a b pad modulus residue : Nat) (hm : 0 < modulus) (k : Nat) :
    SourceContract (descriptor (σ := σ) (n := n) order a b pad modulus residue hm)
      (Layout.capacity k+1) where
  Related C q := q.stage.val = 1 ∧
    (SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity k) (a+b*k)).Related C q.left ∧
    (SignedReferenceContext.contract (σ := σ) (n := n) order a b
      (Layout.capacity k+1)).Related (.const false) q.right
  tag := by
    rintro C q ⟨hs,hC,hctx⟩
    unfold SignedReferenceDescriptor.descriptor
    simp only [DescriptorBinary.descriptor]
    have hs0 : q.stage.val ≠ 0 := by omega
    unfold DescriptorBinary.metadata
    rw [if_neg hs0,if_pos hs]
    change (SignedCongruenceDispatch.descriptor pad modulus residue hm).tag q.left = sourceTag C
    exact (SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity k) (a+b*k)).tag hC
  arity := by
    rintro C q ⟨hs,hC,hctx⟩
    unfold SignedReferenceDescriptor.descriptor
    simp only [DescriptorBinary.descriptor]
    have hs0 : q.stage.val ≠ 0 := by omega
    unfold DescriptorBinary.metadata
    rw [if_neg hs0,if_pos hs]
    change (SignedCongruenceDispatch.descriptor pad modulus residue hm).arity q.left =
      Arithmetic.ArithmeticSourceDescriptor.arity C
    exact (SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity k) (a+b*k)).arity hC
  cutoff := by
    rintro C q ⟨hs,hC,hctx⟩
    unfold SignedReferenceDescriptor.descriptor
    simp only [DescriptorBinary.descriptor]
    have hs0 : q.stage.val ≠ 0 := by omega
    unfold DescriptorBinary.metadata
    rw [if_neg hs0,if_pos hs]
    change (SignedCongruenceDispatch.descriptor pad modulus residue hm).cutoff q.left =
      Arithmetic.ArithmeticSourceDescriptor.cutoff C
    exact (SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity k) (a+b*k)).cutoff hC
  input := by
    rintro i q ⟨hs,hC,hctx⟩
    unfold SignedReferenceDescriptor.descriptor
    simp only [DescriptorBinary.descriptor]
    have hs0 : q.stage.val ≠ 0 := by omega
    unfold DescriptorBinary.metadata
    rw [if_neg hs0,if_pos hs]
    change (SignedCongruenceDispatch.descriptor pad modulus residue hm).inputIndex q.left = i.val
    exact (SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity k) (a+b*k)).input hC
  constant := by
    rintro c q ⟨hs,hC,hctx⟩
    unfold SignedReferenceDescriptor.descriptor
    simp only [DescriptorBinary.descriptor]
    have hs0 : q.stage.val ≠ 0 := by omega
    unfold DescriptorBinary.metadata
    rw [if_neg hs0,if_pos hs]
    change (SignedCongruenceDispatch.descriptor pad modulus residue hm).constantBit q.left =
      (if c then 1 else 0)
    exact (SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity k) (a+b*k)).constant hC
  child := by
    rintro C q ⟨hs,hC,hctx⟩ i
    have hs0 : q.stage.val ≠ 0 := by omega
    change ((DescriptorBinary.child
      (SignedCongruenceDispatch.descriptor pad modulus residue hm)
      (SignedReferenceContext.descriptor (σ := σ) (n := n) order a b) q i.val).stage.val = 1) ∧
      (SignedCongruenceDispatch.contract pad modulus residue hm
        (Layout.capacity k) (a+b*k)).Related
        (Arithmetic.ArithmeticSourceDescriptor.child C i)
        (DescriptorBinary.child
          (SignedCongruenceDispatch.descriptor pad modulus residue hm)
          (SignedReferenceContext.descriptor (σ := σ) (n := n) order a b) q i.val).left ∧
      (SignedReferenceContext.contract (σ := σ) (n := n) order a b
        (Layout.capacity k+1)).Related (.const false)
        (DescriptorBinary.child
          (SignedCongruenceDispatch.descriptor pad modulus residue hm)
          (SignedReferenceContext.descriptor (σ := σ) (n := n) order a b) q i.val).right
    simp only [DescriptorBinary.child,hs0,if_false,hs,if_true]
    exact ⟨rfl,(SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity k) (a+b*k)).child hC i,hctx⟩
  exponent_child := by
    rintro C q ⟨hs,hC,hctx⟩ i
    have hs0 : q.stage.val ≠ 0 := by omega
    change (SignedCongruenceDispatch.descriptor pad modulus residue hm).exponent
      (DescriptorBinary.child
        (SignedCongruenceDispatch.descriptor pad modulus residue hm)
        (SignedReferenceContext.descriptor (σ := σ) (n := n) order a b) q i.val).left =
      (SignedCongruenceDispatch.descriptor pad modulus residue hm).exponent q.left
    simp only [DescriptorBinary.child,hs0,if_false,hs,if_true]
    exact (SignedCongruenceDispatch.contract pad modulus residue hm
      (Layout.capacity k) (a+b*k)).exponent_child hC i

@[simp] theorem strict_related_root (a b pad modulus residue : Nat) (hm : 0 < modulus)
    (s : Env σ n V) (x : V) :
    (strictContract order a b pad modulus residue hm s.level).Related
      (SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue)
      (rootState (σ := σ) (n := n) a b pad modulus residue s x) := by
  exact ⟨rfl,SignedCongruenceDispatch.related_root pad modulus residue hm
    (Layout.capacity s.level) (a+b*s.level),rfl⟩

end
end RV.Extensions.UniformTC0.Routes.LIA.SignedReferenceDescriptor
