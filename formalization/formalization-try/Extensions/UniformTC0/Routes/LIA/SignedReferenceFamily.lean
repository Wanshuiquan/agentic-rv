module
public import Extensions.UniformTC0.Routes.LIA.SignedReferenceSubstitution
public import Extensions.UniformTC0.Routes.LIA.SignedCongruenceUniformEndpoint
public import Extensions.UniformTC0.Routes.Formula.BoundedEnvironmentFamily
public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitBounds
public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitSize

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.SignedReferenceFamily
open RV.Extensions Structured Machines ThresholdCircuit
open Formula Formula.DescriptorQueryMachine Formula.GuardedBinderFamily
open Formula.RefEnvironmentMachine
open Formula.BoundedEnvironmentFamily
open SignedReferenceSubstitution
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

theorem feed_size_le (k pad modulus residue : Nat) (hm : 0 < modulus)
    (q : SignedReferenceDescriptor.State σ n) (i : Fin (Layout.capacity k+1)) :
    (feed order k pad modulus residue hm q i).size ≤ 1+3*Layout.capacity k := by
  unfold feed
  rw [Arithmetic.ValueRefDescriptor.realize_root]
  change (Leaves.ValidatorExplicit.refBit order (referenceAt k q) (signedWire i)).size ≤ _
  cases hr : referenceAt k q with
  | inl c => simp [Leaves.ValidatorExplicit.refBit,Leaves.ValidatorExplicit.inputWire,ThresholdCircuit.size]
  | inr u =>
    simp [Leaves.ValidatorExplicit.refBit,Leaves.ValidatorExplicit.inputWire,
      ThresholdCircuit.size_orMany,ThresholdCircuit.size_and2,ThresholdCircuit.size]
    ring_nf
    omega

theorem dispatch_size_le (width pad modulus residue : Nat) :
    (SignedCongruenceDispatch.source width pad modulus residue).size ≤
      8+2*(1+(width*2^pad+1)*(2*(width*2^pad)+4)) := by
  have hp0 := ConstantCongruenceDyadic.root_size_le width pad modulus residue
  have hn0 := ConstantCongruenceDyadic.root_size_le width pad modulus
    (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
  have hp := ThresholdCircuit.size_subst_le SignedCongruenceDescriptor.magnitudeFeed
    (ConstantCongruenceDyadic.realize width pad modulus residue .root) 1
    (by omega) (by intro i; rfl)
  have hn := ThresholdCircuit.size_subst_le SignedCongruenceDescriptor.magnitudeFeed
    (ConstantCongruenceDyadic.realize width pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) .root) 1
    (by omega) (by intro i; rfl)
  have hmp : (SignedCongruenceDescriptor.magnitudeSource width pad modulus residue).size ≤
      1+(width*2^pad+1)*(2*(width*2^pad)+4) := by simpa [SignedCongruenceDescriptor.magnitudeSource] using hp.trans (Nat.mul_le_mul_right 1 hp0)
  have hmn : (SignedCongruenceDescriptor.magnitudeSource width pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)).size ≤
      1+(width*2^pad+1)*(2*(width*2^pad)+4) := by simpa [SignedCongruenceDescriptor.magnitudeSource] using hn.trans (Nat.mul_le_mul_right 1 hn0)
  unfold SignedCongruenceDispatch.source SignedCongruenceDispatch.positiveAndSource
    SignedCongruenceDispatch.negativeAndSource SignedCongruenceDispatch.negSignSource
    SignedCongruenceDispatch.signSource
  simp only [ThresholdCircuit.size_or2,ThresholdCircuit.size_and2,ThresholdCircuit.size]
  omega

def budget (pad : Nat) (N : Nat) : Nat :=
  1+(8+2*(1+(N*2^pad+1)*(2*(N*2^pad)+4)))*(1+3*N)

theorem budget_poly (pad : Nat) : Arithmetic.PolyBound (budget pad) := by
  unfold budget
  let hN : Arithmetic.PolyBound (fun N => N) := Arithmetic.PolyBound.id
  let hM : Arithmetic.PolyBound (fun N => N*2^pad) := by
    simpa [Nat.mul_comm] using Arithmetic.PolyBound.scale (2^pad) hN
  exact Arithmetic.PolyBound.one_add
    (Arithmetic.PolyBound.mul
      (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 8)
        (Arithmetic.PolyBound.scale 2
          (Arithmetic.PolyBound.one_add
            (Arithmetic.PolyBound.mul
              (Arithmetic.PolyBound.succ hM)
              (Arithmetic.PolyBound.add (Arithmetic.PolyBound.scale 2 hM)
                (Arithmetic.PolyBound.const 4))))))
      (Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.scale 3 hN)))

theorem source_size_le (pad modulus residue : Nat) (hm : 0 < modulus)
    (s : Env σ n V) (x : V) :
    (source order pad modulus residue hm s x).size ≤ budget pad (Layout.capacity s.level) := by
  let q : SignedReferenceDescriptor.State σ n :=
    SignedReferenceDescriptor.rootState 0 0 pad modulus residue s x
  let ρ := feed order s.level pad modulus residue hm q
  let C := SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue
  change (ThresholdCircuit.subst ρ C).size ≤ budget pad (Layout.capacity s.level)
  unfold budget
  have hs := ThresholdCircuit.size_subst_le ρ C (1+3*Layout.capacity s.level)
    (by omega) (by
      intro i
      exact feed_size_le order s.level pad modulus residue hm q i)
  have hd := dispatch_size_le (Layout.capacity s.level) pad modulus residue
  calc
    _ ≤ C.size * (1+3*Layout.capacity s.level) := hs
    _ ≤ (8+2*(1+(Layout.capacity s.level*2^pad+1)*
        (2*(Layout.capacity s.level*2^pad)+4))) *
        (1+3*Layout.capacity s.level) := by
      apply Nat.mul_le_mul_right
      simpa [C] using hd
    _ ≤ 1+(8+2*(1+(Layout.capacity s.level*2^pad+1)*
        (2*(Layout.capacity s.level*2^pad)+4))) *
        (1+3*Layout.capacity s.level) := Nat.le_add_left _ _

theorem source_depth_le (pad modulus residue : Nat) (hm : 0 < modulus)
    (s : Env σ n V) (x : V) : (source order pad modulus residue hm s x).depth ≤ 9 := by
  let q : SignedReferenceDescriptor.State σ n :=
    SignedReferenceDescriptor.rootState 0 0 pad modulus residue s x
  let ρ := feed order s.level pad modulus residue hm q
  let C := SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue
  change (ThresholdCircuit.subst ρ C).depth ≤ 9
  have hs := ThresholdCircuit.depth_subst_le ρ C 2 (by
    intro i
    dsimp [ρ]
    unfold feed
    rw [Arithmetic.ValueRefDescriptor.realize_root]
    exact Leaves.ValidatorExplicit.depth_refBit_le order _ _)
  have hd : C.depth ≤ 7 := by
    dsimp [C]
    exact SignedCongruenceUniformEndpoint.source_depth_le
      (Layout.capacity s.level) pad modulus residue
  exact hs.trans (by omega)

def family (vars : Fin v ≃ V) (x : V) (a b pad modulus residue : Nat)
    (hm : 0 < modulus) : EnvFamily (n := n) order vars where
  State := DescriptorBinary.State (SignedReferenceDescriptor.State σ n)
    Arithmetic.ValueRefDescriptorQuery.State
  fieldCount := SignedReferenceDescriptor.SignedFieldCount+(6+1)+(6+1)
  descriptor := descriptor order a b pad modulus residue hm
  root s := rootState order a b pad modulus residue hm s x
  rootMachine := rootWitness order vars x a b pad modulus residue hm
  source s := source order pad modulus residue hm s x
  contract k := contract order a b pad modulus residue hm k
  related s := related_root order a b pad modulus residue hm s x

@[simp] theorem exponent_root (vars : Fin v ≃ V) (x : V)
    (a b pad modulus residue : Nat) (hm : 0 < modulus) (s : Env σ n V) :
    (family order vars x a b pad modulus residue hm).descriptor.exponent
      ((family order vars x a b pad modulus residue hm).root s) = a+b*s.level :=
  SignedReferenceDescriptor.exponent_root order a b pad modulus residue hm s x

noncomputable def certified (vars : Fin v ≃ V) (x : V)
    (a b pad modulus residue : Nat) (hm : 0 < modulus) :
    Certified (n := n) order vars a b where
  family := family order vars x a b pad modulus residue hm
  root_exponent := exponent_root order vars x a b pad modulus residue hm
  depth := 9
  budget := budget pad
  polynomial := budget_poly pad
  depth_le := fun s => source_depth_le (n := n) order pad modulus residue hm s x
  size_le := fun s => source_size_le (n := n) order pad modulus residue hm s x

end
end RV.Extensions.UniformTC0.Routes.LIA.SignedReferenceFamily
