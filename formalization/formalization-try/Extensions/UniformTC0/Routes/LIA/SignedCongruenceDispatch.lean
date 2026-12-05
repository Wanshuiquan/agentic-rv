module

public import Extensions.UniformTC0.Routes.LIA.SignedCongruenceDescriptor
public import Extensions.UniformTC0.Routes.Formula.DescriptorNeg
public import Extensions.UniformTC0.LIA.SignedCongruence

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.SignedCongruenceDispatch

open RV.Extensions Machines
open Formula DescriptorQueryMachine
open SignedCongruenceDescriptor

noncomputable section

def signState (exponent : Nat) : DescriptorTerminal.State :=
  ⟨exponent,true,0⟩

def signDescriptor := DescriptorTerminal.descriptor 0 1

def negSignDescriptor := DescriptorNeg.descriptor signDescriptor signDescriptor

def positiveAndDescriptor (pad modulus residue : Nat) (hm : 0 < modulus) :=
  DescriptorBinary.descriptor negSignDescriptor
    (magnitudeDescriptor pad modulus residue hm) 2

def negativeAndDescriptor (pad modulus residue : Nat) (hm : 0 < modulus) :=
  DescriptorBinary.descriptor signDescriptor
    (magnitudeDescriptor pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) hm) 2

def descriptor (pad modulus residue : Nat) (hm : 0 < modulus) :=
  DescriptorBinary.descriptor
    (positiveAndDescriptor pad modulus residue hm)
    (negativeAndDescriptor pad modulus residue hm) 1

def signContract (width : Nat) := DescriptorTerminal.contract (width+1) 0 1

def negSignContract (width : Nat) :=
  DescriptorNeg.contract signDescriptor signDescriptor
    (signContract width) (signContract width)

def positiveAndContract (pad modulus residue : Nat) (hm : 0 < modulus)
    (width exponent : Nat) :=
  DescriptorBinary.contract negSignDescriptor
    (magnitudeDescriptor pad modulus residue hm) 2
    (negSignContract width)
    (magnitudeContract pad modulus residue hm width exponent)

def negativeAndContract (pad modulus residue : Nat) (hm : 0 < modulus)
    (width exponent : Nat) :=
  DescriptorBinary.contract signDescriptor
    (magnitudeDescriptor pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) hm) 2
    (signContract width)
    (magnitudeContract pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) hm width exponent)

def contract (pad modulus residue : Nat) (hm : 0 < modulus)
    (width exponent : Nat) :=
  DescriptorBinary.contract
    (positiveAndDescriptor pad modulus residue hm)
    (negativeAndDescriptor pad modulus residue hm) 1
    (positiveAndContract pad modulus residue hm width exponent)
    (negativeAndContract pad modulus residue hm width exponent)

def signSource (width : Nat) : ThresholdCircuit (width+1) := .input 0

def negSignSource (width : Nat) : ThresholdCircuit (width+1) :=
  .neg (signSource width)

def positiveAndSource (width pad modulus residue : Nat) : ThresholdCircuit (width+1) :=
  ThresholdCircuit.and2 (negSignSource width)
    (magnitudeSource width pad modulus residue)

def negativeAndSource (width pad modulus residue : Nat) : ThresholdCircuit (width+1) :=
  ThresholdCircuit.and2 (signSource width)
    (magnitudeSource width pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue))

def source (width pad modulus residue : Nat) : ThresholdCircuit (width+1) :=
  ThresholdCircuit.or2 (positiveAndSource width pad modulus residue)
    (negativeAndSource width pad modulus residue)

abbrev SignState := DescriptorTerminal.State
abbrev MagnitudeState := DescriptorBinary.State OuterState InnerState
abbrev NegSignState := DescriptorBinary.State SignState SignState
abbrev PositiveAndState := DescriptorBinary.State NegSignState MagnitudeState
abbrev NegativeAndState := DescriptorBinary.State SignState MagnitudeState
abbrev State := DescriptorBinary.State PositiveAndState NegativeAndState

def signRoot (exponent : Nat) := signState exponent

def negSignRoot (exponent : Nat) : NegSignState :=
  ⟨signRoot exponent,signRoot exponent,0⟩

def positiveAndRoot (pad modulus residue exponent width : Nat) :
    PositiveAndState :=
  ⟨negSignRoot exponent,
    magnitudeRootState pad modulus residue exponent width,0⟩

def negativeAndRoot (pad modulus residue exponent width : Nat) :
    NegativeAndState :=
  ⟨signRoot exponent,
    magnitudeRootState pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) exponent width,0⟩

def rootState (pad modulus residue exponent width : Nat) :
    State :=
  ⟨positiveAndRoot pad modulus residue exponent width,
    negativeAndRoot pad modulus residue exponent width,0⟩

@[simp] theorem descriptor_exponent_root (pad modulus residue exponent width : Nat)
    (hm : 0 < modulus) :
    (descriptor pad modulus residue hm).exponent
      (rootState pad modulus residue exponent width) = exponent := by
  simp [descriptor, positiveAndDescriptor, negativeAndDescriptor,
    negSignDescriptor, signDescriptor, rootState, positiveAndRoot,
    negativeAndRoot, negSignRoot, signRoot, signState,
    DescriptorBinary.descriptor, DescriptorNeg.descriptor,
    DescriptorTerminal.descriptor]

theorem sign_related (width exponent : Nat) :
    (signContract width).Related (signSource width) (signRoot exponent) := by
  left
  exact ⟨(0 : Fin (width+1)),rfl,rfl,rfl⟩

theorem negSign_related (width exponent : Nat) :
    (negSignContract width).Related (negSignSource width) (negSignRoot exponent) := by
  exact DescriptorNeg.related_root signDescriptor signDescriptor
    (signContract width) (signContract width)
    (sign_related width exponent) (sign_related width exponent)

theorem positiveAnd_related (pad modulus residue : Nat) (hm : 0 < modulus)
    (width exponent : Nat) :
    (positiveAndContract pad modulus residue hm width exponent).Related
      (positiveAndSource width pad modulus residue)
      (positiveAndRoot pad modulus residue exponent width) := by
  exact DescriptorBinary.related_root negSignDescriptor
    (magnitudeDescriptor pad modulus residue hm) 2
    (negSignContract width)
    (magnitudeContract pad modulus residue hm width exponent)
    (negSign_related width exponent)
    (magnitude_related_root pad modulus residue hm width exponent)

theorem negativeAnd_related (pad modulus residue : Nat) (hm : 0 < modulus)
    (width exponent : Nat) :
    (negativeAndContract pad modulus residue hm width exponent).Related
      (negativeAndSource width pad modulus residue)
      (negativeAndRoot pad modulus residue exponent width) := by
  exact DescriptorBinary.related_root signDescriptor
    (magnitudeDescriptor pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) hm) 2
    (signContract width)
    (magnitudeContract pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) hm width exponent)
    (sign_related width exponent)
    (magnitude_related_root pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) hm width exponent)

@[simp] theorem related_root (pad modulus residue : Nat) (hm : 0 < modulus)
    (width exponent : Nat) :
    (contract pad modulus residue hm width exponent).Related
      (source width pad modulus residue)
      (rootState pad modulus residue exponent width) := by
  exact DescriptorBinary.related_root
    (positiveAndDescriptor pad modulus residue hm)
    (negativeAndDescriptor pad modulus residue hm) 1
    (positiveAndContract pad modulus residue hm width exponent)
    (negativeAndContract pad modulus residue hm width exponent)
    (positiveAnd_related pad modulus residue hm width exponent)
    (negativeAnd_related pad modulus residue hm width exponent)

noncomputable def signRootWitness {X : Type} {ix : X → List Bool}
    (exponent : X → Nat)
    (P : WordLinearWitness ix Computability.encodeNat (fun x => 2^(exponent x))) :
    WordLinearWitness ix DescriptorTerminal.encoding (fun x => signRoot (exponent x)) := by
  exact DescriptorTerminal.rootWitness true P (DescriptorBinary.literal ix 0)

noncomputable def rootWitness {X : Type} {ix : X → List Bool}
    (exponent width : X → Nat)
    (Fpos : WordLinearWitness ix ConstantCongruenceDescriptorQuery.nodeEncoding
      (fun x => ConstantCongruenceDescriptorQuery.rootState pad modulus residue
        (exponent x) (width x)))
    (Fneg : WordLinearWitness ix ConstantCongruenceDescriptorQuery.nodeEncoding
      (fun x => ConstantCongruenceDescriptorQuery.rootState pad modulus
        (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
        (exponent x) (width x))) :
    WordLinearWitness ix
      (nodeEncoding (descriptor pad modulus residue hm).fields)
      (fun x => rootState pad modulus residue (exponent x) (width x)) := by
  let P : WordLinearWitness ix Computability.encodeNat (fun x => 2^(exponent x)) :=
    (Fpos.comp (ConstantCongruenceDescriptorQuery.nodeField 0)).outputCongr
      Computability.encodeNat (fun x => 2^(exponent x)) (by intro x; rfl)
  let S := signRootWitness exponent P
  let Z := DescriptorBinary.literal ix 0
  let NS : WordLinearWitness ix
      (nodeEncoding negSignDescriptor.fields)
      (fun x => negSignRoot (exponent x)) :=
    DescriptorBinary.assemble signDescriptor signDescriptor S S Z
  let MP := magnitudeRootWitness (hm := hm) exponent width Fpos
  let MN := magnitudeRootWitness (hm := hm) exponent width Fneg
  let AP : WordLinearWitness ix
      (nodeEncoding (positiveAndDescriptor pad modulus residue hm).fields)
      (fun x => positiveAndRoot pad modulus residue (exponent x) (width x)) :=
    DescriptorBinary.assemble negSignDescriptor
      (magnitudeDescriptor pad modulus residue hm) NS MP Z
  let AN : WordLinearWitness ix
      (nodeEncoding (negativeAndDescriptor pad modulus residue hm).fields)
      (fun x => negativeAndRoot pad modulus residue (exponent x) (width x)) :=
    DescriptorBinary.assemble signDescriptor
      (magnitudeDescriptor pad modulus
        (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) hm) S MN Z
  exact DescriptorBinary.assemble
    (positiveAndDescriptor pad modulus residue hm)
    (negativeAndDescriptor pad modulus residue hm) AP AN Z

@[simp] theorem source_eval (width pad modulus residue : Nat)
    (hm : 0 < modulus) (hpad : modulus ≤ 2^pad)
    (input : Fin (width+1) → Bool) :
    (source width pad modulus residue).eval input = true ↔
      RV.Extensions.UniformTC0.LIA.SignedMagnitudeIntCongruence
        modulus residue input := by
  rw [← RV.Extensions.UniformTC0.LIA.signedMagnitudeCongruence_iff_int hm input]
  unfold source positiveAndSource negativeAndSource negSignSource signSource
  simp only [ThresholdCircuit.eval_or2, ThresholdCircuit.eval_and2,
    ThresholdCircuit.eval]
  rw [magnitudeSource_eval width pad modulus residue hm hpad input]
  rw [magnitudeSource_eval width pad modulus
    (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue) hm hpad input]
  unfold RV.Extensions.UniformTC0.LIA.SignedMagnitudeCongruence
  cases input 0 <;> simp

end
end RV.Extensions.UniformTC0.Routes.LIA.SignedCongruenceDispatch
