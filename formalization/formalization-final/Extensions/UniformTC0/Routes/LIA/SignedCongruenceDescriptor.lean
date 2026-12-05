module

public import Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDescriptorComplete
public import Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadicCorrect
public import Extensions.UniformTC0.Routes.Formula.DescriptorSubstitutionCorrect
public import Extensions.UniformTC0.Routes.Formula.DescriptorTerminal
public import Extensions.UniformTC0.Routes.Machines.NumericAddition

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.SignedCongruenceDescriptor

open RV.Extensions Machines
open Formula.DescriptorQueryMachine
open ConstantCongruenceDescriptorQuery

noncomputable section

abbrev OuterState := ConstantCongruenceDescriptorQuery.State
abbrev InnerState := Formula.DescriptorTerminal.State

def terminalRoot (s : OuterState) : InnerState :=
  ⟨s.exponent,true,s.value+1⟩

set_option maxHeartbeats 500000 in
noncomputable def terminalRootWitness :
    WordLinearWitness ConstantCongruenceDescriptorQuery.nodeEncoding
      Formula.DescriptorTerminal.encoding terminalRoot := by
  let P := nodeField 0
  let Z := ConstantCongruenceDescriptorQuery.literal
    ConstantCongruenceDescriptorQuery.nodeEncoding 0
  let V := NumericAdapter.add (nodeField 3)
    (ConstantCongruenceDescriptorQuery.literal
      ConstantCongruenceDescriptorQuery.nodeEncoding 1)
  let f : Fin 3 → OuterState → Nat := ![fun s => 2^s.exponent,fun _ => 0,fun s => s.value+1]
  have W : ∀ i, WordLinearWitness ConstantCongruenceDescriptorQuery.nodeEncoding
      Computability.encodeNat (f i) := by
    intro i
    exact Fin.cases P (Fin.cases Z (Fin.cases V (fun j => Fin.elim0 j))) i
  exact (WordLinearWitness.record 3 f W).outputCongr Formula.DescriptorTerminal.encoding
    terminalRoot (by intro s; rfl)

def magnitudeDescriptor (pad modulus residue : Nat) (hm : 0 < modulus) :=
  Formula.DescriptorSubstitution.descriptor
    (ConstantCongruenceDescriptorQuery.descriptor pad modulus residue hm)
    (Formula.DescriptorTerminal.descriptor 0 1)
    terminalRoot terminalRootWitness

def magnitudeFeed {width : Nat} (i : Fin width) : ThresholdCircuit (width+1) :=
  .input i.succ

 theorem terminalRoot_related {width pad modulus residue exponent : Nat}
    (hm : 0 < modulus) {i : Fin width} {s : OuterState}
    (h : (ConstantCongruenceDescriptorQuery.contract pad modulus residue hm width exponent).Related
      (.input i) s) :
    (Formula.DescriptorTerminal.contract (width+1) 0 1).Related
      (magnitudeFeed i) (terminalRoot s) := by
  rcases h with ⟨d,hd,rfl⟩
  cases d <;> simp [ConstantCongruenceDyadic.realize,
    ConstantCongruenceDyadic.weighted, ConstantCongruenceDyadic.equalCircuit] at hd
  next index =>
    split at hd
    next hi =>
      injection hd with he
      left
      refine ⟨i.succ,rfl,rfl,?_⟩
      simp only [terminalRoot, ofNode, valueOf]
      have hv := congrArg Fin.val he.symm
      simpa using congrArg Nat.succ hv
    next => contradiction

noncomputable def magnitudeContract (pad modulus residue : Nat) (hm : 0 < modulus)
    (width exponent : Nat) :
    SourceContract (magnitudeDescriptor pad modulus residue hm) (width+1) :=
  Formula.DescriptorSubstitution.contract
    (ConstantCongruenceDescriptorQuery.descriptor pad modulus residue hm)
    (Formula.DescriptorTerminal.descriptor 0 1)
    terminalRoot terminalRootWitness
    (ConstantCongruenceDescriptorQuery.contract pad modulus residue hm width exponent)
    (Formula.DescriptorTerminal.contract (width+1) 0 1)
    magnitudeFeed (terminalRoot_related hm)


def magnitudeSource (width pad modulus residue : Nat) : ThresholdCircuit (width+1) :=
  ThresholdCircuit.subst magnitudeFeed
    (ConstantCongruenceDyadic.realize width pad modulus residue .root)

def magnitudeRootState (pad modulus residue exponent width : Nat) :=
  let s := ConstantCongruenceDescriptorQuery.rootState pad modulus residue exponent width
  Formula.DescriptorBinary.State.mk s (terminalRoot s) 0

@[simp] theorem magnitude_related_root (pad modulus residue : Nat) (hm : 0 < modulus)
    (width exponent : Nat) :
    (magnitudeContract pad modulus residue hm width exponent).Related
      (magnitudeSource width pad modulus residue)
      (magnitudeRootState pad modulus residue exponent width) := by
  apply Formula.DescriptorSubstitution.related_root
    (ConstantCongruenceDescriptorQuery.descriptor pad modulus residue hm)
    (Formula.DescriptorTerminal.descriptor 0 1)
    terminalRoot terminalRootWitness
    (ConstantCongruenceDescriptorQuery.contract pad modulus residue hm width exponent)
    (Formula.DescriptorTerminal.contract (width+1) 0 1)
    magnitudeFeed (terminalRoot_related hm)
  exact ConstantCongruenceDescriptorQuery.related_root pad modulus residue hm width exponent

set_option maxHeartbeats 1000000 in
noncomputable def magnitudeRootWitness {X : Type} {ix : X → List Bool}
    (exponent width : X → Nat)
    (F : WordLinearWitness ix ConstantCongruenceDescriptorQuery.nodeEncoding
      (fun x => ConstantCongruenceDescriptorQuery.rootState pad modulus residue
        (exponent x) (width x))) :
    WordLinearWitness ix
      (nodeEncoding (magnitudeDescriptor pad modulus residue hm).fields)
      (fun x => magnitudeRootState pad modulus residue (exponent x) (width x)) := by
  exact Formula.DescriptorSubstitution.rootWitness
    (ConstantCongruenceDescriptorQuery.descriptor pad modulus residue hm)
    (Formula.DescriptorTerminal.descriptor 0 1)
    terminalRoot terminalRootWitness F

@[simp] theorem magnitudeSource_eval (width pad modulus residue : Nat)
    (hm : 0 < modulus) (hpad : modulus ≤ 2^pad)
    (input : Fin (width+1) → Bool) :
    (magnitudeSource width pad modulus residue).eval input = true ↔
      RV.Extensions.UniformTC0.LIA.binaryValue (fun i : Fin width => input i.succ) % modulus =
        residue % modulus := by
  rw [magnitudeSource, ThresholdCircuit.eval_subst]
  exact ConstantCongruenceDyadic.root_eval_iff width pad modulus residue hm hpad
    (fun i => input i.succ)

end
end RV.Extensions.UniformTC0.Routes.LIA.SignedCongruenceDescriptor
