module
public import Extensions.UniformTC0.Routes.Leaves.TimestampProductEquality
public import Extensions.UniformTC0.Routes.Leaves.TimestampMagnitudeZero
public import Extensions.UniformTC0.Routes.Leaves.TimestampDenominatorZero

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampRationalEquality
open Structured Layout Machines
open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
open TimestampPairFanout
noncomputable section
set_option maxHeartbeats 1000000
variable {σ : Vocabulary} {n : Nat}

abbrev PD := TimestampProductEquality.descriptor (σ := σ) (n := n)
abbrev SD := TimestampSignEquality.descriptor
abbrev MD := TimestampMagnitudeZero.descriptor σ n .left
abbrev DD := TimestampDenominatorZero.descriptor σ n .right

abbrev PState := TimestampProductEquality.State
abbrev SState := TimestampSignEquality.RootState
abbrev MState := TimestampMagnitudeZero.State
abbrev DState := TimestampDenominatorZero.State
abbrev ZState := DescriptorBinary.State MState DState
abbrev ZD := DescriptorBinary.descriptor (MD (σ := σ) (n := n))
  (DD (σ := σ) (n := n)) 1
abbrev CState := DescriptorBinary.State SState ZState
abbrev CD := DescriptorBinary.descriptor SD
  (ZD (σ := σ) (n := n)) 1
abbrev State := DescriptorBinary.State PState CState
abbrev descriptor := DescriptorBinary.descriptor (PD (σ := σ) (n := n))
  (CD (σ := σ) (n := n)) 2

def zeroRoot (q : BaseState × Nat) : ZState :=
  ⟨TimestampMagnitudeZero.root (σ := σ) (n := n) .left q,
    TimestampDenominatorZero.root (σ := σ) (n := n) .right q,0⟩

def zeroRootWitness : WordLinearWitness childEncoding
    (nodeEncoding (ZD (σ := σ) (n := n)).fields) (zeroRoot (σ := σ) (n := n)) :=
  DescriptorBinary.assemble (MD (σ := σ) (n := n)) (DD (σ := σ) (n := n))
    (TimestampMagnitudeZero.rootWitness (σ := σ) (n := n) .left)
    (TimestampDenominatorZero.rootWitness (σ := σ) (n := n) .right)
    (DescriptorBinary.literal _ 0)

def clauseRoot (q : BaseState × Nat) : CState :=
  ⟨TimestampSignEquality.root (σ := σ) (n := n) q,
    zeroRoot (σ := σ) (n := n) q,0⟩

def clauseRootWitness : WordLinearWitness childEncoding
    (nodeEncoding (CD (σ := σ) (n := n)).fields) (clauseRoot (σ := σ) (n := n)) :=
  DescriptorBinary.assemble SD (ZD (σ := σ) (n := n))
    (TimestampSignEquality.rootWitness (σ := σ) (n := n))
    (zeroRootWitness (σ := σ) (n := n)) (DescriptorBinary.literal _ 0)

def root (q : BaseState × Nat) : State :=
  ⟨TimestampProductEquality.root (σ := σ) (n := n) q,
    clauseRoot (σ := σ) (n := n) q,0⟩

def rootWitness : WordLinearWitness childEncoding
    (nodeEncoding (descriptor (σ := σ) (n := n)).fields) (root (σ := σ) (n := n)) :=
  DescriptorBinary.assemble (PD (σ := σ) (n := n)) (CD (σ := σ) (n := n))
    (TimestampProductEquality.rootWitness (σ := σ) (n := n))
    (clauseRootWitness (σ := σ) (n := n)) (DescriptorBinary.literal _ 0)

def source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) : ThresholdCircuit (Layout.width σ n k) :=
  .threshold 2 2 ![TimestampProductEquality.source order i j,
    .threshold 2 1 ![TimestampSignEquality.source order i j,
      .threshold 2 1 ![TimestampMagnitudeZero.source order .left i j,
        TimestampDenominatorZero.source order .right i j]]]

def contract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    SourceContract (descriptor (σ := σ) (n := n)) (Layout.width σ n k) :=
  let hp := TimestampProductEquality.contract (σ := σ) (n := n) order k
  let hs := TimestampSignEquality.contract (σ := σ) (n := n) k
  let hm := TimestampMagnitudeZero.contract (σ := σ) (n := n) .left k
  let hd := TimestampDenominatorZero.contract (σ := σ) (n := n) .right k
  let hz := DescriptorBinary.contract (MD (σ := σ) (n := n))
    (DD (σ := σ) (n := n)) 1 hm hd
  let hc := DescriptorBinary.contract SD
    (ZD (σ := σ) (n := n)) 1 hs hz
  DescriptorBinary.contract (PD (σ := σ) (n := n))
    (CD (σ := σ) (n := n)) 2 hp hc

theorem related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) :
    (contract (σ := σ) (n := n) order k).Related (source order i j)
      (root (σ := σ) (n := n)
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val)) := by
  let hp := TimestampProductEquality.contract (σ := σ) (n := n) order k
  let hs := TimestampSignEquality.contract (σ := σ) (n := n) k
  let hm := TimestampMagnitudeZero.contract (σ := σ) (n := n) .left k
  let hd := TimestampDenominatorZero.contract (σ := σ) (n := n) .right k
  have hP := TimestampProductEquality.related (σ := σ) (n := n) order i j
  have hS := TimestampSignEquality.related (σ := σ) (n := n) order i j
  have hM := TimestampMagnitudeZero.related (σ := σ) (n := n) order .left i j
  have hD := TimestampDenominatorZero.related (σ := σ) (n := n) order .right i j
  have hZ := DescriptorBinary.related_root (MD (σ := σ) (n := n))
    (DD (σ := σ) (n := n)) 1 hm hd hM hD
  let hz := DescriptorBinary.contract (MD (σ := σ) (n := n))
    (DD (σ := σ) (n := n)) 1 hm hd
  have hC := DescriptorBinary.related_root SD
    (ZD (σ := σ) (n := n)) 1 hs hz hS hZ
  simpa only [contract,source,root,clauseRoot,zeroRoot] using
    DescriptorBinary.related_root (PD (σ := σ) (n := n))
      (CD (σ := σ) (n := n)) 2 hp
      (DescriptorBinary.contract SD
        (ZD (σ := σ) (n := n)) 1 hs hz) hP hC

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampRationalEquality
