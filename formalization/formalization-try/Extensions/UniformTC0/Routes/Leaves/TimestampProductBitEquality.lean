module
public import Extensions.UniformTC0.Routes.Leaves.TimestampProductRoot
public import Extensions.UniformTC0.Routes.Formula.DescriptorNeg
public import Extensions.UniformTC0.Routes.Arithmetic.SignedRationalSource

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductBitEquality
open Structured Layout Machines
open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
open Arithmetic.DyadicMultiplicationNumeric Arithmetic.DyadicExplicitMultiplication
open TimestampProductDescriptor TimestampProductRoot
noncomputable section
set_option maxHeartbeats 1000000
variable {σ : Vocabulary} {n : Nat}

abbrev P := DescriptorBinary.State Ctx DescriptorTerminal.State
abbrev LD := TimestampProductDescriptor.descriptor (σ := σ) (n := n) .left
abbrev RD := TimestampProductDescriptor.descriptor (σ := σ) (n := n) .right
abbrev B := DescriptorBinary.State P P
abbrev AD := DescriptorBinary.descriptor (LD (σ := σ) (n := n)) (RD (σ := σ) (n := n)) 2
abbrev NL := DescriptorBinary.State P P
abbrev NLD := DescriptorNeg.descriptor (LD (σ := σ) (n := n)) (LD (σ := σ) (n := n))
abbrev NR := DescriptorBinary.State P P
abbrev NRD := DescriptorNeg.descriptor (RD (σ := σ) (n := n)) (RD (σ := σ) (n := n))
abbrev NN := DescriptorBinary.State NL NR
abbrev NAD := DescriptorBinary.descriptor (NLD (σ := σ) (n := n)) (NRD (σ := σ) (n := n)) 2
abbrev State := DescriptorBinary.State B NN
abbrev descriptor := DescriptorBinary.descriptor (AD (σ := σ) (n := n)) (NAD (σ := σ) (n := n)) 1

def abRoot (q : TimestampProductFeed.Query) : B :=
  ⟨TimestampProductRoot.root σ n .left q,TimestampProductRoot.root σ n .right q,0⟩

def abWitness :
    WordLinearWitness TimestampProductFeed.encoding (nodeEncoding (AD (σ := σ) (n := n)).fields)
      (abRoot (σ := σ) (n := n)) :=
  DescriptorBinary.assemble (LD (σ := σ) (n := n)) (RD (σ := σ) (n := n)) (TimestampProductRoot.rootWitness (σ := σ) (n := n) .left)
    (TimestampProductRoot.rootWitness (σ := σ) (n := n) .right) (DescriptorBinary.literal _ 0)

def negLeftRoot (q : TimestampProductFeed.Query) : NL :=
  ⟨TimestampProductRoot.root σ n .left q,TimestampProductRoot.root σ n .left q,0⟩

def negLeftWitness :
    WordLinearWitness TimestampProductFeed.encoding (nodeEncoding (NLD (σ := σ) (n := n)).fields)
      (negLeftRoot (σ := σ) (n := n)) :=
  DescriptorBinary.assemble (LD (σ := σ) (n := n)) (LD (σ := σ) (n := n)) (TimestampProductRoot.rootWitness (σ := σ) (n := n) .left)
    (TimestampProductRoot.rootWitness (σ := σ) (n := n) .left) (DescriptorBinary.literal _ 0)

def negRightRoot (q : TimestampProductFeed.Query) : NR :=
  ⟨TimestampProductRoot.root σ n .right q,TimestampProductRoot.root σ n .right q,0⟩

def negRightWitness :
    WordLinearWitness TimestampProductFeed.encoding (nodeEncoding (NRD (σ := σ) (n := n)).fields)
      (negRightRoot (σ := σ) (n := n)) :=
  DescriptorBinary.assemble (RD (σ := σ) (n := n)) (RD (σ := σ) (n := n)) (TimestampProductRoot.rootWitness (σ := σ) (n := n) .right)
    (TimestampProductRoot.rootWitness (σ := σ) (n := n) .right) (DescriptorBinary.literal _ 0)

def negBothRoot (q : TimestampProductFeed.Query) : NN :=
  ⟨negLeftRoot (σ := σ) (n := n) q,negRightRoot (σ := σ) (n := n) q,0⟩

def negBothWitness :
    WordLinearWitness TimestampProductFeed.encoding (nodeEncoding (NAD (σ := σ) (n := n)).fields)
      (negBothRoot (σ := σ) (n := n)) :=
  DescriptorBinary.assemble (NLD (σ := σ) (n := n)) (NRD (σ := σ) (n := n)) negLeftWitness negRightWitness
    (DescriptorBinary.literal _ 0)

def root (q : TimestampProductFeed.Query) : State :=
  ⟨abRoot (σ := σ) (n := n) q,negBothRoot (σ := σ) (n := n) q,0⟩

def rootWitness :
    WordLinearWitness TimestampProductFeed.encoding (nodeEncoding (descriptor (σ := σ) (n := n)).fields)
      (root (σ := σ) (n := n)) :=
  DescriptorBinary.assemble (AD (σ := σ) (n := n)) (NAD (σ := σ) (n := n)) abWitness negBothWitness
    (DescriptorBinary.literal _ 0)

def source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) (q : Fin (outputWidth k)) :
    ThresholdCircuit (Layout.width σ n k) :=
  .threshold 2 1 ![
    .threshold 2 2 ![TimestampProductRoot.source order .left i j q,
      TimestampProductRoot.source order .right i j q],
    .threshold 2 2 ![(TimestampProductRoot.source order .left i j q).neg,
      (TimestampProductRoot.source order .right i j q).neg]]

def contract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    SourceContract (descriptor (σ := σ) (n := n)) (Layout.width σ n k) :=
  let L := TimestampProductDescriptor.contract (σ := σ) (n := n) order .left k
  let R := TimestampProductDescriptor.contract (σ := σ) (n := n) order .right k
  let A := DescriptorBinary.contract (LD (σ := σ) (n := n)) (RD (σ := σ) (n := n)) 2 L R
  let gl := DescriptorNeg.contract (LD (σ := σ) (n := n)) (LD (σ := σ) (n := n)) L L
  let gr := DescriptorNeg.contract (RD (σ := σ) (n := n)) (RD (σ := σ) (n := n)) R R
  let NA := DescriptorBinary.contract (NLD (σ := σ) (n := n)) (NRD (σ := σ) (n := n)) 2 gl gr
  DescriptorBinary.contract (AD (σ := σ) (n := n)) (NAD (σ := σ) (n := n)) 1 A NA

theorem related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) (q : Fin (outputWidth k)) :
    (contract (σ := σ) (n := n) order k).Related (source order i j q)
      (root (σ := σ) (n := n)
        (TimestampPairFanout.root σ n k,i.val,j.val,q.val)) := by
  let L := TimestampProductDescriptor.contract (σ := σ) (n := n) order .left k
  let R := TimestampProductDescriptor.contract (σ := σ) (n := n) order .right k
  have hL := TimestampProductRoot.related (σ := σ) (n := n) order .left i j q
  have hR := TimestampProductRoot.related (σ := σ) (n := n) order .right i j q
  have hAB := DescriptorBinary.related_root (LD (σ := σ) (n := n)) (RD (σ := σ) (n := n)) 2 L R hL hR
  have hNL := DescriptorNeg.related_root (LD (σ := σ) (n := n)) (LD (σ := σ) (n := n)) L L hL hL
  have hNR := DescriptorNeg.related_root (RD (σ := σ) (n := n)) (RD (σ := σ) (n := n)) R R hR hR
  have hNN := DescriptorBinary.related_root
    (DescriptorNeg.descriptor (LD (σ := σ) (n := n)) (LD (σ := σ) (n := n))) (DescriptorNeg.descriptor (RD (σ := σ) (n := n)) (RD (σ := σ) (n := n))) 2
    (DescriptorNeg.contract (LD (σ := σ) (n := n)) (LD (σ := σ) (n := n)) L L) (DescriptorNeg.contract (RD (σ := σ) (n := n)) (RD (σ := σ) (n := n)) R R) hNL hNR
  simpa [contract,source,root,abRoot,negBothRoot,
    negLeftRoot,negRightRoot,LD,RD,AD,NLD,NRD,NAD,descriptor]
    using DescriptorBinary.related_root (AD (σ := σ) (n := n)) (NAD (σ := σ) (n := n)) 1 _ _ hAB hNN

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductBitEquality
