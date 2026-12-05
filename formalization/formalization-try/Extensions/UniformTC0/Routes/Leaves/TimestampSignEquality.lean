module
public import Extensions.UniformTC0.Routes.Leaves.TimestampWireRank
public import Extensions.UniformTC0.Routes.Formula.DescriptorNeg
public import Extensions.UniformTC0.Routes.Formula.DescriptorTerminal

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampSignEquality
open Structured Layout Machines
open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
open TimestampPairFanout TimestampWireRank
noncomputable section
variable {σ : Vocabulary} {n : Nat}

abbrev T := DescriptorTerminal.State
def TD := DescriptorTerminal.descriptor 64 64
abbrev B := Formula.DescriptorBinary.State T T
def AD := Formula.DescriptorBinary.descriptor TD TD 2
abbrev N := Formula.DescriptorBinary.State T T
def ND := Formula.DescriptorNeg.descriptor TD TD
abbrev NN := Formula.DescriptorBinary.State N N
def NAD := Formula.DescriptorBinary.descriptor ND ND 2
abbrev RootState := Formula.DescriptorBinary.State B NN
def descriptor := Formula.DescriptorBinary.descriptor AD NAD 1

def terminal (side : Side) (q : BaseState × Nat) : T :=
  ⟨q.1.level,true,
    childEnv.evaluate (rankExpr (σ := σ) (n := n) side .sign (.literal 0)) q⟩

def capacityWitness : WordLinearWitness childEncoding Computability.encodeNat
    (fun q => 2^q.1.level) :=
  (childEnv.compile (.field 0)).outputCongr Computability.encodeNat
    (fun q => 2^q.1.level) (by intro q; rfl)

def terminalWitness (side : Side) :
    WordLinearWitness childEncoding (nodeEncoding TD.fields) (terminal (σ := σ) (n := n) side) :=
  DescriptorTerminal.rootWitness true capacityWitness (TimestampWireRank.witness side .sign)

def abRoot (q : BaseState × Nat) : B := ⟨terminal (σ := σ) (n := n) .left q,terminal (σ := σ) (n := n) .right q,0⟩
def abWitness : WordLinearWitness childEncoding (nodeEncoding AD.fields) (abRoot (σ := σ) (n := n)) :=
  Formula.DescriptorBinary.assemble TD TD (terminalWitness .left) (terminalWitness .right)
    (Formula.DescriptorBinary.literal _ 0)

def negRoot (side : Side) (q : BaseState × Nat) : N :=
  ⟨terminal (σ := σ) (n := n) side q,terminal (σ := σ) (n := n) side q,0⟩
def negWitness (side : Side) :
    WordLinearWitness childEncoding (nodeEncoding ND.fields) (negRoot (σ := σ) (n := n) side) :=
  Formula.DescriptorBinary.assemble TD TD (terminalWitness side) (terminalWitness side)
    (Formula.DescriptorBinary.literal _ 0)

def negBothRoot (q : BaseState × Nat) : NN :=
  ⟨negRoot (σ := σ) (n := n) .left q,negRoot (σ := σ) (n := n) .right q,0⟩
def negBothWitness : WordLinearWitness childEncoding (nodeEncoding NAD.fields)
    (negBothRoot (σ := σ) (n := n)) :=
  Formula.DescriptorBinary.assemble ND ND (negWitness .left) (negWitness .right)
    (Formula.DescriptorBinary.literal _ 0)

def root (q : BaseState × Nat) : RootState := ⟨abRoot (σ := σ) (n := n) q,negBothRoot (σ := σ) (n := n) q,0⟩
def rootWitness : WordLinearWitness childEncoding (nodeEncoding descriptor.fields)
    (root (σ := σ) (n := n)) :=
  Formula.DescriptorBinary.assemble AD NAD abWitness negBothWitness
    (Formula.DescriptorBinary.literal _ 0)

def source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) : ThresholdCircuit (Layout.width σ n k) :=
  let L := .input (Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inl ())))))
  let R := .input (Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl j : RatCell σ n (capacity k)),.inl ())))))
  .threshold 2 1 ![.threshold 2 2 ![L,R],.threshold 2 2 ![.neg L,.neg R]]

def contract (k : Nat) : SourceContract descriptor (Layout.width σ n k) :=
  let H := DescriptorTerminal.contract (Layout.width σ n k) 64 64
  let A := Formula.DescriptorBinary.contract TD TD 2 H H
  let G := DescriptorNeg.contract TD TD H H
  let NA := Formula.DescriptorBinary.contract ND ND 2 G G
  Formula.DescriptorBinary.contract AD NAD 1 A NA

/-- The actual root represents exact equality of the two timestamp sign bits. -/
theorem related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) :
    (contract (σ := σ) (n := n) k).Related (source order i j)
      (root (σ := σ) (n := n)
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val)) := by
  let LI := Layout.rank (Layout.wireAddress (n := n) (k := k) order
    (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inl ()))))
  let RI := Layout.rank (Layout.wireAddress (n := n) (k := k) order
    (.inr (.inl ((.inl j : RatCell σ n (capacity k)),.inl ()))))
  have hL : (DescriptorTerminal.contract (Layout.width σ n k) 64 64).Related
      (.input LI) (terminal (σ := σ) (n := n) .left
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val)) := by
    refine Or.inl ⟨LI,rfl,rfl,?_⟩
    simp [terminal]
    exact rank_eq order .left .sign i j ⟨0,capacity_pos k⟩
  have hR : (DescriptorTerminal.contract (Layout.width σ n k) 64 64).Related
      (.input RI) (terminal (σ := σ) (n := n) .right
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val)) := by
    refine Or.inl ⟨RI,rfl,rfl,?_⟩
    simp [terminal]
    exact rank_eq order .right .sign i j ⟨0,capacity_pos k⟩
  have hAB := Formula.DescriptorBinary.related_root TD TD 2
    (DescriptorTerminal.contract (Layout.width σ n k) 64 64)
    (DescriptorTerminal.contract (Layout.width σ n k) 64 64) hL hR
  have hNL := DescriptorNeg.related_root TD TD
    (DescriptorTerminal.contract (Layout.width σ n k) 64 64)
    (DescriptorTerminal.contract (Layout.width σ n k) 64 64) hL hL
  have hNR := DescriptorNeg.related_root TD TD
    (DescriptorTerminal.contract (Layout.width σ n k) 64 64)
    (DescriptorTerminal.contract (Layout.width σ n k) 64 64) hR hR
  have hNN := Formula.DescriptorBinary.related_root ND ND 2
    (DescriptorNeg.contract TD TD
      (DescriptorTerminal.contract (Layout.width σ n k) 64 64)
      (DescriptorTerminal.contract (Layout.width σ n k) 64 64))
    (DescriptorNeg.contract TD TD
      (DescriptorTerminal.contract (Layout.width σ n k) 64 64)
      (DescriptorTerminal.contract (Layout.width σ n k) 64 64)) hNL hNR
  simpa [contract,source,LI,RI,root,abRoot,negBothRoot,negRoot,TD,AD,ND,NAD,descriptor]
    using Formula.DescriptorBinary.related_root AD NAD 1 _ _ hAB hNN

theorem depth_source_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) : (source (n := n) order i j).depth ≤ 3 := by
  change (or2 (and2 (.input _) (.input _))
    (and2 (.neg (.input _)) (.neg (.input _)))).depth ≤ 3
  calc
    _ ≤ 1 + max (and2 (.input _) (.input _)).depth
        (and2 (.neg (.input _)) (.neg (.input _))).depth := depth_or2_le _ _
    _ ≤ 3 := by
      have h₁ := depth_and2_le (.input (Layout.rank (Layout.wireAddress order
        (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inl ()))))))
        (.input (Layout.rank (Layout.wireAddress order
        (.inr (.inl ((.inl j : RatCell σ n (capacity k)),.inl ()))))))
      have h₂ := depth_and2_le (.neg (.input (Layout.rank (Layout.wireAddress order
        (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inl ())))))))
        (.neg (.input (Layout.rank (Layout.wireAddress order
        (.inr (.inl ((.inl j : RatCell σ n (capacity k)),.inl ())))))))
      simp [ThresholdCircuit.depth] at h₁ h₂
      omega

theorem size_source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) : (source (n := n) order i j).size = 9 := by
  change (or2 (and2 (.input _) (.input _))
    (and2 (.neg (.input _)) (.neg (.input _)))).size = 9
  simp [ThresholdCircuit.size]

@[simp] theorem eval_source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) (bits : Fin (Layout.width σ n k) → Bool) :
    (source order i j).eval bits = true ↔
      bits (Layout.rank (Layout.wireAddress order
        (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inl ()))))) =
      bits (Layout.rank (Layout.wireAddress order
        (.inr (.inl ((.inl j : RatCell σ n (capacity k)),.inl ()))))) := by
  change (or2 (and2 (.input _) (.input _))
    (and2 (.neg (.input _)) (.neg (.input _)))).eval bits = true ↔ _
  simp only [eval_or2,eval_and2,ThresholdCircuit.eval,Bool.not_eq_true]
  generalize bits (Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl i : RatCell σ n (capacity k)),.inl ()))))) = a
  generalize bits (Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl j : RatCell σ n (capacity k)),.inl ()))))) = b
  cases a <;> cases b <;> decide

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampSignEquality
