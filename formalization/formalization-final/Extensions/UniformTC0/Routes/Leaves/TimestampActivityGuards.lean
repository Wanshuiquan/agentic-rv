module
public import Extensions.UniformTC0.Routes.Leaves.TimestampPairFanout
public import Extensions.UniformTC0.Routes.Formula.ActivityRootMachine
public import Extensions.UniformTC0.Routes.Formula.DescriptorNeg

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampActivityGuards
open Structured Layout Machines
open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
open TimestampPairFanout
noncomputable section
variable {σ : Vocabulary} {n : Nat}

abbrev A := ActivityDescriptorQuery.State
def AD (σ : Vocabulary) (n : Nat) := ActivityDescriptorQuery.descriptor σ n 64 64
abbrev N := DescriptorBinary.State A A
def ND (σ : Vocabulary) (n : Nat) := DescriptorNeg.descriptor (AD σ n) (AD σ n)
abbrev State := DescriptorBinary.State N N
def descriptor (σ : Vocabulary) (n : Nat) :=
  DescriptorBinary.descriptor (ND σ n) (ND σ n) 1

def sideQuery (left : Bool) (q : BaseState × Nat) : OccurrenceSlotQuery.Query :=
  ⟨q.1.level,if left then q.2 / 2^q.1.level else q.2 % 2^q.1.level⟩

def sideQueryWitness (left : Bool) :
    WordLinearWitness childEncoding OccurrenceSlotQuery.encoding (sideQuery left) := by
  let C := (RecordProjection.witness (0 : Fin 3)).reindex childEncoding
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)
  cases left with
  | false =>
      let f : Fin 2 → (BaseState × Nat) → Nat :=
        ![fun q => 2^q.1.level,fun q => q.2 % 2^q.1.level]
      have W : ∀ i, WordLinearWitness childEncoding Computability.encodeNat (f i) := by
        intro i
        refine Fin.cases (C.outputCongr Computability.encodeNat (f 0) (by intro q; rfl))
          (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) i
        exact rightWitness.outputCongr Computability.encodeNat (f 1) (by intro q; rfl)
      exact (WordLinearWitness.record 2 f W).outputCongr
        OccurrenceSlotQuery.encoding (sideQuery false) (by intro q; rfl)
  | true =>
      let f : Fin 2 → (BaseState × Nat) → Nat :=
        ![fun q => 2^q.1.level,fun q => q.2 / 2^q.1.level]
      have W : ∀ i, WordLinearWitness childEncoding Computability.encodeNat (f i) := by
        intro i
        refine Fin.cases (C.outputCongr Computability.encodeNat (f 0) (by intro q; rfl))
          (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) i
        exact leftWitness.outputCongr Computability.encodeNat (f 1) (by intro q; rfl)
      exact (WordLinearWitness.record 2 f W).outputCongr
        OccurrenceSlotQuery.encoding (sideQuery true) (by intro q; rfl)

def activityRoot (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (left : Bool)
    (q : BaseState × Nat) : A := ActivityRootMachine.root order false (sideQuery left q)

def activityRootWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (left : Bool) :
    WordLinearWitness childEncoding ActivityDescriptorQuery.encoding
      (activityRoot order left) :=
  (sideQueryWitness left).comp (ActivityRootMachine.witness order false)

def negRoot (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (left : Bool)
    (q : BaseState × Nat) : N :=
  ⟨activityRoot order left q,activityRoot order left q,0⟩

def negRootWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (left : Bool) :
    WordLinearWitness childEncoding (nodeEncoding (ND σ n).fields) (negRoot order left) :=
  DescriptorBinary.assemble (AD σ n) (AD σ n) (activityRootWitness order left)
    (activityRootWitness order left) (DescriptorBinary.literal _ 0)

def root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (q : BaseState × Nat) : State :=
  ⟨negRoot order true q,negRoot order false q,0⟩

def rootWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness childEncoding (nodeEncoding (descriptor σ n).fields) (root order) :=
  DescriptorBinary.assemble (ND σ n) (ND σ n) (negRootWitness order true)
    (negRootWitness order false) (DescriptorBinary.literal _ 0)

def source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) : ThresholdCircuit (Layout.width σ n k) :=
  .threshold 2 1 ![.neg (ValidatorExplicit.inputWire order (.inl i)),
    .neg (ValidatorExplicit.inputWire order (.inl j))]

def contract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    SourceContract (descriptor σ n) (Layout.width σ n k) :=
  let H := ActivityDescriptorQuery.contract σ n k 64 64 order
  let G := DescriptorNeg.contract (AD σ n) (AD σ n) H H
  DescriptorBinary.contract (ND σ n) (ND σ n) 1 G G

theorem related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) :
    (contract (n := n) order k).Related (source order i j)
      (root order (TimestampPairFanout.root σ n k,i.val * capacity k + j.val)) := by
  let H := ActivityDescriptorQuery.contract σ n k 64 64 order
  have hL : H.Related (ValidatorExplicit.inputWire order (.inl i))
      (activityRoot order true
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val)) := by
    have hd : (i.val * capacity k + j.val) / 2^k = i.val := by
      simp only [capacity]
      rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_div_left,Nat.div_eq_of_lt]
      · simp
      · simpa [capacity] using j.isLt
      · exact pow_pos (by omega) _
    have hQL : sideQuery true
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val) = ⟨k,i.val⟩ := by
      simp [sideQuery,TimestampPairFanout.root,hd]
    let si : Fin (ExplicitOccurrenceSlots.slotCount σ (capacity k)) :=
      ⟨i.val,by simp [ExplicitOccurrenceSlots.slotCount]; omega⟩
    have hsi : (si : Nat) = i.val := rfl
    rw [activityRoot,hQL,show (⟨k,i.val⟩ : OccurrenceSlotQuery.Query) =
      ⟨k,si.val⟩ by simp [hsi],ActivityRootMachine.root_exact order false si]
    refine ⟨ActivityDescriptor.root order false si,?_,rfl⟩
    simp [ActivityDescriptor.root,si,i.isLt,ActivityDescriptor.realize]
  have hR : H.Related (ValidatorExplicit.inputWire order (.inl j))
      (activityRoot order false
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val)) := by
    have hm : (i.val * capacity k + j.val) % 2^k = j.val := by
      simp only [capacity]
      rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
      simpa [capacity] using j.isLt
    have hQR : sideQuery false
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val) = ⟨k,j.val⟩ := by
      simp [sideQuery,TimestampPairFanout.root,hm]
    let sj : Fin (ExplicitOccurrenceSlots.slotCount σ (capacity k)) :=
      ⟨j.val,by simp [ExplicitOccurrenceSlots.slotCount]; omega⟩
    have hsj : (sj : Nat) = j.val := rfl
    rw [activityRoot,hQR,show (⟨k,j.val⟩ : OccurrenceSlotQuery.Query) =
      ⟨k,sj.val⟩ by simp [hsj],ActivityRootMachine.root_exact order false sj]
    refine ⟨ActivityDescriptor.root order false sj,?_,rfl⟩
    simp [ActivityDescriptor.root,sj,j.isLt,ActivityDescriptor.realize]
  have hNL := DescriptorNeg.related_root (AD σ n) (AD σ n) H H hL hL
  have hNR := DescriptorNeg.related_root (AD σ n) (AD σ n) H H hR hR
  simpa [contract,source,root,negRoot,AD,ND,descriptor]
    using DescriptorBinary.related_root (ND σ n) (ND σ n) 1
      (DescriptorNeg.contract (AD σ n) (AD σ n) H H) (DescriptorNeg.contract (AD σ n) (AD σ n) H H) hNL hNR

@[simp] theorem eval_source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) (bits : Fin (Layout.width σ n k) → Bool) :
    (source order i j).eval bits = true ↔
      (ValidatorExplicit.inputWire order (.inl i)).eval bits = false ∨
      (ValidatorExplicit.inputWire order (.inl j)).eval bits = false := by
  change (or2 (.neg _) (.neg _)).eval bits = true ↔ _
  simp only [eval_or2,ThresholdCircuit.eval]
  generalize (ValidatorExplicit.inputWire order (.inl i)).eval bits = a
  generalize (ValidatorExplicit.inputWire order (.inl j)).eval bits = b
  cases a <;> cases b <;> decide

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampActivityGuards
