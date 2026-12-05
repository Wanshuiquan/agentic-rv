module
public import Extensions.UniformTC0.Routes.Leaves.TimestampRationalEquality
public import Extensions.UniformTC0.Routes.Leaves.TimestampActivityGuards

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampDistinctPair
open Structured Layout Machines Machines.NumericExpression
open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
open TimestampPairFanout
noncomputable section
set_option maxHeartbeats 1000000
variable {σ : Vocabulary} {n : Nat}

abbrev T := DescriptorTerminal.State
def TD := DescriptorTerminal.descriptor 64 64
abbrev AState := TimestampActivityGuards.State
def AD (σ : Vocabulary) (n : Nat) := TimestampActivityGuards.descriptor σ n
abbrev EState := TimestampRationalEquality.State
def ED (σ : Vocabulary) (n : Nat) :=
  TimestampRationalEquality.descriptor (σ := σ) (n := n)
abbrev NState := DescriptorBinary.State EState EState
def ND (σ : Vocabulary) (n : Nat) := DescriptorNeg.descriptor (ED σ n) (ED σ n)
abbrev CState := DescriptorBinary.State AState NState
def CD (σ : Vocabulary) (n : Nat) :=
  DescriptorBinary.descriptor (AD σ n) (ND σ n) 1
abbrev State := DescriptorBinary.State T CState
def descriptor (σ : Vocabulary) (n : Nat) := DescriptorBinary.descriptor TD (CD σ n) 1

def diagonalExpr : Expr 3 1 :=
  .ifEqual (.high 0 (.field 2)) (.low 0 (.field 2)) (.literal 1) (.literal 0)

def diagonalValue (q : BaseState × Nat) : Nat :=
  if q.2 / 2^q.1.level = q.2 % 2^q.1.level then 1 else 0

def diagonalWitness : WordLinearWitness childEncoding Computability.encodeNat diagonalValue :=
  (TimestampPairFanout.childEnv.compile diagonalExpr).outputCongr
    Computability.encodeNat diagonalValue (by
      intro q
      rfl)

def capacityWitness : WordLinearWitness childEncoding Computability.encodeNat
    (fun q => 2^q.1.level) :=
  (TimestampPairFanout.childEnv.compile (.field 0)).outputCongr
    Computability.encodeNat (fun q => 2^q.1.level) (by intro q; rfl)

def diagonalRoot (q : BaseState × Nat) : T :=
  ⟨q.1.level,false,diagonalValue q⟩

def diagonalRootWitness : WordLinearWitness childEncoding
    (nodeEncoding TD.fields) diagonalRoot :=
  DescriptorTerminal.rootWitness false capacityWitness diagonalWitness

def negEqualityRoot (q : BaseState × Nat) : NState :=
  ⟨TimestampRationalEquality.root (σ := σ) (n := n) q,
    TimestampRationalEquality.root (σ := σ) (n := n) q,0⟩

def negEqualityRootWitness : WordLinearWitness childEncoding
    (nodeEncoding (ND σ n).fields)
    (negEqualityRoot (σ := σ) (n := n)) :=
  DescriptorBinary.assemble (ED σ n) (ED σ n)
    (TimestampRationalEquality.rootWitness (σ := σ) (n := n))
    (TimestampRationalEquality.rootWitness (σ := σ) (n := n))
    (DescriptorBinary.literal _ 0)

def clauseRoot (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (q : BaseState × Nat) : CState :=
  ⟨TimestampActivityGuards.root order q,
    negEqualityRoot (σ := σ) (n := n) q,0⟩

def clauseRootWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness childEncoding (nodeEncoding (CD σ n).fields)
      (clauseRoot (n := n) order) :=
  DescriptorBinary.assemble (AD σ n) (ND σ n) (TimestampActivityGuards.rootWitness order)
    (negEqualityRootWitness (σ := σ) (n := n)) (DescriptorBinary.literal _ 0)

def root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (q : BaseState × Nat) : State :=
  ⟨diagonalRoot q,clauseRoot (n := n) order q,0⟩

def rootWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness childEncoding (nodeEncoding (descriptor σ n).fields)
      (root (n := n) order) :=
  DescriptorBinary.assemble TD (CD σ n) diagonalRootWitness (clauseRootWitness order)
    (DescriptorBinary.literal _ 0)

def source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) : ThresholdCircuit (Layout.width σ n k) :=
  .threshold 2 1 ![.const (decide (i = j)),
    .threshold 2 1 ![TimestampActivityGuards.source order i j,
      .neg (TimestampRationalEquality.source order i j)]]

def contract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    SourceContract (descriptor σ n) (Layout.width σ n k) :=
  let ht := DescriptorTerminal.contract (Layout.width σ n k) 64 64
  let ha := TimestampActivityGuards.contract (n := n) order k
  let he := TimestampRationalEquality.contract (σ := σ) (n := n) order k
  let hn := DescriptorNeg.contract (ED σ n) (ED σ n) he he
  let hc := DescriptorBinary.contract (AD σ n) (ND σ n) 1 ha hn
  DescriptorBinary.contract TD (CD σ n) 1 ht hc

theorem diagonalValue_pair {k : Nat} (i j : Fin (capacity k)) :
    diagonalValue (TimestampPairFanout.root σ n k,
      i.val * capacity k + j.val) = if i = j then 1 else 0 := by
  have hdiv : (i.val * capacity k + j.val) / 2^k = i.val := by
    simp only [capacity]
    rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_div_left,Nat.div_eq_of_lt]
    · simp
    · simpa [capacity] using j.isLt
    · exact pow_pos (by omega) _
  have hmod : (i.val * capacity k + j.val) % 2^k = j.val := by
    simp only [capacity]
    rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    simpa [capacity] using j.isLt
  simp only [diagonalValue,TimestampPairFanout.root,hdiv,hmod]
  by_cases h : i = j
  · simp [h]
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h,hv]

theorem related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (i j : Fin (capacity k)) :
    (contract (σ := σ) (n := n) order k).Related (source order i j)
      (root (n := n) order
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val)) := by
  let ht := DescriptorTerminal.contract (Layout.width σ n k) 64 64
  let ha := TimestampActivityGuards.contract (n := n) order k
  let he := TimestampRationalEquality.contract (σ := σ) (n := n) order k
  have hT : ht.Related (.const (decide (i = j)))
      (diagonalRoot (TimestampPairFanout.root σ n k,
        i.val * capacity k + j.val)) := by
    refine Or.inr ⟨decide (i = j),rfl,rfl,?_⟩
    simp only [diagonalRoot,diagonalValue_pair]
    by_cases h : i = j <;> simp [h]
  have hA := TimestampActivityGuards.related (n := n) order i j
  have hE := TimestampRationalEquality.related (σ := σ) (n := n) order i j
  have hN := DescriptorNeg.related_root (ED σ n) (ED σ n) he he hE hE
  let hn := DescriptorNeg.contract (ED σ n) (ED σ n) he he
  have hC := DescriptorBinary.related_root (AD σ n) (ND σ n) 1 ha hn hA hN
  simpa only [contract,source,root,clauseRoot,negEqualityRoot] using
    DescriptorBinary.related_root TD (CD σ n) 1 ht
      (DescriptorBinary.contract (AD σ n) (ND σ n) 1 ha hn) hT hC

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampDistinctPair
