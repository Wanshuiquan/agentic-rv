module

public import Extensions.UniformTC0.Model.Evaluation
public import Extensions.UniformTC0.Routes.FiniteSums
public import Extensions.UniformTC0.LIA.CongruenceCircuit

@[expose] public section

/-!
# An indexed fixed-modulus congruence leaf

This is a direct indexed DAG, independent of the earlier tree-shaped
`ThresholdCircuit` implementation.  For every input bit `i` it allocates a
rectangular row of `modulus` replica gates.  Exactly `2^i % modulus` replicas
copy the bit; the remaining slots are false.  Ordinary threshold pairs then
recognize every possible reduced weighted sum.
-/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

noncomputable section

namespace IndexedCongruence

def weight (modulus i : Nat) : Nat := 2 ^ i % modulus

def bound (n modulus : Nat) : Nat := n * (modulus - 1)

def gateCount (n modulus : Nat) : Nat :=
  n + n * modulus + 4 * (bound n modulus + 1) + 1

def inputIndex (n modulus : Nat) (i : Fin n) : Fin (gateCount n modulus) :=
  ⟨i, by simp [gateCount]; omega⟩

def replicaIndex (n modulus : Nat) (i : Fin n) (k : Fin modulus) :
    Fin (gateCount n modulus) := by
  refine ⟨n + i.val * modulus + k.val, ?_⟩
  have hrow : i.val * modulus + k.val < (i.val + 1) * modulus := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_left k.isLt _
  have hrows : (i.val + 1) * modulus ≤ n * modulus :=
    Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
  simp only [gateCount]
  omega

def valueBase (n modulus v : Nat) : Nat := n + n * modulus + 4 * v

def lowerIndex (n modulus : Nat) (v : Fin (bound n modulus + 1)) :
    Fin (gateCount n modulus) :=
  ⟨valueBase n modulus v, by
    simp only [gateCount, valueBase]
    have := v.isLt
    omega⟩

def upperIndex (n modulus : Nat) (v : Fin (bound n modulus + 1)) :
    Fin (gateCount n modulus) :=
  ⟨valueBase n modulus v + 1, by
    simp only [gateCount, valueBase]
    have := v.isLt
    omega⟩

def negUpperIndex (n modulus : Nat) (v : Fin (bound n modulus + 1)) :
    Fin (gateCount n modulus) :=
  ⟨valueBase n modulus v + 2, by
    simp only [gateCount, valueBase]
    have := v.isLt
    omega⟩

def equalIndex (n modulus : Nat) (v : Fin (bound n modulus + 1)) :
    Fin (gateCount n modulus) :=
  ⟨valueBase n modulus v + 3, by
    simp only [gateCount, valueBase]
    have := v.isLt
    omega⟩

def outputIndex (n modulus : Nat) : Fin (gateCount n modulus) :=
  ⟨gateCount n modulus - 1, by simp [gateCount]⟩

/-- Arithmetic gate decoder.  The replica rectangle precedes four gates for
each possible reduced sum, followed by the output gate. -/
def kind (n modulus : Nat) (g : Fin (gateCount n modulus)) : GateKind n :=
  if hi : g.val < n then .input ⟨g.val, hi⟩
  else if hr : g.val < n + n * modulus then
    let q := g.val - n
    .threshold 1
  else if ho : g.val = gateCount n modulus - 1 then .threshold 1
  else
    let q := g.val - (n + n * modulus)
    match q % 4 with
    | 0 => .threshold (q / 4)
    | 1 => .threshold (q / 4 + 1)
    | 2 => .neg
    | _ => .threshold 2

/-- Direct connection relation.  Its witnesses are bounded by formula-fixed
rectangles/ranges and all addresses are closed arithmetic expressions. -/
def connected (n modulus residue parent child : Nat) : Prop :=
  (∃ (i : Fin n) (k : Fin modulus), k.val < weight modulus i.val ∧
    parent = (replicaIndex n modulus i k).val ∧
    child = (inputIndex n modulus i).val) ∨
  (∃ (v : Fin (bound n modulus + 1)) (i : Fin n) (k : Fin modulus),
    k.val < weight modulus i.val ∧
    (parent = (lowerIndex n modulus v).val ∨
      parent = (upperIndex n modulus v).val) ∧
    child = (replicaIndex n modulus i k).val) ∨
  (∃ v : Fin (bound n modulus + 1),
    parent = (negUpperIndex n modulus v).val ∧
    child = (upperIndex n modulus v).val) ∨
  (∃ v : Fin (bound n modulus + 1),
    parent = (equalIndex n modulus v).val ∧
    (child = (lowerIndex n modulus v).val ∨
      child = (negUpperIndex n modulus v).val)) ∨
  (∃ v : Fin (bound n modulus + 1), v.val % modulus = residue % modulus ∧
    parent = (outputIndex n modulus).val ∧
    child = (equalIndex n modulus v).val)

theorem connected_lt {n modulus residue parent child : Nat}
    (h : connected n modulus residue parent child) : child < parent := by
  rcases h with h | h | h | h | h
  · rcases h with ⟨i, k, _, rfl, rfl⟩
    simp only [replicaIndex, inputIndex]
    omega
  · rcases h with ⟨v, i, k, _, hp, rfl⟩
    have hrow : i.val * modulus + k.val < (i.val + 1) * modulus := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left k.isLt _
    have hrows : (i.val + 1) * modulus ≤ n * modulus :=
      Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
    rcases hp with rfl | rfl <;>
      simp only [lowerIndex, upperIndex, replicaIndex, valueBase] <;> omega
  · rcases h with ⟨v, rfl, rfl⟩
    simp only [negUpperIndex, upperIndex]
    omega
  · rcases h with ⟨v, rfl, hc⟩
    rcases hc with rfl | rfl <;>
      simp only [equalIndex, lowerIndex, negUpperIndex] <;> omega
  · rcases h with ⟨v, _, rfl, rfl⟩
    have hout : gateCount n modulus - 1 =
        n + n * modulus + 4 * (bound n modulus + 1) := by
      simp [gateCount]
    rw [show (outputIndex n modulus).val = gateCount n modulus - 1 by rfl, hout]
    simp only [equalIndex, valueBase]
    have := v.isLt
    omega

/-- The genuine indexed congruence DAG. -/
abbrev circuit (n modulus residue : Nat) : IndexedCircuit n where
  gateCount := gateCount n modulus
  kind := kind n modulus
  edge parent child := by
    classical
    exact decide (connected n modulus residue parent.val child.val)
  output := outputIndex n modulus
  edge_lt := by
    classical
    intro parent child h
    exact connected_lt (of_decide_eq_true h)

@[simp] theorem circuit_edge_iff (n modulus residue : Nat)
    (parent child : Fin (gateCount n modulus)) :
    (circuit n modulus residue).edge parent child = true ↔
      connected n modulus residue parent.val child.val := by
  simp [circuit]

@[simp] theorem kind_input (n modulus residue : Nat) (i : Fin n) :
    (circuit n modulus residue).kind (inputIndex n modulus i) = .input i := by
  simp [circuit, kind, inputIndex, Fin.ext_iff]

end IndexedCongruence

end
end RV.Extensions.UniformTC0.Routes.Arithmetic

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

@[simp] theorem kind_replica {n modulus residue : Nat} (hm : 0 < modulus)
    (i : Fin n) (k : Fin modulus) :
    (circuit n modulus residue).kind (replicaIndex n modulus i k) = .threshold 1 := by
  have hrow : i.val * modulus + k.val < (i.val + 1) * modulus := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_left k.isLt _
  have hrows : (i.val + 1) * modulus ≤ n * modulus :=
    Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
  have hnot : ¬n + i.val * modulus + k.val < n := by omega
  have hr : n + i.val * modulus + k.val < n + n * modulus := by omega
  simp only [circuit, kind, replicaIndex, hnot, ↓reduceDIte, hr]

@[simp] theorem kind_lower {n modulus residue : Nat}
    (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).kind (lowerIndex n modulus v) = .threshold v.val := by
  have hn : ¬valueBase n modulus v.val < n := by unfold valueBase; omega
  have hr : ¬valueBase n modulus v.val < n + n * modulus := by unfold valueBase; omega
  have hno : valueBase n modulus v.val ≠ gateCount n modulus - 1 := by
    simp only [valueBase, gateCount]
    have := v.isLt
    omega
  have hsub : valueBase n modulus v.val - (n + n * modulus) = 4*v.val := by
    unfold valueBase
    omega
  simp only [circuit, kind, lowerIndex, hn, ↓reduceDIte, hr, hno, hsub]
  simp

@[simp] theorem kind_upper {n modulus residue : Nat}
    (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).kind (upperIndex n modulus v) = .threshold (v.val+1) := by
  have hn : ¬valueBase n modulus v.val + 1 < n := by unfold valueBase; omega
  have hr : ¬valueBase n modulus v.val + 1 < n + n * modulus := by unfold valueBase; omega
  have hno : valueBase n modulus v.val + 1 ≠ gateCount n modulus - 1 := by
    simp only [valueBase, gateCount]
    have := v.isLt
    omega
  have hsub : valueBase n modulus v.val + 1 - (n + n * modulus) = 4*v.val+1 := by
    unfold valueBase
    omega
  have hdiv : (4*v.val+1)/4 = v.val := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  simp only [circuit, kind, upperIndex, hn, ↓reduceDIte, hr, hno, hsub, hdiv]
  simp

@[simp] theorem kind_negUpper {n modulus residue : Nat}
    (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).kind (negUpperIndex n modulus v) = .neg := by
  have hn : ¬valueBase n modulus v.val + 2 < n := by unfold valueBase; omega
  have hr : ¬valueBase n modulus v.val + 2 < n + n * modulus := by unfold valueBase; omega
  have hno : valueBase n modulus v.val + 2 ≠ gateCount n modulus - 1 := by
    simp only [valueBase, gateCount]
    have := v.isLt
    omega
  have hsub : valueBase n modulus v.val + 2 - (n + n * modulus) = 4*v.val+2 := by
    unfold valueBase
    omega
  simp only [circuit, kind, negUpperIndex, hn, ↓reduceDIte, hr, hno, hsub]
  simp

@[simp] theorem kind_equal {n modulus residue : Nat}
    (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).kind (equalIndex n modulus v) = .threshold 2 := by
  have hn : ¬valueBase n modulus v.val + 3 < n := by unfold valueBase; omega
  have hr : ¬valueBase n modulus v.val + 3 < n + n * modulus := by unfold valueBase; omega
  have hno : valueBase n modulus v.val + 3 ≠ gateCount n modulus - 1 := by
    simp only [valueBase, gateCount]
    have := v.isLt
    omega
  have hsub : valueBase n modulus v.val + 3 - (n + n * modulus) = 4*v.val+3 := by
    unfold valueBase
    omega
  simp only [circuit, kind, equalIndex, hn, ↓reduceDIte, hr, hno, hsub]
  simp

@[simp] theorem kind_output {n modulus residue : Nat} :
    (circuit n modulus residue).kind (outputIndex n modulus) = .threshold 1 := by
  have hout : gateCount n modulus - 1 =
      n + n * modulus + 4 * (bound n modulus + 1) := by simp [gateCount]
  have hn : ¬gateCount n modulus - 1 < n := by rw [hout]; omega
  have hr : ¬gateCount n modulus - 1 < n + n * modulus := by rw [hout]; omega
  simp only [circuit, kind, outputIndex, hn, ↓reduceDIte, hr]

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

@[simp] theorem edge_replica_iff {n modulus residue : Nat} (hm : 0 < modulus)
    (i : Fin n) (k : Fin modulus) (child : Fin (gateCount n modulus)) :
    (circuit n modulus residue).edge (replicaIndex n modulus i k) child = true ↔
      k.val < weight modulus i.val ∧ child = inputIndex n modulus i := by
  rw [circuit_edge_iff]
  simp only [connected]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · rcases h with ⟨i', k', hk', hp, hc⟩
      have hval : n + i.val*modulus+k.val = n+i'.val*modulus+k'.val := by
        simpa only [replicaIndex] using hp
      have hbase : i.val*modulus+k.val = i'.val*modulus+k'.val := by omega
      have hd := congrArg (fun q : Nat => q / modulus) hbase
      have hi : i=i' := by
        apply Fin.ext
        simpa [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt k.isLt,
          Nat.div_eq_of_lt k'.isLt] using hd
      subst i'
      have hkk : k=k' := by apply Fin.ext; omega
      subst k'
      exact ⟨hk', Fin.ext hc⟩
    · rcases h with ⟨v, i', k', _, hp, _⟩
      rcases hp with hp | hp <;> simp only [replicaIndex, lowerIndex, upperIndex,
        valueBase] at hp <;>
        have hrow : i.val*modulus+k.val < (i.val+1)*modulus := by
          rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      all_goals
        have hrows : (i.val+1)*modulus ≤ n*modulus :=
          Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
        omega
    · rcases h with ⟨v, hp, _⟩
      simp only [replicaIndex, negUpperIndex, valueBase] at hp
      have hrow : i.val*modulus+k.val < (i.val+1)*modulus := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      have hrows : (i.val+1)*modulus ≤ n*modulus :=
        Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
      omega
    · rcases h with ⟨v, hp, _⟩
      simp only [replicaIndex, equalIndex, valueBase] at hp
      have hrow : i.val*modulus+k.val < (i.val+1)*modulus := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      have hrows : (i.val+1)*modulus ≤ n*modulus :=
        Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
      omega
    · rcases h with ⟨v, _, hp, _⟩
      have hout : gateCount n modulus - 1 =
          n+n*modulus+4*(bound n modulus+1) := by simp [gateCount]
      simp only [replicaIndex, outputIndex] at hp
      rw [hout] at hp
      have hrow : i.val*modulus+k.val < (i.val+1)*modulus := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      have hrows : (i.val+1)*modulus ≤ n*modulus :=
        Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
      omega
  · rintro ⟨hk, rfl⟩
    left
    exact ⟨i, k, hk, rfl, rfl⟩

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

@[simp] theorem edge_lower_iff {n modulus residue : Nat}
    (v : Fin (bound n modulus + 1)) (child : Fin (gateCount n modulus)) :
    (circuit n modulus residue).edge (lowerIndex n modulus v) child = true ↔
      ∃ (i : Fin n) (k : Fin modulus), k.val < weight modulus i.val ∧
        child = replicaIndex n modulus i k := by
  rw [circuit_edge_iff]
  simp only [connected]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · rcases h with ⟨i,k,_,hp,_⟩
      simp only [lowerIndex, replicaIndex, valueBase] at hp
      have hrow : i.val*modulus+k.val < (i.val+1)*modulus := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      have hrows : (i.val+1)*modulus ≤ n*modulus :=
        Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
      omega
    · rcases h with ⟨v',i,k,hk,hp,hc⟩
      rcases hp with hp | hp
      · have hv : v'=v := by
          apply Fin.ext
          simp only [lowerIndex, valueBase] at hp
          omega
        subst v'
        exact ⟨i,k,hk,Fin.ext hc⟩
      · simp only [lowerIndex, upperIndex, valueBase] at hp
        omega
    · rcases h with ⟨v',hp,_⟩
      simp only [lowerIndex, negUpperIndex, valueBase] at hp
      omega
    · rcases h with ⟨v',hp,_⟩
      simp only [lowerIndex, equalIndex, valueBase] at hp
      omega
    · rcases h with ⟨v',_,hp,_⟩
      have hout : gateCount n modulus - 1 = n+n*modulus+4*(bound n modulus+1) := by
        simp [gateCount]
      simp only [lowerIndex, outputIndex, valueBase] at hp
      rw [hout] at hp
      have hv := v.isLt
      omega
  · rintro ⟨i,k,hk,rfl⟩
    right; left
    exact ⟨v,i,k,hk,Or.inl rfl,rfl⟩

@[simp] theorem edge_upper_iff {n modulus residue : Nat}
    (v : Fin (bound n modulus + 1)) (child : Fin (gateCount n modulus)) :
    (circuit n modulus residue).edge (upperIndex n modulus v) child = true ↔
      ∃ (i : Fin n) (k : Fin modulus), k.val < weight modulus i.val ∧
        child = replicaIndex n modulus i k := by
  rw [circuit_edge_iff]
  simp only [connected]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · rcases h with ⟨i,k,_,hp,_⟩
      simp only [upperIndex, replicaIndex, valueBase] at hp
      have hrow : i.val*modulus+k.val < (i.val+1)*modulus := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      have hrows : (i.val+1)*modulus ≤ n*modulus :=
        Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
      omega
    · rcases h with ⟨v',i,k,hk,hp,hc⟩
      rcases hp with hp | hp
      · simp only [upperIndex, lowerIndex, valueBase] at hp; omega
      · have hv : v'=v := by
          apply Fin.ext
          simp only [upperIndex, valueBase] at hp
          omega
        subst v'
        exact ⟨i,k,hk,Fin.ext hc⟩
    · rcases h with ⟨v',hp,_⟩
      simp only [upperIndex, negUpperIndex, valueBase] at hp; omega
    · rcases h with ⟨v',hp,_⟩
      simp only [upperIndex, equalIndex, valueBase] at hp; omega
    · rcases h with ⟨v',_,hp,_⟩
      have hout : gateCount n modulus - 1 = n+n*modulus+4*(bound n modulus+1) := by
        simp [gateCount]
      simp only [upperIndex, outputIndex, valueBase] at hp
      rw [hout] at hp
      have hv := v.isLt
      omega
  · rintro ⟨i,k,hk,rfl⟩
    right; left
    exact ⟨v,i,k,hk,Or.inr rfl,rfl⟩

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

@[simp] theorem edge_negUpper_iff {n modulus residue : Nat}
    (v : Fin (bound n modulus + 1)) (child : Fin (gateCount n modulus)) :
    (circuit n modulus residue).edge (negUpperIndex n modulus v) child = true ↔
      child = upperIndex n modulus v := by
  rw [circuit_edge_iff]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · rcases h with ⟨i,k,_,hp,_⟩
      simp only [negUpperIndex, replicaIndex, valueBase] at hp
      have hrow : i.val*modulus+k.val < (i.val+1)*modulus := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      have hrows : (i.val+1)*modulus ≤ n*modulus :=
        Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
      omega
    · rcases h with ⟨v',i,k,_,hp,_⟩
      rcases hp with hp | hp <;>
        simp only [negUpperIndex, lowerIndex, upperIndex, valueBase] at hp <;> omega
    · rcases h with ⟨v',hp,hc⟩
      have hv : v'=v := by
        apply Fin.ext
        simp only [negUpperIndex, valueBase] at hp
        omega
      subst v'
      exact Fin.ext hc
    · rcases h with ⟨v',hp,_⟩
      simp only [negUpperIndex, equalIndex, valueBase] at hp; omega
    · rcases h with ⟨v',_,hp,_⟩
      have hout : gateCount n modulus - 1 = n+n*modulus+4*(bound n modulus+1) := by
        simp [gateCount]
      simp only [negUpperIndex, outputIndex, valueBase] at hp
      rw [hout] at hp
      have hv := v.isLt
      omega
  · rintro rfl
    right; right; left
    exact ⟨v,rfl,rfl⟩

@[simp] theorem edge_equal_iff {n modulus residue : Nat}
    (v : Fin (bound n modulus + 1)) (child : Fin (gateCount n modulus)) :
    (circuit n modulus residue).edge (equalIndex n modulus v) child = true ↔
      child = lowerIndex n modulus v ∨ child = negUpperIndex n modulus v := by
  rw [circuit_edge_iff]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · rcases h with ⟨i,k,_,hp,_⟩
      simp only [equalIndex, replicaIndex, valueBase] at hp
      have hrow : i.val*modulus+k.val < (i.val+1)*modulus := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      have hrows : (i.val+1)*modulus ≤ n*modulus :=
        Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
      omega
    · rcases h with ⟨v',i,k,_,hp,_⟩
      rcases hp with hp | hp <;>
        simp only [equalIndex, lowerIndex, upperIndex, valueBase] at hp <;> omega
    · rcases h with ⟨v',hp,_⟩
      simp only [equalIndex, negUpperIndex, valueBase] at hp; omega
    · rcases h with ⟨v',hp,hc⟩
      have hv : v'=v := by
        apply Fin.ext
        simp only [equalIndex, valueBase] at hp
        omega
      subst v'
      rcases hc with hc | hc
      · exact Or.inl (Fin.ext hc)
      · exact Or.inr (Fin.ext hc)
    · rcases h with ⟨v',_,hp,_⟩
      have hout : gateCount n modulus - 1 = n+n*modulus+4*(bound n modulus+1) := by
        simp [gateCount]
      simp only [equalIndex, outputIndex, valueBase] at hp
      rw [hout] at hp
      have hv := v.isLt
      omega
  · intro h
    right; right; right; left
    exact ⟨v,rfl, h.imp Fin.val_eq_of_eq Fin.val_eq_of_eq⟩

@[simp] theorem edge_output_iff {n modulus residue : Nat}
    (child : Fin (gateCount n modulus)) :
    (circuit n modulus residue).edge (outputIndex n modulus) child = true ↔
      ∃ v : Fin (bound n modulus + 1), v.val % modulus = residue % modulus ∧
        child = equalIndex n modulus v := by
  rw [circuit_edge_iff]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · rcases h with ⟨i,k,_,hp,_⟩
      have hout : gateCount n modulus - 1 = n+n*modulus+4*(bound n modulus+1) := by simp [gateCount]
      simp only [outputIndex, replicaIndex] at hp
      rw [hout] at hp
      have hrow : i.val*modulus+k.val < (i.val+1)*modulus := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      have hrows : (i.val+1)*modulus ≤ n*modulus :=
        Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
      omega
    · rcases h with ⟨v,i,k,_,hp,_⟩
      have hout : gateCount n modulus - 1 = n+n*modulus+4*(bound n modulus+1) := by simp [gateCount]
      rcases hp with hp | hp <;> simp only [outputIndex, lowerIndex, upperIndex, valueBase] at hp <;>
        rw [hout] at hp <;> have hv := v.isLt <;> omega
    · rcases h with ⟨v,hp,_⟩
      have hout : gateCount n modulus - 1 = n+n*modulus+4*(bound n modulus+1) := by simp [gateCount]
      simp only [outputIndex, negUpperIndex, valueBase] at hp
      rw [hout] at hp
      have hv := v.isLt
      omega
    · rcases h with ⟨v,hp,_⟩
      have hout : gateCount n modulus - 1 = n+n*modulus+4*(bound n modulus+1) := by simp [gateCount]
      simp only [outputIndex, equalIndex, valueBase] at hp
      rw [hout] at hp
      have hv := v.isLt
      omega
    · rcases h with ⟨v,hres,_,hc⟩
      exact ⟨v,hres,Fin.ext hc⟩
  · rintro ⟨v,hres,rfl⟩
    right; right; right; right
    exact ⟨v,hres,rfl,rfl⟩

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

private theorem trueFanIn_single {n : Nat} (C : IndexedCircuit n)
    (valuation : Fin C.gateCount → Bool) (gate child₀ : Fin C.gateCount)
    (h : ∀ child, C.edge gate child = true ↔ child = child₀) :
    C.trueFanIn valuation gate = if valuation child₀ then 1 else 0 := by
  classical
  unfold IndexedCircuit.trueFanIn
  rw [Finset.sum_eq_single child₀]
  · simp [h]
  · intro child _ hne
    simp [h child, hne]
  · simp

@[simp] theorem eval_input {n modulus residue : Nat} (input : Fin n → Bool)
    (i : Fin n) :
    (circuit n modulus residue).evaluation input (inputIndex n modulus i) = input i := by
  rw [(circuit n modulus residue).evaluation_eq, kind_input]

@[simp] theorem eval_replica {n modulus residue : Nat} (hm : 0 < modulus)
    (input : Fin n → Bool) (i : Fin n) (k : Fin modulus) :
    (circuit n modulus residue).evaluation input (replicaIndex n modulus i k) =
      if k.val < weight modulus i.val then input i else false := by
  by_cases hk : k.val < weight modulus i.val
  · rw [(circuit n modulus residue).evaluation_eq, kind_replica hm]
    simp only [hk, ↓reduceIte]
    have hfan : (circuit n modulus residue).trueFanIn
        (fun child => if h : child.val < (replicaIndex n modulus i k).val then
          (circuit n modulus residue).evaluation input child else false)
        (replicaIndex n modulus i k) = if input i then 1 else 0 := by
      rw [trueFanIn_single (circuit n modulus residue) _ _ (inputIndex n modulus i)]
      · have hlt : (inputIndex n modulus i).val < (replicaIndex n modulus i k).val := by
          simp only [inputIndex, replicaIndex]
          omega
        simp [hlt]
      · intro child
        rw [edge_replica_iff hm]
        simp [hk]
    rw [hfan]
    cases input i <;> simp
  · rw [(circuit n modulus residue).evaluation_eq, kind_replica hm]
    have hfan : (circuit n modulus residue).trueFanIn
        (fun child => if h : child.val < (replicaIndex n modulus i k).val then
          (circuit n modulus residue).evaluation input child else false)
        (replicaIndex n modulus i k) = 0 := by
      unfold IndexedCircuit.trueFanIn
      apply Finset.sum_eq_zero
      intro child _
      have hnc : ¬connected n modulus residue
          (replicaIndex n modulus i k).val child.val := by
        intro hc
        have ht := (circuit_edge_iff n modulus residue _ _).mpr hc
        exact hk ((edge_replica_iff hm i k child).mp ht).1
      simp [circuit, hnc]
    rw [hfan]
    simp [hk]

private theorem fin_sum_indicator_lt {m w : Nat} (hw : w ≤ m) :
    (∑ k : Fin m, if k.val < w then (1 : Nat) else 0) = w := by
  have hsum : (∑ k : Fin m, if k.val < w then (1 : Nat) else 0) =
      ∑ k ∈ Finset.range m, if k < w then (1 : Nat) else 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  rw [hsum]
  have hfilter : (Finset.range m).filter (fun k => k < w) = Finset.range w := by
    ext k
    simp
    omega
  calc
    (∑ k ∈ Finset.range m, if k < w then (1 : Nat) else 0) =
        ((Finset.range m).filter (fun k => k < w)).card := by
          simpa using (Finset.sum_boole (s := Finset.range m) (p := fun k => k < w))
    _ = w := by rw [hfilter]; simp

 theorem rectangular_replica_sum (n m : Nat) (weight : Fin n → Nat)
    (hw : ∀ i, weight i ≤ m) (x : Fin n → Bool) :
    ∑ p : Fin n × Fin m,
        (if p.2.val < weight p.1 ∧ x p.1 = true then 1 else 0) =
      ∑ i : Fin n, (if x i then weight i else 0) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x i = true
  · simp only [hx, and_true, Bool.true_eq, if_true]
    exact fin_sum_indicator_lt (hw i)
  · have hxf : x i = false := Bool.eq_false_of_not_eq_true hx
    simp [hxf]

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

private def replicaEmbedding (n modulus : Nat) :
    Fin n × Fin modulus → Fin (gateCount n modulus) :=
  fun p => replicaIndex n modulus p.1 p.2

private theorem replicaEmbedding_injective {n modulus : Nat} (hm : 0 < modulus) :
    Function.Injective (replicaEmbedding n modulus) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ h
  have hval : i.val*modulus+k.val = i'.val*modulus+k'.val := by
    have := congrArg Fin.val h
    simp only [replicaEmbedding, replicaIndex] at this
    omega
  have hd := congrArg (fun q : Nat => q / modulus) hval
  have hi : i=i' := by
    apply Fin.ext
    simpa [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt k.isLt,
      Nat.div_eq_of_lt k'.isLt] using hd
  subst i'
  have hk : k=k' := by apply Fin.ext; omega
  subst k'
  rfl

@[simp] theorem edge_lower_replica_iff {n modulus residue : Nat} (hm : 0 < modulus)
    (v : Fin (bound n modulus + 1)) (i : Fin n) (k : Fin modulus) :
    (circuit n modulus residue).edge (lowerIndex n modulus v)
        (replicaIndex n modulus i k) = true ↔ k.val < weight modulus i.val := by
  rw [edge_lower_iff]
  constructor
  · rintro ⟨i',k',hk',heq⟩
    have hp : (i',k')=(i,k) := replicaEmbedding_injective hm (by
      change replicaIndex n modulus i' k' = replicaIndex n modulus i k
      exact heq.symm)
    cases hp
    exact hk'
  · intro hk
    exact ⟨i,k,hk,rfl⟩

@[simp] theorem edge_upper_replica_iff {n modulus residue : Nat} (hm : 0 < modulus)
    (v : Fin (bound n modulus + 1)) (i : Fin n) (k : Fin modulus) :
    (circuit n modulus residue).edge (upperIndex n modulus v)
        (replicaIndex n modulus i k) = true ↔ k.val < weight modulus i.val := by
  rw [edge_upper_iff]
  constructor
  · rintro ⟨i',k',hk',heq⟩
    have hp : (i',k')=(i,k) := replicaEmbedding_injective hm (by
      change replicaIndex n modulus i' k' = replicaIndex n modulus i k
      exact heq.symm)
    cases hp
    exact hk'
  · intro hk
    exact ⟨i,k,hk,rfl⟩


private theorem sum_embedding_support_type {α : Type} [Fintype α] [DecidableEq α]
    {m : Nat} (e : α → Fin m) (hinj : Function.Injective e)
    (f : Fin m → Nat) (g : α → Nat)
    (hfg : ∀ j, f (e j) = g j)
    (hout : ∀ i, (∀ j, e j ≠ i) → f i = 0) :
    (∑ i, f i) = ∑ j, g j := by
  let s : Finset (Fin m) := Finset.univ.image e
  have hsub : s ⊆ Finset.univ := Finset.subset_univ s
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin m)), i ∉ s → f i = 0 := by
    intro i _ his
    exact hout i (by
      intro j hj
      exact his (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
  have h1 : (∑ i ∈ s, f i) = ∑ i, f i := Finset.sum_subset hsub hzero
  have h2 : (∑ i ∈ s, f i) = ∑ j, g j := by
    dsimp [s]
    have hinj' : ∀ x ∈ (Finset.univ : Finset α),
        ∀ y ∈ (Finset.univ : Finset α), e x = e y → x = y := by
      intro x _ y _ hxy
      exact hinj hxy
    rw [Finset.sum_image hinj']
    simp [hfg]
  exact h1.symm.trans h2

private theorem trueFanIn_value {n modulus residue : Nat} (hm : 0 < modulus)
    (input : Fin n → Bool) (v : Fin (bound n modulus + 1))
    (gate : Fin (gateCount n modulus))
    (hedge : ∀ child, (circuit n modulus residue).edge gate child = true ↔
      ∃ (i : Fin n) (k : Fin modulus), k.val < weight modulus i.val ∧
        child = replicaIndex n modulus i k) :
    (circuit n modulus residue).trueFanIn
        ((circuit n modulus residue).evaluation input) gate =
      RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input := by
  classical
  unfold IndexedCircuit.trueFanIn
  let e : Fin n × Fin modulus → Fin (gateCount n modulus) := replicaEmbedding n modulus
  let f : Fin (gateCount n modulus) → Nat := fun child =>
    if (circuit n modulus residue).edge gate child &&
        (circuit n modulus residue).evaluation input child then 1 else 0
  let g : Fin n × Fin modulus → Nat := fun p =>
    if p.2.val < weight modulus p.1.val ∧ input p.1 = true then 1 else 0
  rw [sum_embedding_support_type e
    (replicaEmbedding_injective hm) f g]
  · dsimp [g]
    have hrect := rectangular_replica_sum n modulus
      (fun i : Fin n => weight modulus i.val)
      (fun i => Nat.le_of_lt (Nat.mod_lt _ hm)) input
    rw [hrect]
    rfl
  · rintro ⟨i,k⟩
    dsimp [f,g,e,replicaEmbedding]
    by_cases hk : k.val < weight modulus i.val
    · have he : (circuit n modulus residue).edge gate
          (replicaIndex n modulus i k) = true :=
        (hedge _).mpr ⟨i,k,hk,rfl⟩
      have hc : connected n modulus residue gate.val
          (replicaIndex n modulus i k).val :=
        (circuit_edge_iff n modulus residue _ _).mp he
      cases hi : input i <;> simp [hc, eval_replica hm, hk, hi]
    · have hnc : ¬connected n modulus residue gate.val
          (replicaIndex n modulus i k).val := by
        intro hc
        have ht := (circuit_edge_iff n modulus residue _ _).mpr hc
        rcases (hedge _).mp ht with ⟨i',k',hk',heq⟩
        have hp : (i',k')=(i,k) := replicaEmbedding_injective hm (by
          change replicaIndex n modulus i' k' = replicaIndex n modulus i k
          exact heq.symm)
        cases hp
        exact hk hk'
      simp [hnc, hk]
  · intro child hout
    dsimp [f]
    have hnone : ¬ ∃ (i : Fin n) (k : Fin modulus),
        k.val < weight modulus i.val ∧ child = replicaIndex n modulus i k := by
      rintro ⟨i,k,_,hc⟩
      exact hout (i,k) (by simpa [e, replicaEmbedding] using hc.symm)
    have hnc : ¬connected n modulus residue gate.val child.val := by
      intro hc
      have ht := (circuit_edge_iff n modulus residue gate child).mpr hc
      exact hnone ((hedge child).mp ht)
    simp [hnc]


@[simp] theorem trueFanIn_lower {n modulus residue : Nat} (hm : 0 < modulus)
    (input : Fin n → Bool) (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).trueFanIn
        ((circuit n modulus residue).evaluation input) (lowerIndex n modulus v) =
      RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input :=
  trueFanIn_value hm input v _ (edge_lower_iff v)

@[simp] theorem trueFanIn_upper {n modulus residue : Nat} (hm : 0 < modulus)
    (input : Fin n → Bool) (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).trueFanIn
        ((circuit n modulus residue).evaluation input) (upperIndex n modulus v) =
      RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input :=
  trueFanIn_value hm input v _ (edge_upper_iff v)

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

@[simp] theorem eval_lower {n modulus residue : Nat} (hm : 0 < modulus)
    (input : Fin n → Bool) (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).evaluation input (lowerIndex n modulus v) =
      decide (v.val ≤ RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input) := by
  rw [(circuit n modulus residue).evaluation_eq, kind_lower,
    (circuit n modulus residue).trueFanIn_evaluation_eq]
  rw [trueFanIn_lower hm]

@[simp] theorem eval_upper {n modulus residue : Nat} (hm : 0 < modulus)
    (input : Fin n → Bool) (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).evaluation input (upperIndex n modulus v) =
      decide (v.val + 1 ≤ RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input) := by
  rw [(circuit n modulus residue).evaluation_eq, kind_upper,
    (circuit n modulus residue).trueFanIn_evaluation_eq]
  rw [trueFanIn_upper hm]

@[simp] theorem eval_negUpper {n modulus residue : Nat} (hm : 0 < modulus)
    (input : Fin n → Bool) (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).evaluation input (negUpperIndex n modulus v) =
      !decide (v.val + 1 ≤ RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input) := by
  rw [(circuit n modulus residue).evaluation_eq, kind_negUpper,
    (circuit n modulus residue).trueFanIn_evaluation_eq]
  rw [trueFanIn_single (circuit n modulus residue) _ _ (upperIndex n modulus v)]
  · rw [eval_upper hm]
    cases decide (v.val + 1 ≤ RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input) <;> simp
  · exact edge_negUpper_iff v

private theorem trueFanIn_two {n : Nat} (C : IndexedCircuit n)
    (valuation : Fin C.gateCount → Bool) (gate left right : Fin C.gateCount)
    (hne : left ≠ right)
    (h : ∀ child, C.edge gate child = true ↔ child = left ∨ child = right) :
    C.trueFanIn valuation gate =
      (if valuation left then 1 else 0) + (if valuation right then 1 else 0) := by
  classical
  unfold IndexedCircuit.trueFanIn
  simpa [Bool.and_eq_true, h] using
    (RV.Extensions.UniformTC0.Routes.sum_two_points left right hne valuation)

@[simp] theorem eval_equal_true_iff {n modulus residue : Nat} (hm : 0 < modulus)
    (input : Fin n → Bool) (v : Fin (bound n modulus + 1)) :
    (circuit n modulus residue).evaluation input (equalIndex n modulus v) = true ↔
      RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input = v.val := by
  rw [(circuit n modulus residue).evaluation_eq, kind_equal,
    (circuit n modulus residue).trueFanIn_evaluation_eq]
  have hne : lowerIndex n modulus v ≠ negUpperIndex n modulus v := by
    intro h
    have := congrArg Fin.val h
    simp only [lowerIndex, negUpperIndex] at this
    omega
  rw [trueFanIn_two (circuit n modulus residue) _ _
    (lowerIndex n modulus v) (negUpperIndex n modulus v) hne (edge_equal_iff v)]
  rw [eval_lower hm, eval_negUpper hm]
  simp only [decide_eq_true_eq]
  by_cases hlo : v.val ≤ RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input <;>
    by_cases hhi : v.val + 1 ≤ RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input <;>
    simp [hlo, hhi] <;> omega

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

private theorem trueFanIn_pos_iff {n : Nat} (C : IndexedCircuit n)
    (valuation : Fin C.gateCount → Bool) (gate : Fin C.gateCount) :
    0 < C.trueFanIn valuation gate ↔
      ∃ child, C.edge gate child = true ∧ valuation child = true := by
  classical
  unfold IndexedCircuit.trueFanIn
  rw [Finset.sum_pos_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x,hx⟩
    by_cases he : C.edge gate x = true <;>
      by_cases hv : valuation x = true <;> simp [he,hv] at hx
    exact ⟨x,he,hv⟩
  · rintro ⟨x,he,hv⟩
    exact ⟨x, by simp [he,hv]⟩

@[simp] theorem eval_output_true_iff {n modulus residue : Nat} (hm : 0 < modulus)
    (input : Fin n → Bool) :
    (circuit n modulus residue).evaluation input (outputIndex n modulus) = true ↔
      RV.Extensions.UniformTC0.LIA.binaryValue input % modulus = residue % modulus := by
  rw [(circuit n modulus residue).evaluation_eq, kind_output,
    (circuit n modulus residue).trueFanIn_evaluation_eq]
  simp only [decide_eq_true_eq]
  rw [show (1 ≤ (circuit n modulus residue).trueFanIn
      ((circuit n modulus residue).evaluation input) (outputIndex n modulus)) ↔
      0 < (circuit n modulus residue).trueFanIn
      ((circuit n modulus residue).evaluation input) (outputIndex n modulus) by omega]
  rw [trueFanIn_pos_iff]
  have hExists :
      (∃ child,
          (circuit n modulus residue).edge (outputIndex n modulus) child = true ∧
          (circuit n modulus residue).evaluation input child = true) ↔
        ∃ v : Fin (bound n modulus + 1),
          v.val % modulus = residue % modulus ∧
          RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input = v.val := by
    constructor
    · rintro ⟨child, hedge, heval⟩
      rcases (edge_output_iff child).mp hedge with ⟨v,hres,rfl⟩
      exact ⟨v,hres,(eval_equal_true_iff hm input v).mp heval⟩
    · rintro ⟨v,hres,heq⟩
      refine ⟨equalIndex n modulus v, (edge_output_iff _).mpr ⟨v,hres,rfl⟩, ?_⟩
      exact (eval_equal_true_iff hm input v).mpr heq
  rw [hExists]
  have hS : RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input ≤
      bound n modulus :=
    (RV.Extensions.UniformTC0.LIA.reducedBinaryValue_le_weightSum input).trans
      (by simpa [bound] using
        (RV.Extensions.UniformTC0.LIA.congruenceWeight_sum_le (n := n) hm))
  constructor
  · rintro ⟨v,hres,heq⟩
    rw [← heq] at hres
    rw [RV.Extensions.UniformTC0.LIA.reducedBinaryValue_mod] at hres
    exact hres
  · intro hres
    have hr : RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input % modulus =
        residue % modulus := by
      rw [RV.Extensions.UniformTC0.LIA.reducedBinaryValue_mod]
      exact hres
    exact ⟨⟨RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input, by omega⟩,
      hr, rfl⟩

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

private theorem connected_parent_ge {n modulus residue parent child : Nat}
    (h : connected n modulus residue parent child) : n ≤ parent := by
  rcases h with h | h | h | h | h
  · rcases h with ⟨i,k,_,rfl,_⟩
    simp only [replicaIndex]
    omega
  · rcases h with ⟨v,i,k,_,hp,_⟩
    rcases hp with rfl | rfl <;> simp only [lowerIndex, upperIndex, valueBase] <;> omega
  · rcases h with ⟨v,rfl,_⟩
    simp only [negUpperIndex, valueBase]
    omega
  · rcases h with ⟨v,rfl,_⟩
    simp only [equalIndex, valueBase]
    omega
  · rcases h with ⟨v,_,rfl,_⟩
    have hout : gateCount n modulus - 1 = n+n*modulus+4*(bound n modulus+1) := by
      simp [gateCount]
    simp only [outputIndex]
    rw [hout]
    omega

private theorem input_kind_address_lt {n modulus residue : Nat}
    (gate : Fin (gateCount n modulus)) (index : Fin n)
    (hk : (circuit n modulus residue).kind gate = .input index) : gate.val < n := by
  change kind n modulus gate = .input index at hk
  by_cases hi : gate.val < n
  · exact hi
  · by_cases hr : gate.val < n+n*modulus
    · simp [kind,hi,hr] at hk
    · by_cases ho : gate.val = gateCount n modulus-1
      · have hnot : ¬ gateCount n modulus - 1 < n := by
          rw [← ho]
          exact hi
        simp [kind,hi,hr,ho,hnot] at hk
      · let q := gate.val-(n+n*modulus)
        have hz : q % 4 < 4 := Nat.mod_lt _ (by omega)
        generalize heq : q % 4 = z at hz hk
        interval_cases z <;> simp [kind,hi,hr,ho,q,heq] at hk

private theorem no_const_kind {n modulus residue : Nat}
    (gate : Fin (gateCount n modulus)) (value : Bool) :
    (circuit n modulus residue).kind gate ≠ .const value := by
  intro hk
  change kind n modulus gate = .const value at hk
  by_cases hi : gate.val < n
  · simp [kind,hi] at hk
  · by_cases hr : gate.val < n+n*modulus
    · simp [kind,hi,hr] at hk
    · by_cases ho : gate.val = gateCount n modulus-1
      · have hnot : ¬ gateCount n modulus - 1 < n := by
          rw [← ho]
          exact hi
        simp [kind,hi,hr,ho,hnot] at hk
      · let q := gate.val-(n+n*modulus)
        have hz : q % 4 < 4 := Nat.mod_lt _ (by omega)
        generalize heq : q % 4 = z at hz hk
        interval_cases z <;> simp [kind,hi,hr,ho,q,heq] at hk

private theorem threshold_cutoff_le {n modulus residue : Nat}
    (gate : Fin (gateCount n modulus)) (cutoff : Nat)
    (hk : (circuit n modulus residue).kind gate = .threshold cutoff) :
    cutoff ≤ gateCount n modulus + 1 := by
  change kind n modulus gate = .threshold cutoff at hk
  by_cases hi : gate.val < n
  · simp [kind,hi] at hk
  · by_cases hr : gate.val < n+n*modulus
    · simp [kind,hi,hr] at hk
      subst cutoff
      simp [gateCount]
    · by_cases ho : gate.val = gateCount n modulus-1
      · have hnot : ¬ gateCount n modulus - 1 < n := by
          rw [← ho]
          exact hi
        simp [kind,hi,hr,ho,hnot] at hk
        omega
      · let q := gate.val-(n+n*modulus)
        have hz : q % 4 < 4 := Nat.mod_lt _ (by omega)
        have hd := Nat.div_le_self q 4
        have hg := gate.isLt
        generalize heq : q % 4 = z at hz hk
        interval_cases z <;> simp [kind,hi,hr,ho,q,heq] at hk
        all_goals simp only [gateCount] at hg ⊢ <;> omega

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

private theorem neg_kind_eq {n modulus residue : Nat}
    (gate : Fin (gateCount n modulus))
    (hk : (circuit n modulus residue).kind gate = .neg) :
    ∃ v : Fin (bound n modulus + 1), gate = negUpperIndex n modulus v := by
  change kind n modulus gate = .neg at hk
  by_cases hi : gate.val < n
  · simp [kind, hi] at hk
  by_cases hr : gate.val < n + n * modulus
  · simp [kind, hi, hr] at hk
  by_cases ho : gate.val = gateCount n modulus - 1
  · have hnot : ¬ gateCount n modulus - 1 < n := by
      rw [← ho]
      exact hi
    simp [kind, hi, hr, ho, hnot] at hk
  let q := gate.val - (n + n * modulus)
  have hq_lt : q < 4 * (bound n modulus + 1) := by
    have hg := gate.isLt
    simp only [gateCount] at hg
    have hne : gate.val ≠ n + n * modulus + 4 * (bound n modulus + 1) := by
      intro heq
      apply ho
      simp only [gateCount]
      omega
    dsimp [q]
    omega
  have hqdiv : q / 4 < bound n modulus + 1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    simpa [Nat.mul_comm] using hq_lt
  have hmod : q % 4 = 2 := by
    have hz : q % 4 < 4 := Nat.mod_lt _ (by omega)
    generalize heq : q % 4 = z at hz hk
    interval_cases z <;> simp [kind, hi, hr, ho, q, heq] at hk ⊢
  let v : Fin (bound n modulus + 1) := ⟨q / 4, hqdiv⟩
  refine ⟨v, Fin.ext ?_⟩
  simp only [negUpperIndex, valueBase, v]
  have hbase : n + n * modulus ≤ gate.val := by omega
  have hdecomp := Nat.mod_add_div q 4
  dsimp [q] at hdecomp
  omega

/-- The indexed fixed-modulus congruence DAG has the required gate shapes. -/
@[simp] theorem circuit_wellFormed (n modulus residue : Nat) :
    (circuit n modulus residue).WellFormed := by
  classical
  constructor
  · intro gate index hk child
    apply Bool.eq_false_iff.mpr
    intro hedge
    have hconn := (circuit_edge_iff n modulus residue gate child).mp hedge
    have hlt := input_kind_address_lt gate index hk
    have hge := connected_parent_ge hconn
    omega
  constructor
  · intro gate value hk child
    exact False.elim (no_const_kind gate value hk)
  constructor
  · intro gate hk
    obtain ⟨v, rfl⟩ := neg_kind_eq gate hk
    refine ⟨upperIndex n modulus v, (edge_negUpper_iff v _).2 rfl, ?_⟩
    intro child hedge
    exact (edge_negUpper_iff v child).1 hedge
  · exact threshold_cutoff_le

end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence
