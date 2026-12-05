module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceFamily
public import Extensions.UniformTC0.Routes.Composition.Depth

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

noncomputable section

/-- Logical layer of an address in the fixed-modulus congruence DAG. -/
def level (n modulus gate : Nat) : Nat :=
  if gate < n then 0
  else if gate < n + n * modulus then 1
  else if gate = gateCount n modulus - 1 then 5
  else match (gate - (n + n * modulus)) % 4 with
    | 0 | 1 => 2
    | 2 => 3
    | _ => 4

@[simp] theorem level_input (n modulus : Nat) (i : Fin n) :
    level n modulus (inputIndex n modulus i).val = 0 := by
  simp [level, inputIndex]

@[simp] theorem level_replica (n modulus : Nat) (i : Fin n) (k : Fin modulus) :
    level n modulus (replicaIndex n modulus i k).val = 1 := by
  have hrow : i.val * modulus + k.val < (i.val + 1) * modulus := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_left k.isLt _
  have hrows : (i.val + 1) * modulus ≤ n * modulus :=
    Nat.mul_le_mul_right modulus (Nat.succ_le_iff.mpr i.isLt)
  have h0 : ¬ n + i.val * modulus + k.val < n := by omega
  have h1 : n + i.val * modulus + k.val < n + n * modulus := by omega
  simp [level, replicaIndex, h0, h1]

private theorem value_not_output {n modulus : Nat}
    (v : Fin (bound n modulus + 1)) (offset : Nat) (hoff : offset < 4) :
    valueBase n modulus v.val + offset ≠ gateCount n modulus - 1 := by
  simp only [valueBase, gateCount]
  have := v.isLt
  omega

@[simp] theorem level_lower (n modulus : Nat) (v : Fin (bound n modulus + 1)) :
    level n modulus (lowerIndex n modulus v).val = 2 := by
  have hno : valueBase n modulus v.val ≠ gateCount n modulus - 1 := by
    simpa using value_not_output v 0 (by omega)
  have h0 : ¬ valueBase n modulus v.val < n := by unfold valueBase; omega
  have h1 : ¬ valueBase n modulus v.val < n + n * modulus := by unfold valueBase; omega
  have hsub : valueBase n modulus v.val - (n+n*modulus) = 4*v.val := by
    simp [valueBase]
  simp [level, lowerIndex, h0, h1, hno, hsub]

@[simp] theorem level_upper (n modulus : Nat) (v : Fin (bound n modulus + 1)) :
    level n modulus (upperIndex n modulus v).val = 2 := by
  have hno := value_not_output v 1 (by omega)
  have h0 : ¬ valueBase n modulus v.val + 1 < n := by unfold valueBase; omega
  have h1 : ¬ valueBase n modulus v.val + 1 < n + n * modulus := by unfold valueBase; omega
  have hsub : valueBase n modulus v.val + 1 - (n + n * modulus) = 4*v.val+1 := by
    simp only [valueBase]
    omega
  simp [level, upperIndex, h0, h1, hno, hsub]

@[simp] theorem level_negUpper (n modulus : Nat) (v : Fin (bound n modulus + 1)) :
    level n modulus (negUpperIndex n modulus v).val = 3 := by
  have hno := value_not_output v 2 (by omega)
  have h0 : ¬ valueBase n modulus v.val + 2 < n := by unfold valueBase; omega
  have h1 : ¬ valueBase n modulus v.val + 2 < n + n * modulus := by unfold valueBase; omega
  have hsub : valueBase n modulus v.val + 2 - (n + n * modulus) = 4*v.val+2 := by
    simp only [valueBase]
    omega
  simp [level, negUpperIndex, h0, h1, hno, hsub]

@[simp] theorem level_equal (n modulus : Nat) (v : Fin (bound n modulus + 1)) :
    level n modulus (equalIndex n modulus v).val = 4 := by
  have hno := value_not_output v 3 (by omega)
  have h0 : ¬ valueBase n modulus v.val + 3 < n := by unfold valueBase; omega
  have h1 : ¬ valueBase n modulus v.val + 3 < n + n * modulus := by unfold valueBase; omega
  have hsub : valueBase n modulus v.val + 3 - (n + n * modulus) = 4*v.val+3 := by
    simp only [valueBase]
    omega
  simp [level, equalIndex, h0, h1, hno, hsub]

@[simp] theorem level_output (n modulus : Nat) :
    level n modulus (outputIndex n modulus).val = 5 := by
  have hout : gateCount n modulus - 1 =
      n + n * modulus + 4 * (bound n modulus + 1) := by simp [gateCount]
  have h0 : ¬ gateCount n modulus - 1 < n := by rw [hout]; omega
  have h1 : ¬ gateCount n modulus - 1 < n + n*modulus := by rw [hout]; omega
  simp [level, outputIndex, h0, h1]

/-- Every wire strictly descends through the five logical layers. -/
theorem connected_level_lt {n modulus residue parent child : Nat}
    (h : connected n modulus residue parent child) :
    level n modulus child < level n modulus parent := by
  rcases h with h | h | h | h | h
  · rcases h with ⟨i,k,_,rfl,rfl⟩
    simp
  · rcases h with ⟨v,i,k,_,hp,rfl⟩
    rcases hp with rfl | rfl <;> simp
  · rcases h with ⟨v,rfl,rfl⟩
    simp
  · rcases h with ⟨v,rfl,hc⟩
    rcases hc with rfl | rfl <;> simp
  · rcases h with ⟨v,_,rfl,rfl⟩
    simp

private theorem level_le_five (n modulus gate : Nat) : level n modulus gate ≤ 5 := by
  by_cases h0 : gate < n
  · simp [level, h0]
  by_cases h1 : gate < n + n * modulus
  · simp [level, h0, h1]
  by_cases h2 : gate = gateCount n modulus - 1
  · rw [level, if_neg h0, if_neg h1, if_pos h2]
  generalize heq : (gate - (n + n * modulus)) % 4 = z
  rcases z with _ | _ | _ | z <;> simp [level, h0, h1, h2, heq]

private theorem edgePath_length_le_level {n modulus residue length : Nat}
    {parent child : Fin (gateCount n modulus)}
    (path : (circuit n modulus residue).EdgePath length parent child) :
    length ≤ level n modulus parent.val := by
  induction length generalizing parent child with
  | zero => omega
  | succ length ih =>
      obtain ⟨middle, hedge, rest⟩ :=
        RV.Extensions.UniformTC0.Routes.Composition.edgePath_succ_inv _ path
      have hconn := (circuit_edge_iff n modulus residue parent middle).mp hedge
      have hlt := connected_level_lt hconn
      have hrest := ih rest
      omega

/-- The concrete congruence circuit has depth at most five. -/
@[simp] theorem circuit_depthAtMost (n modulus residue : Nat) :
    (circuit n modulus residue).DepthAtMost 5 := by
  intro parent child path
  have hlength := edgePath_length_le_level path
  have hlevel := level_le_five n modulus parent.val
  omega

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedCongruence
