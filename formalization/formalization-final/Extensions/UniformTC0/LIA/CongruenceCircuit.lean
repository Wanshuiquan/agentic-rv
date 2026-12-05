module

public import Extensions.Structured.Arithmetic.SmallRange

@[expose] public section

/-!
# Fixed-modulus congruence circuits

For a fixed positive modulus, replace the binary weight `2^i` by its residue
modulo the modulus.  The resulting natural weighted sum is only linear in the
input length.  A bounded truth table, implemented by ordinary unweighted
threshold gates, can therefore test its residue at constant depth and
quadratic size.
-/

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic

noncomputable section

/-- The natural number represented by little-endian input bits. -/
def binaryValue {n : Nat} (x : Fin n → Bool) : Nat :=
  ∑ i, if x i then 2 ^ (i : Nat) else 0

/-- Changing only the proof-level presentation of a bit width does not change
its represented value. -/
theorem binaryValue_cast {n k : Nat} (h : n = k) (x : Fin n → Bool) :
    binaryValue (fun i : Fin k => x (Fin.cast h.symm i)) = binaryValue x := by
  subst k
  rfl

/-- The binary positional weight reduced modulo `m`. -/
def congruenceWeight {n : Nat} (m : Nat) (i : Fin n) : Nat :=
  2 ^ (i : Nat) % m

/-- The small weighted sum obtained by reducing every positional weight. -/
def reducedBinaryValue {n : Nat} (m : Nat) (x : Fin n → Bool) : Nat :=
  weightedSum (congruenceWeight m) x

/-- Reducing positional weights before summing preserves the residue. -/
theorem reducedBinaryValue_mod {n m : Nat} (x : Fin n → Bool) :
    reducedBinaryValue m x % m = binaryValue x % m := by
  classical
  simp only [reducedBinaryValue, weightedSum, congruenceWeight, binaryValue]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        Nat.add_mod, Nat.add_mod, ih]
      cases x i <;> simp

/-- The reduced sum never exceeds the sum of all reduced weights. -/
theorem reducedBinaryValue_le_weightSum {n m : Nat} (x : Fin n → Bool) :
    reducedBinaryValue m x ≤ ∑ i : Fin n, congruenceWeight m i := by
  unfold reducedBinaryValue weightedSum
  apply Finset.sum_le_sum
  intro i _
  cases x i <;> simp

/-- With a positive fixed modulus, the reduced sum has a linear bound. -/
theorem congruenceWeight_sum_le {n m : Nat} (hm : 0 < m) :
    (∑ i : Fin n, congruenceWeight m i) ≤ n * (m - 1) := by
  calc
    (∑ i : Fin n, congruenceWeight m i) ≤ ∑ _i : Fin n, (m - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hlt : congruenceWeight m i < m := Nat.mod_lt _ hm
      omega
    _ = n * (m - 1) := by simp

/-- Test `binaryValue x ≡ residue (mod modulus)`.

The truth-table range is the sum of the reduced positional weights, hence it
is linear in the bit length when `modulus` is fixed. -/
def congruenceCircuit (n modulus residue : Nat) : ThresholdCircuit n :=
  let weight : Fin n → Nat := congruenceWeight modulus
  truthTable1 weight (∑ i, weight i)
    (fun value => decide (value % modulus = residue % modulus))

@[simp] theorem eval_congruenceCircuit {n modulus residue : Nat}
    (x : Fin n → Bool) :
    (congruenceCircuit n modulus residue).eval x = true ↔
      binaryValue x % modulus = residue % modulus := by
  rw [congruenceCircuit, eval_truthTable1]
  · rw [decide_eq_true_eq]
    change reducedBinaryValue modulus x % modulus = residue % modulus ↔ _
    rw [reducedBinaryValue_mod]
  · exact reducedBinaryValue_le_weightSum x

/-- A direct size bound before using positivity of the modulus. -/
theorem size_congruenceCircuit_le_raw (n modulus residue : Nat) :
    (congruenceCircuit n modulus residue).size ≤
      1 + ((∑ i : Fin n, congruenceWeight modulus i) + 1) *
        (4 + 2 * ∑ i : Fin n, congruenceWeight modulus i) := by
  simpa [congruenceCircuit] using
    (size_truthTable1_le (congruenceWeight (n := n) modulus)
      (∑ i : Fin n, congruenceWeight modulus i)
      (fun value => decide (value % modulus = residue % modulus)))

/-- For fixed positive `modulus`, the circuit family has an explicit
quadratic size bound in the input length. -/
theorem size_congruenceCircuit_le (n modulus residue : Nat)
    (hm : 0 < modulus) :
    (congruenceCircuit n modulus residue).size ≤
      1 + (n * (modulus - 1) + 1) *
        (4 + 2 * (n * (modulus - 1))) := by
  refine (size_congruenceCircuit_le_raw n modulus residue).trans ?_
  have hsum := congruenceWeight_sum_le (n := n) hm
  gcongr

/-- The factored estimate above is bounded by one fixed quadratic
polynomial.  Its coefficient depends only on the fixed modulus. -/
theorem size_congruenceCircuit_poly (n modulus residue : Nat)
    (hm : 0 < modulus) :
    (congruenceCircuit n modulus residue).size ≤
      (1 + modulus * (4 + 2 * modulus)) * (n + 1) ^ 2 := by
  have hbase := size_congruenceCircuit_le n modulus residue hm
  have hm1 : 1 ≤ modulus := hm
  have ha : n * (modulus - 1) + 1 ≤ (n + 1) * modulus := by
    have hmul : n * (modulus - 1) ≤ n * modulus :=
      Nat.mul_le_mul_left n (Nat.sub_le modulus 1)
    calc
      n * (modulus - 1) + 1 ≤ n * modulus + 1 := Nat.add_le_add_right hmul 1
      _ ≤ n * modulus + modulus := Nat.add_le_add_left hm1 (n * modulus)
      _ = (n + 1) * modulus := by ring
  have hb : 4 + 2 * (n * (modulus - 1)) ≤
      (n + 1) * (4 + 2 * modulus) := by
    have hmul : n * (modulus - 1) ≤ n * modulus :=
      Nat.mul_le_mul_left n (Nat.sub_le modulus 1)
    calc
      4 + 2 * (n * (modulus - 1)) ≤ 4 + 2 * (n * modulus) := by gcongr
      _ ≤ 4 + 2 * (n * modulus) + (4 * n + 2 * modulus) := by omega
      _ = (n + 1) * (4 + 2 * modulus) := by ring
  calc
    (congruenceCircuit n modulus residue).size ≤
        1 + (n * (modulus - 1) + 1) *
          (4 + 2 * (n * (modulus - 1))) := hbase
    _ ≤ 1 + ((n + 1) * modulus) * ((n + 1) * (4 + 2 * modulus)) := by
      gcongr
    _ = 1 + (modulus * (4 + 2 * modulus)) * (n + 1) ^ 2 := by ring
    _ ≤ (1 + modulus * (4 + 2 * modulus)) * (n + 1) ^ 2 := by
      rw [Nat.add_mul]
      have hpos : 0 < (n + 1) ^ 2 := pow_pos (by omega) 2
      omega

/-- The congruence circuit has constant depth, independently of bit length. -/
theorem depth_congruenceCircuit_le (n modulus residue : Nat) :
    (congruenceCircuit n modulus residue).depth ≤ 4 := by
  simpa [congruenceCircuit] using
    (depth_truthTable1_le (congruenceWeight (n := n) modulus)
      (∑ i : Fin n, congruenceWeight modulus i)
      (fun value => decide (value % modulus = residue % modulus)))

/-- The language of little-endian bit strings having one fixed residue. -/
def BinaryCongruenceLanguage (modulus residue : Nat) (bits : List Bool) : Prop :=
  binaryValue (fun i : Fin bits.length => bits.get i) % modulus =
    residue % modulus

/-- Fixed positive-modulus congruence testing is in nonuniform `TC⁰`, with
ordinary unweighted threshold gates. -/
theorem binaryCongruence_inNonuniformTC0 (modulus residue : Nat)
    (hm : 0 < modulus) :
    InNonuniformTC0 (BinaryCongruenceLanguage modulus residue) := by
  let c := 1 + modulus * (4 + 2 * modulus)
  refine ⟨4, 2, c, by simp [c], fun n => ?_⟩
  refine ⟨congruenceCircuit n modulus residue,
    depth_congruenceCircuit_le n modulus residue, ?_, ?_⟩
  · exact size_congruenceCircuit_poly n modulus residue hm
  · intro x
    rw [eval_congruenceCircuit]
    unfold BinaryCongruenceLanguage
    have hlen : n = (List.ofFn x).length := by simp
    have hvalue :
        binaryValue (fun i : Fin (List.ofFn x).length => (List.ofFn x).get i) =
          binaryValue x := by
      simpa only [List.get_ofFn] using binaryValue_cast hlen x
    rw [hvalue]

end

end RV.Extensions.UniformTC0.LIA
