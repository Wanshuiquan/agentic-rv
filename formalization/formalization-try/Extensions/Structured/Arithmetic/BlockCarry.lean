module

public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Elementary block carries for iterated binary addition

Each block sum is small enough to be tested by polynomial-size replicated-input
threshold gates. Only a Boolean generate/propagate carry remains between
blocks; its closed form has two unbounded Boolean layers.
-/

namespace RV.Extensions.Structured.Arithmetic

/-- Ordinary carry into block `j`. -/
def blockCarry (B : Nat) (S : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => (S j + blockCarry B S j) / B

/-- Output digit in base `B`. -/
def blockDigit (B : Nat) (S : Nat → Nat) (j : Nat) : Nat :=
  (S j + blockCarry B S j) % B

/-- Boolean carry recurrence, with the first extra carry fixed to zero. -/
def ripple (g p : Nat → Bool) : Nat → Bool
  | 0 => false
  | j+1 => g (j+1) || (p (j+1) && ripple g p j)

/-- Explicit OR of generate followed by an interval of propagates. -/
theorem ripple_true_iff (g p : Nat → Bool) (j : Nat) :
    ripple g p j = true ↔
      ∃ i, 0 < i ∧ i ≤ j ∧ g i = true ∧
        ∀ h, i < h → h ≤ j → p h = true := by
  induction j with
  | zero => simp [ripple]
  | succ j ih =>
      simp only [ripple, Bool.or_eq_true, Bool.and_eq_true, ih]
      constructor
      · rintro (hg | ⟨hp, i, hi0, hij, hgi, hprop⟩)
        · exact ⟨j+1, by omega, le_rfl, hg, by intros; omega⟩
        · refine ⟨i, hi0, by omega, hgi, ?_⟩
          intro h hih hhj
          by_cases hh : h ≤ j
          · exact hprop h hih hh
          · have heq : h = j+1 := by omega
            simpa [heq] using hp
      · rintro ⟨i, hi0, hij, hgi, hprop⟩
        by_cases heq : i = j+1
        · left
          simpa [heq] using hgi
        · right
          refine ⟨hprop (j+1) (by omega) (by omega), i, hi0, by omega, hgi, ?_⟩
          intro h hih hhj
          exact hprop h hih (by omega)

/-- Generate is an arithmetic predicate on two neighboring small block sums. -/
def blockGenerate (B : Nat) (S : Nat → Nat) (j : Nat) : Bool :=
  decide (B ≤ S j % B + S (j-1) / B)

/-- Equality with `B-1` is the unique case that propagates a Boolean carry. -/
def blockPropagate (B : Nat) (S : Nat → Nat) (j : Nat) : Bool :=
  decide (S j % B + S (j-1) / B = B-1)

/-- The only carry across a block boundary is a single generate/propagate bit. -/
theorem div_add_bool (B r q : Nat) (hr : r < B) (hq : q < B) (e : Bool) :
    (r+q+(if e then 1 else 0))/B =
      (if (decide (B ≤ r+q) || (decide (r+q = B-1) && e)) then 1 else 0) := by
  have div0 {n : Nat} (h : n < B) : n/B = 0 := Nat.div_eq_of_lt h
  have div1 {n : Nat} (h₁ : B ≤ n) (h₂ : n < 2*B) : n/B = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  cases e
  · by_cases h : B ≤ r+q
    · have hquot : (r+q)/B = 1 := div1 h (by omega)
      simp [h,hquot]
    · have hquot : (r+q)/B = 0 := div0 (by omega)
      simp [h,hquot]
  · by_cases h : B ≤ r+q
    · have hquot : (r+q+1)/B = 1 := div1 (by omega) (by omega)
      simp [h,hquot]
    · by_cases heq : r+q = B-1
      · have hquot : (r+q+1)/B = 1 := div1 (by omega) (by omega)
        have hb : B-1+1 = B := by omega
        simp [h,heq,hb,Nat.div_self (by omega : 0 < B)]
      · have hquot : (r+q+1)/B = 0 := div0 (by omega)
        simp [h,heq,hquot]

/-- Separate the quotient already generated inside the current block. -/
theorem div_add_remainder (B a c : Nat) (hB : 0 < B) :
    (a+c)/B = a/B + (a%B+c)/B := by
  have ha := Nat.mod_add_div a B
  calc
    (a+c)/B = ((a%B+c)+B*(a/B))/B := by
      apply congrArg (fun x : Nat => x/B)
      omega
    _ = (a%B+c)/B + a/B := Nat.add_mul_div_left _ _ hB
    _ = _ := by omega

/-- Ordinary carries equal a local quotient plus the closed Boolean ripple. -/
theorem blockCarry_eq_quotient_ripple (B : Nat) (S : Nat → Nat)
    (hB : 0 < B) (hS : ∀ j, S j < B*B) (j : Nat) :
    blockCarry B S (j+1) = S j/B +
      (if ripple (blockGenerate B S) (blockPropagate B S) j then 1 else 0) := by
  induction j with
  | zero => simp [blockCarry,ripple]
  | succ j ih =>
      rw [blockCarry,ih,div_add_remainder B (S (j+1)) _ hB]
      have hq : S j/B < B := (Nat.div_lt_iff_lt_mul hB).mpr (hS j)
      have hlocal := div_add_bool B (S (j+1)%B) (S j/B)
        (Nat.mod_lt _ hB) hq (ripple (blockGenerate B S) (blockPropagate B S) j)
      simpa only [ripple,blockGenerate,blockPropagate,Nat.add_sub_cancel,Nat.add_assoc]
        using congrArg (fun x => S (j+1)/B+x) hlocal

/-- Finite local output function, suitable for a small truth-table circuit. -/
def blockOutput (B s prev : Nat) (e : Bool) : Nat :=
  (s%B+prev/B+(if e then 1 else 0))%B

theorem blockDigit_zero (B : Nat) (S : Nat → Nat) :
    blockDigit B S 0 = S 0%B := by simp [blockDigit,blockCarry]

theorem blockDigit_succ (B : Nat) (S : Nat → Nat)
    (hB : 0 < B) (hS : ∀ j, S j < B*B) (j : Nat) :
    blockDigit B S (j+1) = blockOutput B (S (j+1)) (S j)
      (ripple (blockGenerate B S) (blockPropagate B S) j) := by
  rw [blockDigit,blockCarry_eq_quotient_ripple B S hB hS j]
  simp [blockOutput,Nat.add_mod,Nat.add_assoc]

theorem blockDigit_succ_testBit (B : Nat) (S : Nat → Nat)
    (hB : 0 < B) (hS : ∀ j, S j < B*B) (j k : Nat) :
    (blockDigit B S (j+1)).testBit k =
      (blockOutput B (S (j+1)) (S j)
        (ripple (blockGenerate B S) (blockPropagate B S) j)).testBit k := by
  rw [blockDigit_succ B S hB hS j]

/-- Base at least the row count makes every block sum smaller than its square. -/
theorem column_lt_square (B m : Nat) (S : Nat → Nat) (hB : 0 < B)
    (hmB : m ≤ B) (hS : ∀ j, S j ≤ m*(B-1)) (j : Nat) : S j < B*B := by
  have hm := Nat.mul_le_mul_right (B-1) hmB
  have hb : B-1+1 = B := by omega
  have hs := hS j
  nlinarith

/-- The final carry fits in one additional base-B digit when m≤B. -/
theorem blockCarry_lt_rows (B m : Nat) (S : Nat → Nat) (hB : 0 < B)
    (hm : 0 < m) (hS : ∀ j, S j ≤ m*(B-1)) (j : Nat) :
    blockCarry B S j < m := by
  induction j with
  | zero => simpa [blockCarry] using hm
  | succ j ih =>
      rw [blockCarry,Nat.div_lt_iff_lt_mul hB]
      have hs := hS j
      have hb : B-1+1 = B := by omega
      nlinarith

/-- Euclidean digits and the last carry exactly reconstruct the block sum. -/
theorem blockDigit_reconstruct (B : Nat) (S : Nat → Nat) (t : Nat) :
    (∑ j ∈ Finset.range t, S j * B^j) =
      (∑ j ∈ Finset.range t, blockDigit B S j * B^j) +
        blockCarry B S t * B^t := by
  induction t with
  | zero => simp [blockCarry]
  | succ t ih =>
      have hstep : blockDigit B S t + B * blockCarry B S (t+1) =
          S t + blockCarry B S t := by
        exact Nat.mod_add_div (S t + blockCarry B S t) B
      simp only [Finset.sum_range_succ]
      rw [ih]
      calc
        ((∑ j ∈ Finset.range t, blockDigit B S j * B^j) +
            blockCarry B S t * B^t) + S t * B^t =
          (∑ j ∈ Finset.range t, blockDigit B S j * B^j) +
            (S t + blockCarry B S t) * B^t := by ring
        _ = (∑ j ∈ Finset.range t, blockDigit B S j * B^j) +
            (blockDigit B S t + B * blockCarry B S (t+1)) * B^t := by rw [hstep]
        _ = _ := by rw [pow_succ]; ring

theorem blockDigit_lt (B : Nat) (S : Nat → Nat) (hB : 0 < B) (j : Nat) :
    blockDigit B S j < B := Nat.mod_lt _ hB

/-- Summing rows of base-B digits is equivalent to summing their block columns. -/
theorem matrix_digits_reconstruct {m : Nat} (B t : Nat) (a : Fin m → Nat → Nat) :
    (∑ i, ∑ j ∈ Finset.range t, a i j * B^j) =
      (∑ j ∈ Finset.range t, blockDigit B (fun k => ∑ i, a i k) j * B^j) +
        blockCarry B (fun k => ∑ i, a i k) t * B^t := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  exact blockDigit_reconstruct B (fun k => ∑ i, a i k) t

/-- A column of m base-B digits has the expected elementary range. -/
theorem matrix_column_le {m : Nat} (B : Nat) (a : Fin m → Nat → Nat)
    (ha : ∀ i j, a i j < B) (j : Nat) :
    (∑ i, a i j) ≤ m*(B-1) := by
  calc
    (∑ i, a i j) ≤ ∑ _i : Fin m, (B-1) :=
      Finset.sum_le_sum (fun i _ => by have h := ha i j; omega)
    _ = m*(B-1) := by simp

end RV.Extensions.Structured.Arithmetic
