module

public import Extensions.UniformTC0.Layout.AdditionSpec

@[expose] public section

/-!
# Pure Boolean arithmetic for the rectangular addition layout

These lemmas contain no circuit evaluation. They identify ripple boolCarry with
its boolCarry-lookahead closed form and prove the weighted prefix invariant for
the odd-parity output bits.
-/

namespace RV.Extensions.UniformTC0.Layout.AdditionArithmetic

open scoped BigOperators

/-- A Boolean bit viewed as a natural digit. -/
def bval (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem bval_false : bval false = 0 := rfl
@[simp] theorem bval_true : bval true = 1 := rfl

/-- Ripple recurrence from arbitrary generate and propagate bits. -/
def ripple (generate propagate : Nat → Bool) : Nat → Bool
  | 0 => false
  | j + 1 => generate j || (propagate j && ripple generate propagate j)

@[simp] theorem ripple_zero (generate propagate : Nat → Bool) :
    ripple generate propagate 0 = false := rfl

@[simp] theorem ripple_succ (generate propagate : Nat → Bool) (j : Nat) :
    ripple generate propagate (j + 1) =
      (generate j || (propagate j && ripple generate propagate j)) := rfl

/-- Carry-lookahead form: a boolCarry into `j` is generated at some lower column,
with every strictly intermediate column propagating it. -/
theorem ripple_true_iff (generate propagate : Nat → Bool) (j : Nat) :
    ripple generate propagate j = true ↔
      ∃ i, i < j ∧ generate i = true ∧
        ∀ h, i < h → h < j → propagate h = true := by
  induction j with
  | zero => simp [ripple]
  | succ j ih =>
      rw [ripple_succ, Bool.or_eq_true, Bool.and_eq_true, ih]
      constructor
      · rintro (hgen | ⟨hprop, i, hij, hgi, hbetween⟩)
        · exact ⟨j, by omega, hgen, by omega⟩
        · refine ⟨i, by omega, hgi, ?_⟩
          intro h hih hh
          by_cases heq : h = j
          · simpa [heq] using hprop
          · exact hbetween h hih (by omega)
      · rintro ⟨i, hij, hgi, hbetween⟩
        by_cases heq : i = j
        · left
          simpa [heq] using hgi
        · right
          refine ⟨hbetween j (by omega) (by omega), i, by omega, hgi, ?_⟩
          intro h hih hhj
          exact hbetween h hih (by omega)

/-- Generate bit of an ordinary two-input full adder. -/
def generate (left right : Nat → Bool) (j : Nat) : Bool :=
  left j && right j

/-- Propagate bit used by the layout's boolCarry-lookahead gates. -/
def propagate (left right : Nat → Bool) (j : Nat) : Bool :=
  left j || right j

/-- Carry into a column, with no incoming boolCarry at column zero. -/
def boolCarry (left right : Nat → Bool) (j : Nat) : Bool :=
  ripple (generate left right) (propagate left right) j

@[simp] theorem boolCarry_zero (left right : Nat → Bool) :
    boolCarry left right 0 = false := rfl

@[simp] theorem boolCarry_succ (left right : Nat → Bool) (j : Nat) :
    boolCarry left right (j + 1) =
      ((left j && right j) ||
        ((left j || right j) && boolCarry left right j)) := rfl

/-- Closed boolCarry formula in the same indexing used by `intervalGate`. -/
theorem boolCarry_true_iff (left right : Nat → Bool) (j : Nat) :
    boolCarry left right j = true ↔
      ∃ i, i < j ∧ (left i && right i) = true ∧
        ∀ h, i < h → h < j → (left h || right h) = true := by
  exact ripple_true_iff (generate left right) (propagate left right) j

/-- The output bit is odd parity of the two input bits and incoming boolCarry. -/
def boolSumBit (left right : Nat → Bool) (j : Nat) : Bool :=
  (left j != right j) != boolCarry left right j

/-- The one-column full-adder identity. -/
theorem full_adder (x y c : Bool) :
    bval ((x != y) != c) +
        2 * bval ((x && y) || ((x || y) && c)) =
      bval x + bval y + bval c := by
  cases x <;> cases y <;> cases c <;> rfl

/-- Weighted conservation across one boolCarry step. -/
theorem boolCarry_step (left right : Nat → Bool) (j : Nat) :
    bval (boolSumBit left right j) * 2 ^ j +
        bval (boolCarry left right (j + 1)) * 2 ^ (j + 1) =
      bval (left j) * 2 ^ j + bval (right j) * 2 ^ j +
        bval (boolCarry left right j) * 2 ^ j := by
  have h := full_adder (left j) (right j) (boolCarry left right j)
  simp only [boolSumBit, boolCarry_succ] at h ⊢
  calc
    bval ((left j != right j) != boolCarry left right j) * 2 ^ j +
        bval ((left j && right j) ||
          ((left j || right j) && boolCarry left right j)) * 2 ^ (j + 1) =
      (bval ((left j != right j) != boolCarry left right j) +
        2 * bval ((left j && right j) ||
          ((left j || right j) && boolCarry left right j))) * 2 ^ j := by
        rw [pow_succ]
        ring
    _ = (bval (left j) + bval (right j) +
        bval (boolCarry left right j)) * 2 ^ j := by rw [h]
    _ = bval (left j) * 2 ^ j + bval (right j) * 2 ^ j +
        bval (boolCarry left right j) * 2 ^ j := by ring

/-- Natural value of the first `t` bits of an infinite Boolean word. -/
def prefixValue (word : Nat → Bool) (t : Nat) : Nat :=
  ∑ j ∈ Finset.range t, bval (word j) * 2 ^ j

@[simp] theorem prefixValue_zero (word : Nat → Bool) :
    prefixValue word 0 = 0 := by simp [prefixValue]

@[simp] theorem prefixValue_succ (word : Nat → Bool) (t : Nat) :
    prefixValue word (t + 1) =
      prefixValue word t + bval (word t) * 2 ^ t := by
  simp [prefixValue, Finset.sum_range_succ]

/-- Prefix invariant: output prefix plus its outgoing boolCarry equals the sum of
the two input prefixes. -/
theorem prefix_identity (left right : Nat → Bool) (t : Nat) :
    prefixValue (boolSumBit left right) t +
        bval (boolCarry left right t) * 2 ^ t =
      prefixValue left t + prefixValue right t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [prefixValue_succ, prefixValue_succ, prefixValue_succ]
      calc
        (prefixValue (boolSumBit left right) t +
            bval (boolSumBit left right t) * 2 ^ t) +
            bval (boolCarry left right (t + 1)) * 2 ^ (t + 1) =
          (prefixValue (boolSumBit left right) t +
            bval (boolCarry left right t) * 2 ^ t) +
            (bval (left t) * 2 ^ t + bval (right t) * 2 ^ t) := by
              rw [add_assoc, boolCarry_step left right t]
              ring
        _ = (prefixValue left t + prefixValue right t) +
            (bval (left t) * 2 ^ t + bval (right t) * 2 ^ t) := by rw [ih]
        _ = (prefixValue left t + bval (left t) * 2 ^ t) +
            (prefixValue right t + bval (right t) * 2 ^ t) := by ring


/-- If both operands vanish above their respective widths, the extra
`max a b` column has no outgoing carry. -/
theorem boolCarry_columns_eq_false (left right : Nat → Bool) (a b : Nat)
    (hleft : ∀ j, a ≤ j → left j = false)
    (hright : ∀ j, b ≤ j → right j = false) :
    boolCarry left right (AdditionSpec.columns a b) = false := by
  apply Bool.eq_false_iff.mpr
  intro hcarry
  obtain ⟨i, hi, hgen, hprop⟩ :=
    (boolCarry_true_iff left right (AdditionSpec.columns a b)).mp hcarry
  have himax : i ≤ max a b := by
    simpa [AdditionSpec.columns] using hi
  by_cases heq : i = max a b
  · have hl : left i = false := hleft i (by rw [heq]; exact le_max_left _ _)
    have hr : right i = false := hright i (by rw [heq]; exact le_max_right _ _)
    simp [hl, hr] at hgen
  · have hil : i < max a b := by omega
    have hp := hprop (max a b) hil (by simp [AdditionSpec.columns])
    have hl : left (max a b) = false := hleft _ (le_max_left _ _)
    have hr : right (max a b) = false := hright _ (le_max_right _ _)
    simp [hl, hr] at hp

/-- A finite `binaryValue` is the corresponding natural prefix sum. -/
theorem binaryValue_eq_prefixValue (word : Nat → Bool) (t : Nat) :
    Structured.Arithmetic.binaryValue (fun j : Fin t => word j.val) =
      prefixValue word t := by
  calc
    Structured.Arithmetic.binaryValue (fun j : Fin t => word j.val) =
        ∑ j : Fin t, bval (word j.val) * 2 ^ j.val := by
          unfold Structured.Arithmetic.binaryValue
          apply Finset.sum_congr rfl
          intro j hj
          cases h : word j.val <;> simp [bval, h]
    _ = prefixValue word t := by
      unfold prefixValue
      rw [← Fin.sum_univ_eq_sum_range]

/-- Finite output correctness once the outgoing carry is zero. -/
theorem binaryValue_boolSumBit (left right : Nat → Bool) (t : Nat)
    (hout : boolCarry left right t = false) :
    Structured.Arithmetic.binaryValue
        (fun j : Fin t => boolSumBit left right j.val) =
      Structured.Arithmetic.binaryValue (fun j : Fin t => left j.val) +
        Structured.Arithmetic.binaryValue (fun j : Fin t => right j.val) := by
  rw [binaryValue_eq_prefixValue, binaryValue_eq_prefixValue,
    binaryValue_eq_prefixValue]
  have h := prefix_identity left right t
  simp [hout] at h
  exact h

end RV.Extensions.UniformTC0.Layout.AdditionArithmetic
