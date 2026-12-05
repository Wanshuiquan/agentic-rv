module

public import Extensions.UniformTC0.Model.Timed.LocalCompare
public import Extensions.UniformTC0.Model.QuerySize

@[expose] public section

open Computability

namespace RV.Extensions.UniformTC0.Model.Timed.LocalCompare

/-- The numeric value of a most-significant-bit-first Boolean word. -/
def bigEndianValue : List Bool → Nat
  | [] => 0
  | bit :: bits => bit.toNat * 2 ^ bits.length + bigEndianValue bits

@[simp] theorem bigEndianValue_append_bit (bits : List Bool) (bit : Bool) :
    bigEndianValue (bits ++ [bit]) = Nat.bit bit (bigEndianValue bits) := by
  induction bits with
  | nil => cases bit <;> rfl
  | cons head tail ih =>
      cases head <;> cases bit <;>
        simp [bigEndianValue, ih, Nat.bit, pow_succ] <;> omega

@[simp] theorem bigEndianValue_encodePosNum (p : PosNum) :
    bigEndianValue (encodePosNum p).reverse = p := by
  induction p with
  | one => simp [encodePosNum, bigEndianValue]
  | bit0 p ih => simp [encodePosNum, ih]; omega
  | bit1 p ih => simp [encodePosNum, ih]; omega

@[simp] theorem bigEndianValue_encodeNum (n : Num) :
    bigEndianValue (encodeNum n).reverse = n := by
  cases n with
  | zero => rfl
  | pos p => exact bigEndianValue_encodePosNum p

@[simp] theorem bigEndianValue_encodeNat (n : Nat) :
    bigEndianValue (Computability.encodeNat n).reverse = n := by
  unfold Computability.encodeNat
  rw [bigEndianValue_encodeNum]
  exact Num.to_of_nat n

private theorem bigEndianValue_lt_pow_length (bits : List Bool) :
    bigEndianValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [bigEndianValue]
  | cons bit bits ih =>
      cases bit <;> simp [bigEndianValue, pow_succ] at * <;> omega

private theorem resultFrom_less_of_length_eq {left right : List Bool}
    (h : left.length = right.length) :
    resultFrom .less left right = .less := by
  induction left generalizing right with
  | nil => cases right <;> simp_all [resultFrom]
  | cons l left ih =>
      cases right with
      | nil => simp at h
      | cons r right =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp [resultFrom, refine, ih h]

private theorem resultFrom_greater_of_length_eq {left right : List Bool}
    (h : left.length = right.length) :
    resultFrom .greater left right = .greater := by
  induction left generalizing right with
  | nil => cases right <;> simp_all [resultFrom]
  | cons l left ih =>
      cases right with
      | nil => simp at h
      | cons r right =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp [resultFrom, refine, ih h]

private theorem resultFrom_equal_eq_less_of_length_eq {left right : List Bool}
    (h : left.length = right.length) :
    resultFrom .equal left right = .less ↔
      bigEndianValue left < bigEndianValue right := by
  induction left generalizing right with
  | nil =>
      cases right <;> simp_all [resultFrom, bigEndianValue]
  | cons l left ih =>
      cases right with
      | nil => simp at h
      | cons r right =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          have hl := bigEndianValue_lt_pow_length left
          have hr := bigEndianValue_lt_pow_length right
          rw [h] at hl
          cases l <;> cases r
          · simpa [resultFrom, refine, bigEndianValue] using ih h
          · rw [resultFrom, show refine .equal false true = .less by rfl,
                resultFrom_less_of_length_eq h]
            simp [bigEndianValue]
            omega
          · rw [resultFrom, show refine .equal true false = .greater by rfl,
                resultFrom_greater_of_length_eq h]
            simp [bigEndianValue]
            rw [h]
            omega
          · simp only [resultFrom, refine, ↓reduceIte]
            rw [ih h]
            simp only [bigEndianValue, Bool.toNat_true, Nat.one_mul]
            rw [h]
            omega

private theorem resultFrom_less_empty_left (right : List Bool) :
    resultFrom .less [] right = .less := by
  induction right <;> simp_all [resultFrom]

private theorem resultFrom_greater_empty_right (left : List Bool) :
    resultFrom .greater left [] = .greater := by
  induction left <;> simp_all [resultFrom]

private theorem resultFrom_eq_less_of_length_lt (relation : Relation)
    {left right : List Bool} (h : left.length < right.length) :
    resultFrom relation left right = .less := by
  induction left generalizing right relation with
  | nil =>
      cases right with
      | nil => simp at h
      | cons r right => simp [resultFrom, resultFrom_less_empty_left]
  | cons l left ih =>
      cases right with
      | nil => simp at h
      | cons r right =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
          simp [resultFrom, ih (refine relation l r) h]

private theorem resultFrom_ne_less_of_length_gt (relation : Relation)
    {left right : List Bool} (h : right.length < left.length) :
    resultFrom relation left right ≠ .less := by
  induction right generalizing left relation with
  | nil =>
      cases left with
      | nil => simp at h
      | cons l left => simp [resultFrom, resultFrom_greater_empty_right]
  | cons r right ih =>
      cases left with
      | nil => simp at h
      | cons l left =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
          simp [resultFrom, ih (refine relation l r) h]

/-- The width-first, then MSB-first comparator computes numeric strict order on
canonical `Computability.encodeNat` payloads.  Reversal is essential because
`encodeNat` stores its least significant bit first. -/
@[simp] theorem resultFrom_encodeNat_reverse_lt (a b : Nat) :
    resultFrom .equal (Computability.encodeNat a).reverse
        (Computability.encodeNat b).reverse = .less ↔ a < b := by
  let left := (Computability.encodeNat a).reverse
  let right := (Computability.encodeNat b).reverse
  by_cases hlt : left.length < right.length
  · rw [resultFrom_eq_less_of_length_lt .equal hlt]
    have hs : a.size < b.size := by
      simpa [left, right, RV.Extensions.UniformTC0.Model.encodeNat_length] using hlt
    have hab := lt_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size.mp hs)
    simp [hab]
  · by_cases hgt : right.length < left.length
    · have hresult := resultFrom_ne_less_of_length_gt .equal hgt
      rw [iff_false_intro hresult]
      have hs : b.size < a.size := by
        simpa [left, right, RV.Extensions.UniformTC0.Model.encodeNat_length] using hgt
      have hba := lt_of_lt_of_le (Nat.lt_size_self b) (Nat.lt_size.mp hs)
      simp [Nat.not_lt_of_ge hba.le]
    · have heq : left.length = right.length := Nat.le_antisymm
          (Nat.le_of_not_gt hgt) (Nat.le_of_not_gt hlt)
      rw [resultFrom_equal_eq_less_of_length_eq heq]
      simp [left, right]

private def Relation.flip : Relation → Relation
  | .less => .greater
  | .equal => .equal
  | .greater => .less

private theorem Relation.flip_refine (relation : Relation) (left right : Bool) :
    (refine relation left right).flip = refine relation.flip right left := by
  cases relation <;> cases left <;> cases right <;> rfl

private theorem Relation.flip_resultFrom (relation : Relation)
    (left right : List Bool) :
    (resultFrom relation left right).flip =
      resultFrom relation.flip right left := by
  induction left generalizing right relation with
  | nil =>
      cases right with
      | nil => cases relation <;> simp [resultFrom, Relation.flip]
      | cons r right =>
          simp [resultFrom, resultFrom_less_empty_left,
            resultFrom_greater_empty_right, Relation.flip]
  | cons l left ih =>
      cases right with
      | nil =>
          simp [resultFrom, resultFrom_less_empty_left,
            resultFrom_greater_empty_right, Relation.flip]
      | cons r right =>
          simp [resultFrom, ih, Relation.flip_refine]

@[simp] theorem resultFrom_encodeNat_reverse_gt (a b : Nat) :
    resultFrom .equal (Computability.encodeNat a).reverse
        (Computability.encodeNat b).reverse = .greater ↔ b < a := by
  have hflip := Relation.flip_resultFrom .equal
    (Computability.encodeNat a).reverse (Computability.encodeNat b).reverse
  rw [show Relation.flip .equal = .equal by rfl] at hflip
  constructor
  · intro h
    rw [h] at hflip
    apply (resultFrom_encodeNat_reverse_lt b a).mp
    simpa [Relation.flip] using hflip.symm
  · intro h
    have hless := (resultFrom_encodeNat_reverse_lt b a).mpr h
    rw [hless] at hflip
    cases hr : resultFrom .equal (Computability.encodeNat a).reverse
        (Computability.encodeNat b).reverse <;> simp_all [Relation.flip]

@[simp] theorem resultFrom_encodeNat_reverse_eq (a b : Nat) :
    resultFrom .equal (Computability.encodeNat a).reverse
        (Computability.encodeNat b).reverse = .equal ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    rcases Nat.lt_or_gt_of_ne hab with hab | hba
    · have hless := (resultFrom_encodeNat_reverse_lt a b).mpr hab
      rw [h] at hless
      contradiction
    · have hgreater := (resultFrom_encodeNat_reverse_gt a b).mpr hba
      rw [h] at hgreater
      contradiction
  · intro h
    subst b
    cases hr : resultFrom .equal (Computability.encodeNat a).reverse
        (Computability.encodeNat a).reverse with
    | less => exact False.elim ((resultFrom_encodeNat_reverse_lt a a).mp hr |>.false)
    | equal => rfl
    | greater => exact False.elim ((resultFrom_encodeNat_reverse_gt a a).mp hr |>.false)

/-- Numeric non-strict order, expressed in the form used by the three-way
comparator: the left operand is at most the right exactly when it is not
reported greater. -/
@[simp] theorem resultFrom_encodeNat_reverse_le (a b : Nat) :
    resultFrom .equal (Computability.encodeNat a).reverse
        (Computability.encodeNat b).reverse ≠ .greater ↔ a ≤ b := by
  rw [ne_eq, resultFrom_encodeNat_reverse_gt, not_lt]

end RV.Extensions.UniformTC0.Model.Timed.LocalCompare
