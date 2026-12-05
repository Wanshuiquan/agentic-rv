module

public import Extensions.TC0Investigation.BoundaryVerification.Sequential.CanonicalBits

@[expose] public section

/-!
Executable parsing of one rational field in the original encoding. The checked
parser enforces the exact encoder image, including the canonical sign of zero.
This sequential specification does not assert a global parsing circuit bound.
-/
namespace RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

open RV.Extensions

def signedMagnitude (sign : Bool) (magnitude : Nat) : Int :=
  if sign then -(magnitude : Int) else (magnitude : Int)

@[simp] theorem signedMagnitude_encode (n : Int) :
    signedMagnitude (decide (n < 0)) n.natAbs = n := by
  by_cases hn : n < 0
  · simp [signedMagnitude, hn, abs_of_neg hn]
  · simp [signedMagnitude, hn, abs_of_nonneg (by omega : 0 ≤ n)]

/-- Parse one sign and two canonical naturals, requiring a positive denominator.
This stage alone permits a noncanonical negative-zero sign. -/
def decodeBinaryRatPrefixRaw : List Bool → Option (BinaryRat × List Bool)
  | [] => none
  | sign :: bits => do
      let (magnitude, rest) ← decodeNatPrefixChecked bits
      let (denominator, tail) ← decodeNatPrefixChecked rest
      if h : 0 < denominator then
        some (⟨signedMagnitude sign magnitude, denominator, h⟩, tail)
      else none

@[simp] theorem decodeBinaryRatPrefixRaw_encode_append
    (q : BinaryRat) (tail : List Bool) :
    decodeBinaryRatPrefixRaw (q.encode ++ tail) = some (q, tail) := by
  cases q with
  | mk numerator denominator positive =>
    simp [BinaryRat.encode, List.append_assoc, decodeBinaryRatPrefixRaw, positive]

/-- The re-encoding check also rejects noncanonical negative zero. -/
def decodeBinaryRatPrefixChecked (bits : List Bool) :
    Option (BinaryRat × List Bool) :=
  match decodeBinaryRatPrefixRaw bits with
  | none => none
  | some (q, tail) => if q.encode ++ tail = bits then some (q, tail) else none

@[simp] theorem decodeBinaryRatPrefixChecked_encode_append
    (q : BinaryRat) (tail : List Bool) :
    decodeBinaryRatPrefixChecked (q.encode ++ tail) = some (q, tail) := by
  simp [decodeBinaryRatPrefixChecked]

theorem decodeBinaryRatPrefixChecked_sound {bits : List Bool}
    {q : BinaryRat} {tail : List Bool}
    (h : decodeBinaryRatPrefixChecked bits = some (q, tail)) :
    bits = q.encode ++ tail := by
  unfold decodeBinaryRatPrefixChecked at h
  cases hd : decodeBinaryRatPrefixRaw bits with
  | none => simp [hd] at h
  | some pair =>
    obtain ⟨r, rest⟩ := pair
    simp only [hd] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact he.symm
    · contradiction

/-- Exact graph of the executable prefix parser on all bit strings. -/
theorem decodeBinaryRatPrefixChecked_iff {bits : List Bool}
    {q : BinaryRat} {tail : List Bool} :
    decodeBinaryRatPrefixChecked bits = some (q, tail) ↔
      bits = q.encode ++ tail := by
  constructor
  · exact decodeBinaryRatPrefixChecked_sound
  · rintro rfl
    exact decodeBinaryRatPrefixChecked_encode_append q tail

theorem binaryRat_encode_append_injective {q r : BinaryRat}
    {left right : List Bool} (h : q.encode ++ left = r.encode ++ right) :
    q = r ∧ left = right := by
  have he := congrArg decodeBinaryRatPrefixChecked h
  simpa using he

theorem decodeBinaryRatPrefixChecked_negative_zero (denominator : Nat)
    (tail : List Bool) :
    decodeBinaryRatPrefixChecked
      (true :: (encodeNat 0 ++ encodeNat denominator ++ tail)) = none := by
  by_cases hd : 0 < denominator
  · simp [decodeBinaryRatPrefixChecked, decodeBinaryRatPrefixRaw,
      List.append_assoc, hd, signedMagnitude, BinaryRat.encode]
  · simp [decodeBinaryRatPrefixChecked, decodeBinaryRatPrefixRaw,
      List.append_assoc, hd]

theorem decodeBinaryRatPrefixChecked_zero_denominator
    (sign : Bool) (magnitude : Nat) (tail : List Bool) :
    decodeBinaryRatPrefixChecked
      (sign :: (encodeNat magnitude ++ encodeNat 0 ++ tail)) = none := by
  simp [decodeBinaryRatPrefixChecked, decodeBinaryRatPrefixRaw, List.append_assoc]

end RV.Extensions.TC0Investigation.BoundaryVerification.Sequential
