module

public import Extensions.TC0Investigation.BoundaryVerification.Sequential.CheckedStream

@[expose] public section

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

open RV.Extensions

/-- Little-endian canonical payload: zero is empty, otherwise the high bit is one. -/
def CanonicalPayload (bits : List Bool) : Prop :=
  bits = [] ∨ ∃ pre : List Bool, bits = pre ++ [true]

theorem decodeBits_append_true_pos (pre : List Bool) :
    0 < decodeBits (pre ++ [true]) := by
  induction pre with
  | nil => simp [decodeBits, Nat.bit]
  | cons b pre ih =>
    cases b <;> simp [List.cons_append, decodeBits, Nat.bit]
    omega

theorem bits_decodeBits_append_true (pre : List Bool) :
    (decodeBits (pre ++ [true])).bits = pre ++ [true] := by
  induction pre with
  | nil => simp [decodeBits, Nat.bit]
  | cons b pre ih =>
    simp only [List.cons_append, decodeBits]
    rw [Nat.bits_append_bit]
    · exact congrArg (b :: ·) ih
    · intro hz
      have hp := decodeBits_append_true_pos pre
      omega

theorem canonicalPayload_bits (n : Nat) : CanonicalPayload n.bits := by
  induction n using Nat.binaryRec' with
  | zero => exact Or.inl Nat.zero_bits
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    rcases ih with hzero | ⟨pre, hp⟩
    · have hnzero : n = 0 := by
        apply bits_injective
        simpa using hzero
      have hb := hn hnzero
      subst b
      exact Or.inr ⟨[], by simp [hzero]⟩
    · exact Or.inr ⟨b :: pre, by simp [hp]⟩

theorem bits_decodeBits_of_canonical {bits : List Bool}
    (h : CanonicalPayload bits) : (decodeBits bits).bits = bits := by
  rcases h with rfl | ⟨pre, rfl⟩
  · simp [decodeBits]
  · exact bits_decodeBits_append_true pre

/-- Exact canonicality bridge, without a finite-testing premise. -/
theorem canonicalPayload_iff_bits (bits : List Bool) :
    CanonicalPayload bits ↔ ∃ n : Nat, n.bits = bits := by
  constructor
  · intro h
    exact ⟨decodeBits bits, bits_decodeBits_of_canonical h⟩
  · rintro ⟨n, rfl⟩
    exact canonicalPayload_bits n

/-- The concrete encoder agrees with the homogeneous code language used in
counter arguments; this says nothing about global boundary circuit depth. -/
theorem encodeNat_iff_canonicalPayload (word : List Bool) :
    (∃ n : Nat, encodeNat n = word) ↔
      ∃ payload : List Bool, CanonicalPayload payload ∧
        word = List.replicate payload.length true ++ false :: payload := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n.bits, canonicalPayload_bits n, rfl⟩
  · rintro ⟨payload, hp, rfl⟩
    obtain ⟨n, hn⟩ := (canonicalPayload_iff_bits payload).mp hp
    exact ⟨n, by simp [encodeNat, hn]⟩

end RV.Extensions.TC0Investigation.BoundaryVerification.Sequential
