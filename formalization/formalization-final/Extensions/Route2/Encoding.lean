module

public import Extensions.Route2.ConcreteInput

@[expose] public section

namespace RV.Extensions

/-! # Self-delimiting natural-number codes -/

/-- Interpret a little-endian bit list. Unlike `Nat.bits`, this accepts
noncanonical payloads too. -/
def decodeBits : List Bool → Nat
  | [] => 0
  | b :: bs => Nat.bit b (decodeBits bs)

@[simp] theorem decodeBits_bits (n : Nat) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [decodeBits]
  | bit b n hn ih => simp [decodeBits, Nat.bits_append_bit n b hn, ih]

theorem bits_injective : Function.Injective Nat.bits := by
  intro m n h
  calc
    m = decodeBits m.bits := (decodeBits_bits m).symm
    _ = decodeBits n.bits := congrArg decodeBits h
    _ = n := decodeBits_bits n

/-- Scan the unary payload-length prefix, returning the length and the
unconsumed suffix beginning immediately after the first `false`. -/
def decodeUnaryPrefix : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: tail => some (0, tail)
  | true :: tail => do
      let (n, rest) ← decodeUnaryPrefix tail
      some (n + 1, rest)

@[simp] theorem decodeUnaryPrefix_replicate (k : Nat) (tail : List Bool) :
    decodeUnaryPrefix (List.replicate k true ++ false :: tail) =
      some (k, tail) := by
  induction k with
  | zero => simp [decodeUnaryPrefix]
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      simp only [decodeUnaryPrefix, ih]
      rfl

/-- Decode one length-prefixed natural and return the untouched suffix.
This low-level decoder is deliberately permissive: it interprets payloads
with leading zeroes rather than deciding whether they are canonical
`Nat.bits` output. Use `decodeNatPrefixChecked` when canonicality matters. -/
def decodeNatPrefix (input : List Bool) : Option (Nat × List Bool) := do
  let (k, rest) ← decodeUnaryPrefix input
  if k ≤ rest.length then
    some (decodeBits (rest.take k), rest.drop k)
  else
    none

@[simp] theorem decodeNatPrefix_encodeNat_append (n : Nat) (tail : List Bool) :
    decodeNatPrefix (encodeNat n ++ tail) = some (n, tail) := by
  simp [decodeNatPrefix, encodeNat, decodeBits_bits]

/-- The natural code is a prefix code: decoding determines both the encoded
number and the exact remaining suffix. -/
theorem encodeNat_append_injective {m n : Nat} {left right : List Bool}
    (h : encodeNat m ++ left = encodeNat n ++ right) :
    m = n ∧ left = right := by
  have hd := congrArg decodeNatPrefix h
  simpa using hd

theorem encodeNat_injective : Function.Injective encodeNat := by
  intro m n h
  have h' : encodeNat m ++ [] = encodeNat n ++ [] := by simpa using h
  exact (encodeNat_append_injective h').1

/-- Canonical prefix parser. It accepts a permissively decoded result only
when re-encoding that result reconstructs the original input exactly. -/
def decodeNatPrefixChecked (input : List Bool) : Option (Nat × List Bool) :=
  match decodeNatPrefix input with
  | none => none
  | some (n, tail) =>
      if encodeNat n ++ tail = input then some (n, tail) else none

@[simp] theorem decodeNatPrefixChecked_encodeNat_append
    (n : Nat) (tail : List Bool) :
    decodeNatPrefixChecked (encodeNat n ++ tail) = some (n, tail) := by
  simp [decodeNatPrefixChecked]

/-- Every successful checked parse is an actual canonical `encodeNat` prefix,
not merely a numerical interpretation of a noncanonical payload. -/
theorem decodeNatPrefixChecked_sound {input : List Bool} {n : Nat}
    {tail : List Bool}
    (h : decodeNatPrefixChecked input = some (n, tail)) :
    input = encodeNat n ++ tail := by
  unfold decodeNatPrefixChecked at h
  cases hd : decodeNatPrefix input with
  | none => simp [hd] at h
  | some result =>
      rcases result with ⟨m, rest⟩
      simp only [hd] at h
      split at h
      · rename_i heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact heq.symm
      · simp at h

@[simp] theorem encodeNat_length (n : Nat) :
    (encodeNat n).length = 2 * n.bits.length + 1 := by
  simp [encodeNat]
  omega

theorem encodeNat_length_pos (n : Nat) : 0 < (encodeNat n).length := by
  simp [encodeNat_length]

@[simp] theorem BinaryRat.encode_length (q : BinaryRat) :
    q.encode.length =
      2 * q.numerator.natAbs.bits.length +
        2 * q.denominator.bits.length + 3 := by
  simp [BinaryRat.encode, encodeNat_length]
  omega

/-- The initial timestamp-count code is physically present in every complete
input code, so its exact self-delimiting length is a lower bound. -/
theorem RationalInput.timestampPrefix_length_le_encode_length
    {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    2 * x.length.bits.length + 1 ≤ (x.encode order).length := by
  rw [← encodeNat_length]
  simp [RationalInput.encode]

end RV.Extensions
