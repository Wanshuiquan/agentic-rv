module

public import Extensions.UniformTC0.Model.BinaryDirectConnection

/-!
# Canonical payloads for the binary natural-number encoding

The standard natural-number decoder accepts every Boolean list.  This file
characterizes the lists that are fixed by decoding and re-encoding: the empty
list, and precisely the nonempty lists whose final bit is `true`.
-/

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryEncoding

private theorem pos_canonical_iff (bits : List Bool) :
    Computability.encodePosNum (Computability.decodePosNum bits) = bits ↔ bits.getLast? = some true := by
  induction bits with
  | nil => simp [Computability.encodePosNum, Computability.decodePosNum]
  | cons b bits ih =>
      cases bits with
      | nil => cases b <;> simp [Computability.encodePosNum, Computability.decodePosNum]
      | cons c cs =>
          cases b <;> simp [Computability.encodePosNum, Computability.decodePosNum, ih]

private theorem encode_nat_pos (p : PosNum) :
    Computability.encodeNat (p : Nat) = Computability.encodePosNum p := by
  simp [Computability.encodeNat, Computability.encodeNum]

private theorem encode_nat_decode_cons (b : Bool) (bits : List Bool)
    (hbits : bits ≠ []) :
    Computability.encodeNat (Computability.decodeNat (b :: bits)) =
      b :: Computability.encodePosNum (Computability.decodePosNum bits) := by
  cases b
  · rw [show Computability.decodeNat (false :: bits) = ((Computability.decodePosNum bits).bit0 : Nat) by
      simp [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum]]
    exact encode_nat_pos _
  · rw [show Computability.decodeNat (true :: bits) = ((Computability.decodePosNum bits).bit1 : Nat) by
      simp [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum, hbits]]
    exact encode_nat_pos _

private theorem encode_nat_decode_nil :
    Computability.encodeNat (Computability.decodeNat ([] : List Bool)) = [] := by
  simp [Computability.encodeNat, Computability.decodeNat, Computability.decodeNum, Computability.encodeNum]

private theorem encode_nat_decode_true :
    Computability.encodeNat (Computability.decodeNat [true]) = [true] := by
  simp [Computability.encodeNat, Computability.decodeNat, Computability.decodeNum, Computability.encodeNum, Computability.decodePosNum, Computability.encodePosNum]

private theorem encode_nat_decode_false :
    Computability.encodeNat (Computability.decodeNat [false]) = [false, true] := by
  rw [show Computability.decodeNat [false] = (PosNum.one.bit0 : Nat) by
    simp [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum]]
  exact encode_nat_pos _

/-- A Boolean list is a canonical binary natural-number payload exactly when
it is empty or its final bit is `true`. -/
theorem canonical_payload_iff (bits : List Bool) :
    bits = Computability.encodeNat (Computability.decodeNat bits) ↔
      bits = [] ∨ bits.getLast? = some true := by
  cases bits with
  | nil => simp [encode_nat_decode_nil]
  | cons b bits =>
      cases bits with
      | nil =>
          cases b
          · rw [encode_nat_decode_false]
            simp
          · rw [encode_nat_decode_true]
            simp
      | cons c cs =>
          have hne : c :: cs ≠ [] := List.cons_ne_nil _ _
          rw [encode_nat_decode_cons b (c :: cs) hne]
          simp only [List.cons.injEq, true_and, List.cons_ne_nil, false_or,
            List.getLast?_cons_cons]
          rw [eq_comm, pos_canonical_iff]

end RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryEncoding
