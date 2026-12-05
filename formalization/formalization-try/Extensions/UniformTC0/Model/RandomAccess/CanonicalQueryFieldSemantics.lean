module

public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryEncoding
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery

/-! Exact semantic characterization of one canonical query field. -/

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryFieldSemantics
open RV.Extensions
open RV.Extensions.UniformTC0.Model.RandomAccess

def payloadValid (bits : List Bool) : Prop := bits = [] ∨ bits.getLast? = some true

@[simp] theorem payloadValid_iff_reencode (bits : List Bool) :
    payloadValid bits ↔
      bits = Computability.encodeNat (Computability.decodeNat bits) := by
  exact (CanonicalQueryEncoding.canonical_payload_iff bits).symm

@[simp] theorem take_payloadValid_iff_reencode (k : Nat) (rest : List Bool) :
    payloadValid (rest.take k) ↔
      rest.take k = Computability.encodeNat
        (Computability.decodeNat (rest.take k)) := by
  exact payloadValid_iff_reencode _

theorem decodeField_iff (word : List Bool) (n : Nat) (tail : List Bool) :
    CanonicalQuery.decodeField word = some (n, tail) ↔
      ∃ k bits, word = List.replicate k true ++ (false :: (bits ++ tail)) ∧
        bits.length = k ∧ payloadValid bits ∧ n = Computability.decodeNat bits := by
  constructor
  · intro h
    unfold CanonicalQuery.decodeField at h
    cases hu : decodeUnaryPrefix word with
    | none => simp [hu] at h
    | some result =>
      rcases result with ⟨k, rest⟩
      simp [hu] at h
      rcases h with ⟨hk, hcanonical, hn, htail⟩
      subst n
      subst tail
      refine ⟨k, rest.take k, ?_, List.length_take_of_le hk, ?_, rfl⟩
      · rw [CanonicalQuery.decodeUnaryPrefix_sound hu]
        rw [List.take_append_drop]
      · exact (CanonicalQueryEncoding.canonical_payload_iff _).mp hcanonical
  · rintro ⟨k, bits, rfl, hlen, hvalid, rfl⟩
    subst k
    have hcanon := (CanonicalQueryEncoding.canonical_payload_iff bits).mpr hvalid
    have hword :
        List.replicate bits.length true ++ (false :: (bits ++ tail)) =
          LocalQuery.encodeField (Computability.decodeNat bits) ++ tail := by
      rw [hcanon]
      simp [LocalQuery.encodeField]
    rw [hword]
    exact CanonicalQuery.decodeField_encodeField_append _ _

/-- Exhaustive failure form of `decodeField_iff`; this is useful for proving
that malformed raw words take a rejecting machine branch. -/
theorem decodeField_ne_iff (word : List Bool) (n : Nat) (tail : List Bool) :
    CanonicalQuery.decodeField word ≠ some (n, tail) ↔
      ¬ ∃ k bits, word = List.replicate k true ++ (false :: (bits ++ tail)) ∧
        bits.length = k ∧ payloadValid bits ∧
          n = Computability.decodeNat bits := by
  exact not_congr (decodeField_iff word n tail)

end RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryFieldSemantics
