module

public import Extensions.Route2.Encoding
public import Extensions.UniformTC0.Model.BinaryDirectConnection

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery

open RV.Extensions
open RV.Extensions.UniformTC0.Model


theorem decodeUnaryPrefix_sound {word : List Bool} {k : Nat} {tail : List Bool}
    (h : decodeUnaryPrefix word = some (k, tail)) :
    word = List.replicate k true ++ false :: tail := by
  induction word generalizing k with
  | nil => simp [decodeUnaryPrefix] at h
  | cons b word ih =>
      cases b
      · simp [decodeUnaryPrefix] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      · simp only [decodeUnaryPrefix] at h
        cases hd : decodeUnaryPrefix word with
        | none => simp [hd] at h
        | some p =>
            rcases p with ⟨j, rest⟩
            simp [hd] at h
            rcases h with ⟨rfl, rfl⟩
            rw [ih hd]
            rfl

/-- Parse one canonical `LocalQuery.encodeField`, returning its value and the
untouched suffix.  The final equality rejects noncanonical payloads. -/
def decodeField (word : List Bool) : Option (Nat × List Bool) := do
  let (k, rest) ← decodeUnaryPrefix word
  if h : k ≤ rest.length then
    let bits := rest.take k
    let tail := rest.drop k
    let value := Computability.decodeNat bits
    if bits = Computability.encodeNat value then some (value, tail) else none
  else none

@[simp] theorem decodeField_encodeField_append (value : Nat) (tail : List Bool) :
    decodeField (LocalQuery.encodeField value ++ tail) = some (value, tail) := by
  simp [decodeField, LocalQuery.encodeField, decodeUnaryPrefix_replicate]

@[simp] theorem decodeField_encodeField (value : Nat) :
    decodeField (LocalQuery.encodeField value) = some (value, []) := by
  simpa using decodeField_encodeField_append value []

theorem decodeField_sound {word : List Bool} {value : Nat} {tail : List Bool}
    (h : decodeField word = some (value, tail)) :
    word = LocalQuery.encodeField value ++ tail := by
  unfold decodeField at h
  cases hu : decodeUnaryPrefix word with
  | none => simp [hu] at h
  | some result =>
      rcases result with ⟨k, rest⟩
      simp [hu] at h
      rcases h with ⟨hk, hcanonical, hvalue, htail⟩
      subst value
      subst tail
      have hunary : word = List.replicate k true ++ false :: rest := by
        have hs := decodeUnaryPrefix_sound hu
        simpa using hs
      rw [hunary]
      have hsplit : rest.take k ++ rest.drop k = rest := List.take_append_drop k rest
      simp only [LocalQuery.encodeField, List.append_assoc]
      rw [← hcanonical, List.length_take_of_le hk, List.cons_append, hsplit]


def finish2 (ctor : Nat → Nat → LocalQuery) (word : List Bool) :
    Option LocalQuery := do
  let (a, rest) ← decodeField word
  let (b, tail) ← decodeField rest
  if tail = [] then some (ctor a b) else none

def finish3 (ctor : Nat → Nat → Nat → LocalQuery) (word : List Bool) :
    Option LocalQuery := do
  let (a, rest₁) ← decodeField word
  let (b, rest₂) ← decodeField rest₁
  let (c, tail) ← decodeField rest₂
  if tail = [] then some (ctor a b c) else none

/-- Total semantic parser for the eight canonical query headers (the const
header has two Boolean variants). -/
def decode : List Bool → Option LocalQuery
  | false :: false :: false :: rest => finish2 LocalQuery.gateExists rest
  | false :: false :: true :: rest => finish2 LocalQuery.isOutput rest
  | false :: true :: false :: rest => finish3 LocalQuery.isInput rest
  | false :: true :: true :: value :: rest =>
      finish2 (fun n gate => LocalQuery.isConst n gate value) rest
  | true :: false :: false :: rest => finish2 LocalQuery.isNeg rest
  | true :: false :: true :: rest => finish3 LocalQuery.isThreshold rest
  | true :: true :: false :: rest => finish3 LocalQuery.edge rest
  | _ => none

@[simp] theorem decode_encode (q : LocalQuery) : decode q.encode = some q := by
  cases q <;> simp [decode, LocalQuery.encode, finish2, finish3]

theorem finish2_sound
    {ctor : Nat → Nat → LocalQuery} {word : List Bool} {q : LocalQuery}
    (h : finish2 ctor word = some q) :
    ∃ a b, q = ctor a b ∧
      word = LocalQuery.encodeField a ++ LocalQuery.encodeField b := by
  unfold finish2 at h
  cases ha : decodeField word with
  | none => simp [ha] at h
  | some p =>
      rcases p with ⟨a, rest⟩
      cases hb : decodeField rest with
      | none => simp [ha, hb] at h
      | some p =>
          rcases p with ⟨b, tail⟩
          simp [ha, hb] at h
          rcases h with ⟨rfl, hq⟩
          subst q
          refine ⟨a, b, rfl, ?_⟩
          rw [decodeField_sound ha, decodeField_sound hb]
          simp

theorem finish3_sound
    {ctor : Nat → Nat → Nat → LocalQuery} {word : List Bool} {q : LocalQuery}
    (h : finish3 ctor word = some q) :
    ∃ a b c, q = ctor a b c ∧
      word = LocalQuery.encodeField a ++ LocalQuery.encodeField b ++
        LocalQuery.encodeField c := by
  unfold finish3 at h
  cases ha : decodeField word with
  | none => simp [ha] at h
  | some p =>
      rcases p with ⟨a, rest₁⟩
      cases hb : decodeField rest₁ with
      | none => simp [ha, hb] at h
      | some p =>
          rcases p with ⟨b, rest₂⟩
          cases hc : decodeField rest₂ with
          | none => simp [ha, hb, hc] at h
          | some p =>
              rcases p with ⟨c, tail⟩
              simp [ha, hb, hc] at h
              rcases h with ⟨rfl, hq⟩
              subst q
              refine ⟨a, b, c, rfl, ?_⟩
              rw [decodeField_sound ha, decodeField_sound hb, decodeField_sound hc]
              simp [List.append_assoc]

theorem decode_sound {word : List Bool} {q : LocalQuery}
    (h : decode word = some q) : word = q.encode := by
  rcases word with _ | ⟨b₀, word⟩ <;> try simp [decode] at h
  rcases word with _ | ⟨b₁, word⟩ <;> try simp [decode] at h
  rcases word with _ | ⟨b₂, rest⟩ <;> try simp [decode] at h
  cases b₀ <;> cases b₁ <;> cases b₂
  · obtain ⟨a,b,hq,hw⟩ := finish2_sound h
    subst q
    simp [LocalQuery.encode, hw]
  · obtain ⟨a,b,hq,hw⟩ := finish2_sound h
    subst q
    simp [LocalQuery.encode, hw]
  · obtain ⟨a,b,c,hq,hw⟩ := finish3_sound h
    subst q
    simp [LocalQuery.encode, hw]
  · rcases rest with _ | ⟨value, rest⟩
    · simp [decode] at h
    · obtain ⟨a,b,hq,hw⟩ := finish2_sound h
      subst q
      simp [LocalQuery.encode, hw]
  · obtain ⟨a,b,hq,hw⟩ := finish2_sound h
    subst q
    simp [LocalQuery.encode, hw]
  · obtain ⟨a,b,c,hq,hw⟩ := finish3_sound h
    subst q
    simp [LocalQuery.encode, hw]
  · obtain ⟨a,b,c,hq,hw⟩ := finish3_sound h
    subst q
    simp [LocalQuery.encode, hw]
  · simp [decode] at h

theorem encode_injective : Function.Injective LocalQuery.encode := by
  intro p q h
  have := congrArg decode h
  simpa using this

theorem mem_range_encode_iff (word : List Bool) :
    (∃ q : LocalQuery, q.encode = word) ↔ (decode word).isSome := by
  constructor
  · rintro ⟨q, rfl⟩
    simp
  · cases h : decode word with
    | none => simp [h]
    | some q =>
        intro _
        exact ⟨q, (decode_sound h).symm⟩

end RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
