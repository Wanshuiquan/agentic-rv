module
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryRun
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryFieldSemantics

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
open Classical RV.Extensions RV.Extensions.UniformTC0.Model CanonicalQueryFieldSemantics

 theorem payloadValid_cons_iff (b : Bool) {bits : List Bool} (h : bits ≠ []) :
    payloadValid (b::bits) ↔ payloadValid bits := by
  cases bits with
  | nil => contradiction
  | cons c bits => simp [payloadValid,List.getLast?_cons_cons]

 theorem scanPayload_iff (k : Nat) (input tail : List Bool) :
    scanPayload k input = some tail ↔
      ∃ bits, bits.length = k ∧ payloadValid bits ∧ input = bits ++ tail := by
  induction k generalizing input tail with
  | zero => simp [scanPayload,payloadValid]
  | succ k ih =>
    cases input with
    | nil =>
      constructor
      · simp [scanPayload]
      · rintro ⟨bits,hlen,hvalid,he⟩
        have : bits = [] := (List.append_eq_nil_iff.mp he.symm).1
        simp [this] at hlen
    | cons b input =>
      cases k with
      | zero =>
        constructor
        · intro h
          cases b with
          | false => simp [scanPayload] at h
          | true =>
            simp [scanPayload] at h
            exact ⟨[true],rfl,by simp [payloadValid],by simp [h]⟩
        · rintro ⟨bits,hlen,hvalid,he⟩
          obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hlen
          have hc : c = true := by simpa [payloadValid] using hvalid
          subst c
          simp only [List.singleton_append,List.cons.injEq] at he
          rcases he with ⟨rfl,rfl⟩
          rfl
      | succ k =>
        rw [scanPayload,ih]
        constructor
        · rintro ⟨bits,hlen,hvalid,he⟩
          have hn : bits ≠ [] := by intro hn; simp [hn] at hlen
          exact ⟨b::bits,by simp [hlen],(payloadValid_cons_iff b hn).mpr hvalid,by simp [he]⟩
        · rintro ⟨bits,hlen,hvalid,he⟩
          cases bits with
          | nil => simp at hlen
          | cons c bits =>
            simp only [List.cons_append,List.cons.injEq] at he
            rcases he with ⟨rfl,he⟩
            have hl : bits.length = k+1 := by simpa using hlen
            have hn : bits ≠ [] := by intro hn; simp [hn] at hl
            exact ⟨bits,hl,(payloadValid_cons_iff b hn).mp hvalid,he⟩

 theorem scanUnary_iff (word tail : List Bool) (k : Nat) :
    scanUnary word k = some tail ↔
      ∃ j rest, word = List.replicate j true ++ false::rest ∧
        scanPayload (k+j) rest = some tail := by
  induction word generalizing k with
  | nil => simp [scanUnary]
  | cons b word ih =>
    cases b with
    | false =>
      constructor
      · intro h; exact ⟨0,word,rfl,by simpa [scanUnary] using h⟩
      · rintro ⟨j,rest,he,h⟩
        cases j with
        | zero =>
          have hr : word = rest := by simpa using he
          subst rest
          simpa [scanUnary] using h
        | succ j => simp [List.replicate_succ] at he
    | true =>
      rw [scanUnary,ih]
      constructor
      · rintro ⟨j,rest,he,h⟩
        refine ⟨j+1,rest,?_,?_⟩
        · simp [List.replicate_succ,he]
        · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
      · rintro ⟨j,rest,he,h⟩
        cases j with
        | zero => simp at he
        | succ j =>
          refine ⟨j,rest,?_,?_⟩
          · simpa [List.replicate_succ] using he
          · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

 theorem scanField_iff (word tail : List Bool) :
    scanField word = some tail ↔ ∃ n, decodeField word = some (n,tail) := by
  rw [scanField,scanUnary_iff]
  constructor
  · rintro ⟨k,rest,hw,h⟩
    rw [Nat.zero_add,scanPayload_iff] at h
    rcases h with ⟨bits,hlen,hvalid,hr⟩
    refine ⟨Computability.decodeNat bits,(CanonicalQueryFieldSemantics.decodeField_iff _ _ _).mpr ?_⟩
    exact ⟨k,bits,by simpa [hr] using hw,hlen,hvalid,rfl⟩
  · rintro ⟨n,h⟩
    rcases (CanonicalQueryFieldSemantics.decodeField_iff _ _ _).mp h with ⟨k,bits,hw,hlen,hvalid,_⟩
    refine ⟨k,bits++tail,hw,?_⟩
    rw [Nat.zero_add,scanPayload_iff]
    exact ⟨bits,hlen,hvalid,rfl⟩

 theorem scanField_encodeField_append (n : Nat) (tail : List Bool) :
    scanField (LocalQuery.encodeField n ++ tail) = some tail :=
  (scanField_iff _ _).mpr ⟨n,decodeField_encodeField_append n tail⟩

 theorem scanField_sound {word tail : List Bool} (h : scanField word = some tail) :
    ∃ n, word = LocalQuery.encodeField n ++ tail := by
  obtain ⟨n,hn⟩ := (scanField_iff word tail).mp h
  exact ⟨n,decodeField_sound hn⟩

 theorem scanField_match_iff (P : List Bool → Bool) (word : List Bool) :
    (match scanField word with | some tail => P tail | none => false) = true ↔
      ∃ a tail, word = LocalQuery.encodeField a ++ tail ∧ P tail = true := by
  constructor
  · intro h
    cases hs : scanField word with
    | none => simp [hs] at h
    | some tail =>
      obtain ⟨a,ha⟩ := scanField_sound hs
      exact ⟨a,tail,ha,by simpa [hs] using h⟩
  · rintro ⟨a,tail,rfl,h⟩
    simpa only [scanField_encodeField_append] using h

 theorem fieldsOneAccept_iff (word : List Bool) :
    fieldsOneAccept word = true ↔ ∃ a, word = LocalQuery.encodeField a := by
  have h : fieldsOneAccept word = true ↔
      ∃ a tail, word = LocalQuery.encodeField a ++ tail ∧ finishAccept tail = true := by
    cases hs : scanField word <;>
      simpa [fieldsOneAccept,hs] using scanField_match_iff finishAccept word
  rw [h]
  simp [finishAccept]

 theorem fieldsTwoAccept_iff (word : List Bool) :
    fieldsTwoAccept word = true ↔
      ∃ a b, word = LocalQuery.encodeField a ++ LocalQuery.encodeField b := by
  have h : fieldsTwoAccept word = true ↔
      ∃ a tail, word = LocalQuery.encodeField a ++ tail ∧ fieldsOneAccept tail = true := by
    cases hs : scanField word <;>
      simpa [fieldsTwoAccept,hs] using scanField_match_iff fieldsOneAccept word
  rw [h]
  simp_rw [fieldsOneAccept_iff]
  constructor
  · rintro ⟨a,tail,hw,b,rfl⟩
    exact ⟨a,b,hw⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,LocalQuery.encodeField b,rfl,b,rfl⟩

 theorem fieldsThreeAccept_iff (word : List Bool) :
    fieldsThreeAccept word = true ↔
      ∃ a b c, word = LocalQuery.encodeField a ++
        LocalQuery.encodeField b ++ LocalQuery.encodeField c := by
  have h : fieldsThreeAccept word = true ↔
      ∃ a tail, word = LocalQuery.encodeField a ++ tail ∧ fieldsTwoAccept tail = true := by
    cases hs : scanField word <;>
      simpa [fieldsThreeAccept,hs] using scanField_match_iff fieldsTwoAccept word
  rw [h]
  simp_rw [fieldsTwoAccept_iff]
  constructor
  · rintro ⟨a,tail,hw,b,c,rfl⟩
    exact ⟨a,b,c,by simpa [List.append_assoc] using hw⟩
  · rintro ⟨a,b,c,rfl⟩
    exact ⟨a,LocalQuery.encodeField b ++ LocalQuery.encodeField c,
      List.append_assoc _ _ _,b,c,rfl⟩

 theorem fieldsTwoAccept_eq (word : List Bool) :
    fieldsTwoAccept word = decide
      (∃ a b, word = LocalQuery.encodeField a ++ LocalQuery.encodeField b) := by
  classical
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using fieldsTwoAccept_iff word)

 theorem fieldsThreeAccept_eq (word : List Bool) :
    fieldsThreeAccept word = decide
      (∃ a b c, word = LocalQuery.encodeField a ++ LocalQuery.encodeField b ++ LocalQuery.encodeField c) := by
  classical
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using fieldsThreeAccept_iff word)

end RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
