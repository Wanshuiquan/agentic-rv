module

public import Extensions.TC0Investigation.BoundaryVerification.Contract

@[expose] public section

/-! An executable parser for homogeneous canonical natural fields.
Correctness here makes no claim about parallel circuit complexity. -/
namespace RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification

/-- Parse at most `fuel` fields, accepting only exact end of input. -/
def parseNatStream : Nat → List Bool → Option (List Nat)
  | 0, bits => if bits = [] then some [] else none
  | fuel + 1, bits =>
      if bits = [] then some [] else
        match decodeNatPrefixChecked bits with
        | none => none
        | some (n, tail) => (parseNatStream fuel tail).map (n :: ·)

theorem parseNatStream_sound {fuel : Nat} {bits : List Bool} {xs : List Nat}
    (h : parseNatStream fuel bits = some xs) :
    bits = xs.flatMap encodeNat ∧ xs.length ≤ fuel := by
  induction fuel generalizing bits xs with
  | zero =>
      simp only [parseNatStream] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst xs
        simp_all
      · contradiction
  | succ fuel ih =>
      simp only [parseNatStream] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst xs
        simp_all
      · cases hd : decodeNatPrefixChecked bits with
        | none => simp [hd] at h
        | some pair =>
          obtain ⟨n, tail⟩ := pair
          simp only [hd] at h
          cases ht : parseNatStream fuel tail with
          | none => simp [ht] at h
          | some ys =>
            simp only [ht, Option.map_some, Option.some.injEq] at h
            subst xs
            obtain ⟨hbits, hlen⟩ := ih ht
            constructor
            · simpa [List.flatMap_cons, hbits] using decodeNatPrefixChecked_sound hd
            · simpa using Nat.succ_le_succ hlen

theorem parseNatStream_complete (xs : List Nat) (fuel : Nat)
    (h : xs.length ≤ fuel) :
    parseNatStream fuel (xs.flatMap encodeNat) = some xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> simp [parseNatStream]
  | cons n xs ih =>
      cases fuel with
      | zero => simp at h
      | succ fuel =>
          have hlen : xs.length ≤ fuel := by simpa using h
          have hne : encodeNat n ++ xs.flatMap encodeNat ≠ [] := by
            intro he
            have he' := congrArg List.length he
            have := encodeNat_length_pos n
            simp only [List.length_append, List.length_nil] at he'
            omega
          simp [List.flatMap_cons, parseNatStream, hne, ih fuel hlen]

theorem length_le_encodedLength (xs : List Nat) :
    xs.length ≤ (xs.flatMap encodeNat).length := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    have := encodeNat_length_pos n
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

/-- Sufficient fuel is measured in input bits, not numerical field values. -/
theorem parseNatStream_iff {bits : List Bool} {xs : List Nat} :
    parseNatStream bits.length bits = some xs ↔ bits = xs.flatMap encodeNat := by
  constructor
  · exact fun h => (parseNatStream_sound h).1
  · intro h
    subst bits
    exact parseNatStream_complete xs _ (length_le_encodedLength xs)

/-- Prefix semantics includes a separate bound: taking beyond the end must
not make a nonexistent position look like a valid boundary. -/
theorem natStreamBoundary_iff_take {bits : List Bool} {q : Nat} :
    NatStreamBoundary bits q ↔
      q ≤ bits.length ∧ ∃ xs : List Nat, bits.take q = xs.flatMap encodeNat := by
  constructor
  · intro h
    obtain ⟨xs, suffix, hbits, hq⟩ := natStreamBoundary_iff_prefix.mp h
    refine ⟨?_, xs, ?_⟩
    · simp only [hbits, List.length_append, hq]
      omega
    · rw [hbits, hq]
      simp
  · rintro ⟨hq, xs, hx⟩
    apply natStreamBoundary_iff_prefix.mpr
    refine ⟨xs, bits.drop q, ?_, ?_⟩
    · rw [← hx]
      exact (List.take_append_drop q bits).symm
    · have hlen := congrArg List.length hx
      simpa [List.length_take, Nat.min_eq_left hq] using hlen

/-- Executable exact boundary test. This is a sequential implementation;
its recursion is not a constant-depth circuit construction. -/
def checkNatStreamBoundary (bits : List Bool) (q : Nat) : Bool :=
  decide (q ≤ bits.length) &&
    (parseNatStream (bits.take q).length (bits.take q)).isSome

theorem checkNatStreamBoundary_correct (bits : List Bool) (q : Nat) :
    checkNatStreamBoundary bits q = true ↔ NatStreamBoundary bits q := by
  rw [natStreamBoundary_iff_take]
  simp only [checkNatStreamBoundary, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hq, hparse⟩
    cases hp : parseNatStream (bits.take q).length (bits.take q) with
    | none => rw [hp] at hparse; contradiction
    | some xs => exact ⟨hq, xs, parseNatStream_iff.mp hp⟩
  · rintro ⟨hq, xs, hx⟩
    exact ⟨hq, by rw [parseNatStream_iff.mpr hx]; rfl⟩

end RV.Extensions.TC0Investigation.BoundaryVerification.Sequential
