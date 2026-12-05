module

public import Extensions.TC0Investigation.BoundaryVerification.Construction.CounterSoundness

@[expose] public section

/-! Completeness of the sequential signed counter. The invariant describes
completed fields followed by either an incomplete header or payload. -/
namespace RV.Extensions.TC0Investigation.BoundaryVerification.Construction

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

inductive CounterPrefix : List Bool → Int → Prop
  | boundary (xs : List Nat) : CounterPrefix (xs.flatMap encodeNat) 0
  | header (xs : List Nat) (k : Nat) (hk : 0 < k) :
      CounterPrefix (xs.flatMap encodeNat ++ List.replicate k true) k
  | payload (xs : List Nat) (k : Nat) (bs : List Bool) (hk : bs.length < k) :
      CounterPrefix (xs.flatMap encodeNat ++ (List.replicate k true ++ false :: bs))
        ((bs.length : Int) - k)

theorem counterPrefix_step {bits : List Bool} {s : Int} {b : Bool}
    (hi : CounterPrefix bits s) (hb : ¬ badCounterStep s b) :
    CounterPrefix (bits ++ [b]) (counterStep s b) := by
  cases hi with
  | boundary xs =>
      cases b with
      | false =>
          have hc := CounterPrefix.boundary (xs ++ [0])
          rw [List.flatMap_append, List.flatMap_singleton] at hc
          simpa [encodeNat, counterStep] using hc
      | true =>
          simpa [counterStep] using CounterPrefix.header xs 1 (by omega)
  | header xs k hk =>
      cases b with
      | false =>
          simpa [counterStep, List.append_assoc] using
            CounterPrefix.payload xs k [] hk
      | true =>
          have hl : List.replicate k true ++ [true] =
              List.replicate (k + 1) true := by simp [List.replicate_add]
          simpa [counterStep, List.append_assoc, ← hl] using
            CounterPrefix.header xs (k + 1) (by omega)
  | payload xs k bs hk =>
      have hs : (bs.length : Int) - k < 0 := by omega
      cases b with
      | false =>
          have hne : (bs.length : Int) - k ≠ -1 := by
            simpa [badCounterStep] using hb
          have hk' : (bs ++ [false]).length < k := by simp; omega
          have hstep : counterStep ((bs.length : Int) - k) false =
              (((bs ++ [false]).length : Nat) : Int) - k := by
            simp [counterStep, Nat.not_le.mpr hk]
            omega
          simpa only [hstep, List.append_assoc, List.cons_append] using
            CounterPrefix.payload xs k (bs ++ [false]) hk'
      | true =>
          by_cases he : bs.length + 1 = k
          · have hc : CanonicalPayload (bs ++ [true]) := Or.inr ⟨bs, rfl⟩
            obtain ⟨n, hn⟩ := (canonicalPayload_iff_bits _).mp hc
            have hnlen : n.bits.length = k := by rw [hn]; simp; omega
            have hstep : counterStep ((bs.length : Int) - k) true = 0 := by
              simp only [counterStep, ite_true]
              omega
            simpa [hstep, List.flatMap_append, encodeNat, hnlen, hn,
              List.append_assoc, he] using CounterPrefix.boundary (xs ++ [n])
          · have hk' : (bs ++ [true]).length < k := by simp; omega
            have hstep : counterStep ((bs.length : Int) - k) true =
                (((bs ++ [true]).length : Nat) : Int) - k := by simp [counterStep]; omega
            simpa only [hstep, List.append_assoc, List.cons_append] using
              CounterPrefix.payload xs k (bs ++ [true]) hk'

theorem counterPrefix_run {pre : List Bool} {s : Int} (bits : List Bool)
    (hi : CounterPrefix pre s) (hb : CounterNoBad s bits) :
    CounterPrefix (pre ++ bits) (bits.foldl counterStep s) := by
  induction bits generalizing pre s with
  | nil => simpa using hi
  | cons b bits ih =>
      obtain ⟨hhead, htail⟩ := hb
      have hstep := counterPrefix_step hi hhead
      simpa [List.append_assoc] using ih hstep htail

theorem counterPrefix_of_noBad (bits : List Bool)
    (hb : CounterNoBad 0 bits) : CounterPrefix bits (bits.foldl counterStep 0) := by
  simpa using counterPrefix_run bits (CounterPrefix.boundary []) hb

theorem counterPrefix_zero {bits : List Bool} {s : Int}
    (h : CounterPrefix bits s) (hs : s = 0) :
    ∃ xs : List Nat, bits = xs.flatMap encodeNat := by
  cases h with
  | boundary xs => exact ⟨xs, rfl⟩
  | header xs k hk => omega
  | payload xs k bs hk => omega

/-- The converse to the external workers' soundness construction. -/
theorem counter_complete {bits : List Bool}
    (hstate : bits.foldl counterStep 0 = 0) (hgood : CounterNoBad 0 bits) :
    ∃ xs : List Nat, bits = xs.flatMap encodeNat := by
  have hi := counterPrefix_of_noBad bits hgood
  rw [hstate] at hi
  exact counterPrefix_zero hi rfl

theorem counter_accepts_iff (bits : List Bool) :
    (bits.foldl counterStep 0 = 0 ∧ CounterNoBad 0 bits) ↔
      ∃ xs : List Nat, bits = xs.flatMap encodeNat := by
  constructor
  · rintro ⟨hs, hg⟩
    exact counter_complete hs hg
  · rintro ⟨xs, rfl⟩
    exact flatMap_encodeNat_counter_sound xs

/-- Exact counter characterization of every boundary in the original natural
stream, including out-of-bounds rejection. No circuit complexity is asserted. -/
theorem natStreamBoundary_iff_counter (bits : List Bool) (q : Nat) :
    NatStreamBoundary bits q ↔
      q ≤ bits.length ∧
        (bits.take q).foldl counterStep 0 = 0 ∧ CounterNoBad 0 (bits.take q) := by
  rw [natStreamBoundary_iff_take, ← counter_accepts_iff]

end RV.Extensions.TC0Investigation.BoundaryVerification.Construction
