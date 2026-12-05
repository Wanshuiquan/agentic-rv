module

public import Extensions.TC0Investigation.TypedResearch20261126.Shared.Scanner

@[expose] public section

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Shared

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

theorem scan_numHead_replicate_true (negative : Bool) (width count k : Nat) :
    scan (List.replicate k true) (some (.numHead negative width, count)) =
      some (.numHead negative (width + k), count) := by
  induction k generalizing width with
  | zero => simp
  | succ k ih =>
      simp [List.replicate_succ, scanStep, ih]
      omega

theorem scan_denHead_replicate_true (width count k : Nat) :
    scan (List.replicate k true) (some (.denHead width, count)) =
      some (.denHead (width + k), count) := by
  induction k generalizing width with
  | zero => simp
  | succ k ih =>
      simp [List.replicate_succ, scanStep, ih]
      omega

/-- Payload interiors are arbitrary; canonicality is exactly the final one bit. -/
theorem scan_payload_append_true (denominator : Bool) (count : Nat)
    (pre : List Bool) :
    scan (pre ++ [true])
      (some (.payload denominator (pre.length + 1), count)) =
        finishPayload denominator count := by
  induction pre with
  | nil => simp [scanStep]
  | cons bit pre ih =>
      rw [List.cons_append, scan_cons]
      simp only [List.length_cons]
      have hlen : pre.length + 1 + 1 = pre.length + 2 := by omega
      rw [hlen]
      simp only [scanStep]
      simpa using ih

theorem scan_numField (negative : Bool) (magnitude count : Nat)
    (hzero : magnitude = 0 → negative = false) :
    scan (encodeNat magnitude) (some (.numHead negative 0, count)) =
      some (.denHead 0, count) := by
  rcases canonicalPayload_bits magnitude with hnil | ⟨pre, hpre⟩
  · have hm : magnitude = 0 := by
      apply bits_injective
      simpa using hnil
    subst magnitude
    have hn : negative = false := hzero rfl
    subst negative
    simp [encodeNat, scanStep]
  · have hlen : magnitude.bits.length = pre.length + 1 := by simp [hpre]
    rw [encodeNat, hpre]
    simp only [List.length_append, List.length_singleton]
    rw [scan_append, scan_numHead_replicate_true, scan_cons]
    simp only [Nat.zero_add, scanStep]
    simpa [finishPayload] using
      (scan_payload_append_true false count pre)

theorem scan_denField (denominator count : Nat) (hpositive : 0 < denominator) :
    scan (encodeNat denominator) (some (.denHead 0, count)) =
      some (.sign, count + 1) := by
  rcases canonicalPayload_bits denominator with hnil | ⟨pre, hpre⟩
  · have hd : denominator = 0 := by
      apply bits_injective
      simpa using hnil
    omega
  · have hlen : denominator.bits.length = pre.length + 1 := by simp [hpre]
    rw [encodeNat, hpre]
    simp only [List.length_append, List.length_singleton]
    rw [scan_append, scan_denHead_replicate_true, scan_cons]
    simp only [Nat.zero_add, scanStep]
    simpa [finishPayload] using
      (scan_payload_append_true true count pre)

theorem scan_binaryRat (q : BinaryRat) (count : Nat) :
    scan q.encode (some (.sign, count)) = some (.sign, count + 1) := by
  have hzero : q.numerator.natAbs = 0 → decide (q.numerator < 0) = false := by
    intro h
    have hn : q.numerator = 0 := Int.natAbs_eq_zero.mp h
    simp [hn]
  simp only [BinaryRat.encode, scan_append, scan_cons, scanStep, scan_nil]
  rw [scan_numField _ _ _ hzero, scan_denField _ _ q.positive]

/-- Every list of original typed rational encodings scans to its exact count. -/
theorem scan_flatMap_encode (rows : List BinaryRat) (count : Nat) :
    scan (rows.flatMap BinaryRat.encode) (some (.sign, count)) =
      some (.sign, count + rows.length) := by
  induction rows generalizing count with
  | nil => simp
  | cons q rows ih =>
      simp only [List.flatMap_cons, scan_append, scan_binaryRat,
        List.length_cons]
      rw [ih]
      congr 2
      omega

/-! ### Reverse direction -/

private def scanPayloadValue (pre : List Bool) : Nat :=
  decodeBits (pre ++ [true])

private lemma scanPayloadValue_bits (pre : List Bool) :
    (scanPayloadValue pre).bits = pre ++ [true] := by
  unfold scanPayloadValue
  exact bits_decodeBits_of_canonical (Or.inr ⟨pre, rfl⟩)

private lemma scanPayloadValue_ne_zero (pre : List Bool) :
    scanPayloadValue pre ≠ 0 := by
  intro h
  have hb := scanPayloadValue_bits pre
  rw [h] at hb
  cases pre with
  | nil => simp [Nat.bits] at hb
  | cons a pre => simp [Nat.bits] at hb

private lemma encodeNat_scanPayloadValue (pre : List Bool) :
    encodeNat (scanPayloadValue pre) =
      List.replicate (pre.length + 1) true ++ (false :: (pre ++ [true])) := by
  rw [encodeNat, scanPayloadValue_bits]
  simp [List.length_append]

private lemma scanPayloadTrue_to_sign_split
    (r count : Nat) (bits : List Bool) (K : Nat)
    (h : scan bits (some (.payload true (r + 1), count)) = some (.sign, K)) :
    ∃ pre tail : List Bool,
      pre.length = r ∧
      bits = (pre ++ [true]) ++ tail ∧
      scan tail (some (.sign, count + 1)) = some (.sign, K) := by
  induction r generalizing bits with
  | zero =>
      cases bits with
      | nil => simp [scan] at h
      | cons b rest =>
          cases b with
          | false => simp [scanStep] at h
          | true =>
              refine ⟨[], rest, rfl, ?_, ?_⟩
              · simp
              · simpa [scanStep, finishPayload] using h
  | succ r ih =>
      cases bits with
      | nil => simp [scan] at h
      | cons b rest =>
          have h' :
              scan rest (some (.payload true (r + 1), count)) = some (.sign, K) := by
            simpa [scanStep, finishPayload] using h
          rcases ih rest h' with ⟨pre, tail, hpre, hbits, htail⟩
          refine ⟨b :: pre, tail, ?_, ?_, htail⟩
          · simp [hpre]
          · simp [hbits]

private lemma scanDenHead_to_sign_split
    (w count : Nat) (bits : List Bool) (K : Nat)
    (h : scan bits (some (.denHead w, count)) = some (.sign, K)) :
    ∃ k : Nat, ∃ pre tail : List Bool,
      pre.length + 1 = w + k ∧
      bits = (List.replicate k true ++ (false :: (pre ++ [true]))) ++ tail ∧
      scan tail (some (.sign, count + 1)) = some (.sign, K) := by
  induction bits generalizing w with
  | nil => simp [scan] at h
  | cons b rest ih =>
      cases b with
      | true =>
          have h' :
              scan rest (some (.denHead (w + 1), count)) = some (.sign, K) := by
            simpa [scanStep, finishPayload] using h
          rcases ih (w + 1) h' with ⟨k, pre, tail, hlen, hbits, htail⟩
          refine ⟨k + 1, pre, tail, ?_, ?_, htail⟩
          · omega
          · simp [hbits, List.replicate_succ]
      | false =>
          cases w with
          | zero =>
              simp [scanStep] at h
          | succ w =>
              have h' :
                  scan rest (some (.payload true (w + 1), count)) = some (.sign, K) := by
                simpa [scanStep, finishPayload] using h
              rcases scanPayloadTrue_to_sign_split w count rest K h' with
                ⟨pre, tail, hpre, hbits, htail⟩
              refine ⟨0, pre, tail, ?_, ?_, htail⟩
              · omega
              · simp [hbits]

private lemma scanPayloadFalse_to_sign_split
    (r count : Nat) (bits : List Bool) (K : Nat)
    (h : scan bits (some (.payload false (r + 1), count)) = some (.sign, K)) :
    ∃ pre : List Bool, ∃ d : Nat, ∃ tail : List Bool,
      pre.length = r ∧ d ≠ 0 ∧
      bits = (pre ++ [true] ++ encodeNat d) ++ tail ∧
      scan tail (some (.sign, count + 1)) = some (.sign, K) := by
  induction r generalizing bits with
  | zero =>
      cases bits with
      | nil => simp [scan] at h
      | cons b rest =>
          cases b with
          | false => simp [scanStep] at h
          | true =>
              have hden :
                  scan rest (some (.denHead 0, count)) = some (.sign, K) := by
                simpa [scanStep, finishPayload] using h
              rcases scanDenHead_to_sign_split 0 count rest K hden with
                ⟨k, pre, tail, hlen, hbits, htail⟩
              let d : Nat := scanPayloadValue pre
              have hd : d ≠ 0 := by
                dsimp [d]
                exact scanPayloadValue_ne_zero pre
              have hk : k = pre.length + 1 := by omega
              have hrest : rest = encodeNat d ++ tail := by
                rw [hk] at hbits
                dsimp [d]
                rw [← encodeNat_scanPayloadValue pre] at hbits
                simpa [List.append_assoc] using hbits
              refine ⟨[], d, tail, rfl, hd, ?_, htail⟩
              · simp [hrest]
  | succ r ih =>
      cases bits with
      | nil => simp [scan] at h
      | cons b rest =>
          have h' :
              scan rest (some (.payload false (r + 1), count)) = some (.sign, K) := by
            simpa [scanStep, finishPayload] using h
          rcases ih rest h' with ⟨pre, d, tail, hpre, hd, hbits, htail⟩
          refine ⟨b :: pre, d, tail, ?_, hd, ?_, htail⟩
          · simp [hpre]
          · simp [hbits]

private lemma scanNumHead_to_sign_split
    (neg : Bool) (w count : Nat) (bits : List Bool) (K : Nat)
    (h : scan bits (some (.numHead neg w, count)) = some (.sign, K)) :
    ∃ k n d tail,
      n.bits.length = w + k ∧
      (neg = true → n ≠ 0) ∧
      d ≠ 0 ∧
      bits = (List.replicate k true ++ (false :: n.bits) ++ encodeNat d) ++ tail ∧
      scan tail (some (.sign, count + 1)) = some (.sign, K) := by
  induction bits generalizing w with
  | nil => simp [scan] at h
  | cons b rest ih =>
      cases b with
      | true =>
          have h' :
              scan rest (some (.numHead neg (w + 1), count)) = some (.sign, K) := by
            simpa [scanStep, finishPayload] using h
          rcases ih (w + 1) h' with ⟨k, n, d, tail, hlen, hneg, hd, hbits, htail⟩
          refine ⟨k + 1, n, d, tail, ?_, hneg, hd, ?_, htail⟩
          · omega
          · simp [hbits, List.replicate_succ]
      | false =>
          cases w with
          | zero =>
              cases neg with
              | true => simp [scanStep] at h
              | false =>
                  have hden :
                      scan rest (some (.denHead 0, count)) = some (.sign, K) := by
                    simpa [scanStep, finishPayload] using h
                  rcases scanDenHead_to_sign_split 0 count rest K hden with
                    ⟨k, pre, tail, hlen, hbits, htail⟩
                  let d : Nat := scanPayloadValue pre
                  have hd : d ≠ 0 := by
                    dsimp [d]
                    exact scanPayloadValue_ne_zero pre
                  have hk : k = pre.length + 1 := by omega
                  have hrest : rest = encodeNat d ++ tail := by
                    rw [hk] at hbits
                    dsimp [d]
                    rw [← encodeNat_scanPayloadValue pre] at hbits
                    simpa [List.append_assoc] using hbits
                  refine ⟨0, 0, d, tail, ?_, ?_, hd, ?_, htail⟩
                  · simp [Nat.bits]
                  · simp
                  · simp [hrest, Nat.bits]
          | succ w =>
              have h' :
                  scan rest (some (.payload false (w + 1), count)) = some (.sign, K) := by
                simpa [scanStep, finishPayload] using h
              rcases scanPayloadFalse_to_sign_split w count rest K h' with
                ⟨pre, d, tail, hpre, hd, hbits, htail⟩
              let n : Nat := scanPayloadValue pre
              have hnz : n ≠ 0 := by
                dsimp [n]
                exact scanPayloadValue_ne_zero pre
              have hnb : n.bits = pre ++ [true] := by
                dsimp [n]
                exact scanPayloadValue_bits pre
              have hnlen : n.bits.length = (w + 1) + 0 := by
                rw [hnb]
                simp [hpre]
              refine ⟨0, n, d, tail, ?_, ?_, hd, ?_, htail⟩
              · simpa using hnlen
              · intro _; exact hnz
              · simp [hbits, hnb, List.append_assoc]

def ScanSplitAtSign (bits : List Bool) (k K : Nat) : Prop :=
  (K = k ∧ bits = []) ∨
    ∃ q : BinaryRat, ∃ tail : List Bool, k < K ∧ bits = q.encode ++ tail ∧
      scan tail (some (.sign, k + 1)) = some (.sign, K)

private def scanCount : ScanState → Nat
  | none => 0
  | some (_, c) => c

private lemma scanStep_count_ge (s : ScanState) (b : Bool)
    (h : scanStep s b ≠ none) :
    scanCount s ≤ scanCount (scanStep s b) := by
  cases s with
  | none => exact (h rfl).elim
  | some p =>
      rcases p with ⟨st, c⟩
      cases st with
      | sign =>
          cases b <;> simp [scanStep, scanCount]
      | numHead neg w =>
          cases b with
          | true => simp [scanStep, scanCount]
          | false =>
              cases w with
              | zero =>
                  cases neg with
                  | false => simp [scanStep, scanCount]
                  | true => exact (h (by simp [scanStep])).elim
              | succ w => simp [scanStep, scanCount]
      | denHead w =>
          cases b with
          | true => simp [scanStep, scanCount]
          | false =>
              cases w with
              | zero => exact (h (by simp [scanStep])).elim
              | succ w => simp [scanStep, scanCount]
      | payload phase rem =>
          cases rem with
          | zero => exact (h (by simp [scanStep])).elim
          | succ rem =>
              cases rem with
              | zero =>
                  cases b with
                  | false => exact (h (by simp [scanStep])).elim
                  | true =>
                      by_cases hp : phase <;>
                        simp [scanStep, finishPayload, scanCount, hp]
              | succ rem => simp [scanStep, scanCount]

private lemma scan_count_ge
    (bits : List Bool) (s : ScanState) (t : RatState) (K : Nat)
    (h : scan bits s = some (t, K)) :
    scanCount s ≤ K := by
  induction bits generalizing s with
  | nil =>
      have hc : scanCount s = K := by
        simpa [scan, scanCount] using congrArg scanCount h
      omega
  | cons b rest ih =>
      have h' : scan rest (scanStep s b) = some (t, K) := by
        simpa [scan_cons] using h
      have hne : scanStep s b ≠ none := by
        intro hnone
        rw [hnone] at h'
        rw [scan_none] at h'
        cases h'
      have hstep := scanStep_count_ge s b hne
      have hrest := ih (scanStep s b) h'
      omega

private lemma scan_split_at_sign_aux
    (bits : List Bool) (k K : Nat)
    (h : scan bits (some (.sign, k)) = some (.sign, K)) :
    ScanSplitAtSign bits k K := by
  by_cases hK : K = k
  · cases bits with
    | nil => exact Or.inl ⟨hK, rfl⟩
    | cons b rest =>
        exfalso
        have h' :
            scan rest (some (RatState.numHead b 0, k)) = some (.sign, K) := by
          simpa [scanStep, finishPayload] using h
        rcases scanNumHead_to_sign_split b 0 k rest K h' with
          ⟨rlen, n, d, tail, hnlen, hneg, hd, hbits, htail⟩
        rw [hK] at htail
        have hge := scan_count_ge tail (some (.sign, k + 1)) (RatState.sign) k htail
        simp [scanCount] at hge
  · have hle : k ≤ K := by
      have hge := scan_count_ge bits (some (.sign, k)) (RatState.sign) K h
      simpa [scanCount] using hge
    have hlt : k < K := by omega
    cases bits with
    | nil =>
        exfalso
        have hsome : some (RatState.sign, k) = some (RatState.sign, K) := by
          simpa [scan] using h
        have hk : k = K := by simpa using hsome
        omega
    | cons b rest =>
        have h' :
            scan rest (some (RatState.numHead b 0, k)) = some (.sign, K) := by
          simpa [scanStep, finishPayload] using h
        rcases scanNumHead_to_sign_split b 0 k rest K h' with
          ⟨rlen, n, d, tail, hnlen, hneg, hd, hbits, htail⟩
        have hdpos : 0 < d := Nat.pos_of_ne_zero hd
        let numerator : Int :=
          match b with
          | false => Int.ofNat n
          | true =>
              match n with
              | 0 => 0
              | m + 1 => Int.negSucc m
        let q : BinaryRat :=
          { numerator := numerator, denominator := d, positive := hdpos }
        have hq : q.encode = b :: (encodeNat n ++ encodeNat d) := by
          cases b with
          | false => simp [q, numerator, BinaryRat.encode]
          | true =>
              have hnz : n ≠ 0 := hneg rfl
              cases n with
              | zero => contradiction
              | succ m => simp [q, numerator, BinaryRat.encode]
        have hrlen : rlen = n.bits.length := by omega
        have hrest : rest = (encodeNat n ++ encodeNat d) ++ tail := by
          rw [hrlen] at hbits
          have henc : encodeNat n =
              List.replicate n.bits.length true ++ (false :: n.bits) := rfl
          rw [← henc] at hbits
          simpa [List.append_assoc] using hbits
        refine Or.inr ⟨q, tail, hlt, ?_, htail⟩
        rw [hrest, hq]
        simp

theorem scan_split_at_sign
    (bits : List Bool) (k K : Nat)
    (h : scan bits (some (.sign, k)) = some (.sign, K)) :
    ScanSplitAtSign bits k K :=
  scan_split_at_sign_aux bits k K h

private theorem scan_rows_aux (d : Nat) :
    ∀ (bits : List Bool) (k K : Nat),
      K = k + d →
      scan bits (some (.sign, k)) = some (.sign, K) →
      ∃ rows : List BinaryRat,
        rows.length + k = K ∧
        bits = rows.flatMap BinaryRat.encode := by
  induction d with
  | zero =>
      intro bits k K hK h
      rcases scan_split_at_sign bits k K h with ⟨hEq, hbits⟩ | ⟨q, tail, hlt, hbits, htail⟩
      · refine ⟨[], ?_, ?_⟩
        · simp [hEq]
        · simpa [hbits]
      · exfalso
        omega
  | succ d ih =>
      intro bits k K hK h
      rcases scan_split_at_sign bits k K h with ⟨hEq, hbits⟩ | ⟨q, tail, hlt, hbits, htail⟩
      · exfalso
        omega
      · have hK' : K = (k + 1) + d := by omega
        rcases ih tail (k + 1) K hK' htail with ⟨rows, hlen, hflat⟩
        refine ⟨q :: rows, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · rw [hbits, hflat]
          rfl

theorem scan_rat_converse
    (bits : List Bool) (K : Nat)
    (h : scan bits (some (.sign, 0)) = some (.sign, K)) :
    ∃ rows : List BinaryRat,
      rows.length = K ∧
      rows.flatMap BinaryRat.encode = bits := by
  rcases scan_rows_aux K bits 0 K (by omega) h with ⟨rows, hlen, hflat⟩
  exact ⟨rows, by simpa using hlen, hflat.symm⟩


/-- Exact codec theorem for the unchanged list of rational fields. -/
theorem scan_iff_flatMap_encode (bits : List Bool) (K : Nat) :
    scan bits (some (.sign, 0)) = some (.sign, K) ↔
      ∃ rows : List BinaryRat,
        rows.length = K ∧ rows.flatMap BinaryRat.encode = bits := by
  constructor
  · exact scan_rat_converse bits K
  · rintro ⟨rows, hlen, rfl⟩
    simpa [hlen] using scan_flatMap_encode rows 0


/-- The same exact codec theorem with the input equality oriented for payload
clients. -/
theorem scan_iff_exists_rows (bits : List Bool) (count : Nat) :
    scan bits (some (.sign, 0)) = some (.sign, count) ↔
      ∃ rows : List BinaryRat,
        rows.length = count ∧ bits = rows.flatMap BinaryRat.encode := by
  rw [scan_iff_flatMap_encode]
  constructor <;> rintro ⟨rows, hlen, hbits⟩
  · exact ⟨rows, hlen, hbits.symm⟩
  · exact ⟨rows, hlen, hbits.symm⟩

end RV.Extensions.TC0Investigation.TypedResearch20261126.Shared
