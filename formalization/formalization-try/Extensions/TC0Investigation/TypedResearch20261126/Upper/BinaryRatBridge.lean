module

public import Extensions.TC0Investigation.TypedResearch20261126.Upper.CanonicalNatBridge
public import Extensions.TC0Investigation.BoundaryVerification.Sequential.BinaryRatParser

@[expose] public section

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Upper

open RV.Extensions
open RV.Extensions.TC0Investigation.DirectParsing
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential


private lemma encodeNat_length_local (n : Nat) :
    (encodeNat n).length = 2 * n.bits.length + 1 := by
  simp [encodeNat]
  omega

private lemma natAbs_signedMagnitude (s : Bool) (n : Nat) :
    (signedMagnitude s n).natAbs = n := by
  cases s <;> simp [signedMagnitude]

private lemma decide_signedMagnitude_neg (s : Bool) (n : Nat)
    (hs : s = true → 0 < n) :
    decide (signedMagnitude s n < 0) = s := by
  cases s with
  | false =>
      have h : ¬ signedMagnitude false n < 0 := by
        have hnInt : (0 : Int) ≤ (n : Int) := by
          exact_mod_cast Nat.zero_le n
        have : ¬ (n : Int) < 0 := by omega
        simpa [signedMagnitude] using this
      simp [h]
  | true =>
      have hn : 0 < n := hs rfl
      have hnInt : (0 : Int) < (n : Int) := by
        exact_mod_cast hn
      have hlt : -(n : Int) < 0 := by omega
      have h : signedMagnitude true n < 0 := by
        simpa [signedMagnitude] using hlt
      simp [h]

private lemma bits_eq_nil_of_length_eq_zero {n : Nat}
    (h : n.bits.length = 0) : n.bits = [] := by
  cases hbits : n.bits with
  | nil => rfl
  | cons b bs =>
      have hlen : bs.length + 1 = 0 := by
        simpa [hbits] using h
      omega

private lemma bits_length_pos_of_pos {n : Nat} (hn : 0 < n) :
    0 < n.bits.length := by
  by_contra h
  have hlen0 : n.bits.length = 0 := by omega
  have hbitsnil : n.bits = [] := bits_eq_nil_of_length_eq_zero hlen0
  have hn0 : n = 0 := by
    apply bits_injective
    simpa using hbitsnil
  omega

private lemma pos_of_bits_length_eq {n k : Nat}
    (h : n.bits.length = k) (hk : 0 < k) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    have hzero : (0 : Nat).bits.length = 0 := by simp [Nat.bits]
    omega
  · exact hn

private lemma ofFn_drop_bitAt {N : Nat} (x : Fin N → Bool) {i : Nat}
    (hi : i < N) :
    (List.ofFn x).drop i = bitAt x i :: (List.ofFn x).drop (i + 1) := by
  have hlen : i < (List.ofFn x).length := by simpa using hi
  rw [List.drop_eq_getElem_cons hlen]
  congr 1
  simp [bitAt, hi]

theorem canonicalBinaryRatEdge_iff
    {N p q : Nat} (x : Fin N → Bool) (hqN : q ≤ N) :
    CanonicalBinaryRatEdge x p q ↔
      ∃ r : BinaryRat,
        (List.ofFn x).drop p = r.encode ++ (List.ofFn x).drop q := by
  constructor
  · rintro ⟨k, l, hcand⟩
    rcases hcand with ⟨hlpos, hq, hz, hnum, hden⟩

    let L := List.ofFn x

    obtain ⟨n, hnlen, hdropNum⟩ :=
      (canonicalNatShape_iff_exists_encodeNat_segment x).1 hnum
    obtain ⟨m, hmlen, hdropDen⟩ :=
      (canonicalNatShape_iff_exists_encodeNat_segment x).1 hden

    have hdropNum' :
        L.drop (p + 1) =
          encodeNat n ++ L.drop ((p + 1) + 2 * (k : Nat) + 1) := by
      simpa [L] using hdropNum

    have hdropDen' :
        L.drop (p + 2 * (k : Nat) + 2) =
          encodeNat m ++
            L.drop ((p + 2 * (k : Nat) + 2) + 2 * (l : Nat) + 1) := by
      simpa [L] using hdropDen

    have hmpos : 0 < m := pos_of_bits_length_eq hmlen hlpos

    let s := bitAt x p

    have hs : s = true → 0 < n := by
      intro hs
      by_contra hnpos
      have hn0 : n = 0 := by omega
      subst n
      have hk0 : (k : Nat) = 0 := by
        simpa [Nat.bits] using hnlen.symm
      have hbitsFalse : bitAt x p = false := hz hk0
      have hsFalse : s = false := by simpa [s] using hbitsFalse
      rw [hsFalse] at hs
      cases hs

    let r : BinaryRat :=
      { numerator := signedMagnitude s n
        denominator := m
        positive := hmpos }

    have hsigneq :
        decide (signedMagnitude s n < 0) = s :=
      decide_signedMagnitude_neg s n hs

    have hnatAbs :
        (signedMagnitude s n).natAbs = n :=
      natAbs_signedMagnitude s n

    have hpN : p < N := by
      have hbound : p + 1 + (2 * (k : Nat) + 1) ≤ N := hnum.1
      omega

    have hdropP : L.drop p = bitAt x p :: L.drop (p + 1) := by
      simpa [L] using ofFn_drop_bitAt x hpN

    have hnumIndex :
        (p + 1) + 2 * (k : Nat) + 1 =
          p + 2 * (k : Nat) + 2 := by
      omega

    have hdenIndex :
        (p + 2 * (k : Nat) + 2) + 2 * (l : Nat) + 1 = q := by
      omega

    refine ⟨r, ?_⟩
    change L.drop p = r.encode ++ L.drop q

    calc
      L.drop p = bitAt x p :: L.drop (p + 1) := hdropP
      _ = bitAt x p ::
            (encodeNat n ++ L.drop (p + 2 * (k : Nat) + 2)) := by
        rw [hdropNum', hnumIndex]
      _ = bitAt x p ::
            (encodeNat n ++ (encodeNat m ++ L.drop q)) := by
        rw [hdropDen', hdenIndex]
      _ = r.encode ++ L.drop q := by
        dsimp [r, BinaryRat.encode]
        rw [hsigneq, hnatAbs]
        simp [s, List.append_assoc]

  · rintro ⟨r, hEq⟩

    let L := List.ofFn x
    let k := r.numerator.natAbs.bits.length
    let l := r.denominator.bits.length
    let sign := decide (r.numerator < 0)

    have hEq' :
        L.drop p =
          sign ::
            (encodeNat r.numerator.natAbs ++
              (encodeNat r.denominator ++ L.drop q)) := by
      simpa [L, sign, BinaryRat.encode, List.append_assoc] using hEq

    have hrencLen : r.encode.length = 2 * k + 2 * l + 3 := by
      simp [BinaryRat.encode, encodeNat_length_local, k, l]
      omega

    have hlenEq :
        N - p = (2 * k + 2 * l + 3) + (N - q) := by
      have hlen := congrArg (fun t : List Bool => t.length) hEq
      simpa [L, hrencLen, List.length_drop, List.length_append] using hlen

    have hApos : 0 < 2 * k + 2 * l + 3 := by omega

    have hsubpos : 0 < N - p := by
      rw [hlenEq]
      omega

    have hp_lt_N : p < N := Nat.sub_pos_iff_lt.mp hsubpos

    have hqeq : q = p + 2 * k + 2 * l + 3 := by
      omega

    have hdrop1 :
        L.drop (p + 1) =
          encodeNat r.numerator.natAbs ++
            (encodeNat r.denominator ++ L.drop q) := by
      have h := congrArg (fun t : List Bool => t.drop 1) hEq'
      simpa [List.drop_drop] using h

    have hlenPrefix :
        2 * k + 1 = (encodeNat r.numerator.natAbs).length := by
      simp [k, encodeNat_length_local]

    have hdropPrefix :
        L.drop (p + 2 * k + 2) =
          encodeNat r.denominator ++ L.drop q := by
      have h := congrArg (fun t : List Bool => t.drop (2 * k + 1)) hdrop1

      have hleft :
          (L.drop (p + 1)).drop (2 * k + 1) =
            L.drop (p + 2 * k + 2) := by
        rw [List.drop_drop]
        congr 1
        omega

      have hright :
          (encodeNat r.numerator.natAbs ++
              (encodeNat r.denominator ++ L.drop q)).drop
              (2 * k + 1) =
            encodeNat r.denominator ++ L.drop q := by
        rw [hlenPrefix]
        simp

      rw [hleft, hright] at h
      exact h

    have hnumseg :
        L.drop (p + 1) =
          encodeNat r.numerator.natAbs ++
            L.drop ((p + 1) + 2 * k + 1) := by
      have hidx : p + 2 * k + 2 = (p + 1) + 2 * k + 1 := by omega
      calc
        L.drop (p + 1) =
            encodeNat r.numerator.natAbs ++
              (encodeNat r.denominator ++ L.drop q) := hdrop1
        _ = encodeNat r.numerator.natAbs ++
              L.drop (p + 2 * k + 2) := by
          rw [← hdropPrefix]
        _ = encodeNat r.numerator.natAbs ++
              L.drop ((p + 1) + 2 * k + 1) := by
          rw [hidx]

    have hshapeNum : CanonicalNatShape x (p + 1) k :=
      (canonicalNatShape_iff_exists_encodeNat_segment x).2
        ⟨r.numerator.natAbs, rfl, hnumseg⟩

    have hidxDen : q = (p + 2 * k + 2) + 2 * l + 1 := by omega

    have hdenseg :
        L.drop (p + 2 * k + 2) =
          encodeNat r.denominator ++
            L.drop ((p + 2 * k + 2) + 2 * l + 1) := by
      rw [hdropPrefix, hidxDen]

    have hshapeDen : CanonicalNatShape x (p + 2 * k + 2) l :=
      (canonicalNatShape_iff_exists_encodeNat_segment x).2
        ⟨r.denominator, rfl, hdenseg⟩

    have hdropP : L.drop p = bitAt x p :: L.drop (p + 1) := by
      simpa [L] using ofFn_drop_bitAt x hp_lt_N

    have hhead : bitAt x p = sign := by
      have hcons : L.drop p =
          sign ::
            (encodeNat r.numerator.natAbs ++
              (encodeNat r.denominator ++ L.drop q)) := hEq'
      rw [hdropP] at hcons
      injection hcons with hhead _

    have hzero : k = 0 → bitAt x p = false := by
      intro hk0
      have hbitslen0 : r.numerator.natAbs.bits.length = 0 := by
        simpa [k] using hk0
      have hbitsnil : r.numerator.natAbs.bits = [] :=
        bits_eq_nil_of_length_eq_zero hbitslen0
      have habs0 : r.numerator.natAbs = 0 := by
        apply bits_injective
        simpa using hbitsnil
      have hnum0 : r.numerator = 0 :=
        Int.natAbs_eq_zero.mp habs0
      have hnotneg : ¬ r.numerator < 0 := by
        rw [hnum0]
        norm_num
      have hsignfalse : sign = false := by
        simp [sign, hnotneg]
      calc
        bitAt x p = sign := hhead
        _ = false := hsignfalse

    have hlpos : 0 < l := by
      simpa [l] using bits_length_pos_of_pos r.positive

    have hkN : k ≤ N := by omega
    have hlN : l ≤ N := by omega

    let kf : Fin (N + 1) := ⟨k, by omega⟩
    let lf : Fin (N + 1) := ⟨l, by omega⟩

    refine ⟨kf, lf, ?_⟩
    simpa [kf, lf] using
      (show CanonicalBinaryRatCandidate x p q k l from
        ⟨hlpos, hqeq, hzero, hshapeNum, hshapeDen⟩)

theorem canonicalBinaryRatEdge_iff_of_bounds
    {N p q : Nat} (x : Fin N → Bool) (hpN : p ≤ N) (hqN : q ≤ N) :
    CanonicalBinaryRatEdge x p q ↔
      ∃ r : BinaryRat,
        (List.ofFn x).drop p = r.encode ++ (List.ofFn x).drop q :=
  canonicalBinaryRatEdge_iff x hqN


/-- The total language of exactly one unchanged `BinaryRat.encode` word. -/
def BinaryRatLanguage (bits : List Bool) : Prop :=
  ∃ r : BinaryRat, r.encode = bits

/-- Exact malformed-rejecting recognition of one typed rational field is in
the target nonuniform threshold-formula model. -/
theorem binaryRatLanguage_inNonuniformTC0 :
    InNonuniformTC0 BinaryRatLanguage := by
  refine ⟨9, 3, 25, by omega, ?_⟩
  intro N
  refine ⟨binaryRatEdgeCircuit N 0 N,
    depth_binaryRatEdgeCircuit_le N 0 N, ?_, ?_⟩
  · calc
      (binaryRatEdgeCircuit N 0 N).size ≤
          1 + (N + 1) * (1 + (N + 1) * (2 * N + 22)) :=
        size_binaryRatEdgeCircuit_le N 0 N
      _ ≤ 25 * (N + 1) ^ 3 := by
        rw [show 25 * (N + 1) ^ 3 =
          (1 + (N + 1) * (1 + (N + 1) * (2 * N + 22))) +
            (23 * N ^ 3 + 49 * N ^ 2 + 28 * N + 1) by ring]
        omega
  · intro x
    rw [eval_binaryRatEdgeCircuit, canonicalBinaryRatEdge_iff x (Nat.le_refl N)]
    have hdrop : (List.ofFn x).drop N = [] := by
      simpa using (List.drop_length (l := List.ofFn x))
    rw [hdrop]
    simp [BinaryRatLanguage, eq_comm]

end RV.Extensions.TC0Investigation.TypedResearch20261126.Upper
