module

public import Extensions.TC0Investigation.TypedResearch20261126.Upper.BinaryRatShapeCircuit
public import Extensions.TC0Investigation.BoundaryVerification.Sequential.CanonicalBits

@[expose] public section

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Upper

open RV.Extensions
open RV.Extensions.TC0Investigation.DirectParsing
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

/-- A bounded slice of an input tuple is the tuple of the corresponding
`bitAt` values. -/
theorem take_drop_ofFn_eq_bitAt {N p m : Nat} (x : Fin N → Bool)
    (h : p + m ≤ N) :
    ((List.ofFn x).drop p).take m =
      List.ofFn (fun j : Fin m => bitAt x (p + j)) := by
  apply List.ext_getElem
  · simp
    omega
  · intro i hi₁ hi₂
    have hip : p + i < N := by
      simp only [List.length_take, List.length_drop, List.length_ofFn] at hi₁
      omega
    simp [bitAt, hip]

/-- Split a bounded tuple slice at a statically selected endpoint. -/
theorem drop_ofFn_eq_segment_append {N p m : Nat} (x : Fin N → Bool)
    (h : p + m ≤ N) :
    (List.ofFn x).drop p =
      List.ofFn (fun j : Fin m => bitAt x (p + j)) ++
        (List.ofFn x).drop (p + m) := by
  rw [← take_drop_ofFn_eq_bitAt x h]
  simpa [List.drop_drop, Nat.add_comm] using
    List.take_append_drop m ((List.ofFn x).drop p)


/-- The payload selected by a candidate local natural field. -/
def natPayload {N : Nat} (x : Fin N → Bool) (p k : Nat) : List Bool :=
  List.ofFn (fun j : Fin k => bitAt x (p + k + 1 + j))

theorem natPayload_length {N : Nat} (x : Fin N → Bool) (p k : Nat) :
    (natPayload x p k).length = k := by simp [natPayload]

/-- The last-bit condition in `CanonicalNatShape` is exactly canonicality of
the extracted little-endian payload. -/
theorem canonicalPayload_natPayload_of_shape {N p k : Nat} (x : Fin N → Bool)
    (h : CanonicalNatShape x p k) :
    CanonicalPayload (natPayload x p k) := by
  rcases h with ⟨_hbound, _hheader, _hdelimiter, hlast⟩
  cases k with
  | zero =>
      left
      simp [natPayload]
  | succ k =>
      right
      let f : Fin (k + 1) → Bool :=
        fun j => bitAt x (p + (k + 1) + 1 + j)
      have hfLast : f (Fin.last k) = true := by
        change bitAt x (p + (k + 1) + 1 + k) = true
        rw [show p + (k + 1) + 1 + k = p + 2 * (k + 1) by omega]
        exact hlast.resolve_left (Nat.succ_ne_zero k)
      refine ⟨List.ofFn (fun j : Fin k => f (Fin.castSucc j)), ?_⟩
      rw [show natPayload x p (k + 1) = List.ofFn f by rfl,
        List.ofFn_succ']
      simp [hfLast]

/-- A pointwise canonical shape reconstructs an actual canonical natural
prefix in the unchanged encoder. -/
theorem canonicalNatShape_to_encodeNat_segment {N p k : Nat}
    (x : Fin N → Bool) (h : CanonicalNatShape x p k) :
    ∃ n : Nat, n.bits.length = k ∧
      (List.ofFn x).drop p =
        encodeNat n ++ (List.ofFn x).drop (p + 2 * k + 1) := by
  rcases h with ⟨hbound, hheader, hdelimiter, hlast⟩
  let payload := natPayload x p k
  have hcanonical : CanonicalPayload payload :=
    canonicalPayload_natPayload_of_shape x
      ⟨hbound, hheader, hdelimiter, hlast⟩
  let n := decodeBits payload
  have hbits : n.bits = payload := bits_decodeBits_of_canonical hcanonical
  have hnlen : n.bits.length = k := by
    rw [hbits]
    simp [payload, natPayload]
  have hp_k : p + k ≤ N := by omega
  have hp_k_one : p + k + 1 ≤ N := by omega
  have hp_two_k_one : p + k + 1 + k ≤ N := by omega
  have hheadSplit := drop_ofFn_eq_segment_append x hp_k
  have hdelimiterSplit := drop_ofFn_eq_segment_append x hp_k_one
  have hpayloadSplit := drop_ofFn_eq_segment_append x hp_two_k_one
  have hhead :
      List.ofFn (fun j : Fin k => bitAt x (p + j)) =
        List.replicate k true := by
    rw [← List.ofFn_const]
    congr 1
    funext j
    exact hheader j
  have hdelimiterList :
      List.ofFn (fun j : Fin 1 => bitAt x (p + k + j)) = [false] := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      have hi : i = 0 := by simp at hi₂; omega
      subst i
      simpa using hdelimiter
  refine ⟨n, hnlen, ?_⟩
  rw [encodeNat, hnlen, hbits]
  calc
    (List.ofFn x).drop p =
        List.ofFn (fun j : Fin k => bitAt x (p + j)) ++
          (List.ofFn x).drop (p + k) := hheadSplit
    _ = List.replicate k true ++ (List.ofFn x).drop (p + k) := by rw [hhead]
    _ = List.replicate k true ++
        (List.ofFn (fun j : Fin 1 => bitAt x (p + k + j)) ++
          (List.ofFn x).drop (p + k + 1)) := by rw [hdelimiterSplit]
    _ = List.replicate k true ++ false ::
        (List.ofFn x).drop (p + k + 1) := by rw [hdelimiterList]; rfl
    _ = List.replicate k true ++ false ::
        (payload ++ (List.ofFn x).drop (p + k + 1 + k)) := by
          rw [show payload =
            List.ofFn (fun j : Fin k => bitAt x (p + k + 1 + j)) by rfl,
            hpayloadSplit]
    _ = (List.replicate k true ++ false :: payload) ++
        (List.ofFn x).drop (p + 2 * k + 1) := by
          rw [show p + k + 1 + k = p + 2 * k + 1 by omega]
          simp [List.append_assoc]


/-- Conversely, an actual canonical encoder prefix satisfies the pointwise
shape checker.  This direction also derives the in-bounds condition from the
exact tail equation, so overlong candidates cannot be accepted via `drop`. -/
theorem encodeNat_segment_to_canonicalNatShape {N p k n : Nat}
    (x : Fin N → Bool) (hn : n.bits.length = k)
    (hencode : (List.ofFn x).drop p =
      encodeNat n ++ (List.ofFn x).drop (p + 2 * k + 1)) :
    CanonicalNatShape x p k := by
  have hlen := congrArg List.length hencode
  simp only [List.length_drop, List.length_ofFn, List.length_append,
    encodeNat_length] at hlen
  rw [hn] at hlen
  have hbound : p + (2 * k + 1) ≤ N := by omega
  have htake := congrArg (List.take (2 * k + 1)) hencode
  have hcodeLength : (encodeNat n).length = 2 * k + 1 := by
    simp [encodeNat_length, hn]
  have hsegment :
      List.ofFn (fun j : Fin (2 * k + 1) => bitAt x (p + j)) =
        encodeNat n := by
    rw [← take_drop_ofFn_eq_bitAt x hbound]
    simpa [hcodeLength] using htake
  refine ⟨hbound, ?_, ?_, ?_⟩
  · intro j
    have hj := congrArg (fun ys : List Bool => ys[j.val]?) hsegment
    rw [List.getElem?_ofFn] at hj
    have hjlt : j.val ≤ 2 * k := by omega
    simp [List.getElem?_append, encodeNat, hn, j.isLt, hjlt] at hj
    exact hj
  · have hj := congrArg (fun ys : List Bool => ys[k]?) hsegment
    rw [List.getElem?_ofFn] at hj
    simp [encodeNat, hn] at hj
    exact hj.2
  · by_cases hk : k = 0
    · exact Or.inl hk
    · right
      rcases canonicalPayload_bits n with hzero | ⟨pre, hpre⟩
      · have : k = 0 := by simpa [hzero] using hn.symm
        contradiction
      · have hprelen : pre.length + 1 = k := by
          simpa [hpre] using hn
        have hj := congrArg (fun ys : List Bool => ys[2 * k]?) hsegment
        rw [List.getElem?_ofFn] at hj
        have hnot : ¬2 * k < k := by omega
        have hsub : 2 * k - k = k := by omega
        simp [List.getElem?_append, encodeNat, hpre, hprelen, hnot, hsub] at hj
        have hidx : k < (false :: (pre ++ [true])).length := by
          simp
          omega
        have hget : (false :: (pre ++ [true]))[k]'hidx = true := by
          change ((false :: pre) ++ [true])[k]'_ = true
          apply List.getElem_concat_length
          simpa using hprelen.symm
        exact hj.trans hget

/-- Exact local equivalence between the pointwise circuit predicate and the
unchanged canonical natural-number encoder. -/
theorem canonicalNatShape_iff_exists_encodeNat_segment
    {N p k : Nat} (x : Fin N → Bool) :
    CanonicalNatShape x p k ↔
      ∃ n : Nat, n.bits.length = k ∧
        (List.ofFn x).drop p = encodeNat n ++
          (List.ofFn x).drop (p + 2 * k + 1) := by
  constructor
  · exact canonicalNatShape_to_encodeNat_segment x
  · rintro ⟨n, hn, hencode⟩
    exact encodeNat_segment_to_canonicalNatShape x hn hencode

end RV.Extensions.TC0Investigation.TypedResearch20261126.Upper
