module

public import Extensions.UniformTC0.Layout.Completion
public import Extensions.Structured.Packing

@[expose] public section

namespace RV.Extensions.UniformTC0.Layout

open Structured

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

theorem wireAddress_injective (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Function.Injective (@wireAddress σ n k order) := by
  intro a b h
  rcases a with a | ⟨ac, aw⟩ | ⟨ar, ai, aj⟩ | a <;>
    rcases b with b | ⟨bc, bw⟩ | ⟨br, bi, bj⟩ | b
  all_goals try rcases ac with a | ⟨ar, ai, aj, aa⟩ | a
  all_goals try rcases bc with b | ⟨br, bi, bj, ba⟩ | b
  all_goals try rcases aw with ⟨⟩ | a' | a'
  all_goals try rcases bw with ⟨⟩ | b' | b'
  all_goals simp_all [wireAddress, cellAddress, ratAddress, baseAddress,
    relationIndex, variableIndex, argumentIndex, Address.mk.injEq]
  all_goals try obtain rfl : ar = br := order.symm.injective (Fin.ext (by tauto))
  all_goals simp_all only [Fin.val_inj]
  all_goals subst_vars
  all_goals simp_all

/-- Every fixed semantic input has a canonical rectangular representation.
Unused tuple coordinates carry false. -/
def encodeFixed (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) : Fin (width σ n k) → Bool := by
  classical
  exact fun i => if h : Used order (unrank i) then
    x.wireBits (Fintype.equivFin _ (Classical.choose h)) else false

theorem encodeFixed_canonical (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) : CanonicalPadding order (encodeFixed order x) := by
  classical
  intro i hi
  simp [encodeFixed, hi]

theorem encodeFixed_represents (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) : Represents order x (encodeFixed order x) := by
  classical
  unfold Represents project
  funext i
  let w := (Fintype.equivFin (Wire σ n (capacity k))).symm i
  have hu : Used order (unrank (rank (wireAddress order w))) := by
    exact ⟨w, by simp⟩
  have hw : Classical.choose hu = w := by
    apply wireAddress_injective order
    simpa using Classical.choose_spec hu
  change (if h : Used order (unrank (rank (wireAddress order w))) then
    x.wireBits (Fintype.equivFin _ (Classical.choose h)) else false) = x.wireBits i
  rw [dif_pos hu, hw]
  simp [w]

theorem canonical_representation_exists (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) :
    ∃ bits, CanonicalPadding order bits ∧ Represents order x bits :=
  ⟨encodeFixed order x, encodeFixed_canonical order x, encodeFixed_represents order x⟩

theorem decode_encodeFixed (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) (hx : x.Valid) :
    decode? order (encodeFixed order x) = some x :=
  decode_eq_of_represents order x _ hx (encodeFixed_represents order x)

/-- Increasing the rectangular capacity preserves every packing obligation. -/
theorem packBounds_mono {N M : Nat} (x : RationalInput σ n)
    (h : PackBounds (N := N) x) (hle : N ≤ M) : PackBounds (N := M) x := by
  refine ⟨h.length.trans hle, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(h.timeFits i).1.trans hle, (h.timeFits i).2.trans hle⟩
  · intro i r
    exact (h.rowCount i r).trans hle
  · intro i r j a
    exact ⟨(h.rowFits i r j a).1.trans hle, (h.rowFits i r j a).2.trans hle⟩
  · intro v
    exact ⟨(h.valuationFits v).1.trans hle, (h.valuationFits v).2.trans hle⟩

/-- Choose a dyadic capacity above the original binary input length. -/
def originalLevel (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) : Nat := Nat.size (x.encode order).length

theorem original_packBounds (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    PackBounds (N := capacity (originalLevel order x)) (compactInput x) :=
  packBounds_mono _ (compactInput_packBounds order x) (Nat.lt_size_self _).le

def packDyadicOriginal (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) : FixedInput σ n (capacity (originalLevel order x)) :=
  pack (compactInput x) (original_packBounds order x).length

theorem packDyadicOriginal_valid (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) : (packDyadicOriginal order x).Valid :=
  pack_valid _ (original_packBounds order x)

theorem packDyadicOriginal_toEvent (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    (packDyadicOriginal order x).toEvent (packDyadicOriginal_valid order x) = x.toEvent :=
  (pack_toEvent _ (original_packBounds order x)).trans (compactInput_toEvent x)

theorem packDyadicOriginal_queryTime (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) : (packDyadicOriginal order x).queryTime = x.queryTime :=
  (pack_queryTime _ (original_packBounds order x)).trans (compactInput_queryTime x)

theorem packDyadicOriginal_realValuation (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) : (packDyadicOriginal order x).realValuation = x.realValuation :=
  (pack_realValuation _ (original_packBounds order x)).trans (compactInput_realValuation x)

theorem packDyadicOriginal_sat_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) (φ : TemporalFormula σ (Fin n)) :
    TemporalFormula.sat
      ((packDyadicOriginal order x).toEvent (packDyadicOriginal_valid order x))
      (packDyadicOriginal order x).queryTime (packDyadicOriginal order x).realValuation φ ↔
    TemporalFormula.sat x.toEvent x.queryTime x.realValuation φ := by
  rw [packDyadicOriginal_toEvent, packDyadicOriginal_queryTime,
    packDyadicOriginal_realValuation]

/-- Every original event input has a canonical dyadic bit representation
with exactly the same event sequence, time, and valuation. -/
theorem original_representation_exists (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    ∃ bits : Fin (width σ n (originalLevel order x)) → Bool,
      CanonicalPadding order bits ∧
      decode? order bits = some (packDyadicOriginal order x) :=
  ⟨encodeFixed order _, encodeFixed_canonical order _,
    decode_encodeFixed order _ (packDyadicOriginal_valid order x)⟩

theorem original_capacity_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    capacity (originalLevel order x) ≤ 2 * ((x.encode order).length + 1) := by
  let L := (x.encode order).length
  change 2 ^ Nat.size L ≤ 2 * (L + 1)
  cases h : Nat.size L with
  | zero => simp only [pow_zero]; omega
  | succ m =>
    have hm : m < Nat.size L := by omega
    have hp : 2 ^ m ≤ L := Nat.lt_size.mp hm
    rw [pow_succ]
    omega

/-- Chosen normalized encoding of an arbitrary original input. This defines
an encoding, not a claimed TC0 parser for the previous compact format. -/
def encodeOriginal (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) : List Bool :=
  List.ofFn (encodeFixed order (packDyadicOriginal order x))

theorem encodeOriginal_length (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    (encodeOriginal order x).length = width σ n (originalLevel order x) := by
  simp [encodeOriginal]

theorem encodeOriginal_length_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    (encodeOriginal order x).length ≤
      8 * widthCoefficient σ n * ((x.encode order).length + 1) ^ 3 := by
  rw [encodeOriginal_length, width_eq_coefficient_mul_cube]
  calc
    widthCoefficient σ n * capacity (originalLevel order x) ^ 3 ≤
        widthCoefficient σ n * (2 * ((x.encode order).length + 1)) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (original_capacity_le order x) 3)
    _ = _ := by ring

end
end RV.Extensions.UniformTC0.Layout
