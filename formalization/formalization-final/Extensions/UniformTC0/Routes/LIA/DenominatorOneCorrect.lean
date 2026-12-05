module
public import Extensions.UniformTC0.Routes.LIA.DenominatorOneFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.DenominatorOneFamily
open RV.Extensions Structured Layout
open RV.Extensions.UniformTC0.LIA
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

private theorem wire_represents (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) (bits : Fin (width σ n k) → Bool)
    (h : Represents order x bits) (w : Wire σ n (capacity k)) :
    bits (rank (wireAddress order w)) = x.wireValue w := by
  have H := congrFun h ((Fintype.equivFin (Wire σ n (capacity k))) w)
  simpa only [project,FixedInput.wireBits,Equiv.symm_apply_apply] using H

private theorem denominator_wire (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (w : Wire σ n (capacity k)) (h : (wireAddress order w).ratPart.val = 2) :
    ∃ c : RatCell σ n (capacity k), ∃ b : Fin (capacity k),
      w = .inr (.inl (c,.inr (.inr b))) := by
  rcases w with i | (⟨c,b⟩ | (r | i))
  · simp [wireAddress,baseAddress] at h
  · rcases b with u | (b | b)
    · rcases c with i | (p | v) <;> simp [wireAddress,cellAddress,ratAddress] at h
    · rcases c with i | (p | v) <;> simp [wireAddress,cellAddress,ratAddress] at h
    · exact ⟨c,b,rfl⟩
  · rcases r with ⟨r,i,j⟩
    simp [wireAddress,baseAddress] at h
  · simp [wireAddress,baseAddress] at h

private theorem denominator_address (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (c : RatCell σ n (capacity k)) (b : Fin (capacity k)) :
    (wireAddress order (.inr (.inl (c,.inr (.inr b))))).ratPart.val = 2 ∧
    (wireAddress order (.inr (.inl (c,.inr (.inr b))))).bit = b := by
  rcases c with i | (p | v) <;> exact ⟨rfl,rfl⟩

theorem eval_circuit_represented (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) (bits : Fin (width σ n k) → Bool)
    (h : Represents order x bits) :
    (circuit (n := n) order k).eval bits = true ↔
      ∀ c : RatCell σ n (capacity k), ∀ b : Fin (capacity k),
        (x.cell c).denominator.testBit b.val = decide (b.val = 0) := by
  rw [eval_circuit]
  constructor
  · intro hp c b
    let w : Wire σ n (capacity k) := .inr (.inl (c,.inr (.inr b)))
    have hw := denominator_address order c b
    have H := hp (rank (wireAddress order w))
      (by rw [unrank_rank]; exact ⟨w,rfl⟩)
      (by rw [unrank_rank]; exact hw.1)
    rw [wire_represents order x bits h w,unrank_rank] at H
    simpa only [w,hw.2,FixedInput.wireValue,rationalBit] using H
  · intro hp i hu ht
    obtain ⟨w,hw⟩ := hu
    have hwt : (wireAddress order w).ratPart.val = 2 := by rw [hw]; exact ht
    obtain ⟨c,b,rfl⟩ := denominator_wire order w hwt
    have hi : i = rank (wireAddress order (.inr (.inl (c,.inr (.inr b))))) := by
      rw [hw,rank_unrank]
    subst i
    rw [wire_represents order x bits h,unrank_rank,(denominator_address order c b).2]
    exact hp c b

theorem eval_circuit_iff_denominatorOne
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) (hx : x.Valid)
    (bits : Fin (width σ n k) → Bool) (hr : Represents order x bits) :
    (circuit (n := n) order k).eval bits = true ↔ IntegerInput.DenominatorOne x := by
  rw [eval_circuit_represented order x bits hr,denominatorOne_iff_cells]
  apply forall_congr'
  intro c
  conv_rhs => rw [← NRA.cellDenominator_wireBits x c (x.cell_fits hx c)]
  unfold NRA.cellDenominator
  rw [binaryValue_eq_one_iff]
  simp only [capacity_pos,true_and]
  apply forall_congr'
  intro b
  have hone : (1 : Nat).testBit b.val = decide (b.val = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  rw [hone]
  simp [NRA.cellDenominatorBit,NRA.atWire,FixedInput.wireBits,FixedInput.wireValue,rationalBit]

end
end RV.Extensions.UniformTC0.Routes.LIA.DenominatorOneFamily
