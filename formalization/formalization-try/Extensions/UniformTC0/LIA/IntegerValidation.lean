module

public import Extensions.UniformTC0.LIA.FixedInputTarget
public import Extensions.UniformTC0.NRA.Bounds

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions Structured Structured.Arithmetic ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n N : Nat}

/-- Exact bitwise recognition of the natural number one, including width zero. -/
theorem binaryValue_eq_one_iff {b : Nat} (f : Fin b → Bool) :
    Structured.Arithmetic.binaryValue f = 1 ↔
      0 < b ∧ ∀ k, f k = (1 : Nat).testBit k.val := by
  constructor
  · intro h
    have hp := Structured.Arithmetic.binaryValue_lt f
    have hb : 0 < b := by
      by_contra hn
      have hz : b = 0 := by omega
      simp [hz, h] at hp
    refine ⟨hb, ?_⟩
    intro k
    have hk := congrFun (NRA.testBit_binaryValue f) k
    simpa [h] using hk.symm
  · rintro ⟨hb, hf⟩
    have hpow : 1 < 2 ^ b := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have hp : 0 < 2 ^ k := pow_pos (by omega) k
      rw [pow_succ]
      omega
    have heq : f = fun k : Fin b => (1 : Nat).testBit k.val := funext hf
    rw [heq]
    exact binaryValue_testBit b 1 hpow

def denominatorOneCellCircuit (c : RatCell σ n N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  and2 (.const (decide (0 < N)))
    (andMany fun k : Fin N =>
      if (1 : Nat).testBit k.val then
        NRA.inputAt (.inr (.inl (c, .inr (.inr k))))
      else .neg (NRA.inputAt (.inr (.inl (c, .inr (.inr k))))))

theorem eval_denominatorOneCellCircuit (bits : NRA.RawBits σ n N)
    (c : RatCell σ n N) :
    (denominatorOneCellCircuit c).eval bits = true ↔
      NRA.cellDenominator bits c = 1 := by
  unfold NRA.cellDenominator
  rw [binaryValue_eq_one_iff]
  simp only [denominatorOneCellCircuit, eval_and2, ThresholdCircuit.eval,
    decide_eq_true_eq, eval_andMany]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro k
  cases h : (1 : Nat).testBit k.val <;>
    simp [h, ThresholdCircuit.eval, NRA.cellDenominatorBit, NRA.inputAt, NRA.atWire]

def denominatorOneCircuit : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  andMany fun j : Fin (Fintype.card (RatCell σ n N)) =>
    denominatorOneCellCircuit ((Fintype.equivFin (RatCell σ n N)).symm j)

theorem eval_denominatorOneCircuit (bits : NRA.RawBits σ n N) :
    (denominatorOneCircuit (σ := σ) (n := n) (N := N)).eval bits = true ↔
      ∀ c : RatCell σ n N, NRA.cellDenominator bits c = 1 := by
  simp only [denominatorOneCircuit, eval_andMany, eval_denominatorOneCellCircuit]
  constructor
  · intro h c
    simpa using h ((Fintype.equivFin (RatCell σ n N)) c)
  · intro h j
    exact h _

theorem denominatorOne_iff_cells (x : FixedInput σ n N) :
    IntegerInput.DenominatorOne x ↔
      ∀ c : RatCell σ n N, (x.cell c).denominator = 1 := by
  constructor
  · rintro ⟨ht, hr, hv⟩ c
    rcases c with i | c
    · exact ht i
    rcases c with ⟨r, i, j, k⟩ | v
    · exact hr i r j k
    · exact hv v
  · intro h
    exact ⟨fun i => h (.inl i), fun i r j k => h (.inr (.inl ⟨r,i,j,k⟩)),
      fun v => h (.inr (.inr v))⟩

theorem denominatorOneCircuit_wireBits (x : FixedInput σ n N) (hx : x.Valid) :
    (denominatorOneCircuit (σ := σ) (n := n) (N := N)).eval x.wireBits = true ↔
      IntegerInput.DenominatorOne x := by
  rw [eval_denominatorOneCircuit, denominatorOne_iff_cells]
  apply forall_congr'
  intro c
  rw [NRA.cellDenominator_wireBits x c (x.cell_fits hx c)]

/-- The integer validator is a concrete circuit, not a validity oracle. -/
def integerValidator : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  and2 NRA.validator denominatorOneCircuit

theorem integerValidator_iff_valid_image (bits : NRA.RawBits σ n N) :
    integerValidator.eval bits = true ↔
      ∃ x : FixedInput σ n N, IntegerInput.IntegerValid x ∧ x.wireBits = bits := by
  rw [integerValidator, eval_and2, NRA.validator_iff_valid_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hd⟩
    exact ⟨x, ⟨hx, (denominatorOneCircuit_wireBits x hx).mp hd⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (denominatorOneCircuit_wireBits x hx).mpr hd⟩


theorem depth_denominatorOneCellCircuit_le (c : RatCell σ n N) :
    (denominatorOneCellCircuit c).depth ≤ 3 := by
  apply (depth_and2_le _ _).trans
  have h : (andMany fun k : Fin N =>
      if (1 : Nat).testBit k.val then
        NRA.inputAt (.inr (.inl (c, .inr (.inr k))))
      else .neg (NRA.inputAt (.inr (.inl (c, .inr (.inr k)))))).depth ≤ 2 := by
    rw [depth_andMany]
    have hs : Finset.univ.sup (fun k : Fin N =>
        (if (1 : Nat).testBit k.val then
          NRA.inputAt (.inr (.inl (c, .inr (.inr k))))
        else .neg (NRA.inputAt (.inr (.inl (c, .inr (.inr k)))))).depth) ≤ 1 := by
      apply Finset.sup_le
      intro k _
      split <;> simp [NRA.inputAt, ThresholdCircuit.depth]
    omega
  simp only [ThresholdCircuit.depth]
  omega

theorem depth_denominatorOneCircuit_le :
    (denominatorOneCircuit (σ := σ) (n := n) (N := N)).depth ≤ 4 := by
  rw [denominatorOneCircuit, depth_andMany]
  have hs := Finset.sup_le (s := Finset.univ)
    (fun j _ => depth_denominatorOneCellCircuit_le
      ((Fintype.equivFin (RatCell σ n N)).symm j))
  omega

theorem size_denominatorOneCellCircuit_le (c : RatCell σ n N) :
    (denominatorOneCellCircuit c).size ≤ 3 + 2 * N := by
  rw [denominatorOneCellCircuit, size_and2, size_andMany]
  have hs : (∑ k : Fin N,
        (if (1 : Nat).testBit k.val then
          NRA.inputAt (.inr (.inl (c, .inr (.inr k))))
        else .neg (NRA.inputAt (.inr (.inl (c, .inr (.inr k)))))).size) ≤ 2 * N := by
    calc
      _ ≤ ∑ _k : Fin N, 2 := by
        apply Finset.sum_le_sum
        intro k _
        split <;> simp [NRA.inputAt, ThresholdCircuit.size]
      _ = _ := by simp [Nat.mul_comm]
  simp only [ThresholdCircuit.size]
  omega

/-- Quadratic bound in the actual number of input bits. -/
theorem size_denominatorOneCircuit_poly :
    (denominatorOneCircuit (σ := σ) (n := n) (N := N)).size ≤
      6 * (Fintype.card (Wire σ n N) + 1) ^ 2 := by
  let W := Fintype.card (Wire σ n N)
  have hN : N ≤ W := by
    have hi : Function.Injective (fun i : Fin N => (Sum.inl i : Wire σ n N)) :=
      Sum.inl_injective
    simpa [W] using Fintype.card_le_of_injective _ hi
  have hR : Fintype.card (RatCell σ n N) ≤ W := by
    let f : RatCell σ n N → Wire σ n N := fun c => .inr (.inl (c, .inl ()))
    have hi : Function.Injective f := by intro a b h; simpa [f] using h
    exact Fintype.card_le_of_injective f hi
  rw [denominatorOneCircuit, size_andMany]
  calc
    _ ≤ 1 + ∑ _j : Fin (Fintype.card (RatCell σ n N)), (3 + 2 * N) := by
      gcongr with j
      exact size_denominatorOneCellCircuit_le _
    _ = 1 + Fintype.card (RatCell σ n N) * (3 + 2 * N) := by simp
    _ ≤ 1 + W * (3 + 2 * W) := by gcongr
    _ ≤ 6 * (W + 1) ^ 2 := by nlinarith

theorem depth_integerValidator_le :
    (integerValidator (σ := σ) (n := n) (N := N)).depth ≤
      1 + max NRA.validatorDepth 4 := by
  apply (depth_and2_le _ _).trans
  have h₁ := NRA.depth_validator_le (σ := σ) (n := n) (N := N)
  have h₂ := depth_denominatorOneCircuit_le (σ := σ) (n := n) (N := N)
  omega

theorem size_integerValidator_le :
    (integerValidator (σ := σ) (n := n) (N := N)).size ≤
      1 + NRA.validatorSizeBudget σ n N +
        6 * (Fintype.card (Wire σ n N) + 1) ^ 2 := by
  rw [integerValidator, size_and2]
  exact Nat.add_le_add (Nat.add_le_add_left NRA.size_validator_le 1)
    size_denominatorOneCircuit_poly

end
end RV.Extensions.UniformTC0.LIA
