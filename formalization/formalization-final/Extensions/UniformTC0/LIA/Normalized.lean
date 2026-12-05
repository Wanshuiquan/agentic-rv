module

public import Extensions.UniformTC0.LIA.Symbolic.TotalTC0
public import Extensions.UniformTC0.Layout.Nonuniform
public import Extensions.UniformTC0.Layout.Packing

@[expose] public section

/-!
# Integer evaluation on the normalized rectangular layout

This module transports the denominator-one fixed-slot circuits to the dyadic
rectangular layout. Unused tuple coordinates are required to be zero, the
integer validator rejects every malformed semantic projection, and lengths
outside the layout width image reject.
-/

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions Structured ThresholdCircuit
open RV.Extensions.ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

/-- Integer satisfaction at one normalized rectangular width. -/
def NormalizedIntegerAccepts
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : EmbeddedFormula σ (Fin n)) (k : Nat)
    (bits : Fin (Layout.width σ n k) → Bool) : Prop :=
  Layout.CanonicalPadding order bits ∧
    ∃ (x : FixedInput σ n (Layout.capacity k)),
      IntegerInput.IntegerValid x ∧ Layout.Represents order x bits ∧
        EmbeddedFormula.sat (IntegerInput.toIntDatabase x)
          (IntegerInput.intValuation x) φ

/-- The total normalized integer language. It exposes the same integer model
as `IntegerEncodedLanguage`, with a canonical rectangular bit layout. -/
def NormalizedIntegerLanguage
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : EmbeddedFormula σ (Fin n)) (bits : List Bool) : Prop :=
  ∃ (k : Nat) (input : Fin (Layout.width σ n k) → Bool)
      (x : FixedInput σ n (Layout.capacity k)),
    List.ofFn input = bits ∧ Layout.CanonicalPadding order input ∧
      IntegerInput.IntegerValid x ∧ Layout.Represents order x input ∧
      EmbeddedFormula.sat (IntegerInput.toIntDatabase x)
        (IntegerInput.intValuation x) φ

/-- Project any old fixed-slot width family to the rectangular coordinates.
The cubic exponent accounts for the relation between capacity and tuple width. -/
theorem projectWidthFamilyTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    {P : (N : Nat) →
      (Fin (Fintype.card (Wire σ n N)) → Bool) → Prop}
    (hP : WidthFamilyTC0 (fun N => Fintype.card (Wire σ n N)) P) :
    WidthFamilyTC0 (Layout.width σ n)
      (fun k bits => P (Layout.capacity k) (Layout.project order bits)) := by
  obtain ⟨d, e, c, hc, hfamily⟩ := hP
  let B := FixedInput.widthCoefficient order n
  refine ⟨d, 3 * e, c * (B + 1) ^ e,
    Nat.mul_pos hc (pow_pos (by omega) e), ?_⟩
  intro k
  obtain ⟨C, hd, hs, hcorrect⟩ := hfamily (Layout.capacity k)
  refine ⟨Layout.projectedEvaluator order C, by simpa using hd, ?_, ?_⟩
  · let W := Layout.width σ n k
    have hw : Fintype.card (Wire σ n (Layout.capacity k)) ≤
        B * (Layout.capacity k + 1) ^ 3 := by
      rw [wire_card_eq_encodedWidth σ order]
      exact FixedInput.encodedWidth_le_cubic order n (Layout.capacity k)
    have hNW : Layout.capacity k + 1 ≤ W + 1 :=
      Nat.add_le_add_right (Layout.capacity_le_width σ n k) 1
    have hp3 : (Layout.capacity k + 1) ^ 3 ≤ (W + 1) ^ 3 :=
      Nat.pow_le_pow_left hNW 3
    have hw' : Fintype.card (Wire σ n (Layout.capacity k)) + 1 ≤
        (B + 1) * (W + 1) ^ 3 := by
      have h := hw.trans (Nat.mul_le_mul_left B hp3)
      have hone : 1 ≤ (W + 1) ^ 3 :=
        Nat.one_le_pow 3 (W + 1) (by omega)
      nlinarith
    calc
      (Layout.projectedEvaluator order C).size = C.size :=
        Layout.size_projectedEvaluator order C
      _ ≤ c * (Fintype.card (Wire σ n (Layout.capacity k)) + 1) ^ e := hs
      _ ≤ c * ((B + 1) * (W + 1) ^ 3) ^ e :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hw' e)
      _ = (c * (B + 1) ^ e) * (W + 1) ^ (3 * e) := by
        rw [mul_pow, ← pow_mul]
        ring
  · intro bits
    rw [Layout.eval_projectedEvaluator, hcorrect]

/-- Zero padding itself is a constant-depth polynomial width family. -/
theorem paddingWidthFamilyTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WidthFamilyTC0 (Layout.width σ n)
      (fun _ bits => Layout.CanonicalPadding order bits) := by
  refine ⟨2, 1, 3, by omega, ?_⟩
  intro k
  refine ⟨Layout.paddingCircuit order, Layout.depth_paddingCircuit_le order, ?_,
    Layout.eval_paddingCircuit order⟩
  let W := Layout.width σ n k
  calc
    (Layout.paddingCircuit order).size ≤ 1 + 2 * W :=
      Layout.size_paddingCircuit_le order
    _ ≤ 3 * (W + 1) ^ 1 := by simp; omega

/-- The projected denominator-one validator, conjoined with canonical padding,
recognizes exactly the normalized integer image. -/
theorem normalizedIntegerValidatorWidthFamily
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WidthFamilyTC0 (Layout.width σ n)
      (fun k bits => Layout.CanonicalPadding order bits ∧
        ∃ x : FixedInput σ n (Layout.capacity k),
          IntegerInput.IntegerValid x ∧ Layout.Represents order x bits) := by
  have hpad := paddingWidthFamilyTC0 (σ := σ) (n := n) order
  have hproject := projectWidthFamilyTC0 (σ := σ) (n := n) order
    (integerValidatorTC0 σ n)
  obtain ⟨dp, ep, cp, hcp, hP⟩ := hpad
  obtain ⟨dv, ev, cv, hcv, hV⟩ := hproject
  refine ⟨1 + max dp dv, ep + ev, 1 + cp + cv, by omega, ?_⟩
  intro k
  obtain ⟨P, hdP, hsP, hPcorrect⟩ := hP k
  obtain ⟨V, hdV, hsV, hVcorrect⟩ := hV k
  refine ⟨and2 P V, ?_, ?_, ?_⟩
  · exact (depth_and2_le P V).trans
      (Nat.add_le_add_left (max_le_max hdP hdV) 1)
  · rw [size_and2]
    exact combined_size_bound (Layout.width σ n k) ep ev cp cv
      P.size V.size hsP hsV
  · intro bits
    rw [eval_and2, hPcorrect, hVcorrect]
    apply and_congr Iff.rfl
    simp only [Layout.Represents, eq_comm]

/-- The RQC-derived integer promise evaluator remains polynomial after its
input leaves are moved to rectangular tuple ranks. -/
theorem projectedIntegerPromiseFamily
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : EmbeddedFormula σ (Fin n)) :
    ∃ d e c : Nat, 0 < c ∧ ∀ k,
      ∃ C : ThresholdCircuit (Layout.width σ n k),
        C.depth ≤ d ∧ C.size ≤ c * (Layout.width σ n k + 1) ^ e ∧
        ∀ (x : FixedInput σ n (Layout.capacity k)),
          IntegerInput.IntegerValid x →
          ∀ bits, Layout.Represents order x bits →
            (C.eval bits = true ↔
              EmbeddedFormula.sat (IntegerInput.toIntDatabase x)
                (IntegerInput.intValuation x) φ) := by
  rcases symbolicPresburgerRQC φ with ⟨R⟩
  let F := concreteIntegerFOLeafFamily R.output R.onlyAdom
  obtain ⟨d, e, c, hc, hfamily⟩ :=
    promiseFamily_of_leafFamily R.output R.onlyAdom F
  let B := FixedInput.widthCoefficient order n
  refine ⟨d, 3 * e, c * (B + 1) ^ e,
    Nat.mul_pos hc (pow_pos (by omega) e), ?_⟩
  intro k
  obtain ⟨C, hd, hs, hcorrect⟩ := hfamily (Layout.capacity k)
  refine ⟨Layout.projectedEvaluator order C, by simpa using hd, ?_, ?_⟩
  · let W := Layout.width σ n k
    have hw : Fintype.card (Wire σ n (Layout.capacity k)) ≤
        B * (Layout.capacity k + 1) ^ 3 := by
      rw [wire_card_eq_encodedWidth σ order]
      exact FixedInput.encodedWidth_le_cubic order n (Layout.capacity k)
    have hNW : Layout.capacity k + 1 ≤ W + 1 :=
      Nat.add_le_add_right (Layout.capacity_le_width σ n k) 1
    have hp3 : (Layout.capacity k + 1) ^ 3 ≤ (W + 1) ^ 3 :=
      Nat.pow_le_pow_left hNW 3
    have hw' : Fintype.card (Wire σ n (Layout.capacity k)) + 1 ≤
        (B + 1) * (W + 1) ^ 3 := by
      have h := hw.trans (Nat.mul_le_mul_left B hp3)
      have hone : 1 ≤ (W + 1) ^ 3 :=
        Nat.one_le_pow 3 (W + 1) (by omega)
      nlinarith
    calc
      (Layout.projectedEvaluator order C).size = C.size :=
        Layout.size_projectedEvaluator order C
      _ ≤ c * (Fintype.card (Wire σ n (Layout.capacity k)) + 1) ^ e := hs
      _ ≤ c * ((B + 1) * (W + 1) ^ 3) ^ e :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hw' e)
      _ = (c * (B + 1) ^ e) * (W + 1) ^ (3 * e) := by
        rw [mul_pow, ← pow_mul]
        ring
  · intro x hx bits hrep
    rw [Layout.eval_projectedEvaluator, hrep]
    exact (hcorrect x hx).trans (R.correct _ _)

/-- Concrete total family for integer semantics at every rectangular width. -/
theorem normalizedIntegerWidthFamilyTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : EmbeddedFormula σ (Fin n)) :
    WidthFamilyTC0 (Layout.width σ n) (NormalizedIntegerAccepts order φ) := by
  obtain ⟨dv, ev, cv, hcv, hV⟩ :=
    normalizedIntegerValidatorWidthFamily (σ := σ) (n := n) order
  obtain ⟨de, ee, ce, hce, hE⟩ := projectedIntegerPromiseFamily order φ
  refine ⟨1 + max dv de, ev + ee, 1 + cv + ce, by omega, ?_⟩
  intro k
  obtain ⟨V, hdV, hsV, hVcorrect⟩ := hV k
  obtain ⟨E, hdE, hsE, hEcorrect⟩ := hE k
  refine ⟨and2 V E, ?_, ?_, ?_⟩
  · exact (depth_and2_le V E).trans
      (Nat.add_le_add_left (max_le_max hdV hdE) 1)
  · rw [size_and2]
    exact combined_size_bound (Layout.width σ n k) ev ee cv ce
      V.size E.size hsV hsE
  · intro bits
    rw [eval_and2, hVcorrect]
    constructor
    · rintro ⟨⟨hpad, x, hx, hrep⟩, hEval⟩
      exact ⟨hpad, x, hx, hrep, (hEcorrect x hx bits hrep).mp hEval⟩
    · rintro ⟨hpad, x, hx, hrep, hsat⟩
      exact ⟨⟨hpad, x, hx, hrep⟩, (hEcorrect x hx bits hrep).mpr hsat⟩

/-- Strings whose lengths are not rectangular dyadic widths are rejected. -/
theorem normalizedInteger_rejects_nonwidth
    {order : Fin (Fintype.card σ.Rel) ≃ σ.Rel}
    {φ : EmbeddedFormula σ (Fin n)} {bits : List Bool}
    (h : ∀ k, bits.length ≠ Layout.width σ n k) :
    ¬ NormalizedIntegerLanguage order φ bits := by
  rintro ⟨k, input, x, hbits, hpad, hx, hrep, hsat⟩
  apply h k
  simp [← hbits]

/-- Every valid fixed integer input at dyadic capacity has a canonical padded
rectangular representative with unchanged integer semantics. -/
theorem normalizedInteger_canonical_representation
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : EmbeddedFormula σ (Fin n))
    (x : FixedInput σ n (Layout.capacity k))
    (hx : IntegerInput.IntegerValid x)
    (hsat : EmbeddedFormula.sat (IntegerInput.toIntDatabase x)
      (IntegerInput.intValuation x) φ) :
    NormalizedIntegerLanguage order φ (List.ofFn (Layout.encodeFixed order x)) := by
  exact ⟨k, Layout.encodeFixed order x, x, rfl,
    Layout.encodeFixed_canonical order x, hx,
    Layout.encodeFixed_represents order x, hsat⟩

/-- Every fixed embedded integer Presburger formula has a malformed-rejecting
nonuniform TC0 family on the normalized dyadic rectangular encoding. -/
theorem normalizedInteger_inNonuniformTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : EmbeddedFormula σ (Fin n)) :
    InNonuniformTC0 (NormalizedIntegerLanguage order φ) := by
  have h := inNonuniformTC0_of_widthFamily (Layout.width_injective σ n)
    (normalizedIntegerWidthFamilyTC0 order φ)
  unfold InNonuniformTC0 at h ⊢
  obtain ⟨d, e, c, hc, hfamily⟩ := h
  refine ⟨d, e, c, hc, ?_⟩
  intro L
  obtain ⟨C, hd, hs, hcorrect⟩ := hfamily L
  refine ⟨C, hd, hs, ?_⟩
  intro bits
  rw [hcorrect]
  constructor
  · rintro ⟨k, input, hbits, hpad, x, hx, hrep, hsat⟩
    exact ⟨k, input, x, hbits, hpad, hx, hrep, hsat⟩
  · rintro ⟨k, input, x, hbits, hpad, hx, hrep, hsat⟩
    exact ⟨k, input, hbits, hpad, x, hx, hrep, hsat⟩

end
end RV.Extensions.UniformTC0.LIA
