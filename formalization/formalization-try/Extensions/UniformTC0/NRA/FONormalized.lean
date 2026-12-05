module

public import Extensions.UniformTC0.NRA.FOCompletion
public import Extensions.UniformTC0.Layout.SemanticTransport

@[expose] public section

/-!
# Arbitrary first-order real formulas on the normalized tuple layout

This transports the fixed-layout evaluator supplied by `foRealPromiseFamilyTC0`
to canonical rectangular coordinates, conjoins the exact normalized validator,
and rejects every bit length outside the dyadic width image.
-/

namespace RV.Extensions.UniformTC0.NRA

open RV.Extensions Structured ThresholdCircuit
open RV.Extensions.ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

/-- Satisfaction of an arbitrary source FO formula at one normalized width. -/
def NormalizedFOAccepts
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat)
    (bits : Fin (Layout.width σ n k) → Bool) : Prop :=
  Layout.CanonicalPadding order bits ∧
    ∃ (x : FixedInput σ n (Layout.capacity k)) (hx : x.Valid),
      Layout.Represents order x bits ∧
        FOFormula.sat (x.toEvent hx) 0 x.realValuation φ

/-- Total canonical normalized language for an arbitrary source FO formula. -/
def NormalizedFORealLanguage
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (bits : List Bool) : Prop :=
  ∃ (k : Nat) (input : Fin (Layout.width σ n k) → Bool)
      (x : FixedInput σ n (Layout.capacity k)) (hx : x.Valid),
    List.ofFn input = bits ∧ Layout.CanonicalPadding order input ∧
      Layout.Represents order x input ∧
        FOFormula.sat (x.toEvent hx) 0 x.realValuation φ

/-- The arbitrary-FO fixed-layout promise evaluator remains polynomial after
its input leaves are moved to normalized tuple coordinates. -/
theorem projectedFOPromiseFamily
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    ∃ d e c : Nat, 0 < c ∧ ∀ k,
      ∃ C : ThresholdCircuit (Layout.width σ n k),
        C.depth ≤ d ∧ C.size ≤ c * (Layout.width σ n k + 1) ^ e ∧
        ∀ (x : FixedInput σ n (Layout.capacity k)) (hx : x.Valid)
          (bits : Fin (Layout.width σ n k) → Bool),
          Layout.Represents order x bits →
            (C.eval bits = true ↔
              FOFormula.sat (x.toEvent hx) 0 x.realValuation φ) := by
  obtain ⟨d, e, c, hc, hfamily⟩ := foRealPromiseFamilyTC0 φ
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
    have hcube : 1 ≤ (W + 1) ^ 3 :=
      Nat.one_le_pow 3 (W + 1) (by omega)
    have hw' : Fintype.card (Wire σ n (Layout.capacity k)) + 1 ≤
        (B + 1) * (W + 1) ^ 3 := by
      have := hw.trans (Nat.mul_le_mul_left B hp3)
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
    exact hcorrect x hx

/-- Concrete total constant-depth family at every normalized tuple width. -/
theorem normalizedFOWidthFamilyTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    WidthFamilyTC0 (Layout.width σ n) (NormalizedFOAccepts order φ) := by
  obtain ⟨dv, ev, cv, hcv, hV⟩ :=
    Layout.validatorWidthFamily (σ := σ) (n := n) order
  obtain ⟨de, ee, ce, hce, hE⟩ := projectedFOPromiseFamily order φ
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

/-- Bit strings whose lengths are outside the normalized width image are
rejected by the arbitrary-FO language. -/
theorem normalizedFO_rejects_nonwidth
    {order : Fin (Fintype.card σ.Rel) ≃ σ.Rel}
    {φ : FOFormula σ (Fin n)} {bits : List Bool}
    (h : ∀ k, bits.length ≠ Layout.width σ n k) :
    ¬ NormalizedFORealLanguage order φ bits := by
  rintro ⟨k, input, x, hx, hbits, hpad, hrep, hsat⟩
  apply h k
  simp [← hbits]

/-- Every arbitrary source FO formula has a malformed-rejecting nonuniform TC0
family on the canonical normalized tuple encoding. -/
theorem normalizedFOReal_inNonuniformTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    InNonuniformTC0 (NormalizedFORealLanguage order φ) := by
  have h := inNonuniformTC0_of_widthFamily (Layout.width_injective σ n)
    (normalizedFOWidthFamilyTC0 order φ)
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
    exact ⟨k, input, x, hx, hbits, hpad, hrep, hsat⟩
  · rintro ⟨k, input, x, hx, hbits, hpad, hrep, hsat⟩
    exact ⟨k, input, hbits, hpad, x, hx, hrep, hsat⟩

/-- On a valid fixed input, canonical normalized encoding has exactly the
source FO semantics. -/
theorem normalizedFO_encodeFixed_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n))
    (x : FixedInput σ n (Layout.capacity k)) (hx : x.Valid) :
    NormalizedFORealLanguage order φ
        (List.ofFn (Layout.encodeFixed order x)) ↔
      FOFormula.sat (x.toEvent hx) 0 x.realValuation φ := by
  constructor
  · rintro ⟨k', bits, y, hy, heq, hpad, hrep, hsat⟩
    have hk : k' = k := Layout.width_injective σ n (by
      have hlen := congrArg List.length heq
      simpa using hlen)
    subst k'
    have hbits : bits = Layout.encodeFixed order x := List.ofFn_injective heq
    subst bits
    have hxy := Layout.represents_valid_unique order hy hx hrep
      (Layout.encodeFixed_represents order x)
    subst y
    exact hsat
  · intro hsat
    exact ⟨k, Layout.encodeFixed order x, x, hx, rfl,
      Layout.encodeFixed_canonical order x,
      Layout.encodeFixed_represents order x, hsat⟩

/-- The normalized arbitrary-FO language agrees with the original rational
input's unchanged event and valuation semantics. -/
theorem normalizedFO_encodeOriginal_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (x : RationalInput σ n) :
    NormalizedFORealLanguage order φ (Layout.encodeOriginal order x) ↔
      FOFormula.sat x.toEvent 0 x.realValuation φ := by
  exact (normalizedFO_encodeFixed_iff order φ _
    (Layout.packDyadicOriginal_valid order x)).trans (by
      rw [Layout.packDyadicOriginal_toEvent,
        Layout.packDyadicOriginal_realValuation])

end
end RV.Extensions.UniformTC0.NRA
