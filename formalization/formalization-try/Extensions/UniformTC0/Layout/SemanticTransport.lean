module

public import Extensions.UniformTC0.Layout.Packing
public import Extensions.UniformTC0.Layout.Nonuniform

@[expose] public section

namespace RV.Extensions.UniformTC0.Layout
open Structured
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

theorem represents_valid_unique (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    {x y : FixedInput σ n (capacity k)} (hx : x.Valid) (hy : y.Valid)
    {bits : Fin (width σ n k) → Bool}
    (hrep : Represents order x bits) (hrep' : Represents order y bits) : x = y := by
  have h := (decode_eq_of_represents order x bits hx hrep).symm.trans
    (decode_eq_of_represents order y bits hy hrep')
  exact Option.some.inj h

theorem normalizedAccepts_encodeFixed_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (φ : MFOLTL σ (Fin n))
    (x : FixedInput σ n (capacity k)) (hx : x.Valid) :
    NormalizedAccepts order φ k (encodeFixed order x) ↔
      TemporalFormula.sat (x.toEvent hx) x.queryTime x.realValuation φ.val := by
  constructor
  · rintro ⟨_, y, hy, hrep, hsat⟩
    have heq := represents_valid_unique order hy hx hrep (encodeFixed_represents order x)
    subst y
    exact hsat
  · intro hsat
    exact ⟨encodeFixed_canonical order x, x, hx, encodeFixed_represents order x, hsat⟩

theorem normalized_encodeFixed_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (φ : MFOLTL σ (Fin n))
    (x : FixedInput σ n (capacity k)) (hx : x.Valid) :
    NormalizedNRALanguage order φ (List.ofFn (encodeFixed order x)) ↔
      TemporalFormula.sat (x.toEvent hx) x.queryTime x.realValuation φ.val := by
  constructor
  · rintro ⟨k', bits, y, hy, heq, hpad, hrep, hsat⟩
    have hk : k' = k := width_injective σ n (by
      have hlen := congrArg List.length heq
      simpa using hlen)
    subst k'
    have hbits : bits = encodeFixed order x := List.ofFn_injective heq
    subst bits
    exact (normalizedAccepts_encodeFixed_iff order φ x hx).mp ⟨hpad, y, hy, hrep, hsat⟩
  · intro hsat
    exact ⟨k, encodeFixed order x, x, hx, rfl, encodeFixed_canonical order x,
      encodeFixed_represents order x, hsat⟩

/-- The normalized total language agrees with the manuscript's unchanged
real-valued temporal semantics on every original event input. -/
theorem normalized_encodeOriginal_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (φ : MFOLTL σ (Fin n))
    (x : RationalInput σ n) :
    NormalizedNRALanguage order φ (encodeOriginal order x) ↔
      TemporalFormula.sat x.toEvent x.queryTime x.realValuation φ.val := by
  exact (normalized_encodeFixed_iff order φ _ (packDyadicOriginal_valid order x)).trans
    (packDyadicOriginal_sat_iff order x φ.val)

/-- The chosen encoding is independent of the formula, polynomial in the
original input length, semantically complete, and has total TC0 evaluation. -/
theorem realConstruction (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : MFOLTL σ (Fin n)) :
    InNonuniformTC0 (NormalizedNRALanguage order φ) ∧
    (∀ x : RationalInput σ n,
      NormalizedNRALanguage order φ (encodeOriginal order x) ↔
        TemporalFormula.sat x.toEvent x.queryTime x.realValuation φ.val) ∧
    (∀ x : RationalInput σ n, (encodeOriginal order x).length ≤
      8 * widthCoefficient σ n * ((x.encode order).length + 1) ^ 3) :=
  ⟨normalized_inNonuniformTC0 order φ, normalized_encodeOriginal_iff order φ,
    encodeOriginal_length_le order⟩

end
end RV.Extensions.UniformTC0.Layout
