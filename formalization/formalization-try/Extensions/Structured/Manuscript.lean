module

public import Extensions.Structured.Completion
public import Extensions.Structured.Packing

@[expose] public section

/-! Exact connection to the original event semantics. Circuits consume the
chosen fixed-slot binary representation. The size bound is even polynomial
in the old encoding's length, because the new representation has cubic
length. This theorem makes no complexity claim about converting old strings. -/

namespace RV.Extensions.Structured

/-- The original event semantics evaluated from the new binary representation,
with size bounded in the original input length. -/
def PackedOriginalDataTC0Statement (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Prop :=
  ∀ (n : Nat) (φ : MFOLTL σ (Fin n)),
    ∃ d k c : Nat, 0 < c ∧
      ∀ N : Nat, ∃ C : ThresholdCircuit (Fintype.card (Wire σ n N)),
        C.depth ≤ d ∧ C.size ≤ c * (N+1)^k ∧
        ∀ (x : RationalInput σ n) (hx : (x.encode order).length = N),
          C.eval (hx ▸ (packOriginal order x).wireBits) = true ↔
            TemporalFormula.sat x.toEvent x.queryTime x.realValuation φ.val

theorem packedOriginalDataTC0_of_structured
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (h : StructuredDataTC0Statement σ order) :
    PackedOriginalDataTC0Statement σ order := by
  intro n φ
  obtain ⟨d,k,c,hc,hC⟩ := h n φ
  let W := FixedInput.widthCoefficient order n
  refine ⟨d, 3*k, c*(W+1)^k, Nat.mul_pos hc (by positivity), ?_⟩
  intro N
  obtain ⟨C,hd,hs,hcorrect⟩ := hC N
  refine ⟨C,hd,?_,?_⟩
  · have hw : Fintype.card (Wire σ n N) ≤ W*(N+1)^3 := by
      rw [wire_card_eq_encodedWidth σ order]
      exact FixedInput.encodedWidth_le_cubic order n N
    have hp : 1 ≤ (N+1)^3 := Nat.one_le_pow 3 (N+1) (by omega)
    have hw' : Fintype.card (Wire σ n N)+1 ≤ (W+1)*(N+1)^3 := by nlinarith
    calc
      C.size ≤ c*(Fintype.card (Wire σ n N)+1)^k := hs
      _ ≤ c*((W+1)*(N+1)^3)^k :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hw' k)
      _ = c*(W+1)^k*(N+1)^(3*k) := by rw [mul_pow, ← pow_mul]; ring
  · intro x hx
    subst N
    exact (hcorrect (packOriginal order x) (packOriginal_valid order x)).trans
      (packOriginal_sat_iff order x φ.val)

/-- Unconditional polynomial-size constant-depth evaluation of the manuscript's
original event semantics from the chosen fixed-slot binary representation. -/
theorem packedOriginalDataTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    PackedOriginalDataTC0Statement σ order :=
  packedOriginalDataTC0_of_structured order (structuredDataTC0 order)

end RV.Extensions.Structured
