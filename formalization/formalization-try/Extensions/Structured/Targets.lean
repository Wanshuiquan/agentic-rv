module

public import Extensions.Structured.Wires

@[expose] public section

/-!
# The manuscript's complexity target for fixed-position binary inputs

The event semantics, arithmetic syntax and unrestricted real quantifiers are
unchanged. The input representation is the rectangular binary layout from
`Encoding`. Circuit bounds use its actual bit length. Correctness is required
on valid encoded inputs; no hypothesis supplies an arithmetic circuit or a
query-answer bit. A separate total-language theorem would additionally require
rejecting malformed raw strings.
-/
namespace RV.Extensions.Structured

namespace FixedInput

variable {σ : Vocabulary} {n N : Nat}

/-- The actual serialized Boolean input vector, with its proved fixed width. -/
noncomputable def bits (_order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) : Fin (Fintype.card (Wire σ n N)) → Bool :=
  x.wireBits

end FixedInput

/-- Fixed-formula nonuniform TC0 evaluation on valid rectangular binary-rational
inputs. All constants precede capacity and every trace/valuation. -/
def StructuredDataTC0Statement (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Prop :=
  ∀ (n : Nat) (φ : MFOLTL σ (Fin n)),
    ∃ d k c : Nat, 0 < c ∧
      ∀ N : Nat, ∃ C : ThresholdCircuit (Fintype.card (Wire σ n N)),
        C.depth ≤ d ∧
        C.size ≤ c * (Fintype.card (Wire σ n N) + 1) ^ k ∧
        ∀ (x : FixedInput σ n N) (h : x.Valid),
          C.eval (x.bits order) = true ↔
            TemporalFormula.sat (x.toEvent h) x.queryTime x.realValuation φ.val

/-- Active-domain FO version of the same explicit circuit obligation. -/
def StructuredAdomFODataTC0Statement (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Prop :=
  ∀ (n : Nat) (ψ : FOFormula σ (Option (Fin n))), OnlyAdom ψ →
    ∃ d k c : Nat, 0 < c ∧
      ∀ N : Nat, ∃ C : ThresholdCircuit (Fintype.card (Wire σ n N)),
        C.depth ≤ d ∧
        C.size ≤ c * (Fintype.card (Wire σ n N) + 1) ^ k ∧
        ∀ (x : FixedInput σ n N) (h : x.Valid),
          C.eval (x.bits order) = true ↔
            FOFormula.sat (x.toEvent h) 0 (extend x.realValuation x.queryTime) ψ

end RV.Extensions.Structured
