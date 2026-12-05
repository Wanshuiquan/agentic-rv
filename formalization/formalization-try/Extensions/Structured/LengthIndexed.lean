module

public import Extensions.Structured.Targets
public import Extensions.Structured.Width
public import Extensions.Structured.Completion

@[expose] public section

namespace RV.Extensions.Structured

/-- A circuit for every raw bit length, with correctness on every valid input
of that length. This remains a valid-input statement, not malformed rejection. -/
def LengthIndexedDataTC0Statement (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Prop :=
  ∀ (n : Nat) (φ : MFOLTL σ (Fin n)),
    ∃ d k c : Nat, 0 < c ∧
      ∀ L : Nat, ∃ C : ThresholdCircuit L,
        C.depth ≤ d ∧ C.size ≤ c*(L+1)^k ∧
          ∀ (N : Nat) (x : FixedInput σ n N) (h : x.Valid)
            (hlen : Fintype.card (Wire σ n N) = L),
            C.eval (hlen ▸ x.wireBits) = true ↔
              TemporalFormula.sat (x.toEvent h) x.queryTime x.realValuation φ.val

/-- Strict growth of wire counts removes capacity-indexing ambiguity.
Lengths with no capacity receive a false constant circuit. -/
theorem lengthIndexed_of_structured (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (hstructured : StructuredDataTC0Statement σ order) :
    LengthIndexedDataTC0Statement σ order := by
  classical
  intro n φ
  obtain ⟨d,k,c,hc,hfamily⟩ := hstructured n φ
  refine ⟨d,k,c,hc,?_⟩
  intro L
  by_cases hcapacity : ∃ N, Fintype.card (Wire σ n N) = L
  · obtain ⟨N,hN⟩ := hcapacity
    subst L
    obtain ⟨C,hdepth,hsize,hcorrect⟩ := hfamily N
    refine ⟨C,hdepth,hsize,?_⟩
    intro M x h hlen
    have hMN : M = N := wire_card_injective σ n hlen
    subst M
    exact hcorrect x h
  · refine ⟨.const false,?_,?_,?_⟩
    · simp [ThresholdCircuit.depth]
    · change 1 ≤ c*(L+1)^k
      have hp : 1 ≤ (L+1)^k := Nat.one_le_pow' k L
      simpa using Nat.mul_le_mul (show 1 ≤ c by omega) hp
    · intro N x h hlen
      exact False.elim (hcapacity ⟨N,hlen⟩)

/-- Nonuniform circuits at every raw bit length for all valid structured inputs. -/
theorem lengthIndexedDataTC0 (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    LengthIndexedDataTC0Statement σ order :=
  lengthIndexed_of_structured σ order (structuredDataTC0 order)

end RV.Extensions.Structured
