module

public import Extensions.UniformTC0.Routes.Arithmetic.ComparisonDepth

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Totalization

/-- Equal-width unsigned order on a list containing the low-to-high bits of
its left word followed by the low-to-high bits of its right word.  The
existential equality is part of the language, so malformed odd lengths are
rejected. -/
def unsignedComparisonLanguage (bits : List Bool) : Prop :=
  ∃ (w : Nat) (h : w+w = bits.length),
    RV.Extensions.Structured.Arithmetic.binaryValue
        (fun i : Fin w => bits.get ⟨i.val, by omega⟩) <
      RV.Extensions.Structured.Arithmetic.binaryValue
        (fun i : Fin w => bits.get ⟨w+i.val, by omega⟩)

/-- The selected all-length family inherits the concrete depth-five bound;
the invalid-length false circuit also satisfies it. -/
@[simp] theorem unsignedComparisonFamily_depthAtMost (n : Nat) :
    (unsignedComparisonFamily n).DepthAtMost 5 :=
  selectFamily_depth unsignedComparisonInputWidth unsignedComparisonWidth
    UnsignedComparison.circuit 5 UnsignedComparison.circuit_depthAtMost n

/-- Exact all-length semantics, including malformed-length rejection. -/
theorem unsignedComparisonFamily_accepts (n : Nat) (input : Fin n → Bool) :
    (unsignedComparisonFamily n).Accepts input ↔
      unsignedComparisonLanguage (List.ofFn input) := by
  by_cases hvalid : ∃ w, w+w = n
  · obtain ⟨w, rfl⟩ := hvalid
    rw [unsignedComparisonFamily_accepts_valid]
    constructor
    · intro hlt
      refine ⟨w, by simp, ?_⟩
      simpa using hlt
    · rintro ⟨w', hlen, hlt⟩
      have hw : w' = w := by
        simp only [List.length_ofFn] at hlen
        omega
      subst w'
      simpa using hlt
  · constructor
    · intro hacc
      exact False.elim ((unsignedComparisonFamily_rejects_invalid n
        (by simpa [unsignedComparisonInputWidth] using hvalid) input) hacc)
    · rintro ⟨w, hlen, _⟩
      exact False.elim (hvalid ⟨w, by simpa using hlen⟩)

/-- The actual indexed family gives a constant-depth, linear-size comparator
at every input length.  No uniform local-query machine is asserted here. -/
theorem unsignedComparison_inIndexedNonuniformTC0 :
    InIndexedNonuniformTC0 unsignedComparisonLanguage := by
  refine ⟨unsignedComparisonFamily, 5, 1, 9, by omega,
    unsignedComparisonFamily_wellFormed,
    unsignedComparisonFamily_depthAtMost, ?_, ?_⟩
  · intro n
    simpa using unsignedComparisonFamily_gateCount_le n
  · exact unsignedComparisonFamily_accepts

end RV.Extensions.UniformTC0.Routes.Arithmetic
