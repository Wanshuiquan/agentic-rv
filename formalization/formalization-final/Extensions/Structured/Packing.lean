module

public import Extensions.Structured.Capacity
public import Extensions.Structured.Wires

@[expose] public section

/-!
# Polynomial transport into the fixed-slot layout

Repeated nullary facts are first reduced to a single presence row.  This does
not change the represented event sequence.  Every remaining slot count and
numeric bit width then fits in the length of the original self-delimiting
encoding, so that length itself is a sufficient rectangular capacity.
-/

namespace RV.Extensions.Structured

open RV.Extensions

variable {σ : Vocabulary} {n : Nat}

/-- The compacted original input satisfies every rectangular capacity premise
at capacity equal to the original encoded bit length. -/
theorem compactInput_packBounds
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    PackBounds (N := (x.encode order).length) (compactInput x) := by
  refine {
    length := time_count_le_input_length order x
    timeFits := ?_
    rowCount := ?_
    rowFits := ?_
    valuationFits := ?_
  }
  · intro i
    exact timestamp_width_le_input_length order x i
  · intro i r
    exact compactRows_length_le_input_length order x i r
  · intro i r j k
    apply row_value_width_le_input_length order x i r
    exact (mem_compactRows_iff r (x.snapshot i r) _).mp (List.get_mem _ j)
  · intro v
    exact free_value_width_le_input_length order x v

/-- Pack after semantically harmless nullary-row compaction. -/
def packOriginal
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    FixedInput σ n (x.encode order).length :=
  pack (compactInput x) (compactInput_packBounds order x).length

theorem packOriginal_valid
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    (packOriginal order x).Valid :=
  pack_valid (compactInput x) (compactInput_packBounds order x)

/-- Compaction preserves the complete event sequence, not merely its active
domain or non-nullary facts. -/
theorem compactInput_toEvent (x : RationalInput σ n) :
    (compactInput x).toEvent = x.toEvent := by
  apply eventSequence_extensionality
  · exact compactInput_times x
  · funext t r
    ext a
    exact compactInput_snapshot_iff x t r a

/-- Packing at raw input length preserves the complete event semantics. -/
theorem packOriginal_toEvent
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    (packOriginal order x).toEvent (packOriginal_valid order x) = x.toEvent := by
  simpa only [packOriginal] using
    (pack_toEvent (compactInput x) (compactInput_packBounds order x)).trans
      (compactInput_toEvent x)

@[simp] theorem packOriginal_queryTime
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    (packOriginal order x).queryTime = x.queryTime := by
  exact (pack_queryTime (compactInput x) (compactInput_packBounds order x)).trans
    (compactInput_queryTime x)

@[simp] theorem packOriginal_realValuation
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    (packOriginal order x).realValuation = x.realValuation := by
  exact (pack_realValuation (compactInput x) (compactInput_packBounds order x)).trans
    (compactInput_realValuation x)

/-- The original and fixed-slot inputs agree for every temporal formula. -/
theorem packOriginal_sat_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) (φ : TemporalFormula σ (Fin n)) :
    TemporalFormula.sat
        ((packOriginal order x).toEvent (packOriginal_valid order x))
        (packOriginal order x).queryTime
        (packOriginal order x).realValuation φ ↔
      TemporalFormula.sat x.toEvent x.queryTime x.realValuation φ := by
  rw [packOriginal_toEvent, packOriginal_queryTime,
    packOriginal_realValuation]

/-- The explicit fixed serialization of the transported input has cubic size
in the original encoded bit length. -/
theorem packOriginal_encode_length_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    ((packOriginal order x).encode order).length ≤
      FixedInput.widthCoefficient order n * ((x.encode order).length + 1) ^ 3 := by
  rw [FixedInput.encode_length]
  exact FixedInput.encodedWidth_le_cubic order n (x.encode order).length


/-- The circuit-facing tagged-wire serialization has the same cubic bound. -/
theorem packOriginal_wireEncode_length_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    (packOriginal order x).wireEncode.length ≤
      FixedInput.widthCoefficient order n * ((x.encode order).length + 1) ^ 3 := by
  rw [FixedInput.wireEncode_length, wire_card_eq_encodedWidth]
  exact FixedInput.encodedWidth_le_cubic order n (x.encode order).length

end RV.Extensions.Structured
