module

public import Extensions.Targets

@[expose] public section

namespace RV.Extensions.EncodingBoundary

/-- A schema with one nullary relation, permitted by the source definitions. -/
def schema : Vocabulary where
  Rel := Fin 1
  finite := inferInstance
  arity := fun _ => 0

def zeroRat : BinaryRat := ⟨0, 1, by decide⟩

/-- Nullary duplicates consume no tuple payload bits in the specified encoding. -/
def duplicateNullaryInput (k : Nat) : RationalInput schema 0 where
  length := 1
  nonempty := by decide
  time := fun _ => zeroRat
  time_injective := fun _ _ _ => Subsingleton.elim _ _
  snapshot := fun _ _ => List.replicate k (fun i => Fin.elim0 i)
  query := ⟨0, by decide⟩
  valuation := fun i => Fin.elim0 i

def schemaOrder : Fin (Fintype.card schema.Rel) ≃ schema.Rel := Equiv.refl _

theorem duplicateNullaryInput_rowcount (k : Nat) :
    ((duplicateNullaryInput k).snapshot (duplicateNullaryInput k).query (0 : Fin 1)).length = k := by
  simp [duplicateNullaryInput]

/-- Concrete kernel-checked witness refuting the tempting row-count bound. -/
theorem sixtyFour_rows_twentyFour_bits :
    ((duplicateNullaryInput 64).encode schemaOrder).length = 24 := by
  decide

theorem rowcount_can_exceed_input_bitlength :
    ∃ x : RationalInput schema 0,
      (x.encode schemaOrder).length < (x.snapshot x.query (0 : Fin 1)).length := by
  refine ⟨duplicateNullaryInput 64, ?_⟩
  rw [sixtyFour_rows_twentyFour_bits, duplicateNullaryInput_rowcount]
  decide

end RV.Extensions.EncodingBoundary
