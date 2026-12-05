module
public import Extensions.UniformTC0.LIA.FormulaCircuit.Leaves
public import Extensions.UniformTC0.Routes.Formula.ExplicitOccurrenceSlots

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.ExplicitSlotSemantics
open RV.Extensions Structured
open RV.Extensions.UniformTC0.LIA
open Formula.ExplicitOccurrenceSlots
noncomputable section
variable {σ : Vocabulary} {n N : Nat}

/-- The query-time reference denotes the selected timestamp cell. -/
def physical (x : FixedInput σ n N) : ValueRef σ n N → RatCell σ n N
  | .inl c => c
  | .inr _ => .inl x.query

def refInt (x : FixedInput σ n N) (r : ValueRef σ n N) : Int :=
  cellInt x (physical x r)

theorem cast_refInt (x : FixedInput σ n N) (hx : IntegerInput.IntegerValid x)
    (r : ValueRef σ n N) : x.refValue r = (refInt x r : Real) := by
  cases r with
  | inl c => exact refValue_cell_of_integerValid x hx c
  | inr u => exact refValue_cell_of_integerValid x hx (.inl x.query)

theorem mem_real_active_iff (x : FixedInput σ n N) (hx : IntegerInput.IntegerValid x)
    (z : Int) : (z : Real) ∈ (x.toEvent hx.1).activeDomain ↔
      z ∈ (IntegerInput.toIntDatabase x).activeDomain := by
  rw [FixedInput.mem_toEvent_activeDomain_iff x hx.1,
    mem_intActiveDomain_iff]
  apply exists_congr
  intro o
  apply and_congr Iff.rfl
  rw [refValue_occurrenceCell_of_integerValid x hx o]
  change ((cellInt x (occurrenceCell o) : Real) = (z : Real)) ↔ _
  exact Int.cast_inj

/-- The explicit arithmetic slot decoder covers exactly the integer active
 domain, using the same activity bits as the real database compiler. -/
theorem coversIntegerActiveDomain (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (hx : IntegerInput.IntegerValid x) (z : Int) :
    z ∈ (IntegerInput.toIntDatabase x).activeDomain ↔
      ∃ i : Fin (slotCount σ N), slotActive order x i ∧
        refInt x (slotRef order i) = z := by
  rw [← mem_real_active_iff x hx z, coversActiveDomain order x hx.1]
  apply exists_congr
  intro i
  apply and_congr Iff.rfl
  rw [cast_refInt x hx]
  exact Int.cast_inj

theorem real_times_iff (x : FixedInput σ n N) (hx : IntegerInput.IntegerValid x)
    (r : ValueRef σ n N) :
    x.refValue r ∈ (x.toEvent hx.1).times ↔
      refInt x r ∈ (IntegerInput.toIntDatabase x).times := by
  change x.refValue r ∈ (x.toEvent hx.1).times ↔ refInt x r ∈ IntegerInput.intTimes x
  rw [x.refValue_mem_times_iff hx.1, mem_intTimes_iff]
  apply exists_congr
  intro i
  apply and_congr Iff.rfl
  rw [refValue_occurrenceCell_of_integerValid x hx (.inl i),cast_refInt x hx r]
  exact Int.cast_inj

theorem real_data_iff (x : FixedInput σ n N) (hx : IntegerInput.IntegerValid x)
    (r : ValueRef σ n N) :
    x.refValue r ∈ (x.toEvent hx.1).dataDomain ↔
      refInt x r ∈ (IntegerInput.toIntDatabase x).dataDomain := by
  have h := eval_integerDataLeaf x hx (physical x r)
  rw [Structured.eval_dataLeaf rationalEquality rationalEquality_spec x hx.1] at h
  have he : x.refValue (.inl (physical x r)) = x.refValue r := by
    cases r <;> rfl
  simpa only [he,refInt,IntegerInput.toIntDatabase] using h

theorem real_relation_iff (x : FixedInput σ n N) (hx : IntegerInput.IntegerValid x)
    (r : σ.Rel) (z : ValueRef σ n N) (xs : Fin (σ.arity r) → ValueRef σ n N) :
    RV.Holds (x.toEvent hx.1) (x.refValue z) r (fun i => x.refValue (xs i)) ↔
      (IntegerInput.toIntDatabase x).holds r (refInt x z) (fun i => refInt x (xs i)) := by
  have h := eval_integerRelationLeaf x hx r (physical x z) (fun i => physical x (xs i))
  rw [Structured.eval_relationLeaf rationalEquality rationalEquality_spec x hx.1] at h
  have he : ∀ q : ValueRef σ n N, x.refValue (.inl (physical x q)) = x.refValue q := by
    intro q
    cases q <;> rfl
  simpa only [he,refInt,IntegerInput.toIntDatabase] using h

end
end RV.Extensions.UniformTC0.Routes.LIA.ExplicitSlotSemantics
