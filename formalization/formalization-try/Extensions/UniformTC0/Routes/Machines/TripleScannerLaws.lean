module

public import Extensions.UniformTC0.Routes.Machines.TripleScanner

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.TripleScanner

/-- An absorbing finite control state remains absorbing on every triple of
payload words, including exhausted streams and different word lengths. -/
theorem result_absorbing (A : Automaton) (q : A.Q)
    (hq : ∀ a b c, A.transition q a b c = q)
    (left middle right : List Bool) : result A q left middle right = q := by
  by_cases h : left = [] ∧ middle = [] ∧ right = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact result_empty A q
  · rw [result.eq_def]
    simp only [h, ↓reduceDIte, hq]
    exact result_absorbing A q hq left.tail middle.tail right.tail
termination_by left.length + middle.length + right.length
decreasing_by cases left <;> cases middle <;> cases right <;> simp_all <;> omega

/-- Finite-state invariants lift to the complete synchronous scan. -/
theorem result_invariant (A : Automaton) (P : A.Q → Prop)
    (hstep : ∀ q a b c, P q → P (A.transition q a b c))
    (q : A.Q) (hq : P q) (left middle right : List Bool) :
    P (result A q left middle right) := by
  by_cases h : left = [] ∧ middle = [] ∧ right = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    simpa only [result_empty] using hq
  · rw [result.eq_def]
    simp only [h, ↓reduceDIte]
    exact result_invariant A P hstep _ (hstep _ _ _ _ hq)
      left.tail middle.tail right.tail
termination_by left.length + middle.length + right.length
decreasing_by cases left <;> cases middle <;> cases right <;> simp_all <;> omega

end RV.Extensions.UniformTC0.Routes.Machines.TripleScanner
