module

public import Extensions.UniformTC0.Routes.Formula.FixedDyadicTable

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.GateBlock

/-- A threshold-root edge can be queried using only one block's output.
No enumeration of all child blocks occurs in this Boolean expression. -/
def rootLookup {arity width : Nat} (output : Fin arity → Fin width)
    (child : Nat) : Bool :=
  if h : child / width < arity then
    decide (child % width = (output ⟨child / width, h⟩).val)
  else false

theorem rootLookup_iff {arity width : Nat} (hw : 0 < width)
    (output : Fin arity → Fin width) (child : Nat) :
    rootLookup output child = true ↔
      ∃ i : Fin arity, child = i.val * width + (output i).val := by
  constructor
  · intro h
    unfold rootLookup at h
    split at h
    next hi =>
      refine ⟨⟨child / width, hi⟩, ?_⟩
      have he : child % width = (output ⟨child / width, hi⟩).val := of_decide_eq_true h
      have hd := Nat.div_add_mod child width
      simpa only [he, Nat.mul_comm] using hd.symm
    next hi => simp at h
  · rintro ⟨i, rfl⟩
    have hdiv : (i.val * width + (output i).val) / width = i.val := by
      simp [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt (output i).isLt]
    have hmod : (i.val * width + (output i).val) % width = (output i).val := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt (output i).isLt]
    simp only [rootLookup, hdiv, i.isLt, ↓reduceDIte, hmod]
    rfl

end RV.Extensions.UniformTC0.Routes.Formula.GateBlock
