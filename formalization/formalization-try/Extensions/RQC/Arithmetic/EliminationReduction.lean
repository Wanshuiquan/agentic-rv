module

public import Extensions.RQC.Arithmetic.Interface

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic

/-- The one-variable, quantifier-free input problem for a symbolic RCF algorithm.
This is an open proposition, not an assumed elimination oracle. -/
def OneVariableQEStatement (σ : Vocabulary) : Prop :=
  ∀ (V : Type) (φ : FOFormula σ (Option V)), QuantifierFreeArithmetic φ →
    ∃ χ : FOFormula σ V, QuantifierFreeArithmetic χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ),
        FOFormula.sat M 0 ν (.ex φ) ↔ FOFormula.sat M 0 ν χ

theorem pureRealQE_of_oneVariableQE {σ : Vocabulary}
    (hQE : OneVariableQEStatement σ) : PureRealQEStatement σ := by
  intro V φ hφ
  induction hφ with
  | atom a => exact ⟨.atom a, .atom a, fun _ _ => Iff.rfl⟩
  | neg h ih =>
      obtain ⟨χ, hχ, heq⟩ := ih
      exact ⟨.neg χ, .neg hχ, fun M ν => not_congr (heq M ν)⟩
  | conj h k ih ik =>
      obtain ⟨χ, hχ, heq⟩ := ih
      obtain ⟨η, hη, heqη⟩ := ik
      exact ⟨.conj χ η, .conj hχ hη, fun M ν => and_congr (heq M ν) (heqη M ν)⟩
  | ex h ih =>
      obtain ⟨χ, hχ, heq⟩ := ih
      obtain ⟨η, hη, heqη⟩ := hQE _ χ hχ
      refine ⟨η, hη, fun M ν => ?_⟩
      exact (exists_congr (fun x => heq M (extend ν x))).trans (heqη M ν)

theorem pureRealQE_iff_oneVariableQE {σ : Vocabulary} :
    PureRealQEStatement σ ↔ OneVariableQEStatement σ := by
  constructor
  · intro h V φ hφ
    exact h V (.ex φ) (.ex hφ.pure)
  · exact pureRealQE_of_oneVariableQE

end RV.Extensions.RQC.Arithmetic
