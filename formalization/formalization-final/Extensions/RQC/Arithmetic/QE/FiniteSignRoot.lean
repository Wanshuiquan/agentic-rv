module

public import Extensions.RQC.Arithmetic.QE.RootSignDefinability

@[expose] public section

/-!
# Arbitrary finite sign conditions at parameterized roots
-/

namespace RV.Extensions.RQC.Arithmetic.QE

noncomputable section

variable {σ : Vocabulary} {V : Type} {n : Nat}

/-- Some root of `P` realizes a sign word accepted by `condition`, with the
nonzero root-polynomial guard required for finite root determination. -/
def RootCondition
    (P : Polynomial (MvPolynomial V ℚ))
    (Q : Fin n → Polynomial (MvPolynomial V ℚ))
    (condition : (Fin n → SignType) → Prop) (ν : V → ℝ) : Prop :=
  specialize ν P ≠ 0 ∧
    ∃ x, (specialize ν P).eval x = 0 ∧
      condition (fun j => SignType.sign ((specialize ν (Q j)).eval x))

/-- Every fixed condition on signs at roots is quantifier-free definable. -/
theorem qfDefinable_rootCondition
    (P : Polynomial (MvPolynomial V ℚ))
    (Q : Fin n → Polynomial (MvPolynomial V ℚ))
    (condition : (Fin n → SignType) → Prop) :
    QFDefinable σ (RootCondition P Q condition) := by
  classical
  have h := QFDefinable.exists_fintype (σ := σ)
    (fun word : Fin n → SignType => fun ν =>
      condition word ∧ specialize ν P ≠ 0 ∧
        RootSignRealized P Q word ν)
    (fun word => (QFDefinable.const (condition word)).and
      (qfDefinable_nonzero_and_rootSignRealized P Q word))
  refine h.congr ?_
  intro ν
  constructor
  · rintro ⟨word, hcondition, hP, x, hx, hword⟩
    refine ⟨hP, x, hx, ?_⟩
    simpa only [funext hword] using hcondition
  · rintro ⟨hP, x, hx, hcondition⟩
    let word := fun j => SignType.sign ((specialize ν (Q j)).eval x)
    exact ⟨word, hcondition, hP, x, hx, fun _ => rfl⟩

end

end RV.Extensions.RQC.Arithmetic.QE
