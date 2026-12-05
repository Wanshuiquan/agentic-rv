module

public import Extensions.RQC.Arithmetic.SignDNF
public import Extensions.RQC.Polynomial
public import Mathlib.Basic.Sign.Basic

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic

/-- An arithmetic comparison depends only on the sign of its difference. -/
def acceptsSign {V : Type} : ArithAtom V → SignType → Prop
  | .eq _ _, s => s = 0
  | .ne _ _, s => s ≠ 0
  | .lt _ _, s => s = -1
  | .le _ _, s => s ≠ 1
  | .gt _ _, s => s = 1
  | .ge _ _, s => s ≠ -1

theorem acceptsSign_eval {V : Type} (ν : V → ℝ) (a : ArithAtom V) :
    acceptsSign a (SignType.sign (a.difference.eval ν)) ↔ a.eval ν := by
  cases a <;> simp [acceptsSign, ArithAtom.difference, ArithAtom.eval, Poly.eval,
    sign_eq_zero_iff, sign_eq_one_iff,
    sign_eq_neg_one_iff, sub_eq_zero, sub_pos]

/-- The finite sign condition of one positive or negative literal. -/
def literalAcceptsSign {V : Type} (a : SignedAtom V) (s : SignType) : Prop :=
  if a.2 then acceptsSign a.1 s else ¬ acceptsSign a.1 s

theorem literalAcceptsSign_eval {V : Type} (ν : V → ℝ) (a : SignedAtom V) :
    literalAcceptsSign a (SignType.sign (a.1.difference.eval ν)) ↔ literalSat ν a := by
  simp only [literalAcceptsSign, literalSat, acceptsSign_eval]

/-- Rational-coefficient, parameter-uniform sign determination. The output is
chosen before the valuation; no real constants are added to `Poly`. -/
def FiniteSignQEStatement (σ : Vocabulary) : Prop :=
  ∀ (V : Type) (n : Nat) (p : Fin n → Poly (Option V))
      (condition : (Fin n → SignType) → Prop),
    ∃ χ : FOFormula σ V, QuantifierFreeArithmetic χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ),
        (∃ x, condition (fun i => SignType.sign ((p i).eval (extend ν x)))) ↔
          FOFormula.sat M 0 ν χ

theorem clauseQE_of_finiteSignQE {σ : Vocabulary} (hQE : FiniteSignQEStatement σ) :
    ClauseQEStatement σ := by
  intro V c
  let p : Fin c.length → Poly (Option V) := fun i => (c.get i).1.difference
  let condition : (Fin c.length → SignType) → Prop :=
    fun signs => ∀ i, literalAcceptsSign (c.get i) (signs i)
  obtain ⟨χ, hχ, he⟩ := hQE V c.length p condition
  refine ⟨χ, hχ, ?_⟩
  intro M ν
  rw [← he]
  apply exists_congr
  intro x
  change (∀ a ∈ c, literalSat (extend ν x) a) ↔
    ∀ i, literalAcceptsSign (c.get i)
      (SignType.sign ((c.get i).1.difference.eval (extend ν x)))
  simp only [literalAcceptsSign_eval]
  constructor
  · intro h i
    exact h _ (List.get_mem _ _)
  · intro h a ha
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
    simpa only [hi] using h i

theorem pureRealQE_of_finiteSignQE {σ : Vocabulary} (hQE : FiniteSignQEStatement σ) :
    PureRealQEStatement σ :=
  pureRealQE_iff_clauseQE.mpr (clauseQE_of_finiteSignQE hQE)

end RV.Extensions.RQC.Arithmetic
