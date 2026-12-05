module

public import Extensions.Targets

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic

/-- Pure ordered-field formulas: no finite-database relation or active binder. -/
inductive PureArithmetic {σ : Vocabulary} : {V : Type} → FOFormula σ V → Prop where
  | atom {V} (a : ArithAtom V) : PureArithmetic (.atom a)
  | neg {V} {φ : FOFormula σ V} : PureArithmetic φ → PureArithmetic (.neg φ)
  | conj {V} {φ ψ : FOFormula σ V} :
      PureArithmetic φ → PureArithmetic ψ → PureArithmetic (.conj φ ψ)
  | ex {V} {φ : FOFormula σ (Option V)} : PureArithmetic φ → PureArithmetic (.ex φ)

/-- The required output of pure arithmetic quantifier elimination. -/
inductive QuantifierFreeArithmetic {σ : Vocabulary} : {V : Type} → FOFormula σ V → Prop where
  | atom {V} (a : ArithAtom V) : QuantifierFreeArithmetic (.atom a)
  | neg {V} {φ : FOFormula σ V} :
      QuantifierFreeArithmetic φ → QuantifierFreeArithmetic (.neg φ)
  | conj {V} {φ ψ : FOFormula σ V} :
      QuantifierFreeArithmetic φ → QuantifierFreeArithmetic ψ →
        QuantifierFreeArithmetic (.conj φ ψ)

/-- The pure arithmetic contract, proved by `Arithmetic.QE.pureRealQE`.
This declaration only defines its statement. -/
def PureRealQEStatement (σ : Vocabulary) : Prop :=
  ∀ (V : Type) (φ : FOFormula σ V), PureArithmetic φ →
    ∃ χ : FOFormula σ V, QuantifierFreeArithmetic χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ),
        FOFormula.sat M 0 ν φ ↔ FOFormula.sat M 0 ν χ

theorem QuantifierFreeArithmetic.onlyAdom {σ : Vocabulary} {V : Type}
    {φ : FOFormula σ V} (h : QuantifierFreeArithmetic φ) : OnlyAdom φ := by
  induction h with
  | atom a => exact .atom a
  | neg h ih => exact .neg ih
  | conj h k ih ik => exact .conj ih ik

theorem QuantifierFreeArithmetic.pure {σ : Vocabulary} {V : Type}
    {φ : FOFormula σ V} (h : QuantifierFreeArithmetic φ) : PureArithmetic φ := by
  induction h with
  | atom a => exact .atom a
  | neg h ih => exact .neg ih
  | conj h k ih ik => exact .conj ih ik

theorem PureArithmetic.sat_independent {σ : Vocabulary} {V : Type}
    {φ : FOFormula σ V} (h : PureArithmetic φ)
    (M N : EventSequence σ) (s t : ℝ) (ν : V → ℝ) :
    FOFormula.sat M s ν φ ↔ FOFormula.sat N t ν φ := by
  induction h with
  | atom a => rfl
  | neg h ih => exact not_congr (ih ν)
  | conj h k ih ik => exact and_congr (ih ν) (ik ν)
  | ex h ih => exact exists_congr (fun x => ih (extend ν x))

end RV.Extensions.RQC.Arithmetic
