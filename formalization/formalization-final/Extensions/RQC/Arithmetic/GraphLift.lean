module

public import Extensions.RQC.Arithmetic.GraphElimination

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic

variable {σ : Vocabulary}

/-- Retain the graph's distinguished variable and insert one parameter binder. -/
abbrev rootLift {V : Type} : Option V → Option (Option V) := shiftDistinguished

theorem rootLift_valuation {V : Type} (ν : V → ℝ) (a r : ℝ) :
    (fun v => extend (extend ν a) r (rootLift v)) = extend ν r := by
  funext v
  cases v <;> rfl

theorem sat_rootLift {V : Type} (M : EventSequence σ) (t : ℝ)
    (g : FOFormula σ (Option V)) (ν : V → ℝ) (a r : ℝ) :
    FOFormula.sat M t (extend (extend ν a) r) (g.rename rootLift) ↔
      FOFormula.sat M t (extend ν r) g := by
  rw [FOFormula.sat_rename, rootLift_valuation]

theorem existsUnique_sat_rootLift {V : Type} (M : EventSequence σ) (t : ℝ)
    (g : FOFormula σ (Option V)) (ν : V → ℝ) (a : ℝ) :
    (∃! r, FOFormula.sat M t (extend (extend ν a) r) (g.rename rootLift)) ↔
      ∃! r, FOFormula.sat M t (extend ν r) g := by
  simp only [sat_rootLift]

theorem sat_parameterRename {V W : Type} (M : EventSequence σ) (t : ℝ)
    (g : FOFormula σ (Option V)) (f : V → W) (ν : W → ℝ) (r : ℝ) :
    FOFormula.sat M t (extend ν r) (g.rename (Option.map f)) ↔
      FOFormula.sat M t (extend (ν ∘ f) r) g := by
  rw [FOFormula.sat_rename]
  have he : (fun v => extend ν r (Option.map f v)) = extend (ν ∘ f) r := by
    funext v
    cases v <;> rfl
  rw [he]

theorem existsUnique_sat_parameterRename {V W : Type} (M : EventSequence σ) (t : ℝ)
    (g : FOFormula σ (Option V)) (f : V → W) (ν : W → ℝ) :
    (∃! r, FOFormula.sat M t (extend ν r) (g.rename (Option.map f))) ↔
      ∃! r, FOFormula.sat M t (extend (ν ∘ f) r) g := by
  simp only [sat_parameterRename]

end RV.Extensions.RQC.Arithmetic
