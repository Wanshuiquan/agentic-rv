module

public import Extensions.RQC.Arithmetic.RootPurity

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic

variable {σ : Vocabulary}

/-- Eliminate a graph variable using its unique value, in ordinary semantics. -/
theorem exists_graph_atom_iff {V : Type} (M : EventSequence σ) (ν : V → ℝ)
    (g : FOFormula σ (Option V)) (a : ArithAtom (Option V)) (r : ℝ)
    (hunique : ∃! x, FOFormula.sat M 0 (extend ν x) g)
    (hr : FOFormula.sat M 0 (extend ν r) g) :
    FOFormula.sat M 0 ν (.ex (.conj g (.atom a))) ↔ a.eval (extend ν r) := by
  obtain ⟨u, _, hu⟩ := hunique
  constructor
  · rintro ⟨x, hx, ha⟩
    have hxr : x = r := (hu x hx).trans (hu r hr).symm
    simpa only [hxr, FOFormula.sat] using ha
  · intro ha
    exact ⟨r, hr, ha⟩

/-- The chosen QF formula is independent of database/valuation/root values.
The arithmetic-QE premise is explicit and not supplied by this theorem. -/
theorem exists_qf_graph_atom {V : Type} (hQE : PureRealQEStatement σ)
    (g : FOFormula σ (Option V)) (hg : PureArithmetic g)
    (a : ArithAtom (Option V)) :
    ∃ χ : FOFormula σ V, QuantifierFreeArithmetic χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ) (r : ℝ),
        (∃! x, FOFormula.sat M 0 (extend ν x) g) →
        FOFormula.sat M 0 (extend ν r) g →
        (FOFormula.sat M 0 ν χ ↔ a.eval (extend ν r)) := by
  obtain ⟨χ, hχ, heq⟩ := hQE V (.ex (.conj g (.atom a))) (.ex (.conj hg (.atom a)))
  refine ⟨χ, hχ, ?_⟩
  intro M ν r huniq hr
  exact (heq M ν).symm.trans (exists_graph_atom_iff M ν g a r huniq hr)

/-- Bind two independently defined graph values. Under the inner binder,
`none` is the second value and `some none` is the first. -/
def twoGraphAtom {V : Type} (g h : FOFormula σ (Option V))
    (a : ArithAtom (Option (Option V))) : FOFormula σ V :=
  .ex (.ex (.conj (g.rename some)
    (.conj (h.rename shiftDistinguished) (.atom a))))

theorem pure_twoGraphAtom {V : Type} (g h : FOFormula σ (Option V))
    (hg : PureArithmetic g) (hh : PureArithmetic h)
    (a : ArithAtom (Option (Option V))) : PureArithmetic (twoGraphAtom g h a) :=
  .ex (.ex (.conj (hg.rename some) (.conj (hh.rename shiftDistinguished) (.atom a))))

theorem sat_twoGraphAtom {V : Type} (M : EventSequence σ) (ν : V → ℝ)
    (g h : FOFormula σ (Option V)) (a : ArithAtom (Option (Option V))) :
    FOFormula.sat M 0 ν (twoGraphAtom g h a) ↔
      ∃ r s, FOFormula.sat M 0 (extend ν r) g ∧
        FOFormula.sat M 0 (extend ν s) h ∧ a.eval (extend (extend ν r) s) := by
  change (∃ r s, FOFormula.sat M 0 (extend (extend ν r) s) (g.rename some) ∧
    FOFormula.sat M 0 (extend (extend ν r) s) (h.rename shiftDistinguished) ∧
    a.eval (extend (extend ν r) s)) ↔ _
  apply exists_congr
  intro r
  apply exists_congr
  intro s
  have hg : FOFormula.sat M 0 (extend (extend ν r) s) (g.rename some) ↔
      FOFormula.sat M 0 (extend ν r) g := by
    rw [FOFormula.sat_rename]
    rfl
  have hh : FOFormula.sat M 0 (extend (extend ν r) s) (h.rename shiftDistinguished) ↔
      FOFormula.sat M 0 (extend ν s) h := by
    rw [FOFormula.sat_rename]
    have heq : (fun v => extend (extend ν r) s (shiftDistinguished v)) = extend ν s := by
      funext v
      cases v <;> rfl
    rw [heq]
  exact and_congr hg (and_congr hh Iff.rfl)

theorem twoGraphAtom_iff {V : Type} (M : EventSequence σ) (ν : V → ℝ)
    (g h : FOFormula σ (Option V)) (a : ArithAtom (Option (Option V))) (r s : ℝ)
    (hgUnique : ∃! x, FOFormula.sat M 0 (extend ν x) g)
    (hhUnique : ∃! x, FOFormula.sat M 0 (extend ν x) h)
    (hr : FOFormula.sat M 0 (extend ν r) g)
    (hs : FOFormula.sat M 0 (extend ν s) h) :
    FOFormula.sat M 0 ν (twoGraphAtom g h a) ↔ a.eval (extend (extend ν r) s) := by
  rw [sat_twoGraphAtom]
  obtain ⟨u, _, hu⟩ := hgUnique
  obtain ⟨v, _, hv⟩ := hhUnique
  constructor
  · rintro ⟨x, y, hx, hy, ha⟩
    have hxr : x = r := (hu x hx).trans (hu r hr).symm
    have hys : y = s := (hv y hy).trans (hv s hs).symm
    simpa only [hxr, hys] using ha
  · intro ha
    exact ⟨r, s, hr, hs, ha⟩

/-- Uniform arithmetic replacement for a full atom evaluated at two roots.
The atom may contain arbitrary nonlinear combinations of those roots. -/
theorem exists_qf_twoGraphAtom {V : Type} (hQE : PureRealQEStatement σ)
    (g h : FOFormula σ (Option V)) (hg : PureArithmetic g) (hh : PureArithmetic h)
    (a : ArithAtom (Option (Option V))) :
    ∃ χ : FOFormula σ V, QuantifierFreeArithmetic χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ) (r s : ℝ),
        (∃! x, FOFormula.sat M 0 (extend ν x) g) →
        (∃! x, FOFormula.sat M 0 (extend ν x) h) →
        FOFormula.sat M 0 (extend ν r) g → FOFormula.sat M 0 (extend ν s) h →
        (FOFormula.sat M 0 ν χ ↔ a.eval (extend (extend ν r) s)) := by
  obtain ⟨χ, hχ, heq⟩ := hQE V (twoGraphAtom g h a) (pure_twoGraphAtom g h hg hh a)
  refine ⟨χ, hχ, ?_⟩
  intro M ν r s hu hv hr hs
  exact (heq M ν).symm.trans (twoGraphAtom_iff M ν g h a r s hu hv hr hs)

end RV.Extensions.RQC.Arithmetic
