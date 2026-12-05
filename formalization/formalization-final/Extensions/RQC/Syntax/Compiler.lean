module

public import Extensions.RQC.Syntax.Compiler.Menu

@[expose] public section

/-!
# Conditional real-existential compiler

Assuming quantifier elimination for pure real arithmetic, this module compiles
one unrestricted real existential over an active-domain formula into an
`OnlyAdom` formula. Database atoms are first normalized away from the target;
the fixed finite candidate menu is then compiled using QF root graphs.
-/

namespace RV.Extensions

noncomputable section

open RQC
open RQC.Syntax
open RQC.Syntax.Compiler

/-- Pure real quantifier elimination implies the requested one-variable RQC
elimination statement. The output formula is fixed before the event sequence
and valuation are supplied. -/
theorem realExistsElimination_of_pureRealQE {σ : Vocabulary}
    (hQE : RQC.Arithmetic.PureRealQEStatement σ) :
    RealExistsEliminationStatement σ := by
  intro V ψ hψ
  obtain ⟨ψn, hψn, hdb, hnorm⟩ := exists_database_normal_form ψ hψ
  refine ⟨compileCandidates hQE ψn,
    compileCandidates_onlyAdom hQE hψn hdb, ?_⟩
  intro M ν
  have hexNorm : FOFormula.sat M 0 ν (.ex ψ) ↔
      FOFormula.sat M 0 ν (.ex ψn) := by
    exact exists_congr (fun x => (hnorm M 0 (extend ν x)).symm)
  exact hexNorm.trans ((real_exists_iff_uniform_candidate M ν ψn hψn).trans
    (sat_compileCandidates_iff hQE M ν hψn hdb).symm)

end

end RV.Extensions
