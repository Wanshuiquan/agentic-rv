module

public import Extensions.RQC.Arithmetic.QE.FiniteSignQE
public import Extensions.RQC.Syntax.Compiler
public import Extensions.Bridges

@[expose] public section

/-!
# Unconditional active-domain quantifier elimination

The pure rational-polynomial real QE theorem and the uniform RQC compiler
supply the original semantic targets without any external-collapse or
arithmetic-QE premise. The output formula is selected before the event
sequence and valuation. This is semantic existence; no TC0 circuit claim is
made here.
-/

namespace RV.Extensions.RQC

/-- Eliminate an unrestricted real existential over any active-domain formula. -/
theorem realExistsElimination (σ : Vocabulary) : RealExistsEliminationStatement σ :=
  realExistsElimination_of_pureRealQE (Arithmetic.QE.pureRealQE σ)

/-- Every formula in the original rational-polynomial FO language has an
active-domain-only equivalent, uniformly over finite event sequences. -/
theorem foCollapse (σ : Vocabulary) : FOCollapseStatement σ :=
  foCollapse_of_realExistsElimination (realExistsElimination σ)

/-- The final temporal semantic core, with no external-collapse hypothesis. -/
theorem finalCore (σ : Vocabulary) : FinalCoreStatement σ :=
  finalCore_of_foCollapse (foCollapse σ)

end RV.Extensions.RQC
