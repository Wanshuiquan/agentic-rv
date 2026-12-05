module

public import Extensions.UniformTC0.LIA.Collapse
public import Extensions.UniformTC0.LIA.Symbolic.OneStep

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

/-- The cut/residue elimination obligation is discharged by the concrete
finite family of scaled affine substitutions. -/
theorem symbolicCutResidueElimination : CutResidueEliminationObligation := by
  intro σ V body hbody
  exact ⟨body.symbolicOneStep hbody⟩

/-- Presburger restricted-quantifier collapse, obtained by applying the
structural compiler to concrete symbolic one-step elimination. -/
theorem symbolicPresburgerRQC : PresburgerRQCObligation :=
  presburgerRQC_of_oneStep symbolicCutResidueElimination

end RV.Extensions.UniformTC0.LIA
