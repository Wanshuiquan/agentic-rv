module

public import Extensions.UniformTC0.LIA.Symbolic.TotalTC0

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

/-! Kernel and edge-case audit for the symbolic Presburger collapse chain. -/

#print axioms Affine.eval_scaledMap
#print axioms Congruence.eval_scaledMap
#print axioms Atom.eval_scaledMap
#print axioms ScaledSubstitution.compile_correct
#print axioms ScaledTemplate.floorNeighborhood_cover
#print axioms ScaledTemplate.negFloorNeighborhood_cover
#print axioms ScaledTemplate.residueRepresentatives_cover
#print axioms EmbeddedFormula.symbolicTemplates_cover
#print axioms EmbeddedFormula.symbolicOneStep
#print axioms symbolicCutResidueElimination
#print axioms presburgerRQC_of_oneStep
#print axioms symbolicPresburgerRQC
#print axioms concreteIntegerFOLeafFamily
#print axioms integerTotal_of_rqc_leafFamily
#print axioms integerTotalTC0

/-- The final theorem has no semantic side condition: for every formula it
returns active-domain-only syntax with equivalence in the output-to-input
direction and its converse. -/
theorem symbolicPresburgerRQC_audit {σ : Vocabulary} {V : Type}
    (φ : EmbeddedFormula σ V) :
    ∃ r : RQResult φ, r.output.OnlyAdom ∧
      ∀ (M : IntEventDatabase σ) (ν : V → Int),
        EmbeddedFormula.sat M ν r.output ↔ EmbeddedFormula.sat M ν φ := by
  rcases symbolicPresburgerRQC φ with ⟨r⟩
  exact ⟨r, r.onlyAdom, r.correct⟩

/-- In particular, collapse correctness is unchanged when the active domain
is empty; active-domain binders simply have no witnesses. -/
theorem symbolicPresburgerRQC_empty_adom {σ : Vocabulary} {V : Type}
    (φ : EmbeddedFormula σ V) (M : IntEventDatabase σ)
    (_hM : M.activeDomain = ∅) (ν : V → Int) :
    ∃ r : RQResult φ, r.output.OnlyAdom ∧
      (EmbeddedFormula.sat M ν r.output ↔ EmbeddedFormula.sat M ν φ) := by
  rcases symbolicPresburgerRQC φ with ⟨r⟩
  exact ⟨r, r.onlyAdom, r.correct M ν⟩

/-- Euclidean residues of negative integers are represented by the same
nonnegative branch interval used by symbolic residue enumeration. -/
theorem negative_integer_residue_audit :
    (-5 : Int) % 3 = 1 ∧ Int.toNat ((-5 : Int) % 3) < 3 := by
  norm_num

/-- The residue lemmas used by both positive- and negative-coefficient cut
branches apply to every integer numerator, including negative values. -/
theorem signed_residue_branch_audit (z : Int) :
    ((Int.toNat (z % (3 : Int)) : Nat) : Int) = z % (3 : Int) ∧
      Int.toNat (z % (3 : Int)) < 3 := by
  exact ⟨ScaledTemplate.actual_residue_cast 3 (by omega) z,
    ScaledTemplate.actual_residue_lt 3 (by omega) z⟩

end RV.Extensions.UniformTC0.LIA
