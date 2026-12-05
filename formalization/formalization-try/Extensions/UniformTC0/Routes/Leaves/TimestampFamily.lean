module
public import Extensions.UniformTC0.Routes.Leaves.TimestampPairFanout
public import Extensions.UniformTC0.Routes.Leaves.ValidatorFamilyEndpoint

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampFamily
open Structured
open RV.Extensions.UniformTC0.Routes.Formula
noncomputable section
variable {σ : Vocabulary} {n : Nat}

/-- The exact timestamp-pair leaf closes the complete normalized validator
endpoint without any further descriptor or machine assumptions. -/
def timestamps
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (L : TimestampPairFanout.PairLeaf (n := n) order) :=
  TimestampPairFanout.family L

@[simp] theorem timestamps_source
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (L : TimestampPairFanout.PairLeaf (n := n) order) (k : Nat) :
    (timestamps order L).source k = PolynomialValidator.timestampsDistinct order :=
  TimestampPairFanout.family_source L k

/-- Fully concrete validator package obtained from the arithmetic pair leaf. -/
def validator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (L : TimestampPairFanout.PairLeaf (n := n) order) :
    PolynomialFormulaEndpoint.Validator order n :=
  ValidatorFamilyEndpoint.validator order (timestamps order L)
    (timestamps_source order L)

/-- Fully concrete validator package for a direct arithmetic timestamp tree,
using semantic equivalence and the pair leaf's derived resource bounds. -/
def semanticValidator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (L : TimestampPairFanout.SemanticPairLeaf (n := n) order) :
    PolynomialFormulaEndpoint.Validator order n :=
  ValidatorFamilyEndpoint.semanticValidator order
    (TimestampPairFanout.semanticFamily L) (1+L.leafDepth)
    (TimestampPairFanout.semanticBudget L)
    (TimestampPairFanout.semanticBudget_poly L)
    (TimestampPairFanout.semanticFamily_depth_le L)
    (TimestampPairFanout.semanticFamily_size_le L)
    (TimestampPairFanout.semanticFamily_eval L)


end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampFamily
