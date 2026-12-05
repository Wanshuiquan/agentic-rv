module
public import Extensions.UniformTC0.Routes.Leaves.TimestampRationalEqualityCorrect
public import Extensions.UniformTC0.Routes.Leaves.ValidatorFamilyEndpoint

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampValidatorFamily
open Structured Layout
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorFamily
noncomputable section
variable {σ : Vocabulary} {n : Nat}

abbrev pairLeaf (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :=
  TimestampRationalEqualityCorrect.semanticPairLeaf (n := n) order

def timestampFamily (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Family (ValidatorFamily.inputEncoding σ n) (Layout.width σ n) id :=
  TimestampPairFanout.semanticFamily (pairLeaf (n := n) order)

/-- Complete actual validator family: padding, five structural legality blocks,
    and the concrete signed-rational timestamp-distinctness machine. -/
def validator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    PolynomialFormulaEndpoint.Validator order n :=
  let L := pairLeaf (n := n) order
  ValidatorFamilyEndpoint.semanticValidator order
    (TimestampPairFanout.semanticFamily L)
    (1 + L.leafDepth) (TimestampPairFanout.semanticBudget L)
    (TimestampPairFanout.semanticBudget_poly L)
    (TimestampPairFanout.semanticFamily_depth_le L)
    (TimestampPairFanout.semanticFamily_size_le L)
    (TimestampPairFanout.semanticFamily_eval L)

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampValidatorFamily
