module

public import Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniformComplete
public import Extensions.UniformTC0.Model.RandomAccess.StandardTC0

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniform
open Model

/-- Arbitrary-width binary unsigned comparison has polynomial-size depth-five
threshold circuits with a genuine standard random-access DLOGTIME local-query
machine. All range tests, odd-length rejection, tags, and arithmetic predicates
are implemented by the explicit machine `comparatorWitness`. -/
theorem unsignedComparison_inStandardDLogTimeUniformTC0 :
    RandomAccess.InStandardDLogTimeUniformTC0 unsignedComparisonLanguage := by
  apply RandomAccess.BoolLinearWitness.inStandardDLogTimeUniformTC0
    unsignedComparisonFamily 5 1 9 (by omega)
    unsignedComparisonFamily_wellFormed unsignedComparisonFamily_depthAtMost
    (fun n => by simpa using unsignedComparisonFamily_gateCount_le n)
    unsignedComparisonFamily_accepts comparatorWitness

end RV.Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniform
