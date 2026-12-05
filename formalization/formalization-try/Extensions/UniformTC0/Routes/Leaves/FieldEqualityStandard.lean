module

public import Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniformCompletion
public import Extensions.UniformTC0.Model.RandomAccess.StandardTC0

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform

open Model

/-- Adjacent equal-width field equality has a genuine standard random-access
DLOGTIME direct-connection generator.  The same actual serialized machine
handles all seven query tags and rejects malformed odd input lengths. -/
theorem language_inStandardDLogTimeUniformTC0 :
    RandomAccess.InStandardDLogTimeUniformTC0 language := by
  apply RandomAccess.BoolLinearWitness.inStandardDLogTimeUniformTC0
    family 6 1 9 (by omega) family_wellFormed family_depthAtMost
    (fun n => by simpa using family_gateCount_le n)
    family_accepts fieldEqualityWitness

end RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform
