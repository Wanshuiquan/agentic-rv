module

public import Extensions.UniformTC0.Routes.Leaves.DatabaseBit
public import Extensions.UniformTC0.Routes.Leaves.FieldEquality
public import Extensions.UniformTC0.Routes.Leaves.ValidatorIndexed

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves

#print axioms explicitUsed_iff_used
#print axioms FieldEquality.accepts_iff
#print axioms FieldEquality.accepts_at_iff
#print axioms Padding.accepts_iff_canonicalPadding
#print axioms DatabaseBit.bit_eq_wireValue_of_represents
#print axioms ValidatorIndexed.circuit_wellFormed
#print axioms ValidatorIndexed.circuit_depthAtMost
#print axioms ValidatorIndexed.accepts_iff_validImage
#print axioms ValidatorIndexed.circuit_gateCount_le

end RV.Extensions.UniformTC0.Routes.Leaves
