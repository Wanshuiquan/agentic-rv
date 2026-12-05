module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapSource

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery

/-- The machine descriptor preserves its runtime dyadic level across every
child transition.  The semantic source contract is deliberately not asserted
in this module; it requires the separate padded-adder realization bridge. -/
theorem exponent_child_exact (s : State) (i : Nat) :
    descriptor.exponent (descriptor.child s i) = descriptor.exponent s := by
  rfl

end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
