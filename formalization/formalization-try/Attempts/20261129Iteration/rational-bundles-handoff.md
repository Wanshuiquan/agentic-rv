# Rational bundle / addition descriptor iteration

Built with `UV_USE_IO_URING=0 LEAN_NUM_THREADS=2 lake build`:

- `Extensions.UniformTC0.Routes.Arithmetic.AdditionGapMachine`
- `Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery`
- `Extensions.UniformTC0.Routes.Arithmetic.AdditionGapSource`
- `Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorCorrect`

The actual descriptor has 11 serialized fields and three power slots: runtime
`cap = 2^level`, constant radix 4, and `64*cap^3 = 2^(3*level+6)`.  It compiles
tag, arity, cutoff, input, constant, child, and power operations.  The child
transition decodes the redundant-gap coordinate and contains fixed expressions
for every `AdditionSpec.Connected` case.

Semantic audit fixed three bugs during this iteration:

1. tag 0/1 input gates do not require canonical source/variant coordinates;
2. high tag 0/1 columns and tags 11--15 are constant false;
3. radix 4 and padded arity require distinct power slots.

No `sorry`, `axiom`, or `native_decide` occurs in these modules.

Remaining exact obligation: prove evaluation of `edgeBit` on an encoded padded
child iff `AdditionSpec.Connected`, then use decoded-coordinate and fuel
lemmas to construct `SourceContract descriptor` against
`AdditionGapDescriptor.realize`.  `AdditionGapDescriptorCorrect` currently
exports exponent preservation only and intentionally makes no SourceContract
claim.
