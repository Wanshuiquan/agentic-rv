module

public import Extensions.TC0Investigation.Validity
public import Extensions.TC0Investigation.DirectParsing.LocalFields
public import Extensions.TC0Investigation.DirectParsing.LocalEdgeCircuit
public import Extensions.TC0Investigation.Arithmetic.SharedAdapter
public import Extensions.TC0Investigation.Arithmetic.ClearedRational
public import Extensions.TC0Investigation.Arithmetic.TupleLookup
public import Extensions.TC0Investigation.EncodingReduction.OccurrencePadding
public import Extensions.TC0Investigation.BoundaryVerification.Contract
public import Extensions.TC0Investigation.BoundaryVerification.CounterDynamics
public import Extensions.TC0Investigation.BoundaryVerification.Sequential.CheckedStream
public import Extensions.TC0Investigation.BoundaryVerification.Sequential.CanonicalBits
public import Extensions.TC0Investigation.BoundaryVerification.Sequential.BinaryRatParser
public import Extensions.TC0Investigation.BoundaryVerification.Construction.CounterSoundness
public import Extensions.TC0Investigation.BoundaryVerification.Construction.CounterCompleteness
public import Extensions.TC0Investigation.BoundaryVerification.Construction.NoBadBranching
public import Extensions.TC0Investigation.BoundaryVerification.Construction.NullaryRows
public import Extensions.TC0Investigation.BoundaryVerification.Construction.RunFold
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.Contraction
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.BoundaryBarrier
public import Extensions.TC0Investigation.TypedResearch20261126.Upper.BinaryRatBridge
public import Extensions.TC0Investigation.TypedResearch20261126.Lower.FieldParity
public import Extensions.TC0Investigation.TypedResearch20261126.Transfer.OriginalBarrier

/-!
# Checked partial results from parallel TC0 route verification

Direct parsing has a constant-depth circuit for the canonical shape of a
candidate natural-number field, plus semantic uniqueness and bounds for
iterated field edges. Canonical payloads are now proved equivalent to
`Nat.bits`; the typed investigation also connects pointwise shape circuits
to exact input slices and proves the total single-BinaryRat language in TC0
with depth 9 and size at most `25 * (N + 1)^3`.
No constant-depth circuit for global boundary reachability
or validity of the complete nested input has been constructed.
The boundary verification modules prove the signed counter's exact equivalence
to canonical natural-stream boundary semantics, with out-of-bounds rejection
and the no-bad-prefix condition. A separate executable checked-prefix parser
also has soundness, completeness, and exact boundary-test correctness. Neither
sequential implementation supplies a constant-depth bound. NoBadBranching
checks a linear-budget family of surviving sign choices, not a TC0 lower bound.
The run-fold bridge now also proves the exact ordered absolute-value semantics
for arbitrary prefixes. A separate explicit Boolean-formula compiler gives
positive even fold weights, sticky safety, valuation-independent raw length,
and a static bit projection into the unchanged natural-field stream language.
The conditional boundary-family consequence supplies constant-depth threshold
circuits for those formulas with a quantified size bound. Together with the
usual logarithmic-depth formula characterization, this exposes an NC1-versus-TC0
barrier for the universal pure-stream parsing obligation; it is not a separation.
A separate typed compiler now reduces Boolean-formula evaluation directly to
the complete unchanged RationalInput validity language for a fixed unary
schema. It tracks rational phases and a valuation-independent row count,
rejects precisely the false evaluations, and gives a static bit projection
with polynomial length for polynomial-size, logarithmic-height formulas.
OriginalBarrier proves the resulting globally bounded formula-circuit family
from the exact DataTC0Statement. This exposes the same nonuniform complexity
barrier for the original total target itself. It does not give a reduction
whose false instances satisfy a promise that inputs are valid.
One BinaryRat field now has an exact executable prefix parser; nullary rows
have zero-length encoding and zero/nonzero snapshot semantics. These results
do not implement the complete nested input parser in constant depth.

The arithmetic route proves division-free evaluation of rational polynomials
and cross-product comparisons. It also unfolds layered shared unweighted
circuits into the target's tree model with at most `S^(d+1)` size. Binary
arithmetic circuits and their bit-length bounds remain separate obligations.
The tuple-lookup module checks raw bit equality of statically selected fields;
it does not supply semantic equality of unreduced rational representations.

Occurrence padding has polynomially many slots at fixed vocabulary and formula,
and repeated value occurrences preserve ordinary existential/universal
quantification. The reduction from the original encoding to those slots is
not supplied by the counting bounds.

Even a fixed tautology recognizes precisely the valid original encodings.
Thus original-bit input validity is a necessary condition for both current
complexity targets. These modules neither prove nor refute `DataTC0Statement`.
-/
