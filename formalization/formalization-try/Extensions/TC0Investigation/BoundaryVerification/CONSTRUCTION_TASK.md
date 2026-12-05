# Construction task and acceptance boundaries

## Fixed target and input

Keep `Targets.lean` unchanged. The eventual goals are `AdomFODataTC0Statement`
and `DataTC0Statement` for the existing `RationalInput.encode`, including
rejection of malformed inputs. The circuit model is unweighted threshold
formulas over original input bits. A fixed schema/formula may affect constants;
input length, input values, and candidate endpoints may not.

## A — Priority: construct the missing parallel circuit

For the homogeneous natural-field stream, prove the existing
`BoundaryCircuitFamilyStatement` in `Contract.lean`: common natural constants
d,k,c with c>0 and a circuit for every N,q<=N, reading N original wires,
correct on every input, depth<=d, size<=c*(N+1)^k.

Candidate mathematical kernel: process runs `1^r 0` with odd state u0=1,
even positive weight a=2*(r+1), next u=abs(u-a). A zero is invalid iff
u=a+1 before the update. Sum of weights<=2N; at a trailing run of R ones,
a boundary occurs iff u=2R+1 and no earlier invalid zero. Prefix values are
needed for all boundary positions. Small tests and local identities exist;
a full Lean semantic bridge and constant-depth ordered iteration do not.

The coordinator gives each bounded construction segment to 2–3 independent
DeepSeek Flash workers, reviews the answers, and requests corrections/Lean
lemmas for promising constructions. First round: three complementary
constructions of this kernel or direct boundaries. Outputs must explicitly
specify gates, depth, size, and input encoding; algorithms alone do not suffice.

Disallowed shortcuts: input-dependent oracle gates; arbitrary reachability;
assuming iteration of TC0 operations remains TC0; exponential DNF; replacing
the ordered fold by an unordered sum/partition; silently changing the encoding
or using a promise that all inputs are valid. Shared circuits are permitted
only with a proved constant-depth, polynomial-size translation to the target.

## B — Homogeneous stream

Connect any sound construction to exact `encodeNat` prefix semantics. Include
canonical last payload bit, zero code, empty stream, incomplete fields, all
prefix endpoints, and a sticky invalidity flag. Prove correctness and actual
circuit bounds; a sequential parser is a separately labelled partial result.
Root owns `Sequential/`; coordinator owns `Construction/`. Preserve others'
edits. CounterDynamics currently proves local identities only.

## C — Original nested input and statements

Pure natural-field streams are not complete RationalInput encodings. Account
for sign bits; positive denominator; canonical sign/negative zero; variable
row/time counts; fixed relation arities; exact end of input; query bounds;
rational timestamp distinctness; and unreduced rational value comparisons.
Nullary rows consume zero bits, so numeric row counts need not be <=N.
No reduction establishing homogeneous stream recognition as sufficient for
complete input recognition has been supplied. Prove the needed typed parsing,
relation access, and binary arithmetic bounds before using the existing
finite-domain compiler and semantic collapse to reach the original statements.

## Evidence and integration

No sorry, custom axioms, or native-evaluation axioms. Distinguish a definition
of an open proposition from a proof, and a conditional theorem from an
unconditional result. Record external tasks and outputs, review failures with
specific counterexamples, compile accepted Lean, and run the project axiom
audit. External workers get only self-contained necessary proof snippets in
an isolated read-only staging directory, never repository access or secrets.
A mathematical obstacle must be reported precisely, not reclassified as a
Lean syntax issue or asserted to be a public open problem.
