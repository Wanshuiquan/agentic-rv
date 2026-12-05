# A formula-evaluation reduction using safe fold gates

Update 2026-11-26: a separate direct typed compiler now reaches the complete
unchanged RationalInput validity language, including all outer counts and
canonical rational fields. See
[the two-route report](../../../TypedResearch20261126/Upper/REPORT.md) and
`TypedResearch20261126.Transfer.OriginalBarrier`. The pure-stream scope below
records the earlier construction; it is no longer the strongest checked result.

The new gate identities give a concrete obstruction to an unconditional TC0
construction: a polynomial unary-budget fold can simulate a logarithmic-depth
Boolean formula. The local gates, recursive compiler, sticky safety, unary
serialization, exact canonical-field endpoint equivalence, and static bit
projection are now checked in Lean. `BoundaryBarrier.lean` proves the quantitative
conditional threshold-circuit consequence, with global constants shared across
all source widths and formulas and explicit polynomial-family bounds. The final
translation into equality
of named nonuniform complexity classes is a mathematical corollary using the
standard circuit/formula characterizations; no definition of NC1 or formal
class-equality theorem is introduced here.

## Exact local gadgets (Lean checked)

Use a slot weight B=2w and next slot weight 4B=8w. For 0<=r<=w,

- AND: weights `[w,4w,3w]` map `r+2w*b+8w*c` to `r+2w*(b AND c)`.
- OR: weights `[3w,7w,w,3w]` map the same input to `r+2w*(b OR c)`.
- Push a bit: use `[4w,4w]` for false and `[3w,5w]` for true. The output
  is `r+2w*b`; both choices have total weight `8w`.

Here a weight a means `u -> abs(u-a)`, and Boolean multiplication means either
zero or the indicated weight. For the stronger bounds `3<=r<=w-3`, all three
kinds of gadget avoid every sticky failure `u=a+1`. Those claims are also
checked in Lean. Every weight is positive and even when w is a positive even
integer. The fixed budget of the input gadget is essential to the reduction:
input-dependent lengths would not directly give a projection to raw bits.

For transparency, the four AND traces after successive folds have values

| input bits (b,c) | after w | after 4w | after 3w |
|---|---|---|---|
| 0,0 | w-r | 3w+r | r |
| 1,0 | w+r | 3w-r | r |
| 0,1 | 7w+r | 3w+r | r |
| 1,1 | 9w+r | 5w+r | 2w+r |

For OR the four traces are

| input bits (b,c) | after 3w | after 7w | after w | after 3w |
|---|---|---|---|---|
| 0,0 | 3w-r | 4w+r | 3w+r | r |
| 1,0 | w-r | 6w+r | 5w+r | 2w+r |
| 0,1 | 5w+r | 2w-r | w-r | 2w+r |
| 1,1 | 7w+r | r | w-r | 2w+r |

## Compiler and its induction invariant

Let `B_k = 32 * 4^k`. Compile a Boolean formula whose internal gates are AND
and OR, with literals and constants at leaves. The compiler takes a syntactic
slot parameter k:

- A leaf uses the fixed-budget push at slot B_k, with the leaf's Boolean value.
- An AND node compiles its left child at k, its right child at k+1, then appends
  the AND gadget with B=B_k.
- An OR node does the same with the OR gadget.

The precise inductive statement is:

> For every integer r with `3<=r<=B_k/2-3`, the compiled program maps r to
> `r+B_k*value(formula)` and avoids all sticky failures.

The leaf case is the push lemma. For an internal node the left subtree yields
`r+B_k*b`. This is a valid starting payload for the right subtree because

`3 <= r+B_k*b <= 3*B_k/2-3 <= B_(k+1)/2-3`,

using `B_(k+1)=4B_k`. The right subtree therefore yields
`r+B_k*b+B_(k+1)*c`. The appropriate local gate gives the desired answer.
Safety follows by concatenating the three safe traces. No input-dependent
choice of a program counter or sequential oracle appears in the reduction:
the formula's fixed syntax specifies all blocks and their locations.

Initialize u=1 with the single weight 4; the resulting state is 3 and the step
is safe. Compile the formula at k=0. The result is 3 for false and 35 for true.
Append weight 36. A true result becomes 1 safely (35 is below 36); a false
result becomes 33 safely. Thus final state 1, with no sticky failure, holds
exactly when the input formula evaluates to true.

## Unary budget and projection property

A leaf block has weight sum `4B_k`, an AND block `4B_k`, and an OR block `7B_k`.
If formula size is s and height h, the entire weight sum including initial and
final steps is at most `40 + 224*s*4^h`. Thus logarithmic height and polynomial
size give polynomial unary weight sum.

Encode a positive even weight a as the run `1^(a/2-1)0`. Its bit length is a/2,
so total bit length is half the weight sum. Every syntactic block has a fixed
length independent of the input: both push choices have sum `4B_k`; all gate
blocks are fixed. Within a leaf block, every output bit is therefore a constant,
the leaf's input bit, or its negation. The output is a Boolean projection of the
input, not a sequentially computed encoding. Constants/literal negations can
be supplied directly at leaves.

The run-fold bridge identifies final state 1 with counter debt zero. Together
with the no-bad proof and the existing complete counter characterization, the
resulting bitstream is a natural-stream boundary at its endpoint exactly when
the formula is true. `BoolFormula.formulaBits_boundary_iff` in `StreamReduction.lean`
instantiates the existing endpoint definition and complete counter theorem;
`formulaBits_fields_iff` also states the equivalence directly using the unchanged
`encodeNat` encoder.

## Complexity consequence and its exact scope

A nonuniform fan-in-two Boolean circuit of depth O(log n) unfolds into a formula
of polynomial size and logarithmic height. Push negations to leaves by De Morgan
without increasing its tree size. The construction above yields polynomial-size
fixed-length raw bitstrings by projections. Consequently, the completed compiler and semantic bridge provide the core of
a nonuniform projection reduction from logarithmic-depth formula evaluation to
natural-stream endpoint recognition. Signed literals and constant leaves are
handled by the symbolic-bit substitution in `BoundaryBarrier.lean`.
`circuit_family_for_literal_formulas_of_boundary` places the existential circuit
constants before all source widths and formulas.
`polynomial_circuit_family_for_literal_formulas_of_boundary` also checks the
family-level polynomial bookkeeping: if size is bounded by `(n+1)^a` and
`4^height` by `(n+1)^b`, the inherited threshold family has depth at most `d+1`,
exponent `(a+b)*k`, and coefficient `2*c*133^k`. Only the standard nonuniform
NC1-to-bounded-formula characterization remains external to this development.
Together these give nonuniform NC1-hardness under projections.

If the requested constant-depth polynomial-size unweighted threshold trees
exist for that endpoint predicate, their composition with these projections
puts every nonuniform NC1 language in nonuniform TC0. The reverse inclusion is
standard, so the desired construction would imply nonuniform TC0 = NC1.
This is a conditional complexity barrier, not a proved separation or a proof
that a threshold construction is impossible.

## Scope limitation for the original typed input

This reduction targets arbitrary concatenations of canonical natural fields.
It does not by itself reduce formula evaluation to `ValidInputLanguage`,
`AdomFODataTC0Statement`, or `DataTC0Statement`. The unchanged `RationalInput`
serializer has sign bits, exactly two natural fields per rational, positive
denominators, prefixed row/trace counts, and distinct rational timestamps.
The natural-field boundaries and field counts in the constructed stream depend
on the formula's intermediate values. Inserting rational signs and denominators
at those unknown boundaries would require additional work, not a free projection.
For example, the AND gadget has two below-threshold fold steps when its upper
input is false and none when it is true, so even its number of completed natural
fields need not be input-independent. A fixed row-count wrapper is therefore
not justified. One timestamp avoids pairwise distinctness but does not remove
the remaining alignment and count constraints.

Thus the new barrier applies directly to the proposed universal natural-stream
boundary intermediate theorem. The original typed-language TC0 target remains
open unless a separate reduction into that exact grammar is established.

## Literature context

- Barrington and Corbett, *On the relative complexity of some languages in NC1*:
  https://web.cs.umass.edu/publication/docs/1989/UM-CS-1989-022.pdf . The structured
  language results require their actual grammar hypotheses; prefix freeness
  alone does not provide a raw-stream TC0 parser.
- Krebs, Lange and Ludwig, *Visibly Counter Languages and Constant Depth
  Circuits*, STACS 2015: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2015.594 .
  The visible stack-height decomposition does not supply input-dependent
  header/payload tags for this encoding.
- Cavalar and Oliveira, *Constant-Depth Circuits vs. Monotone Circuits*, CCC 2023:
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol264-ccc2023/LIPIcs.CCC.2023.29/LIPIcs.CCC.2023.29.pdf .
  This records TC0 versus NC1 among unresolved nonuniform circuit-class
  separations. Our conditional consequence is not a proof of a separation.
- The nonuniform fan-in-two circuit-to-formula unfolding used above is described
  explicitly in https://cse.buffalo.edu/~regan/cse682/lectureA05.pdf . Its depth
  is unchanged and its size is at most exponential in that logarithmic depth.

The formula-to-this-exact-code construction above is verified by the local
Lean development. It is not attributed to these background references.


## Verification and proof provenance (2026-11-24)

The final full `lake build` completed successfully (18,605 build jobs). The
project axiom audit reported 598 theorem declarations. A separate explicit-name
audit additionally checked all 84 public theorems declared in `RunFold.lean`
and the eight algebra modules, including their transitive dependencies. Only
`propext`, `Classical.choice`, and `Quot.sound` were permitted. The accepted Lean
sources contain no `sorry`, `admit`, custom `axiom`, or `native_decide`.

Astra supplied the gate route; Sol agents handled the compiler, run-fold bridge,
projection/substitution, and independent mathematical/quantifier review. Ten
DeepSeek Flash tasks were dispatched through the official Broker route with
self-contained Lean snippets. Final responses are preserved under
`../Attempts/result_*.json`; requests are beside them. Accepted fragments were
integrated, repaired where necessary, and checked locally by Lean. The rigidity
and stack-bound suggestions were not needed by the final construction. External
worker responses alone are not treated as proofs.

No unconditional boundary circuit family, `AdomFODataTC0Statement`, or
`DataTC0Statement` is proved by this work. The result is a checked conditional
barrier for the pure natural-field-stream route, not a lower bound or a proof
of impossibility for the original typed language.
