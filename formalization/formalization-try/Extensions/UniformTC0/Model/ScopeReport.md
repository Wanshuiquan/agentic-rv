# Uniform TC0 model: checked scope and remaining obligations

## Formalized target

`IndexedCircuit.lean` defines finite topologically numbered DAGs of ordinary
unweighted threshold gates. Acceptance is given by the Boolean equations at
the gates. The model has explicit well-formedness, exact-length edge paths, a
constant-depth predicate, a polynomial gate-count bound, and a language-level
nonuniform predicate. Threshold cutoffs are bounded by `gateCount + 1`; the
last value canonically represents an always-false threshold without allowing
an arbitrarily long label.

`BinaryDirectConnection.lean` defines local queries for gate existence, output,
gate kind and parameters, and edge incidence. Queries use self-delimiting
binary fields. Uniformity requires one finite Mathlib TM2, under step-counted
semantics, to answer every query in time linear in encoded query length. This
is a precise binary direct-connection target. An equivalence theorem to a
particular random-access DLOGTIME convention has not been formalized and is
not claimed.

`Evaluation.lean` constructs the unique valuation satisfying all gate
equations by well-founded recursion on the topological gate number. Thus the
relational acceptance definition is proved total and deterministic; this fact
uses acyclicity and does not assume the intended-shape conditions.

The forgetful theorem
`InBinaryDirectConnectionUniformTC0.toIndexedNonuniform` is proved: removing
the timed machine witness leaves the corresponding indexed nonuniform TC0
statement.

`Unroll.lean` unfolds an indexed DAG through a specified remaining edge-path
depth, padding nonedges by false constants. It proves evaluation preservation,
depth at most twice the path bound, and size at most
`(gateCount + 2)^(depth + 1)`. Consequently
`InBinaryDirectConnectionUniformTC0.toNonuniform` is proved for the existing
tree-shaped `InNonuniformTC0` target. This implication forgets uniformity; it
does not assert that arbitrary tree labels are locally computable.

## Concrete gaps in the existing proof

The existing `ThresholdCircuit` is an inductive tree whose children are Lean
functions. It has no canonical node numbering or direct-connection language.
Its size and depth bounds therefore supply no timed procedure that decides a
gate label or edge from binary indices.

`StructuredDataTC0Statement` and `LengthIndexedDataTC0Statement` choose a tree
separately at each capacity or raw length. Their correctness is restricted to
`FixedInput.Valid`. A stronger theorem needs both a total malformed-input
validator and a locally addressable circuit construction with a fixed timed
query machine. Sequential parser correctness or polynomial construction time
does not imply that local query bound.

The current rectangular encoding has another uniformity gap. Its raw width is
a strictly increasing polynomial expression in capacity, so width determines
capacity mathematically. No linear-in-binary-length algorithm for inverting
that expression has been supplied. Strict monotonicity alone cannot justify a
DLOGTIME wiring algorithm. A dyadic or power-of-two padded layout with fixed
bit fields is a promising stronger encoding because capacity and field offsets
can then be extracted locally; this still needs its own semantic-preservation
and timed-machine proofs.

Several current constructors are `noncomputable` and use finite choice or
semantic indexing. Each use on the eventual wiring path must be replaced by
explicit arithmetic on binary gate-block indices before it can contribute to
the uniform theorem.

## Bounded next lemmas

1. Specify a power-of-two padded structured layout and prove fixed-field
   offset/capacity queries have logarithmic binary-query algorithms.
2. Give explicit gate blocks and local query procedures for every LIA/NRA
   constructor, then conjoin the resulting circuit with total validity.

The final fixed-formula LIA and NRA DLOGTIME-uniform TC0 theorems remain open
until the timed machines in steps 1 and 2 are constructed and verified.
