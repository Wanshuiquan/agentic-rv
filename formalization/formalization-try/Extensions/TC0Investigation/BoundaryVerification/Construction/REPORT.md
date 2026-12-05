# Construction review

Update 2026-11-26: the new typed construction reaches exact original input
validity and derives the conditional formula-family bound from DataTC0Statement.
See [the two-route report](../../TypedResearch20261126/Upper/REPORT.md).

Update 2026-11-24: a new checked formula-to-stream reduction identifies a
nonuniform NC1-versus-TC0 barrier for the universal pure-stream boundary target.
See `../Research20261124/Algebra/REDUCTION.md`. The earlier failed-construction rounds below
remain valid historical records; they are no longer the strongest evidence.

## Outcome

Two independent DeepSeek Flash rounds did not produce a sound constant-depth,
polynomial-size threshold formula for the ordered fold or for all natural-stream
boundaries.  This is a failed construction search, not a lower bound.

The exact unresolved operation remains the ordered evaluation, for all
prefixes, of

```text
u_0 = 1
u_(i+1) = |u_i - a_i|
bad_i iff u_i = a_i + 1
```

where the `a_i` are positive even run weights with linear total sum.  The
layered-state recurrence has polynomial DAG size and linear depth.  Expanding
it as a formula can be exponential; neither DAG sharing nor logarithmic-depth
pointer jumping meets the target formula model.

## Accepted partial evidence

`NoBadBranching.lean` proves a linear-budget family which survives every bad
check.  In signed coordinates of magnitude three, `[6,6]` preserves the sign
and `[8,2]` flips it.  Arbitrary block choices start from absolute state one,
end at absolute state one, use positive even weights, and have total weight at
most `12 * choices.length + 8`.  This refutes explicit enumeration of every
sign history as a polynomial construction strategy.  It does not refute a
compressed threshold formula: this particular gadget reduces to parity.

`CounterSoundness.lean` proves that every canonical `encodeNat` field, and
every flat-mapped list of fields, returns the signed counter to zero without
triggering the sticky bad condition.  `CounterCompleteness.lean` proves the
converse with an inductive prefix invariant for completed fields, incomplete
headers, and incomplete payloads.  Its final theorem characterizes every
bounded endpoint exactly by zero final state and no bad prefix.  This completes
the pure-stream counter semantics, but the fold is still sequential and no
parallel circuit follows.

## Rejected or corrected routes

- Enumerating all signed-sum branches gives constant selection depth but
  exponentially many candidates.  The first worker's initial realization
  also contained bad prefixes; it therefore did not establish the claimed
  obstruction on valid inputs.  The compiled no-bad gadget repairs the scope.
- State reachability has only `O(N)` states, but iterating its input-dependent
  transition remains the missing operation.  A polynomial-size layered DAG is
  not a polynomial-size threshold formula after naive unfolding.
- Order-insensitive sums fail: weights `(2,100)` give `99`, while `(100,2)`
  give `97`.  The unrestricted signed-sum minimum gives `97` for `(2,100)` and
  is therefore not the fold.
- A first-round report misstated the rank of `5` in `{1,5,7,11}` and proposed
  boundary statements that omitted the endpoint bound `q <= bits.length`.
  Those statements were not accepted.

## Original encoding bridges

The BinaryRat worker correctly identified the exact local checks: one sign
bit, two canonical natural fields, positive denominator, canonical zero sign,
and exact endpoint.  Its claim that this local parse needs the full global
boundary-family theorem was too strong.  At fixed endpoints, the intermediary
between exactly two natural fields can be enumerated over `0..N`; a constant
number of local-edge layers preserves constant depth.  The global difficulty
is the input-dependent number of nested fields and rows.

`Sequential/BinaryRatParser.lean` now gives an executable raw and checked parser,
proves its exact graph against the unchanged `BinaryRat.encode`, proves prefix
injectivity, and rejects negative zero and zero denominator.  It is a sequential
semantic result; the fixed two-field shape can later be compiled from local-edge
circuits by enumerating one intermediary endpoint.

`NullaryRows.lean` proves that an arity-zero row consumes no encoded bits and
that a nonempty list of nullary rows becomes the singleton empty tuple after
conversion to a `Finset`.  A numeric row count may exceed the input length and
must not be rejected by a `count <= N` guard; only zero versus positive affects
the snapshot, and traversal remains at the post-count endpoint.  Positive fixed
arity permits a count bound once a positive minimum BinaryRat field length is
proved.

The unchanged final statements still link conditionally through the existing
semantic bridge from `FinalCoreStatement` and `AdomFODataTC0Statement` to
`DataTC0Statement`.  No result here proves `AdomFODataTC0Statement`; the typed
parser, rational comparisons, timestamp distinctness, and global
input-dependent traversal remain construction obligations.

## External records

The self-contained requests and exact Broker snapshots are under `Attempts/`.
`result_A_snapshot_1.json` records the first available A reports;
`result_ABC_snapshot.json` records the completed second A round and both B/C
rounds.  Reports were reviewed as suggestions, not accepted as proof evidence.

## Final validation

After integration into `Extensions.TC0Investigation.Results`, `lake build`
completed successfully (18587 build jobs). The project axiom audit passed;
a separate explicit audit forced collection of dependencies for all 60 public
theorems in `BoundaryVerification` and accepted only `propext`, `Classical.choice`,
and `Quot.sound`. All seven external worker threads are recorded as completed
in the final snapshot, and the task-specific Broker process was stopped.
