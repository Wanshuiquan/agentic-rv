# Positive `encodeNat` boundary verification

This note concerns the unchanged code

```text
C = {0} union {1^k 0 w 1 : |w| = k-1, k >= 1}.
```

It gives an exact global recurrence, but it does **not** claim that the
recurrence has a constant-depth polynomial-size circuit.
This is the natural-field stream subproblem, not the complete nested
`RationalInput` format, which also contains signs and schema-dependent counts.
`CounterDynamics.lean` checks the local transition identities. The global
decoder equivalence below is a mathematical argument checked on finite
examples, not yet a Lean theorem connecting the decoder to `NatStreamBoundary`.

## A signed streaming state

Let `s` be the decoder state after a prefix.  State `s = 0` is a field
boundary, `s > 0` is the number of unary-header ones seen before a delimiter,
and `s < 0` means that `-s` payload bits remain.  Starting at `s = 0`, one
input bit acts as follows:

```text
bit 1:  s <- s + 1
bit 0:  if s >= 0 then s <- -s else s <- s + 1
```

There is one additional rejection condition: reading `0` in state `s = -1`
would close a positive field with final payload bit zero.  Apart from this
flag, a prefix is a valid field boundary exactly when `s = 0` and no
canonical rejection has occurred in that prefix.

The transition follows directly from the code shape.  Header ones increment
`s`; the first zero reflects the header count to a negative payload count;
payload symbols increment that negative count independently of their values;
and its last symbol must be one.

## Compression by runs ending in zero

Write an input uniquely as

```text
1^r[0] 0  1^r[1] 0 ... 1^r[m-1] 0  1^R.
```

At the start of run number `i` (after the preceding zero, if any), put
`t_i = -s`, with `t_0 = 0` before any input.  Processing `1^r[i] 0` gives

```text
t_(i+1) = r[i] - t_i       if t_i <= r[i],
          t_i - r[i] - 1   if t_i >  r[i].
```

The zero is a noncanonical positive-field terminator exactly when

```text
t_i = r[i] + 1.
```

Using the always-positive odd state `u_i = 2 t_i + 1` and the positive even
run weight `a_i = 2(r[i] + 1)`, the recurrence becomes the particularly small
form

```text
u_0 = 1,
u_(i+1) = |u_i - a_i|,
bad at zero i iff u_i = a_i + 1.
```

The whole string is in `C*` exactly when no zero is bad and

```text
u_m = 2R + 1.
```

All values are `O(N)`, and the sum of the even weights is at most `2N`.
Equivalently, the pure `C*` parser is the imbalance process for greedy list
scheduling on two machines, starting with imbalance one and assigning unary
jobs of sizes `a_i` to the currently lighter machine.

## Recovering every boundary

Suppose all preceding zeros are nonbad.  During run `1^r[i]`, after `ell`
ones the signed state is `ell - t_i`.  Hence that run contains a boundary
exactly at `ell = t_i` when `t_i <= r[i]`.  The zero following the run leaves a
valid boundary exactly when `t_i = r[i]`; the other way the absolute-value
recurrence can produce zero distance, `t_i = r[i] + 1`, is precisely the bad
final-payload-zero case.  The same `ell = t_m` rule applies to the trailing
run.  Thus all boundary bits reduce to all prefix values of the fold
recurrence plus prefix-OR of the bad flags.

## What this does and does not resolve

Extracting run positions and lengths and implementing individual arithmetic
steps are separate circuit obligations; this note does not provide those
circuits. The main unprovided acceleration is to evaluate the ordered recurrence

```text
x <- |x - a_i|
```

for a linear number of unary-total, positive even `a_i`, and preferably to
produce all its prefix values.  No constant-depth polynomial-size
construction for that ordered iteration is supplied here.

Two tempting simplifications are false:

* The folds are order-sensitive: from `x = 1`, weights `(2, 100)` give `99`,
  while `(100, 2)` give `97`.
* The nested result is not the minimum unrestricted signed sum.  For
  `(2, 100)`, the nested result is `99`, whereas
  `min |1 +/- 2 +/- 100| = 97`.

Consequently, replacing the recurrence by a commutative aggregate or an
unconstrained partition computation loses its ordered control decisions.
The central unresolved obligation along this proposed route to
`BoundaryCircuitFamilyStatement` is a TC0 acceleration theorem for this
restricted fold process. Local-edge circuits do not provide that acceleration.

Even a solution for pure `C*` does not by itself prove the full input parser
bound: signs interrupt natural fields, and input values determine the numbers
of rows and time blocks. No reduction establishing that this homogeneous
stream problem is necessary or sufficient for full `ValidInputLanguage` has
been supplied. A full parser must also establish typed traversal, exact end
of input, positive denominators, canonical signs, query bounds, and timestamp
distinctness.

The reproducible `check_boundaries.py` compares direct canonical parsing,
the signed decoder, and the run-fold decoder on every binary string of length
at most 14: all 32,767 strings and 458,753 prefix endpoints agreed. A malformed
suffix does not erase earlier valid boundaries, while a malformed prefix
cannot regain validity. This finite check is not a proof of correctness or
of circuit complexity.
