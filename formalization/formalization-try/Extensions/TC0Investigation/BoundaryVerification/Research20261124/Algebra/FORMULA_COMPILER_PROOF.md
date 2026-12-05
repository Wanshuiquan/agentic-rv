# Formula compiler proof record

`FormulaCompiler.lean` checks the recursive part of the reduction from a fixed
fan-in-two Boolean formula to the unchanged absolute-value fold.  Its syntax is
generic in the leaf type:

```text
BoolFormula Atom := lit Atom | and formula formula | or formula formula
```

For a valuation `v : Atom -> Bool`, compilation at scale `w` uses these
blocks:

- false leaf `[4w,4w]`, true leaf `[3w,5w]`;
- left child at `w`, right child at `4w`;
- AND contraction `[w,4w,3w]`;
- OR contraction `[3w,7w,w,3w]`.

The checked invariant `foldAbs_compile` says that for `0 <= r <= w`,

```text
foldAbs (compile v phi w) r = r + (if eval v phi then 2w else 0).
```

After the left subtree the state is `r+2w*b`, which lies in `[0,4w]`.
The right subtree therefore applies its induction hypothesis at scale `4w`.
The two child payloads occupy the `2w` and `8w` slots consumed by the checked
local AND or OR identity.

`noBadFold_compile` proves the stronger malformed-input condition.  Under
`3 <= r <= w-3`, the entire compiler avoids every state/weight pair satisfying
`u=a+1`.  The right-child residual obeys

```text
3 <= r+2w*b <= 4w-3.
```

The theorem composes child safety with `noBadFold_append` and the local safe
gate lemmas.  Thus the reduction preserves the sticky rejection semantics; it
does not merely compute the final fold value.

At the root, prepend weight `4`, compile with `w=16`, and append weight `36`.
The initial state `1` becomes `3`.  Compilation returns `3` for false and `35`
for true.  The final weight maps these to `33` and `1`, respectively, without a
bad transition.  `StreamReduction.lean` checks the resulting equivalence

```text
NatStreamBoundary formulaBits formulaBits.length <-> eval v phi = true.
```

Every compiled weight is positive and even (`compile_weights`), so
`WeightedStream.lean` can serialize it as the run `1^(a/2-1)0`.  The two leaf
choices have equal weight sum `8w`.  More generally `compile_sum` proves

```text
sum (compile v phi w) = weightCoefficient(phi) * w,
```

independent of `v`.  `BitProjection.lean` strengthens this to a static raw-bit
template: every output bit is a constant or a two-entry truth table of one
leaf atom.

The checked size functions satisfy

```text
weightCoefficient(phi) <= 14 * size(phi) * 4^height(phi),
formulaBits.length = 20 + 8 * weightCoefficient(phi),
formulaBits.length <= 20 + 112 * size(phi) * 4^height(phi).
```

Consequently a polynomial-size, logarithmic-height formula gives a
polynomial-length raw stream.  For each input length, the formula syntax and
gate types are fixed; only leaf valuations vary.  This is the exact setting
for nonuniform NC1: a bounded-fan-in depth-`O(log n)` circuit can be unfolded
to a polynomial-size formula and negations can be pushed to leaf atoms.

This establishes a conditional barrier rather than an unconditional lower
bound.  `BoundaryBarrier.lean` proves that an assumed constant-depth,
polynomial-size threshold family for the boundary predicate composes with the
static template, adding one depth level and at most doubling formula size.
Combining this with the standard circuit-to-formula unfolding would put every
nonuniform NC1 predicate in nonuniform TC0.  A full formalization of the NC1
class and that standard unfolding is outside these modules; the fixed-formula
conditional circuit statement is already explicit and quantitative.
