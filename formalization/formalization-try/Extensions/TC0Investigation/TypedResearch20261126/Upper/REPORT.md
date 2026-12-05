# Typed original-encoding upper route

## Checked result

The exact total language consisting of one unchanged `BinaryRat.encode` word
is in the target `InNonuniformTC0` model.  `BinaryRatBridge.lean` supplies a
family with depth 9, exponent 3, and coefficient 25.  It rejects malformed
unary headers, noncanonical payloads, negative zero, denominator zero, trailing
bits, and missing bits.

The proof has no promise-valid step.  `CanonicalNatBridge.lean` proves both
directions between the pointwise `CanonicalNatShape` predicate and an actual
`encodeNat` prefix with the exact remaining suffix.  `BinaryRatBridge.lean`
then proves the analogous result for the unchanged typed rational encoder.

The rational edge equivalence requires `q ≤ N`.  Without this hypothesis the
statement is false because every `drop q` with `q > N` is empty.  For example,
the five-bit encoding of numerator zero and denominator one satisfies the
prefix equation at `p = 0, q = 6`, while the typed shape's endpoint is 5.

## Fixed field counts

For every externally fixed number `r` of rational fields, the same construction
can OR over all `r-1` candidate internal endpoints and AND the `r` local edge
circuits.  Since `r` is fixed, this has constant depth and polynomial formula
size (a deliberately loose bound is `O(N^(r+2))`).  The checked `r = 1` case is
the semantic and circuit base.  This observation does not handle a field count
decoded from the input.

## Precise residual for `RationalInput.encode`

The timestamp count and every relation row count are decoded natural values.
Recognizing the full encoding therefore requires choosing the endpoint reached
after a data-dependent number of variable-width typed records.  Local natural
edges and local rational edges are in constant depth, but their unbounded
functional iteration is not supplied by those circuits or by the verified
sequential parser.  A proof of the complete upper bound still needs a new
constant-depth construction for these declared-count repetitions, or a theorem
that the full typed grammar avoids that iteration.  No such theorem is claimed
here.


## Parallel lower route: exact original validity (2026-11-26)

The separate typed compiler in `../Gates/` and `../Lower/` now establishes
`formulaInputBits_valid_iff`: the complete unchanged unary-schema input is
valid exactly when the source Boolean formula evaluates to true. The wrapper
uses one timestamp, one unary relation, zero free values, and a row count
`2 * phi.size + 1` fixed by syntax. The scanner/codec equivalence checks
canonical numerators, positive denominators, signs, and exact consumption.
This is a new direct typed reduction, not an assumption that the earlier
natural-stream reduction automatically survives the outer grammar.

`../Transfer/InputProjection.lean` proves that output bits are constants or
source literals and that length is at most
`1000 * (phi.size + 1) * 4^phi.height`. For signed/constant formulas with
size at most `(n+1)^a` and `4^height` at most `(n+1)^b`, length is at most
`2000 * (n+1)^(a+b)`.

`../Transfer/OriginalBarrier.lean` derives from the exact original
`DataTC0Statement` a constant-depth polynomial-size threshold circuit family
for all these formulas. Depth, exponent, and coefficient are quantified before
all input widths and formulas. The named-class interpretation, using the
standard logarithmic-depth formula characterization of NC1 and TC0 contained
in NC1, is nonuniform TC0 = NC1. That class characterization is external to
the Lean development; the quantitative conditional theorem itself is checked.
See [Hesse, Allender and Barrington](https://www.cs.rutgers.edu/~allender/papers/division.pdf)
for circuit-class definitions and their relationship.

This is not a separation theorem and does not disprove the original target.
False assignments produce invalid encodings, so it does not establish hardness
for a promise problem that only accepts already-valid inputs. It does obstruct
a TC0 conversion that both preserves the original total language and handles
invalid encodings correctly, assuming TC0 differs from NC1.

Seven external DeepSeek Flash tasks supplied candidate local proofs; the
accepted proofs were repaired and checked locally. Astra developed the typed
gates and length bounds; Sol coordinated the two routes and reviewed the
composition. Candidate responses are retained under `../Attempts/`; only Lean
kernel-checked declarations are used in the final theorem.

## Final verification

- Full project `lake build` succeeded (18,639 build jobs).
- Explicit name-based axiom audit passed for all 97 public theorems in the
  17 new Lean modules, including transitive dependencies. Only `propext`,
  `Classical.choice`, and `Quot.sound` are allowed.
- No `sorry`, `admit`, custom `axiom`, or `native_decide` occurs in the new
  Lean files.
- Supplemental executable checks compared the scanner with decoding on all
  32,767 bit strings of length at most 14 and checked 128 small compiled
  formula/valuation cases. These checks supplement the kernel proofs.
