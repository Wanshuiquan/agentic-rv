# Unary list scheduling: literature and an NC1 barrier

## Result of this route

The unary-budget restriction does not make the ordered absolute-difference
fold an evident TC0 problem.  In fact, the endpoint problem already simulates
every nonuniform NC1 family by an extremely local reduction.  The reduction
uses only positive even weights, has polynomial total weight, produces a
fixed-length candidate bitstream, has no bad prefix, and is a concatenation of
canonical natural fields exactly in the accepting case.

Consequently, an unconditional nonuniform TC0 construction for all these
canonical streams would prove

```text
NC1 = TC0.
```

This is a conditional barrier, not a separation.  It also explains why the
older P-completeness proof is simultaneously relevant in shape and
insufficient in size: its exponentially separated labels can be replaced by
polynomial labels when the source computation has logarithmic depth and is
evaluated depth first.

## Fold and stream convention

For a list of positive even weights `a_1,...,a_k`, put

```text
u_0 = 1
u_(i+1) = |u_i-a_i|.
```

The sticky failure at job `i` is `u_i=a_i+1`.  The zero-terminated run block
for `a` is

```text
E(a) = true^(a/2-1) ++ [false].
```

Thus `E(a_1)++...++E(a_k)` has length `N=sum_i a_i/2`.  These blocks are not
individually `encodeNat` fields: a field also has a binary payload.  The
results in `Construction/RunFold.lean` identify this candidate stream scan
with the ordered fold and identify the sticky zero failure with the displayed
bad equality.  `CounterCompleteness.lean` then says that final counter zero
plus no bad step is equivalent to the whole candidate prefix being a
concatenation of canonical `encodeNat` fields.

The construction below starts with `[4]`, so `u` becomes `3`.  It finishes
with `[36]`: state `35` becomes `1`, while state `3` becomes `33`.  Neither
endpoint is bad for the final weight.  Hence final state `1` is exactly the
Boolean true outcome.

## Constant-size Boolean gadgets

Use a scale `B` divisible by `32` and an accumulator

```text
x = r + B*b + 4B*c,       b,c in {0,1},       3 <= r <= B/2-3.
```

Direct four-case calculation gives

```text
AND_B = [B/2, 2B, 3B/2]
fold(AND_B,x) = r + B*(b AND c),

OR_B  = [3B/2, 7B/2, B/2, 3B/2]
fold(OR_B,x)  = r + B*(b OR c).
```

In the notation of `Algebra/GateGadgets.lean`, set `B=2*w`.  These are the
already proved theorems `spaced_and` and `spaced_or`.  The same file proves
`spaced_and_noBad` and `spaced_or_noBad` under exactly the useful residual
range.

There is also a fixed-budget conditional push.  To add `B` when a leaf bit is
true and add zero when it is false, use

```text
PUSH_B(1) = [3B/2, 5B/2]
PUSH_B(0) = [2B,   2B].
```

Both alternatives sum to `4B`.  For `0 <= r <= B/2`, two reflections give

```text
fold(PUSH_B(b),r) = r+B*b.
```

This is `fixed_budget_push` and `fixed_budget_push_sum` with `B=2*w`.
The equal sums are essential.  The tempting pair `[T,T+B*b]` computes the
same translation but makes the output stream length depend on the input bit,
so it does not reduce to one fixed boundary circuit `C_N`.  The symmetric
pair above repairs that defect.

An even smaller equal-sum variant is
`[B/2,3B/2]` versus `[B,B]`; the checked-in theorem uses the roomier displayed
version.

## Depth-first formula compiler

Fix a binary AND/OR formula.  NOT gates have been pushed to its leaves, so a
leaf reads either an input bit or its complement.  Set the root scale to
`B_root=32`.  For every node `v`, define

```text
q(v) = number of right edges on the root-to-v path,
B_v  = 32 * 4^q(v).
```

Compile in depth-first order:

1. A leaf `v` emits `PUSH_(B_v)(literal_value)`.
2. At an internal node of scale `B`, compile the left child at scale `B`,
   compile the right child at scale `4B`, then emit `AND_B` or `OR_B`.

The residual at a node contains `3` plus the true left-child values of those
ancestors for which the path entered the right subtree.  These pending scales
are distinct terms among `B/4,B/16,...`; therefore

```text
r <= 3 + B/4 + B/16 + ... < 3+B/3.
```

At the root (`B=32`) there are no pending ancestors and `r=3`.  At every
nonroot scale `B>=128`, the displayed strict bound and integrality give
`r<=B/2-3`.  After compiling the left child, the residual entering the right
child is `r+B`; the same geometric argument at scale `4B` gives
`r+B<3B/2<2B-3`.  Induction now shows:

```text
compile(v), started at r,
ends at r + B_v * value(v).
```

At every gate the two child results consequently have the required form
`r+B*b+4B*c`.  At the root, the state is `3` for false and `35` for true.

All jobs after the initializer and before the finalizer are multiples of
eight.  Starting from `3`, every state is `3` or `5` modulo eight, since an
absolute difference against `0 mod 8` can only negate the residue.  A bad
state for such a job would be `a+1 = 1 mod 8`, which is impossible.  The
stronger interval hypotheses of the checked-in no-bad gate lemmas also give a
direct arithmetic proof.  The initializer and finalizer are checked
separately.

## Polynomial unary budget

If the formula has height `h`, every scale is at most

```text
B_max = 32 * 4^h.
```

Each leaf block has total weight `4B_v`; an AND block has total `4B_v`; an OR
block has total `7B_v`.  For a formula with `s` nodes, the complete weight sum
is therefore at most

```text
40 + 7*s*B_max.
```

The associated Boolean stream has half this length.  When
`h=O(log n)` and `s=n^O(1)`, both `B_max` and the unary stream length are
polynomial in `n`.  No binary exponentially large weight is hidden here.

The input-dependent leaf alternatives have equal total weight, while the
formula tree and gate labels are fixed for each source input length.  Therefore
the final stream length `N_n` is independent of the source word.  Within a
leaf block the stream is one of two fixed strings selected by one literal.
Every target bit is consequently a constant, a source input bit, or its
negation.  The whole reduction is a nonuniform AC0 projection (indeed depth
one).  Its accepting outputs, and only those outputs, are canonical
concatenations by the existing counter completeness theorem.

## Complexity consequence

Every nonuniform NC1 family of fan-in-two circuits and depth `d=O(log n)` can
be unfolded into a formula of the same depth and at most `2^(d+1)-1` nodes.
Pushing NOT to the leaves preserves logarithmic depth up to a constant and
keeps polynomial size.  This standard unfolding is described explicitly by
Barrington and Maciel, *Boolean Formulas, NC1, and M-Programs*, lines 40--53
of the linked lecture notes.

Apply the compiler to the fixed formula for each input length.  The resulting
candidate stream has polynomial fixed length and is a canonical natural-field
stream exactly when the source NC1 formula is true.  Thus the natural-boundary
endpoint language is NC1-hard under nonuniform AC0 projections.  If it had
polynomial-size,
constant-depth unweighted-threshold formulas, composition with the projection
would put all of nonuniform NC1 in nonuniform TC0.  The standard converse
inclusion `TC0 subset NC1` would then give equality.

This does not rule out useful TC0 results for a more restricted collection of
streams.  It rules out treating arbitrary concatenations of canonical natural
fields with polynomial unary budget as an innocuous special case.

## Relationship to the classical literature

David Helmbold and Ernst Mayr, *Fast Scheduling Algorithms on Parallel
Computers*, STAN-CS-84-1025 (1984), prove P-completeness of two-machine greedy
list scheduling.  Their NOR-circuit gadget labels the two input wires of gate
`i` by `4^(2i)` and `4^(2i+1)` and uses seventeen jobs: one of size
`2*4^(2i+1)`, fourteen of size `4^(2i)/2`, and two of size
`(4^(2i)+V_i)/2`.  Thus that reduction has exponential unary cost and does not
by itself imply hardness under the present linear budget.  Their bounded-size
parallel algorithm gives NC, not constant depth: polynomially bounded job
sizes yield polylogarithmic parallel time (in the report, the precision
parameter produces an `O(log^2 n)` bound for unary-polynomial sizes).

Lueker, Megiddo, and Ramachandran, *Linear Programming with Two Variables per
Inequality in Poly-Log Time*, Proposition 1.2, reuse the recurrence
`x_k=|x_(k-1)-T_k|` to state the same P-completeness phenomenon.  Their
monotone-slope composition algorithms do not apply directly to an absolute
fold, whose active affine slope can be negative.

Karloff and Ruzzo, *The Iterated Mod Problem*, Information and Computation
80(3), 193--204 (1989), provide a useful analogy.  Integer iterated mod is
P-complete with large binary moduli, whereas logarithmic-bit moduli are in NC
because successive nontrivial reductions rapidly shrink the residue.  This is
evidence for checking numeric size carefully, but it supplies neither a TC0
algorithm nor a lower bound for the absolute fold.

Primary/source links:

- [Helmbold--Mayr report catalogue record](http://www-db.stanford.edu/TR/CS-TR-84-1025.html)
- [Lueker--Megiddo--Ramachandran manuscript](https://theory.stanford.edu/~megiddo/pdf/twlueket.pdf)
- [Karloff--Ruzzo DOI](https://doi.org/10.1016/0890-5401(89)90008-4)
- [Barrington--Maciel lecture notes](https://cse.buffalo.edu/~regan/cse682/lectureA05.pdf)

## Exact Lean subgoals for the compiler track

The constant-size algebra is already in `Algebra/GateGadgets.lean`.  A clean
delegation boundary for the remaining formal proof is:

1. **Concatenation API.** Prove `foldAbs (xs ++ ys) u = foldAbs ys
   (foldAbs xs u)` and the analogous composition lemma for `noBadFold`.
2. **Scale and pending-stack bound.** Define the right-depth scale and a
   pending-left stack.  Prove that its sum at a node of scale `B` is at most
   `B/4+B/16+...`, hence the full residual satisfies
   `3 <= r` and `r <= B/2-3`.
3. **Leaf compiler.** For a literal value `b`, instantiate
   `fixed_budget_push`, `fixed_budget_push_sum`, and
   `fixed_budget_push_noBad` with `w=B/2`.  Record positivity, evenness, total
   weight `4B`, and output `r+B*b`.
4. **Gate compiler.** Instantiate `spaced_and`/`spaced_or` and their no-bad
   lemmas with `w=B/2`.  Prove the induction step after left compilation at
   `B` and right compilation at `4B`.
5. **Compiler correctness.** By structural induction, prove that compiling a
   node `v` from a legal residual ends at
   `r+B_v*(eval v assignment)`, preserves no-bad, and leaves all weights
   positive and even.
6. **Budget theorem.** Prove `B_v <= 32*4^height` and
   `sum (compile F assignment) <= 7*size(F)*(32*4^height(F))`; separately prove
   that this sum is independent of the assignment using the leaf equal-sum
   lemma.
7. **Endpoint wrapper.** Prepend `[4]`, append `[36]`, and prove final fold
   state `1` iff the formula evaluates true, together with global no-bad.
8. **Canonical-stream bridge.** Map every even positive weight `a` to the run
   of length `a/2`.  Use `RunFold.lean` to prove that the compiled candidate
   stream has the same endpoint and sticky-failure semantics, and length
   exactly half the weight sum.  Then invoke `CounterCompleteness.lean` to
   conclude that final state `1` plus no-bad is equivalent to the candidate
   stream being a concatenation of canonical `encodeNat` fields.
9. **Static-row theorem.** For a fixed formula family member, prove the stream
   length does not depend on the assignment.  State separately that each bit
   of a leaf block is selected from two fixed patterns by one input literal;
   this is the theorem needed to package the reduction as a nonuniform AC0
   projection.

No item in this list should be weakened to polynomial time, logspace, NC, or
a bounded-width construction whose width grows with `N`; none of those imply
the required constant-depth polynomial-size threshold formulas.
