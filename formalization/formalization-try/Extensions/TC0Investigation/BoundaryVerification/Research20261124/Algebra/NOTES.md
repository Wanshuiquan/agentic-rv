# Algebraic contraction route

Later development: `REDUCTION.md` records a concrete formula-evaluation
reduction using the Lean-checked gates in `GateGadgets.lean`. That stronger
route supersedes this note as the main outcome.

This is mathematical analysis, not a TC0 construction. The main positive
observation is an obstruction to importing arbitrary permutation branching
programs into the fold. It does not settle the complexity of a growing family
of contraction monoids.

Write `F(A,x)` for the left fold of `x -> abs(x-a)` over the weight list `A`.

## Three concrete lemmas

1. **Nonexpansiveness and persistent coalescence.** For every integer list A,
   `abs(F(A,x)-F(A,y)) <= abs(x-y)`. If `F(P,x)=F(P,y)`, then
   `F(P++Q,x)=F(P++Q,y)` for every suffix Q. If x,y are odd and all weights
   are even, every intermediate state is odd; consequently inputs at distance
   two always have outputs at distance zero or two.

   Proof: the reverse triangle inequality gives the single-step bound.
   Induct on the list. Equal states have equal successors. Even subtraction
   and absolute value preserve oddness, so the bounded final difference is
   even. This proof has no size/depth consequence by itself.

2. **Finite-line permutation rigidity.** If a nonexpansive map f bijects a
   nonempty finite set S of integers to itself, then either `f(x)=x` for all
   x in S, or `f(x)=min(S)+max(S)-x` for all x in S.

   Proof: f is a permutation, hence some positive iterate is identity on S.
   For every pair x,y, successive distances around this finite cycle are
   nonincreasing and return to their starting value. They must all be equal.
   Thus f preserves every distance. The unique pair at the diameter is the
   minimum/maximum pair; f either fixes or swaps those endpoints. Distance
   from the image of the minimum determines f(x), giving the two alternatives.
   Alternatively, sum all pairwise contraction inequalities: permutation
   preserves their total, so each inequality is equality.

   A useful corollary concerns *local* subgroups too. In a finite monoid of
   nonexpansive self-maps of a finite integer set, let a subgroup have identity
   idempotent e. Its elements act as permutations on image(e). Restriction is
   faithful because g = g composed with e. The lemma shows that this subgroup
   has at most two elements. This blocks a direct Barrington-style embedding
   of a non-solvable permutation group. It is not a TC0 upper bound: both the
   state set and monoid grow with the input length.

3. **Exact interval image and strict diameter loss.** In coordinates
   `t=(u-1)/2`, a weight `a=2b` induces
   `g_b(t) = if t<b then b-t-1 else t-b`.
   For integers `0<=l<=h` and `b>=1`, the image of every integer in [l,h] is
   exactly the integer interval

   - `[l-b,h-b]` if `b<=l`;
   - `[b-h-1,b-l-1]` if `h<b`;
   - `[0,max(b-l-1,h-b)]` if `l<b<=h`.

   Proof: the first two cases are translation and reflection. In the third,
   the left part [l,b-1] maps onto [0,b-l-1] and the right part [b,h] maps
   onto [0,h-b]. Their union is the asserted interval. When the fold is
   internal, the diameter changes from h-l to max(b-l-1,h-b), dropping by
   min(b-l,h-b+1), which is at least one. Outside steps are isometries.

   Consequently, on an initial interval of width M there are at most M steps
   that strictly reduce image diameter. Between such steps the whole image
   is transformed affinely by a translation or reflection. This is an exact
   compression invariant, but M=O(N) still permits linearly many events.
   Computing event boundaries independently is the missing parallel step.

## Equivalent scheduling formulation

Initialize two machine loads at 0 and 1. For each job of size a, add a to the
smaller load. If the previous absolute load difference is u, the new difference
is `abs(u-a)`. Inductively the load sum is `1+sum(A)`, so the final larger load
is `(1+sum(A)+F(A,1))/2`. Thus this fold is exactly two-machine greedy list
scheduling with unary job sizes and a one-unit initial offset. This is a
reformulation, not a hardness theorem or a parallel scheduling algorithm.

## Residual gap

None of the three lemmas constructs a constant-depth polynomial-size unweighted
threshold tree for all prefix values or sticky rejection. The interval image
forgets which initial point reached which output; permutation rigidity controls
groups but not a length-dependent cascade of noninvertible transformations.
An argument must still compute the ordered cascade without sequential states,
logarithmic-depth composition, or an exponentially expanded branch history.
