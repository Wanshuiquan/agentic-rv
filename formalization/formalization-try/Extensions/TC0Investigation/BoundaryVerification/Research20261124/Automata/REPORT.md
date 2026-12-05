# Automata, Dyck, and solvable-monoid applicability audit

## Outcome

No cited automata or context-free-language theorem currently proves the open
`BoundaryCircuitFamilyStatement`.  The closest sound route is an exact
**tagged** reduction to a two-type Dyck language.  The tagged verifier has a
straightforward constant-depth, polynomial-size implementation in the
repository's unweighted threshold-*formula* model.  The missing operation is
the TC0 extraction of the tags from the original bits.  That extraction is not
an incidental preprocessing step: its start-of-record tag is precisely the
boundary family that is open.

This note gives (1) a total malformed-rejecting automaton for the original
language, (2) an exact tagged-Dyck characterization, (3) the proof that the
Barrington--Corbett structured-CFL theorem does not remove the tags, (4) the
precise hypotheses missed by the deterministic-linear/solvable-monoid route,
and (5) Lean-sized subgoals that isolate everything except tag extraction.

Write

```text
C = {0} union { 1^k 0 w 1 : k >= 1 and |w| = k-1 }.
```

The full-stream language is `L = C*`.  For the contract at endpoint `q`, the
relevant word is exactly `bits.take q`; a suffix after `q` is deliberately
ignored, while `q > bits.length` rejects.  Thus every reduction below is for a
total language, not a promise that fields are already well formed.

## 1. Exact deterministic one-counter semantics

A deterministic machine with control states `H` (boundary/header), `P`
(payload), and `Reject`, and a nonnegative counter `h`, recognizes `C*`:

* It starts in `(H,0)`.
* In `(H,0)`, a zero is the complete zero record and leaves `(H,0)`; a one
  moves to `(H,1)`.
* In `(H,h+1)`, a one increments the counter and a zero changes control to
  `(P,h+1)` without changing the counter.  This zero is the delimiter.
* In `(P,h+2)`, either raw bit decrements the counter.
* In `(P,1)`, a one decrements to zero and returns to `H`; a zero rejects.
* End of input accepts exactly in `(H,0)`.

Consequently incomplete headers and payloads reject, and the last payload bit
must be one.  This is the same sticky failure represented by
`badCounterStep s false` at `s = -1` in `CounterDynamics.lean`.  It also handles
the empty stream and any number of zero records.

This classification is not itself a circuit upper bound.  The machine uses
explicit tests at counter values zero and one.  It is not a one-counter *net*
whose transitions have fixed integer effects and no zero test, and no source
found in this search states that arbitrary deterministic one-counter languages
are in TC0.  It is also not visibly/input-driven over the raw alphabet: raw
`1` is a push in a header and a pop at the end of a payload, while raw `0` can
be a complete zero record, a delimiter, or an interior payload symbol.

### The raw language is not a visibly counter language

The failure of visibility can be made semantic, rather than merely observed
for the natural machine.  In a visibly counter automaton the alphabet has a
fixed partition into call, return, and internal letters, and an accepted word
cannot have a prefix of negative visible height.

Both raw letters begin accepted words: `0` is in `C*`, and `101` is in `C*`.
Therefore neither `0` nor `1` can be a return letter.  If the visible alphabet
has no return letter, its counter never decreases.  For an `m`-VCA, the finite
control need retain only `min(m, number-of-calls-so-far)`, after which it always
uses the threshold transition `delta_m`; such an automaton recognizes a
regular language.

But `C*` is not regular.  Intersect it with the regular language

```text
1+ 0 0* 1.
```

The intersection is exactly

```text
{ 1^k 0 0^(k-1) 1 : k >= 1 },
```

which is nonregular by the pumping lemma (or a quotient/homomorphism to the
usual equal-count language).  Hence no visibly counter automaton over the raw
alphabet recognizes `C*`, regardless of its finite control.

This rules out direct use of the visibly-counter results of
Krebs--Lange--Ludwig and Hahn--Krebs--Lange--Ludwig.  A relabeling into the six
tags of section 2 does produce a visible alphabet (`A,B` calls,
`closeA,closeB` returns, `Z,D` internal), but computing that relabeling is the
boundary/tag-extraction problem.  A letterwise morphism cannot do it because
the same raw letter occurs in different visible roles.  More general
position-aware TC0 relabeling is exactly the conditional tag-extractor route,
not a consequence of visible-counter membership.

## 2. A new exact tagged-Dyck characterization

Use the finite tag alphabet

```text
Z, A, B, D, closeB, closeA.
```

For a raw bit word `x` and an equally long tag word `t`, impose the pointwise
compatibility relation

```text
tag       required raw bit
Z         0
A         1
B         1
D         0
closeB    either 0 or 1
closeA    1
```

Impose also the regular shape language

```text
R = ( Z | A B* D closeB* closeA )*.
```

Finally erase `Z,D`, map `A,closeA` to one matched parenthesis type, and map
`B,closeB` to a second matched parenthesis type.  Call the resulting condition
`Dyck2(t)` (neutral symbols are ignored).

### Characterization theorem

For every raw word `x`,

```text
x in C*
iff
there exists t with |t|=|x| such that
  Compatible(x,t) and t in R and Dyck2(t).
```

Moreover, when the right side holds, `t` is unique.

Proof.  A positive code word `1^k 0 w 1`, with `k>=1` and `|w|=k-1`, receives

```text
A B^(k-1) D closeB^(k-1) closeA.
```

A zero code word receives `Z`, and concatenation gives a witness.
Conversely, a nonzero regular block has shape

```text
A B^r D closeB^s closeA.
```

The two-type Dyck condition forces `r=s`: if `s>r`, a `closeB` meets the open
`A`; if `s<r`, `closeA` meets an open `B`.  Compatibility then makes its raw
projection `1^(r+1) 0 w 1` with `|w|=r`.  Every `Z` projects to `0`.
Uniqueness follows block by block: at a raw boundary, zero forces `Z`; one
starts a positive block, whose first following zero fixes the delimiter and
therefore every remaining tag.  Equivalently, it follows from prefix-free
factorization plus the fixed tag pattern for each code word.

This theorem includes all malformed strings.  If a last payload bit is zero,
compatibility forbids `closeA`; if input ends in a header or payload, no regular
Dyck block can end there; if a proposed payload has the wrong length, the two
parenthesis types mismatch or leave unmatched opens.

### Why this does not yet prove TC0

The language of pairs `(x,t)` is in TC0.  `R` is regular, compatibility is
local, and fixed-type one-sided Dyck membership is in DLOGTIME-uniform TC0 by
Barrington--Corbett.  The original language is the length-preserving
projection that existentially forgets `t`.  TC0 is not known to be closed under
such existential witness projection.  Uniqueness of the accepting witness does
not provide deterministic constant-depth witness extraction.

The obstruction can be stated without complexity-class shorthand.  In the
unique accepting tag word, positions tagged `Z` or `A` are exactly the codeword
starts.  Therefore a circuit producing those tags on valid prefixes produces
the desired boundary bits.  Conversely, if all boundary bits are available,
every tag can be produced in constant additional depth by enumerating the
candidate field start and its statically chosen header length and using the
already proved `natFieldCircuit`.  Tag extraction and boundary extraction are
thus equivalent up to constant-depth polynomial formula composition.

Prefix-freeness proves uniqueness of the tag witness; it does not compute the
witness.

## 3. The tagged verifier really fits the local circuit model

Barrington--Corbett describe Dyck recognition by levels and matching positions.
Their proof uses first-order formulas with majority quantifiers.  It can be
expanded as a polynomial-size formula tree because the number of variables and
quantifier nesting depth are fixed.  No DAG sharing is needed.

The repository permits only unweighted positive threshold gates plus explicit
negation.  That still suffices for every comparison of two counts.  For two
families of `m` Boolean formulas `a_i,b_i`,

```text
sum_i a_i >= sum_i b_i
iff
sum_i a_i + sum_i (not b_i) >= m.
```

The right side is one unweighted threshold gate.  Equality is the conjunction
of the two comparisons.  Hence prefix levels, equality of levels, positivity,
and a closest matching position can all be expressed by a fixed number of
unweighted threshold/AND/OR/NOT layers.  Enumerating positions, levels, and
candidate matches gives polynomial formula size even when every occurrence is
copied.  The substitution lemmas in `Extensions.Route3.Circuits` then compose a
tagged verifier with any polynomial-size constant-depth tag circuits while
preserving constant depth and polynomial formula size.

So there is no model mismatch at the tagged-verifier stage.  The only
substantive gap is tag extraction from the raw bits.

## 4. Why the cited CFL results do not apply to the raw stream

### Structured and bracketed CFLs

Barrington--Corbett, Section 4, define a structured grammar by extending the
terminal alphabet with explicit opening and closing brackets labelled by
nonterminals.  Their circuit checks those brackets and the production visible
inside each matched pair.  A bracketed grammar similarly puts a production
number in the input.

Our raw input has neither role tags nor production brackets.  Applying their
theorem to the tag word above proves the verifier for `(x,t)`, not the
projection to `x`.  Chomsky--Schuetzenberger-style statements likewise express
a CFL as a homomorphic image of a Dyck language intersected with a regular
language; recognition of an image asks whether some preimage exists.  It is
not an AC0/TC0 many-one reduction unless a shallow circuit also constructs the
preimage.

### Deterministic linear CFLs and solvable prefix monoids

Barrington--Corbett, Section 5, use the Ibarra--Jiang--Ravikumar algorithm only
for a deterministic **linear** grammar: each production contains at most one
nonterminal, and the terminal left prefixes selecting competing productions
are pairwise prefix-incomparable.  They then add a separate condition: every
regular prefix language used by that grammar must be recognized by a fixed
finite solvable monoid.

One natural grammar for `C*` is

```text
S -> epsilon | 0 S | 1 U 1 S
U -> 0 | 1 U 0 | 1 U 1.
```

It is exact, but `S -> 1 U 1 S` has two nonterminals and therefore is not
linear.  The single-code language `C` has a linear grammar, but taking its
Kleene star is precisely what introduces the independent continuation `S`.
Prefix-free factorization does not establish the existence of some alternative
deterministic linear grammar.

The solvable-monoid theorem also concerns a fixed finite syntactic monoid of a
regular prefix language.  The bounded transition system obtained from the
counter has `O(N)` states and changes with `N`; its maps include the
input-dependent folds `u -> |u-a|`.  Calling this a transformation monoid does
not make it a fixed finite solvable monoid, and no product reduction to such a
monoid has been supplied.  The unconditional reflection `u -> a-u` belongs to
an affine/dihedral-style solvable group, but the absolute value chooses a
reflection branch from the current state.  Removing that state-dependent
choice is exactly the ordered-fold problem.

### Visibly counter languages

Krebs--Lange--Ludwig define visibility by a fixed input-alphabet partition;
their height is the number of call letters minus the number of return letters
in each raw prefix.  The later Hahn--Krebs--Lange--Ludwig classification places
a visibly counter language in TC0 when its regular part has the corresponding
solvable-monoid behavior; it does not turn an ordinary deterministic
zero-testing counter automaton into a visible one.  The elementary argument in
section 1 proves that `C*` is outside VCL over `{0,1}`.  The visible theorem is
therefore applicable only after supplying role tags.

## 5. Full membership and the boundary-family contract are equivalent

`Contract.lean` already proves boundary family implies nonuniform TC0 full
membership.  The converse should also be proved and used as a simplification:
if `C_q` recognizes full membership for inputs of length `q`, rename its `q`
input wires to the first `q` wires of an `N`-bit input.  By
`natStreamBoundary_iff_take`, the resulting circuit recognizes the endpoint
`q`.  Renaming preserves depth and size, and

```text
c * (q+1)^k <= c * (N+1)^k
```

when `q<=N`.  Thus the endpoint quantifier adds no circuit-theoretic
difficulty; the research question is exactly whether `C*` is in the specified
nonuniform TC0 formula model.

This equivalence also makes the circularity of tag extraction formal: a tag
extractor followed by the tagged verifier gives a full-membership circuit, and
therefore gives the complete boundary family.

## 6. Proposed Lean decomposition

The following files and statements are sized so independent proof workers can
fill them without claiming the missing construction.

### A. `Research20261124/Automata/CodeLanguage.lean`

```lean
def NatCodeword (z : List Bool) : Prop :=
  z = [false] ∨
    ∃ k w, 0 < k ∧ w.length = k - 1 ∧
      z = List.replicate k true ++ false :: (w ++ [true])

def NatCodeStream (z : List Bool) : Prop :=
  ∃ zs : List (List Bool), (∀ a ∈ zs, NatCodeword a) ∧ z = zs.flatten

theorem natCodeword_iff_encodeNat :
  NatCodeword z ↔ ∃ n, encodeNat n = z

theorem natCodeStream_iff_flatMap_encodeNat :
  NatCodeStream z ↔ ∃ xs, z = xs.flatMap encodeNat

theorem natCodeStream_iff_boundary_full :
  NatCodeStream z ↔ NatStreamBoundary z z.length
```

Add a small executable automaton with states `header`, `payload Nat`, and
`reject`, then prove

```lean
theorem oneCounter_accepts_iff :
  OneCounterAccepts z ↔ NatCodeStream z
```

This theorem must quantify over all `z`, with acceptance only at exact end.

Also isolate the visibly-counter obstruction:

```lean
theorem codeStream_inter_regular :
  NatCodeStream z ∧ OnePlusZeroZeroStarOne z ↔
    ∃ k, 0 < k ∧
      z = List.replicate k true ++
        false :: (List.replicate (k-1) false ++ [true])

theorem natCodeStream_not_regular :
  ¬ IsRegular NatCodeStream
```

If the repository has no reusable regular-language API, record the first
semantic theorem and keep the pumping argument in the report rather than
creating an ad hoc automata library.  A formal VCA definition is optional; the
mathematical non-applicability proof uses only that accepted words have
nonnegative visible height and that no-return VCAs are finite-state.

### B. `Research20261124/Automata/FullBoundaryEquivalence.lean`

```lean
theorem boundaryFamily_of_fullStream_inNonuniformTC0
    (h : InNonuniformTC0 (fun bits =>
      NatStreamBoundary bits bits.length)) :
    BoundaryCircuitFamilyStatement

theorem boundaryFamily_iff_fullStream_inNonuniformTC0 :
  BoundaryCircuitFamilyStatement ↔
    InNonuniformTC0 (fun bits => NatStreamBoundary bits bits.length)
```

Use `ThresholdCircuit.rename`, `depth_rename`, `size_rename`, and
`natStreamBoundary_iff_take`.  This is a genuine strengthening of the present
one-way theorem but is semantic/circuit bookkeeping, not the missing upper
bound.

### C. `Research20261124/Automata/TaggedDyckSemantics.lean`

Define the six tags, pointwise compatibility, regular blocks, and an inductive
or height/matching definition of two-type Dyck with neutrals.  Prove:

```lean
theorem tagWitness_iff_codeStream :
  (∃ t, t.length = z.length ∧ TagWitness z t) ↔ NatCodeStream z

theorem tagWitness_unique
    (h1 : TagWitness z t1) (h2 : TagWitness z t2) :
  t1 = t2

theorem tag_start_iff_boundary
    (h : TagWitness z t) (hp : p < z.length) :
  (t[p]? = some .zeroRecord ∨ t[p]? = some .openA) ↔
    NatStreamBoundary z p
```

For the last statement, `p=0` is a boundary and every record end is the next
record start; the endpoint `z.length` needs a separate theorem because there is
no tag at that position.

### D. `Research20261124/Automata/DyckCircuit.lean`

First prove reusable unweighted count comparison:

```lean
def countGeCircuit
    (a b : Fin m → ThresholdCircuit n) : ThresholdCircuit n := ...

theorem eval_countGeCircuit :
  (countGeCircuit a b).eval x = true ↔
    (Finset.univ.filter (fun i => (a i).eval x)).card ≥
    (Finset.univ.filter (fun i => (b i).eval x)).card
```

Then define a fixed-width encoding of tags and construct a total tagged
verifier.  The acceptance theorem should mention raw compatibility, regular
shape, and Dyck matching explicitly:

```lean
def taggedNatStreamCircuit (N : Nat) : ThresholdCircuit (N * tagWidth) := ...

theorem eval_taggedNatStreamCircuit :
  (taggedNatStreamCircuit N).eval x = true ↔
    EncodedTagWitness x

theorem depth_taggedNatStreamCircuit_le :
  (taggedNatStreamCircuit N).depth ≤ dTagged

theorem size_taggedNatStreamCircuit_le :
  (taggedNatStreamCircuit N).size ≤ cTagged * (N+1)^kTagged
```

The constants must be closed natural numbers after the construction is fixed.
This subtask is expected to succeed and validates compatibility with the exact
formula model; it does not recognize raw bits alone.

### E. `Research20261124/Automata/TagExtractionContract.lean`

State the missing operation rather than hiding it in prose.  A suitable
multioutput contract gives, for each `N` and tag-bit output position, a formula
over the original `N` raw wires, with common constant depth and polynomial
size, such that whenever the raw word is a code stream, the outputs encode its
unique tag witness.  No condition is needed on malformed words because the
tagged verifier rejects every tag assignment for them.

Prove both conditional compositions:

```lean
theorem fullStream_inNonuniformTC0_of_tagExtractor
    (h : TagExtractorFamilyStatement) :
  InNonuniformTC0 (fun bits => NatStreamBoundary bits bits.length)

theorem tagExtractor_of_boundaryFamily
    (h : BoundaryCircuitFamilyStatement) :
  TagExtractorFamilyStatement
```

The reverse construction enumerates the start `p` and header length `k` for
the unique local field containing each output position, combining the boundary
circuit at `p` with `natFieldCircuit N p k`.  Use
`ThresholdCircuit.subst`, `depth_subst_le`, and `size_subst_le` for the forward
composition.  Together with section B, this formally records that tag
extraction is equivalent to the original open contract.

### F. Optional source-theorem formalization

A self-contained `Dyck2Circuit.lean` is preferable to importing a class claim.
It should formalize the level/match construction directly.  A proof merely
asserting “Dyck2 is in TC0” is not enough for `ThresholdCircuit`, because the
repository needs an actual tree, exact evaluation, and explicit polynomial
bounds.

## 7. Source audit

Primary sources:

* D. A. Mix Barrington and James Corbett, [“On the relative complexity of some
  languages in NC1”](https://web.cs.umass.edu/publication/docs/1989/UM-CS-1989-022.pdf),
  Information Processing Letters 32(5), 1989,
  [DOI](https://doi.org/10.1016/0020-0190(89)90052-5).  Theorem 1 gives the
  level/match TC0 construction for fixed-type one-sided Dyck.  Theorem 2 is for
  structured and bracketed inputs with explicit brackets.  Section 5 states
  the deterministic-linear grammar and finite-solvable-prefix-monoid
  hypotheses.
* Oscar H. Ibarra, Tao Jiang, and Bala Ravikumar, [“Some subclasses of
  context-free languages in NC1”](https://doi.org/10.1016/0020-0190(88)90047-6),
  Information Processing Letters 29(3), 1988.  This is the NC1 precursor used
  by Barrington--Corbett; it does not supply a raw-input TC0 parser for `C*`.
* D. A. Mix Barrington and Denis Therien, [“Finite Monoids and the Fine
  Structure of NC1”](https://web.cs.umass.edu/publication/docs/1987/UM-CS-1987-094.pdf),
  JACM 35(4), 1988,
  [DOI](https://doi.org/10.1145/48014.63138).  Its algebraic statements concern
  fixed finite monoids recognizing regular languages; they do not cover the
  `N`-dependent counter transition monoid.
* Nancy Lynch, [“Log Space Recognition and Translation of Parenthesis
  Languages”](https://groups.csail.mit.edu/tds/papers/Lynch/jacm77.pdf), JACM
  24(4), 1977.  This establishes deterministic log-space recognition for
  parenthesis languages, not constant-depth recognition after erasing the
  parentheses.
* Andreas Krebs, Klaus-Joern Lange, and Michael Ludwig, [“Visibly Counter
  Languages and Constant Depth
  Circuits”](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2015.594),
  STACS 2015, [DOI](https://doi.org/10.4230/LIPIcs.STACS.2015.594).  Definition
  1 fixes the call/return/internal partition and prefix-height semantics.  The
  paper characterizes the AC0 cases; it does not cover a state-dependent
  relabeling of raw symbols.
* Michael Hahn, Andreas Krebs, Klaus-Joern Lange, and Michael Ludwig, [“Visibly
  Counter Languages and the Structure of
  NC1”](https://doi.org/10.1007/978-3-662-48054-0_32), MFCS 2015.  Its TC0 row
  allows arbitrary visible stack behavior when the regular part has solvable
  monoid behavior.  The premise remains that the language is visibly counter
  over a fixed visible alphabet.

Secondary checks:

* The [Theoretical Computer Science Stack Exchange reference
  discussion](https://cstheory.stackexchange.com/questions/21538/reference-for-dyck-languages-being-mathsftc-0-complete/22304)
  points to Barrington--Corbett for the TC0 upper bound.  It adds no reduction
  from an untagged CFL.
* A targeted MathOverflow search found questions about one-counter-net
  equivalence, for example [this one](https://mathoverflow.net/questions/451272/language-equivalence-between-deterministic-and-non-deterministic-counter-net),
  but no primary or secondary theorem putting deterministic zero-testing
  one-counter language recognition in TC0.  One-counter-net decision results
  should not be cited as a circuit construction.
* arXiv searches for structured-CFL/one-counter TC0 results returned no theorem
  stronger than the older primary sources above.  This is a search record, not
  evidence that no such theorem exists.

## Bottom line for the construction search

The tagged-Dyck route is useful because it cleanly removes all concerns about
malformed strings, formula trees, unweighted thresholds, and Dyck matching.
It leaves one exact task: produce the unique role tags from the raw bits in
constant depth and polynomial formula size.  The start-role outputs are the
boundary family itself.  Barrington--Corbett, Chomsky--Schuetzenberger,
prefix-freeness, deterministic one-counter recognition, and solvable finite
monoids do not perform that extraction.
