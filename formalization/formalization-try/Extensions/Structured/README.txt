Fixed-slot binary formalization of the main.tex logic
====================================================

The event sequence definitions in EventSequence.lean and the full logic in
Logic.lean are unchanged. In particular, unrestricted quantifiers range over
all real numbers, arithmetic permits rational-coefficient polynomial
multiplication, and temporal operators retain their original finite-trace
semantics. The manuscript overleaf/main.tex has not been edited.

Representation
--------------
Encoding.lean and Wires.lean give a fixed-position binary representation at
capacity N: N timestamp slots, N row slots per timestamp and relation,
activity masks, sign plus N-bit numerator magnitude and denominator for each
numeric field, and a one-hot query-time selector. No arithmetic predicate or
formula answer is included in the input.

Packing.lean proves exact preservation of the event, supplied valuation,
query time, and satisfaction of EVERY original temporal formula. All original
binary-rational inputs are covered. Duplicate nullary rows can be removed
because snapshots have set semantics. Capacity can be the original encoded
bit length; the new representation has cubic length for each fixed schema
and number of supplied variables. This is a representation-size theorem,
not a TC0 conversion from the old self-delimiting bit stream.

Proof architecture
------------------
Arithmetic/BlockCarry, BinaryRows, SmallRange, IteratedAddition, Addition,
Multiplication, and Comparison build ordinary unweighted threshold formulas.
Weights in bounded local sums are implemented by explicit replicated input
wires. Global binary magnitudes are never expanded into unary data.

Arithmetic/PolynomialFamily and ComparisonFamily compose exact natural-valued
circuits. PolynomialLowering represents a signed rational numerator as the
difference of two naturals. This reduces arbitrary fixed rational polynomial
comparisons to natural addition, multiplication, and comparison, without
requiring division circuits. ArithmeticAtoms and RationalEquality connect
these circuits to actual bits of the fixed-slot input.

FiniteExpansion, Occurrences, and TemporalCompilation connect the existing
real-quantifier elimination theorem to finite, input-independent occurrence
expansion. RelationalLeaves implement Time, Data, timestamped relations, and
activity guards by value equality and masked OR/AND gates. Skeletons and
AtomBudgets make the arithmetic bounds independent of input reference names.
FOCircuit and Completion assemble the fixed-formula circuit families.

Manuscript.lean relates the structured target to the ORIGINAL event semantics:
the new circuit input is packOriginal's binary vector, while its answer is the
original TemporalFormula.sat. Its circuit size is polynomial even in the old
encoding's length.

Exact complexity boundary
-------------------------
The Structured targets assert nonuniform constant-depth polynomial-size
threshold-circuit evaluation on well-formed fixed-slot binary inputs. All
bounds are chosen before the input capacity and input data. They do not assert
DLOGTIME-uniformity, bounded formula compilation cost, total rejection of
malformed arbitrary bitstrings, or a TC0 parser for the old encoding.
These distinctions are part of the statement, not implicit proof assumptions.

Main proved entry points
------------------------
Completion.lean: structuredAdomFODataTC0, structuredDataTC0.
Manuscript.lean: packedOriginalDataTC0 (original event semantics).
LengthIndexed.lean: lengthIndexedDataTC0 (one family for every raw bit length).
Width.lean proves the capacity is uniquely determined by serialized length.

The final theorems have no arithmetic-circuit, leaf-compiler, or collapse
hypothesis. Their audited axiom dependencies are Lean's propext,
Classical.choice, and Quot.sound. See AUDIT.txt for the scope review.
