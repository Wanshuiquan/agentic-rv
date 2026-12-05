module

public import Extensions.Bridges
public import Extensions.EncodingBoundary
public import Extensions.QuantifierBoundary
public import Extensions.ThresholdNormalization
public import Extensions.Route1.Core
public import Extensions.Route1.Alternation
public import Extensions.Route2.ConcreteInput
public import Extensions.Route2.Encoding
public import Extensions.Route2.ActiveDomain
public import Extensions.Route2.RationalArithmetic
public import Extensions.Route2.InputSize
public import Extensions.Route3.Circuits
public import Extensions.Route3.TC0Closures
public import Extensions.Route3.BitEquality
public import Extensions.Route3.FiniteDomainCompiler
public import Extensions.RQC.Results
public import Extensions.TC0Investigation.Results

/-!
# Results and remaining obligations

The original three files remain the base development:
`EventSequence`, `Logic`, and `Proof`. This module collects the additional
proof routes requested for the final semantic theorem and TC0 corollary.

Astra designed three complementary routes. Each route was supervised and
checked against the manuscript by a GPT-5.6 Sol agent, with bounded proof
lemmas delegated to DeepSeek Flash. Individual route files record accepted
external contributions; all exported proofs are checked by Lean.

## Completed semantic targets and remaining complexity target

`RV.Extensions.RQC.realExistsElimination` proves
`RealExistsEliminationStatement` without an arithmetic-QE assumption.
`RV.Extensions.RQC.foCollapse` proves full FO active-domain collapse, and
`RV.Extensions.RQC.finalCore` proves `FinalCoreStatement` without an
external-collapse premise. The output formula is chosen before the event
sequence, free-variable valuation, and timestamp.

The remaining `DataTC0Statement` is fixed-formula NONUNIFORM TC0 for the
concrete binary-rational encoding in `Targets`. Its circuit foundation,
`AdomFODataTC0Statement`, still requires original-bit validity/parsing,
relation lookup, and rational polynomial comparisons with polynomial-size,
constant-depth bounds. Boolean circuit closure or sequential decoding alone
does not supply that statement. Therefore `FinalGoal`, the conjunction of
the semantic and complexity targets, is not yet proved.

The manuscript additionally claims an algorithm constructing the target
formula. A computable compiler with a formal termination/correctness theorem
is beyond the semantic existence result. Uniform circuit generation is also
outside the explicitly nonuniform complexity target.

## RQC development

`Extensions.RQC.Results` collects the complete semantic RQC route. It combines
rational-coefficient real QE (signed-subresultant Tarski queries, BKR sign
counts, critical-point sampling, and infinity signs) with database
normalization, fixed observation templates, ordered/default root graphs,
capture-safe atom replacement, and finite active-slot compilation.
The original polynomial syntax is unchanged, including its rational constants.
See `third_party/TauCeti` for the checked algebraic dependency provenance.

## Verified partial results

Route 1 proves the entire recursive temporal fragment without unrestricted
real quantifiers, constructor by constructor, as well as concrete real
elimination steps. Its quantified interval result handles a real witness
shared across finite-domain universal quantifiers; it does not commute them.

Route 2 proves faithful rational-input semantics, natural-number prefix
encoding/decoding facts, a bound on active-domain size by actual input bit
length, and preservation of
polynomial arithmetic under embedding the rationals in the reals. Arithmetic
cast correctness does not replace real quantifiers with rational ones.

Route 3 provides ordinary Boolean threshold gates, input substitution,
size/depth bounds, complexity closure and conditional finite-domain
compilation, including input-length-indexed formula families. A per-node
fan-in bound gives an explicit polynomial size bound at fixed logical depth.
Bit-vector equality is constructed directly on original input wires. Atomic correctness and circuit bounds remain visible premises;
there are no arithmetic oracle gates or precomputed answer bits.

Parallel TC0 route verification adds a local natural-field shape circuit,
division-free rational evaluation, a polynomial shared-circuit unfolding bound,
and polynomial occurrence-padding bounds in `Extensions.TC0Investigation`.
The original-input validity obligation is necessary even for a tautology.
Global parsing and concrete binary arithmetic circuits remain unproved.

The boundary modules rule out three tempting shortcuts: counting duplicate
nullary rows as input bits, replacing real witnesses with rational witnesses,
and swapping a real existential with a finite universal. Gate thresholds can
also be capped at arity+1 without changing evaluation.
-/
