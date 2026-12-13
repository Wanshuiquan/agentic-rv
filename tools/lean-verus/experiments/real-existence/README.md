# Real root existence in the NRA proof

Run the experiment with the repository's pinned Verus and bundled Z3 under `dependency/`. It also needs the existing Lean build for `formalization/crv-lean` and GNU `timeout`.

```bash
bash tools/lean-verus/experiments/real-existence/reproduce.sh
```

The script finds the repository relative to the experiment directory. It saves logs and Verus SMT queries in a fresh directory under `.tmp/lean-verus/real-existence/`. The solver probes intentionally include time limits and obligations that may fail. The script reports those outcomes separately from verifier setup errors and failures of the checked Lean and Verus examples.

[The contract probe](contract.rs) builds the two atoms of `CRV.sqrt2Formula` in an isolated copy of `crv-core`. Verus proves well-formedness and the equivalence of the generated decision predicate with the existence of a real `z > 1` satisfying `z * z == 2`. It never calls either decision procedure. [Lean](LeanIv.lean) separately checks existence for this formula using `CRV.nra_sqrt2_example`. The two checks make the missing implication explicit. The Lean proof is not imported as a Verus axiom.

## Observed results

| Probe | Result with the pinned tools |
|---|---|
| Z3 with the native `Real` formula `¬∃ x, x*x = 2` | Unsatisfiable |
| Z3 with a boxed real value, boxing axioms and a multiplication wrapper | Unknown at five seconds |
| Z3 with native fixed-degree sign-change obligations | Unsatisfiable for degrees one through three. Degree four timed out at five seconds |
| Verus with `∃ x, x*x = 2` and an explicit predicate trigger | Postcondition error with default options. The run with model-based quantifier instantiation enabled timed out at 18 seconds |
| Verus with the same equation in an isolated nonlinear arithmetic obligation | Process timeout at 18 seconds |
| Verus with a supremum supplied as a proof precondition | The square-root equation follows |
| Lean with `√2` existence, no rational square root of two, and a sign change for arbitrary rational Horner lists | All examples checked with `propext`, `Classical.choice` and `Quot.sound` |

Solver results are observations under the configured limits. A timeout does not rule out a different Verus proof or solver configuration.

## What the proof needs

[`nra_decide_1_spec`](../../../../crv-rust/crates/crv-core/src/nra_rqc.rs) asks whether a Boolean formula of univariate polynomial comparisons holds at some native Verus `real`. Rational Horner evaluation and the checked Sturm arithmetic do not by themselves establish that a sign change contains a real zero. The rational field already satisfies the ordered-field laws used in the arithmetic, and [`LeanIv.lean`](LeanIv.lean) checks that no rational number squares to two. [`supremum.rs`](supremum.rs) proves the square-root equation given a supremum for the square sublevel set. Existence of that supremum is a separate obligation.

In this pinned Verus release, the logged existential binds a `Poly` value and uses `%R` and `RMul` to connect it to SMT real arithmetic. The small boxed SMT probe shows that similar boxing and arithmetic axioms can time out even without the project declarations. Success for finitely many native, fixed-degree formulas provides evidence about those queries. The NRA contract quantifies over formulas with coefficient lists of arbitrary length.

Lean proves the sign-change theorem for the repository's `CRV.evalPolyR`. The [contract emitter](../../NraPrimitives.lean) checks Lean declaration shapes and emits the Rust-facing specification. The pinned pipeline has no checked rule that imports the Lean theorem into Verus's native real model.

## A certificate for a sign change

The experiment exercises a restricted certificate for a single equality. Given a little-endian rational coefficient list and two rational endpoints, the checker accepts when the left endpoint is at most the right one and the polynomial values at the endpoints straddle zero in that order. Reversing the signs, handling conjunctions, and giving a certificate of unsatisfiability are outside this experiment.

* In Lean, `hornerQ_cast` and `checkBracket_iff` connect the rational checker to real Horner evaluation. `checkBracket_sound` uses the intermediate value theorem to prove that acceptance implies `CRV.nraDecide1 (.atom p .eq) = true`. The polynomial with coefficients `[-2, 0, 1]` has a certificate on the interval `[1, 2]`.
* In Verus, `sqrt2_contract_check_bracket` calls the actual `UniPolyRat::eval_rat` and `ExactRat::le_rat` implementations. It proves the exact endpoint predicate over the generated real polynomial semantics, for arbitrary well-formed coefficient vectors.

The two checkers have separate proofs. Connecting them still requires a checked correspondence between their representations and a way to consume the Lean result in a Verus proof. Neither the experiment nor the production solver assumes this connection.
