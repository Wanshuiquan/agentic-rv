# Months 1–3 delivery plan

**Planning date:** November 17, 2026  
**Deadline:** January 15, 2027  
**Source:** [Research proposal](../reference/ara-proposal.pdf), months 1–3 milestones.

## Goal

Deliver a focused research prototype for constrained runtime verification: formal semantics, an LRA compiler, prototype v0.1, and benchmark suite v0.1. The January implementation will support a precisely documented fragment; it must not be described as a general LRA compiler unless that coverage is actually achieved.

## Availability and assumptions

- November 18–30: conservatively budget **10–20 hours total** across the two weeks.
- December onward: provisionally budget **25–30 focused hours per week**. This is a planning assumption, not confirmed availability.
- Work continues through New Year; December 28–January 3 is an integration week.
- Target a complete internal version by **January 3**, leaving January 4–14 for validation and release preparation.

## Deliverables and acceptance criteria

| Deliverable | Finished means |
|---|---|
| Formal semantics | Written syntax and semantics for the supported fragment, including types, events, quantifier domains, time windows, and candidate-call evaluation; a mathematical semantic-preservation argument. |
| LRA compiler | Compile a policy independently of the trace into a query or plan with no unrestricted real quantifiers; reject unsupported constructs explicitly. |
| Prototype v0.1 | A Rust CLI that reads policies and traces, compiles once, evaluates on CPU, and reports verdicts and useful diagnostics. |
| Benchmark suite v0.1 | Versioned policies and traces with expected verdicts, a reproducible runner, differential checks, and initial performance measurements. |

These are written mathematical guarantees and empirical implementation checks. Lean/Isabelle mechanization is not a January requirement; the proposal schedules Lean work in months 13–18.

## Supported scope

Start with:

- Exact rational constants and arithmetic.
- Affine constraints with rational constant coefficients.
- Finite event relations and event-bound data variables.
- One unrestricted real variable, with its permitted placement and scope explicitly specified.
- A small, documented set of past-time operators and time windows.
- CPU evaluation; recomputation on each prefix is acceptable for v0.1.
- Dogwood-compatible input for a selected subset, subject to an initial integration inspection.

Products of two variables are not standard LRA, even if one becomes a constant after reading a trace. Reject or separately classify such policies. Extend to multiple or nested unrestricted quantifiers only after the core construction and its correctness argument are stable.

Defer incremental optimization, GPU execution, full SQL optimization, NRA, LIA, string solving, live Bedrock integration, and proof-assistant development. Incremental monitoring belongs to months 4–6 in the proposal.

## Schedule

| Dates | Focus | Deliverable |
|---|---|---|
| Nov 18–30 | Select three representative policies; inspect relevant Dogwood interfaces; specify the LRA fragment and semantics | Scope document, three policy/trace examples, elimination-algorithm sketch |
| Dec 1–6 | Resolve algorithm edge cases; write the preservation argument; define the internal representation | Reviewed compiler design and minimal Rust skeleton |
| Dec 7–13 | Implement single-variable elimination, a simple evaluator, and an independent solver-based oracle | Compile one policy once and evaluate it correctly on different traces |
| Dec 14–20 | Connect policy input, temporal evaluation, compilation, and verdict reporting | End-to-end prototype; additional quantification only if the core is stable |
| Dec 21–27 | Add Dogwood and tau-bench policies; build positive, negative, and boundary traces | Benchmark suite v0.1 and automated differential tests |
| Dec 28–Jan 3 | Integrate, fix mismatches, complete semantics documentation, freeze features | Complete internal v0.1 by January 3 |
| Jan 4–10 | Run experiments; investigate failures; improve diagnostics and documentation | Reproducible correctness and performance results |
| Jan 11–14 | Clean-install test, final review, release preparation | Release candidate, demo, milestone report |
| Jan 15 | Deliver | Prototype, benchmarks, semantics document, results |

## Critical proof and implementation obligations

For every supported policy P and finite history H, establish:

`eval(P, H) = eval(compile(P), H)`

Compilation must depend on P, not H. The compiled monitor must not call an SMT solver at runtime; a solver may be used independently as a testing oracle.

For the boundary-point construction, cover:

- Strict/non-strict inequalities and equalities/disequalities.
- Repeated boundaries, absent boundaries, and unbounded intervals.
- Empty histories and empty active domains.
- Negation, variable binding, and quantifier scope.
- Boundaries derived from event values.
- Temporal endpoint inclusion and which events are visible in a prefix.

A key demonstration is to compile once and then evaluate traces containing new numerical values without recompiling. Instantiating the trace and performing QE anew is a reference evaluator, not the proposed compiler.

A suitable LRA example is a common additive calibration offset:

> There exists one real c such that every measurement (x, y) in the selected window satisfies -epsilon <= y - x - c <= epsilon.

The same c must apply to all measurements and need not occur in the trace. Moving the existential quantifier inside the per-event check changes the policy.

## Benchmark plan

Target 15–20 policies if time permits:

| Group | Target | Purpose |
|---|---:|---|
| Supported Dogwood examples | 5–6 | Agreement on the shared fragment |
| Airline/retail policy formalizations | 6–8 | Agent-workflow relevance |
| New LRA policies with unseen witnesses | 4–6 | Demonstrate the compiler contribution |

For each policy, include satisfying, violating, and boundary cases. Target roughly 100 curated cases plus generated differential tests. A fallback of **10 well-tested policies** is acceptable if coverage and omissions are explicit.

Pin source revisions and policy text. The original tau-bench repository warns that its airline/retail tasks are outdated; document whether historical or updated tasks are used. Inspect available historical trajectories before depending on new agent runs. Label synthetic traces and mutations. Consent policies require an explicit observable consent event or annotation.

Measure verdict agreement, compilation time, evaluation latency, and memory. Separate compilation from runtime measurements; record hardware, dependency versions, seeds, and commands.

## Decision gates and fallback

- **November 30:** scope, examples, and unresolved semantic questions are documented.
- **December 6:** the supported fragment and algorithm are clear enough to implement and have been reviewed with the supervisor where possible.
- **December 13:** one unrestricted-real policy works end to end with trace-independent compilation.
- **January 3:** all four deliverables exist; freeze features.

If December 13 slips, reduce frontend coverage and benchmark volume first. Preserve the correctness argument, compile-once property, and independent checks. If nested quantification is unstable, release an explicitly restricted fragment rather than claiming general support. Reserve January 4–14 for stabilization.

## November effort allocation

Minimum ten hours across November 18–30:

- 2 hours: choose three representative examples.
- 3 hours: specify scope and semantics.
- 3 hours: sketch elimination and its edge cases.
- 2 hours: review decisions and open questions with the supervisor.

If another ten hours are available, inspect Dogwood integration and prepare fixtures. Avoid infrastructure polishing before the semantic and algorithmic decisions are settled.

See [First-week checklist](checklist-first-week.md) for the immediate tasks.

## References

- [Project proposal](../reference/ara-proposal.pdf)
- [Dogwood](https://github.com/dogwood-policy/dogwood)
- [Original tau-bench](https://github.com/sierra-research/tau-bench)
