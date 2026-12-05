# First-week checklist

**Dates:** November 18–24, 2026  
**Goal:** settle the examples and supported fragment before implementation.  
**Budget:** approximately **5–8 hours**, preserving the remaining November budget for the algorithm and review.  
**Full schedule:** [Delivery plan](plan.md)

## Essential checklist — about 5 hours

### 1. Confirm the milestone scope — 30 minutes

- [ ] Read the months 1–3 milestone and LRA compilation section of `reference/ara-proposal.pdf`.
- [ ] Record the four January deliverables: semantics, compiler, prototype, benchmark suite.
- [ ] Record that the November plan assumes 10–20 hours total, and estimate December/January availability.
- [ ] Mark incremental optimization, GPU, NRA/LIA/strings, live agent integration, and mechanized proofs as later work.

**Output:** a short scope note. Do not edit the Overleaf draft as part of this checklist.

### 2. Choose three representative policies — 1.5 hours

- [ ] Choose one ordinary temporal policy from a pinned Dogwood example or documented application policy.
- [ ] Choose one numerical boundary policy, including an exact threshold case.
- [ ] Write the unseen-witness example: a single real offset c explaining all measurements within epsilon.
- [ ] For each example, record its source or mark it as newly constructed.
- [ ] For each example, write the intended meaning, required event fields, and a tiny satisfying and violating trace.
- [ ] Check that the third example uses one common witness across events, rather than separate witnesses per event.

**Output:** three policy descriptions and six tiny traces with manually justified expected verdicts. Pseudocode is sufficient this week.

### 3. Draft the semantic contract — 1.5 hours

- [ ] Define the event fields needed by the examples, including IDs and timestamps.
- [ ] Distinguish event-bound values from unrestricted real variables.
- [ ] Specify exact rational arithmetic for the initial implementation.
- [ ] Restrict initial arithmetic to affine expressions with rational constant coefficients.
- [ ] State the allowed placement and scope of the first unrestricted real quantifier.
- [ ] Define whether the current proposed tool call is visible during checking; keep requests and completed responses distinct.
- [ ] Define time-window endpoints and behavior on an empty history.
- [ ] Record how the active domain is determined for each evaluated prefix.
- [ ] List supported temporal operators and explicitly reject unsupported constructs.

**Output:** a one-page supported-fragment and semantics contract, with unresolved decisions clearly marked.

### 4. Sketch the elimination argument — 1 hour

- [ ] Work through the offset example by hand: identify boundaries and candidate regions for the witness.
- [ ] Include one strict-inequality case and one case with no observed events.
- [ ] Distinguish the fixed compiled expression from candidate values computed when evaluating a trace.
- [ ] State the desired guarantee: `eval(P, H) = eval(compile(P), H)` for the supported fragment.
- [ ] Record any step that is not yet justified; do not hide it behind a general QE claim.

**Output:** a worked example and a short list of proof obligations for week two.

### 5. Prepare a review and week-two handoff — 30 minutes

- [ ] Assemble the scope note, three examples, semantic contract, and algorithm sketch.
- [ ] Prepare questions for the supervisor: acceptable v0.1 fragment, quantifier scope, prefix semantics, and the proposed target representation.
- [ ] Prioritize unresolved questions that could force implementation changes.
- [ ] Allocate remaining November hours to completing the algorithm argument and holding the review.

**Output:** a review agenda and a bounded week-two task list. Sending or scheduling the review is a separate action.

## Optional checklist — up to 3 additional hours

Only do these after the essential checklist, within the total November budget.

- [ ] Inspect Dogwood's parser, AST, event representation, and interpreter entry points; record relevant paths and a pinned revision. (1 hour)
- [ ] Choose a tau-bench version and record the source policy text and revision; note the original repository's outdated-task warning. (30 minutes)
- [ ] Turn the six tiny traces into consistent machine-readable fixtures without building the full parser. (1 hour)
- [ ] Identify the smallest end-to-end implementation task for December 1. (30 minutes)

## End-of-week acceptance check

- [ ] Three concrete policies exist, with expected outcomes on small traces.
- [ ] The initial supported fragment is explicit and narrow enough to implement.
- [ ] The semantics decisions and open questions are written down.
- [ ] At least one elimination example has been worked through manually.
- [ ] Remaining November work fits the remaining hours.

A complete compiler, proof-assistant development, and live agent runs are not first-week completion criteria.
