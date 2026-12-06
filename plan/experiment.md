# Benchmark Suite v0.1 & Experimental Evaluation Plan (`plan/experiment.md`)

**Date:** December 5, 2026  
**Aligned With:** [Delivery Plan](plan.md) · [Milestone 1 Notes](miletsone1.md) · [Algorithm Specs](../algorithm/00-overview-and-dogwood-bridge.md) · [Rust Verification Baseline](../crv-rust/README.md)

---

## 1. Goals & Core Empirical Claims to Evaluate

This document defines the versioned benchmark suite (`benchmarks/policies/` + `benchmarks/traces/`), synthetic scale generators, differential oracles, and reproducible experimental protocol for evaluating the compiled two-sided Extended MFOLTL runtime verification prototype across CPU (`crv-core`, `crv-parallel`, `crv-dogwood`), CLI (`crv-cli`), and future GPU (`crv-cuda`) backends.

We evaluate four quantitative research and engineering claims:

1. **Compile-Once Trace-Independent Reuse (`eval(P, H) = eval(compile(P), H)`)**:
   - Compiling a policy $P$ once via `compile_lra` produces a `CTRAPlan` independent of trace $H$ (`unseen` rational/decimal measurements require zero recompilation and zero runtime SMT calls).
   - Independently validate `eval(compile(P), H)` against source-level semantic evaluation (`Z3` / direct semantic evaluator on `(P, H, i, env)` — not by comparing `eval_plan` against itself), and log compilation count, compilation latency, and evaluation latency separately.
2. **Exact Real-Witness Soundness vs SMT Oracle**:
   - Verify zero false positives and zero false negatives against `/usr/bin/z3` (`QF_LRA`/`LRA`) across strict vs non-strict inequalities, closed/open singletons, disequalities $z \ne e$, duplicate timestamps, and rational-midpoint vs excluded-singleton cases.
   - Preserve exact SMT-LIB2 quantifier scoping (`exists`/`forall`) under negations and nested quantifiers (never hoisting a negated quantifier like `¬∃z` to top-level `declare-const`); log any Z3 `unknown` or timeout separately from pass/fail counts.
3. **Offline Parallel Throughput, Span & Backend Crossover**:
   - Compare CPU single-thread vs Rayon multi-core C2 rank-merge ($O(n)$ work, $O(\log n)$ span via symmetric `xs`/`ys` rank splitting and two-pass chunk scan) vs C1 binary search ($O(n \log n)$ work, $O(\log n)$ span), scaled `i128` fast path vs `BigRational` fallback, and simulated (`CpuSim`) vs hardware CUDA (`CudaHardware`) segmented execution ($O(\sum_s m_s \log(1+m_s))$ C1 work; MergePath output-rank chunking for C2) including Host-to-Device (H2D) and Device-to-Host (D2H) PCIe transfer overhead.
   - Identify the crossover trace size $n^*$ and batch width where hardware GPU execution outperforms multi-core CPU Rayon.
4. **Online Latency Tails, Clone Separation & Watermark-Bounded Memory**:
   - Measure median (`p50`), tail (`p99`, `p99.9`), and maximum per-event step latency for `SinceQueue` (noting $\Theta(q)$ batch expiry stalls after timestamp jumps per `[M-5]`) vs `SingleAnchor` ($0 \in I$ guaranteed worst-case $O(1)$) and 4-queue `HellyDeque` (`false_guards`, `deque_l`, `deque_u`, `excl_queue` + `excl_counts`).
   - Separately run a zero-expiry growing-window baseline (`theta = eta = true`, wide window) recording heap allocations and clone bytes so functional pure-transition cloning (`step_pure`, `Θ(n^2)` cumulative copy on growing queue) is isolated from amortized eviction cost (measured directly on in-place state updates).
   - Measure peak resident set size (RSS) and active buffer size with vs without `WindowBuffer::evict` horizon-safe eviction (`cutoff_ts <= now_ts - max_horizon`).

---

## 2. Versioned Benchmark Policy Suite (`benchmarks/policies/`)

Each benchmark policy must include human description, expected static check outcome (`Ok(CTRAPlan)` vs exact `CompileError`), required event schema, and pinned oracle classification.

### Family P1 — Dogwood Temporal Governance & Agent Tool Safety
- **P1.1 Pinned Tool-Call Ordering (`pinned.dwschema`)**: `formerly` and `previous` temporal authorization rules across mixed `PinTuple` principals without cross-tenant interference (`[M-11]`).
- **P1.2 Unpinned Financial Spending Cap (`unpinned.dwschema`)**: Windowed `sum` over `Int` amounts (`i128` accumulation + single saturation clamp `[M-8]`) and `count` over projected deduplicated `(amount, tp)` vs `(amount)` tuples.
- **P1.3 `tau-bench` Tool-Safety Invariants**: Request/completed-response correlation within metric time bounds, including `4`-digit Cedar decimal canonicalization (`"02.5" == "2.50"`), `Null` field stripping, and unresolved `!=` evaluating to `false` (`[M-9]`).
- **P1.4 Partition-Routed Multi-Tenant Governance**: Interleaved keys ($K \in \{1, 16, 256, 4096\}$) verifying intra-partition `tp` and `previous` isolation and `try_observe` pre-mutation rejection of nonconforming/out-of-order events (`[M-12]`).

### Family P2 — Metric Windows & Numerical Boundary Stress
- **P2.1 Simultaneous-Event Ties `[0, 0]` (`[C-1]`)**: Multiple facts with identical timestamps testing index-ordered `Until`/`Since` semantics and confirming $\Delta^+ = 0$ future ties vs `PastOnly` prefix invariance.
- **P2.2 Positive Lower Bound Delayed Activation `(a, b]`**: `Since`/`Until` where $0 \notin I$, contrasting `SinceQueue` multi-anchor preservation against `SingleAnchor` rejection (`SingleAnchor::new == None`).
- **P2.3 Near-Overflow Timestamps & Denominators (`[M-10]`, `[M-16]`)**: Timestamps near `i64::MAX` / `i128::MAX - 1` (`i128` delta saturation hazard on GPU vs `U128Gpu` borrow arithmetic) and mixed dyadic/prime denominators forcing LCM overflow promotion to `BigRational`.
- **P2.4 Negative Compile-Time Diagnostic Suite**: Policies specifically triggering `CompileError::NonAffineProduct`, `MalformedInterval`, `UnboundedHorizon`, and `UnguardedAdom` (`[C-2]`) to verify deterministic rejection without runtime evaluation.

### Family P3 — Unseen Real-Witness RQC (Tiers 1–3)
- **P3.1 Tier 1 Equality Substitution**: Direct witness pinning $a z = b$ inside temporal windows with zero-coefficient fallback (`0 \cdot z \bowtie b`).
- **P3.2 Tier 2 Additive Calibration Offset (Core Milestone Policy)**:
  $$\exists c \in \mathbb{R}.\ \forall (x, y) \in \mathrm{Window}.\ -\varepsilon \le y - x - c \le \varepsilon$$
  Tested separately across: (a) unseen rational closed singletons ($c$ forced to an unseen rational midpoint between observed values), (b) excluded closed singletons ($z \ne e$ `[M-7]` with duplicate exclusion reference counting), (c) open intervals containing irrational points such as $\sqrt{2}$ (confirming real witness feasibility matches dense rational sampling in LRA `[C-3]`), strict/non-strict tie-breaking ($z > 1$ vs $z \ge 1$), and independent guard collapse $0 \cdot z = 1$ (`[M-6]`).
- **P3.3 Tier 3 Sorted-Cell & Nested Elimination (`[M-1]`)**:
  - Disjunctive/negated 1D real quantifiers (`∃ z. P(z) ∨ Q(z)` and `∃ z. ¬R(z)` via `build_sample_points`);
  - Nested constant-coefficient elimination (`∃ x ∃ y. y = x ∧ y = 4 - x`);
  - Relational instantiation (`∃ z. R(z)` over finite relation tuples).

---

## 3. Trace Corpus & Synthetic Workload Generators (`benchmarks/traces/`)

### 3.1 Hand-Crafted Deterministic Micro-Traces
- Positive, negative, empty-history (`ts = []` rejection), single-event, and exact boundary traces (stored in JSON/JSONL) matching every `[C-1]`–`[C-5]`, `[M-1]`–`[M-17]`, and `[m-1]` counterexample from [`04-gpt-6.2-astra-review.md`](../algorithm/04-gpt-6.2-astra-review.md).

### 3.2 Parametric Scale Generators
Reproducibly seeded synthetic streams (`PRNG` seed logged per run) sweeping five orthogonal axes:

| Axis | Sweep Values | Purpose |
|---|---|---|
| Trace length $n$ | $10^3, 10^4, 10^5, 10^6$ | Measure CPU/GPU throughput scaling and PCIe transfer crossover $n^*$ |
| Window density $W$ | $10, 10^2, 10^4$ | Stress online `SinceQueue`/`HellyDeque` capacity vs `SingleAnchor` |
| Timestamp cluster skew | Uniform vs heavy ties (`[M-13]` clusters `0..0, 1..1`) | Detect quadratic/linear partition skew across rank-merge & GPU warps |
| Partition cardinality $K$ | $1, 16, 256, 4096$ | Measure CSR multi-segment batching efficiency on CPU and CUDA |
| Rational bit-width | Small `i128` (`lcm <= 2^{126}`) vs mixed primes forcing `BigRational` | Quantify scaled integer fast-path speedup and host fallback rate |

---

## 4. Multi-Oracle Differential & Reproducibility Protocol

### 4.1 Independent Reference Oracles
Every functional and differential benchmark run compares outputs bitwise against all applicable engines:
1. **SMT Ground-Truth Oracle**: `/usr/bin/z3 -in` on small traces ($n \le 200$) preserving exact `exists`/`forall` quantifiers under negation and nesting (Skolemizing to `declare-const` only for positively occurring outermost existentials), with any `unknown`/timeout outcomes recorded explicitly.
2. **Core Horizon-Local Reference Evaluator**: `crv-core::eval_plan` (`compile_lra` + `slice_trace`).
3. **CPU Parallel & Online Monitors**: `crv-parallel` (`ScanMode::MergeRank`, `ScanMode::BinarySearch`, `SinceQueue`, `SingleAnchor`, `HellyDeque`, `parallel_partitioned_temporal`).
4. **Upstream Dogwood Oracle**: `dogwood_language::InMemoryTemporalEngine` (`--features dogwood-upstream`).
5. **GPU CUDA & Host-Equivalent Simulator**: `crv-cuda` (`CpuSim` on no-GPU hosts; hardware `CudaHardware` on CUDA runners).
Note: On CLI/JSONL inputs, arbitrary-precision rationals and exact decimals (e.g. `"1.5"`, `"1/3"`) must be encoded as JSON strings rather than bare IEEE-754 floats; core/temporal traces support container `{events}`, JSON array, and JSONL, while Dogwood traces accept JSON array or JSONL.

### 4.2 Measurement Hygiene & Result Format
- **Warmup & Repeats**: Minimum 3 warmup runs followed by 10 timed iterations per configuration; report median, IQR, min, max, and allocation/transfer breakdown (`marshal_ms`, `h2d_ms`, `kernel_ms`, `d2h_ms`, `fallback_triggered`).
- **Provenance Metadata**: Every generated CSV/JSON artifact must embed:
  - Git commit SHA & clean/dirty flag,
  - `rustc --version`, `verus --version`, Lean 4 toolchain (`formalization/crv-lean/lean-toolchain`), and Z3 version,
  - CPU model / core count, host RAM, Rayon thread count (`RAYON_NUM_THREADS`), and GPU device / CUDA driver version (if present, else `"none (CpuSimBackend)"`),
  - Exact CLI invocation command (`crv eval-core` / `crv eval-temporal` / `crv eval-dogwood`).
- **No Unverified Performance Extrapolation**: CPU vs GPU speedups must only be reported from matched hardware runs over identical semantic fragments, window lengths, and exact-arithmetic bit-widths; local non-GPU runs verify functional parity and marshaling/fallback overhead only.
