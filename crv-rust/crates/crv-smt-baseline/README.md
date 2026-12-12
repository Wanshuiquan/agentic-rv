# `crv-smt-baseline`: In-Process Incremental Z3 SMT Baseline

In-process Z3 C-API FFI baseline monitor (`IncrementalZ3Monitor`) for two-sided Extended MFOLTL and Presburger LIA formulas, using **Assumption Literals + Amortized Periodic Rebuild** (zero `push()`/`pop()`, zero subprocess `/usr/bin/z3` calls inside the monitor).

---

## 1. Working Directory & Prerequisites

Run all commands from the Rust workspace root **`crv-rust/`**:

```bash
cd crv-rust
export PATH="$HOME/.cargo/bin:$PATH"
```

### System Dependencies
- **Z3 shared library & header**: `/usr/lib/libz3.so` and `/usr/include/z3.h` (tested with Z3 `4.17.0` via `z3 = "0.25.0"` / `z3-sys = "0.14.2"`).
- **Clean-build environment variables** (if `z3-sys` runs `bindgen` and cannot auto-discover `libclang` or `z3.h`):
  ```bash
  export LIBCLANG_PATH=/usr/lib/llvm-18/lib
  export Z3_SYS_Z3_HEADER=/usr/include/z3.h
  ```

---

## 2. Build & Test Commands

All commands below assume your current working directory is `crv-rust/`:

### Crate Tests & Parity Gate
```bash
# Run all 12+ integration tests in crv-smt-baseline
cargo test -p crv-smt-baseline

# Run 3-way parity gate (IncrementalZ3Monitor vs crv_core::eval_plan vs crv_bench::z3_oracle)
cargo run --release -p crv-smt-baseline -- parity --manifest ../benchmarks/policies/manifest.json
cargo run --release -p crv-smt-baseline -- suite2-parity --manifest ../benchmarks/policies/suite2/manifest.json
```

### Full Workspace & Verus Regression
```bash
# Run all workspace unit/integration tests
cargo test --workspace

# Run Verus SMT verification across verified crates (crv-smt-baseline has verify = false)
PATH="$(pwd)/../dependency/verus-0.2026.09.20-x86-linux:$HOME/.cargo/bin:$PATH" cargo verus verify
```

---

## 3. CLI Subcommands & Examples

Inspect usage at any time (`--help`, `-h`, or `help`, exits `0`):
```bash
cargo run --release -p crv-smt-baseline -- --help
```

### `parity`
Runs the 3-way parity check across all `core` policies in `../benchmarks/policies/manifest.json` (defaults to `../benchmarks/policies/manifest.json` when run from `crv-rust/`):
```bash
cargo run --release -p crv-smt-baseline -- parity
```

### `bench-window`
Benchmarks a 1D Helly sliding window of size `W` (closed `[0, W-1]` horizon) over `--events` events:
```bash
# Mode A: Z3-Inc-QF (QF_LRA, Skolemized free witness) -> CSV output
cargo run --release -p crv-smt-baseline -- bench-window \
  --mode qf --window 100 --events 600 --rebuild-factor 2 --timeout-ms 1000 \
  --out /tmp/z3_window_qf.csv

# Mode B: Z3-Inc-QE (LRA with then(qe, smt) tactic + exists_const) -> JSON output
cargo run --release -p crv-smt-baseline -- bench-window \
  --mode qe --window 6 --events 180 --rebuild-factor 2 --timeout-ms 200 \
  --out /tmp/z3_window_qe.json
```

### `bench-multitenant`
Instantiates `--tenants` independent `IncrementalZ3Monitor` instances (e.g. `1000`), steps `--events` events per tenant, and aggregates setup, latency tails, throughput, timeout rate, rebuild count, and process-wide `peak_rss_mb`:
```bash
cargo run --release -p crv-smt-baseline -- bench-multitenant \
  --tenants 1000 --events 10 --window 64 --mode qf --rebuild-factor 2 --timeout-ms 1000
```

### `eval-policy`
Evaluates a JSON `CoreFormula` policy against a JSON/JSONL trace (`--mode` is auto-selected if omitted; `--mode qf` rejects formulas with non-Skolemizable `ExR` quantifiers):
```bash
# Auto-selected mode (Z3-Inc-QE) on Since shared-witness policy
cargo run --release -p crv-smt-baseline -- eval-policy \
  --policy ../benchmarks/policies/p3_3e_since_shared_witness.json \
  --trace ../benchmarks/traces/micro/p3_3e_since_split_trap.jsonl

# Explicit Z3-Inc-QF mode on quantifier-free past policy
cargo run --release -p crv-smt-baseline -- eval-policy \
  --policy ../benchmarks/policies/p2_1_simultaneous_ties_past.json \
  --trace ../benchmarks/traces/micro/p2_1_tie_appended.json \
  --mode qf
```

### `suite2-parity` & `gen-dataset`
```bash
# 3-way parity gate over Suite II LRA + LIA policies
cargo run --release -p crv-smt-baseline -- suite2-parity --manifest ../benchmarks/policies/suite2/manifest.json

# Generate deterministic Suite II JSONL datasets
cargo run --release -p crv-smt-baseline -- gen-dataset --out-dir /tmp/suite2_data --seed 42 --n 200
```

### `bench-rq2`, `bench-rq3`, `bench-rq4` (CAV Section 5 Evaluation)
```bash
# RQ2: Window scaling (W sweep) & per-event tail trajectory
cargo run --release -p crv-smt-baseline -- bench-rq2 \
  --windows 10,50,100,500 --events 600 --tail-events 2000 --timeout-ms 100 --rebuild-factor 2 \
  --out-dir /tmp/paper_pilot

# RQ3: Multi-tenant throughput (CPU-1T, CPU-Rayon, CUDA-Sim/HW, Z3-Rayon) & memory scaling
cargo run --release -p crv-smt-baseline -- bench-rq3 \
  --tenants 100,500,1000 --events-per-tenant 10 --z3-max-tenants 1000 --long-n 100000 --cuda-mode sim \
  --out-dir /tmp/paper_pilot

# RQ4: Bit-width ablation (i64 vs i128 vs BigRational), structure ablation, and flat RSS curve
cargo run --release -p crv-smt-baseline -- bench-rq4 \
  --events 50000 --rss-events 200000 --rss-checkpoints 40 \
  --out-dir /tmp/paper_pilot

# Suite II composite formulas (Q-FX + Q-CALIB) GPU vs CPU-1T vs CPU-Rayon
cargo run --release -p crv-smt-baseline -- bench-suite2-gpu \
  --mode cpu --threads 16 --out-dir /tmp/suite2_gpu

# Local multi-core CPU baseline matching Colab CSR matrix
cargo run --release -p crv-smt-baseline -- bench-csr-cpu \
  --threads 16 --out-dir /tmp/local_cpu

# Suite III NRA parity & RQ5/RQ6 benchmarks
cargo run --release -p crv-smt-baseline -- nra-parity --manifest ../benchmarks/policies/suite3_nra/manifest.json
cargo run --release -p crv-smt-baseline -- bench-nra \
  --windows 5,10,20 --events 40 --threads 16 --batches 64,512,4096 --fallback-rates 0.0,0.05,0.20 --cuda-mode sim --timeout-ms 500 --out-dir /tmp/paper_pilot
cargo run --release -p crv-smt-baseline -- bench-qe-compare \
  --threads 16 --tenants 64 --events-per-tenant 20 --windows 10,50,100 --cuda-mode sim --out-dir /tmp/paper_pilot
```

---

## 4. Architecture & Telemetry Summary

### Anti-Strawman Design
1. **In-Process FFI Only**: Uses the `z3` Rust crate (`z3` C-API) inside `IncrementalZ3Monitor` (never spawns `/usr/bin/z3` or parses SMT-LIB2 strings in the monitor).
2. **4-Step FIFO Assumption-Literal + Periodic Rebuild Protocol**:
   - **Retire**: Pop expired front slots (`ts - slot.timestamp` outside horizon), permanently assert `!slot.act_lit` (and `!slot.anchor_lit` for `Since`), increment `retired_count`.
   - **Inject**: Allocate `act_idx`, build Z3 AST `psi_new`, assert `act_idx => psi_new`, push `WindowSlot` to `active_queue`.
   - **Check**: Call `solver.check_assumptions(&assumptions)` with per-event `:timeout` (`Sat` / `Unsat` / `Timeout` / `Unknown`).
   - **Amortized Periodic Rebuild**: When `retired_count >= rebuild_factor * active_queue.len().max(min_rebuild_cap)` (defaults: `rebuild_factor = 2`, `min_rebuild_cap = 64`), call `solver.reset()`, re-assert only active slots, and reset `retired_count = 0`.
3. **Dual Solver Channels**:
   - **`Z3-Inc-QF` (`Z3Mode::IncQf`)**: `QF_LRA` / `QF_LIA` with Skolemized witness constants for Tier 1/2 window intersection and Skolemizable `Since`.
   - **`Z3-Inc-QE` (`Z3Mode::IncQe`)**: `LRA` / `LIA` via `Tactic::new("qe").and_then(&Tactic::new("smt"))` and explicit `exists_const` bindings for Tier 3 alternation/negation/nested quantifiers.
4. **`Since` Shared-Witness Encoding**: Per-slot anchor booleans `h_j` encode `∃x. (α(x) S_I β(x))` with index-ordered simultaneous-tie handling, open/closed interval bounds, delayed activation (`0 ∉ I`), and lossless periodic rebuild.

### Output Metric Fields (CSV / JSON)
`policy_id`, `window_size`, `z3_mode`, `rebuild_factor`, `compile_setup_us`, `per_event_p50_us`, `per_event_p99_us`, `per_event_p999_us`, `per_event_max_us`, `throughput_events_per_sec`, `peak_rss_mb`, `timeout_rate`, `parity_mismatch`, `rebuild_count`.
