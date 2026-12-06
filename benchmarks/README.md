# Benchmark Suite v0.1 (`benchmarks/`)

Versioned benchmark policies, deterministic micro-traces, synthetic scale generators, multi-oracle differential runner (`crv-bench`), and reproducible experiment harness aligned with [`plan/experiment.md`](../plan/experiment.md).

## Layout

- `policies/`: Versioned benchmark policy files across Families `P1` (Dogwood governance & `tau-bench` tool safety), `P2` (metric windows, boundary stress & compile-time diagnostics), and `P3` (Tiers 1–3 real-witness RQC), indexed in [`policies/manifest.json`](policies/manifest.json).
- `traces/micro/`: Deterministic hand-crafted positive, negative, empty-history, and counterexample traces matching `[C-1]`–`[C-5]`, `[M-1]`–`[M-17]`, and `[m-1]` from [`algorithm/04-gpt-6.2-astra-review.md`](../algorithm/04-gpt-6.2-astra-review.md). Non-integer rationals and decimals are encoded strictly as JSON strings.
- `run_benchmarks.py`: End-to-end build, execution, and report-generation entrypoint (`--profile pilot|full`).
- `results/<profile>/`: Generated JSON/CSV artifacts (with embedded toolchain, hardware, seed, and git provenance) and `REPORT.md`.

## Reproducing Results

### Pilot Run (Small-Scale Local Evaluation)

```bash
export PATH="$HOME/.cargo/bin:$PATH"
python3 benchmarks/run_benchmarks.py --profile pilot --seed 20261205
```

### Full Scale Run (up to `n = 10^6`, `K = 4096`)

```bash
export PATH="$HOME/.cargo/bin:$PATH"
python3 benchmarks/run_benchmarks.py --profile full --seed 20261205
```

## Measurement Hygiene

- Every timed benchmark uses **3 warmup runs followed by 10 timed iterations**, reporting median, IQR, min, and max.
- Compile-once evaluation (`Claim 1`) compiles each policy once via `compile_lra` and evaluates across unseen rational/decimal traces with zero recompilation and zero runtime SMT calls.
- Source-level Z3 validation (`Claim 2`) translates uncompiled `(CoreFormula, unsliced IndexedTrace, i, env)` to SMT-LIB2 `(set-logic LRA)` preserving exact quantifier scoping under negation and nesting.
- On hosts without an NVIDIA GPU (`nvidia-smi` absent), `crv-cuda` runs on `CpuSimBackend` (`gpu_device = "none (CpuSimBackend)"`) to validate functional parity, CSR marshaling, and overflow fallback triggers without extrapolating hardware GPU speedups.
