# CAV Section 5 Artifact Evaluation Guide (`PAPER_EVAL.md`)

This document describes how to reproduce all **Section 5** experiments (`overleaf/sections/sec5_eval.tex`), extended artifact research questions (`run_paper_eval.py` `RQ0`–`RQ4`), Markdown tables (`table1_rq1.md`, `table2_rq4.md`, `pilot/REPORT.md`, `dogwood_compare/REPORT.md`, `cpu16t_vs_t4/SUMMARY.md`), and publication figures (`fig1_rq1_dogwood`–`fig4_rq4_ablation_rss`, `fig_ryzen16t_vs_t4_comparison`) for `agentic-rv`.

---

## 0. Paper Section 5 vs. Extended Artifact Evaluation Mapping

Because the CAV paper's Section 5 (`overleaf/sections/sec5_eval.tex`) and the standalone extended evaluation suite (`benchmarks/run_paper_eval.py`) organize sub-experiments under different numbering, the table below provides the exact 1-to-1 correspondence:

| Paper Section 5 (`sec5_eval.tex`) | Paper Content & Tables | Primary Artifact Command & Outputs | Extended `run_paper_eval.py` Counterpart |
|---|---|---|---|
| **Paper RQ1** (Compile-Once Reuse & Multi-Oracle Soundness) | Archived snapshot (`sec5_eval.tex`): `22` policies, `94` pts, `580` Z3 LRA + `81/81` CLI (`0.2–2.2 µs`); current `pilot/`: `82/82` CLI (`0.825–7.330 µs`) | `python3 -s benchmarks/run_benchmarks.py` (`Claim 1–2` in `benchmarks/results/<profile>/REPORT.md`) | `--rq 0` (`rq0_sanity_gate.json`: manifest `30` policies + Suite II `4` policies / `8` traces / `25` verdict points) |
| **Paper RQ2** (Production Dogwood Comparison) | Suite A (`21/21`), Suite B1 isolated slices, Suite B2 full Cedar `Authorizer`, Suite C `count_formerly_agg`, Suite E RSS (`Table 1`) | `python3 -s benchmarks/run_dogwood_compare.py` (`benchmarks/results/dogwood_compare/{dogwood_*.csv, REPORT.md}`) | `--rq 1` (`rq1_dogwood_suite1.csv` incl. `suite="isolated_rss"` `n=20000, window=100, peak_rss_mib`; `fig1_rq1_dogwood`, `table1_rq1.md`) |
| **Paper RQ3** (Offline Parallel Scaling & Exact Bit-Width Crossover) | C1 vs C2 Rayon 1–16T scaling, `big_rational_exact` crossover, CSR `CpuSimBackend` & overflow fallback | `python3 -s benchmarks/run_benchmarks.py` (`Claim 3` in `pilot/REPORT.md`, `claim3_*.csv`, standalone `--render-only` supported) | `--rq 3` (`rq3_throughput.csv`, `rq3_memory.csv`, `fig3_rq3_multitenant_throughput_mem`) + cross-host `plot_cpu16t_vs_t4.py` |
| **Paper RQ4** (Online Latency Tails, Clone Separation & Watermark Memory) | `SinceQueue`/`SingleAnchor`/`HellyDeque` tails (`Table 2`), `step_pure` vs `step_in_place`, `WindowBuffer::evict` | `python3 -s benchmarks/run_benchmarks.py` (`Claim 4` in `pilot/REPORT.md`) | `--rq 2` (`rq2_window_scaling.csv` + `rq2_tail_trace.csv`, `fig2_rq2_window_and_tails`) & `--rq 4` (`rq4_*.csv`, `fig4_rq4_ablation_rss`, `table2_rq4.md`) |

> **Paper Snapshot vs. Current Refreshed Pilot**: `overleaf/sections/sec5_eval.tex` preserves an archived baseline snapshot (`commit 424b82d`: **`81/81`** CLI checks and **`0.2–2.2 µs`** `compile_lra` compile medians across the 22 policies). The refreshed `benchmarks/results/pilot/` dataset (`22` policies, `94` trace points, `580/580` Z3 LRA matches, `17/17` upstream Dogwood checks) updates CLI coverage to **`82/82` passed** and records **`0.825–7.330 µs`** `compile_lra` medians (`0.000825–0.007330 ms` in `pilot/claim1_2_summary.json`).

---

## 1. Prerequisites & Working Directory

Run all commands from the repository root:

```bash
cd /home/heyang-li/research/Rv
```

Required toolchain:
- **Rust**: `cargo` / `rustc` (`export PATH="$HOME/.cargo/bin:$PATH"`). All Python harnesses resolve binaries cleanly via `$CARGO_TARGET_DIR` (if set) or `cargo metadata --no-deps --format-version 1`.
- **Z3 SMT Solver**: `z3` (`Z3 version 4.17.0` on `PATH` and `z3` C-API headers/library for `crv-smt-baseline`).
- **Python 3 (isolated site-packages)**: Invoke with **`python3 -s`** (or `PYTHONNOUSERSITE=1`) so system `numpy 1.26.4`, `matplotlib 3.6.3`, and `pandas 2.1.4` load cleanly without `~/.local` NumPy 2.x conflicts.
- **CUDA (optional)**: On CPU-only hosts, use `--cuda-mode sim` (default, `CpuSimBackend` for parity and CSR marshaling). On a CUDA-enabled GPU VM, pass `--cuda-mode hw`.

---

## 2. Materialized Datasets, Manifest Policies & Suite II Policies

All materialized benchmark trace files are indexed in `benchmarks/traces/DATASET_MANIFEST.json` (`71` files, `50,340,792` bytes = `48.01 MiB` total) with SHA-256 checksums, byte sizes, event counts, and exact reproduction commands:

| Directory | Contents | Scale / Count | Format |
|---|---|---|---|
| `benchmarks/traces/micro/` | Micro correctness & edge-case fixtures (incl. 0-event empty-trace rejection) | `31` files (`0–5` events) | Dogwood JSONL / Core LRA |
| `benchmarks/traces/suite1/` | Suite I (`p1_1`–`p1_4`, `tau-bench`, multi-tenant `K=256`) | `4` files (`10k`–`50k` events, ~`13.06 MiB`) | `crv-dogwood` JSONL |
| `benchmarks/traces/suite2/` | Suite II deterministic sanity & edge-case fixtures | `8` files (`3–4` events) | Core LRA / LIA JSONL |
| `benchmarks/traces/suite2_scale/` | Suite II (`Q-FX`, `Q-SPLIT`, `Q-CROSS`, `Q-CALIB`) | `12` files (`10k`, `50k`, `100k` each, ~`30.38 MiB`) | Core LRA / LIA JSONL |
| `benchmarks/traces/suite3_nra/` | Suite III NRA deterministic micro fixtures (`Q-ENERGY`, `Q-CIRCLE`, `Q-AMM`, `Q-COLLINEAR`) | `8` files (`2–4` events) | Core NRA JSONL |
| `benchmarks/traces/suite3_nra_scale/` | Suite III NRA scale traces + Route-3 1D barrier batches | `6` files (`2k`–`10k` traces, `4k`/`16k` batches, ~`2.16 MiB`) | Core NRA JSONL / `NraFilterBatchSpec` |
| `benchmarks/traces/rq4/` | RQ4 `p2_3` prime-denominator & `i128` boundary traces | `2` files (`50k` + `10k` events, ~`2.40 MiB`) | Core LRA JSONL |

Manifest policy counts:
- **`benchmarks/policies/manifest.json`**: **`30`** total policies (`22` `core`, `4` `core_error`, `4` `dogwood`), indexing **`35`** `core` micro trace cases across **`64`** verdict points and `7` `dogwood` micro traces (`16` leaf verdicts), plus `2` `negative_trace_rejections`.
- **`benchmarks/policies/suite2/manifest.json`**: **`4`** Suite II policies across **`8`** sanity traces totaling **`25`** verdict points.
- **`benchmarks/policies/suite3_nra/manifest.json`**: **`4`** Temporal NRA policies (`Q-ENERGY`, `Q-CIRCLE`, `Q-AMM`, `Q-COLLINEAR`) across **`8`** sanity traces totaling **`24`** verdict points, plus **`1`** Route-3 1D barrier batch (`Q-BARRIER-BATCH`, `12` formulas).

To regenerate or verify checksums, per-ID schema/generator binding, member completeness, recomputed byte totals, and line counts:

```bash
# Regenerate all materialized scale datasets (seed=42) and DATASET_MANIFEST.json
python3 -sB benchmarks/prepare_datasets.py

# Verify per-ID metadata/file binding, in-memory stream regeneration SHA-256, byte totals, and event counts for all 71 datasets
python3 -sB benchmarks/prepare_datasets.py --verify
```

Suite II policies live under `benchmarks/policies/suite2/`:

| Policy ID | File | Logic / Tier | Sample Traces |
|---|---|---|---|
| `Q-FX` | `benchmarks/policies/suite2/q_fx_slippage.json` | LRA Tier 2 (Helly + `r != r_stale`) | `q_fx_ok.jsonl`, `q_fx_stale_violation.jsonl` |
| `Q-SPLIT` | `benchmarks/policies/suite2/q_split_lia.json` | LIA Theorem 3 (`k == 0 mod 2` + linear bounds) | `q_split_ok.jsonl`, `q_split_lra_sat_lia_unsat.jsonl` |
| `Q-CROSS` | `benchmarks/policies/suite2/q_cross_since.json` | LRA Tier 3 (`ExR` over `Since`) | `q_cross_shared_ok.jsonl`, `q_cross_split_trap.jsonl` |
| `Q-CALIB` | `benchmarks/policies/suite2/q_calib_drift.json` | LRA Tier 2/3 (Bounded drift envelope) | `q_calib_ok.jsonl`, `q_calib_violation.jsonl` |

---

## 3. Running the Evaluation (`run_paper_eval.py`)

### Pilot Profile (Fast Smoke / CI Verification)
```bash
python3 -s benchmarks/run_paper_eval.py --profile pilot
```
Outputs land in `benchmarks/results/paper_pilot/`.

### Full Profile (Paper Numbers & Plots)
```bash
python3 -s benchmarks/run_paper_eval.py --profile full
```
Outputs land in `benchmarks/results/paper_full/`.

### Useful Flags
- `--rq {all,0,1,2,3,4,5,6}`: Run a single research question (e.g., `--rq 5` for Suite III NRA, `--rq 6` for 2-QE-Algorithm comparison).
- `--out-dir <path>`: Override output directory.
- `--cuda-mode {sim,hw}`: Select `CpuSimBackend` (`sim`, default) or live CUDA GPU (`hw`).
- `--colab-gpu-dir <path>`: Optional Colab GPU results directory to overlay onto `Fig 5` (`rq5_nra_batch_filter.csv`).
- `--skip-existing`: Reuse existing `dogwood_compare` or `rq*.csv` / `rq0_sanity_gate.json` outputs (unconditionally validates `rq0_sanity_gate.json` via `validate_rq0_gate_file`, verifies `rq3_throughput.csv` backend compatibility with `--cuda-mode`, preserves original producer metadata in `provenance.json` / inline `# provenance:` headers, and appends audit entries under `reuse_checks` / `last_reused_by`).
- `--skip-build`: Skip `cargo build --release`.
- `--no-plot`: Skip automatic figure generation.

---

## 4. Plotting Only (`plot_paper_figures.py` & `plot_cpu16t_vs_t4.py`)

To regenerate figures and Markdown tables from an existing results directory (skipping `# provenance:` and `#`-comment lines via shared `benchmarks/cargo_paths.py` helpers, skipping missing RQ CSVs while strictly checking `rq1_dogwood_suite1.csv` `isolated_rss`, `rq3_throughput.csv` `verdict_parity == "ok"` / throughput arithmetic / `cuda-hw` phase-sum monotonicity, and `rq4_rss_curve.csv` per-checkpoint `vm_rss_mib` series rather than constant `post_rss_mib`):

```bash
python3 -s benchmarks/plot_paper_figures.py --results-dir benchmarks/results/paper_full
```

To regenerate the Ryzen 9 5950X vs Colab Tesla T4 cross-host comparison (`merged_*.csv`, `SUMMARY.md`, `fig_ryzen16t_vs_t4_comparison.{pdf,png}`) from single-run `claim3_partitioned_csr.csv` and 27-column `suite2_gpu_vs_cpu.csv`:

```bash
python3 -s benchmarks/plot_cpu16t_vs_t4.py \
  --colab-dir benchmarks/results/colab_gpu \
  --local-dir benchmarks/results/local_ryzen16t \
  --out-dir benchmarks/results/cpu16t_vs_t4
```

Both `plot_paper_figures.py` and `plot_cpu16t_vs_t4.py` strip PDF `CreationDate` (`metadata={"CreationDate": None}`), verify reported throughput (`n / (duration_ms * 1000.0)`) and single-invocation monotonicity/additivity (`h2d + kernel + d2h <= stream_warm + 0.05 <= ffi_e2e + 0.05`, `marshal + ffi_e2e <= total_e2e + 0.05`), enforce the full 4-point CSR (all 4 algorithms) + 14-point Suite II grid by default (use `--allow-custom-grid` only for intentional subsets), write repository/output-relative POSIX source paths in `SUMMARY.md`, and plot Panel (d) as an exact single-invocation 6-component breakdown summing to `gpu_total_e2e_ms` (`"Rust Host Marshal"`, `"Rust Unpack/Dispatch"`, `"C Host SegTree + CUDA Alloc/Sync"`, `"PCIe H2D"`, `"CUDA Kernel"`, `"PCIe D2H"`). Standalone partial summary directories such as `benchmarks/results/colab_gpu/claim3_pilot/` can also be rendered via `python3 -s benchmarks/run_benchmarks.py --render-only --out-dir benchmarks/results/colab_gpu/claim3_pilot`.

---

## 5. Expected Output Files, Source-Tree Provenance & `MiB` Shared CSV Contract

In `<out-dir>` (default `benchmarks/results/paper_<profile>/`):
- `provenance.json` & inline `# provenance: {...}` headers: Git SHA + **`source_tree_sha256`** (`compute_source_tree_sha256(repo_root)` hashing every `.rs`/`.toml`/`.cu`/`.h` under `crv-rust/crates/` [excluding top-level `crv-rust/Cargo.toml`] and depth-1 `.py` under `benchmarks/` in ascending UTF-8 POSIX path order as `"{rel_posix}\\0{file_sha256}\\n"`, verifying source equivalence across `git_dirty: true` and Ryzen 16T vs. Tesla T4 cross-host runs), CPU/RAM/GPU hardware, Rust/Z3/Lean/Python versions, per-artifact `executed`/`reused_existing`/`preexisting_unrequested` status preserving original `producer` metadata (`reuse_checks` / `last_reused_by`), `run_rq1` embedded `dogwood_compare_provenance`, and executed commands.
- `rq0_sanity_gate.json`: Verified micro (`30` manifest policies / `35` core traces / `64` verdict points + `4` Dogwood) + Suite II (`4` policies / `8` traces / `25` verdict points) parity gate unconditionally enforced via `validate_rq0_gate_file` (`cases > 0`, `points > 0`, `parity_mismatch == 0`, `passed == true` if present).
- `rq1_dogwood_suite1.csv`: Normalized Suite I Dogwood vs. `agentic-rv` streaming/correlated/durable metrics (with inline `# provenance:` recording reused `dogwood_compare` metadata & `source_tree_sha256`) plus dedicated `suite="isolated_rss"` rows (`n=20000`, `window=100`, `peak_rss_mib` in **`MiB`** = `KiB / 1024.0`).
- `rq2_window_scaling.csv`, `rq2_tail_trace.csv`: Window scaling (`W` vs. amortized latency, isolated subprocess `z3_peak_hwm_mib` in **`MiB`**) and per-event tail latency trace.
- `rq3_throughput.csv`, `rq3_memory.csv`: Multi-tenant CSR throughput across all 4 engines (`cpu-1t`, `cpu-rayon`, `cuda-hw`/`cuda-sim`, `z3-rayon-pool`) under a unified **`&PartitionedTrace -> Vec<bool>`** timing boundary (filtered on `multitenant_since`; `observed_tenants == tenants`, `verdict_parity == "ok"`, throughput consistency, real `cuda-hw` `cudaEventElapsedTime` phase columns satisfying `h2d + kernel + d2h <= elapsed_ms + 0.05` or `NA` on CPU/`CpuSim`/fallback) and subprocess-isolated memory footprint (`rq3-mem-cell` reporting `observed_tenants`, `process_peak_hwm_mib`, `baseline_rss_mib`, `post_rss_mib`, `hwm_delta_mib`, `rss_delta_mib`, `verdict_parity`, `status` in **`MiB`**).
- `rq4_bitwidth_ablation.csv`, `rq4_structure_ablation.csv`, `rq4_rss_curve.csv`: `i64`/`i128`/`BigRational` ablation, `HellyDeque`/`SinceQueue` (`since_queue_in_place` + single-clone `since_queue_clone_pure`) vs. naive rescan, and long-horizon RSS curve plotting per-checkpoint **`vm_rss_mib`** trajectories (alongside terminal `post_rss_mib`, `process_peak_hwm_mib`, `hwm_delta_mib` in **`MiB`**).
- `suite2_gpu_vs_cpu.csv` (`27` columns): Header `[workload, n, k_segments, window_size, cpu_model, rayon_threads, gpu_device, cpu_1t_ms, cpu_rayon_ms, gpu_marshal_ms, gpu_ffi_e2e_ms, gpu_total_e2e_ms, gpu_h2d_ms, gpu_kernel_ms, gpu_d2h_ms, gpu_stream_warm_ms, cpu_1t_meps, cpu_rayon_meps, gpu_ffi_meps, gpu_total_meps, gpu_stream_warm_meps, speedup_gpu_ffi_vs_1t, speedup_gpu_ffi_vs_rayon, speedup_gpu_total_vs_1t, speedup_gpu_total_vs_rayon, fallback_triggered, parity_mismatch]`, cleanly separating repeated-run median `gpu_marshal_ms`, `gpu_ffi_e2e_ms`, `gpu_total_e2e_ms`, `gpu_h2d_ms`, `gpu_kernel_ms`, `gpu_d2h_ms`, and `gpu_stream_warm_ms` (with `"NA"` on CPU/`CpuSimBackend` hardware columns).
- Figures & Tables: `fig1_rq1_dogwood.{pdf,png}`, `fig2_rq2_window_and_tails.{pdf,png}`, `fig3_rq3_multitenant_throughput_mem.{pdf,png}`, `fig4_rq4_ablation_rss.{pdf,png}`, `table1_rq1.md`, `table2_rq4.md`.
