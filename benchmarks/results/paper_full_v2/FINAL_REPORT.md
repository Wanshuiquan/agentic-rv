# CAV Section 5 Post-Opt Full Experimental Evaluation Report (`paper_full_v2`)

## 1. Dual-Host Hardware Provenance (`HEAD 0d730655`, B1–B8 + Wave 2)
- **Local Multi-Core CPU Host**: `AMD Ryzen 9 5950X 16-Core Processor` (16 physical cores / 32 logical threads), `31.24 GiB` RAM, `rustc 1.100.1`, `Z3 version 4.17.0 - 64 bit`, `leanprover/lean4:v4.36.0` (`CpuSimBackend` for local CSR simulation; full run `905.92s`).
- **Colab Hardware GPU Host**: `NVIDIA Tesla T4` (`sm_75`, CUDA `13.0`, Driver `580.82.07`), 2-vCPU `Intel(R) Xeon(R) CPU @ 2.00GHz`, `12 GiB` RAM (`CRV_REQUIRE_NVCC=1 CRV_REQUIRE_CUDA_HW=1`, results in `benchmarks/results/paper_full_v2_colab_gpu/`, overlaid onto `fig3`, `fig5`, `fig6`, `table3_nra.md`, `table4_qe_compare.md`).

---

## 2. Zero-Mismatch Verification Gates (`0` Failures, `0` Parity Mismatches)
- **RQ0 (`rq0_sanity_gate.json`)**: `micro_parity` (`35` cases, `64` pts), `suite2_parity` (`8` cases, `25` pts), `nra_parity` (`8` temporal / `24` pts + `1` batch / `12` formulas) — **`parity_mismatch = 0`**.
- **Datasets (`benchmarks/traces/DATASET_MANIFEST.json`)**: `71` datasets (`48.01 MiB` / `50,340,792` bytes) verified via `prepare_datasets.py --verify`.
- **Verus & Dogwood**: `cargo verus verify` exit `0`; `cargo test -p crv-dogwood --features dogwood-upstream` `29/29` passed.
- **Live Tesla T4 Hardware CUDA Gates**: `crv-cuda-ffi` `10/10` passed, `crv-cuda` `43/43` passed, `crv-bench claim3 --profile pilot` `184/184` rows (`all_parity_ok=true`).

---

## 3. Headline Quantitative Highlights Across RQ1–RQ6

- **RQ1 (Suite I Upstream Dogwood)**: `176` rows across `streaming`, `correlated`, `durable`, and `isolated_rss` (`n=20,000, window=100`), all `parity_ok = true` (`table1_rq1.md`, `fig1_rq1_dogwood`).
- **RQ2 (Suite II Online Window Scaling & Tails, `W=10..50,000`)**: `Q-FX` `0.268 µs/ev` (`3.73 Meps`), `Q-CALIB` `0.131 µs/ev` (`7.65 Meps`), `Q-CROSS` `0.988 µs/ev` (`1.01 Meps`), `Q-SPLIT` `2.329 µs/ev` (`429k ev/s`) at `W=50,000` (`fig2_rq2_window_and_tails`).
- **RQ3 (Multi-Tenant CSR Scaling & Memory)**:
  - **Local Ryzen 16T (`100k` tenants × `20` ev = `2M`)**: `cpu-rayon` **`19.62 Meps`** (`101.92 ms`, **3.45×** vs Pre-Opt); `agentic-rv-csr` **`584.3 B/tenant`** (`55.72 MiB` HWM delta); `q_calib_long_stream` (`10M` ev) **`5.78 Meps`**.
  - **Colab Tesla T4 (`50k` tenants × `20` ev = `1M`)**: `cuda-hw` **`4.46 Meps`** E2E (`224.33 ms`, **1.86×** vs Pre-Opt; kernel-only **`573.64 Meps`** in `1.74 ms`, `h2d=2.07 ms`) (`fig3_rq3_multitenant_throughput_mem`).
- **RQ4 (Exact Arithmetic, Structure & `10M` RSS)**: `i64_unsafe` suffers **`245,458` silent misjudgments (`49.1%`)** vs `0` for `i128_exact` (`7.03 ns/ev`); `window_buffer_evict` remains strictly flat at **`5.738 MiB`** (`1,001` slots at `10M` events) (`fig4_rq4_ablation_rss`, `table2_rq4.md`).
- **RQ5 (Suite III NRA Temporal & Route-3 Batch)**:
  - **Local Ryzen 16T (`B=50,000`)**: `sturm_rayon` **`10,386,688 qps`** (`0.00` fallback, **11.44×** vs Pre-Opt) / **`7,811,094 qps`** (`0.05`) / **`4,298,818 qps`** (`0.20`); `sturm_serial_1t` **`1,096,804 qps`** (`0.00`, **13.93×** vs Pre-Opt).
  - **Colab Tesla T4 (`filter_cuda_hw`, `B=50,000`)**: **`446,675 qps`** (`0.00` fallback, **1.87×** vs Pre-Opt) / **`110,508 qps`** (`0.20` fallback, fallback `46.04 ms` vs `365.34 ms`, **7.93×** faster fallback) (`fig5_rq5_nra`, `table3_nra.md`).
- **RQ6 (2-QE-Algorithm Comparison)**:
  - **Local Ryzen 16T (`W=500`)**: `online_incremental` reaches `8.96 Meps` (`Q-FX`), `26.66 Meps` (`Q-CALIB`), `7.43 Meps` (`Q-CROSS`), `3.59 Meps` (`Q-SPLIT`), orders of magnitude above `window` (`8.95k–27.07k ev/s`) and `philly` (`944.5–4,533 ev/s`).
  - **Colab Tesla T4 (`window_helly_gpu`)**: **`3,248,566 ev/s`** (`Q-FX W=100`, **3.00×** vs Pre-Opt) and **`3,866,345 ev/s`** (`Q-CALIB W=10`, **2.32×** vs Pre-Opt) (`fig6_rq6_qe_paradigm_compare`, `table4_qe_compare.md`).

---

## 4. Artifact Index (`benchmarks/results/paper_full_v2/`)
- **Reports & Provenance**: `BEFORE_VS_AFTER.md`, `FINAL_REPORT.md`, `provenance.json`, `rq0_sanity_gate.json`
- **CSVs**: `rq1_dogwood_suite1.csv`, `rq2_window_scaling.csv`, `rq2_tail_trace.csv`, `rq3_throughput.csv`, `rq3_memory.csv`, `rq4_bitwidth_ablation.csv`, `rq4_structure_ablation.csv`, `rq4_rss_curve.csv`, `rq5_nra_temporal.csv`, `rq5_nra_batch_filter.csv`, `rq6_qe_paradigm_compare.csv`
- **Markdown Tables**: `table1_rq1.md`, `table2_rq4.md`, `table3_nra.md`, `table4_qe_compare.md`
- **Figures (PDF + 300-DPI PNG)**: `fig1_rq1_dogwood.{pdf,png}`, `fig2_rq2_window_and_tails.{pdf,png}`, `fig3_rq3_multitenant_throughput_mem.{pdf,png}`, `fig4_rq4_ablation_rss.{pdf,png}`, `fig5_rq5_nra.{pdf,png}`, `fig6_rq6_qe_paradigm_compare.{pdf,png}`
- **Companion Post-Opt Directories**: `benchmarks/results/local_ryzen16t_v2/`, `benchmarks/results/paper_full_v2_colab_gpu/`
