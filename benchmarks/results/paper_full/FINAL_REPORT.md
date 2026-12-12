# CAV Section 5 Full Experimental Evaluation Report (`paper_full`)

## 1. Dual-Host Hardware Provenance
- **Local Multi-Core CPU Host**: `AMD Ryzen 9 5950X 16-Core Processor` (16 physical cores / 32 logical threads), `31.24 GiB` RAM, `rustc 1.100.1`, `Z3 version 4.17.0 - 64 bit`, `leanprover/lean4:v4.36.0` (CPU-only host: `CpuSimBackend` for local CSR simulation).
- **Colab Hardware GPU Host**: `NVIDIA Tesla T4` (`sm_75`, CUDA `13.0`, Driver `580.82.07`), 2-vCPU `Intel(R) Xeon(R) CPU @ 2.00GHz`, `12 GiB` RAM (`CRV_REQUIRE_NVCC=1`, results in `benchmarks/results/paper_full_colab_gpu/`, overlaid onto `fig3`, `fig5`, `fig6`, `table3_nra.md`, `table4_qe_compare.md`).

---

## 2. RQ0 Zero-Mismatch Differential Sanity Gate (`rq0_sanity_gate.json`)
| Gate | Cases | Points / Formulas | Parity Mismatch |
|---|---:|---:|---:|
| `micro_parity` (Suite I/II micro, 35 traces) | 35 | 64 | **0** |
| `suite2_parity` (`Q-FX`, `Q-SPLIT`, `Q-CROSS`, `Q-CALIB`) | 8 | 25 | **0** |
| `nra_parity` (Temporal `Q-ENERGY`, `Q-CIRCLE`, `Q-AMM`, `Q-COLLINEAR`) | 8 | 24 | **0** |
| `nra_parity` (Route-3 `Q-BARRIER-BATCH`) | 1 | 12 | **0** |

---

## 3. Quantitative Highlights Across RQ1–RQ6 (`0` Parity Mismatches Throughout)

### RQ1: Suite I Upstream Dogwood Compatibility (`rq1_dogwood_suite1.csv`, `fig1_rq1_dogwood`, `table1_rq1.md`)
- `176` rows across `streaming`, `correlated`, `durable`, and `isolated_rss` (`n=20,000, window=100`), all `parity_ok = true`.

### RQ2: Suite II Online Window Scaling & Tail Latency (`rq2_window_scaling.csv`, `rq2_tail_trace.csv`, `fig2_rq2_window_and_tails`)
- **LRA Helly + Point Exclusion (`Q-FX`, `W=50,000`)**: `agentic-rv` **`0.269 µs/ev`** (`3.71 Meps`) vs. `Z3-Inc-QF` `263.613 µs/ev` (**980x** speedup).
- **LRA Drift Envelope (`Q-CALIB`, `W=50,000`)**: `agentic-rv` **`0.130 µs/ev`** (`7.67 Meps`) vs. `Z3-Inc-QF` `274.131 µs/ev` (**2,108x** speedup).
- **LRA Shared-Witness `Since` (`Q-CROSS`, `W=50,000`)**: `agentic-rv` (`TwoSidedSharedSince`) **`0.978 µs/ev`** (`1.02 Meps`) vs. `Z3-Inc-QF` `369.116 µs/ev` (**377x** speedup; `Z3-Inc-QE` `7.67–30.5 ms` at `W<=100`).
- **LIA Congruence (`Q-SPLIT`, `W=500`)**: `agentic-rv` (`LiaHellyDeque`) **`2.331 µs/ev`** (`429k ev/s`) vs. `Z3-Inc-QE` `16,046.8 µs/ev` (**6,884x** speedup).

### RQ3: Multi-Tenant CSR Scaling & Memory Footprint (`rq3_throughput.csv`, `rq3_memory.csv`, `fig3_rq3_multitenant_throughput_mem`)
- **Local Ryzen 9 5950X (`100,000` tenants × `20` ev = `2M` events)**: `cpu-1t` **`6.24 Meps`** (`320.58 ms`), `cpu-rayon` `5.69 Meps` (`351.37 ms`); `agentic-rv-csr` **`751.2 B/tenant`** (`71.6 MiB` HWM delta), whereas `z3-since` consumes **`441,926 B/tenant`** (`2,166.4 MiB`) already at `5,000` tenants and is cleanly skipped (`skipped_above_cap`) at `>= 10k`.
- **Single-Stream `Q-CALIB` (`N = 10,000,000`)**: `cpu-1t` **`1,826.41 ms`** (`5.475 Meps`).
- **Colab NVIDIA Tesla T4 (`BinarySearch`, `50,000` tenants × `20` ev = `1M` events)**: `cuda-hw` **`577.09 Meps`** kernel-only (`1.733 ms` kernel, `5.285 ms` H2D, `0.278 ms` D2H) and `2.40 Meps` FFI E2E (`416.671 ms`, **`669.0 B/tenant`**) vs. 2-vCPU Xeon `cpu-rayon` `0.98 Meps` (`1,018.820 ms`).

### RQ4: Exact Arithmetic Bit-Width, Structure & Long-Horizon Memory (`rq4_*.csv`, `fig4_rq4_ablation_rss`, `table2_rq4.md`)
- **Bit-Width (`N=500,000` mixed primes)**: `i64_unsafe` (`2.27 ns/ev`) suffers **`245,458` silent overflow misjudgments (`49.1%`)**, while `i128_exact` (`7.20 ns/ev`, `3.17x` vs. `i64_unsafe`) and `big_rational` (`45.40 ns/ev`, `20.03x`) achieve **`0` misjudgments**.
- **Structure (`W=200, N=50,000`)**: `helly_deque` **`7.58 Meps`** (`0.13 µs` p50) vs. `naive_window_rescan` `340.4k ev/s` (**22.3x**); `since_queue_in_place` **`33.71 Meps`** vs. `since_queue_clone_pure` `14.23 Meps` (**2.37x**).
- **10M-Event RSS (`N=10,000,000`)**: `window_buffer_evict` remains strictly flat at **`5.738 MiB`** (`0.586 MiB` HWM delta, `1,001` active slots) vs. `no_evict_baseline` growing linearly to `43.625 MiB` (`500,000` slots).

### RQ5: Suite III NRA Temporal & Route-3 Batch Filtering (`rq5_nra_*.csv`, `fig5_rq5_nra`, `table3_nra.md`)
- **Temporal NRA (`W=50, N=100`)**:
  - `Q-ENERGY`: `agentic-rv nra` `367 ev/s` (1T) / **`3,668 ev/s`** (16T) vs. `nra-collapse` `13.1` / `140.3 ev/s` vs. `Z3-NRA` `82.2 ev/s`.
  - `Q-CIRCLE`: `agentic-rv nra` `483 ev/s` (1T) / **`5,023 ev/s`** (16T) vs. `Z3-NRA` `309.5 ev/s`.
  - `Q-AMM`: `agentic-rv nra` `306 ev/s` (1T) / **`3,353 ev/s`** (16T) vs. `Z3-NRA` `39.1 ev/s`.
- **Route-3 `Q-BARRIER-BATCH` (`B=50,000`)**:
  - **Colab Tesla T4 (`filter_cuda_hw`)**: **`369,855 qps`** (`B=4,096`) / **`392,552 qps`** (`B=16,384`) / **`238,317 qps`** (`B=50,000`) at `fallback = 0.00` (**10.3x–11.0x** over Colab 2T `sturm_rayon`, **~1,200x** over `z3_qf_nra`); at `fallback = 0.05`, **`209,293 qps`** (`B=50,000`, **5.81x** over 2T `sturm_rayon`).
  - **Local Ryzen 9 5950X (`16T`)**: `sturm_rayon` **`1,034,636 qps`** (`0.05` fallback) / `907,674 qps` (`0.00`), `filter_cpu_sim` `274,732 qps` (`0.00`), vs. `z3_qf_nra` `862–871 qps`.

### RQ6: Two-Paradigm QE Comparison Across Serial, Rayon-16T, Online & GPU (`rq6_qe_paradigm_compare.csv`, `fig6_rq6_qe_paradigm_compare`, `table4_qe_compare.md`)
- **LRA/LIA (`256` tenants × `50` ev = `12,800`, `W=500`, Ryzen 16T)**:
  - `Q-FX`: `online_incremental` **`14.69 Meps`** (16T) vs. `window` `14.46k ev/s` (16T) vs. `philly` `951 ev/s` (16T).
  - `Q-CALIB`: `online_incremental` **`29.99 Meps`** (16T) vs. `window` `27.78k ev/s` (16T) vs. `philly` `4.51k ev/s` (16T).
  - `Q-CROSS`: `online_incremental` **`9.01 Meps`** (16T) vs. `window` `8.99k ev/s` (16T) vs. `philly` `1.79k ev/s` (16T).
  - `Q-SPLIT`: `online_incremental` **`3.59 Meps`** (16T) vs. `window` `17.38k ev/s` (16T) vs. `philly` `2.12k ev/s` (16T).
- **Colab Tesla T4 (`64` tenants × `20` ev = `1,280`)**: `Q-FX` `window_helly_gpu` **`1.359 Meps`** (`W=50`) / **`1.084 Meps`** (`W=100`); `Q-CALIB` `window_helly_gpu` **`1.657 Meps`** (`W=100`); `Q-BARRIER-BATCH` `filter_nra` `gpu_batch` **`73,002 qps`**.
- **NRA (`16` tenants × `25` ev = `400`, `W=10`, Ryzen 16T)**: `Q-ENERGY` `nra` **`12,688 ev/s`** vs. `nra_collapse` `240 ev/s`; `Q-CIRCLE` `nra` **`25,140 ev/s`** vs. `nra_collapse` `895 ev/s`.

---

## 4. Artifact Index (`benchmarks/results/paper_full/`)
- **Provenance & Sanity Gate**: `provenance.json`, `rq0_sanity_gate.json`
- **CSVs**: `rq1_dogwood_suite1.csv`, `rq2_window_scaling.csv`, `rq2_tail_trace.csv`, `rq3_throughput.csv`, `rq3_memory.csv`, `rq4_bitwidth_ablation.csv`, `rq4_structure_ablation.csv`, `rq4_rss_curve.csv`, `rq5_nra_temporal.csv`, `rq5_nra_batch_filter.csv`, `rq6_qe_paradigm_compare.csv`
- **Markdown Tables**: `table1_rq1.md`, `table2_rq4.md`, `table3_nra.md`, `table4_qe_compare.md`
- **Figures (Vector PDF + 300-DPI PNG)**: `fig1_rq1_dogwood.{pdf,png}`, `fig2_rq2_window_and_tails.{pdf,png}`, `fig3_rq3_multitenant_throughput_mem.{pdf,png}`, `fig4_rq4_ablation_rss.{pdf,png}`, `fig5_rq5_nra.{pdf,png}`, `fig6_rq6_qe_paradigm_compare.{pdf,png}`
