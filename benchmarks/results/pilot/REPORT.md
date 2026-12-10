# Benchmark Suite v0.1 Experimental Report (`pilot`)

## Provenance & Environment

| Field | Value |
|---|---|
| Timestamp (UTC) | `2026-12-10T08:22:23Z` |
| Git Commit | `f73f73ce67fd897fee4fe167c7a2e434a2396e46` (dirty: `True`) |
| Source Tree SHA-256 | `d61eb04316f2c72a24519d89298b19f0564b122e8f6a12bd81bb743d0f1b1471` (`111` files) |
| Rust Toolchain | `rustc 1.100.1 (20ddd0171 2026-11-25)` |
| Verus Toolchain | `Verus Version: 0.2026.09.20.aef82ed` |
| Lean 4 Toolchain | `leanprover/lean4:v4.36.0` |
| Z3 SMT Oracle | `Z3 version 4.17.0 - 64 bit` |
| CPU | `AMD Ryzen 9 5950X 16-Core Processor` (32 logical cores) |
| Host RAM | `31.24 GiB` |
| GPU / CUDA | `none (CpuSimBackend)` |
| PRNG Seed | `20261205` |

CLI invocations:
- `crv check-policy --policy <path> --json`
- `crv eval-core --policy <path> --trace <path> [--trace <path>...] --json`
- `crv eval-temporal --trace <path> --op <since|until> --interval <json> --mode <merge|bsearch|since-queue|single-anchor|cuda-sim-bsearch|cuda-sim-merge> --json`
- `crv eval-dogwood --policy <path> --trace <path> [--eval-mode <adapter|bool|rows>] [--partition] --json`
- `/home/heyang-li/research/Rv/crv-rust/target/release/crv-bench run-all --repo-root /home/heyang-li/research/Rv --benchmarks-dir /home/heyang-li/research/Rv/benchmarks --out-dir /home/heyang-li/research/Rv/benchmarks/results/pilot --profile pilot --seed 20261205 --crv-bin /home/heyang-li/research/Rv/crv-rust/target/release/crv`

## Claim 1: Compile-Once Trace-Independent Reuse

- Policies compiled once: **22**, total trace points evaluated: **94**, mismatches: **0**, recompilations: **0**, runtime SMT calls: **0**.

| Policy | Family | Horizon `(past, future)` | Compile Median (ms) | Traces | Points | Eval Median (ms) | Z3 Matched |
|---|---|---|---:|---:|---:|---:|---:|
| `P2.1a` | P2 | `(0, 0)` | 0.0009 | 2 | 3 | 0.0035 | 3/3 |
| `P2.1b` | P2 | `(0, 0)` | 0.0008 | 2 | 3 | 0.0018 | 3/3 |
| `P2.1c` | P2 | `(0, 0)` | 0.0009 | 2 | 3 | 0.0032 | 3/3 |
| `P2.2` | P2 | `(4, 0)` | 0.0012 | 1 | 5 | 0.0185 | 5/5 |
| `P2.3` | P2 | `(10, 0)` | 0.0012 | 2 | 8 | 0.0315 | 8/8 |
| `P3.1a` | P3 | `(5, 0)` | 0.0067 | 2 | 5 | 0.0202 | 5/5 |
| `P3.1b` | P3 | `(0, 0)` | 0.0031 | 1 | 1 | 0.0023 | 1/1 |
| `P3.2a` | P3 | `(5, 0)` | 0.0073 | 9 | 39 | 2.4625 | 39/39 |
| `P3.2b-unsat` | P3 | `(0, 0)` | 0.0038 | 1 | 1 | 0.0029 | 1/1 |
| `P3.2b-sat` | P3 | `(0, 0)` | 0.0041 | 1 | 1 | 0.0031 | 1/1 |
| `P3.2c` | P3 | `(0, 0)` | 0.0040 | 1 | 1 | 0.0031 | 1/1 |
| `P3.2d` | P3 | `(0, 0)` | 0.0025 | 1 | 1 | 0.0020 | 1/1 |
| `P3.2e` | P3 | `(5, 0)` | 0.0046 | 2 | 5 | 0.0170 | 5/5 |
| `P3.3a-disj` | P3 | `(0, 0)` | 0.0058 | 1 | 1 | 0.0093 | 1/1 |
| `P3.3a-root7` | P3 | `(0, 0)` | 0.0013 | 1 | 1 | 0.0010 | 1/1 |
| `P3.3b-sat` | P3 | `(0, 0)` | 0.0044 | 1 | 1 | 0.0147 | 1/1 |
| `P3.3b-unsat` | P3 | `(0, 0)` | 0.0041 | 1 | 1 | 0.0142 | 1/1 |
| `P3.3b-neg` | P3 | `(5, 0)` | 0.0034 | 2 | 5 | 0.0163 | 5/5 |
| `P3.3c-pos` | P3 | `(0, 0)` | 0.0010 | 2 | 2 | 0.0024 | 2/2 |
| `P3.3c-neg` | P3 | `(0, 0)` | 0.0012 | 1 | 1 | 0.0019 | 1/1 |
| `P3.3d` | P3 | `(0, 0)` | 0.0025 | 2 | 2 | 0.0051 | 2/2 |
| `P3.3e` | P3 | `(2, 0)` | 0.0054 | 2 | 4 | 0.0261 | 4/4 |

## Claim 2: Exact Real-Witness Soundness vs Independent Oracles

| Oracle Suite | Total Queries | Matched | False Pos | False Neg | Z3 Unknown | Z3 Timeout |
|---|---:|---:|---:|---:|---:|---:|
| Manifest Micro + Unseen Calibration (Z3 LRA) | 94 | 94 | 0 | 0 | 0 | 0 |
| 100 Randomized Core RQC Traces (Z3 LRA) | 366 | 366 | 0 | 0 | 0 | 0 |
| 120 Randomized Multi-Window Helly Queries (Z3 LRA) | 120 | 120 | 0 | 0 | 0 | 0 |
| **Combined Z3 LRA Total** | 580 | 580 | 0 | 0 | 0 | 0 |

- End-to-end CLI checks (`crv check-policy`, `eval-core`, `eval-temporal`, `eval-dogwood`): **82/82 passed**.
- Upstream `dogwood_language::InMemoryTemporalEngine` differential checks: **17/17 passed** (mismatches: **0**).

## Claim 3: Offline Parallel Throughput, Span & Bit-Width Fallback

- All Claim 3 parity checks passed: **True**.
> Note: No CUDA hardware target was executed in this run (`gpu_device = "none (CpuSimBackend)"`). `CpuSimBackend` measurements verify bitwise parity, CSR marshaling, dispatch overhead, and overflow-fallback handling only; no GPU speedup is extrapolated.

### 3.1 Single-Trace Scaling (`n = 100,000`, `SmallI128`, `Since`)

| Threads | Skew | MergeRank Median (ms) | MergeRank M ev/s | BinarySearch Median (ms) | BinarySearch M ev/s | Parity |
|---:|---|---:|---:|---:|---:|---|
| 1 | `uniform` | 58.6813 | 1.70 | 59.0072 | 1.69 | True |
| 2 | `uniform` | 30.6192 | 3.27 | 31.1702 | 3.21 | True |
| 4 | `uniform` | 15.7487 | 6.35 | 15.4654 | 6.47 | True |
| 8 | `uniform` | 8.8189 | 11.34 | 7.9755 | 12.54 | True |
| 16 | `uniform` | 5.8386 | 17.13 | 4.8616 | 20.57 | True |
| 1 | `heavy_ties` | 54.4384 | 1.84 | 59.0825 | 1.69 | True |
| 2 | `heavy_ties` | 27.9764 | 3.57 | 31.2827 | 3.20 | True |
| 4 | `heavy_ties` | 14.7736 | 6.77 | 15.7227 | 6.36 | True |
| 8 | `heavy_ties` | 8.4471 | 11.84 | 7.9893 | 12.52 | True |
| 16 | `heavy_ties` | 5.3202 | 18.80 | 4.7894 | 20.88 | True |

### 3.2 Rational Bit-Width Fast Path vs Fallback (`n = 10,000`, `Since`)

| Bit-Width | Engine | Threads | Median (ms) | Marshal (ms) | Fallback | Reason | Parity |
|---|---|---:|---:|---:|---|---|---|
| `small_i128` | `cpu_merge_rank` | 1 | 5.6302 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cpu_binary_search` | 1 | 4.7021 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cpu_merge_rank` | 16 | 1.0586 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cpu_binary_search` | 16 | 0.5791 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cuda_sim_bsearch` | 1 | 0.6457 | 0.1955 | False | `none` | True |
| `small_i128` | `cuda_sim_merge` | 1 | 0.4299 | 0.1975 | False | `none` | True |
| `mixed_primes_lcm_overflow` | `cpu_merge_rank` | 1 | 1.7339 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cpu_binary_search` | 1 | 4.5987 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cpu_merge_rank` | 16 | 0.4918 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cpu_binary_search` | 16 | 0.5426 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cuda_sim_bsearch` | 1 | 1.1679 | 0.0999 | True | `CommonDenominatorOverflow` | True |
| `mixed_primes_lcm_overflow` | `cuda_sim_merge` | 1 | 1.1340 | 0.0952 | True | `CommonDenominatorOverflow` | True |
| `big_rational_exact` | `cpu_merge_rank` | 1 | 311.2634 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cpu_binary_search` | 1 | 1195.8768 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cpu_merge_rank` | 16 | 25.2184 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cpu_binary_search` | 16 | 88.9698 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cuda_sim_bsearch` | 1 | 28.9147 | 1.6426 | True | `NonSmallRational` | True |
| `big_rational_exact` | `cuda_sim_merge` | 1 | 28.8167 | 1.6196 | True | `NonSmallRational` | True |

### 3.3 Partitioned CSR Breakdown (`uniform`)

| `n` | `K` | Backend | Target | Median (ms) | Marshal (ms) | Dispatch (ms) | Kernel GPU (ms) | M ev/s | Parity |
|---:|---:|---|---|---:|---:|---:|---:|---:|---|
| 50,000 | 1 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 4.1439 | 0.0000 | 0.0000 | NA | 12.07 | True |
| 50,000 | 1 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 3.6438 | 0.0000 | 0.0000 | NA | 13.72 | True |
| 50,000 | 1 | `cuda_sim_bsearch` | `CpuSim` | 4.4973 | 1.3633 | 2.4510 | NA | 11.12 | True |
| 50,000 | 1 | `cuda_sim_merge` | `CpuSim` | 3.2037 | 1.3738 | 1.1450 | NA | 15.61 | True |
| 50,000 | 16 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 5.9273 | 0.0000 | 0.0000 | NA | 8.44 | True |
| 50,000 | 16 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 4.4394 | 0.0000 | 0.0000 | NA | 11.26 | True |
| 50,000 | 16 | `cuda_sim_bsearch` | `CpuSim` | 7.1662 | 3.0298 | 1.9302 | NA | 6.98 | True |
| 50,000 | 16 | `cuda_sim_merge` | `CpuSim` | 6.2532 | 2.9776 | 1.1142 | NA | 8.00 | True |
| 50,000 | 256 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 8.7099 | 0.0000 | 0.0000 | NA | 5.74 | True |
| 50,000 | 256 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 6.0397 | 0.0000 | 0.0000 | NA | 8.28 | True |
| 50,000 | 256 | `cuda_sim_bsearch` | `CpuSim` | 10.5160 | 4.9668 | 1.4011 | NA | 4.75 | True |
| 50,000 | 256 | `cuda_sim_merge` | `CpuSim` | 10.0873 | 4.9470 | 1.1000 | NA | 4.96 | True |
| 50,000 | 1024 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 11.1252 | 0.0000 | 0.0000 | NA | 4.49 | True |
| 50,000 | 1024 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 8.6408 | 0.0000 | 0.0000 | NA | 5.79 | True |
| 50,000 | 1024 | `cuda_sim_bsearch` | `CpuSim` | 13.8360 | 6.8243 | 1.1259 | NA | 3.61 | True |
| 50,000 | 1024 | `cuda_sim_merge` | `CpuSim` | 13.7333 | 6.7515 | 1.0973 | NA | 3.64 | True |

### 3.4 Multi-Window Helly Batch Parity (`W = 16`)

| `n` | `K` | Closed Singleton Rate | Exact Median (ms) | GPU/Sim Total (ms) | Marshal (ms) | Dispatch (ms) | Kernel GPU (ms) | Parity |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1,000 | 1 | 0.5% | 0.7916 | 0.0852 | 0.0424 | 0.0424 | NA | True |
| 1,000 | 16 | 2.3% | 0.7942 | 0.0817 | 0.0444 | 0.0384 | NA | True |
| 1,000 | 256 | 18.9% | 0.1339 | 0.0594 | 0.0360 | 0.0238 | NA | True |
| 10,000 | 1 | 0.1% | 8.8584 | 1.2505 | 0.5558 | 0.7006 | NA | True |
| 10,000 | 16 | 0.4% | 8.7638 | 1.2672 | 0.5623 | 0.7057 | NA | True |
| 10,000 | 256 | 3.6% | 7.0867 | 1.2306 | 0.5574 | 0.6780 | NA | True |

## Claim 4: Online Latency Tails, Clone Separation & Watermark-Bounded Memory

- All Claim 4 parity checks passed: **True**.

### 4.1 Per-Step Latency Tails (`p50`, `p99`, `p99.9`, `max` in ns)

| Workload | Param | Monitor | Stream Median (ms) | p50 (ns) | p99 (ns) | p99.9 (ns) | max (ns) | Max Q Len | Parity |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| `steady_window` | `W=10` | `SinceQueue_0inI` | 0.641 | 50 | 170 | 210 | 5850 | 7 | True |
| `steady_window` | `W=10` | `SinceQueue_0notInI` | 0.646 | 40 | 110 | 150 | 210 | 7 | True |
| `steady_window` | `W=10` | `SingleAnchor` | 0.864 | 60 | 100 | 110 | 12590 | 1 | True |
| `steady_window` | `W=10` | `HellyDeque` | 2.394 | 130 | 230 | 270 | 5210 | 19 | True |
| `steady_window` | `W=100` | `SinceQueue_0inI` | 0.638 | 50 | 150 | 170 | 200 | 12 | True |
| `steady_window` | `W=100` | `SinceQueue_0notInI` | 0.639 | 40 | 90 | 100 | 4470 | 12 | True |
| `steady_window` | `W=100` | `SingleAnchor` | 0.864 | 60 | 100 | 100 | 4510 | 1 | True |
| `steady_window` | `W=100` | `HellyDeque` | 2.487 | 130 | 260 | 320 | 4790 | 46 | True |
| `steady_window` | `W=1000` | `SinceQueue_0inI` | 0.640 | 50 | 150 | 170 | 4570 | 12 | True |
| `steady_window` | `W=1000` | `SinceQueue_0notInI` | 0.640 | 40 | 90 | 100 | 160 | 12 | True |
| `steady_window` | `W=1000` | `SingleAnchor` | 0.881 | 60 | 100 | 110 | 4490 | 1 | True |
| `steady_window` | `W=1000` | `HellyDeque` | 2.481 | 130 | 260 | 310 | 4750 | 208 | True |
| `burst_jump_expiry` | `burst_q=100` | `SinceQueue_0notInI` | 1.800 | 80 | 2440 | 2890 | 8620 | 90 | True |
| `burst_jump_expiry` | `burst_q=100` | `SingleAnchor` | 0.925 | 70 | 80 | 100 | 5040 | 1 | True |
| `burst_jump_expiry` | `burst_q=100` | `HellyDeque` | 4.349 | 170 | 4752 | 7110 | 7260 | 329 | True |
| `burst_jump_expiry` | `burst_q=1000` | `SinceQueue_0notInI` | 2.113 | 90 | 190 | 4720 | 33490 | 824 | True |
| `burst_jump_expiry` | `burst_q=1000` | `SingleAnchor` | 0.914 | 60 | 80 | 100 | 4490 | 1 | True |
| `burst_jump_expiry` | `burst_q=1000` | `HellyDeque` | 4.274 | 160 | 220 | 4892 | 68470 | 3076 | True |
| `burst_jump_expiry` | `burst_q=4000` | `SinceQueue_0notInI` | 2.173 | 100 | 200 | 230 | 143650 | 3213 | True |
| `burst_jump_expiry` | `burst_q=4000` | `SingleAnchor` | 0.935 | 60 | 80 | 100 | 4550 | 1 | True |
| `burst_jump_expiry` | `burst_q=4000` | `HellyDeque` | 4.173 | 170 | 220 | 360 | 268180 | 12233 | True |

### 4.2 Zero-Expiry Growing-Window Clone Separation (`step_pure` vs `step_in_place`)

| Monitor | `n` | Elapsed Median (ms) | Final Active Items | Cumulative Cloned Items | Est. Cloned Bytes | Peak RSS `VmHWM` (KiB) |
|---|---:|---:|---:|---:|---:|---:|
| `since_pure` | 500 | 0.9179 | 500 | 124,750 | 7,984,000 | 4,904 |
| `since_pure` | 1,000 | 5.6577 | 1,000 | 499,500 | 31,968,000 | 5,120 |
| `since_pure` | 2,000 | 14.2493 | 2,000 | 1,999,000 | 127,936,000 | 5,064 |
| `since_pure` | 5,000 | 112.0706 | 5,000 | 12,497,500 | 799,840,000 | 6,228 |
| `since_in_place` | 500 | 0.0214 | 500 | 0 | 0 | 4,772 |
| `since_in_place` | 1,000 | 0.0303 | 1,000 | 0 | 0 | 4,940 |
| `since_in_place` | 2,000 | 0.0643 | 2,000 | 0 | 0 | 5,064 |
| `since_in_place` | 5,000 | 0.1532 | 5,000 | 0 | 0 | 5,340 |
| `since_in_place` | 20,000 | 0.6736 | 20,000 | 0 | 0 | 7,196 |
| `single_anchor` | 500 | 0.0244 | 1 | 0 | 0 | 4,544 |
| `single_anchor` | 1,000 | 0.0418 | 1 | 0 | 0 | 4,620 |
| `single_anchor` | 2,000 | 0.0906 | 1 | 0 | 0 | 4,788 |
| `single_anchor` | 5,000 | 0.2230 | 1 | 0 | 0 | 5,084 |
| `single_anchor` | 20,000 | 0.9617 | 1 | 0 | 0 | 5,788 |
| `helly_pure` | 200 | 1.2167 | 800 | 79,600 | 9,870,400 | 5,544 |
| `helly_pure` | 500 | 9.7318 | 2,000 | 499,000 | 61,876,000 | 6,228 |
| `helly_pure` | 1,000 | 35.5626 | 4,000 | 1,998,000 | 247,752,000 | 7,660 |
| `helly_pure` | 2,000 | 130.4980 | 8,000 | 7,996,000 | 991,504,000 | 10,716 |
| `helly_in_place` | 200 | 0.0415 | 800 | 0 | 0 | 5,140 |
| `helly_in_place` | 500 | 0.1479 | 2,000 | 0 | 0 | 5,440 |
| `helly_in_place` | 1,000 | 0.3711 | 4,000 | 0 | 0 | 5,648 |
| `helly_in_place` | 2,000 | 0.7569 | 8,000 | 0 | 0 | 6,576 |
| `helly_in_place` | 10,000 | 4.9821 | 40,000 | 0 | 0 | 16,312 |

### 4.3 `WindowBuffer::evict` Watermark-Bounded Memory (`[M-17]` Horizon Parity)

| Evict Enabled | Stride | `n` | Window | Elapsed (ms) | Max Active Len | Final Active Len | Evicted | Final `base_idx` | Peak RSS `VmHWM` (KiB) | End `VmRSS` (KiB) | Horizon Parity |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `False` | 1000 | 250,000 | 1000 | 170.18 | 250,000 | 250,000 | 0 | 0 | 513,776 | 513,776 | True |
| `True` | 1000 | 250,000 | 1000 | 91.07 | 2,000 | 1,001 | 248,999 | 248,999 | 9,632 | 9,632 | True |
| `False` | 1 | 50,000 | 1000 | 55.55 | 50,000 | 50,000 | 0 | 0 | 164,280 | 160,816 | True |
| `True` | 1 | 50,000 | 1000 | 44.56 | 1,001 | 1,001 | 48,999 | 48,999 | 65,344 | 61,344 | True |
