# Benchmark Suite v0.1 Experimental Report (`pilot`)

## Provenance & Environment

| Field | Value |
|---|---|
| Timestamp (UTC) | `2026-12-05T18:35:37Z` |
| Git Commit | `424b82d0dcd5a12f6d66a5b3fb81583f3ac1f722` (dirty: `True`) |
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
| `P2.1a` | P2 | `(0, 0)` | 0.0002 | 2 | 3 | 0.0008 | 3/3 |
| `P2.1b` | P2 | `(0, 0)` | 0.0002 | 2 | 3 | 0.0005 | 3/3 |
| `P2.1c` | P2 | `(0, 0)` | 0.0002 | 2 | 3 | 0.0008 | 3/3 |
| `P2.2` | P2 | `(4, 0)` | 0.0003 | 1 | 5 | 0.0056 | 5/5 |
| `P2.3` | P2 | `(10, 0)` | 0.0003 | 2 | 8 | 0.0084 | 8/8 |
| `P3.1a` | P3 | `(5, 0)` | 0.0015 | 2 | 5 | 0.0055 | 5/5 |
| `P3.1b` | P3 | `(0, 0)` | 0.0004 | 1 | 1 | 0.0005 | 1/1 |
| `P3.2a` | P3 | `(5, 0)` | 0.0022 | 9 | 39 | 16.4327 | 39/39 |
| `P3.2b-unsat` | P3 | `(0, 0)` | 0.0006 | 1 | 1 | 0.0008 | 1/1 |
| `P3.2b-sat` | P3 | `(0, 0)` | 0.0006 | 1 | 1 | 0.0008 | 1/1 |
| `P3.2c` | P3 | `(0, 0)` | 0.0006 | 1 | 1 | 0.0008 | 1/1 |
| `P3.2d` | P3 | `(0, 0)` | 0.0003 | 1 | 1 | 0.0005 | 1/1 |
| `P3.2e` | P3 | `(5, 0)` | 0.0012 | 2 | 5 | 0.0045 | 5/5 |
| `P3.3a-disj` | P3 | `(0, 0)` | 0.0012 | 1 | 1 | 0.0069 | 1/1 |
| `P3.3a-root7` | P3 | `(0, 0)` | 0.0002 | 1 | 1 | 0.0003 | 1/1 |
| `P3.3b-sat` | P3 | `(0, 0)` | 0.0006 | 1 | 1 | 0.0115 | 1/1 |
| `P3.3b-unsat` | P3 | `(0, 0)` | 0.0006 | 1 | 1 | 0.0105 | 1/1 |
| `P3.3b-neg` | P3 | `(5, 0)` | 0.0008 | 2 | 5 | 0.0068 | 5/5 |
| `P3.3c-pos` | P3 | `(0, 0)` | 0.0002 | 2 | 2 | 0.0006 | 2/2 |
| `P3.3c-neg` | P3 | `(0, 0)` | 0.0003 | 1 | 1 | 0.0005 | 1/1 |
| `P3.3d` | P3 | `(0, 0)` | 0.0013 | 2 | 2 | 0.0010 | 2/2 |
| `P3.3e` | P3 | `(2, 0)` | 0.0016 | 2 | 4 | 0.0088 | 4/4 |

## Claim 2: Exact Real-Witness Soundness vs Independent Oracles

| Oracle Suite | Total Queries | Matched | False Pos | False Neg | Z3 Unknown | Z3 Timeout |
|---|---:|---:|---:|---:|---:|---:|
| Manifest Micro + Unseen Calibration (Z3 LRA) | 94 | 94 | 0 | 0 | 0 | 0 |
| 100 Randomized Core RQC Traces (Z3 LRA) | 366 | 366 | 0 | 0 | 0 | 0 |
| 120 Randomized Multi-Window Helly Queries (Z3 LRA) | 120 | 120 | 0 | 0 | 0 | 0 |
| **Combined Z3 LRA Total** | 580 | 580 | 0 | 0 | 0 | 0 |

- End-to-end CLI checks (`crv check-policy`, `eval-core`, `eval-temporal`, `eval-dogwood`): **81/81 passed**.
- Upstream `dogwood_language::InMemoryTemporalEngine` differential checks: **17/17 passed** (mismatches: **0**).

## Claim 3: Offline Parallel Throughput, Span & Bit-Width Fallback

- All Claim 3 parity checks passed: **True**.
> Note: No NVIDIA GPU is present on this host (`gpu_device = "none (CpuSimBackend)"`). `CpuSimBackend` measurements verify bitwise parity, CSR marshaling, and fallback overhead only; no GPU speedup is extrapolated.

### 3.1 Single-Trace Scaling (`n = 100,000`, `SmallI128`, `Since`)

| Threads | Skew | MergeRank Median (ms) | MergeRank M ev/s | BinarySearch Median (ms) | BinarySearch M ev/s | Parity |
|---:|---|---:|---:|---:|---:|---|
| 1 | `uniform` | 57.8131 | 1.73 | 96.6781 | 1.03 | True |
| 2 | `uniform` | 57.2061 | 1.75 | 51.5253 | 1.94 | True |
| 4 | `uniform` | 57.4860 | 1.74 | 25.8687 | 3.87 | True |
| 8 | `uniform` | 57.7027 | 1.73 | 13.2467 | 7.55 | True |
| 16 | `uniform` | 58.6211 | 1.71 | 7.7172 | 12.96 | True |
| 1 | `heavy_ties` | 53.2898 | 1.88 | 77.8182 | 1.29 | True |
| 2 | `heavy_ties` | 52.6955 | 1.90 | 41.5326 | 2.41 | True |
| 4 | `heavy_ties` | 52.6979 | 1.90 | 21.3538 | 4.68 | True |
| 8 | `heavy_ties` | 53.5004 | 1.87 | 10.4129 | 9.60 | True |
| 16 | `heavy_ties` | 54.3775 | 1.84 | 6.3341 | 15.79 | True |

### 3.2 Rational Bit-Width Fast Path vs Fallback (`n = 10,000`, `Since`)

| Bit-Width | Engine | Threads | Median (ms) | Marshal (ms) | Fallback | Reason | Parity |
|---|---|---:|---:|---:|---|---|---|
| `small_i128` | `cpu_merge_rank` | 1 | 5.4581 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cpu_binary_search` | 1 | 7.7235 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cpu_merge_rank` | 16 | 5.7627 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cpu_binary_search` | 16 | 0.7335 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cuda_sim_bsearch` | 1 | 0.5880 | 0.1791 | False | `none` | True |
| `small_i128` | `cuda_sim_merge` | 1 | 0.3758 | 0.1763 | False | `none` | True |
| `mixed_primes_lcm_overflow` | `cpu_merge_rank` | 1 | 0.6441 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cpu_binary_search` | 1 | 9.2805 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cpu_merge_rank` | 16 | 0.4160 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cpu_binary_search` | 16 | 0.8559 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cuda_sim_bsearch` | 1 | 1.0019 | 0.0853 | True | `CommonDenominatorOverflow` | True |
| `mixed_primes_lcm_overflow` | `cuda_sim_merge` | 1 | 0.9855 | 0.0879 | True | `CommonDenominatorOverflow` | True |
| `big_rational_exact` | `cpu_merge_rank` | 1 | 34.4912 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cpu_binary_search` | 1 | 1235.8412 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cpu_merge_rank` | 16 | 4.6811 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cpu_binary_search` | 16 | 98.8645 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cuda_sim_bsearch` | 1 | 14.5633 | 3.2477 | True | `NonSmallRational` | True |
| `big_rational_exact` | `cuda_sim_merge` | 1 | 14.6313 | 3.2713 | True | `NonSmallRational` | True |

### 3.3 Partitioned CSR & `CpuSimBackend` Breakdown (`uniform`)

| `n` | `K` | Backend | Target | Median (ms) | Marshal (ms) | Kernel Sim (ms) | M ev/s | Parity |
|---:|---:|---|---|---:|---:|---:|---:|---|
| 50,000 | 1 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 29.9198 | 0.0000 | 0.0000 | 1.67 | True |
| 50,000 | 1 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 4.8984 | 0.0000 | 0.0000 | 10.21 | True |
| 50,000 | 1 | `cuda_sim_bsearch` | `CpuSim` | 3.9646 | 1.6273 | 2.3372 | 12.61 | True |
| 50,000 | 1 | `cuda_sim_merge` | `CpuSim` | 2.6656 | 1.6132 | 1.0514 | 18.76 | True |
| 50,000 | 16 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 4.6492 | 0.0000 | 0.0000 | 10.75 | True |
| 50,000 | 16 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 4.9086 | 0.0000 | 0.0000 | 10.19 | True |
| 50,000 | 16 | `cuda_sim_bsearch` | `CpuSim` | 4.9222 | 3.0709 | 1.8489 | 10.16 | True |
| 50,000 | 16 | `cuda_sim_merge` | `CpuSim` | 4.0972 | 3.0565 | 1.0407 | 12.20 | True |
| 50,000 | 256 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 6.1629 | 0.0000 | 0.0000 | 8.11 | True |
| 50,000 | 256 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 6.5542 | 0.0000 | 0.0000 | 7.63 | True |
| 50,000 | 256 | `cuda_sim_bsearch` | `CpuSim` | 6.4382 | 5.1172 | 1.3195 | 7.77 | True |
| 50,000 | 256 | `cuda_sim_merge` | `CpuSim` | 6.1220 | 5.1093 | 1.0118 | 8.17 | True |
| 50,000 | 1024 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 8.0432 | 0.0000 | 0.0000 | 6.22 | True |
| 50,000 | 1024 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 8.8818 | 0.0000 | 0.0000 | 5.63 | True |
| 50,000 | 1024 | `cuda_sim_bsearch` | `CpuSim` | 7.9830 | 6.9498 | 1.0349 | 6.26 | True |
| 50,000 | 1024 | `cuda_sim_merge` | `CpuSim` | 7.8675 | 6.8636 | 1.0034 | 6.36 | True |

### 3.4 Multi-Window Helly Batch Parity (`W = 16`)

| `n` | `K` | Closed Singleton Rate | Exact Median (ms) | CpuSim Total (ms) | Marshal (ms) | Kernel Sim (ms) | Parity |
|---:|---:|---:|---:|---:|---:|---:|---|
| 1,000 | 1 | 0.5% | 0.8992 | 0.0749 | 0.0357 | 0.0392 | True |
| 1,000 | 16 | 2.3% | 0.8582 | 0.0757 | 0.0396 | 0.0371 | True |
| 1,000 | 256 | 18.9% | 0.1309 | 0.0527 | 0.0301 | 0.0226 | True |
| 10,000 | 1 | 0.1% | 9.1741 | 1.1312 | 0.4510 | 0.6785 | True |
| 10,000 | 16 | 0.4% | 9.3009 | 1.1460 | 0.4617 | 0.6827 | True |
| 10,000 | 256 | 3.6% | 7.4617 | 1.1693 | 0.5162 | 0.6485 | True |

## Claim 4: Online Latency Tails, Clone Separation & Watermark-Bounded Memory

- All Claim 4 parity checks passed: **True**.

### 4.1 Per-Step Latency Tails (`p50`, `p99`, `p99.9`, `max` in ns)

| Workload | Param | Monitor | Stream Median (ms) | p50 (ns) | p99 (ns) | p99.9 (ns) | max (ns) | Max Q Len | Parity |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| `steady_window` | `W=10` | `SinceQueue_0inI` | 0.629 | 50 | 160 | 200 | 3900 | 7 | True |
| `steady_window` | `W=10` | `SinceQueue_0notInI` | 0.632 | 50 | 110 | 150 | 210 | 7 | True |
| `steady_window` | `W=10` | `SingleAnchor` | 0.927 | 60 | 100 | 100 | 4490 | 1 | True |
| `steady_window` | `W=10` | `HellyDeque` | 2.298 | 130 | 220 | 260 | 4840 | 15 | True |
| `steady_window` | `W=100` | `SinceQueue_0inI` | 0.630 | 50 | 150 | 170 | 17480 | 12 | True |
| `steady_window` | `W=100` | `SinceQueue_0notInI` | 0.633 | 50 | 90 | 100 | 150 | 12 | True |
| `steady_window` | `W=100` | `SingleAnchor` | 0.941 | 60 | 100 | 100 | 16660 | 1 | True |
| `steady_window` | `W=100` | `HellyDeque` | 2.370 | 120 | 250 | 290 | 17580 | 35 | True |
| `steady_window` | `W=1000` | `SinceQueue_0inI` | 0.620 | 50 | 90 | 100 | 4650 | 12 | True |
| `steady_window` | `W=1000` | `SinceQueue_0notInI` | 0.623 | 50 | 90 | 100 | 250 | 12 | True |
| `steady_window` | `W=1000` | `SingleAnchor` | 0.926 | 60 | 100 | 110 | 4530 | 1 | True |
| `steady_window` | `W=1000` | `HellyDeque` | 2.336 | 120 | 250 | 300 | 4870 | 197 | True |
| `burst_jump_expiry` | `burst_q=100` | `SinceQueue_0notInI` | 1.753 | 80 | 2300 | 2820 | 5879 | 90 | True |
| `burst_jump_expiry` | `burst_q=100` | `SingleAnchor` | 1.023 | 70 | 80 | 100 | 4520 | 1 | True |
| `burst_jump_expiry` | `burst_q=100` | `HellyDeque` | 4.083 | 160 | 4724 | 6410 | 6600 | 312 | True |
| `burst_jump_expiry` | `burst_q=1000` | `SinceQueue_0notInI` | 2.054 | 90 | 130 | 664 | 35680 | 824 | True |
| `burst_jump_expiry` | `burst_q=1000` | `SingleAnchor` | 1.017 | 70 | 80 | 100 | 4560 | 1 | True |
| `burst_jump_expiry` | `burst_q=1000` | `HellyDeque` | 4.038 | 160 | 230 | 5344 | 62580 | 3059 | True |
| `burst_jump_expiry` | `burst_q=4000` | `SinceQueue_0notInI` | 2.089 | 100 | 150 | 180 | 135080 | 3213 | True |
| `burst_jump_expiry` | `burst_q=4000` | `SingleAnchor` | 1.015 | 70 | 80 | 100 | 120 | 1 | True |
| `burst_jump_expiry` | `burst_q=4000` | `HellyDeque` | 3.892 | 160 | 210 | 360 | 240320 | 12216 | True |

### 4.2 Zero-Expiry Growing-Window Clone Separation (`step_pure` vs `step_in_place`)

| Monitor | `n` | Elapsed Median (ms) | Final Active Items | Cumulative Cloned Items | Est. Cloned Bytes | Peak RSS `VmHWM` (KiB) |
|---|---:|---:|---:|---:|---:|---:|
| `since_pure` | 500 | 0.8175 | 500 | 124,750 | 7,984,000 | 4,632 |
| `since_pure` | 1,000 | 5.2421 | 1,000 | 499,500 | 31,968,000 | 4,616 |
| `since_pure` | 2,000 | 12.5781 | 2,000 | 1,999,000 | 127,936,000 | 4,800 |
| `since_pure` | 5,000 | 102.1442 | 5,000 | 12,497,500 | 799,840,000 | 5,740 |
| `since_in_place` | 500 | 0.0155 | 500 | 0 | 0 | 4,504 |
| `since_in_place` | 1,000 | 0.0310 | 1,000 | 0 | 0 | 4,612 |
| `since_in_place` | 2,000 | 0.0611 | 2,000 | 0 | 0 | 4,620 |
| `since_in_place` | 5,000 | 0.1560 | 5,000 | 0 | 0 | 5,056 |
| `since_in_place` | 20,000 | 0.6145 | 20,000 | 0 | 0 | 6,960 |
| `single_anchor` | 500 | 0.0251 | 1 | 0 | 0 | 4,388 |
| `single_anchor` | 1,000 | 0.0460 | 1 | 0 | 0 | 4,504 |
| `single_anchor` | 2,000 | 0.0948 | 1 | 0 | 0 | 4,372 |
| `single_anchor` | 5,000 | 0.2318 | 1 | 0 | 0 | 4,700 |
| `single_anchor` | 20,000 | 0.9754 | 1 | 0 | 0 | 5,640 |
| `helly_pure` | 200 | 1.2549 | 600 | 59,700 | 8,596,800 | 5,336 |
| `helly_pure` | 500 | 9.3745 | 1,500 | 374,250 | 53,892,000 | 5,928 |
| `helly_pure` | 1,000 | 35.5694 | 3,000 | 1,498,500 | 215,784,000 | 7,024 |
| `helly_pure` | 2,000 | 129.3470 | 6,000 | 5,997,000 | 863,568,000 | 10,392 |
| `helly_in_place` | 200 | 0.0390 | 600 | 0 | 0 | 4,784 |
| `helly_in_place` | 500 | 0.1243 | 1,500 | 0 | 0 | 5,008 |
| `helly_in_place` | 1,000 | 0.3480 | 3,000 | 0 | 0 | 5,472 |
| `helly_in_place` | 2,000 | 0.7156 | 6,000 | 0 | 0 | 6,248 |
| `helly_in_place` | 10,000 | 4.5315 | 30,000 | 0 | 0 | 15,916 |

### 4.3 `WindowBuffer::evict` Watermark-Bounded Memory (`[M-17]` Horizon Parity)

| Evict Enabled | Stride | `n` | Window | Elapsed (ms) | Max Active Len | Final Active Len | Evicted | Final `base_idx` | Peak RSS `VmHWM` (KiB) | End `VmRSS` (KiB) | Horizon Parity |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `False` | 1000 | 250,000 | 1000 | 170.97 | 250,000 | 250,000 | 0 | 0 | 513,480 | 513,480 | True |
| `True` | 1000 | 250,000 | 1000 | 96.14 | 2,000 | 1,001 | 248,999 | 248,999 | 9,232 | 9,232 | True |
| `False` | 1 | 50,000 | 1000 | 56.68 | 50,000 | 50,000 | 0 | 0 | 164,564 | 160,344 | True |
| `True` | 1 | 50,000 | 1000 | 47.36 | 1,001 | 1,001 | 48,999 | 48,999 | 65,028 | 61,008 | True |
