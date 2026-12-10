# Benchmark Suite v0.1 Experimental Report (`pilot`)

## Provenance & Environment

| Field | Value |
|---|---|
| Timestamp (UTC) | `2026-12-10T08:44:29Z` |
| Git Commit | `f73f73ce67fd897fee4fe167c7a2e434a2396e46` (dirty: `True`) |
| Source Tree SHA-256 | `d61eb04316f2c72a24519d89298b19f0564b122e8f6a12bd81bb743d0f1b1471` (`111` files) |
| Rust Toolchain | `rustc 1.100.1 (20ddd0171 2026-11-25)` |
| Verus Toolchain | `not-found` |
| Lean 4 Toolchain | `unknown` |
| Z3 SMT Oracle | `Z3 version 4.8.12 - 64 bit` |
| CPU | `Intel(R) Xeon(R) CPU @ 2.00GHz` (2 logical cores) |
| Host RAM | `12.67 GiB` |
| GPU / CUDA | `Tesla T4, 580.82.07` |
| PRNG Seed | `20261205` |

CLI invocations:
- `crv check-policy --policy <path> --json`
- `crv eval-core --policy <path> --trace <path> [--trace <path>...] --json`
- `crv eval-temporal --trace <path> --op <since|until> --interval <json> --mode <merge|bsearch|since-queue|single-anchor|cuda-sim-bsearch|cuda-sim-merge> --json`
- `crv eval-dogwood --policy <path> --trace <path> [--eval-mode <adapter|bool|rows>] [--partition] --json`
- `/content/work/crv-rust/target/release/crv-bench claim3 --repo-root /content/work --profile pilot --out-dir /content/results/claim3_pilot`

## Claim 3: Offline Parallel Throughput, Span & Bit-Width Fallback

- All Claim 3 parity checks passed: **True**.
> Note: Claim 3 observed hardware CUDA execution (`CudaHardware(Tesla T4)`, host `gpu_device = "Tesla T4, 580.82.07"`) with real `cudaEventElapsedTime` H2D/Kernel/D2H timings, while `CpuSimBackend` and CPU rows emit `NA` for GPU hardware phase timings.

### 3.1 Single-Trace Scaling (`n = 100,000`, `SmallI128`, `Since`)

| Threads | Skew | MergeRank Median (ms) | MergeRank M ev/s | BinarySearch Median (ms) | BinarySearch M ev/s | Parity |
|---:|---|---:|---:|---:|---:|---|
| 1 | `uniform` | 228.9223 | 0.44 | 126.3394 | 0.79 | True |
| 2 | `uniform` | 116.4083 | 0.86 | 120.6369 | 0.83 | True |
| 4 | `uniform` | 118.1819 | 0.85 | 119.5795 | 0.84 | True |
| 8 | `uniform` | 116.9504 | 0.86 | 121.2879 | 0.82 | True |
| 16 | `uniform` | 117.9812 | 0.85 | 121.6250 | 0.82 | True |
| 1 | `heavy_ties` | 105.7659 | 0.95 | 124.8587 | 0.80 | True |
| 2 | `heavy_ties` | 106.5589 | 0.94 | 122.0047 | 0.82 | True |
| 4 | `heavy_ties` | 107.3135 | 0.93 | 131.9442 | 0.76 | True |
| 8 | `heavy_ties` | 107.6077 | 0.93 | 122.5470 | 0.82 | True |
| 16 | `heavy_ties` | 108.1950 | 0.92 | 204.2771 | 0.49 | True |

### 3.2 Rational Bit-Width Fast Path vs Fallback (`n = 10,000`, `Since`)

| Bit-Width | Engine | Threads | Median (ms) | Marshal (ms) | Fallback | Reason | Parity |
|---|---|---:|---:|---:|---|---|---|
| `small_i128` | `cpu_merge_rank` | 1 | 10.0894 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cpu_binary_search` | 1 | 9.6394 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cpu_merge_rank` | 16 | 11.4457 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cpu_binary_search` | 16 | 9.8928 | 0.0000 | False | `n/a` | True |
| `small_i128` | `cuda_sim_bsearch` | 1 | 1.6096 | 0.5910 | False | `none` | True |
| `small_i128` | `cuda_sim_merge` | 1 | 1.1868 | 0.6244 | False | `none` | True |
| `mixed_primes_lcm_overflow` | `cpu_merge_rank` | 1 | 4.5572 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cpu_binary_search` | 1 | 9.6058 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cpu_merge_rank` | 16 | 4.1087 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cpu_binary_search` | 16 | 10.0281 | 0.0000 | False | `n/a` | True |
| `mixed_primes_lcm_overflow` | `cuda_sim_bsearch` | 1 | 3.8481 | 0.1760 | True | `CommonDenominatorOverflow` | True |
| `mixed_primes_lcm_overflow` | `cuda_sim_merge` | 1 | 3.8395 | 0.1728 | True | `CommonDenominatorOverflow` | True |
| `big_rational_exact` | `cpu_merge_rank` | 1 | 668.3224 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cpu_binary_search` | 1 | 2314.4568 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cpu_merge_rank` | 16 | 662.3751 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cpu_binary_search` | 16 | 2377.4193 | 0.0000 | False | `n/a` | True |
| `big_rational_exact` | `cuda_sim_bsearch` | 1 | 657.9668 | 3.0382 | True | `NonSmallRational` | True |
| `big_rational_exact` | `cuda_sim_merge` | 1 | 656.1677 | 3.1635 | True | `NonSmallRational` | True |

### 3.3 Partitioned CSR Breakdown (`uniform`)

| `n` | `K` | Backend | Target | Median (ms) | Marshal (ms) | Dispatch (ms) | Kernel GPU (ms) | M ev/s | Parity |
|---:|---:|---|---|---:|---:|---:|---:|---:|---|
| 50,000 | 1 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 60.4963 | 0.0000 | 0.0000 | NA | 0.83 | True |
| 50,000 | 1 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 59.1086 | 0.0000 | 0.0000 | NA | 0.85 | True |
| 50,000 | 1 | `cuda_sim_bsearch` | `CpuSim` | 11.6597 | 4.0365 | 5.9425 | NA | 4.29 | True |
| 50,000 | 1 | `cuda_sim_merge` | `CpuSim` | 8.3897 | 3.9887 | 2.7713 | NA | 5.96 | True |
| 50,000 | 1 | `cuda_hw_bsearch` | `CudaHardware(Tesla T4)` | 6.7904 | 4.1871 | 1.1744 | 0.1459 | 7.36 | True |
| 50,000 | 1 | `cuda_hw_merge` | `CudaHardware(Tesla T4)` | 7.3016 | 4.0567 | 1.6373 | 0.6115 | 6.85 | True |
| 50,000 | 16 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 57.9652 | 0.0000 | 0.0000 | NA | 0.86 | True |
| 50,000 | 16 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 46.0826 | 0.0000 | 0.0000 | NA | 1.09 | True |
| 50,000 | 16 | `cuda_sim_bsearch` | `CpuSim` | 17.1803 | 7.7794 | 5.0380 | NA | 2.91 | True |
| 50,000 | 16 | `cuda_sim_merge` | `CpuSim` | 14.9554 | 7.5646 | 2.7220 | NA | 3.34 | True |
| 50,000 | 16 | `cuda_hw_bsearch` | `CudaHardware(Tesla T4)` | 13.7272 | 7.7979 | 1.2708 | 0.1826 | 3.64 | True |
| 50,000 | 16 | `cuda_hw_merge` | `CudaHardware(Tesla T4)` | 24.7318 | 10.9420 | 6.5657 | 5.1451 | 2.02 | True |
| 50,000 | 256 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 59.1773 | 0.0000 | 0.0000 | NA | 0.84 | True |
| 50,000 | 256 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 35.1382 | 0.0000 | 0.0000 | NA | 1.42 | True |
| 50,000 | 256 | `cuda_sim_bsearch` | `CpuSim` | 23.1068 | 11.8333 | 3.7672 | NA | 2.16 | True |
| 50,000 | 256 | `cuda_sim_merge` | `CpuSim` | 21.7162 | 11.0671 | 2.7003 | NA | 2.30 | True |
| 50,000 | 256 | `cuda_hw_bsearch` | `CudaHardware(Tesla T4)` | 20.5925 | 11.2832 | 1.2427 | 0.1801 | 2.43 | True |
| 50,000 | 256 | `cuda_hw_merge` | `CudaHardware(Tesla T4)` | 48.5884 | 11.5646 | 28.9923 | 27.8442 | 1.03 | True |
| 50,000 | 1024 | `cpu_rayon16_merge` | `CPU-Rayon-16T` | 65.9610 | 0.0000 | 0.0000 | NA | 0.76 | True |
| 50,000 | 1024 | `cpu_rayon16_bsearch` | `CPU-Rayon-16T` | 37.8723 | 0.0000 | 0.0000 | NA | 1.32 | True |
| 50,000 | 1024 | `cuda_sim_bsearch` | `CpuSim` | 40.5783 | 19.6546 | 3.7631 | NA | 1.23 | True |
| 50,000 | 1024 | `cuda_sim_merge` | `CpuSim` | 41.6583 | 21.0887 | 4.5262 | NA | 1.20 | True |
| 50,000 | 1024 | `cuda_hw_bsearch` | `CudaHardware(Tesla T4)` | 39.0361 | 20.8889 | 1.6688 | 0.1757 | 1.28 | True |
| 50,000 | 1024 | `cuda_hw_merge` | `CudaHardware(Tesla T4)` | 71.8070 | 15.6552 | 43.4430 | 42.2708 | 0.70 | True |

### 3.4 Multi-Window Helly Batch Parity (`W = 16`)

| `n` | `K` | Closed Singleton Rate | Exact Median (ms) | GPU/Sim Total (ms) | Marshal (ms) | Dispatch (ms) | Kernel GPU (ms) | Parity |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1,000 | 1 | 0.5% | 1.5675 | 0.2921 | 0.1415 | 0.1495 | NA | True |
| 1,000 | 1 | 0.5% | 1.5675 | 0.5615 | 0.1479 | 0.3675 | 0.0124 | True |
| 1,000 | 16 | 2.3% | 1.5493 | 0.3026 | 0.1550 | 0.1442 | NA | True |
| 1,000 | 16 | 2.3% | 1.5493 | 0.5240 | 0.1588 | 0.3933 | 0.0124 | True |
| 1,000 | 256 | 18.9% | 0.2946 | 0.2264 | 0.1399 | 0.0851 | NA | True |
| 1,000 | 256 | 18.9% | 0.2946 | 0.4953 | 0.1480 | 0.3957 | 0.0093 | True |
| 10,000 | 1 | 0.1% | 16.8725 | 3.1448 | 1.5343 | 1.5276 | NA | True |
| 10,000 | 1 | 0.1% | 16.8725 | 2.9077 | 1.6420 | 1.2208 | 0.0207 | True |
| 10,000 | 16 | 0.4% | 16.7043 | 3.1374 | 1.5675 | 1.5695 | NA | True |
| 10,000 | 16 | 0.4% | 16.7043 | 2.9036 | 1.6737 | 1.2354 | 0.0199 | True |
| 10,000 | 256 | 3.6% | 13.5637 | 3.0776 | 1.5374 | 1.5093 | NA | True |
| 10,000 | 256 | 3.6% | 13.5637 | 2.9747 | 1.6541 | 1.2581 | 0.0187 | True |
