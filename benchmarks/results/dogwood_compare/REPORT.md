# Dogwood Local Engine Comparison Report

## Provenance & Engine Versions

| Field | Value |
|---|---|
| Timestamp (UTC) | `2026-12-05T22:46:38Z` |
| Repository Commit | `424b82d0dcd5a12f6d66a5b3fb81583f3ac1f722` (dirty: `True`) |
| `dogwood-language` | `1.2.1 (patched from dogwood/)` |
| `dogwood-local-engine` | `1.2.0` (`2401877526d64bab27969b9e574ccb61f9c8ef4a`) |
| Rust Toolchain | `rustc 1.100.1 (20ddd0171 2026-11-25)` |
| CPU | `AMD Ryzen 9 5950X 16-Core Processor` (32 logical cores) |
| Host RAM | `31.24 GiB` |
| PRNG Seed | `20261205` |
| Overall Verdict Parity | `True` |

- Invocation: `/home/heyang-li/research/Rv/crv-rust/target/release/crv-bench dogwood-compare --repo-root /home/heyang-li/research/Rv --out-dir /home/heyang-li/research/Rv/benchmarks/results/dogwood_compare --seed 20261205`

## Suite A: 3-Way Correctness & Differential Parity (`InMemory` vs `Local` vs `CRV-Dogwood`)

| Case ID | Partitioned | Steps | `InMemory == Local` | `InMemory == CRV` | Local Incremental Leaves | Passed |
|---|---|---:|---:|---:|---:|---|
| `P1.1-pinned` | `True` | 3 | 3/3 | 3/3 | 2 | `True` |
| `P1.2-unpinned-agg` | `False` | 5 | 5/5 | 5/5 | 1 | `True` |
| `P1.3-retail` | `False` | 4 | 4/4 | 4/4 | 2 | `True` |
| `P1.4-since-boundary` | `False` | 9 | 9/9 | 9/9 | 2 | `True` |

## Suite B1: Streaming Temporal Fragment Performance (`formerly` & `since`)

> Every `(workload, K, n)` row verifies `0 < true_count < decision_count` and bitwise verdict identity across all engines. `in_memory_engine` and `crv_dogwood_engine` are omitted at `n = 50,000` when `K < 256` due to $\Theta(n^2/K)$ scan complexity.

| Workload | `K` | `n` | Engine | Layer | Obs (ms) | Eval (ms) | Total Median (ms) | IQR (ms) | Throughput (ev/s) | p50 (us) | p99 (us) | max (us) | Parity |
|---|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `formerly_unpinned` | 1 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.400 | 1.486 | 1.830 | 0.008 | 546,312 | 1.88 | 2.90 | 20.30 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 0.622 | 0.914 | 1.642 | 0.103 | 609,119 | 1.49 | 2.68 | 7.07 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `local_engine` | `temporal_engine` | 0.550 | 0.717 | 1.270 | 0.002 | 787,094 | 1.29 | 1.60 | 6.64 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.049 | 0.000 | 0.049 | 0.000 | 20,226,537 | 0.07 | 0.08 | 0.11 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.022 | 0.000 | 0.022 | 0.001 | 46,339,203 | 0.04 | 0.06 | 0.08 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.042 | 0.000 | 0.042 | 0.000 | 23,685,457 | 0.07 | 0.07 | 0.10 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.542 | 0.000 | 0.542 | 0.008 | 1,845,737 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `in_memory_engine` | `temporal_engine` | 3.429 | 11.468 | 14.891 | 0.277 | 335,780 | 2.21 | 9.17 | 29.54 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 3.592 | 10.419 | 13.543 | 0.585 | 369,197 | 1.67 | 9.27 | 18.55 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `local_engine` | `temporal_engine` | 2.730 | 3.455 | 6.256 | 0.037 | 799,235 | 1.24 | 1.55 | 6.16 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.244 | 0.000 | 0.244 | 0.003 | 20,499,449 | 0.07 | 0.08 | 0.12 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.113 | 0.000 | 0.113 | 0.000 | 44,142,315 | 0.04 | 0.06 | 4.77 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.207 | 0.000 | 0.207 | 0.005 | 24,132,439 | 0.06 | 0.07 | 0.11 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 2.372 | 0.000 | 2.372 | 0.039 | 2,108,029 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `in_memory_engine` | `temporal_engine` | 9.854 | 34.399 | 44.623 | 1.094 | 224,098 | 2.63 | 14.00 | 68.91 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 9.420 | 35.214 | 45.459 | 0.692 | 219,978 | 1.83 | 16.54 | 36.17 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `local_engine` | `temporal_engine` | 5.900 | 7.072 | 13.248 | 0.859 | 754,819 | 1.31 | 1.79 | 6.74 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.517 | 0.000 | 0.517 | 0.013 | 19,325,950 | 0.07 | 0.08 | 4.80 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.228 | 0.000 | 0.228 | 0.003 | 43,815,449 | 0.04 | 0.06 | 0.09 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.409 | 0.000 | 0.409 | 0.004 | 24,445,156 | 0.06 | 0.07 | 0.12 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 4.743 | 0.000 | 4.743 | 0.039 | 2,108,304 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `local_engine` | `temporal_engine` | 47.542 | 35.362 | 83.175 | 0.092 | 601,140 | 1.67 | 2.37 | 7.42 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 2.438 | 0.000 | 2.438 | 0.023 | 20,509,665 | 0.07 | 0.08 | 6.72 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 1.115 | 0.000 | 1.115 | 0.004 | 44,853,629 | 0.04 | 0.06 | 4.86 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 2.047 | 0.000 | 2.047 | 0.038 | 24,420,084 | 0.06 | 0.07 | 4.84 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 25.268 | 0.000 | 25.268 | 0.428 | 1,978,775 | 0.00 | 0.00 | 0.00 | `True` |
| `since_unpinned` | 1 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.398 | 2.686 | 3.072 | 0.005 | 325,473 | 3.84 | 7.41 | 10.90 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 0.667 | 2.312 | 3.075 | 0.119 | 325,190 | 3.88 | 7.63 | 10.65 | `True` |
| `since_unpinned` | 1 | 1,000 | `local_engine` | `temporal_engine` | 0.600 | 7.716 | 8.224 | 0.019 | 121,592 | 8.53 | 23.51 | 27.07 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.048 | 0.000 | 0.048 | 0.000 | 21,048,200 | 0.05 | 0.08 | 0.09 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.018 | 0.000 | 0.018 | 0.000 | 56,882,821 | 0.03 | 0.05 | 0.06 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.038 | 0.000 | 0.038 | 0.000 | 26,497,085 | 0.05 | 0.07 | 4.68 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.542 | 0.000 | 0.542 | 0.007 | 1,844,447 | 0.00 | 0.00 | 0.00 | `True` |
| `since_unpinned` | 1 | 5,000 | `in_memory_engine` | `temporal_engine` | 4.061 | 20.291 | 24.657 | 0.304 | 202,780 | 5.04 | 16.74 | 20.35 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 3.681 | 20.207 | 24.443 | 0.312 | 204,560 | 4.94 | 14.41 | 22.06 | `True` |
| `since_unpinned` | 1 | 5,000 | `local_engine` | `temporal_engine` | 2.983 | 40.785 | 44.482 | 0.951 | 112,404 | 8.97 | 24.07 | 30.24 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.235 | 0.000 | 0.235 | 0.003 | 21,253,082 | 0.05 | 0.08 | 0.11 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.095 | 0.000 | 0.095 | 0.001 | 52,509,977 | 0.03 | 0.05 | 0.09 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.188 | 0.000 | 0.188 | 0.001 | 26,588,815 | 0.05 | 0.08 | 4.81 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 2.354 | 0.000 | 2.354 | 0.064 | 2,124,374 | 0.00 | 0.00 | 0.00 | `True` |
| `since_unpinned` | 1 | 10,000 | `in_memory_engine` | `temporal_engine` | 10.872 | 57.297 | 68.662 | 0.345 | 145,642 | 6.00 | 20.48 | 31.54 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 11.039 | 59.600 | 71.822 | 0.586 | 139,233 | 6.25 | 22.04 | 42.00 | `True` |
| `since_unpinned` | 1 | 10,000 | `local_engine` | `temporal_engine` | 6.418 | 85.554 | 92.138 | 0.771 | 108,533 | 9.56 | 27.30 | 46.09 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.484 | 0.000 | 0.484 | 0.115 | 20,653,519 | 0.05 | 0.08 | 0.11 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.191 | 0.000 | 0.191 | 0.001 | 52,427,388 | 0.03 | 0.05 | 4.58 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.378 | 0.000 | 0.378 | 0.003 | 26,487,260 | 0.05 | 0.07 | 0.11 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 4.739 | 0.000 | 4.739 | 0.057 | 2,110,217 | 0.00 | 0.00 | 0.00 | `True` |
| `since_unpinned` | 1 | 50,000 | `local_engine` | `temporal_engine` | 49.815 | 403.148 | 451.505 | 0.834 | 110,741 | 9.43 | 23.99 | 43.28 | `True` |
| `since_unpinned` | 1 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 2.694 | 0.000 | 2.694 | 0.095 | 18,557,255 | 0.05 | 0.08 | 4.81 | `True` |
| `since_unpinned` | 1 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.948 | 0.000 | 0.948 | 0.005 | 52,752,187 | 0.03 | 0.05 | 4.31 | `True` |
| `since_unpinned` | 1 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 1.889 | 0.000 | 1.889 | 0.033 | 26,471,470 | 0.05 | 0.07 | 4.79 | `True` |
| `since_unpinned` | 1 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 24.782 | 0.000 | 24.782 | 0.404 | 2,017,599 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.585 | 1.551 | 2.122 | 0.008 | 471,212 | 2.14 | 3.04 | 7.38 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 1.078 | 1.166 | 2.232 | 0.011 | 448,122 | 2.30 | 3.45 | 7.18 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `local_engine` | `temporal_engine` | 0.961 | 1.466 | 2.435 | 0.005 | 410,680 | 2.52 | 3.60 | 20.88 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.123 | 0.000 | 0.123 | 0.000 | 8,159,336 | 0.15 | 0.16 | 0.88 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.023 | 0.000 | 0.023 | 0.000 | 44,247,788 | 0.04 | 0.06 | 0.07 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.043 | 0.000 | 0.043 | 0.001 | 23,030,861 | 0.06 | 0.07 | 0.11 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.553 | 0.000 | 0.553 | 0.014 | 1,809,568 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `in_memory_engine` | `temporal_engine` | 4.882 | 12.111 | 16.848 | 0.139 | 296,768 | 2.72 | 8.26 | 30.78 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 5.678 | 11.434 | 17.306 | 0.511 | 288,910 | 2.40 | 9.48 | 17.92 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `local_engine` | `temporal_engine` | 4.697 | 7.042 | 11.850 | 0.099 | 421,945 | 2.29 | 3.52 | 21.22 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.610 | 0.000 | 0.610 | 0.004 | 8,198,361 | 0.15 | 0.17 | 4.81 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.116 | 0.000 | 0.116 | 0.000 | 42,937,252 | 0.04 | 0.06 | 0.10 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.214 | 0.000 | 0.214 | 0.002 | 23,361,320 | 0.06 | 0.07 | 0.56 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 2.428 | 0.000 | 2.428 | 0.038 | 2,059,440 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `in_memory_engine` | `temporal_engine` | 12.158 | 35.527 | 47.558 | 0.239 | 210,268 | 3.05 | 13.50 | 72.86 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 15.866 | 37.974 | 53.919 | 0.497 | 185,465 | 2.87 | 17.58 | 40.97 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `local_engine` | `temporal_engine` | 9.997 | 14.297 | 24.365 | 0.217 | 410,419 | 2.40 | 3.86 | 24.66 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 1.261 | 0.000 | 1.261 | 0.022 | 7,932,995 | 0.14 | 0.16 | 4.99 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.229 | 0.000 | 0.229 | 0.001 | 43,674,034 | 0.04 | 0.06 | 4.99 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.424 | 0.000 | 0.424 | 0.010 | 23,605,561 | 0.06 | 0.07 | 4.75 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 4.825 | 0.000 | 4.825 | 0.018 | 2,072,324 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `local_engine` | `temporal_engine` | 66.122 | 71.476 | 137.824 | 0.623 | 362,781 | 2.72 | 4.27 | 29.38 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 6.164 | 0.000 | 6.164 | 0.049 | 8,111,358 | 0.14 | 0.18 | 8.16 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 1.138 | 0.000 | 1.138 | 0.003 | 43,955,001 | 0.04 | 0.06 | 4.72 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 2.101 | 0.000 | 2.101 | 0.032 | 23,803,573 | 0.06 | 0.07 | 4.77 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 25.927 | 0.000 | 25.927 | 0.355 | 1,928,514 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.648 | 1.166 | 1.791 | 0.006 | 558,286 | 1.95 | 2.60 | 7.57 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 1.136 | 0.407 | 1.571 | 0.020 | 636,551 | 1.60 | 2.44 | 6.52 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `local_engine` | `temporal_engine` | 1.026 | 0.788 | 1.813 | 0.009 | 551,579 | 1.93 | 2.40 | 7.99 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.131 | 0.000 | 0.131 | 0.003 | 7,621,370 | 0.15 | 0.18 | 0.24 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.022 | 0.000 | 0.022 | 0.000 | 46,232,085 | 0.04 | 0.05 | 0.06 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.045 | 0.000 | 0.045 | 0.000 | 22,007,042 | 0.06 | 0.08 | 0.08 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.211 | 0.000 | 0.211 | 0.025 | 4,747,234 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `in_memory_engine` | `temporal_engine` | 4.661 | 6.235 | 11.012 | 0.382 | 454,031 | 2.22 | 3.20 | 10.32 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 6.841 | 2.438 | 9.478 | 1.131 | 527,558 | 1.84 | 2.68 | 8.28 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `local_engine` | `temporal_engine` | 4.971 | 3.862 | 8.845 | 0.051 | 565,313 | 1.72 | 2.06 | 12.51 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.641 | 0.000 | 0.641 | 0.010 | 7,803,368 | 0.15 | 0.17 | 4.89 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.104 | 0.000 | 0.104 | 0.002 | 48,095,884 | 0.04 | 0.05 | 0.09 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.219 | 0.000 | 0.219 | 0.001 | 22,848,891 | 0.06 | 0.08 | 0.12 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.630 | 0.000 | 0.630 | 0.040 | 7,936,143 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `in_memory_engine` | `temporal_engine` | 13.431 | 16.001 | 26.786 | 0.125 | 373,324 | 2.94 | 4.84 | 11.88 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 16.583 | 6.699 | 23.894 | 0.382 | 418,507 | 2.22 | 3.52 | 9.84 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `local_engine` | `temporal_engine` | 10.853 | 7.900 | 18.616 | 0.180 | 537,175 | 1.93 | 2.55 | 19.39 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 1.353 | 0.000 | 1.353 | 0.034 | 7,390,071 | 0.15 | 0.19 | 0.74 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.212 | 0.000 | 0.212 | 0.004 | 47,238,887 | 0.04 | 0.05 | 0.09 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.453 | 0.000 | 0.453 | 0.006 | 22,077,053 | 0.06 | 0.08 | 5.37 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 1.022 | 0.000 | 1.022 | 0.035 | 9,782,936 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `local_engine` | `temporal_engine` | 71.011 | 38.280 | 107.721 | 1.255 | 464,163 | 2.22 | 2.97 | 18.84 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 6.434 | 0.000 | 6.434 | 0.042 | 7,771,522 | 0.15 | 0.17 | 5.41 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 1.011 | 0.000 | 1.011 | 0.011 | 49,478,644 | 0.04 | 0.05 | 5.33 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 2.176 | 0.000 | 2.176 | 0.008 | 22,977,888 | 0.06 | 0.07 | 4.78 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 4.666 | 0.000 | 4.666 | 0.263 | 10,716,207 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.809 | 0.971 | 1.889 | 0.526 | 529,289 | 2.04 | 2.74 | 14.04 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 1.292 | 0.295 | 1.578 | 0.003 | 633,904 | 1.50 | 2.89 | 7.39 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `local_engine` | `temporal_engine` | 2.106 | 0.769 | 4.479 | 1.598 | 223,242 | 2.27 | 6.65 | 10.92 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.167 | 0.000 | 0.167 | 0.025 | 5,995,959 | 0.16 | 0.21 | 2.64 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.034 | 0.000 | 0.034 | 0.001 | 29,647,198 | 0.04 | 0.05 | 0.07 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.049 | 0.000 | 0.049 | 0.000 | 20,206,511 | 0.06 | 0.08 | 0.09 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.267 | 0.000 | 0.267 | 0.012 | 3,750,248 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `in_memory_engine` | `temporal_engine` | 4.996 | 4.779 | 9.862 | 0.146 | 506,978 | 2.20 | 3.04 | 7.29 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 6.557 | 1.530 | 8.069 | 0.276 | 619,688 | 1.58 | 2.24 | 6.93 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `local_engine` | `temporal_engine` | 19.218 | 6.132 | 25.765 | 1.029 | 194,063 | 4.26 | 14.49 | 28.45 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.754 | 0.000 | 0.754 | 0.006 | 6,633,341 | 0.16 | 0.20 | 4.85 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.130 | 0.000 | 0.130 | 0.000 | 38,455,622 | 0.04 | 0.06 | 0.09 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.238 | 0.000 | 0.238 | 0.005 | 21,050,948 | 0.07 | 0.08 | 0.10 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.873 | 0.000 | 0.873 | 0.130 | 5,726,340 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `in_memory_engine` | `temporal_engine` | 13.132 | 10.438 | 23.234 | 0.452 | 430,411 | 2.59 | 3.44 | 8.11 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 16.836 | 3.028 | 20.427 | 0.329 | 489,540 | 1.93 | 2.76 | 7.51 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `local_engine` | `temporal_engine` | 29.843 | 9.563 | 51.678 | 0.764 | 193,507 | 2.97 | 11.82 | 30.48 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 1.474 | 0.000 | 1.474 | 0.011 | 6,783,584 | 0.16 | 0.20 | 8.77 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.248 | 0.000 | 0.248 | 0.001 | 40,241,449 | 0.04 | 0.06 | 0.09 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.474 | 0.000 | 0.474 | 0.006 | 21,106,887 | 0.07 | 0.08 | 0.11 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 1.489 | 0.000 | 1.489 | 0.327 | 6,714,672 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `in_memory_engine` | `temporal_engine` | 103.837 | 64.937 | 218.881 | 0.454 | 228,435 | 3.11 | 7.44 | 5965.71 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_dogwood_engine` | `temporal_engine` | 92.016 | 17.408 | 109.389 | 0.710 | 457,082 | 2.13 | 3.10 | 22.66 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `local_engine` | `temporal_engine` | 127.567 | 36.005 | 269.863 | 55.774 | 185,279 | 2.78 | 7.69 | 17.81 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 8.827 | 0.000 | 8.827 | 0.171 | 5,664,342 | 0.16 | 0.25 | 6.16 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 1.189 | 0.000 | 1.189 | 0.004 | 42,045,886 | 0.04 | 0.06 | 4.85 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 2.345 | 0.000 | 2.345 | 0.012 | 21,317,916 | 0.07 | 0.08 | 4.77 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 6.002 | 0.000 | 6.002 | 0.175 | 8,331,006 | 0.00 | 0.00 | 0.00 | `True` |

### Suite B1 Speedup Summary

| Workload | `K` | `n` | `InMemory / Local` | `Local / CRV-SingleAnchor(Event)` | `Local / CRV-Parallel-16T` |
|---|---:|---:|---:|---:|---:|
| `formerly_pinned_K1` | 1 | 1,000 | 0.87x | 19.87x | 4.41x |
| `formerly_pinned_K1` | 1 | 5,000 | 1.42x | 19.43x | 4.88x |
| `formerly_pinned_K1` | 1 | 10,000 | 1.95x | 19.33x | 5.05x |
| `formerly_pinned_K1` | 1 | 50,000 | - | 22.36x | 5.32x |
| `formerly_pinned_K16` | 16 | 1,000 | 0.99x | 13.82x | 8.61x |
| `formerly_pinned_K16` | 16 | 5,000 | 1.25x | 13.80x | 14.04x |
| `formerly_pinned_K16` | 16 | 10,000 | 1.44x | 13.76x | 18.21x |
| `formerly_pinned_K16` | 16 | 50,000 | - | 16.74x | 23.09x |
| `formerly_pinned_K256` | 256 | 1,000 | 0.42x | 26.86x | 16.80x |
| `formerly_pinned_K256` | 256 | 5,000 | 0.38x | 34.18x | 29.51x |
| `formerly_pinned_K256` | 256 | 10,000 | 0.45x | 35.06x | 34.70x |
| `formerly_pinned_K256` | 256 | 50,000 | 0.81x | 30.57x | 44.96x |
| `formerly_unpinned` | 1 | 1,000 | 1.44x | 25.70x | 2.35x |
| `formerly_unpinned` | 1 | 5,000 | 2.38x | 25.65x | 2.64x |
| `formerly_unpinned` | 1 | 10,000 | 3.37x | 25.60x | 2.79x |
| `formerly_unpinned` | 1 | 50,000 | - | 34.12x | 3.29x |
| `since_unpinned` | 1 | 1,000 | 0.37x | 173.11x | 15.17x |
| `since_unpinned` | 1 | 5,000 | 0.55x | 189.08x | 18.90x |
| `since_unpinned` | 1 | 10,000 | 0.75x | 190.30x | 19.44x |
| `since_unpinned` | 1 | 50,000 | - | 167.57x | 18.22x |

## Suite B2: End-to-End `Authorizer::submit` Overhead (`n = 5,000`)

| Workload | `K` | `n` | Engine | Median (ms) | IQR (ms) | Throughput (ev/s) | p50 (us) | p99 (us) | max (us) | Parity |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---|
| `formerly_unpinned` | 1 | 5,000 | `in_memory_authorizer` | 195.750 | 0.770 | 25,543 | 38.96 | 50.82 | 81.48 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `local_authorizer` | 176.184 | 0.657 | 28,379 | 36.18 | 43.40 | 72.03 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_dogwood_authorizer` | 188.604 | 0.148 | 26,511 | 37.51 | 47.53 | 62.10 | `True` |
| `since_unpinned` | 1 | 5,000 | `in_memory_authorizer` | 192.868 | 0.813 | 25,924 | 41.64 | 56.36 | 862.61 | `True` |
| `since_unpinned` | 1 | 5,000 | `local_authorizer` | 199.696 | 0.435 | 25,038 | 43.27 | 58.38 | 75.37 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_dogwood_authorizer` | 188.642 | 0.354 | 26,505 | 41.20 | 53.36 | 73.78 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `in_memory_authorizer` | 184.865 | 3.948 | 27,047 | 38.81 | 47.54 | 111.71 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `local_authorizer` | 176.915 | 0.508 | 28,262 | 37.24 | 45.19 | 80.50 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_dogwood_authorizer` | 178.956 | 3.372 | 27,940 | 37.44 | 44.76 | 83.35 | `True` |

## Suite C: Correlated & Aggregate Dogwood Workloads (`K = 64` keys)

| Workload | `K` | `n` | Engine | Obs (ms) | Eval (ms) | Total Median (ms) | IQR (ms) | Throughput (ev/s) | p99 (us) | Memo Hits / Misses | Parity |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---|---|
| `formerly_ctx_correlated` | 64 | 1,000 | `in_memory_engine` | 0.480 | 5.037 | 5.604 | 0.053 | 178,444 | 13.05 | - | `True` |
| `formerly_ctx_correlated` | 64 | 1,000 | `local_engine` | 0.621 | 0.677 | 1.296 | 0.002 | 771,887 | 2.21 | 0 / 0 | `True` |
| `formerly_ctx_correlated` | 64 | 1,000 | `crv_dogwood_engine` | 0.842 | 4.529 | 5.292 | 0.029 | 188,961 | 11.04 | - | `True` |
| `formerly_ctx_correlated` | 64 | 5,000 | `in_memory_engine` | 4.882 | 34.770 | 39.378 | 0.258 | 126,973 | 20.44 | - | `True` |
| `formerly_ctx_correlated` | 64 | 5,000 | `local_engine` | 3.142 | 3.464 | 6.583 | 0.014 | 759,564 | 2.27 | 0 / 0 | `True` |
| `formerly_ctx_correlated` | 64 | 5,000 | `crv_dogwood_engine` | 4.779 | 30.153 | 35.132 | 0.528 | 142,321 | 17.01 | - | `True` |
| `formerly_ctx_correlated` | 64 | 10,000 | `in_memory_engine` | 11.782 | 84.751 | 96.781 | 0.372 | 103,326 | 27.02 | - | `True` |
| `formerly_ctx_correlated` | 64 | 10,000 | `local_engine` | 6.812 | 6.931 | 13.863 | 0.617 | 721,342 | 2.40 | 0 / 0 | `True` |
| `formerly_ctx_correlated` | 64 | 10,000 | `crv_dogwood_engine` | 12.652 | 73.402 | 85.833 | 0.405 | 116,505 | 22.66 | - | `True` |
| `formerly_ctx_correlated` | 64 | 50,000 | `local_engine` | 51.259 | 34.415 | 86.123 | 0.154 | 580,568 | 2.78 | 0 / 0 | `True` |
| `count_formerly_agg` | 64 | 1,000 | `in_memory_engine` | 0.614 | 9.879 | 10.460 | 0.112 | 95,599 | 51.52 | - | `True` |
| `count_formerly_agg` | 64 | 1,000 | `local_engine` | 0.813 | 5.966 | 6.756 | 0.021 | 148,009 | 40.59 | 0 / 285 | `True` |
| `count_formerly_agg` | 64 | 1,000 | `crv_dogwood_engine` | 0.905 | 57.296 | 58.072 | 0.111 | 17,220 | 529.94 | - | `True` |
| `count_formerly_agg` | 64 | 5,000 | `in_memory_engine` | 6.114 | 60.273 | 65.821 | 0.319 | 75,963 | 61.93 | - | `True` |
| `count_formerly_agg` | 64 | 5,000 | `local_engine` | 4.168 | 30.814 | 34.841 | 0.075 | 143,509 | 41.15 | 0 / 1418 | `True` |
| `count_formerly_agg` | 64 | 5,000 | `crv_dogwood_engine` | 4.893 | 295.281 | 300.317 | 1.686 | 16,649 | 519.36 | - | `True` |
| `sum_since_agg` | 64 | 1,000 | `in_memory_engine` | 0.487 | 6.202 | 6.776 | 0.033 | 147,578 | 19.37 | - | `True` |
| `sum_since_agg` | 64 | 1,000 | `local_engine` | 0.896 | 1.184 | 2.086 | 0.007 | 479,477 | 7.67 | 0 / 495 | `True` |
| `sum_since_agg` | 64 | 1,000 | `crv_dogwood_engine` | 0.991 | 5.547 | 6.523 | 0.047 | 153,305 | 16.44 | - | `True` |
| `sum_since_agg` | 64 | 5,000 | `in_memory_engine` | 4.732 | 38.377 | 43.447 | 0.101 | 115,084 | 22.75 | - | `True` |
| `sum_since_agg` | 64 | 5,000 | `local_engine` | 4.516 | 6.299 | 10.808 | 0.063 | 462,639 | 7.67 | 0 / 2510 | `True` |
| `sum_since_agg` | 64 | 5,000 | `crv_dogwood_engine` | 5.445 | 38.058 | 43.233 | 0.158 | 115,653 | 23.17 | - | `True` |

## Suite D: `DurableTemporalEngine` (`redb`) Durability Overhead (`formerly_unpinned`)

| Workload | `n` | Engine | Mode | Median (ms) | IQR (ms) | Throughput (ev/s) | p50 (us) | p99 (us) | max (us) | Parity |
|---|---:|---|---|---:|---:|---:|---:|---:|---:|---|
| `formerly_unpinned` | 200 | `durable_engine_every_event` | `EveryEvent(fsync)` | 174.965 | 2.794 | 1,143.1 | 797.37 | 2187.67 | 3045.89 | `True` |
| `formerly_unpinned` | 200 | `durable_engine_periodic_100` | `Periodic(100)` | 19.244 | 0.435 | 10,392.7 | 63.11 | 1432.21 | 1701.52 | `True` |
| `formerly_unpinned` | 200 | `local_authorizer_mem` | `InMemory` | 6.947 | 0.043 | 28,791.0 | 35.91 | 43.33 | 43.82 | `True` |
| `formerly_unpinned` | 200 | `in_memory_authorizer_mem` | `InMemory` | 7.296 | 0.015 | 27,410.6 | 37.30 | 45.55 | 47.42 | `True` |
| `formerly_unpinned` | 1,000 | `durable_engine_periodic_100` | `Periodic(100)` | 85.038 | 0.769 | 11,759.5 | 64.38 | 1495.98 | 2004.97 | `True` |
| `formerly_unpinned` | 1,000 | `local_authorizer_mem` | `InMemory` | 35.212 | 0.119 | 28,399.2 | 36.43 | 43.74 | 47.58 | `True` |
| `formerly_unpinned` | 1,000 | `in_memory_authorizer_mem` | `InMemory` | 36.756 | 0.093 | 27,206.2 | 37.72 | 44.70 | 46.89 | `True` |
| `formerly_unpinned` | 200 | `crv_single_anchor_on_events` | `InMemory(NoCedar)` | 0.010 | 0.000 | 20,080,321.3 | 0.07 | 0.07 | 0.07 | `True` |
| `formerly_unpinned` | 1,000 | `crv_single_anchor_on_events` | `InMemory(NoCedar)` | 0.049 | 0.000 | 20,312,817.4 | 0.07 | 0.08 | 0.11 | `True` |

## Suite E: Isolated Peak RSS (`VmHWM`) Comparison (`n = 20,000, W = 100s`, 128B Payload)

| Engine | `n` | `W` | Elapsed (ms) | Decisions (`true`/`total`) | `VmRSS` (KiB) | `VmHWM` (KiB) | Parity |
|---|---:|---:|---:|---:|---:|---:|---|
| `in-memory` | 20,000 | 100 | 154.27 | 13820/17844 | 96,216 | 100,544 | `True` |
| `local` | 20,000 | 100 | 44.62 | 13820/17844 | 14,332 | 14,332 | `True` |
| `crv-dogwood` | 20,000 | 100 | 124.46 | 13820/17844 | 41,804 | 44,104 | `True` |
| `crv-window-evict` | 20,000 | 100 | 16.49 | 13820/17844 | 13,640 | 13,640 | `True` |

## Architectural & Fairness Notes

- `crv_dogwood::DogwoodTemporalEngine` currently wraps `TemporalAdapter`'s verified reverse-scan reference semantics evaluator; its quadratic cost reflects the non-incremental semantics bridge prior to wiring `crv-parallel`.
- `crv_single_anchor_on_events`, `crv_since_queue_core`, `crv_single_anchor_core`, and `crv_parallel_since_16t` evaluate the exact shared bounded-window temporal fragment (`formerly` / `since`) without full Cedar request authorization or relational joins/aggregates.
- `LocalTemporalEngine` (`dogwood-local-engine v1.2.0`) compiles Dogwood leaves into incremental monitors with per-pin sharding, stale-shard sweeps, decision leaf slicing, and aggregate memoization, and can pair with `DurableTemporalEngine` (`redb`) for crash-consistent persistence.
