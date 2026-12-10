# Dogwood Local Engine Comparison Report

## Provenance & Engine Versions

| Field | Value |
|---|---|
| Timestamp (UTC) | `2026-12-10T08:23:14Z` |
| Repository Commit | `f73f73ce67fd897fee4fe167c7a2e434a2396e46` (dirty: `True`) |
| Source Tree SHA-256 | `d61eb04316f2c72a24519d89298b19f0564b122e8f6a12bd81bb743d0f1b1471` (`111` files) |
| `dogwood-language` | `1.2.1 (patched from dogwood/)` |
| `dogwood-local-engine` | `1.2.0` (`2401877526d64bab27969b9e574ccb61f9c8ef4a`) |
| Rust Toolchain | `rustc 1.100.1 (20ddd0171 2026-11-25)` |
| CPU | `AMD Ryzen 9 5950X 16-Core Processor` (32 logical cores) |
| Host RAM | `31.24 GiB` |
| PRNG Seed | `20261205` |
| Overall Verdict Parity | `True` |

- Invocation: `/home/heyang-li/research/Rv/crv-rust/target/release/crv-bench dogwood-compare --repo-root /home/heyang-li/research/Rv --out-dir benchmarks/results/dogwood_compare --seed 20261205`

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
| `formerly_unpinned` | 1 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.385 | 1.453 | 1.817 | 0.007 | 550,394 | 1.85 | 2.60 | 7.04 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 0.318 | 0.036 | 0.352 | 0.009 | 2,840,183 | 0.32 | 0.49 | 2.15 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `local_engine` | `temporal_engine` | 0.545 | 0.697 | 1.220 | 0.010 | 819,518 | 1.26 | 1.58 | 6.76 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.048 | 0.000 | 0.048 | 0.000 | 21,021,652 | 0.07 | 0.08 | 0.10 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.023 | 0.000 | 0.023 | 0.000 | 43,159,258 | 0.04 | 0.06 | 0.09 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.043 | 0.000 | 0.043 | 0.000 | 23,468,669 | 0.07 | 0.07 | 0.10 | `True` |
| `formerly_unpinned` | 1 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.342 | 0.000 | 0.342 | 0.017 | 2,924,575 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `in_memory_engine` | `temporal_engine` | 3.533 | 11.528 | 14.728 | 0.163 | 339,500 | 2.28 | 8.45 | 38.28 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 1.700 | 0.199 | 1.881 | 0.021 | 2,658,429 | 0.37 | 0.45 | 15.06 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `local_engine` | `temporal_engine` | 2.685 | 3.420 | 6.105 | 0.049 | 818,943 | 1.22 | 1.53 | 6.30 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.239 | 0.000 | 0.239 | 0.011 | 20,903,010 | 0.07 | 0.09 | 3.65 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.121 | 0.000 | 0.121 | 0.000 | 41,342,815 | 0.04 | 0.07 | 0.10 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.213 | 0.000 | 0.213 | 0.003 | 23,501,763 | 0.06 | 0.08 | 6.94 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.648 | 0.000 | 0.648 | 0.011 | 7,711,408 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `in_memory_engine` | `temporal_engine` | 9.539 | 34.334 | 44.580 | 1.376 | 224,316 | 2.61 | 13.78 | 96.80 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 3.427 | 0.401 | 5.429 | 0.850 | 1,841,848 | 0.37 | 0.45 | 29.54 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `local_engine` | `temporal_engine` | 6.014 | 6.666 | 12.820 | 0.127 | 780,048 | 1.29 | 1.85 | 6.30 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.463 | 0.000 | 0.463 | 0.009 | 21,610,875 | 0.07 | 0.08 | 0.12 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.235 | 0.000 | 0.235 | 0.002 | 42,475,470 | 0.04 | 0.06 | 0.10 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.428 | 0.000 | 0.428 | 0.007 | 23,346,485 | 0.06 | 0.07 | 4.76 | `True` |
| `formerly_unpinned` | 1 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.974 | 0.000 | 0.974 | 0.029 | 10,266,308 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `local_engine` | `temporal_engine` | 47.536 | 33.691 | 80.940 | 0.104 | 617,744 | 1.63 | 2.35 | 34.96 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 2.329 | 0.000 | 2.329 | 0.019 | 21,465,953 | 0.07 | 0.08 | 5.04 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 1.193 | 0.000 | 1.193 | 0.017 | 41,909,778 | 0.04 | 0.07 | 4.47 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 2.093 | 0.000 | 2.093 | 0.017 | 23,891,209 | 0.06 | 0.07 | 4.86 | `True` |
| `formerly_unpinned` | 1 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 2.874 | 0.000 | 2.874 | 0.082 | 17,398,572 | 0.00 | 0.00 | 0.00 | `True` |
| `since_unpinned` | 1 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.393 | 2.693 | 3.072 | 0.011 | 325,570 | 3.88 | 7.47 | 10.89 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 0.482 | 0.034 | 0.511 | 0.006 | 1,956,296 | 0.46 | 0.86 | 1.96 | `True` |
| `since_unpinned` | 1 | 1,000 | `local_engine` | `temporal_engine` | 0.573 | 7.435 | 7.984 | 0.026 | 125,258 | 8.07 | 22.65 | 27.08 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.046 | 0.000 | 0.046 | 0.001 | 21,649,708 | 0.06 | 0.08 | 0.11 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.019 | 0.000 | 0.019 | 0.000 | 53,163,211 | 0.03 | 0.05 | 0.06 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.039 | 0.000 | 0.039 | 0.000 | 25,853,154 | 0.05 | 0.07 | 0.11 | `True` |
| `since_unpinned` | 1 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.346 | 0.000 | 0.346 | 0.012 | 2,893,853 | 0.00 | 0.00 | 0.00 | `True` |
| `since_unpinned` | 1 | 5,000 | `in_memory_engine` | `temporal_engine` | 4.222 | 20.516 | 25.893 | 2.534 | 193,104 | 5.22 | 16.02 | 22.14 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 2.480 | 0.178 | 2.647 | 0.011 | 1,889,217 | 0.49 | 0.60 | 5.50 | `True` |
| `since_unpinned` | 1 | 5,000 | `local_engine` | `temporal_engine` | 2.875 | 38.875 | 41.802 | 0.014 | 119,611 | 8.59 | 22.80 | 47.72 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.229 | 0.000 | 0.229 | 0.001 | 21,849,327 | 0.06 | 0.08 | 0.11 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.100 | 0.000 | 0.100 | 0.000 | 50,190,725 | 0.03 | 0.05 | 0.08 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.199 | 0.000 | 0.199 | 0.005 | 25,109,225 | 0.05 | 0.07 | 0.12 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.641 | 0.000 | 0.641 | 0.012 | 7,802,260 | 0.00 | 0.00 | 0.00 | `True` |
| `since_unpinned` | 1 | 10,000 | `in_memory_engine` | `temporal_engine` | 9.936 | 57.969 | 68.037 | 0.343 | 146,979 | 6.04 | 20.62 | 42.13 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 4.963 | 0.347 | 6.774 | 0.967 | 1,476,229 | 0.48 | 0.62 | 7.41 | `True` |
| `since_unpinned` | 1 | 10,000 | `local_engine` | `temporal_engine` | 6.896 | 83.275 | 90.040 | 0.194 | 111,062 | 9.39 | 26.50 | 46.91 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.458 | 0.000 | 0.458 | 0.007 | 21,856,013 | 0.06 | 0.08 | 4.80 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.199 | 0.000 | 0.199 | 0.001 | 50,377,834 | 0.03 | 0.05 | 4.73 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.386 | 0.000 | 0.386 | 0.006 | 25,906,065 | 0.06 | 0.08 | 0.12 | `True` |
| `since_unpinned` | 1 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.900 | 0.000 | 0.900 | 0.015 | 11,107,779 | 0.00 | 0.00 | 0.00 | `True` |
| `since_unpinned` | 1 | 50,000 | `local_engine` | `temporal_engine` | 48.390 | 397.697 | 445.996 | 0.312 | 112,109 | 9.27 | 23.72 | 46.77 | `True` |
| `since_unpinned` | 1 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 2.620 | 0.000 | 2.620 | 0.134 | 19,087,401 | 0.05 | 0.08 | 4.72 | `True` |
| `since_unpinned` | 1 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 1.000 | 0.000 | 1.000 | 0.013 | 49,998,050 | 0.03 | 0.05 | 4.59 | `True` |
| `since_unpinned` | 1 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 1.937 | 0.000 | 1.937 | 0.011 | 25,818,178 | 0.06 | 0.08 | 4.74 | `True` |
| `since_unpinned` | 1 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 2.825 | 0.000 | 2.825 | 0.062 | 17,699,309 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.575 | 1.547 | 2.109 | 0.010 | 474,109 | 2.13 | 2.86 | 7.13 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 0.799 | 4.148 | 4.932 | 0.017 | 202,739 | 5.59 | 8.10 | 12.26 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `local_engine` | `temporal_engine` | 0.971 | 1.491 | 2.458 | 0.020 | 406,842 | 2.56 | 3.70 | 21.94 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.117 | 0.000 | 0.117 | 0.000 | 8,579,272 | 0.14 | 0.15 | 0.35 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.024 | 0.000 | 0.024 | 0.000 | 41,981,528 | 0.04 | 0.06 | 0.30 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.050 | 0.000 | 0.050 | 0.000 | 19,988,007 | 0.07 | 0.08 | 0.09 | `True` |
| `formerly_pinned_K1` | 1 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.382 | 0.000 | 0.382 | 0.019 | 2,620,888 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `in_memory_engine` | `temporal_engine` | 4.420 | 11.980 | 16.362 | 0.035 | 305,587 | 2.60 | 8.50 | 29.64 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 4.262 | 28.650 | 33.250 | 0.098 | 150,374 | 6.32 | 15.94 | 26.15 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `local_engine` | `temporal_engine` | 4.777 | 6.942 | 11.763 | 0.086 | 425,079 | 2.28 | 3.54 | 27.44 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.590 | 0.000 | 0.590 | 0.002 | 8,468,691 | 0.14 | 0.16 | 5.04 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.122 | 0.000 | 0.122 | 0.000 | 40,903,141 | 0.04 | 0.06 | 0.09 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.221 | 0.000 | 0.221 | 0.001 | 22,639,801 | 0.06 | 0.07 | 4.81 | `True` |
| `formerly_pinned_K1` | 1 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.807 | 0.000 | 0.807 | 0.018 | 6,194,482 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `in_memory_engine` | `temporal_engine` | 11.878 | 36.363 | 47.413 | 0.406 | 210,915 | 3.06 | 15.55 | 106.98 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 10.762 | 73.094 | 84.587 | 1.307 | 118,222 | 6.50 | 22.60 | 35.25 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `local_engine` | `temporal_engine` | 9.822 | 14.066 | 24.056 | 0.131 | 415,705 | 2.37 | 3.75 | 23.53 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 1.201 | 0.000 | 1.201 | 0.010 | 8,328,544 | 0.14 | 0.19 | 0.75 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.245 | 0.000 | 0.245 | 0.003 | 40,864,864 | 0.04 | 0.06 | 4.85 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.503 | 0.000 | 0.503 | 0.002 | 19,892,184 | 0.07 | 0.08 | 4.67 | `True` |
| `formerly_pinned_K1` | 1 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 1.171 | 0.000 | 1.171 | 0.037 | 8,541,606 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `local_engine` | `temporal_engine` | 66.306 | 69.522 | 136.576 | 0.541 | 366,096 | 2.67 | 4.22 | 29.52 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 6.000 | 0.000 | 6.000 | 0.041 | 8,333,086 | 0.13 | 0.20 | 5.30 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 1.209 | 0.000 | 1.209 | 0.007 | 41,349,311 | 0.04 | 0.07 | 4.82 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 2.493 | 0.000 | 2.493 | 0.003 | 20,053,101 | 0.07 | 0.08 | 4.74 | `True` |
| `formerly_pinned_K1` | 1 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 4.060 | 0.000 | 4.060 | 0.214 | 12,316,366 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.636 | 1.146 | 1.757 | 0.018 | 569,175 | 1.92 | 2.50 | 7.52 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 0.885 | 0.936 | 1.813 | 0.006 | 551,472 | 1.90 | 2.81 | 7.24 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `local_engine` | `temporal_engine` | 1.027 | 0.759 | 1.788 | 0.015 | 559,262 | 1.89 | 2.07 | 8.16 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.125 | 0.000 | 0.125 | 0.001 | 7,998,080 | 0.14 | 0.17 | 0.23 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.022 | 0.000 | 0.022 | 0.000 | 46,019,328 | 0.04 | 0.05 | 0.06 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.046 | 0.000 | 0.046 | 0.000 | 21,877,051 | 0.06 | 0.08 | 0.08 | `True` |
| `formerly_pinned_K16` | 16 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.422 | 0.000 | 0.422 | 0.030 | 2,369,893 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `in_memory_engine` | `temporal_engine` | 4.423 | 6.254 | 10.786 | 0.340 | 463,558 | 2.17 | 3.16 | 9.72 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 4.366 | 5.250 | 9.622 | 0.200 | 519,621 | 2.02 | 2.82 | 8.15 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `local_engine` | `temporal_engine` | 4.946 | 3.722 | 8.742 | 0.046 | 571,961 | 1.68 | 2.03 | 8.41 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.614 | 0.000 | 0.614 | 0.002 | 8,147,170 | 0.14 | 0.17 | 0.24 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.107 | 0.000 | 0.107 | 0.000 | 46,641,791 | 0.04 | 0.05 | 0.09 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.220 | 0.000 | 0.220 | 0.002 | 22,734,506 | 0.06 | 0.07 | 4.78 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 1.644 | 0.000 | 1.644 | 0.103 | 3,041,344 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `in_memory_engine` | `temporal_engine` | 11.975 | 14.456 | 26.070 | 0.144 | 383,583 | 2.65 | 4.04 | 11.26 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 9.867 | 11.907 | 23.149 | 0.948 | 431,990 | 2.22 | 3.28 | 10.21 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `local_engine` | `temporal_engine` | 10.315 | 7.490 | 18.123 | 0.231 | 551,778 | 1.87 | 2.41 | 9.99 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 1.231 | 0.000 | 1.231 | 0.005 | 8,123,609 | 0.14 | 0.17 | 5.16 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.212 | 0.000 | 0.212 | 0.000 | 47,076,546 | 0.04 | 0.05 | 4.78 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.443 | 0.000 | 0.443 | 0.005 | 22,589,681 | 0.06 | 0.07 | 0.10 | `True` |
| `formerly_pinned_K16` | 16 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 2.353 | 0.000 | 2.353 | 0.135 | 4,249,155 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `local_engine` | `temporal_engine` | 68.675 | 37.643 | 104.539 | 0.518 | 478,292 | 2.15 | 2.94 | 9.18 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 6.331 | 0.000 | 6.331 | 0.095 | 7,897,038 | 0.14 | 0.21 | 6.06 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 1.052 | 0.000 | 1.052 | 0.006 | 47,507,292 | 0.04 | 0.05 | 4.76 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 2.205 | 0.000 | 2.205 | 0.016 | 22,671,521 | 0.06 | 0.08 | 4.75 | `True` |
| `formerly_pinned_K16` | 16 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 4.842 | 0.000 | 4.842 | 0.311 | 10,325,546 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `in_memory_engine` | `temporal_engine` | 0.691 | 0.962 | 1.603 | 0.004 | 623,955 | 1.87 | 2.55 | 30.62 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_dogwood_engine` | `temporal_engine` | 1.058 | 0.584 | 1.633 | 0.005 | 612,250 | 1.68 | 2.94 | 8.96 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `local_engine` | `temporal_engine` | 3.486 | 1.057 | 4.657 | 0.050 | 214,739 | 2.90 | 14.23 | 16.82 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.163 | 0.000 | 0.163 | 0.001 | 6,125,237 | 0.15 | 0.22 | 2.60 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.035 | 0.000 | 0.035 | 0.001 | 28,368,794 | 0.04 | 0.05 | 0.06 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.050 | 0.000 | 0.050 | 0.000 | 19,992,003 | 0.06 | 0.08 | 0.09 | `True` |
| `formerly_pinned_K256` | 256 | 1,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 0.314 | 0.000 | 0.314 | 0.053 | 3,184,004 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `in_memory_engine` | `temporal_engine` | 5.440 | 4.771 | 10.082 | 0.049 | 495,932 | 2.28 | 3.19 | 7.34 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_dogwood_engine` | `temporal_engine` | 5.053 | 3.021 | 8.092 | 0.061 | 617,897 | 1.64 | 2.80 | 10.44 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `local_engine` | `temporal_engine` | 10.641 | 3.764 | 25.041 | 1.642 | 199,669 | 2.17 | 8.34 | 17.28 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 0.727 | 0.000 | 0.727 | 0.005 | 6,876,444 | 0.15 | 0.19 | 2.69 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.133 | 0.000 | 0.133 | 0.000 | 37,478,450 | 0.04 | 0.06 | 0.09 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.235 | 0.000 | 0.235 | 0.001 | 21,258,503 | 0.07 | 0.08 | 0.10 | `True` |
| `formerly_pinned_K256` | 256 | 5,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 1.140 | 0.000 | 1.140 | 0.185 | 4,384,965 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `in_memory_engine` | `temporal_engine` | 12.835 | 10.338 | 22.542 | 0.152 | 443,610 | 2.54 | 3.41 | 8.48 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_dogwood_engine` | `temporal_engine` | 11.225 | 6.113 | 17.831 | 1.155 | 560,833 | 1.83 | 2.96 | 10.42 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `local_engine` | `temporal_engine` | 39.614 | 11.816 | 51.079 | 16.179 | 195,777 | 4.29 | 13.25 | 25.35 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 1.426 | 0.000 | 1.426 | 0.005 | 7,012,874 | 0.15 | 0.19 | 4.89 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_since_queue_core` | `crv_parallel_core` | 0.253 | 0.000 | 0.253 | 0.002 | 39,524,129 | 0.04 | 0.06 | 4.65 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_single_anchor_core` | `crv_parallel_core` | 0.473 | 0.000 | 0.473 | 0.004 | 21,119,770 | 0.07 | 0.09 | 0.54 | `True` |
| `formerly_pinned_K256` | 256 | 10,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 2.203 | 0.000 | 2.203 | 0.245 | 4,539,246 | 0.00 | 0.00 | 0.00 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `in_memory_engine` | `temporal_engine` | 124.671 | 89.276 | 165.235 | 25.226 | 302,600 | 3.96 | 9.81 | 12271.03 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_dogwood_engine` | `temporal_engine` | 69.151 | 34.353 | 101.870 | 0.445 | 490,819 | 2.29 | 3.32 | 26.11 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `local_engine` | `temporal_engine` | 157.747 | 42.183 | 273.273 | 65.735 | 182,967 | 3.07 | 11.31 | 36.04 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_single_anchor_on_events` | `crv_parallel_events` | 9.651 | 0.000 | 9.651 | 0.447 | 5,180,602 | 0.15 | 0.47 | 6.28 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_since_queue_core` | `crv_parallel_core` | 1.187 | 0.000 | 1.187 | 0.001 | 42,137,199 | 0.04 | 0.06 | 0.16 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_single_anchor_core` | `crv_parallel_core` | 2.318 | 0.000 | 2.318 | 0.004 | 21,571,901 | 0.07 | 0.08 | 4.73 | `True` |
| `formerly_pinned_K256` | 256 | 50,000 | `crv_parallel_since_16t` | `crv_parallel_core` | 8.236 | 0.000 | 8.236 | 0.588 | 6,070,850 | 0.00 | 0.00 | 0.00 | `True` |

### Suite B1 Speedup Summary

| Workload | `K` | `n` | `InMemory / Local` | `Local / CRV-SingleAnchor(Event)` | `Local / CRV-Parallel-16T` |
|---|---:|---:|---:|---:|---:|
| `formerly_pinned_K1` | 1 | 1,000 | 0.86x | 21.09x | 6.44x |
| `formerly_pinned_K1` | 1 | 5,000 | 1.39x | 19.92x | 14.57x |
| `formerly_pinned_K1` | 1 | 10,000 | 1.97x | 20.03x | 20.55x |
| `formerly_pinned_K1` | 1 | 50,000 | - | 22.76x | 33.64x |
| `formerly_pinned_K16` | 16 | 1,000 | 0.98x | 14.30x | 4.24x |
| `formerly_pinned_K16` | 16 | 5,000 | 1.23x | 14.24x | 5.32x |
| `formerly_pinned_K16` | 16 | 10,000 | 1.44x | 14.72x | 7.70x |
| `formerly_pinned_K16` | 16 | 50,000 | - | 16.51x | 21.59x |
| `formerly_pinned_K256` | 256 | 1,000 | 0.34x | 28.52x | 14.83x |
| `formerly_pinned_K256` | 256 | 5,000 | 0.40x | 34.44x | 21.96x |
| `formerly_pinned_K256` | 256 | 10,000 | 0.44x | 35.82x | 23.19x |
| `formerly_pinned_K256` | 256 | 50,000 | 0.60x | 28.31x | 33.18x |
| `formerly_unpinned` | 1 | 1,000 | 1.49x | 25.65x | 3.57x |
| `formerly_unpinned` | 1 | 5,000 | 2.41x | 25.52x | 9.42x |
| `formerly_unpinned` | 1 | 10,000 | 3.48x | 27.70x | 13.16x |
| `formerly_unpinned` | 1 | 50,000 | - | 34.75x | 28.16x |
| `since_unpinned` | 1 | 1,000 | 0.38x | 172.84x | 23.10x |
| `since_unpinned` | 1 | 5,000 | 0.62x | 182.67x | 65.23x |
| `since_unpinned` | 1 | 10,000 | 0.76x | 196.79x | 100.01x |
| `since_unpinned` | 1 | 50,000 | - | 170.26x | 157.88x |

## Suite B2: End-to-End `Authorizer::submit` Overhead (`n = 5,000`)

| Workload | `K` | `n` | Engine | Median (ms) | IQR (ms) | Throughput (ev/s) | p50 (us) | p99 (us) | max (us) | Parity |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---|
| `formerly_unpinned` | 1 | 5,000 | `in_memory_authorizer` | 192.040 | 1.353 | 26,036 | 38.12 | 48.78 | 72.89 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `local_authorizer` | 174.075 | 0.698 | 28,723 | 35.94 | 43.20 | 65.52 | `True` |
| `formerly_unpinned` | 1 | 5,000 | `crv_dogwood_authorizer` | 168.566 | 0.263 | 29,662 | 34.44 | 41.84 | 55.31 | `True` |
| `since_unpinned` | 1 | 5,000 | `in_memory_authorizer` | 189.875 | 0.954 | 26,333 | 41.04 | 54.59 | 69.14 | `True` |
| `since_unpinned` | 1 | 5,000 | `local_authorizer` | 198.471 | 1.573 | 25,193 | 42.69 | 57.46 | 64.83 | `True` |
| `since_unpinned` | 1 | 5,000 | `crv_dogwood_authorizer` | 158.957 | 0.250 | 31,455 | 34.52 | 41.61 | 57.90 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `in_memory_authorizer` | 180.391 | 0.168 | 27,718 | 37.84 | 45.52 | 57.49 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `local_authorizer` | 175.679 | 0.311 | 28,461 | 37.04 | 44.66 | 59.67 | `True` |
| `formerly_pinned_K16` | 16 | 5,000 | `crv_dogwood_authorizer` | 178.698 | 0.292 | 27,980 | 37.58 | 45.31 | 69.38 | `True` |

## Suite C: Correlated & Aggregate Dogwood Workloads (`K = 64` keys)

| Workload | `K` | `n` | Engine | Obs (ms) | Eval (ms) | Total Median (ms) | IQR (ms) | Throughput (ev/s) | p99 (us) | Memo Hits / Misses | Parity |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---|---|
| `formerly_ctx_correlated` | 64 | 1,000 | `in_memory_engine` | 0.483 | 4.995 | 5.543 | 0.078 | 180,404 | 12.83 | - | `True` |
| `formerly_ctx_correlated` | 64 | 1,000 | `local_engine` | 0.634 | 0.687 | 1.322 | 0.012 | 756,459 | 2.29 | 0 / 0 | `True` |
| `formerly_ctx_correlated` | 64 | 1,000 | `crv_dogwood_engine` | 0.397 | 9.210 | 9.615 | 0.063 | 103,999 | 21.95 | - | `True` |
| `formerly_ctx_correlated` | 64 | 5,000 | `in_memory_engine` | 4.702 | 34.414 | 38.119 | 0.138 | 131,168 | 21.93 | - | `True` |
| `formerly_ctx_correlated` | 64 | 5,000 | `local_engine` | 3.122 | 3.425 | 6.523 | 0.040 | 766,552 | 2.31 | 0 / 0 | `True` |
| `formerly_ctx_correlated` | 64 | 5,000 | `crv_dogwood_engine` | 2.146 | 57.336 | 59.989 | 0.629 | 83,348 | 27.54 | - | `True` |
| `formerly_ctx_correlated` | 64 | 10,000 | `in_memory_engine` | 11.282 | 84.811 | 95.239 | 0.218 | 104,999 | 27.82 | - | `True` |
| `formerly_ctx_correlated` | 64 | 10,000 | `local_engine` | 6.776 | 6.929 | 14.024 | 0.935 | 713,080 | 2.40 | 0 / 0 | `True` |
| `formerly_ctx_correlated` | 64 | 10,000 | `crv_dogwood_engine` | 6.597 | 133.661 | 140.921 | 0.334 | 70,962 | 34.61 | - | `True` |
| `formerly_ctx_correlated` | 64 | 50,000 | `local_engine` | 51.575 | 34.311 | 86.342 | 0.230 | 579,089 | 2.85 | 0 / 0 | `True` |
| `count_formerly_agg` | 64 | 1,000 | `in_memory_engine` | 0.616 | 10.111 | 10.782 | 0.229 | 92,751 | 50.86 | - | `True` |
| `count_formerly_agg` | 64 | 1,000 | `local_engine` | 0.817 | 6.139 | 6.977 | 0.052 | 143,324 | 41.97 | 0 / 285 | `True` |
| `count_formerly_agg` | 64 | 1,000 | `crv_dogwood_engine` | 0.418 | 76.414 | 76.598 | 0.181 | 13,055 | 676.08 | - | `True` |
| `count_formerly_agg` | 64 | 5,000 | `in_memory_engine` | 5.757 | 61.891 | 66.648 | 0.237 | 75,021 | 63.82 | - | `True` |
| `count_formerly_agg` | 64 | 5,000 | `local_engine` | 4.140 | 31.756 | 35.851 | 0.132 | 139,467 | 42.51 | 0 / 1418 | `True` |
| `count_formerly_agg` | 64 | 5,000 | `crv_dogwood_engine` | 2.639 | 410.097 | 411.868 | 1.544 | 12,140 | 697.16 | - | `True` |
| `sum_since_agg` | 64 | 1,000 | `in_memory_engine` | 0.476 | 6.097 | 6.699 | 0.128 | 149,276 | 19.84 | - | `True` |
| `sum_since_agg` | 64 | 1,000 | `local_engine` | 0.882 | 1.161 | 2.047 | 0.003 | 488,477 | 7.66 | 0 / 495 | `True` |
| `sum_since_agg` | 64 | 1,000 | `crv_dogwood_engine` | 0.495 | 12.265 | 12.894 | 0.107 | 77,553 | 36.05 | - | `True` |
| `sum_since_agg` | 64 | 5,000 | `in_memory_engine` | 4.427 | 38.119 | 42.735 | 0.140 | 116,999 | 22.92 | - | `True` |
| `sum_since_agg` | 64 | 5,000 | `local_engine` | 4.493 | 6.312 | 10.711 | 0.009 | 466,827 | 7.68 | 0 / 2510 | `True` |
| `sum_since_agg` | 64 | 5,000 | `crv_dogwood_engine` | 2.689 | 82.199 | 84.577 | 0.191 | 59,118 | 43.85 | - | `True` |

## Suite D: `DurableTemporalEngine` (`redb`) Durability Overhead (`formerly_unpinned`)

| Workload | `n` | Engine | Mode | Median (ms) | IQR (ms) | Throughput (ev/s) | p50 (us) | p99 (us) | max (us) | Parity |
|---|---:|---|---|---:|---:|---:|---:|---:|---:|---|
| `formerly_unpinned` | 200 | `durable_engine_every_event` | `EveryEvent(fsync)` | 176.002 | 5.511 | 1,136.4 | 797.05 | 3328.78 | 5543.48 | `True` |
| `formerly_unpinned` | 200 | `durable_engine_periodic_100` | `Periodic(100)` | 18.749 | 0.460 | 10,667.2 | 62.27 | 1483.18 | 1727.81 | `True` |
| `formerly_unpinned` | 200 | `local_authorizer_mem` | `InMemory` | 6.884 | 0.038 | 29,050.8 | 35.48 | 42.54 | 43.30 | `True` |
| `formerly_unpinned` | 200 | `in_memory_authorizer_mem` | `InMemory` | 7.205 | 0.012 | 27,758.7 | 37.02 | 44.35 | 44.70 | `True` |
| `formerly_unpinned` | 1,000 | `durable_engine_periodic_100` | `Periodic(100)` | 84.016 | 1.773 | 11,902.5 | 62.33 | 1530.41 | 1677.74 | `True` |
| `formerly_unpinned` | 1,000 | `local_authorizer_mem` | `InMemory` | 34.741 | 0.123 | 28,784.2 | 35.81 | 43.24 | 56.98 | `True` |
| `formerly_unpinned` | 1,000 | `in_memory_authorizer_mem` | `InMemory` | 36.256 | 0.061 | 27,581.4 | 37.10 | 44.36 | 54.22 | `True` |
| `formerly_unpinned` | 200 | `crv_single_anchor_on_events` | `InMemory(NoCedar)` | 0.010 | 0.000 | 20,876,826.7 | 0.06 | 0.07 | 0.08 | `True` |
| `formerly_unpinned` | 1,000 | `crv_single_anchor_on_events` | `InMemory(NoCedar)` | 0.047 | 0.000 | 21,450,021.5 | 0.06 | 0.07 | 0.09 | `True` |

## Suite E: Isolated Peak RSS (`VmHWM`) Comparison (`n = 20,000, W = 100s`, 128B Payload)

| Engine | `n` | `W` | Elapsed (ms) | Decisions (`true`/`total`) | `VmRSS` (KiB) | `VmHWM` (KiB) | Parity |
|---|---:|---:|---:|---:|---:|---:|---|
| `in-memory` | 20,000 | 100 | 145.66 | 13820/17844 | 95,768 | 100,104 | `True` |
| `local` | 20,000 | 100 | 44.29 | 13820/17844 | 13,836 | 13,836 | `True` |
| `crv-dogwood` | 20,000 | 100 | 26.33 | 13820/17844 | 19,140 | 21,732 | `True` |
| `crv-window-evict` | 20,000 | 100 | 16.07 | 13820/17844 | 13,928 | 13,928 | `True` |

## Architectural & Fairness Notes

- `crv_dogwood::DogwoodTemporalEngine` currently wraps `TemporalAdapter`'s verified reverse-scan reference semantics evaluator; its quadratic cost reflects the non-incremental semantics bridge prior to wiring `crv-parallel`.
- `crv_single_anchor_on_events`, `crv_since_queue_core`, `crv_single_anchor_core`, and `crv_parallel_since_16t` evaluate the exact shared bounded-window temporal fragment (`formerly` / `since`) without full Cedar request authorization or relational joins/aggregates.
- `LocalTemporalEngine` (`dogwood-local-engine v1.2.0`) compiles Dogwood leaves into incremental monitors with per-pin sharding, stale-shard sweeps, decision leaf slicing, and aggregate memoization, and can pair with `DurableTemporalEngine` (`redb`) for crash-consistent persistence.
