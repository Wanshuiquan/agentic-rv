# Table 2: RQ4 Arithmetic Bit-Width & Data Structure Ablation

## Arithmetic Bit-Width Ablation

| Variant | Workload | Events | Elapsed (ms) | ns/event | Overhead vs `i64` | Silent Misjudgments |
|---|---|---:|---:|---:|---:|---:|
| `i64_unsafe` | `mixed_primes_extreme` | 500,000 | 1.133 | 2.27 | 1.00x | 245458 |
| `i128_exact` | `mixed_primes_extreme` | 500,000 | 3.598 | 7.20 | 3.17x | 0 |
| `big_rational` | `mixed_primes_extreme` | 500,000 | 22.701 | 45.40 | 20.03x | 0 |

## Online Data Structure Ablation

| Variant | Window $W$ | Events | p50 (us) | p99 (us) | p99.9 (us) | max (us) | Throughput (ev/s) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `helly_deque` | 200 | 50,000 | 0.130 | 0.280 | 0.340 | 14.620 | 7,583,179 |
| `naive_window_rescan` | 200 | 50,000 | 2.920 | 3.430 | 7.030 | 53.770 | 340,432 |
| `since_queue_in_place` | 200 | 50,000 | 0.020 | 0.050 | 0.080 | 4.840 | 33,711,645 |
| `since_queue_clone_pure` | 200 | 50,000 | 0.060 | 0.100 | 0.130 | 4.600 | 14,226,471 |

