# Table 2: RQ4 Arithmetic Bit-Width & Data Structure Ablation

## Arithmetic Bit-Width Ablation

| Variant | Workload | Events | Elapsed (ms) | ns/event | Overhead vs `i64` | Silent Misjudgments |
|---|---|---:|---:|---:|---:|---:|
| `i64_unsafe` | `mixed_primes_extreme` | 50,000 | 0.135 | 2.71 | 1.00x | 24536 |
| `i128_exact` | `mixed_primes_extreme` | 50,000 | 0.405 | 8.10 | 3.00x | 0 |
| `big_rational` | `mixed_primes_extreme` | 50,000 | 2.256 | 45.13 | 16.68x | 0 |

## Online Data Structure Ablation

| Variant | Window $W$ | Events | p50 (us) | p99 (us) | p99.9 (us) | max (us) | Throughput (ev/s) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `helly_deque` | 200 | 50,000 | 0.130 | 0.280 | 0.330 | 12.450 | 7,518,326 |
| `naive_window_rescan` | 200 | 50,000 | 3.020 | 3.530 | 7.150 | 34.280 | 329,255 |
| `since_queue_in_place` | 200 | 50,000 | 0.030 | 0.060 | 0.090 | 13.420 | 31,734,970 |
| `since_queue_clone_pure` | 200 | 50,000 | 0.060 | 0.100 | 0.140 | 5.360 | 13,700,477 |

