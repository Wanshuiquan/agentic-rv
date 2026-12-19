# Table 2: RQ4 Arithmetic Bit-Width & Data Structure Ablation

## Arithmetic Bit-Width Ablation

| Variant | Workload | Events | Elapsed (ms) | ns/event | Overhead vs `i64` | Silent Misjudgments |
|---|---|---:|---:|---:|---:|---:|
| `i64_unsafe` | `mixed_primes_extreme` | 500,000 | 1.218 | 2.44 | 1.00x | 245458 |
| `i128_exact` | `mixed_primes_extreme` | 500,000 | 3.516 | 7.03 | 2.89x | 0 |
| `big_rational` | `mixed_primes_extreme` | 500,000 | 24.340 | 48.68 | 19.99x | 0 |

## Online Data Structure Ablation

| Variant | Window $W$ | Events | p50 (us) | p99 (us) | p99.9 (us) | max (us) | Throughput (ev/s) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `helly_deque` | 200 | 50,000 | 0.130 | 0.280 | 0.340 | 12.570 | 7,513,767 |
| `naive_window_rescan` | 200 | 50,000 | 2.890 | 3.420 | 7.020 | 26.030 | 344,618 |
| `since_queue_in_place` | 200 | 50,000 | 0.020 | 0.050 | 0.070 | 4.680 | 34,182,916 |
| `since_queue_clone_pure` | 200 | 50,000 | 0.060 | 0.090 | 0.120 | 4.460 | 14,892,858 |

