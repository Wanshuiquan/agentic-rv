# Pre-Opt (`paper_full`) vs. Post-Opt (`paper_full_v2`, `HEAD 0d730655`) Comparison

- **Hardware**: `AMD Ryzen 9 5950X 16-Core Processor` (16 physical cores / 32 logical threads), `31.24 GiB` RAM, `rustc 1.100.1`, `Z3 version 4.17.0 - 64 bit`.
- **Verification**: `parity_mismatch == 0` across all gates/CSVs, `71` datasets (`48.01 MiB`) verified, `crv-dogwood --features dogwood-upstream` `29/29`, `cargo verus verify` exit `0`.

---

## 1. RQ2: Online Window Scaling (`agentic-rv`)
| Workload | Window $W$ | Pre-Opt (`µs/ev`, `Meps`) | Post-Opt (`µs/ev`, `Meps`) | Ratio |
|---|---:|---:|---:|---:|
| `Q-FX` | 500 | `0.250` (`4.00`) | `0.247` (`4.05`) | `1.01x` |
| `Q-FX` | 50,000 | `0.269` (`3.71`) | `0.268` (`3.73`) | `1.00x` |
| `Q-CALIB` | 500 | `0.152` (`6.57`) | `0.143` (`6.99`) | `1.06x` |
| `Q-CALIB` | 50,000 | `0.130` (`7.67`) | `0.131` (`7.65`) | `1.00x` |
| `Q-CROSS` | 500 | `1.032` (`0.97`) | `1.004` (`1.00`) | `1.03x` |
| `Q-CROSS` | 50,000 | `0.978` (`1.02`) | `0.988` (`1.01`) | `0.99x` |
| `Q-SPLIT` | 500 | `2.331` (`0.43`) | `2.398` (`0.42`) | `0.97x` |
| `Q-SPLIT` | 50,000 | `2.301` (`0.43`) | `2.329` (`0.43`) | `0.99x` |

---

## 2. RQ3: Multi-Tenant CSR Throughput & Memory (`20` ev/tenant)
| Benchmark / Metric | Backend | Tenants $P$ | Pre-Opt | Post-Opt | Speedup / Delta |
|---|---|---:|---:|---:|---:|
| `multitenant_since` | `cpu-1t` | 1,000 | `10.07 Meps` | `10.08 Meps` | `1.00x` |
| `multitenant_since` | `cpu-rayon` | 1,000 | `5.15 Meps` | **`22.40 Meps`** | **`4.35x`** |
| `multitenant_since` | `cpu-rayon` | 50,000 | `5.55 Meps` | **`20.65 Meps`** | **`3.72x`** |
| `multitenant_since` | `cpu-rayon` | 100,000 | `5.69 Meps` | **`19.62 Meps`** | **`3.45x`** |
| `multitenant_since` | `cuda-sim` | 1,000 | `7.66 Meps` | **`14.06 Meps`** | **`1.84x`** |
| `multitenant_since` | `cuda-sim` | 50,000 | `4.96 Meps` | **`12.97 Meps`** | **`2.62x`** |
| `multitenant_since` | `cuda-sim` | 100,000 | `5.08 Meps` | **`11.89 Meps`** | **`2.34x`** |
| `q_calib_long_stream` (`10M`) | `cpu-1t` | 1 | `5.48 Meps` | `5.78 Meps` | `1.05x` |
| `agentic-rv-csr` HWM delta | `csr` | 10,000 | `8.86 MiB` (`928.6 B/t`) | **`5.71 MiB` (`599.2 B/t`)** | `-35.5%` |
| `agentic-rv-csr` HWM delta | `csr` | 100,000 | `71.64 MiB` (`751.2 B/t`) | **`55.72 MiB` (`584.3 B/t`)** | `-22.2%` |

---

## 3. Local 16-Core Matched Tables (`local_ryzen16t` vs. `local_ryzen16t_v2`)

### 3.1 Partitioned CSR `Since` (`local_cpu_csr.csv`)
| `(N, K)` | `CPU-1T SQ` (Meps) | `16T SQ` (Meps) | `16T MergeRank` (Meps) |
|---|---:|---:|---:|
| `(1,000,000, 1)` | `30.73 -> 31.86` (`1.04x`) | `30.26 -> 31.15` (`1.03x`) | `9.52 -> 11.48` (`1.21x`) |
| `(1,000,000, 16)` | `14.48 -> 13.47` (`0.93x`) | `156.19 -> 166.76` (`1.07x`) | `10.06 -> 8.02` (`0.80x`) |
| `(1,000,000, 256)` | `13.74 -> 12.66` (`0.92x`) | `147.93 -> 130.05` (`0.88x`) | `8.03 -> 11.97` (`1.49x`) |
| `(50,000, 500)` | `26.13 -> 26.13` (`1.00x`) | `174.16 -> 190.04` (`1.09x`) | `5.59 -> 4.64` (`0.83x`) |
| `(5,000,000, 50,000)` | `10.77 -> 10.99` (`1.02x`) | `101.06 -> 100.63` (`1.00x`) | `2.71 -> 6.85` (**`2.53x`**) |

### 3.2 Suite II (`suite2_gpu_vs_cpu.csv`, `1M` Scale)
| Workload | `(N, K, W)` | `CPU-Rayon 16T` (Meps) | `gpu_marshal_ms` (`CpuSimBackend`) |
|---|---|---:|---:|
| `Q-FX` | `(1,000,000, 4096, 64)` | `13.88 -> 14.26` | `126.46 -> 86.02 ms` (`-32.0%`) |
| `Q-FX` | `(1,000,000, 10000, 64)` | `15.43 -> 15.20` | `124.90 -> 88.59 ms` (`-29.1%`) |
| `Q-CALIB` | `(1,000,000, 4096, 64)` | `43.53 -> 44.20` | `53.88 -> 50.82 ms` (`-5.7%`) |
| `Q-CALIB` | `(1,000,000, 10000, 64)` | `41.79 -> 43.76` | `53.72 -> 50.63 ms` (`-5.8%`) |

---

## 4. RQ5: Suite III NRA Temporal (`W=50`) & Route-3 Batch (`B=50,000`)

### 4.1 Temporal NRA (`W=50, N=100`)
| Workload | Engine / Mode / Parallel | Pre-Opt (`ev/s`) | Post-Opt (`ev/s`) | Ratio |
|---|---|---:|---:|---:|
| `Q-ENERGY` | `agentic-rv` / `nra` / `serial_1t` | `367.1` | `365.7` | `1.00x` |
| `Q-ENERGY` | `agentic-rv` / `nra` / `rayon` | `3,667.6` | `3,553.3` | `0.97x` |
| `Q-ENERGY` | `agentic-rv` / `nra-collapse` / `rayon` | `140.3` | `138.0` | `0.98x` |
| `Q-ENERGY` | `Z3-NRA` / `smt_nra` / `serial_1t` | `82.2` | `83.2` | `1.01x` |
| `Q-CIRCLE` | `agentic-rv` / `nra` / `serial_1t` | `483.2` | `532.3` | `1.10x` |
| `Q-CIRCLE` | `agentic-rv` / `nra` / `rayon` | `5,023.2` | `5,476.1` | `1.09x` |
| `Q-CIRCLE` | `agentic-rv` / `nra-collapse` / `rayon` | `506.2` | `525.9` | `1.04x` |
| `Q-CIRCLE` | `Z3-NRA` / `smt_nra` / `serial_1t` | `309.5` | `308.3` | `1.00x` |
| `Q-AMM` | `agentic-rv` / `nra` / `serial_1t` | `306.0` | `300.1` | `0.98x` |
| `Q-AMM` | `agentic-rv` / `nra` / `rayon` | `3,353.2` | `2,853.9` | `0.85x` |
| `Q-AMM` | `Z3-NRA` / `smt_nra` / `serial_1t` | `39.1` | `39.2` | `1.00x` |

### 4.2 Route-3 `Q-BARRIER-BATCH` (`B=50,000`)
| Backend | Fallback Target | Pre-Opt (`qps`, `marshal_ms`) | Post-Opt (`qps`, `marshal_ms`) | Speedup |
|---|---:|---:|---:|---:|
| `sturm_serial_1t` | `0.00` | `78,745` (`0.00`) | **`1,096,804`** (`0.00`) | **`13.93x`** |
| `sturm_serial_1t` | `0.05` | `81,846` (`0.00`) | **`714,240`** (`0.00`) | **`8.73x`** |
| `sturm_serial_1t` | `0.20` | `84,413` (`0.00`) | **`349,727`** (`0.00`) | **`4.14x`** |
| `sturm_rayon` | `0.00` | `907,674` (`0.00`) | **`10,386,688`** (`0.00`) | **`11.44x`** |
| `sturm_rayon` | `0.05` | `1,034,636` (`0.00`) | **`7,811,094`** (`0.00`) | **`7.55x`** |
| `sturm_rayon` | `0.20` | `981,428` (`0.00`) | **`4,298,818`** (`0.00`) | **`4.38x`** |
| `filter_cpu_sim` | `0.00` | `274,732` (`54.45`) | **`358,618`** (**`11.87`**) | **`1.31x`** |
| `filter_cpu_sim` | `0.05` | `236,343` (`54.62`) | **`307,837`** (**`6.18`**) | **`1.30x`** |
| `filter_cpu_sim` | `0.20` | `157,226` (`52.62`) | **`197,065`** (**`6.33`**) | **`1.25x`** |
| `z3_qf_nra` | `0.00` | `871` | `870` | `1.00x` |

---

## 5. RQ6: 2-QE-Algorithm Comparison (`rayon_mt`, LRA/LIA `W=500`, NRA `W=10`)
| Theory | Workload | Paradigm | Pre-Opt (`ev/s`) | Post-Opt (`ev/s`) | Ratio |
|---|---|---|---:|---:|---:|
| `LRA` | `Q-FX` | `online_incremental` | `14,688,517.4` | `8,955,758.6` | `0.61x` |
| `LRA` | `Q-FX` | `window` | `14,461.0` | `14,288.6` | `0.99x` |
| `LRA` | `Q-FX` | `philly` | `950.8` | `944.5` | `0.99x` |
| `LRA` | `Q-CALIB` | `online_incremental` | `29,987,114.9` | `26,660,001.7` | `0.89x` |
| `LRA` | `Q-CALIB` | `window` | `27,776.7` | `27,069.3` | `0.97x` |
| `LRA` | `Q-CALIB` | `philly` | `4,514.8` | `4,533.3` | `1.00x` |
| `LRA` | `Q-CROSS` | `online_incremental` | `9,011,114.6` | `7,434,266.3` | `0.83x` |
| `LRA` | `Q-CROSS` | `window` | `8,989.6` | `8,953.3` | `1.00x` |
| `LRA` | `Q-CROSS` | `philly` | `1,790.4` | `1,764.8` | `0.99x` |
| `LIA` | `Q-SPLIT` | `online_incremental` | `3,587,256.9` | `3,589,623.1` | `1.00x` |
| `LIA` | `Q-SPLIT` | `window` | `17,384.4` | `16,950.2` | `0.98x` |
| `LIA` | `Q-SPLIT` | `philly` | `2,124.9` | `2,126.4` | `1.00x` |
| `NRA` | `Q-ENERGY` | `nra` | `12,687.6` | `16,696.1` | `1.32x` |
| `NRA` | `Q-ENERGY` | `nra_collapse` | `240.2` | `240.2` | `1.00x` |
| `NRA` | `Q-CIRCLE` | `nra` | `25,140.2` | `23,479.9` | `0.93x` |
| `NRA` | `Q-CIRCLE` | `nra_collapse` | `895.1` | `924.4` | `1.03x` |
| `NRA` | `Q-AMM` | `nra` | `13,031.2` | `13,287.6` | `1.02x` |
| `NRA` | `Q-COLLINEAR` | `nra` | `13,661.4` | `10,468.2` | `0.77x` |

---

## 6. Live Colab NVIDIA Tesla T4 GPU: Pre-Opt vs. Post-Opt (`paper_full_v2_colab_gpu/`)

- **Hardware & Toolchain**: `NVIDIA Tesla T4` (`sm_75`, CUDA `13.0`, Driver `580.82.07`), 2-vCPU `Intel(R) Xeon(R) CPU @ 2.00GHz`, `12 GiB` RAM, `rustc 1.100.1`, `CRV_REQUIRE_NVCC=1 CRV_REQUIRE_CUDA_HW=1`.
- **Live T4 Verification Gates (`0` failures, `0` mismatches)**:
  - `cargo test --release -p crv-cuda-ffi`: **10/10 passed** (`5/5` lib + `5/5` `cuda_ffi_parity`)
  - `cargo test --release -p crv-cuda`: **43/43 passed** (`28/28` lib + `6/6` `cuda_differential` + `9/9` `nra_filter_differential`)
  - `crv-smt-baseline nra-parity`: `temporal_cases=8, temporal_points=24, batch_cases=1, batch_formulas=12, parity_mismatch=0`
  - `crv-bench claim3 --profile pilot`: `184` rows (`88` single, `36` bitwidth, `48` partitioned CSR, `12` Helly batch), `all_parity_ok=true`

### 6.1 Suite II GPU Helly Segtree (`suite2_gpu_vs_cpu.csv`, `1M` Scale)
| Workload | `(N, K, W)` | Pre-Opt `gpu_ffi_e2e` | Post-Opt `gpu_ffi_e2e` | Gain |
|---|---|---:|---:|---:|
| `Q-FX` | `(1M, 4096, 64)` | `138.66 ms` (`7.21 Meps`) | **`31.81 ms` (`31.44 Meps`)** | **`4.36x`** |
| `Q-FX` | `(1M, 10000, 64)` | `147.48 ms` (`6.78 Meps`) | **`31.98 ms` (`31.27 Meps`)** | **`4.61x`** |
| `Q-CALIB` | `(1M, 4096, 64)` | `125.81 ms` (`7.95 Meps`) | **`24.35 ms` (`41.07 Meps`)** | **`5.17x`** |
| `Q-CALIB` | `(1M, 10000, 64)` | `126.79 ms` (`7.89 Meps`) | **`24.80 ms` (`40.31 Meps`)** | **`5.11x`** |

*(Note: `#160` also records Warm E2E on Post-Opt `Q-FX` at `11.11–11.52 ms` / `86.84–90.00 Meps` and `Q-CALIB` at `8.86–9.28 ms` / `107.78–112.92 Meps`; `claim3` Fused `MergePath` `(50k, 1024, uniform)` dispatch improved from `43.44 ms` to **`0.608 ms`**, **`71.4x`**.)*

### 6.2 RQ3 Multi-Tenant `cuda-hw` (`rq3_throughput.csv`, `20` ev/tenant)
| Tenants $P$ | Pre-Opt E2E (`Meps`, `kern Meps`) | Post-Opt E2E (`Meps`, `kern Meps`) | E2E Speedup |
|---:|---:|---:|---:|
| 1,000 | `6.23 ms` (`3.21`, `182.75`) | **`4.33 ms` (`4.62`, `207.92`)** | **`1.44x`** |
| 5,000 | `28.54 ms` (`3.50`, `417.50`) | **`15.83 ms` (`6.32`, `416.56`)** | **`1.80x`** |
| 10,000 | `64.68 ms` (`3.09`, `471.77`) | **`33.94 ms` (`5.89`, `494.34`)** | **`1.91x`** |
| 50,000 | `416.67 ms` (`2.40`, `577.09`) | **`224.33 ms` (`4.46`, `573.64`)** | **`1.86x`** |

### 6.3 RQ5 `filter_cuda_hw` (`rq5_nra_batch_filter.csv`, `B=50,000`) & RQ6 `gpu_batch`
| Benchmark | Config | Pre-Opt | Post-Opt | Speedup |
|---|---|---:|---:|---:|
| `filter_cuda_hw` | `B=50k, fb=0.00` | `238,317 qps` (`marshal=182.15 ms`) | **`446,675 qps` (`marshal=79.45 ms`)** | **`1.87x`** |
| `filter_cuda_hw` | `B=50k, fb=0.20` | `72,732 qps` (`fb=365.34 ms`) | **`110,508 qps` (`fb=46.04 ms`)** | **`1.52x`** (`fb` **`7.93x`**) |
| `rq6 Q-FX` | `window_helly_gpu, W=50` | `1,359,102 ev/s` | **`2,345,340 ev/s`** | **`1.73x`** |
| `rq6 Q-FX` | `window_helly_gpu, W=100` | `1,083,812 ev/s` | **`3,248,566 ev/s`** | **`3.00x`** |
| `rq6 Q-CALIB` | `window_helly_gpu, W=10` | `1,663,937 ev/s` | **`3,866,345 ev/s`** | **`2.32x`** |
| `rq6 Q-CALIB` | `window_helly_gpu, W=50` | `1,421,063 ev/s` | **`3,276,213 ev/s`** | **`2.31x`** |
| `rq6 Q-CALIB` | `window_helly_gpu, W=100` | `1,657,127 ev/s` | **`3,334,297 ev/s`** | **`2.01x`** |

