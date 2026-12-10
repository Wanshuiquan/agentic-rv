# Ryzen 9 5950X (1T & 16T) vs. Colab NVIDIA Tesla T4 GPU Comparison

## Hardware & Run Provenance
- **Colab CSR `Since`**: `Tesla T4, 580.82.07` on `Intel(R) Xeon(R) CPU @ 2.00GHz` (`timestamp=2026-12-10T08:44:29Z`, `commit=f73f73ce67fd897fee4fe167c7a2e434a2396e46`, source: `benchmarks/results/colab_gpu/claim3_pilot/claim3_partitioned_csr.csv`)
- **Local CPU CSR `Since`**: `AMD Ryzen 9 5950X 16-Core Processor` (`timestamp=2026-12-10T08:22:23Z`, `commit=f73f73ce67fd897fee4fe167c7a2e434a2396e46`, source: `benchmarks/results/pilot/claim3_partitioned_csr.csv`)
- **Colab Suite II Helly**: `Tesla T4` on `Intel(R) Xeon(R) CPU @ 2.00GHz` (threads=[2], source: `benchmarks/results/colab_gpu/suite2_gpu/suite2_gpu_vs_cpu.csv`)
- **Local CPU Suite II Helly**: `AMD Ryzen 9 5950X 16-Core Processor` (threads=[16], source: `benchmarks/results/local_ryzen16t/suite2_gpu_vs_cpu.csv`)

## 1. Partitioned CSR `Since` (`merged_csr_since_ryzen16t_vs_t4.csv`)

| `(N, K)` | Ryzen 16T Best (Meps) | T4 Total E2E (Meps) | T4 FFI E2E (Meps) | T4 Warm Stream (Meps) | T4 Kernel (Meps) | T4 Total vs 16T | T4 Kernel vs 16T |
|---|---:|---:|---:|---:|---:|---:|---:|
| `(50k,1)` | 13.72 | 7.36 | 42.58 | 110.30 | 342.65 | 0.54x | 24.97x |
| `(50k,16)` | 11.26 | 3.64 | 39.35 | 96.05 | 273.76 | 0.32x | 24.31x |
| `(50k,256)` | 8.28 | 2.43 | 40.23 | 99.88 | 277.61 | 0.29x | 33.53x |
| `(50k,1024)` | 5.79 | 1.28 | 29.96 | 97.65 | 284.50 | 0.22x | 49.17x |

## 2. Suite II Composite Helly (`merged_suite2_helly_ryzen16t_vs_t4.csv`)

| Workload | `(N, K, W)` | Ryzen 1T (Meps) | Ryzen 16T (Meps) | T4 Total E2E (Meps) | T4 FFI E2E (Meps) | T4 Warm E2E (H2D+Kern+D2H) (Meps) | T4 Kernel (Meps) | T4 Total vs 16T | T4 FFI vs 16T | T4 Warm vs 16T | T4 Kernel vs 16T |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Q-CALIB` | `(10k,16,16)` | 3.55 | 20.63 | 4.23 | 8.93 | 23.12 | 340.14 | 0.20x | 0.43x | 1.12x | 16.49x |
| `Q-CALIB` | `(10k,256,16)` | 3.49 | 28.79 | 4.13 | 8.46 | 22.89 | 346.02 | 0.14x | 0.29x | 0.80x | 12.02x |
| `Q-CALIB` | `(100k,256,32)` | 3.52 | 48.41 | 4.00 | 10.04 | 33.73 | 900.09 | 0.08x | 0.21x | 0.70x | 18.59x |
| `Q-CALIB` | `(100k,1k,32)` | 3.46 | 45.21 | 4.07 | 10.17 | 35.71 | 926.78 | 0.09x | 0.23x | 0.79x | 20.50x |
| `Q-CALIB` | `(500k,1k,64)` | 3.46 | 43.82 | 3.77 | 10.12 | 34.42 | 1075.27 | 0.09x | 0.23x | 0.79x | 24.54x |
| `Q-CALIB` | `(1M,4096,64)` | 3.45 | 43.53 | 3.41 | 7.95 | 33.53 | 1142.60 | 0.08x | 0.18x | 0.77x | 26.25x |
| `Q-CALIB` | `(1M,10k,64)` | 3.44 | 41.79 | 3.42 | 7.89 | 34.44 | 1222.34 | 0.08x | 0.19x | 0.82x | 29.25x |
| `Q-FX` | `(10k,16,16)` | 1.82 | 13.02 | 2.25 | 7.30 | 21.21 | 462.96 | 0.17x | 0.56x | 1.63x | 35.57x |
| `Q-FX` | `(10k,256,16)` | 1.83 | 19.52 | 2.79 | 7.86 | 20.96 | 408.16 | 0.14x | 0.40x | 1.07x | 20.91x |
| `Q-FX` | `(100k,256,32)` | 1.50 | 17.85 | 2.49 | 8.28 | 29.30 | 680.74 | 0.14x | 0.46x | 1.64x | 38.13x |
| `Q-FX` | `(100k,1k,32)` | 1.50 | 18.79 | 2.23 | 8.19 | 29.38 | 701.75 | 0.12x | 0.44x | 1.56x | 37.34x |
| `Q-FX` | `(500k,1k,64)` | 1.11 | 14.00 | 1.63 | 5.41 | 26.29 | 780.88 | 0.12x | 0.39x | 1.88x | 55.76x |
| `Q-FX` | `(1M,4096,64)` | 1.13 | 13.88 | 2.10 | 7.21 | 28.97 | 830.98 | 0.15x | 0.52x | 2.09x | 59.88x |
| `Q-FX` | `(1M,10k,64)` | 1.23 | 15.43 | 2.02 | 6.78 | 26.72 | 883.39 | 0.13x | 0.44x | 1.73x | 57.23x |
