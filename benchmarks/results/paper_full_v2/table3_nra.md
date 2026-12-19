# Table 3: Suite III NRA Temporal & Route-3 Batch Filter Summary

## Temporal NRA (`rq5_nra_temporal.csv`)

| Workload | Engine | RQC Mode | Parallel | Threads | W | Events | Compile (us) | p50 (us) | p99 (us) | Throughput (ev/s) | Timeout Rate | Parity Mismatch |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Q-ENERGY` | `agentic-rv` | `nra` | `serial_1t` | 1 | 5 | 100 | 108.6 | 363.2 | 363.2 | 2,753.0 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `rayon` | 16 | 5 | 100 | 108.6 | 997.2 | 4715.4 | 8,941.6 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 5 | 100 | 79223.6 | 84768.4 | 171517.7 | 15.9 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 5 | 100 | 79223.6 | 105730.5 | 216874.0 | 176.5 | 0.000 | 0 |
| `Q-ENERGY` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 5 | 100 | 0.0 | 2323.0 | 4962.0 | 312.9 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `serial_1t` | 1 | 10 | 100 | 23.8 | 757.6 | 757.6 | 1,320.0 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `rayon` | 16 | 10 | 100 | 23.8 | 994.6 | 2702.8 | 13,701.4 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 10 | 100 | 78322.1 | 98700.4 | 180003.0 | 12.6 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 10 | 100 | 78322.1 | 123881.3 | 227534.2 | 145.6 | 0.000 | 0 |
| `Q-ENERGY` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 10 | 100 | 0.0 | 3713.4 | 6385.1 | 231.0 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `serial_1t` | 1 | 20 | 100 | 24.6 | 1520.4 | 1520.4 | 657.7 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `rayon` | 16 | 20 | 100 | 24.6 | 2218.7 | 3979.5 | 5,874.6 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 20 | 100 | 78292.5 | 101990.6 | 183748.9 | 12.4 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 20 | 100 | 78292.5 | 126791.3 | 247230.2 | 145.0 | 0.000 | 0 |
| `Q-ENERGY` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 20 | 100 | 0.0 | 6593.5 | 9608.9 | 144.5 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `serial_1t` | 1 | 50 | 100 | 25.9 | 2734.2 | 2734.2 | 365.7 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `rayon` | 16 | 50 | 100 | 25.9 | 4553.8 | 8505.9 | 3,553.3 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 50 | 100 | 79314.6 | 1824.9 | 232262.0 | 13.1 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 50 | 100 | 79314.6 | 3407.6 | 292506.6 | 138.0 | 0.000 | 0 |
| `Q-ENERGY` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 50 | 100 | 0.0 | 13719.9 | 16581.6 | 83.2 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `serial_1t` | 1 | 5 | 100 | 33.0 | 249.1 | 249.1 | 4,014.5 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `rayon` | 16 | 5 | 100 | 33.0 | 343.2 | 801.8 | 31,971.5 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 5 | 100 | 430147.9 | 14768.4 | 17702.8 | 81.1 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 5 | 100 | 430147.9 | 19516.4 | 46069.4 | 733.9 | 0.000 | 0 |
| `Q-CIRCLE` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 5 | 100 | 0.0 | 862.6 | 1358.8 | 925.6 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `serial_1t` | 1 | 10 | 100 | 35.3 | 476.9 | 476.9 | 2,097.0 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `rayon` | 16 | 10 | 100 | 35.3 | 556.9 | 1210.4 | 22,183.8 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 10 | 100 | 432754.0 | 15549.6 | 20885.1 | 70.8 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 10 | 100 | 432754.0 | 20493.5 | 36116.1 | 772.2 | 0.000 | 0 |
| `Q-CIRCLE` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 10 | 100 | 0.0 | 1191.0 | 1701.4 | 746.5 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `serial_1t` | 1 | 20 | 100 | 34.0 | 899.6 | 899.6 | 1,111.7 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `rayon` | 16 | 20 | 100 | 34.0 | 1127.2 | 2191.4 | 11,458.4 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 20 | 100 | 434988.9 | 16984.4 | 27331.4 | 61.6 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 20 | 100 | 434988.9 | 21679.4 | 38247.3 | 628.3 | 0.000 | 0 |
| `Q-CIRCLE` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 20 | 100 | 0.0 | 1850.1 | 2343.8 | 528.2 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `serial_1t` | 1 | 50 | 100 | 36.0 | 1878.5 | 1878.5 | 532.3 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `rayon` | 16 | 50 | 100 | 36.0 | 2826.8 | 5279.9 | 5,476.1 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 50 | 100 | 438656.9 | 8612.1 | 46180.2 | 51.2 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 50 | 100 | 438656.9 | 17389.6 | 68838.7 | 525.9 | 0.000 | 0 |
| `Q-CIRCLE` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 50 | 100 | 0.0 | 3790.7 | 4309.8 | 308.3 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `serial_1t` | 1 | 5 | 100 | 32.9 | 432.6 | 432.6 | 2,311.4 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `rayon` | 16 | 5 | 100 | 32.9 | 480.2 | 1378.5 | 22,895.2 | 0.000 | 0 |
| `Q-AMM` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 5 | 100 | 0.0 | 5048.2 | 5315.9 | 198.3 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `serial_1t` | 1 | 10 | 100 | 26.7 | 850.6 | 850.6 | 1,175.6 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `rayon` | 16 | 10 | 100 | 26.7 | 1255.4 | 1544.3 | 13,663.8 | 0.000 | 0 |
| `Q-AMM` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 10 | 100 | 0.0 | 8076.7 | 8397.3 | 127.8 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `serial_1t` | 1 | 20 | 100 | 26.1 | 1662.2 | 1662.2 | 601.6 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `rayon` | 16 | 20 | 100 | 26.1 | 2573.0 | 4659.8 | 6,048.8 | 0.000 | 0 |
| `Q-AMM` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 20 | 100 | 0.0 | 14393.7 | 14776.7 | 75.9 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `serial_1t` | 1 | 50 | 100 | 26.9 | 3331.9 | 3331.9 | 300.1 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `rayon` | 16 | 50 | 100 | 26.9 | 3986.9 | 11316.0 | 2,853.9 | 0.000 | 0 |
| `Q-AMM` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 50 | 100 | 0.0 | 33182.0 | 33889.3 | 39.2 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `serial_1t` | 1 | 5 | 30 | 17.7 | 541.8 | 541.8 | 1,845.6 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `rayon` | 16 | 5 | 30 | 17.7 | 928.1 | 1657.8 | 11,587.5 | 0.000 | 0 |
| `Q-COLLINEAR` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 5 | 30 | 0.0 | 2440.5 | 2752.6 | 417.0 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `serial_1t` | 1 | 10 | 30 | 17.4 | 909.4 | 909.4 | 1,099.6 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `rayon` | 16 | 10 | 30 | 17.4 | 1287.1 | 2285.0 | 8,616.5 | 0.000 | 0 |
| `Q-COLLINEAR` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 10 | 30 | 0.0 | 2862.3 | 3103.3 | 376.8 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `serial_1t` | 1 | 20 | 30 | 17.1 | 1449.2 | 1449.2 | 690.1 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `rayon` | 16 | 20 | 30 | 17.1 | 1711.5 | 3012.4 | 5,842.8 | 0.000 | 0 |
| `Q-COLLINEAR` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 20 | 30 | 0.0 | 3779.0 | 4594.6 | 290.1 | 0.000 | 0 |

## Route-3 1D Barrier Batch Filter (`rq5_nra_batch_filter.csv`)

| Workload | Backend | Batch Size | Fallback Target | Actual Fallback | Total (ms) | Kernel (ms) | Throughput (qps) | GPU Device | Parity Mismatch |
|---|---|---:|---:|---:|---:|---:|---:|---|---:|
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 64 | 0.00 | 1.000 | 0.066 | 0.000 | 973,976.6 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 64 | 0.00 | 0.250 | 2.245 | 0.000 | 28,509.0 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 64 | 0.00 | 1.000 | 0.094 | 0.000 | 683,257.0 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 64 | 0.00 | 0.000 | 0.251 | 0.172 | 254,817.6 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 64 | 0.00 | 1.000 | 77.003 | 0.000 | 831.1 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 512 | 0.00 | 1.000 | 0.478 | 0.000 | 1,071,468.2 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 512 | 0.00 | 0.250 | 17.750 | 0.000 | 28,845.1 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 512 | 0.00 | 1.000 | 0.263 | 0.000 | 1,948,331.2 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 512 | 0.00 | 0.000 | 1.771 | 1.334 | 289,020.9 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 512 | 0.00 | 1.000 | 603.031 | 0.000 | 849.0 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 4,096 | 0.00 | 1.000 | 3.744 | 0.000 | 1,094,091.3 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 4,096 | 0.00 | 0.250 | 142.220 | 0.000 | 28,800.5 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 4,096 | 0.00 | 1.000 | 0.973 | 0.000 | 4,209,189.3 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 4,096 | 0.00 | 0.000 | 13.017 | 10.596 | 314,676.4 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 4,096 | 0.00 | 1.000 | 4000.835 | 0.000 | 857.3 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 16,384 | 0.00 | 1.000 | 15.041 | 0.000 | 1,089,305.8 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 16,384 | 0.00 | 0.250 | 570.788 | 0.000 | 28,704.2 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 16,384 | 0.00 | 1.000 | 2.023 | 0.000 | 8,099,471.6 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 16,384 | 0.00 | 0.000 | 45.986 | 41.960 | 356,284.6 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 16,384 | 0.00 | 1.000 | 4000.104 | 0.000 | 867.5 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 50,000 | 0.00 | 1.000 | 45.587 | 0.000 | 1,096,803.5 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 50,000 | 0.00 | 0.250 | 1749.781 | 0.000 | 28,575.0 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 50,000 | 0.00 | 1.000 | 4.814 | 0.000 | 10,386,688.1 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 50,000 | 0.00 | 0.000 | 139.424 | 127.514 | 358,618.1 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 50,000 | 0.00 | 1.000 | 4000.639 | 0.000 | 869.9 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 64 | 0.05 | 1.000 | 0.143 | 0.000 | 447,680.8 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 64 | 0.05 | 0.312 | 2.380 | 0.000 | 26,890.9 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 64 | 0.05 | 1.000 | 0.117 | 0.000 | 547,851.4 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 64 | 0.05 | 0.062 | 0.425 | 0.270 | 150,709.2 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 64 | 0.05 | 1.000 | 78.019 | 0.000 | 820.3 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 512 | 0.05 | 1.000 | 0.757 | 0.000 | 676,730.4 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 512 | 0.05 | 0.279 | 18.298 | 0.000 | 27,980.9 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 512 | 0.05 | 1.000 | 0.388 | 0.000 | 1,319,791.7 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 512 | 0.05 | 0.049 | 2.312 | 1.603 | 221,422.0 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 512 | 0.05 | 1.000 | 606.558 | 0.000 | 844.1 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 4,096 | 0.05 | 1.000 | 5.705 | 0.000 | 717,963.8 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 4,096 | 0.05 | 0.287 | 146.366 | 0.000 | 27,984.6 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 4,096 | 0.05 | 1.000 | 1.120 | 0.000 | 3,657,701.3 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 4,096 | 0.05 | 0.048 | 14.594 | 12.700 | 280,658.6 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 4,096 | 0.05 | 1.000 | 4000.999 | 0.000 | 852.0 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 16,384 | 0.05 | 1.000 | 22.947 | 0.000 | 713,978.1 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 16,384 | 0.05 | 0.286 | 582.147 | 0.000 | 28,144.1 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 16,384 | 0.05 | 1.000 | 2.673 | 0.000 | 6,129,266.0 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 16,384 | 0.05 | 0.049 | 54.551 | 50.190 | 300,344.9 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 16,384 | 0.05 | 1.000 | 4000.340 | 0.000 | 858.2 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 50,000 | 0.05 | 1.000 | 70.004 | 0.000 | 714,240.4 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 50,000 | 0.05 | 0.288 | 1780.903 | 0.000 | 28,075.7 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 50,000 | 0.05 | 1.000 | 6.401 | 0.000 | 7,811,094.0 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 50,000 | 0.05 | 0.050 | 162.424 | 152.917 | 307,837.0 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 50,000 | 0.05 | 1.000 | 4000.178 | 0.000 | 857.7 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 64 | 0.20 | 1.000 | 0.208 | 0.000 | 308,374.3 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 64 | 0.20 | 0.422 | 2.478 | 0.000 | 25,828.2 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 64 | 0.20 | 1.000 | 0.588 | 0.000 | 108,891.9 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 64 | 0.20 | 0.188 | 0.697 | 0.421 | 91,835.3 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 64 | 0.20 | 1.000 | 78.160 | 0.000 | 818.8 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 512 | 0.20 | 1.000 | 1.625 | 0.000 | 315,143.2 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 512 | 0.20 | 0.412 | 18.992 | 0.000 | 26,958.5 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 512 | 0.20 | 1.000 | 0.548 | 0.000 | 934,443.0 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 512 | 0.20 | 0.221 | 3.653 | 2.462 | 140,167.8 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 512 | 0.20 | 1.000 | 603.379 | 0.000 | 848.6 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 4,096 | 0.20 | 1.000 | 11.678 | 0.000 | 350,737.0 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 4,096 | 0.20 | 0.402 | 152.127 | 0.000 | 26,924.9 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 4,096 | 0.20 | 1.000 | 1.717 | 0.000 | 2,385,753.5 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 4,096 | 0.20 | 0.199 | 21.053 | 19.101 | 194,552.2 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 4,096 | 0.20 | 1.000 | 4000.916 | 0.000 | 860.1 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 16,384 | 0.20 | 1.000 | 46.794 | 0.000 | 350,131.1 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 16,384 | 0.20 | 0.402 | 605.146 | 0.000 | 27,074.4 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 16,384 | 0.20 | 1.000 | 4.305 | 0.000 | 3,805,732.9 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 16,384 | 0.20 | 0.200 | 81.693 | 76.029 | 200,556.3 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 16,384 | 0.20 | 1.000 | 4000.641 | 0.000 | 860.4 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 50,000 | 0.20 | 1.000 | 142.969 | 0.000 | 349,727.2 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 50,000 | 0.20 | 0.400 | 1879.091 | 0.000 | 26,608.6 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 50,000 | 0.20 | 1.000 | 11.631 | 0.000 | 4,298,817.7 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 50,000 | 0.20 | 0.201 | 253.724 | 232.849 | 197,064.6 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 50,000 | 0.20 | 1.000 | 4000.683 | 0.000 | 857.4 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 64 | 0.00 | 0.000 | 172.013 | 2.453 | 372.1 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 512 | 0.00 | 0.000 | 4.971 | 2.395 | 103,006.4 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 4,096 | 0.00 | 0.000 | 16.758 | 2.467 | 244,413.8 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 16,384 | 0.00 | 0.000 | 39.404 | 9.357 | 415,797.5 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 50,000 | 0.00 | 0.000 | 111.938 | 30.522 | 446,675.5 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 64 | 0.05 | 0.062 | 6.722 | 6.406 | 9,520.6 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 512 | 0.05 | 0.049 | 12.763 | 10.477 | 40,115.4 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 4,096 | 0.05 | 0.048 | 26.670 | 12.753 | 153,581.2 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 16,384 | 0.05 | 0.049 | 84.510 | 36.997 | 193,870.4 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 50,000 | 0.05 | 0.050 | 257.077 | 133.067 | 194,494.4 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 64 | 0.20 | 0.188 | 14.448 | 11.478 | 4,429.8 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 512 | 0.20 | 0.221 | 22.583 | 15.785 | 22,672.4 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 4,096 | 0.20 | 0.199 | 43.297 | 15.514 | 94,601.5 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 16,384 | 0.20 | 0.200 | 165.020 | 59.069 | 99,284.8 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 50,000 | 0.20 | 0.201 | 452.454 | 193.618 | 110,508.4 | `Tesla T4` | 0 |
