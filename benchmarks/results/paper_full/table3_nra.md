# Table 3: Suite III NRA Temporal & Route-3 Batch Filter Summary

## Temporal NRA (`rq5_nra_temporal.csv`)

| Workload | Engine | RQC Mode | Parallel | Threads | W | Events | Compile (us) | p50 (us) | p99 (us) | Throughput (ev/s) | Timeout Rate | Parity Mismatch |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Q-ENERGY` | `agentic-rv` | `nra` | `serial_1t` | 1 | 5 | 100 | 97.2 | 388.9 | 547.7 | 2,609.4 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `rayon` | 16 | 5 | 100 | 97.2 | 462.3 | 1128.4 | 28,865.3 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 5 | 100 | 78094.5 | 84399.1 | 167538.7 | 15.9 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 5 | 100 | 78094.5 | 106012.1 | 210062.8 | 182.6 | 0.000 | 0 |
| `Q-ENERGY` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 5 | 100 | 0.0 | 2348.6 | 4995.2 | 310.2 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `serial_1t` | 1 | 10 | 100 | 25.6 | 840.5 | 1022.4 | 1,306.1 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `rayon` | 16 | 10 | 100 | 25.6 | 1023.0 | 2196.1 | 12,260.7 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 10 | 100 | 77059.7 | 99140.9 | 182302.5 | 12.5 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 10 | 100 | 77059.7 | 124660.2 | 225924.2 | 141.9 | 0.000 | 0 |
| `Q-ENERGY` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 10 | 100 | 0.0 | 3799.7 | 6498.2 | 227.5 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `serial_1t` | 1 | 20 | 100 | 25.6 | 1738.7 | 1996.9 | 656.9 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `rayon` | 16 | 20 | 100 | 25.6 | 2082.0 | 3696.2 | 6,694.7 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 20 | 100 | 78039.9 | 102377.2 | 185115.1 | 12.4 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 20 | 100 | 78039.9 | 125321.9 | 241026.2 | 142.2 | 0.000 | 0 |
| `Q-ENERGY` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 20 | 100 | 0.0 | 6604.4 | 9577.3 | 144.6 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `serial_1t` | 1 | 50 | 100 | 26.7 | 2814.6 | 4262.6 | 367.1 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra` | `rayon` | 16 | 50 | 100 | 26.7 | 4529.6 | 8484.0 | 3,667.6 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 50 | 100 | 78486.9 | 1837.4 | 236208.9 | 13.1 | 0.000 | 0 |
| `Q-ENERGY` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 50 | 100 | 78486.9 | 3398.7 | 292098.8 | 140.3 | 0.000 | 0 |
| `Q-ENERGY` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 50 | 100 | 0.0 | 13865.1 | 16840.2 | 82.2 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `serial_1t` | 1 | 5 | 100 | 36.1 | 381.4 | 437.3 | 2,940.0 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `rayon` | 16 | 5 | 100 | 36.1 | 439.3 | 1141.6 | 25,312.5 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 5 | 100 | 433562.4 | 15057.6 | 18091.4 | 79.7 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 5 | 100 | 433562.4 | 20138.9 | 37328.1 | 754.9 | 0.000 | 0 |
| `Q-CIRCLE` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 5 | 100 | 0.0 | 866.8 | 1361.4 | 924.6 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `serial_1t` | 1 | 10 | 100 | 37.1 | 657.0 | 746.6 | 1,665.6 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `rayon` | 16 | 10 | 100 | 37.1 | 759.2 | 2245.8 | 16,670.5 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 10 | 100 | 431390.2 | 15730.6 | 21255.1 | 70.1 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 10 | 100 | 431390.2 | 20135.4 | 40231.4 | 717.6 | 0.000 | 0 |
| `Q-CIRCLE` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 10 | 100 | 0.0 | 1198.0 | 1703.4 | 742.7 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `serial_1t` | 1 | 20 | 100 | 34.6 | 1176.9 | 1357.2 | 951.8 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `rayon` | 16 | 20 | 100 | 34.6 | 1361.0 | 2548.8 | 9,714.1 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 20 | 100 | 432684.5 | 17010.2 | 27414.6 | 61.3 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 20 | 100 | 432684.5 | 23097.7 | 35746.5 | 657.9 | 0.000 | 0 |
| `Q-CIRCLE` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 20 | 100 | 0.0 | 1848.9 | 2346.8 | 527.7 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `serial_1t` | 1 | 50 | 100 | 33.3 | 2442.4 | 3167.6 | 483.2 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra` | `rayon` | 16 | 50 | 100 | 33.3 | 3138.0 | 6387.6 | 5,023.2 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `serial_1t` | 1 | 50 | 100 | 432686.4 | 8483.5 | 46057.0 | 51.3 | 0.000 | 0 |
| `Q-CIRCLE` | `agentic-rv` | `nra-collapse` | `rayon` | 16 | 50 | 100 | 432686.4 | 19277.4 | 68309.4 | 506.2 | 0.000 | 0 |
| `Q-CIRCLE` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 50 | 100 | 0.0 | 3760.1 | 4319.3 | 309.5 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `serial_1t` | 1 | 5 | 100 | 31.1 | 268.9 | 645.3 | 2,292.7 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `rayon` | 16 | 5 | 100 | 31.1 | 580.9 | 1564.0 | 21,504.8 | 0.000 | 0 |
| `Q-AMM` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 5 | 100 | 0.0 | 5014.0 | 5272.8 | 199.8 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `serial_1t` | 1 | 10 | 100 | 26.3 | 1151.6 | 1181.0 | 1,177.3 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `rayon` | 16 | 10 | 100 | 26.3 | 1267.2 | 2423.6 | 11,414.3 | 0.000 | 0 |
| `Q-AMM` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 10 | 100 | 0.0 | 8235.8 | 9146.5 | 125.0 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `serial_1t` | 1 | 20 | 100 | 33.4 | 2210.8 | 2253.6 | 601.2 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `rayon` | 16 | 20 | 100 | 33.4 | 2590.4 | 4712.4 | 6,849.9 | 0.000 | 0 |
| `Q-AMM` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 20 | 100 | 0.0 | 14572.2 | 14979.7 | 75.0 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `serial_1t` | 1 | 50 | 100 | 27.1 | 2439.7 | 5546.4 | 306.0 | 0.000 | 0 |
| `Q-AMM` | `agentic-rv` | `nra` | `rayon` | 16 | 50 | 100 | 27.1 | 3492.3 | 11455.0 | 3,353.2 | 0.000 | 0 |
| `Q-AMM` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 50 | 100 | 0.0 | 33279.8 | 33993.6 | 39.1 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `serial_1t` | 1 | 5 | 30 | 21.6 | 599.6 | 669.7 | 1,856.8 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `rayon` | 16 | 5 | 30 | 21.6 | 823.6 | 1449.9 | 13,079.3 | 0.000 | 0 |
| `Q-COLLINEAR` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 5 | 30 | 0.0 | 2441.6 | 2768.5 | 411.3 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `serial_1t` | 1 | 10 | 30 | 16.4 | 1076.7 | 1153.8 | 1,101.7 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `rayon` | 16 | 10 | 30 | 16.4 | 1382.4 | 2509.0 | 7,557.3 | 0.000 | 0 |
| `Q-COLLINEAR` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 10 | 30 | 0.0 | 2868.0 | 3123.2 | 375.2 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `serial_1t` | 1 | 20 | 30 | 17.2 | 1561.4 | 2279.2 | 694.8 | 0.000 | 0 |
| `Q-COLLINEAR` | `agentic-rv` | `nra` | `rayon` | 16 | 20 | 30 | 17.2 | 1864.1 | 4185.7 | 5,311.9 | 0.000 | 0 |
| `Q-COLLINEAR` | `Z3-NRA` | `smt_nra` | `serial_1t` | 1 | 20 | 30 | 0.0 | 3807.9 | 4630.6 | 286.2 | 0.000 | 0 |

## Route-3 1D Barrier Batch Filter (`rq5_nra_batch_filter.csv`)

| Workload | Backend | Batch Size | Fallback Target | Actual Fallback | Total (ms) | Kernel (ms) | Throughput (qps) | GPU Device | Parity Mismatch |
|---|---|---:|---:|---:|---:|---:|---:|---|---:|
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 64 | 0.00 | 1.000 | 0.822 | 0.000 | 77,811.6 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 64 | 0.00 | 0.250 | 2.653 | 0.000 | 24,121.3 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 64 | 0.00 | 1.000 | 0.623 | 0.000 | 102,720.5 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 64 | 0.00 | 0.000 | 0.261 | 0.173 | 245,136.5 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 64 | 0.00 | 1.000 | 76.766 | 0.000 | 833.7 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 512 | 0.00 | 1.000 | 6.451 | 0.000 | 79,372.7 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 512 | 0.00 | 0.250 | 21.077 | 0.000 | 24,292.1 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 512 | 0.00 | 1.000 | 1.156 | 0.000 | 443,071.8 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 512 | 0.00 | 0.000 | 1.903 | 1.360 | 269,097.2 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 512 | 0.00 | 1.000 | 603.823 | 0.000 | 847.9 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 4,096 | 0.00 | 1.000 | 50.837 | 0.000 | 80,570.5 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 4,096 | 0.00 | 0.250 | 167.983 | 0.000 | 24,383.4 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 4,096 | 0.00 | 1.000 | 4.816 | 0.000 | 850,531.2 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 4,096 | 0.00 | 0.000 | 14.591 | 10.380 | 280,721.0 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 4,096 | 0.00 | 1.000 | 4001.121 | 0.000 | 860.8 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 16,384 | 0.00 | 1.000 | 206.602 | 0.000 | 79,302.3 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 16,384 | 0.00 | 0.250 | 673.511 | 0.000 | 24,326.2 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 16,384 | 0.00 | 1.000 | 19.753 | 0.000 | 829,440.0 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 16,384 | 0.00 | 0.000 | 59.758 | 42.036 | 274,172.8 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 16,384 | 0.00 | 1.000 | 4000.510 | 0.000 | 863.4 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 50,000 | 0.00 | 1.000 | 634.960 | 0.000 | 78,745.1 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 50,000 | 0.00 | 0.250 | 2061.966 | 0.000 | 24,248.7 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 50,000 | 0.00 | 1.000 | 55.086 | 0.000 | 907,674.0 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 50,000 | 0.00 | 0.000 | 181.996 | 127.507 | 274,731.6 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 50,000 | 0.00 | 1.000 | 4000.349 | 0.000 | 871.4 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 64 | 0.05 | 1.000 | 0.859 | 0.000 | 74,473.2 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 64 | 0.05 | 0.312 | 2.789 | 0.000 | 22,946.9 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 64 | 0.05 | 1.000 | 0.658 | 0.000 | 97,310.4 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 64 | 0.05 | 0.062 | 0.487 | 0.261 | 131,508.7 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 64 | 0.05 | 1.000 | 78.692 | 0.000 | 813.3 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 512 | 0.05 | 1.000 | 6.341 | 0.000 | 80,744.3 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 512 | 0.05 | 0.279 | 21.219 | 0.000 | 24,128.8 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 512 | 0.05 | 1.000 | 1.099 | 0.000 | 465,747.1 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 512 | 0.05 | 0.049 | 2.487 | 1.638 | 205,836.8 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 512 | 0.05 | 1.000 | 607.027 | 0.000 | 843.5 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 4,096 | 0.05 | 1.000 | 51.343 | 0.000 | 79,776.8 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 4,096 | 0.05 | 0.287 | 170.096 | 0.000 | 24,080.4 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 4,096 | 0.05 | 1.000 | 4.459 | 0.000 | 918,664.8 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 4,096 | 0.05 | 0.048 | 18.137 | 12.519 | 225,834.7 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 4,096 | 0.05 | 1.000 | 4000.512 | 0.000 | 859.9 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 16,384 | 0.05 | 1.000 | 201.197 | 0.000 | 81,432.5 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 16,384 | 0.05 | 0.286 | 675.078 | 0.000 | 24,269.8 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 16,384 | 0.05 | 1.000 | 16.869 | 0.000 | 971,220.2 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 16,384 | 0.05 | 0.049 | 70.105 | 50.993 | 233,707.7 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 16,384 | 0.05 | 1.000 | 4000.811 | 0.000 | 862.6 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 50,000 | 0.05 | 1.000 | 610.905 | 0.000 | 81,845.8 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 50,000 | 0.05 | 0.288 | 2065.760 | 0.000 | 24,204.2 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 50,000 | 0.05 | 1.000 | 48.326 | 0.000 | 1,034,636.0 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 50,000 | 0.05 | 0.050 | 211.557 | 152.900 | 236,343.2 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 50,000 | 0.05 | 1.000 | 4000.827 | 0.000 | 862.3 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 64 | 0.20 | 1.000 | 0.833 | 0.000 | 76,846.5 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 64 | 0.20 | 0.422 | 2.869 | 0.000 | 22,307.4 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 64 | 0.20 | 1.000 | 0.218 | 0.000 | 293,821.9 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 64 | 0.20 | 0.188 | 0.590 | 0.317 | 108,535.3 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 64 | 0.20 | 1.000 | 77.094 | 0.000 | 830.2 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 512 | 0.20 | 1.000 | 6.021 | 0.000 | 85,034.3 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 512 | 0.20 | 0.412 | 21.166 | 0.000 | 24,189.5 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 512 | 0.20 | 1.000 | 1.021 | 0.000 | 501,234.0 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 512 | 0.20 | 0.221 | 4.155 | 2.522 | 123,225.5 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 512 | 0.20 | 1.000 | 602.850 | 0.000 | 849.3 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 4,096 | 0.20 | 1.000 | 48.065 | 0.000 | 85,218.5 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 4,096 | 0.20 | 0.402 | 170.991 | 0.000 | 23,954.5 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 4,096 | 0.20 | 1.000 | 4.551 | 0.000 | 899,977.7 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 4,096 | 0.20 | 0.199 | 24.635 | 18.817 | 166,269.1 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 4,096 | 0.20 | 1.000 | 4000.200 | 0.000 | 861.5 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 16,384 | 0.20 | 1.000 | 192.367 | 0.000 | 85,170.6 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 16,384 | 0.20 | 0.402 | 683.570 | 0.000 | 23,968.3 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 16,384 | 0.20 | 1.000 | 17.065 | 0.000 | 960,090.9 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 16,384 | 0.20 | 0.200 | 98.713 | 76.094 | 165,976.9 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 16,384 | 0.20 | 1.000 | 4000.451 | 0.000 | 864.2 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `sturm_serial_1t` | 50,000 | 0.20 | 1.000 | 592.326 | 0.000 | 84,413.0 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `filter_software_1t` | 50,000 | 0.20 | 0.400 | 2095.990 | 0.000 | 23,855.1 | `cpu` | 0 |
| `Q-BARRIER-BATCH` | `sturm_rayon` | 50,000 | 0.20 | 1.000 | 50.946 | 0.000 | 981,427.7 | `cpu-rayon` | 0 |
| `Q-BARRIER-BATCH` | `filter_cpu_sim` | 50,000 | 0.20 | 0.201 | 318.013 | 233.373 | 157,226.3 | `none (CpuSimBackend)` | 0 |
| `Q-BARRIER-BATCH` | `z3_qf_nra` | 50,000 | 0.20 | 1.000 | 4000.142 | 0.000 | 864.7 | `z3` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 64 | 0.00 | 0.000 | 214.199 | 2.556 | 298.8 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 512 | 0.00 | 0.000 | 4.690 | 2.183 | 109,164.6 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 4,096 | 0.00 | 0.000 | 11.075 | 2.488 | 369,855.1 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 16,384 | 0.00 | 0.000 | 41.737 | 9.325 | 392,552.1 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 50,000 | 0.00 | 0.000 | 209.805 | 23.295 | 238,317.0 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 64 | 0.05 | 0.062 | 9.110 | 6.390 | 7,025.4 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 512 | 0.05 | 0.049 | 12.599 | 10.491 | 40,639.1 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 4,096 | 0.05 | 0.048 | 25.678 | 12.743 | 159,516.0 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 16,384 | 0.05 | 0.049 | 78.757 | 30.505 | 208,031.9 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 50,000 | 0.05 | 0.050 | 238.900 | 86.753 | 209,292.9 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 64 | 0.20 | 0.188 | 12.498 | 11.469 | 5,120.7 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 512 | 0.20 | 0.221 | 19.864 | 15.770 | 25,775.0 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 4,096 | 0.20 | 0.199 | 44.714 | 15.477 | 91,605.3 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 16,384 | 0.20 | 0.200 | 150.612 | 56.392 | 108,782.8 | `Tesla T4` | 0 |
| `Q-BARRIER-BATCH` | `filter_cuda_hw` | 50,000 | 0.20 | 0.201 | 687.453 | 149.264 | 72,732.2 | `Tesla T4` | 0 |
