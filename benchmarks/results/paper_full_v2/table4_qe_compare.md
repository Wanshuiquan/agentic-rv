# Table 4: 2-QE-Algorithm Comparison Across Theories & Parallel Backends

| Theory | Workload | RQC Paradigm | Exec Mode | Threads | W | Tenants | Total Events | Compile (us) | Per-Event (us) | Throughput (ev/s) | Speedup vs 1T | GPU Device | Parity Mismatch |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| `LRA` | `Q-CROSS` | `window` | `serial_1t` | 1 | 10 | 256 | 12,800 | 54.0 | 139.138 | 7,187.1 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 54.0 | 10.927 | 91,518.3 | 12.73x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `serial_1t` | 1 | 10 | 256 | 12,800 | 59.5 | 762.416 | 1,311.6 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 59.5 | 56.799 | 17,605.9 | 13.42x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `serial_1t` | 1 | 10 | 256 | 12,800 | 77.5 | 0.887 | 1,127,204.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 77.5 | 0.103 | 9,692,945.7 | 8.60x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `serial_1t` | 1 | 10 | 256 | 12,800 | 0.0 | 0.489 | 2,044,753.9 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 0.0 | 0.056 | 17,846,213.0 | 8.73x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 10 | 256 | 12,800 | 0.0 | 0.349 | 2,867,605.8 | 1.40x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window` | `serial_1t` | 1 | 10 | 256 | 12,800 | 22.2 | 257.510 | 3,883.3 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 22.2 | 19.763 | 50,599.1 | 13.03x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `serial_1t` | 1 | 10 | 256 | 3,511 | 87.8 | 4272.809 | 234.0 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 87.8 | 343.193 | 2,913.8 | 12.45x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `serial_1t` | 1 | 10 | 256 | 12,800 | 0.0 | 0.281 | 3,559,179.0 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 0.0 | 0.035 | 28,669,339.5 | 8.05x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 10 | 256 | 12,800 | 0.0 | 0.233 | 4,299,636.3 | 1.21x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-CALIB` | `window` | `serial_1t` | 1 | 10 | 256 | 12,800 | 23.0 | 134.091 | 7,457.6 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 23.0 | 11.687 | 85,561.9 | 11.47x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `serial_1t` | 1 | 10 | 256 | 12,800 | 48.5 | 962.138 | 1,039.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 48.5 | 80.778 | 12,379.5 | 11.91x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `serial_1t` | 1 | 10 | 256 | 12,800 | 71.3 | 191.515 | 5,221.5 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 71.3 | 16.090 | 62,149.7 | 11.90x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `serial_1t` | 1 | 10 | 256 | 2,632 | 270.8 | 5704.824 | 175.3 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 270.8 | 464.814 | 2,151.4 | 12.27x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `serial_1t` | 1 | 10 | 256 | 12,800 | 45.5 | 2.199 | 454,764.2 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 45.5 | 0.242 | 4,128,345.1 | 9.08x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `serial_1t` | 1 | 50 | 256 | 12,800 | 17.7 | 1151.032 | 868.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 17.7 | 99.181 | 10,082.6 | 11.61x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `serial_1t` | 1 | 50 | 256 | 2,431 | 44.0 | 6172.325 | 162.0 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 44.0 | 527.751 | 1,894.8 | 11.70x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `serial_1t` | 1 | 50 | 256 | 12,800 | 60.3 | 0.904 | 1,105,923.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 60.3 | 0.123 | 8,146,131.4 | 7.37x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `serial_1t` | 1 | 50 | 256 | 12,800 | 0.0 | 0.637 | 1,570,357.7 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 0.0 | 0.072 | 13,869,505.3 | 8.83x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 50 | 256 | 12,800 | 0.0 | 0.289 | 3,462,140.3 | 2.21x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window` | `serial_1t` | 1 | 50 | 256 | 12,800 | 16.0 | 824.518 | 1,212.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 16.0 | 68.906 | 14,512.5 | 11.97x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `serial_1t` | 1 | 50 | 256 | 1,244 | 63.2 | 12072.883 | 82.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 63.2 | 1068.233 | 936.1 | 11.30x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `serial_1t` | 1 | 50 | 256 | 12,800 | 0.0 | 0.294 | 3,400,380.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 0.0 | 0.035 | 28,769,281.6 | 8.46x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 50 | 256 | 12,800 | 0.0 | 0.211 | 4,742,574.5 | 1.40x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-CALIB` | `window` | `serial_1t` | 1 | 50 | 256 | 12,800 | 19.0 | 421.145 | 2,374.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 19.0 | 38.315 | 26,099.2 | 10.99x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `serial_1t` | 1 | 50 | 256 | 5,740 | 52.7 | 2613.565 | 382.6 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 52.7 | 218.321 | 4,580.4 | 11.97x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `serial_1t` | 1 | 50 | 256 | 12,800 | 45.1 | 687.456 | 1,454.6 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 45.1 | 59.048 | 16,935.4 | 11.64x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `serial_1t` | 1 | 50 | 256 | 2,720 | 265.2 | 5516.054 | 181.3 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 265.2 | 469.330 | 2,130.7 | 11.75x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `serial_1t` | 1 | 50 | 256 | 12,800 | 46.4 | 2.315 | 432,017.7 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 46.4 | 0.274 | 3,643,023.5 | 8.43x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `serial_1t` | 1 | 100 | 256 | 12,800 | 17.9 | 1308.412 | 764.3 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 17.9 | 111.245 | 8,989.2 | 11.76x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `serial_1t` | 1 | 100 | 256 | 2,299 | 45.4 | 6530.482 | 153.1 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 45.4 | 571.422 | 1,750.0 | 11.43x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `serial_1t` | 1 | 100 | 256 | 12,800 | 51.5 | 0.844 | 1,185,361.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 51.5 | 0.131 | 7,656,061.0 | 6.46x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `serial_1t` | 1 | 100 | 256 | 12,800 | 0.0 | 0.634 | 1,578,318.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 0.0 | 0.068 | 14,738,749.9 | 9.34x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 100 | 256 | 12,800 | 0.0 | 0.237 | 4,221,809.9 | 2.67x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window` | `serial_1t` | 1 | 100 | 256 | 12,800 | 14.3 | 825.193 | 1,211.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 14.3 | 68.661 | 14,564.3 | 12.02x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `serial_1t` | 1 | 100 | 256 | 1,200 | 60.9 | 12517.588 | 79.9 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 60.9 | 1056.692 | 946.4 | 11.85x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `serial_1t` | 1 | 100 | 256 | 12,800 | 0.0 | 0.271 | 3,686,099.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 0.0 | 0.031 | 31,944,974.8 | 8.67x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 100 | 256 | 12,800 | 0.0 | 0.188 | 5,324,490.2 | 1.44x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-CALIB` | `window` | `serial_1t` | 1 | 100 | 256 | 12,800 | 16.6 | 420.182 | 2,379.9 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 16.6 | 35.863 | 27,883.8 | 11.72x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `serial_1t` | 1 | 100 | 256 | 5,732 | 44.7 | 2617.260 | 382.1 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 44.7 | 222.490 | 4,494.6 | 11.76x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `serial_1t` | 1 | 100 | 256 | 12,800 | 44.3 | 695.283 | 1,438.3 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 44.3 | 58.083 | 17,216.7 | 11.97x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `serial_1t` | 1 | 100 | 256 | 2,736 | 263.5 | 5484.328 | 182.3 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 263.5 | 469.319 | 2,130.7 | 11.69x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `serial_1t` | 1 | 100 | 256 | 12,800 | 45.3 | 2.346 | 426,283.8 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 45.3 | 0.273 | 3,659,229.7 | 8.58x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `serial_1t` | 1 | 500 | 256 | 12,800 | 19.4 | 1287.873 | 776.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 19.4 | 111.691 | 8,953.3 | 11.53x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `serial_1t` | 1 | 500 | 256 | 2,298 | 38.9 | 6529.454 | 153.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 38.9 | 566.644 | 1,764.8 | 11.52x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `serial_1t` | 1 | 500 | 256 | 12,800 | 58.7 | 0.865 | 1,156,185.1 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 58.7 | 0.135 | 7,434,266.3 | 6.43x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `serial_1t` | 1 | 500 | 256 | 12,800 | 0.0 | 0.634 | 1,577,124.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 0.0 | 0.112 | 8,955,758.6 | 5.68x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 500 | 256 | 12,800 | 0.0 | 0.219 | 4,569,266.3 | 2.90x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window` | `serial_1t` | 1 | 500 | 256 | 12,800 | 14.4 | 827.303 | 1,208.7 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 14.4 | 69.986 | 14,288.6 | 11.82x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `serial_1t` | 1 | 500 | 256 | 1,222 | 64.8 | 12276.203 | 81.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 64.8 | 1058.735 | 944.5 | 11.60x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `serial_1t` | 1 | 500 | 256 | 12,800 | 0.0 | 0.277 | 3,607,408.0 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 0.0 | 0.038 | 26,660,001.7 | 7.39x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 500 | 256 | 12,800 | 0.0 | 0.195 | 5,134,302.1 | 1.42x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-CALIB` | `window` | `serial_1t` | 1 | 500 | 256 | 12,800 | 17.7 | 420.323 | 2,379.1 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 17.7 | 36.942 | 27,069.3 | 11.38x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `serial_1t` | 1 | 500 | 256 | 5,749 | 46.0 | 2609.432 | 383.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 46.0 | 220.590 | 4,533.3 | 11.83x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `serial_1t` | 1 | 500 | 256 | 12,800 | 53.2 | 694.878 | 1,439.1 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 53.2 | 58.997 | 16,950.2 | 11.78x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `serial_1t` | 1 | 500 | 256 | 2,736 | 331.3 | 5484.184 | 182.3 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 331.3 | 470.278 | 2,126.4 | 11.66x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `serial_1t` | 1 | 500 | 256 | 12,800 | 53.7 | 2.335 | 428,342.3 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 53.7 | 0.279 | 3,589,623.1 | 8.38x | `cpu` | 0 |
| `NRA` | `Q-ENERGY` | `nra` | `serial_1t` | 1 | 10 | 16 | 400 | 46.6 | 600.683 | 1,664.8 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-ENERGY` | `nra` | `rayon_mt` | 16 | 10 | 16 | 400 | 46.6 | 59.894 | 16,696.1 | 10.03x | `cpu` | 0 |
| `NRA` | `Q-ENERGY` | `nra_collapse` | `serial_1t` | 1 | 10 | 16 | 293 | 79424.9 | 51444.892 | 19.4 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-ENERGY` | `nra_collapse` | `rayon_mt` | 16 | 10 | 16 | 400 | 79424.9 | 4162.355 | 240.2 | 12.36x | `cpu` | 0 |
| `NRA` | `Q-CIRCLE` | `nra` | `serial_1t` | 1 | 10 | 16 | 400 | 33.8 | 395.654 | 2,527.5 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-CIRCLE` | `nra` | `rayon_mt` | 16 | 10 | 16 | 400 | 33.8 | 42.590 | 23,479.9 | 9.29x | `cpu` | 0 |
| `NRA` | `Q-CIRCLE` | `nra_collapse` | `serial_1t` | 1 | 10 | 16 | 400 | 437472.1 | 12403.949 | 80.6 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-CIRCLE` | `nra_collapse` | `rayon_mt` | 16 | 10 | 16 | 400 | 437472.1 | 1081.812 | 924.4 | 11.47x | `cpu` | 0 |
| `NRA` | `Q-AMM` | `nra` | `serial_1t` | 1 | 10 | 16 | 400 | 33.8 | 688.892 | 1,451.6 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-AMM` | `nra` | `rayon_mt` | 16 | 10 | 16 | 400 | 33.8 | 75.258 | 13,287.6 | 9.15x | `cpu` | 0 |
| `NRA` | `Q-COLLINEAR` | `nra` | `serial_1t` | 1 | 10 | 16 | 400 | 22.3 | 883.015 | 1,132.5 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-COLLINEAR` | `nra` | `rayon_mt` | 16 | 10 | 16 | 400 | 22.3 | 95.528 | 10,468.2 | 9.24x | `cpu` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `exact_sturm` | `serial_1t` | 1 | 1 | 1 | 4,096 | 0.0 | 1.485 | 673,292.3 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `exact_sturm` | `rayon_mt` | 16 | 1 | 1 | 4,096 | 0.0 | 0.202 | 4,946,925.6 | 7.35x | `cpu` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `filter_nra` | `serial_1t` | 1 | 1 | 1 | 4,096 | 0.0 | 36.208 | 27,618.3 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `filter_nra` | `gpu_batch` | 1 | 1 | 1 | 4,096 | 0.0 | 3.584 | 279,023.0 | 10.10x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 10 | 64 | 1,280 | 0.0 | 133.854 | 7,470.8 | 0.01x | `Tesla T4` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 10 | 64 | 1,280 | 0.0 | 0.259 | 3,866,345.3 | 2.13x | `Tesla T4` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 50 | 64 | 1,280 | 0.0 | 0.426 | 2,345,340.4 | 4.33x | `Tesla T4` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 50 | 64 | 1,280 | 0.0 | 0.305 | 3,276,212.9 | 1.88x | `Tesla T4` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 100 | 64 | 1,280 | 0.0 | 0.308 | 3,248,566.1 | 3.27x | `Tesla T4` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 100 | 64 | 1,280 | 0.0 | 0.300 | 3,334,297.2 | 1.83x | `Tesla T4` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `filter_nra` | `gpu_batch` | 1 | 1 | 1 | 1,280 | 0.0 | 14.592 | 68,530.4 | 9.22x | `Tesla T4` | 0 |
