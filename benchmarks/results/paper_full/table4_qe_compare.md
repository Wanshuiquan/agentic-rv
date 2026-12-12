# Table 4: 2-QE-Algorithm Comparison Across Theories & Parallel Backends

| Theory | Workload | RQC Paradigm | Exec Mode | Threads | W | Tenants | Total Events | Compile (us) | Per-Event (us) | Throughput (ev/s) | Speedup vs 1T | GPU Device | Parity Mismatch |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| `LRA` | `Q-CROSS` | `window` | `serial_1t` | 1 | 10 | 256 | 12,800 | 50.6 | 125.227 | 7,985.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 50.6 | 10.532 | 94,951.4 | 11.89x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `serial_1t` | 1 | 10 | 256 | 12,800 | 57.9 | 679.625 | 1,471.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 57.9 | 56.825 | 17,597.8 | 11.96x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `serial_1t` | 1 | 10 | 256 | 12,800 | 74.4 | 0.872 | 1,146,493.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 74.4 | 0.100 | 10,023,264.9 | 8.74x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `serial_1t` | 1 | 10 | 256 | 12,800 | 0.0 | 0.493 | 2,029,667.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 0.0 | 0.049 | 20,252,235.3 | 9.98x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 10 | 256 | 12,800 | 0.0 | 0.243 | 4,117,136.4 | 2.03x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window` | `serial_1t` | 1 | 10 | 256 | 12,800 | 13.1 | 243.839 | 4,101.1 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 13.1 | 19.956 | 50,110.0 | 12.22x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `serial_1t` | 1 | 10 | 256 | 3,636 | 74.6 | 4125.610 | 242.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 74.6 | 341.982 | 2,924.1 | 12.06x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `serial_1t` | 1 | 10 | 256 | 12,800 | 0.0 | 0.268 | 3,731,456.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 0.0 | 0.035 | 28,266,054.2 | 7.58x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 10 | 256 | 12,800 | 0.0 | 0.163 | 6,138,891.5 | 1.65x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-CALIB` | `window` | `serial_1t` | 1 | 10 | 256 | 12,800 | 15.8 | 137.684 | 7,263.0 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 15.8 | 12.953 | 77,204.3 | 10.63x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `serial_1t` | 1 | 10 | 256 | 12,800 | 41.5 | 969.802 | 1,031.1 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 41.5 | 81.421 | 12,281.8 | 11.91x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `serial_1t` | 1 | 10 | 256 | 12,800 | 85.7 | 191.001 | 5,235.6 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 85.7 | 15.941 | 62,731.7 | 11.98x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `serial_1t` | 1 | 10 | 256 | 2,586 | 327.5 | 5802.240 | 172.3 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 327.5 | 464.634 | 2,152.2 | 12.49x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `serial_1t` | 1 | 10 | 256 | 12,800 | 46.9 | 2.096 | 477,066.2 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `rayon_mt` | 16 | 10 | 256 | 12,800 | 46.9 | 0.270 | 3,705,487.8 | 7.77x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `serial_1t` | 1 | 50 | 256 | 12,800 | 16.8 | 1180.101 | 847.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 16.8 | 98.220 | 10,181.3 | 12.02x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `serial_1t` | 1 | 50 | 256 | 2,390 | 41.1 | 6279.396 | 159.3 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 41.1 | 527.700 | 1,895.0 | 11.90x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `serial_1t` | 1 | 50 | 256 | 12,800 | 47.5 | 0.867 | 1,153,779.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 47.5 | 0.109 | 9,187,363.4 | 7.96x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `serial_1t` | 1 | 50 | 256 | 12,800 | 0.0 | 0.619 | 1,614,878.9 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 0.0 | 0.064 | 15,512,349.9 | 9.61x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 50 | 256 | 12,800 | 0.0 | 0.240 | 4,164,110.2 | 2.58x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window` | `serial_1t` | 1 | 50 | 256 | 12,800 | 12.8 | 848.941 | 1,177.9 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 12.8 | 70.753 | 14,133.8 | 12.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `serial_1t` | 1 | 50 | 256 | 1,218 | 60.8 | 12316.392 | 81.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 60.8 | 1065.708 | 938.3 | 11.56x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `serial_1t` | 1 | 50 | 256 | 12,800 | 0.0 | 0.258 | 3,871,308.0 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 0.0 | 0.039 | 25,558,595.1 | 6.60x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 50 | 256 | 12,800 | 0.0 | 0.129 | 7,773,084.2 | 2.01x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-CALIB` | `window` | `serial_1t` | 1 | 50 | 256 | 12,800 | 16.9 | 430.015 | 2,325.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 16.9 | 37.400 | 26,738.1 | 11.50x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `serial_1t` | 1 | 50 | 256 | 5,638 | 43.0 | 2660.787 | 375.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 43.0 | 221.719 | 4,510.2 | 12.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `serial_1t` | 1 | 50 | 256 | 12,800 | 51.4 | 691.966 | 1,445.2 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 51.4 | 58.189 | 17,185.5 | 11.89x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `serial_1t` | 1 | 50 | 256 | 2,692 | 350.2 | 5574.612 | 179.4 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 350.2 | 455.516 | 2,195.3 | 12.24x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `serial_1t` | 1 | 50 | 256 | 12,800 | 55.8 | 2.301 | 434,585.0 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `rayon_mt` | 16 | 50 | 256 | 12,800 | 55.8 | 0.274 | 3,648,848.5 | 8.40x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `serial_1t` | 1 | 100 | 256 | 12,800 | 22.3 | 1331.174 | 751.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 22.3 | 110.977 | 9,010.9 | 11.99x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `serial_1t` | 1 | 100 | 256 | 2,272 | 41.9 | 6602.903 | 151.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 41.9 | 563.740 | 1,773.9 | 11.71x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `serial_1t` | 1 | 100 | 256 | 12,800 | 58.5 | 0.859 | 1,164,589.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 58.5 | 0.109 | 9,148,555.4 | 7.86x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `serial_1t` | 1 | 100 | 256 | 12,800 | 0.0 | 0.635 | 1,574,183.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 0.0 | 0.061 | 16,357,639.3 | 10.39x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 100 | 256 | 12,800 | 0.0 | 0.155 | 6,440,715.0 | 4.09x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window` | `serial_1t` | 1 | 100 | 256 | 12,800 | 13.2 | 848.284 | 1,178.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 13.2 | 70.160 | 14,253.1 | 12.09x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `serial_1t` | 1 | 100 | 256 | 1,185 | 64.2 | 12661.340 | 79.0 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 64.2 | 1063.192 | 940.6 | 11.91x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `serial_1t` | 1 | 100 | 256 | 12,800 | 0.0 | 0.270 | 3,703,300.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 0.0 | 0.034 | 29,057,229.1 | 7.85x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 100 | 256 | 12,800 | 0.0 | 0.135 | 7,403,859.7 | 2.00x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-CALIB` | `window` | `serial_1t` | 1 | 100 | 256 | 12,800 | 16.7 | 431.891 | 2,315.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 16.7 | 37.172 | 26,902.0 | 11.62x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `serial_1t` | 1 | 100 | 256 | 5,600 | 42.6 | 2679.547 | 373.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 42.6 | 226.038 | 4,424.0 | 11.85x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `serial_1t` | 1 | 100 | 256 | 12,800 | 72.3 | 690.848 | 1,447.5 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 72.3 | 58.000 | 17,241.4 | 11.91x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `serial_1t` | 1 | 100 | 256 | 2,696 | 320.4 | 5563.991 | 179.7 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 320.4 | 455.364 | 2,196.0 | 12.22x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `serial_1t` | 1 | 100 | 256 | 12,800 | 56.5 | 2.332 | 428,907.3 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `rayon_mt` | 16 | 100 | 256 | 12,800 | 56.5 | 0.280 | 3,570,605.7 | 8.32x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `serial_1t` | 1 | 500 | 256 | 12,800 | 15.8 | 1337.385 | 747.7 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `window` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 15.8 | 111.239 | 8,989.6 | 12.02x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `serial_1t` | 1 | 500 | 256 | 2,250 | 39.1 | 6670.483 | 149.9 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `philly` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 39.1 | 558.549 | 1,790.4 | 11.94x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `serial_1t` | 1 | 500 | 256 | 12,800 | 57.1 | 0.864 | 1,157,115.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CROSS` | `online_incremental` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 57.1 | 0.111 | 9,011,114.6 | 7.79x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `serial_1t` | 1 | 500 | 256 | 12,800 | 0.0 | 0.647 | 1,545,839.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `online_incremental` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 0.0 | 0.068 | 14,688,517.4 | 9.50x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 500 | 256 | 12,800 | 0.0 | 0.175 | 5,713,678.6 | 3.70x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window` | `serial_1t` | 1 | 500 | 256 | 12,800 | 12.9 | 850.044 | 1,176.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `window` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 12.9 | 69.151 | 14,461.0 | 12.29x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `serial_1t` | 1 | 500 | 256 | 1,207 | 62.0 | 12427.529 | 80.5 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-FX` | `philly` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 62.0 | 1051.789 | 950.8 | 11.82x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `serial_1t` | 1 | 500 | 256 | 12,800 | 0.0 | 0.266 | 3,761,944.2 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `online_incremental` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 0.0 | 0.033 | 29,987,114.9 | 7.97x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 500 | 256 | 12,800 | 0.0 | 0.130 | 7,708,902.2 | 2.05x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-CALIB` | `window` | `serial_1t` | 1 | 500 | 256 | 12,800 | 16.4 | 429.482 | 2,328.4 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `window` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 16.4 | 36.001 | 27,776.7 | 11.93x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `serial_1t` | 1 | 500 | 256 | 5,639 | 42.3 | 2660.737 | 375.8 | 1.00x | `cpu` | 0 |
| `LRA` | `Q-CALIB` | `philly` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 42.3 | 221.495 | 4,514.8 | 12.01x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `serial_1t` | 1 | 500 | 256 | 12,800 | 47.6 | 690.147 | 1,449.0 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `window` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 47.6 | 57.523 | 17,384.4 | 12.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `serial_1t` | 1 | 500 | 256 | 2,683 | 288.9 | 5591.242 | 178.9 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `philly` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 288.9 | 470.604 | 2,124.9 | 11.88x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `serial_1t` | 1 | 500 | 256 | 12,800 | 47.3 | 2.182 | 458,320.6 | 1.00x | `cpu` | 0 |
| `LIA` | `Q-SPLIT` | `online_incremental` | `rayon_mt` | 16 | 500 | 256 | 12,800 | 47.3 | 0.279 | 3,587,256.9 | 7.83x | `cpu` | 0 |
| `NRA` | `Q-ENERGY` | `nra` | `serial_1t` | 1 | 10 | 16 | 400 | 48.9 | 625.261 | 1,599.3 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-ENERGY` | `nra` | `rayon_mt` | 16 | 10 | 16 | 400 | 48.9 | 78.817 | 12,687.6 | 7.93x | `cpu` | 0 |
| `NRA` | `Q-ENERGY` | `nra_collapse` | `serial_1t` | 1 | 10 | 16 | 292 | 79274.8 | 51513.833 | 19.4 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-ENERGY` | `nra_collapse` | `rayon_mt` | 16 | 10 | 16 | 400 | 79274.8 | 4163.143 | 240.2 | 12.37x | `cpu` | 0 |
| `NRA` | `Q-CIRCLE` | `nra` | `serial_1t` | 1 | 10 | 16 | 400 | 34.8 | 495.814 | 2,016.9 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-CIRCLE` | `nra` | `rayon_mt` | 16 | 10 | 16 | 400 | 34.8 | 39.777 | 25,140.2 | 12.46x | `cpu` | 0 |
| `NRA` | `Q-CIRCLE` | `nra_collapse` | `serial_1t` | 1 | 10 | 16 | 400 | 438369.4 | 12490.966 | 80.1 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-CIRCLE` | `nra_collapse` | `rayon_mt` | 16 | 10 | 16 | 400 | 438369.4 | 1117.151 | 895.1 | 11.18x | `cpu` | 0 |
| `NRA` | `Q-AMM` | `nra` | `serial_1t` | 1 | 10 | 16 | 400 | 32.2 | 707.679 | 1,413.1 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-AMM` | `nra` | `rayon_mt` | 16 | 10 | 16 | 400 | 32.2 | 76.739 | 13,031.2 | 9.22x | `cpu` | 0 |
| `NRA` | `Q-COLLINEAR` | `nra` | `serial_1t` | 1 | 10 | 16 | 400 | 22.7 | 906.722 | 1,102.9 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-COLLINEAR` | `nra` | `rayon_mt` | 16 | 10 | 16 | 400 | 22.7 | 73.199 | 13,661.4 | 12.39x | `cpu` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `exact_sturm` | `serial_1t` | 1 | 1 | 1 | 4,096 | 0.0 | 12.499 | 80,003.9 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `exact_sturm` | `rayon_mt` | 16 | 1 | 1 | 4,096 | 0.0 | 0.963 | 1,038,493.2 | 12.98x | `cpu` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `filter_nra` | `serial_1t` | 1 | 1 | 1 | 4,096 | 0.0 | 42.040 | 23,786.8 | 1.00x | `cpu` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `filter_nra` | `gpu_batch` | 1 | 1 | 1 | 4,096 | 0.0 | 4.515 | 221,484.3 | 9.31x | `none (CpuSimBackend)` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 10 | 64 | 1,280 | 0.0 | 147.990 | 6,757.2 | 0.01x | `Tesla T4` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 10 | 64 | 1,280 | 0.0 | 0.601 | 1,663,936.8 | 0.93x | `Tesla T4` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 50 | 64 | 1,280 | 0.0 | 0.736 | 1,359,102.5 | 1.22x | `Tesla T4` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 50 | 64 | 1,280 | 0.0 | 0.704 | 1,421,063.3 | 0.74x | `Tesla T4` | 0 |
| `LRA` | `Q-FX` | `window_helly_gpu` | `gpu_batch` | 1 | 100 | 64 | 1,280 | 0.0 | 0.923 | 1,083,811.7 | 2.00x | `Tesla T4` | 0 |
| `LRA` | `Q-CALIB` | `window_helly_gpu` | `gpu_batch` | 1 | 100 | 64 | 1,280 | 0.0 | 0.603 | 1,657,127.4 | 0.90x | `Tesla T4` | 0 |
| `NRA` | `Q-BARRIER-BATCH` | `filter_nra` | `gpu_batch` | 1 | 1 | 1 | 1,280 | 0.0 | 13.698 | 73,002.2 | 10.05x | `Tesla T4` | 0 |
