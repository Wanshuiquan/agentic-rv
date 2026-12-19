# DuckDB SQL 后端（`crv-sql`）正确性与性能对比报告

- **DuckDB 版本**: `v2.0.1`（运行基准时 `duckdb = "1.4.4"` 解析为 `libduckdb-sys v1.20001.0`，随后 `crv-sql/Cargo.toml` 固定为 `duckdb = "1.20001.0"` 并保持同一 `libduckdb-sys v1.20001.0`；`SELECT version()` 返回 `v2.0.1`）
- **Profile**: `full`
- **Git Commit**: `0d730655777fd890aee085dd2400072d4fcf24a3`（`git_dirty=true`）
- **源码树哈希 (`source_tree_sha256`)**: `4f96c29bddc5b64a63be028d651e2feaa585a79d48b9a79ac59690d63ef023fa`（`137` 个源文件，`runtime_matches_build_source=true`）
- **硬件与工具链**: `AMD Ryzen 9 5950X 16-Core Processor`（32 逻辑核心，`32,760,224 KiB` RAM），`rustc 1.100.1`，`Verus 0.2026.09.20.aef82ed`，`lean4:v4.36.0`，`Z3 4.17.0`
- **总不一致数 (`total_mismatches`)**: **`0`**（5 张 CSV 共 **160** 行，`all_passed=true`）

> **执行计划分层说明（透明归因）**：为区分严格对照与工程化重写，本报告明确区分三层实现：
> 1. **`Reference`（逐字 `CrvBlock7` 关系代数）**：严格对应 `formalization/crv-lean/CrvBlock7/{Relational,Operators,Lowering}.lean` 的集合差/交/并、`shift` 与 `guarded`（先 `anchors EXCEPT bad` 再投影 `witness`）。
> 2. **`Optimized` Layer 1（`lowering.rs`）**：通用关系守卫 `ExAdom^k` / `Conj` 融合与纯布尔（`Atom`/`Neg`/`Conj`/`Disj`/`Tp`）`WHERE` 下推，同时覆盖 `ScaledHugeInt` 与 `ExactBigArith`，消除无谓的 `ctx × adom^k` 与 `ctx × ticks`。
> 3. **`Optimized` Layers 2–3（`opt_plan.rs`，仅限 `ScaledHugeInt`）**：将通用 1D 凸区间 / 点排除 / 整数同余 / 偶次平方双射（`w = r²`）过去窗口（`Q-CALIB`、`Q-FX`、`Q-SPLIT`、`Q-ENERGY`、`Q-CIRCLE`）及 1D 半直线 `ExR(Since(I, p(z), q(z)))` 窗口（`Q-CROSS`）下推为顺序感知的 SQL 窗口与 `tie_safe_past_window`（`RANGE BETWEEN ... 1 PRECEDING` + 同时间戳前缀 `ROWS`），类比 `CrvBlock2`/`CrvBlock5` Helly 规则到 SQL 的编译优化。`ExactBigArith` 与 `Reference` 均不依赖 Layers 2–3。

---

## 1. 正确性对拍（`sql_correctness_parity.csv`，56 行，0 不一致）

| Suite | 行数 | 覆盖规模 | Z3 校验 | 预期匹配 | 总不一致 |
|---|---:|---:|---:|---:|---:|
| `manifest_core` | 35 | 22 条有效 `core` 策略 × 35 条微轨迹（64 判定点） | 64/64 | 64/64 | 0 |
| `manifest_core_error` | 5 | `P2.4a`–`P2.4d` 4 条诊断策略 | 4/4 | 1/1 拒绝 + 4/4 判定 | 0 |
| `suite2_sanity` | 8 | 4 条策略（LRA+LIA）× 8 条轨迹（25 判定点） | N/A | 25/25 | 0 |
| `suite3_nra_sanity` | 6 | `Q-ENERGY`、`Q-CIRCLE`（各 2 条轨迹，共 12 点）+ 2 条显式跳过 | N/A | 12/12 | 0 |
| `rq4_extreme_arith` | 2 | `P2.3` × 10k / 50k 极端位宽与素数分母轨迹（60,000 事件） | N/A | 与 `crv-core` 逐点一致 | 0 |

关键诊断与算术分层明细：

- **`P2.4a`（`z*z = 2`）**：`crv-core::compile_lra` 拒绝（`NonAffineProduct`），`CrvBlock7.compileReal` 自动路由至 `nraSQL`（`backend=nra`），DuckDB `Reference` 与 `Optimized`（`scaled_hugeint`）与 `compile_nra` 及 Z3 `(set-logic NRA)` 一致（1/1，0 不一致）。
- **`P2.4b`（负区间 `[-1,-1]`）**：`compile_real` 返回 `Err`，`lra_sql` 返回 `Err(malformed formula: interval or rational constant is not well-formed)`，拒绝正确。
- **`P2.4c`（无界未来 `[0,∞)`）**：`crv-core::compile_lra` 因无局部视界拒绝（`UnboundedHorizon`），`CrvBlock7.compileReal` 按 §6.1 在完整有限轨迹上通过 `lraSQL` 接受，Z3 1/1，0 不一致。
- **`P2.4d`（未守卫活动域）**：`crv-core::compile_lra` 拒绝（`UnguardedAdom`），`CrvBlock7.compileReal` 按 §6.1 在完整有限轨迹（`p3_3c_rel_7.json` 与空 `adom` 的 `p3_3_unit_empty.json`）上通过 `lraSQL` 接受，Z3 2/2，0 不一致。
- **`suite3_nra_sanity` 分层现象**：`Q-ENERGY`（编译 `79.35 ms`）与 `Q-CIRCLE`（编译 `447.54 ms`）的 `Reference` 路径因 `rqc_collapse_core` 合成界超过 `i128::MAX` 走 `exact_big_arith`，`Optimized` 路径直接检查原式 `orig` 静态界（`BigInt <= i128::MAX`）走 `scaled_hugeint`，两者与 `crv-core::compile_nra` 及 `expected_verdicts` 全部 0 不一致。
- **显式跳过项**：`Q-AMM`（`compile_nra` 仅 `0.05 ms`，但 `compile_real`/`rqc_collapse_core` 在 3 变量 4 次多项式 `Pool(a,b,c)` 上超过 10 分钟未完成折叠，已显式记录）；`Q-COLLINEAR`（2 量词 NRA 模板展开爆炸，已显式记录）。
- **RQ4 大位宽/混合素数分母（自动触发 `exact_big_arith`）**：
  - `p2_3_extreme_i128_10k.jsonl`（10,000 事件）：自动选择 `exact_big_arith`，`load=37.87 ms`，`query=5.87 ms`，0 不一致。
  - `p2_3_mixed_primes_50k.jsonl`（50,000 事件）：自动选择 `exact_big_arith`，`load=63.06 ms`，`query=12.70 ms`，0 不一致。

---

## 2. 执行计划消融（`sql_plan_ablation.csv`：`Q-CROSS`，`ExR` over `Since_[0,10]`，16 行）

| n | 引擎 | 模式 | Load 中位 (ms) | Query 中位 (ms) | Total 中位 (ms) | IQR (ms) | 事件/s | 不一致 |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 16 | `crv_parallel_online` | `online` | 0.0000 | 0.0154 | 0.0154 | 0.0004 | 1,040,650.4 | 0 |
| 16 | `crv_core_ctra` | `window_ctra` | 0.0000 | 2.5830 | 2.5830 | 0.0200 | 6,194.4 | 0 |
| 16 | `crv_sql_duckdb_reference` | `reference` | 3.2923 | 129.8524 | 133.1448 | 0.3814 | 120.2 | 0 |
| 16 | `crv_sql_duckdb_optimized` | `optimized` | 3.0205 | 12.0672 | 15.0856 | 0.0335 | 1,060.6 | 0 |
| 64 | `crv_parallel_online` | `online` | 0.0000 | 0.0504 | 0.0504 | 0.0003 | 1,269,589.4 | 0 |
| 64 | `crv_core_ctra` | `window_ctra` | 0.0000 | 15.6014 | 15.6014 | 0.0199 | 4,102.2 | 0 |
| 64 | `crv_sql_duckdb_reference` | `reference` | 3.5244 | 351.1303 | 354.6512 | 0.7977 | 180.5 | 0 |
| 64 | `crv_sql_duckdb_optimized` | `optimized` | 3.1608 | 14.1255 | 17.2870 | 0.1012 | 3,702.2 | 0 |
| 128 | `crv_parallel_online` | `online` | 0.0000 | 0.0993 | 0.0993 | 0.0006 | 1,289,672.5 | 0 |
| 128 | `crv_core_ctra` | `window_ctra` | 0.0000 | 33.7968 | 33.7968 | 0.1186 | 3,787.3 | 0 |
| 128 | `crv_sql_duckdb_reference` | `reference` | 3.7349 | 1,291.8672 | 1,295.6276 | 36.8531 | 98.8 | 0 |
| 128 | `crv_sql_duckdb_optimized` | `optimized` | 3.3677 | 14.6104 | 17.9776 | 0.0573 | 7,120.0 | 0 |
| 256 | `crv_parallel_online` | `online` | 0.0000 | 0.1999 | 0.1999 | 0.0015 | 1,280,384.1 | 0 |
| 256 | `crv_core_ctra` | `window_ctra` | 0.0000 | 67.5218 | 67.5218 | 0.0916 | 3,791.4 | 0 |
| 256 | `crv_sql_duckdb_reference` | `reference` | 4.1879 | 7,411.7171 | 7,415.9051 | 29.0934 | 34.5 | 0 |
| 256 | `crv_sql_duckdb_optimized` | `optimized` | 3.7504 | 15.6798 | 19.4344 | 0.0221 | 13,172.5 | 0 |

在 `n=256` 处：
- `DuckDB(Optimized)`（`19.4344 ms`）相对 `DuckDB(Reference)`（`7,415.9051 ms`）加速 **`381.6x`**，且相对 `crv-core` 逐窗 `CTRA`（`67.5218 ms`）快 **`3.47x`**；
- 但专用在线 `crv-parallel`（`DynamicSharedSince`，`0.1999 ms`）仍比 `DuckDB(Optimized)` 快 **`97.2x`**。
- 此外，修复前 `Optimized`（未加入 Layers 1–3）因 `ctx_d = adom^d` 膨胀，在 `Q-CROSS n=256` 上耗时 `632.64 ms`、在 `Q-CALIB 10k` 上占用 ~10.5 GiB RAM 且超时。

---

## 3. 整批回放扩展性（`sql_scale_batch_vs_rust.csv`，68 行，全部 `scaled_hugeint`，0 不一致）

| Policy | Logic | n | 引擎 | 线程 | w/t | Compile (ms) | Load (ms) | Query (ms) | Total 中位 (ms) | IQR (ms) | 事件/s | 不一致 |
|---|---|---:|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `Q-CALIB` | LRA | 10,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.0443 | — | — | 31.0499 | 0.1001 | 322,062.6 | 0 |
| `Q-CALIB` | LRA | 10,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.0443 | — | — | 4.4581 | 0.0456 | 2,243,124.2 | 0 |
| `Q-CALIB` | LRA | 10,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.2289 | 67.5591 | 39.3821 | 107.1359 | 0.7318 | 93,339.4 | 0 |
| `Q-CALIB` | LRA | 10,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.2289 | 69.7154 | 28.5549 | 99.0843 | 2.1177 | 100,924.2 | 0 |
| `Q-CALIB` | LRA | 1,000* | `crv_core_ctra_1t_prefix1k` | 1 | 0/1 | 0.0352 | — | — | 57,342.3689 | 0.0000 | 17.4 | 0 |
| `Q-CALIB` | LRA | 50,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.0443 | — | — | 173.1215 | 2.8526 | 288,814.5 | 0 |
| `Q-CALIB` | LRA | 50,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.0443 | — | — | 17.6541 | 2.2899 | 2,832,198.2 | 0 |
| `Q-CALIB` | LRA | 50,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.2289 | 343.2485 | 214.4615 | 558.6871 | 3.3182 | 89,495.5 | 0 |
| `Q-CALIB` | LRA | 50,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.2289 | 348.6212 | 84.3710 | 432.6321 | 9.0234 | 115,571.6 | 0 |
| `Q-CALIB` | LRA | 100,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.0443 | — | — | 331.6376 | 1.1815 | 301,533.9 | 0 |
| `Q-CALIB` | LRA | 100,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.0443 | — | — | 36.5691 | 4.4815 | 2,734,549.6 | 0 |
| `Q-CALIB` | LRA | 100,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.2289 | 682.6173 | 467.6956 | 1,150.7370 | 5.7067 | 86,900.8 | 0 |
| `Q-CALIB` | LRA | 100,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.2289 | 696.0453 | 170.8843 | 866.5391 | 13.3835 | 115,401.6 | 0 |
| `Q-FX` | LRA | 10,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.0372 | — | — | 23.6882 | 0.0510 | 422,150.2 | 0 |
| `Q-FX` | LRA | 10,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.0372 | — | — | 2.9108 | 0.1593 | 3,435,513.5 | 0 |
| `Q-FX` | LRA | 10,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.1196 | 48.1136 | 40.3390 | 88.4241 | 0.4518 | 113,091.3 | 0 |
| `Q-FX` | LRA | 10,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.1196 | 49.9583 | 28.6550 | 78.4474 | 1.9804 | 127,474.0 | 0 |
| `Q-FX` | LRA | 10,000 | `crv_core_ctra_1t` | 1 | 3/10 | 0.3813 | — | — | 2,424.3179 | 5.6525 | 4,124.9 | 0 |
| `Q-FX` | LRA | 50,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.0372 | — | — | 123.5319 | 0.8757 | 404,753.9 | 0 |
| `Q-FX` | LRA | 50,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.0372 | — | — | 9.5046 | 2.3716 | 5,260,596.8 | 0 |
| `Q-FX` | LRA | 50,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.1196 | 245.4431 | 208.6040 | 454.1781 | 1.8887 | 110,089.0 | 0 |
| `Q-FX` | LRA | 50,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.1196 | 251.2655 | 92.1578 | 342.3521 | 11.3486 | 146,048.5 | 0 |
| `Q-FX` | LRA | 50,000 | `crv_core_ctra_1t` | 1 | 1/3 | 0.3813 | — | — | 12,265.7399 | 116.3699 | 4,076.4 | 0 |
| `Q-FX` | LRA | 100,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.0372 | — | — | 254.9124 | 0.8314 | 392,291.6 | 0 |
| `Q-FX` | LRA | 100,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.0372 | — | — | 24.8148 | 5.9633 | 4,029,857.6 | 0 |
| `Q-FX` | LRA | 100,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.1196 | 511.0122 | 457.2348 | 967.3418 | 3.5172 | 103,376.1 | 0 |
| `Q-FX` | LRA | 100,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.1196 | 517.7057 | 188.1231 | 705.8377 | 19.4889 | 141,675.6 | 0 |
| `Q-FX` | LRA | 1,000* | `crv_core_ctra_1t_prefix1k` | 1 | 3/10 | 0.3813 | — | — | 248.3897 | 0.7414 | 4,025.9 | 0 |
| `Q-CROSS` | LRA | 10,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.7450 | — | — | 7.6578 | 0.0117 | 1,305,863.0 | 0 |
| `Q-CROSS` | LRA | 10,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.7450 | — | — | 1.0794 | 0.0969 | 9,264,710.9 | 0 |
| `Q-CROSS` | LRA | 10,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.7777 | 34.0173 | 71.6316 | 105.6174 | 2.7242 | 94,681.4 | 0 |
| `Q-CROSS` | LRA | 10,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.7777 | 37.3981 | 48.6359 | 86.6836 | 2.8670 | 115,362.0 | 0 |
| `Q-CROSS` | LRA | 10,000 | `crv_core_ctra_1t` | 1 | 3/10 | 0.0222 | — | — | 2,630.1455 | 50.6520 | 3,802.1 | 0 |
| `Q-CROSS` | LRA | 50,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.7450 | — | — | 39.6755 | 0.2588 | 1,260,222.5 | 0 |
| `Q-CROSS` | LRA | 50,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.7450 | — | — | 4.8795 | 0.1241 | 10,246,968.3 | 0 |
| `Q-CROSS` | LRA | 50,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.7777 | 170.7452 | 301.9684 | 472.8088 | 0.5688 | 105,751.0 | 0 |
| `Q-CROSS` | LRA | 50,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.7777 | 177.8213 | 121.2249 | 305.3051 | 10.8844 | 163,770.6 | 0 |
| `Q-CROSS` | LRA | 50,000 | `crv_core_ctra_1t` | 1 | 1/3 | 0.0222 | — | — | 13,669.2371 | 198.3433 | 3,657.8 | 0 |
| `Q-CROSS` | LRA | 100,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.7450 | — | — | 83.5796 | 0.2059 | 1,196,463.7 | 0 |
| `Q-CROSS` | LRA | 100,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.7450 | — | — | 10.2964 | 0.4668 | 9,712,142.8 | 0 |
| `Q-CROSS` | LRA | 100,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.7777 | 351.2407 | 544.9512 | 896.0923 | 1.1877 | 111,595.6 | 0 |
| `Q-CROSS` | LRA | 100,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.7777 | 364.4537 | 197.2079 | 572.7424 | 15.7168 | 174,598.6 | 0 |
| `Q-CROSS` | LRA | 1,000* | `crv_core_ctra_1t_prefix1k` | 1 | 3/10 | 0.0222 | — | — | 260.2595 | 0.7354 | 3,842.3 | 0 |
| `Q-SPLIT` | LIA | 10,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.2518 | — | — | 29.5958 | 0.3835 | 337,885.5 | 0 |
| `Q-SPLIT` | LIA | 10,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.2518 | — | — | 3.5816 | 0.2787 | 2,792,041.6 | 0 |
| `Q-SPLIT` | LIA | 10,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 0.3189 | 39.8646 | 2,795.9018 | 2,835.9600 | 5.5801 | 3,526.1 | 0 |
| `Q-SPLIT` | LIA | 10,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 0.3189 | 41.4053 | 2,281.0070 | 2,322.8434 | 238.9585 | 4,305.1 | 0 |
| `Q-SPLIT` | LIA | 10,000 | `crv_core_ctra_1t` | 1 | 3/10 | 0.3664 | — | — | 2,886.2232 | 16.3045 | 3,464.7 | 0 |
| `Q-SPLIT` | LIA | 50,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.2518 | — | — | 152.9754 | 0.5207 | 326,849.9 | 0 |
| `Q-SPLIT` | LIA | 50,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.2518 | — | — | 15.8767 | 0.9551 | 3,149,262.9 | 0 |
| `Q-SPLIT` | LIA | 50,000 | `crv_sql_duckdb_opt_1t` | 1 | 1/3 | 0.3189 | 203.9845 | 15,955.3481 | 16,158.6345 | 297.4417 | 3,094.3 | 0 |
| `Q-SPLIT` | LIA | 50,000 | `crv_sql_duckdb_opt_16t` | 16 | 1/3 | 0.3189 | 211.6892 | 6,528.0645 | 6,739.4826 | 194.1742 | 7,419.0 | 0 |
| `Q-SPLIT` | LIA | 1,000* | `crv_core_ctra_1t_prefix1k` | 1 | 3/10 | 0.3664 | — | — | 298.6629 | 0.4218 | 3,348.3 | 0 |
| `Q-SPLIT` | LIA | 100,000 | `crv_parallel_online_1t` | 1 | 3/10 | 0.2518 | — | — | 308.1977 | 0.8119 | 324,467.1 | 0 |
| `Q-SPLIT` | LIA | 100,000 | `crv_parallel_chunked_16t` | 16 | 3/10 | 0.2518 | — | — | 30.8286 | 0.5368 | 3,243,742.6 | 0 |
| `Q-SPLIT` | LIA | 100,000 | `crv_sql_duckdb_opt_1t` | 1 | 0/1 | 0.3189 | 440.0539 | 27,327.0345 | 27,767.0887 | 0.0000 | 3,601.4 | 0 |
| `Q-SPLIT` | LIA | 100,000 | `crv_sql_duckdb_opt_16t` | 16 | 1/3 | 0.3189 | 432.6338 | 10,849.6573 | 11,280.7732 | 116.9755 | 8,864.6 | 0 |
| `Q-SPLIT` | LIA | 1,000* | `crv_core_ctra_1t_prefix1k` | 1 | 3/10 | 0.3664 | — | — | 296.2170 | 0.9098 | 3,375.9 | 0 |
| `Q-ENERGY` | NRA | 10,000 | `crv_core_ctra_1t` | 1 | 3/10 | 1.1335 | — | — | 7,277.5387 | 5.6181 | 1,374.1 | 0 |
| `Q-ENERGY` | NRA | 10,000 | `crv_core_nra_chunked_16t` | 16 | 3/10 | 1.1335 | — | — | 603.5207 | 10.4149 | 16,569.4 | 0 |
| `Q-ENERGY` | NRA | 10,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 82.7618 | 42.3651 | 29.1882 | 71.5522 | 0.4664 | 139,758.1 | 0 |
| `Q-ENERGY` | NRA | 10,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 82.7618 | 44.2117 | 23.8433 | 68.1430 | 1.5372 | 146,750.2 | 0 |
| `Q-CIRCLE` | NRA | 10,000 | `crv_core_ctra_1t` | 1 | 3/10 | 0.0409 | — | — | 7,161.2728 | 42.1794 | 1,396.4 | 0 |
| `Q-CIRCLE` | NRA | 10,000 | `crv_core_nra_chunked_16t` | 16 | 3/10 | 0.0409 | — | — | 618.8622 | 12.8005 | 16,158.7 | 0 |
| `Q-CIRCLE` | NRA | 10,000 | `crv_sql_duckdb_opt_1t` | 1 | 3/10 | 459.5264 | 39.2501 | 38.4791 | 77.8254 | 0.4991 | 128,492.8 | 0 |
| `Q-CIRCLE` | NRA | 10,000 | `crv_sql_duckdb_opt_16t` | 16 | 3/10 | 459.5264 | 40.9318 | 26.2108 | 67.0867 | 1.3801 | 149,060.8 | 0 |

> `*` `crv_core_ctra_1t_prefix1k` 表示因 1,000 事件实测推算全量超过 15s 上限，故按实测 `n=1,000` 单独记录（CSV 中 `Q-CALIB` 50k/100k 各另有对应 1k 实测行，共 68 行；`Q-CALIB` 1k 实测耗时 `56.2–57.4 s`，全量 100k 估算约 `5,619 s`）。
> `Q-ENERGY` 与 `Q-CIRCLE` 10k 均在 `opt_plan.rs` Layer 2（偶次平方双射 `w = r²` + `ScaledHugeInt`）下取得 **~107x** 相对 `crv-core` 逐窗 NRA `CTRA` 的整批加速，且比 16T 分片 NRA `CTRA` 快 **`8.86x` / `9.22x`**；代价是 DuckDB `compile_ms` 分别为 `82.76 ms` / `459.53 ms`（一次性编译，跨轨迹摊销）。
> 在 100k 事件下，DuckDB `16T` 相对 `1T` 的总耗时加速比为：`Q-CALIB` `1.33x`（受 `load=696 ms` 主导）、`Q-FX` `1.37x`（`load=518 ms`）、`Q-CROSS` `1.56x`（`load=364 ms`）、`Q-SPLIT` `2.46x`（`query=10.85 s` 主导）；相对专用 `crv_parallel_chunked_16t` 仍慢 **`23.7x`（`Q-CALIB`）至 `365.9x`（`Q-SPLIT`）**，相对 `crv_parallel_online_1t` 慢 **`2.61x` 至 `36.6x`**。

---

## 4. 在线即时 Rust vs DuckDB 微批流式（`sql_streaming_microbatch.csv`，12 行，0 不一致）

| Policy | 引擎 | B | 评测事件数 | 批计算 p50 (μs) | 批计算 p99 (μs) | 摊销 (μs/ev) | 吞吐 (ev/s) | 含等待 p99 @1kHz (μs) | 含等待 p99 @10kHz (μs) | RSSΔ (MiB) | 不一致 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Q-CALIB` | `crv_parallel_immediate_1t` | 1 | 9,872 | 3.11 | 3.39 | 3.13 | 319,679.4 | 3.39 | 3.39 | +0.16 | 0 |
| `Q-CALIB` | `duckdb_stream_1t` | 1 | 2,048 | 11,173.51 | 11,695.47 | 11,207.47 | 89.2 | 11,695.47 | 11,695.47 | +9.80 | 0 |
| `Q-CALIB` | `duckdb_stream_1t` | 16 | 10,000 | 15,277.22 | 15,777.20 | 951.57 | 1,050.9 | 30,777.20 | 17,277.20 | -2.71 | 0 |
| `Q-CALIB` | `duckdb_stream_1t` | 64 | 10,000 | 28,357.31 | 29,410.65 | 442.99 | 2,257.4 | 92,410.65 | 35,710.65 | +6.72 | 0 |
| `Q-CALIB` | `duckdb_stream_1t` | 256 | 10,000 | 77,230.30 | 80,219.61 | 301.25 | 3,319.5 | 335,219.61 | 105,719.61 | +11.25 | 0 |
| `Q-CALIB` | `duckdb_stream_1t` | 1,024 | 10,000 | 265,432.96 | 270,507.24 | 258.99 | 3,861.1 | 1,293,507.24 | 372,807.24 | +10.95 | 0 |
| `Q-SPLIT` | `crv_parallel_immediate_1t` | 1 | 9,872 | 2.91 | 3.11 | 2.93 | 341,547.3 | 3.11 | 3.11 | 0.00 | 0 |
| `Q-SPLIT` | `duckdb_stream_1t` | 1 | 2,048 | 145,158.19 | 155,742.53 | 145,446.01 | 6.9 | 155,742.53 | 155,742.53 | +31.31 | 0 |
| `Q-SPLIT` | `duckdb_stream_1t` | 16 | 10,000 | 151,236.63 | 162,265.17 | 9,537.10 | 104.9 | 177,265.17 | 163,765.17 | +40.15 | 0 |
| `Q-SPLIT` | `duckdb_stream_1t` | 64 | 10,000 | 174,005.73 | 183,016.13 | 2,724.81 | 367.0 | 246,016.13 | 189,316.13 | +40.82 | 0 |
| `Q-SPLIT` | `duckdb_stream_1t` | 256 | 10,000 | 203,669.74 | 226,041.96 | 817.66 | 1,223.0 | 481,041.96 | 251,541.96 | +71.10 | 0 |
| `Q-SPLIT` | `duckdb_stream_1t` | 1,024 | 10,000 | 332,468.10 | 375,020.15 | 333.14 | 3,001.8 | 1,398,020.15 | 477,320.15 | +191.04 | 0 |

> 含等待 p99 模型：`effective_p99 = batch_compute_p99 + (B - 1) / arrival_rate`（1 kHz 为 `1,000 μs/ev`，10 kHz 为 `100 μs/ev`）。
> 内存指标说明：CSV 中 `peak_rss_mib`（`11,959.37 MiB`）为同一进程内 `/proc/self/status` 的生命周期 `VmHWM`（来自阶段 3 的大表运行高峰），不代表单条流式监控器本身占用；各行 `rss_delta_mib` 反映对应流式单元的增量驻留变化。
> 在 `B=1` 即时判定下，DuckDB `p99` 比 `crv-parallel` 高 **`3,450x`（`Q-CALIB`）** 与 **`50,078x`（`Q-SPLIT`）**；在 `B=1,024` 处虽然摊销吞吐升至 `3,002–3,861 ev/s`，但 1 kHz 下端到端含等待 `p99` 飙升至 **`1.29–1.40 s`**。

---

## 5. Dogwood 去重计数消融（`sql_dogwood_ablation.csv`，5,000 事件，`k=64`，`W=100s`，`decision_count=1,418`，`true_count=1,071`，0 不一致）

| 引擎 | B | Total 中位 (ms) | IQR (ms) | 批/判定 p50 (μs) | 批/判定 p99 (μs) | 摊销 (μs/ev) | 吞吐 (ev/s) | 含等待 p99 @1kHz (μs) | 含等待 p99 @10kHz (μs) | 不一致 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `temporal_adapter_unsimplified_exists` | 1 | 426.9363 | 3.5360 | 248.71 | 731.95 | 85.39 | 11,711.3 | 731.95 | 731.95 | 0 |
| `temporal_adapter_simplified` | 1 | 4.7889 | 0.0065 | 0.48 | 0.66 | 0.96 | 1,044,085.0 | 0.66 | 0.66 | 0 |
| `direct_dedup_count_window` | 1 | 1.1276 | 0.0107 | 0.03 | 0.14 | 0.23 | 4,434,326.3 | 0.14 | 0.14 | 0 |
| `duckdb_sql_count_distinct` | 16 | 616.6936 | 0.6120 | 1,961.12 | 2,100.90 | 123.34 | 8,107.8 | 17,100.90 | 3,600.90 | 0 |
| `duckdb_sql_count_distinct` | 64 | 160.2145 | 0.1939 | 2,007.56 | 2,238.71 | 32.04 | 31,208.2 | 65,238.71 | 8,538.71 | 0 |
| `duckdb_sql_count_distinct` | 256 | 44.4117 | 0.4099 | 2,197.80 | 2,421.38 | 8.88 | 112,583.0 | 257,421.38 | 27,921.38 | 0 |
| `duckdb_sql_count_distinct` | 1,024 | 13.8546 | 0.1163 | 2,755.89 | 2,815.81 | 2.77 | 360,890.1 | 1,025,815.81 | 105,115.81 | 0 |
| `duckdb_sql_count_distinct` | 5,000 | 5.0122 | 0.1513 | 5,873.47* | 5,873.47* | 1.00 | 997,573.5 | 5,004,873.47 | 505,773.47 | 0 |

> `*` `B=5,000` 仅含 1 个整批，其 `batch_p50_us` / `batch_p99_us` 取自最后一次 timed 运行（`5.87 ms`，位于 `min=4.92 ms`、`max=5.96 ms` 范围内），而 `median_ms`（`5.01 ms`）为 10 次 timed 运行的中位数。

消融结论严格区分了“公式化简/路由收益”与“数据库并行收益”：
1. 仅将 `∃c. count(...) == c ∧ c ≥ 10` 化简为 `count(...) ≥ 10`，`TemporalAdapter` 即从 `426.94 ms` 降至 `4.79 ms`（**`89.2x`**）；
2. 绕过 AST/映射表直连专用 `DedupCountWindow(100)` 进一步降至 `1.13 ms`（相对未化简 **`378.6x`**、相对化简 `TemporalAdapter` **`4.25x`**）；
3. DuckDB `COUNT(DISTINCT user_id) FILTER (...) OVER (RANGE BETWEEN 100 PRECEDING AND CURRENT ROW)` 在整批 `B=5,000` 下可达 `5.01 ms`（`997.6k ev/s`，仍慢于 `direct_dedup_count_window` **`4.45x`**），而在在线微批 `B=16` 下则受每批固定 SQL 开销拖累至 `616.69 ms`（慢 **`546.9x`**），且 `B >= 64` 时端到端 `p99` 受攒批等待主导。

---

## 6. 综合结论

1. **语义保真度**：全部 5 张 CSV（160 行）均带 `# provenance:` 校验头，`total_mismatches = 0`，`manifest_core` Z3 **64/64** 全匹配，极端 `i128`/素数分母轨迹（10k & 50k）自动切换 `exact_big_arith` 并与 `crv-core` 完全一致。
2. **整批离线与 NRA 分析是 DuckDB SQL 的优势区**：经过 Layers 1–3 优化后，`Q-CROSS n=256` 较原始 `Reference` 提速 **`381.6x`**，`Q-ENERGY`/`Q-CIRCLE` 10k 较逐窗 NRA `CTRA` 提速 **`106.8x` / `106.7x`**，较 16T 分片 NRA `CTRA` 快 **`8.86x` / `9.22x`**；LRA 100k 全量（`Q-CALIB`/`Q-FX`/`Q-CROSS`）可在 `0.57–0.87 s` 内完成（受 `load_ms` 占比 60%–80% 制约）。
3. **在线低延迟与高并发监控仍应由 `crv-parallel` / 专用增量算子主导**：`Q-CALIB`/`Q-SPLIT` 100k 下 `crv_parallel_chunked_16t` 仅需 `30.8–36.6 ms`（`Q-CROSS` `10.3 ms`），即时逐事件 `p99` 仅 `3.11–3.39 μs`，较 DuckDB 微批流式低 3–5 个数量级且无攒批等待延迟。
4. **未覆盖边界**：`Q-AMM`（`rqc_collapse_core` 折叠超时）与 `Q-COLLINEAR`（2 量词模板展开爆炸）已显式跳过；形式化证明（`CrvBlock7`）仅覆盖抽象 `SQL.rows` 语义，不含 SQL 文本生成器与 DuckDB 内核本身。
