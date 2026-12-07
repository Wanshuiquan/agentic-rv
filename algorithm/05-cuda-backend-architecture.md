# 05. CUDA 并行后端架构与移植规范（v1.1 审校修订版）

**状态:** v1.1（已完成 `gpt-6.2-astra` + `gpt-6.2-sol` 交叉审查并落实现行框架与核源码）  
**对齐基线:** [02-parallel-and-online-algorithms.md](02-parallel-and-online-algorithms.md) · [CrvBlock4/DualScan.lean](../formalization/crv-lean/CrvBlock4/DualScan.lean) · [crv-cuda/cuda/crv_cuda_abi.h](../crv-rust/crates/crv-cuda/cuda/crv_cuda_abi.h) · [crv-cuda/cuda/crv_kernels.cu](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu)

---

## 1. 设计目标、安全隔离与精确性契约

在保持核心与编排工作区 6 个 crate（[`crv-core`](../crv-rust/crates/crv-core)、[`crv-parallel`](../crv-rust/crates/crv-parallel)、[`crv-dogwood`](../crv-rust/crates/crv-dogwood)、[`crv-cuda`](../crv-rust/crates/crv-cuda)、[`crv-cli`](../crv-rust/crates/crv-cli)、[`crv-bench`](../crv-rust/crates/crv-bench)）继续启用**无条件 `#![forbid(unsafe_code)]`** 的前提下，额外豁免单一极薄 C ABI 胶水 crate [`crv-cuda-ffi`](../crv-rust/crates/crv-cuda-ffi) 实现同进程直调（仅含 4 个 `extern "C"` 声明与边界调用，禁止业务逻辑），从而将 GPU 并行内核、精确编码校验、多块模拟器与真机 FFI 统一在同一套 ABI 契约上：

1. **卸载范围**：
   - 离线批量双单调扫描（`Since` / 前向 `Until`）与多分区 `PartitionedTrace` 的单次核函数合并启动（Segmented CSR）；
   - 多窗口 Tier-2 Helly 一维实时存在量词规约（分段区间归约树 + 有序排除表二分探测 `[M-8]`）。
2. **输入验证与精确回退严格分离（`[M-1]`）**：
   - **前置输入校验（`Result<_, CudaInputError>`）**：调度器在任何空输入短路、阈值判断、设备检测或回退前，必须用精确有理序先行检验列长匹配、`Interval::is_well_formed()`、各分段内部单调性以及 `CsrTraceBatch` 一致性。畸形或段内乱序输入一律显式返回 `Err(CudaInputError)`，严禁吞错送往要求有序输入的并行 CPU 回退。
   - **可表达/资源回退（`CudaFallbackReason`）**：仅对通过校验的合法输入，在出现 `NonSmallRational`、`CommonDenominatorOverflow`、`ScaledValueOverflow`、`IndexExceedsU32`、`BelowGpuThreshold` 或 `HardwareUnavailable` 时无缝回落至 `crv-parallel` / `crv-core` 精确 CPU 路径，确保 **逐比特一致（Bitwise Verdict Parity）**，严禁使用浮点替代。
3. **同进程 C ABI 与分级校验策略**：
   - 编排与核生成层 Rust 保持 100% Safe Rust；独立 C11/CUDA 头文件 [`crv_cuda_abi.h`](../crv-rust/crates/crv-cuda/cuda/crv_cuda_abi.h) 与核源码 [`crv_kernels.cu`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu) 锁定全部结构体尺寸、对齐和字段偏移（经 Rust `offset_of!` 与 `gcc -std=c11` / `g++ -std=c++17` 双侧 `static_assert` 强制一致）；薄胶水 crate [`crv-cuda-ffi`](../crv-rust/crates/crv-cuda-ffi/src/lib.rs) 通过双模式 `build.rs` 在有 `nvcc` 时静态编译 CUDA 核并链接 `libcudart` 暴露 `CudaHardwareBackend`，在无本地 GPU 环境时编译 C++17 宿主机桩代码（返回 `HardwareUnavailable`）以便无缝回退验证。
   - `CpuSimBackend { block_dim, bounds_mode }` 以可调线程块尺寸 `block_dim`（测试 `3`、`7`、`32` 等跨块边界）逐阶段输出 `StageBuffers { lo_bounds, stop_bounds, scan_bad, scan_good, verdicts }`，同时区分遥测 `ExecutionTarget::{CpuSim, CudaHardware, CpuFallback(reason)}` 与 `num_segments: Option<usize>`（`[M-12]`）。

---

## 2. 定宽精确数值表示（`I128Gpu` 与 `U128Gpu`）

### 2.1 主机端公共分母通分与溢出遥测分离（`[M-3]`、`[m-1]`）

- 公共分母准入域：`L = lcm_k(d_k)` 在 `u128` 范围内用无符号溢出检查计算（若所有正分母均为 `ExactRat::Small`，但 `L > u128::MAX`，准确报告 `CudaFallbackReason::CommonDenominatorOverflow`；若任一值为 `ExactRat::Big`，报告 `CudaFallbackReason::NonSmallRational`）。该准入域宽于 `crv-parallel::offline::try_scale_i128` 的 `i128` 限值（例如 `ts = [1/2^{64}, 1/(2^{63}+1)]` 时 CUDA 打包可无溢出成功，CPU 若走 `try_scale_i128` 则转 `BigRational` 路径）。
- 缩放数值准入域：每个缩放后整数 $T_k = r_k \cdot L$ 必须精确落在 `i128`（含特例 `-(2^{127}) = i128::MIN`）；任何超出 `[-2^{127}, 2^{127}-1]` 的缩放值直接返回 `CudaFallbackReason::ScaledValueOverflow`（`[m-1]`）。
- 多窗口 Helly 数据值域（区间上下界及排除值）使用独立公共分母 $L_z \in [1, 2^{128}-1]$（与时间戳分母 $L_t$ 解耦）。

### 2.2 锁死偏移的 64 位原生肢 C ABI 与无溢出时间差（`[M-9]`、`[M-11]`）

为规避 `__int128` 在 Rust/NVCC 之间的 16 字节对齐差异，设备 SoA 数组拆分为独立 8B 对齐列 `ts_lo: u64*` 与 `ts_hi: i64*`，跨边界参数结构体按以下精确布局在 Rust（`types.rs`）与 C/CUDA（`crv_cuda_abi.h`）双侧静态断言锁定：

| 结构体 | 大小 / 对齐 (B) | 字段精确偏移 (B) 与规范不变量 |
|---|---|---|
| `I128Gpu` / `crv_i128_gpu` | 16 / 8 | `lo = 0` (`u64`), `hi = 8` (`i64`)；真值 `hi * 2^64 + lo` |
| `U128Gpu` / `crv_u128_gpu` | 16 / 8 | `lo = 0` (`u64`), `hi = 8` (`u64`) |
| `IntervalGpu` / `crv_interval_gpu` | 40 / 8 | `left = 0`, `right = 16`, `has_right = 32`, `left_open = 33`, `right_open = 34`, `_pad = 35` (`[u8; 5] = 0`) |
| `HellyBoundGpu` / `crv_helly_bound_gpu` | 24 / 8 | `val = 0`, `present = 16` ($\in \{0,1\}$), `strict = 17` ($\in \{0,1\}$), `_pad = 18`；`present == 0 => NONE` 全零（`[M-9]`） |
| `HellyMonoidGpu` / `crv_helly_monoid_gpu` | 56 / 8 | `lo = 0`, `hi = 24`, `guard_ok = 48` ($\in \{0,1\}$), `_pad = 49` |
| `HellyWindowQueryGpu` / `crv_helly_query_gpu` | 16 / 4 | `seg_id = 0`, `lo_idx = 4`, `stop_idx = 8`, `query_guard_ok = 12`, `_pad = 13` |
| `ExcludedEntryGpu` / `crv_excluded_entry_gpu` | 24 / 8 | `val = 0`, `seg_id = 16`, `event_idx = 20` |

- **无溢出差值不变式**：对同段内非递减 $T_{\text{hi}} \ge T_{\text{lo}}$，真值 $0 \le T_{\text{hi}} - T_{\text{lo}} \le \mathrm{u128::MAX}$ 由两补码无符号借位减法精确算出：
  - 主机端：`u128_diff_nonneg(hi_ts, lo_ts)`（`overflowing_sub` + `wrapping_sub`）；
  - 设备端：`crv_u128_diff_nonneg` 在 `#ifdef __CUDA_ARCH__` 下使用 PTX `sub.cc.u64` / `subc.u64`，否则走等效可移植 C++17 借位运算（不作未经硬件实测的指令周期承诺）。

---

## 3. 受检扁平 CSR 设备内存布局（`CsrTraceBatch`）

- **私有字段与构造期全校验（`[M-4]`）**：`CsrTraceBatch::try_new` 校验全部列长等于 `orig_len <= u32::MAX`、`flags` 仅含 `THETA | ETA` 位、空批规范化为 `seg_offsets == [0]`（`num_segments == 0`）、非空 `seg_offsets` 从 `0` 非递减至 `orig_len`（合法支持诸如 `[0, 0, 2, 2, 3, 3]` 的内部空段）、`seg_ids[p] == s` 严格对应 `seg_offsets[s] <= p < seg_offsets[s+1]`、段内缩放时间戳非递减、以及 `orig_indices` 为 `0..orig_len` 的双射排列。
- **64 位网格与字节计数**：`crv_kernels.cu` 中所有总元素/总段数/MergePath 对角秩 `2m`/偏移与分配字节均以 `uint64_t` / `size_t` 计算，防止 `n` 接近 `u32::MAX` 时网格及拷贝字节溢出。

---

## 4. CUDA Kernel 流水线与复杂度边界

### 4.1 算子 A/B：离线 `Since` 与无取反前向 `Until`

1. **窗口界计算（`k_since_bounds_bsearch_csr` / `k_until_bounds_bsearch_csr` 或 `k_bounds_merge_path_seg`）**：
   - **C1 独立二分**：`Since` 在 `[seg_start, t]`、前向 `Until` 在 `[t, seg_end)`（直接用 `crv_u128_diff_nonneg(T_j, T_t)`，避免 `-i128::MIN` 溢出与数组翻转拷贝），总工作量为 **$O(\sum_s m_s \log(1 + m_s))$**、深度 $O(\max_s \log(1 + m_s))$（`[M-7]`）。
   - **C2 无移位 MergePath（`[M-6]`）**：严禁物化 `T ± bound`。按以下 4 路精确谓词在 Odeh–Green–Birk 对角线上作二分切分，并对片内秩施加方向夹紧（若 `has_right == 0` 直接给 `Since.lo = seg_start`、`Until.stop = seg_end`）：

     | 边界 | 闭端计数 | 开端计数 | 无移位谓词 `pred(a_ts, b_ts)` | 全局下标 |
     |---|---|---|---|---|
     | `Since.lo` | `#(x < T - U)` | `#(x <= T - U)` | `a_ts <= b_ts && !iv.upper_ok(diff(b_ts, a_ts))` | `seg_start + min(rank, local_i + 1)` |
     | `Since.stop` | `#(x <= T - L)` | `#(x < T - L)` | `a_ts <= b_ts && iv.lower_ok(diff(b_ts, a_ts))` | `seg_start + min(rank, local_i + 1)` |
     | `Until.lo` | `#(x < T + L)` | `#(x <= T + L)` | `a_ts < b_ts || !iv.lower_ok(diff(a_ts, b_ts))` | `seg_start + max(rank, local_i)` |
     | `Until.stop` | `#(x <= T + U)` | `#(x < T + U)` | `a_ts < b_ts || iv.upper_ok(diff(a_ts, b_ts))` | `seg_start + max(rank, local_i)` |

2. **三趟分块分段包容扫描（`k_seg_prefix_max_pass1/2/3` & `k_seg_suffix_min_pass1/2/3`，`[M-5]`）**：
   - 不使用只产整段单值的 `DeviceSegmentedReduce`，改用按 `seg_ids` 段界重置的**逐位置三趟分块包容扫描**（亦可替换为 CUB `DeviceScan::InclusiveScanByKey`）：
     - `Since`：`1-based` 全局索引 `t + 1`（单位元 `0`）的段内包容前缀最大；
     - `Until`：`0-based` 全局索引 `t`（单位元 `seg_end`）的段内包容后缀最小。
3. **带 `[m-1]` 完整守卫的判词写回（`k_eval_since_verdict` / `k_eval_until_verdict`）**：
   ```text
   Since[t]: (seg_start <= lo && lo < stop && stop <= t + 1)
             && { let a = prev_true[stop - 1]; (lo < a) && (prev_false[t] <= a) }
   Until[t]: (t <= lo && lo < stop && stop <= seg_end)
             && { let g = next_true[lo]; (g < stop) && (g <= next_false[t]) }
   ```
   设备端通过独立 `uint8_t* d_out`（0/1）执行 `D2H` 回传后在主机解码为 `Vec<bool>`；任何阶段分配或 kernel 启动失败统一经 `goto cleanup` 释放所有设备缓冲及 `cudaStreamDestroy`（`[M-11]`）。

### 4.2 算子 C：多窗口 Tier-2 Helly 规约与条件排除表探测（`k_eval_helly_queries`，`[M-8]`）

1. **逐事件约束打包**：对每个保留历史事件预折叠成单个规范 `HellyMonoidGpu`，同时将所有 `z != e` 排除项按 `(seg_id, val, event_idx)` 升序排列存入平坦数组 `excl_sorted`。
2. **分段范围归约树**：每个非空段建大小为 `2 * seg_len` 的自底向上迭代线段树（`O(n)` 空间与建树），每个窗口查询 `(seg_id, lo_idx, stop_idx, query_guard_ok)` 用 `O(log(1 + seg_len))` 次结合 `combine` 求出 `agg`（空窗结合 `query_guard_ok == 0` 准确返回 `false`）。
3. **条件闭单点二分检索**：仅当 `agg.guard_ok && agg.lo.present && agg.hi.present && !agg.lo.strict && !agg.hi.strict && agg.lo.val == agg.hi.val` 时，在 `excl_sorted` 上对 `(seg_id, q, lo_idx)` 执行 `lower_bound`，检查首个匹配项是否满足 `seg_id == q.seg_id && val == q && event_idx < q.stop_idx`；其余一切情形免查排除集。

---

## 5. CPU 参考并行复杂度对齐说明（`[M-7]`）

为使实验对比基准真实对应 Lean `CrvBlock4/DualScan.lean` 的复杂度命题，同步修正了 `crv-parallel` 中的两处参考实现偏差：
- [`scan_tree.rs`](../crv-rust/crates/crv-parallel/src/scan_tree.rs)：以**两趟分块扫描**（先并行计算每块极值，再扫块摘要，最后并行回加块前驱）替代原先会在递归左子树重复 `reduce_max_par` 的单趟实现，达到严格 $O(n)$ 工作量与 $O(\log n)$ 深度。
- [`offline.rs`](../crv-rust/crates/crv-parallel/src/offline.rs)：`merge_ranks_slice` 对 `(xs, ys)` 长度较大的一侧对称二分切分，彻底消除大簇相同时间戳 `ts = [0,...,0,1]` 造成的 $\Theta(n)$ 串行叶退化。
