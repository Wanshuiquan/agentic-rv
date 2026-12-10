# 05. Rust 实现、Verus 可信基边界、CUDA 架构与实证基准总结（面向 CAV 论文 Sections 4.3–5）

> **定位与用途**：本文档为 CAV 论文提供工程实现、机械化验证可信计算基（TCB）、CUDA 并行后端与实验评估章节的**高保真素材库与自然语言导读**。文中所有符号名、文件路径、验证计数与基准数字均严格核对自当前工作区源码与实测报告（`pilot` 与 `dogwood_compare`），不作任何未经实测的硬件外推。

---

## A. Rust 工作区与 Verus 形式化验证架构

### A.1 8-Crate 工作区与安全分层

工程实现位于 [`crv-rust/`](file:///home/heyang-li/research/Rv/crv-rust/Cargo.toml)。[`Cargo.toml`](file:///home/heyang-li/research/Rv/crv-rust/Cargo.toml#L1-L12) 定义了一个由 **8 个 crate** 组成的工作区（最初 7 个 crate 记录于 [`crv-rust/README.md`](file:///home/heyang-li/research/Rv/crv-rust/README.md#L1-L17)，随后新增第 8 个对比基线 crate `crv-smt-baseline`）。工作区在设计上采用“**核内全 Safe Rust + 极薄 FFI 隔离**”的原则：

| Crate | Verus 验证 (`verify`) | `unsafe` 策略 | 核心职责与对应 Lean 4 / 设计源 |
|---|---|---|---|
| [`crv-core`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-core/src/lib.rs) | `true`（**155** verified） | `#![forbid(unsafe_code)]` | 精确有理数/整数 `ExactRat` / `ExactInt`、区间 `Interval`、双侧 `IndexedTrace` / `IntIndexedTrace`、3 层 LRA/LIA RQC 决策与 `compile_lra` / `eval_plan` / `compile_lia` / `eval_lia_plan`（对应 `CrvBase`, `CrvBlock1`–`CrvBlock3`, `CrvBlock5`） |
| [`crv-parallel`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-parallel/src/online.rs) | `true`（**25** verified） | `#![forbid(unsafe_code)]` | 离线 C2 `MergeRank`（Rayon 递归中位数切分 + 串行 `i128` LCM 缩放与串行 `Until` 反转）与 C1 `BinarySearch` 并行双扫（`parallel_since`, `parallel_until`）、两趟 `prefix_max_scan`、在线 `SinceQueue` / `SingleAnchor` / 4 队列 `HellyDeque`、`WindowBuffer`、`PartitionedTrace`（算法语义对应 `CrvBlock4`, `CrvBlock1/HorizonLocality`；Lean 并行代价界归属于 Lean 抽象共秩块模型） |
| [`crv-dogwood`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-dogwood/src/lib.rs) | `true`（**3** verified） | `#![forbid(unsafe_code)]` | 双模式求值器（`eval_bool` vs `eval_rows`）、4 位 Cedar 定点小数、`SafeFragment` 认证、`TemporalAdapter` 原子 `try_observe` 与分区切片、可选 `dogwood-upstream` 桥接（对应 `CrvBlock1/DogwoodBridge`） |
| [`crv-cuda`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-cuda/src/lib.rs) | `false` | `#![forbid(unsafe_code)]` | 定宽 `I128Gpu`/`U128Gpu` 公共分母通分与 CSR 打包、C ABI 契约定义（`crv_cuda_abi.h` + `crv_kernels.cu`）、分块模拟器 `CpuSimBackend` 与 `AdaptiveDispatcher` 校验回退（对应 [`05-cuda-backend-architecture.md`](file:///home/heyang-li/research/Rv/algorithm/05-cuda-backend-architecture.md)） |
| [`crv-cuda-ffi`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-cuda-ffi/src/lib.rs) | `false` | **唯一豁免**（`#![deny(unsafe_op_in_unsafe_fn)]`） | 极薄同进程 C ABI 胶水层，仅封装 4 个 `extern "C"` 符号并静态断言 ABI 偏移；通过 `build.rs` 链接 `nvcc` + `libcudart` 或 C++17 宿主机桩 |
| [`crv-cli`](file:///home/heyang-li/research/Rv/crv-rust/README.md#L16) | `false` | `#![forbid(unsafe_code)]` | 原型命令行工具 `crv`（`check-policy`, `eval-core`, `eval-temporal`, `eval-dogwood`），支持 `--partition` 多租户隔离求值 |
| [`crv-bench`](file:///home/heyang-li/research/Rv/crv-rust/README.md#L17) | `false` | `#![forbid(unsafe_code)]` | 可复现基准测试套件（`claim1-2`, `claim3`, `claim4`, `dogwood-compare`） |
| [`crv-smt-baseline`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-smt-baseline/src/lib.rs) | `false` | `#![forbid(unsafe_code)]` | 反稻草人（Anti-Strawman）同进程 Z3 C-API 增量 SMT 基线监控器 `IncrementalZ3Monitor` |

### A.2 `[M-16]` 单体规则与 Verus 验证规模

1. **单体执行规则（`[M-16]` Single-Body Rule）**：在启用 Verus 验证的 3 个 crate 中，所有原生验证的 `exec` 函数均采用**单一代码体**——禁止使用 `#[cfg(verus_keep_ghost)]` 分叉出两套运行时执行逻辑。因此，`cargo test` 编译运行的程序与 `cargo verus verify` 形式化验证的程序在执行路径上完全一致。
2. **零 `assume_specification` 与无条件安全 Rust**：整个工作区不使用任何 `assume_specification`（该宏展开后会引入 `unsafe`），从而保证全部 7 个非 FFI crate 在 `cargo test` 和 `cargo verus verify` 下均严格满足 `#![forbid(unsafe_code)]`（[`TRUSTED.md`](file:///home/heyang-li/research/Rv/crv-rust/TRUSTED.md#L3)）。
3. **Verus 验证计数**：在 Verus `0.2026.09.20.aef82ed`（`vstd = "=0.0.0-2026-09-20-0158"`）下，三个验证 crate 合计完成 **183** 项验证，**0 errors**（[`crv-rust/README.md`](file:///home/heyang-li/research/Rv/crv-rust/README.md#L29)）：
   - `crv-core`：**155** verified；
   - `crv-parallel`：**25** verified；
   - `crv-dogwood`：**3** verified。

### A.3 精确 TCB 边界审计（`TRUSTED.md` & `LEAN_CONTRACT_MAP.md`）

在撰写 CAV Section 4.4 时，需要非常透明地向审稿人说明：**Lean 4 证明了全部分支与抽象代价的数学定理（`CrvAudit.lean` 共 7,327 个本地声明，仅依赖 `[propext, Classical.choice, Quot.sound]` 三个标准公理），Verus 验证了 3 个核心 crate 中的 183 项契约（7/8 crate 满足 `#![forbid(unsafe_code)]`），而标准库容器、大数库、离线并行扫描、部分在线包装器及编译器/求值器入口作为显式受信任契约（`external_type_specification` / `external_body`）或未启用 Verus 的 crate（`crv-cuda`/`crv-cuda-ffi`）位于可信边界内，并通过差分测试进行经验检验（exercised by differential tests，并非替代形式化消除 TCB）。**

根据 [`TRUSTED.md`](file:///home/heyang-li/research/Rv/crv-rust/TRUSTED.md#L9-L144) 的逐符号零通配符清单，受信任边界精确包含 **18 个外部类型规范** 与 **56 个 `external_body` 函数**：

1. **18 个 `#[verifier::external_type_specification]`**（16 个带 `external_body` 抽象为 ghost 视图，2 个对 Verus 透明暴露字段：`ExSnapshot`、`ExHellyContribution`）：
   - `crv-core`（8 个）：`ExBigRat`（包装正分母 `num_rational::BigRational`）、`ExBigIntVal`（包装 `num_bigint::BigInt`）、`ExSnapshot`（透明字段）、`ExExecutableQuery`、`ExCoreFormula`、`ExLiaExecutableQuery`、`ExIntFormula`、`ExIntIndexedTrace`。
   - `crv-parallel`（3 个）：`ExQueueVec<T>`（包装 `std::collections::VecDeque<T>`）、`ExExclCountsMap`（包装 `std::collections::BTreeMap<ExactRat, usize>`）、`ExHellyContribution`（透明字段）。
   - `crv-dogwood`（7 个）：`ExDogwoodValue`、`ExSafeFragment`、`ExBoolPlan`、`ExRowsPlan`、`ExDogwoodEvent`、`ExDogwoodFormula`、`ExTemporalAdapter`。
2. **56 个 `#[verifier::external_body]` 函数**（详见 [`TRUSTED.md`](file:///home/heyang-li/research/Rv/crv-rust/TRUSTED.md#L36-L108)）：
   - **`crv-core`（33 个）**：`ExactRat`（12 个：`clone_rat`, `new`, `is_zero`, `is_positive`, `neg`, `add`, `sub`, `mul`, `div_checked`, `lt_rat`, `le_rat`, `eq_rat`）、`ExactInt`（13 个：`clone_int`, `is_zero`, `is_positive`, `is_negative`, `neg`, `add`, `sub`, `mul`, `div_rem_euclid_pos`, `lt_int`, `le_int`, `eq_int`, `try_to_usize`）、排序去重（2 个：`sort_and_dedup_roots`, `sort_and_dedup_ints`）、迹快照与活跃域（2 个：`clone_snapshot`, `IndexedTrace::active_domain_values`）、以及端到端编译/求值包装边界（4 个：`compile_lra`, `eval_plan`, `compile_lia`, `eval_lia_plan`）。
   - **`crv-parallel`（21 个）**：并行分治与扫描边界（4 个：`par_join`, `prefix_max_scan`, `parallel_since`, `parallel_until`）、`QueueVec` 容器原语（9 个：`qv_rat_{empty,push,front,pop_front,clear,len}`, `qv_lower_empty`, `qv_upper_empty`, `qv_pair_empty`）、`ExclCountsMap` 引用计数原语（4 个：`excl_map_{new,inc,dec,has_pos}`）、在线状态转移包装（3 个：`SinceQueue::step_pure`, `helly_step_impl`, `HellyDeque::step_pure`）与切片前缀弹出（1 个：`vec_usize_drop_prefix`）。
   - **`crv-dogwood`（2 个）**：`to_core_plan` 与 `eval_checked_bool`。
3. **关键复杂度与语义对齐细节**：
   - **`BTreeMap` 排除表与仅在闭单点探测**：[`HellyDeque`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-parallel/src/online.rs#L388-L693) 中的 `excl_counts: ExclCountsMap` 底层使用 `std::collections::BTreeMap<ExactRat, usize>`（最坏 $O(\log |E|)$ 精确有理数查询/增删），而无论在静态 [`helly_decide`](file:///home/heyang-li/research/Rv/crv-rust/LEAN_CONTRACT_MAP.md#L13)（通过 ghost witness 验证）还是在在线 [`helly_step_impl`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-parallel/src/online.rs#L620-L626) / [`HellyDeque::step_in_place`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-parallel/src/online.rs#L952-L958) 中，系统**仅当区间收缩为闭单点 $[l, u]$（`strict == false` 且 `l == u`）时才调用 `excl_map_has_pos` 探测排除集合**；对于开区间或非退化区间则以 $O(1)$ 直接跳过排除表。
   - **`WindowBuffer::evict` 水位线守卫**：[`WindowBuffer::evict_verified`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-parallel/src/online.rs#L758-L844) 在 Verus 中证明了在满足 `cutoff_ts <= now_ts - max_horizon` 的前提下，仅驱逐严格过期事件（`t < cutoff_ts`）并同步推进 `base_idx := old(base_idx) + dropped`，严格保持与全历史同等的后缀窗口语义（对齐 `CrvBlock1/HorizonLocality`）。

### A.4 差分验证闭环（Differential Verification Closure）

对于位于 `verus!` 块之外或属于 `external_body` 受信任契约边界的组件（如 `compile_lra`/`eval_plan`、`QFLinearFormula::symbolic_elim_1`、多量词 Presburger 消去与并行/CUDA 调度），工作区通过**多预言机差分测试对受信任边界进行经验检验**（[`crv-rust/README.md`](file:///home/heyang-li/research/Rv/crv-rust/README.md#L37-L41)、[`LEAN_CONTRACT_MAP.md`](file:///home/heyang-li/research/Rv/crv-rust/LEAN_CONTRACT_MAP.md#L15)、[`TRUSTED.md`](file:///home/heyang-li/research/Rv/crv-rust/TRUSTED.md#L115-L131)）：
- **Z3 参数化 `(then qe smt)` XOR 检验**（[`tests/z3_differential.rs`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-core/tests/z3_differential.rs#L1-L120)）：直接将消去前后公式在含自由参数的状态下构造 `(xor orig elim)` 送入 `/usr/bin/z3 -in` 的 `(set-logic LRA)` 求解，检验 `unsat`（全参数域等价），并覆盖 Tier 1/2/3 与嵌套时序投影。
- **Z3 LIA 差分检验**（[`tests/z3_lia_differential.rs`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-core/tests/z3_lia_differential.rs#L1-L120)）：覆盖 **300+** 条 LIA 测试用例（其中 1D LIA Tier 1/2/3 含 **260+** 用例，嵌套 Presburger QE 与时序 LIA 含 **50+** 用例）。
- **CUDA 模拟器与 FFI 一致性**：**350+** 随机单段/多段/含空段/极端 `i128` 时序差分测试（同时检查 `GpuBoundsMode::BinarySearch` 与 `GpuBoundsMode::MergePath` 在 `block_dim` $\in \{3, 7, 32\}$ 下的逐阶段 `StageBuffers`）及 **160+** 随机多窗口 Helly 查询对比 Z3 LRA 与精确参考求值。
- **Dogwood 语义一致性**：`eval_bool` 与 `!eval_rows.is_empty()` 双模式一致性检查，以及针对上游 `dogwood-language` 的同步差分测试。

---

## B. 多租户分区 CSR 与 CUDA 并行架构（`crv-cuda`, `crv-cuda-ffi`）

> **直观理解**：在多租户网关或海量事后审计中，不同 Agent Session（租户）的事件流长度极不均匀，直接按线程分配“指针链表”会导致 GPU 内存访问分散和线程束严重发散（Warp Divergence）。`crv-cuda` 将所有租户的事件拍平塞进连续数组（CSR），并用“整数通分 + 双 64 位肢（Limb）”彻底取代浮点数，保证 GPU 并行求值与 CPU 精确有理数语义**逐比特一致**。

### B.1 扁平化 CSR 内存布局（`CsrTraceBatch`）

[`CsrTraceBatch`](file:///home/heyang-li/research/Rv/algorithm/05-cuda-backend-architecture.md#L52-L55) 采用面向结构数组（SoA）的压缩稀疏行（CSR）布局打包 $P$ 个租户分区：
- **私有字段与构造期全校验（`CsrTraceBatch::try_new`）**：强制校验所有列长度等于 `orig_len <= u32::MAX`、`flags` 仅含 `FLAG_THETA | FLAG_ETA`、空批规范化为 `seg_offsets == [0]`、非空 `seg_offsets` 从 `0` 非递减至 `orig_len`（原生支持内部空段，如 `[0, 0, 2, 2, 3, 3]`）、`seg_ids[p] == s` 严格匹配 `seg_offsets[s] <= p < seg_offsets[s+1]`、段内缩放时间戳非递减、以及 `orig_indices` 构成 `0..orig_len` 的双射排列。
- **64 位网格与字节计数**：[`crv_kernels.cu`](file:///home/heyang-li/research/Rv/algorithm/05-cuda-backend-architecture.md#L55) 中所有元素数、段数、MergePath 对角线秩 `2m` 及缓冲字节数均采用 `uint64_t` / `size_t`，避免在 `n` 接近 `u32::MAX` 时产生整型溢出。

### B.2 精确 128 位定宽编码与 C ABI 锁死（`I128Gpu` / `U128Gpu`）

为了消除 IEEE-754 浮点舍入导致的安全拦截假阴性/假阳性（Unsoundness），并规避 Rust 与 NVCC 对 16 字节 `__int128` 对齐约定不一致的问题，系统采用两项核心数值工程设计（[`05-cuda-backend-architecture.md`](file:///home/heyang-li/research/Rv/algorithm/05-cuda-backend-architecture.md#L24-L49)、[`crv_cuda_abi.h`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-cuda/cuda/crv_cuda_abi.h#L17-L108)）：

1. **主机端公共分母通分**：
   - 时间戳序列与度量区间边界共同计算无符号 `u128` 最小公倍数 $L_t = \text{lcm}_k(d_k)$，各缩放值 $T_k = r_k \cdot L_t$ 须精确落入 `i128` 范围 `[-2^127, 2^127 - 1]`（含 `i128::MIN`）。
   - 多窗口 Helly 数据（区间上下界及排除点）采用**独立公共分母** $L_z \in [1, 2^{128}-1]$，与时间戳尺度 $L_t$ 解耦。
2. **双 64 位肢（8B 对齐）与无溢出借位减法**：
   - SoA 列将有符号 128 位时间戳拆分为独立 `u64` 低位列（`h_ts_lo`）与 `i64` 高位列（`h_ts_hi`），真值为 $\text{hi} \cdot 2^{64} + \text{lo}$。
   - **避免有符号差值溢出**：段内非递减时间戳之差 $0 \le T_{\text{hi}} - T_{\text{lo}} \le 2^{128}-1$ 可能达到 `u128::MAX`（例如 `i128::MAX - i128::MIN`），无法装入有符号 `i128`。为此主机端 `u128_diff_nonneg` 与设备端 `crv_u128_diff_nonneg`（`__CUDA_ARCH__` 下走 PTX `sub.cc.u64` / `subc.u64`）通过两补码无符号借位减法直接算出 `U128Gpu`，完全消除了有符号差值溢出及前向 `Until` 算子对时间戳取负（`-i128::MIN` 溢出）的需求。

| C ABI 结构体 (`crv_cuda_abi.h`) | Rust 对应类型 (`types.rs`) | 大小 / 对齐 (B) | 核心字段与不变量 |
|---|---|---|---|
| `crv_i128_gpu` | `I128Gpu` | 16 / 8 | `lo` (`uint64_t` @0), `hi` (`int64_t` @8) |
| `crv_u128_gpu` | `U128Gpu` | 16 / 8 | `lo` (`uint64_t` @0), `hi` (`uint64_t` @8) |
| `crv_interval_gpu` | `IntervalGpu` | 40 / 8 | `left`, `right`, `has_right`, `left_open`, `right_open`, `_pad[5]` |
| `crv_helly_bound_gpu` | `HellyBoundGpu` | 24 / 8 | `val`, `present` ($\in\{0,1\}$), `strict` ($\in\{0,1\}$), `_pad[6]`（`present==0` 必全零） |
| `crv_helly_monoid_gpu` | `HellyMonoidGpu` | 56 / 8 | `lo`, `hi`, `guard_ok` ($\in\{0,1\}$), `_pad[7]` |
| `crv_helly_query_gpu` | `HellyWindowQueryGpu` | 16 / 4 | `seg_id`, `lo_idx`, `stop_idx`, `query_guard_ok`, `_pad[3]` |
| `crv_excluded_entry_gpu` | `ExcludedEntryGpu` | 24 / 8 | `val`, `seg_id`, `event_idx` |

上述所有结构体的大小、对齐与每个字段偏移均在 Rust 编译期（`crates/crv-cuda-ffi/src/lib.rs` 与 `crv-cuda` 测试中的 `size_of!` / `align_of!` / `offset_of!`）和 C/CUDA 编译期（`CRV_STATIC_ASSERT`）双侧锁死。

### B.3 核心 Kernel 流水线

[`crv_kernels.cu`](file:///home/heyang-li/research/Rv/algorithm/05-cuda-backend-architecture.md#L59-L92) 与 [`CpuSimBackend`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-cuda/src/backend.rs#L80-L250) 共享同一套四阶段流水线：

1. **C1 独立二分定界（`k_since_bounds_bsearch_csr` / `k_until_bounds_bsearch_csr`）**：`Since` 在 `[seg_start, t]` 内、`Until` 在 `[t, seg_end)` 内前向直接利用 `crv_u128_diff_nonneg` 二分确定窗口界 `[lo, stop)`，无需反转数组或取负时间戳。总工作量 $O(\sum_s m_s \log(1+m_s))$，深度 $O(\max_s \log(1+m_s))$。
2. **C2 无移位 MergePath（`k_bounds_merge_path_seg` / `compute_segment_ranks_merge_path`）**：常规并行合并需要将窗口边界物化为 $T \pm \text{bound}$ 序列（会触发加减溢出与额外显存拷贝）。CRV 在 Odeh–Green–Birk 对角线二分切分中采用**4 路无移位精确谓词**（`SinceLo`, `SinceStop`, `UntilLo`, `UntilStop`），仅通过 `u128_diff_nonneg` 与 `IntervalGpu::{lower_ok, upper_ok}` 即可在片内完成秩切分，彻底免除 `T ± bound` 物化。
3. **三趟分块分段包容扫描与判词写回**：因 CUB `DeviceSegmentedReduce` 仅输出整段单值而无法满足每位置窗口边界索引需求，核函数执行按 `seg_ids` 段界重置的**逐位置三趟分块包容扫描**（`k_seg_prefix_max_pass1/2/3` 求 `1-based` 前缀最大、`k_seg_suffix_min_pass1/2/3` 求 `0-based` 后缀最小），随后在 `k_eval_since_verdict` / `k_eval_until_verdict` 中按 `[m-1]` 完整边界守卫写回 `uint8_t` 判词。
4. **多窗口 Tier-2 Helly 规约核（`k_eval_helly_queries`）**：
   - 将每个事件的约束预先规约为规范 `HellyMonoidGpu`，并将所有 `x != e` 排除项按 `(seg_id, val, event_idx)` 升序存入平坦数组 `excl_sorted`；
   - 每个非空段构建大小为 `2 * seg_len` 的自底向上迭代线段树（$O(n)$ 建树与空间），每个查询 `(seg_id, lo_idx, stop_idx, query_guard_ok)` 仅需 $O(\log(1+\text{seg\_len}))$ 次幺半群 `combine`；
   - **条件排除表二分**：仅当聚合成**有效闭单点**（`agg.guard_ok && agg.lo.present && agg.hi.present && !agg.lo.strict && !agg.hi.strict && agg.lo.val == agg.hi.val`）时，才在 `excl_sorted` 上对 `(seg_id, q, lo_idx)` 执行 `lower_bound` 检验是否存在 `event_idx < q.stop_idx` 的排除项；其余一切情形免查排除表。

### B.4 `AdaptiveDispatcher` 校验分离与 `crv-cuda-ffi`

1. **输入错误 vs 回退严格分离（`[M-1]`）**：[`AdaptiveDispatcher`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-cuda/src/backend.rs#L781-L1087) 在任何空输入短路、阈值判定或硬件检测之前，必须先执行 `validate_single_trace_inputs` / `validate_partitioned_trace_inputs` / `validate_helly_inputs`。格式或单调性错误一律显式返回 `Err(CudaInputError)`（绝不静默丢入容错回退）；仅对合法输入，当发生以下 `CudaFallbackReason` 时无缝回落至 `crv-parallel` / `crv-core` 精确 CPU 路径并记录原因：
   - `NonSmallRational`（含 `ExactRat::Big` 任意精度有理数）；
   - `CommonDenominatorOverflow`（全部为 `ExactRat::Small` 但公共分母超出 `u128::MAX`）；
   - `ScaledValueOverflow`（缩放整数 $r_k \cdot L$ 超出 `i128`）；
   - `IndexExceedsU32`、`BelowGpuThreshold`、`HardwareUnavailable`、`DeviceRuntimeFailure`。
2. **极薄 FFI 边界（`crv-cuda-ffi`）**：[`crv-cuda-ffi/src/lib.rs`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-cuda-ffi/src/lib.rs#L1-L60) 仅含 4 个 `extern "C"` 声明（`crv_cuda_is_available`, `crv_cuda_device_name`, `crv_cuda_eval_temporal_csr`, `crv_cuda_eval_helly_csr`），不含任何业务逻辑；本地无 `nvcc` 时 `build.rs` 自动编译 C++17 宿主机桩代码（返回 `HardwareUnavailable`），实现开发机与 GPU 节点统一编译与回归验证。

---

## C. 生产级 Dogwood 适配器与反稻草人 Z3 SMT 基线

### C.1 生产级 Dogwood 语义桥接（`crv-dogwood`）

[`crv-dogwood`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-dogwood/src/lib.rs) 为保守兼容 AWS Dogwood 工业策略语言（`dogwood-language v1.2.1`）提供了完整的双模式求值与生命周期适配器（对齐 `CrvBlock1/DogwoodBridge.lean`）：

1. **4 位 Cedar 定点小数（[`canonical_decimal`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-dogwood/src/value.rs#L29-L60)）**：严格按 Cedar 规则解析最多 4 位小数部分并缩放 $10^4$ 倍入 `i64`（若超界或格式非规范则保留原串标记为未规约 `U` 键），同时通过 `canonicalize` / `dom_eq` 对数组去空去重排序、对对象按最后出现键值去空编码。
2. **`i128` 宽累加单次截断 `sum`（[`sum_clamp_i64`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-dogwood/src/value.rs#L218-L294)）**：聚合求和通过 `sum_column_i128` 在 `i128` 中精确累加全部行后再由已 Verus 验证的 `clamp_i128_to_i64` **单次截断**至 `[i64::MIN, i64::MAX]`（而非逐项饱和导致加法不满足结合律）；而标量二元算术 `Term::Arith` 则通过 `arith_saturate_i64` 实现与上游一致的逐节点饱和（并记录 `NumericAudit::i64_arithmetic` 标志）。
3. **未解析 `!=` 返回 `false`（[`eval_comparison`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-dogwood/src/eval.rs#L325-L345)）**：当任意一侧操作数解析失败（`None`）时，**包括 `Cmp::Ne`（`!=`）在内的所有比较算子一律返回 `false`**，忠实复现 Dogwood 的语义守卫行为，防止未绑定字段意外使不等式条件为真。
4. **双模式与 `SafeFragment` 认证**：区分 `eval_bool` 与关系绑定集 `eval_rows` 入口；静态 `certify_safe_fragment` 认证后由 `to_core_plan` 编译为 `(BoolPlan, RowsPlan)`，并由 `eval_checked_bool` 执行带溢出审计的求值。
5. **原子 `try_observe` 拒收与分区隔离（[`TemporalAdapter`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-dogwood/src/adapter.rs#L123-L212)）**：在启用分区键时，`try_observe` 先检验所有必填分区键存在且非 `null`，并检验时间戳在对应分区内非递减；一旦校验失败立即返回 `Err(AdapterRejection::Nonconforming)` **而不修改历史状态**。不同租户的历史相互独立存储在 `partitioned_traces: BTreeMap<String, Vec<DogwoodEvent>>` 中，求值仅切片当前 `last_partition` 的活跃轨迹。

### C.2 反稻草人同进程增量 Z3 SMT 基线（`crv-smt-baseline`）

为在实验对比中避免“用每次重启 `/usr/bin/z3` 子进程或频繁 `push()`/`pop()` 的慢速稻草人基线来夸大 CRV 加速比”，[`crv-smt-baseline`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-smt-baseline/README.md#L1-L116) 实现了工业级同进程 Z3 C-API FFI 增量监控器 [`IncrementalZ3Monitor`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-smt-baseline/src/lib.rs#L1-L10)（链接 `/usr/lib/libz3.so`，测试版本 Z3 `4.17.0`）：

1. **零子进程、零 `push()`/`pop()`**：全程同进程调用 `z3` C-API，绝不生成 SMT-LIB2 文本或拉起子进程；同时避免阻碍 Z3 增量学习子句的 `push()`/`pop()`，改用**假设字面量 + 均摊定期重建（Assumption Literals + Amortized Periodic Rebuild）**协议：
   - **Retire（退休）**：弹出滑出视界的前端槽位，永久断言 `!slot.act_lit`（对 `Since` 额外断言 `!slot.anchor_lit`）并递增 `retired_count`；
   - **Inject（注入）**：分配新激活字面量 `act_idx`，构造 Z3 AST `psi_new` 并断言 `act_idx => psi_new`，入队 `active_queue`；
   - **Check（检查）**：以当前所有活跃槽位字面量为假设调用 `solver.check_assumptions(&assumptions)`（带单事件 `:timeout`）；
   - **Amortized Periodic Rebuild（均摊定期重建）**：当 `retired_count >= rebuild_factor * active_queue.len().max(min_rebuild_cap)`（默认 `rebuild_factor = 2`, `min_rebuild_cap = 64`）时执行 `solver.reset()`，仅重新断言当前活跃槽位并清零 `retired_count`。
2. **双求解通道**：
   - **`Z3-Inc-QF`（`Z3Mode::IncQf`）**：针对 Tier 1/2 窗口合取交集及可 Skolem 化 `Since`，使用 Skolem 自由见证常量在无量词逻辑 `QF_LRA` / `QF_LIA` 中增量求解；
   - **`Z3-Inc-QE`（`Z3Mode::IncQe`）**：针对 Tier 3 含交替量词、否定或嵌套的通用公式，显式构造 `exists_const` 绑定并采用 `Tactic::new("qe").and_then(&Tactic::new("smt"))` 策略通道求解（`LRA` / `LIA`），此外通过每槽位锚点布尔变量 `h_j` 精确编码 `∃x. (α(x) S_I β(x))` 在同时刻事件与 `0 ∉ I` 延迟激活下的共享见证约束。

---

## D. 实证基准测试结果汇总（`pilot` & `dogwood_compare`）

### D.1 硬件环境、工具链与范围声明（重要边界）

根据 [`pilot/REPORT.md`](file:///home/heyang-li/research/Rv/benchmarks/results/pilot/REPORT.md#L3-L17) 与 [`dogwood_compare/REPORT.md`](file:///home/heyang-li/research/Rv/benchmarks/results/dogwood_compare/REPORT.md#L3-L16)，全部已记录实验均运行于以下同一宿主机环境（基于提交 `424b82d`，`dirty: true`，PRNG 种子 `20261205`；`pilot` 采用 3 次热身 + 10 次计时，`dogwood_compare` Suite B 采用 3 次热身 + 7 次计时，其中 $n \ge 10{,}000$ 的二次基线 `InMemory` 与 `DogwoodTemporalEngine` 采用 1 次热身 + 3 次计时）：
- **CPU & 内存**：`AMD Ryzen 9 5950X 16-Core Processor`（32 逻辑核），`31.24 GiB` 主机内存；
- **工具链**：`rustc 1.100.1 (20ddd0171 2026-11-25)`、Verus `0.2026.09.20.aef82ed`、Lean 4 `leanprover/lean4:v4.36.0`、Z3 `4.17.0 - 64 bit`、`dogwood-language 1.2.1 (patched from dogwood/)`、`dogwood-local-engine 1.2.0`。
- **硬件与对比范围明确声明（Caveats）**：
  1. **无 NVIDIA GPU 实机加速声明**：当前宿主机 `gpu_device = "none (CpuSimBackend)"`。Claim 3 中关于 `CpuSimBackend` 的测量**仅用于验证逐比特语义一致性、CSR 打包与回退开销；本文档及论文绝不声明或外推任何真实 GPU 硬件加速比**。
  2. **Dogwood 对比层级说明**：在 `dogwood_compare` 中，`crv_dogwood::DogwoodTemporalEngine` 当前包装的是未接入 `crv-parallel` 增量引擎的 `TemporalAdapter` 逆向扫描参考求值器（故在 Suite C 聚合负载下落后于 `local_engine`）；而 `crv_single_anchor_on_events`、`crv_since_queue_core`、`crv_single_anchor_core` 与 `crv_parallel_since_16t` 仅评估共享的有界时间窗口时序片段（`formerly` / `since`），不包含完整 Cedar 请求授权、关系连接或聚合计算（完整含 Cedar 授权开销见 Suite B2）。
  3. **`crv-smt-baseline` 范围说明**：该 crate 实现了同进程 Z3 C-API 增量监控架构供后续实验对标，当前记录的 `pilot` 与 `dogwood_compare` 数据集不包含对其的端到端延迟测时。

### D.2 Claim 1：一次编译、迹无关复用（Compile-Once Reuse）

来自 [`pilot/REPORT.md`](file:///home/heyang-li/research/Rv/benchmarks/results/pilot/REPORT.md#L25-L53) 与 [`claim1_2_summary.json`](file:///home/heyang-li/research/Rv/benchmarks/results/pilot/claim1_2_summary.json#L25-L810)：
- **汇总指标**：共一次性编译 **22** 条策略（覆盖 `P2` 与 `P3` 家族），在 **94** 个跨轨迹测试点上求值，**0** 次重编译、**0** 次运行时 SMT 调用、**0** 个结果偏差（94/94 匹配 Z3）。
- **编译耗时中位数**：全部 22 条策略的静态编译耗时中位数分布在 **0.0002 ms – 0.0022 ms**（即 **0.2 – 2.2 µs**），其中 `P2.1a/b/c` 与 `P3.3a-root7` 为 `0.0002 ms`（约 `0.155–0.195 µs`），最复杂的 Tier-2/3 窗口策略 `P3.2a` 仅为 `0.0022 ms`（`2.245 µs`，随后在 9 条迹 39 个点上无 SMT 复用的总求值中位数为 `16.4327 ms`）。

### D.3 Claim 2：跨独立预言机的精确见证健全性（Oracle Closure）

来自 [`pilot/REPORT.md`](file:///home/heyang-li/research/Rv/benchmarks/results/pilot/REPORT.md#L54-L65) 与工作区测试套件：

| 验证预言机 / 套件 | 总查询 / 检查数 | 匹配 / 通过 | 假阳性 / 假阴性 | Z3 Unknown / Timeout |
|---|---:|---:|---:|---:|
| Manifest Micro + Unseen Calibration (Z3 LRA) | 94 | **94** | 0 / 0 | 0 / 0 |
| 100 Randomized Core RQC Traces (Z3 LRA) | 366 | **366** | 0 / 0 | 0 / 0 |
| 120 Randomized Multi-Window Helly Queries (Z3 LRA) | 120 | **120** | 0 / 0 | 0 / 0 |
| **Combined Z3 LRA Total (`pilot`)** | **580** | **580** | **0 / 0** | **0 / 0** |
| 端到端 CLI 集成测试 (`crv`) | 81 | **81** | — | — |
| 上游 `dogwood_language::InMemoryTemporalEngine` 差分 | 17 | **17** | 0 mismatches | — |
| 工作区 LIA Presburger / Tier 1–3 差分 (`z3_lia_differential.rs`) | **300+** | 全通过 | 0 mismatches | — |

### D.4 Dogwood 3 路流式对比（`dogwood_compare/REPORT.md`）

来自 [`dogwood_compare/REPORT.md`](file:///home/heyang-li/research/Rv/benchmarks/results/dogwood_compare/REPORT.md#L19-L260)：

1. **Suite A（`InMemory` vs `Local` vs `CRV-Dogwood` 三路正确性，100% 一致）**：`P1.1-pinned`（分区，3/3）、`P1.2-unpinned-agg`（5/5）、`P1.3-retail`（4/4）、`P1.4-since-boundary`（9/9）全部通过。
2. **Suite B1（流式时序片段性能：`formerly` & `since`）**：
   - 在与上游事件格式对齐的 `crv_single_anchor_on_events` 层上：无绑定键（`formerly_unpinned` / `since_unpinned`）吞吐达 **18.56M – 21.25M ev/s**（`p50 = 0.05–0.07 µs`, `p99 = 0.08 µs`）；带分区键（`formerly_pinned_K1/K16/K256`）吞吐达 **5.66M – 8.20M ev/s**（`p50 = 0.14–0.16 µs`）。
   - 对比工业级增量基线 `dogwood-local-engine`（`local_engine`）：在 `formerly_pinned_K1` / `K16` / `K256` 与 `formerly_unpinned` 上，`crv_single_anchor_on_events` 实现 **13.76x – 35.06x** 加速（典型场景如 `formerly_pinned_K16` $n=50{,}000$ 为 **16.74x**、`formerly_pinned_K1` $n=10{,}000$ 为 **19.33x**、`formerly_unpinned` $n=50{,}000$ 为 **34.12x**、`formerly_pinned_K256` $n=5{,}000$ 为 **34.18x**）；在 `since_unpinned` 上实现 **167.57x – 190.30x** 加速。
   - 在 `crv_parallel_core` 原生表示层上：`crv_single_anchor_core` 稳定在 **20.21M – 26.59M ev/s**；`crv_since_queue_core` 达到 **29.65M – 56.88M ev/s**（具体在 $n \ge 5{,}000$ 的各工作负载下稳定保持 **38.46M – 52.75M ev/s**，其中 `since_unpinned` 达 `52.43M – 52.75M ev/s`、`formerly_unpinned` 达 `43.82M – 44.85M ev/s`、`formerly_pinned_K16` 达 `47.24M – 49.48M ev/s`）。
3. **Suite B2（端到端 `Authorizer::submit` 开销，$n = 5{,}000$）**：当包含完整 Cedar 请求授权与策略路由时，三种引擎总吞吐集中在 **25,038 – 28,379 ev/s**（`p50 = 36.18 – 43.27 µs`），验证此时 Cedar 评估而非时序检查主导端到端延迟。
4. **Suite C / D / E 摘要**：
   - **Suite C（$K=64$ 关联与聚合）**：`local_engine` 凭借增量叶切片（实测记录 `0` memo hits / `1,418` misses）在带聚合场景领先当前尚未接入 `crv-parallel` 的逆向参考桥接 `crv_dogwood_engine`（例如 `count_formerly_agg` $n=5{,}000$ 下 `local_engine` `143,509 ev/s` vs `crv_dogwood_engine` `16,649 ev/s`）；
   - **Suite D（`redb` 持久化开销，`formerly_unpinned`）**：`EveryEvent(fsync)` 为 `1,143.1 ev/s`（$n=200$），`Periodic(100)` 为 `10,392.7 – 11,759.5 ev/s`；
   - **Suite E（峰值 RSS `VmHWM` 隔离对比，$n = 20{,}000, W = 100\text{s}$, 128B 负载）**：`in-memory` `100,544 KiB`、`crv-dogwood` `44,104 KiB`、`local` `14,332 KiB`、`crv-window-evict` **`13,640 KiB`**（耗时仅 `16.49 ms`，所有引擎 `13820/17844` 决策逐比特一致）。

### D.5 Claim 3：离线并行吞吐、多核扩展与高精度回退开销

来自 [`pilot/REPORT.md`](file:///home/heyang-li/research/Rv/benchmarks/results/pilot/REPORT.md#L66-L140)：

1. **单迹多核扩展（$n = 100{,}000$, `SmallI128`, `Since`）**：
   - C1 `BinarySearch` 在 16 线程 Rayon 下于 `uniform` 达 **12.96M ev/s**（`7.7172 ms`，较 1T `1.03M ev/s` 加速 **12.5x**），于 `heavy_ties` 达 **15.79M ev/s**（`6.3341 ms`，较 1T `1.29M ev/s` 加速 **12.3x**）；
   - C2 `MergeRank` 在 `SmallI128` 上受合并树分支开销影响保持在 `1.71 – 1.90M ev/s`。
2. **大数算术实测交叉（Bit-Width Fast Path vs Fallback，$n = 10{,}000$, `Since`）**：
   - 当输入落入 `big_rational_exact`（`BigRational` 任意精度路径）时，实测端到端运行时间出现明显交叉：在 16 线程下 Rust C2 `cpu_merge_rank` 耗时 **4.6811 ms**，而 C1 `cpu_binary_search` 耗时 **98.8645 ms**（C2 快 **21.1x**）；单线程下为 `34.4912 ms` vs `1235.8412 ms`（**35.8x**）。该现象与“精确大数场景下减少昂贵任意精度算术比较与分配代价”的工程假说相符（注：此处测量为端到端总运行时间，且 Rust `compute_bounds_merge` 采用带 `partition_point` 的 Rayon 递归中位数分裂，并未单独分离统计比较次数或直接实例化 Lean 的线性共秩代价定理）。
3. **`AdaptiveDispatcher` 校验与回退开销（$n = 10{,}000$）**：
   - `mixed_primes_lcm_overflow`：精准触发 `CudaFallbackReason::CommonDenominatorOverflow`，打包检查开销仅 `0.0853 – 0.0879 ms`，回退总耗时 `0.9855 – 1.0019 ms`；
   - `big_rational_exact`：精准触发 `CudaFallbackReason::NonSmallRational`，打包检查 `3.2477 – 3.2713 ms`，回退总耗时 `14.5633 – 14.6313 ms`；
   - 所有分块 CSR（$n = 50{,}000, K \in \{1, 16, 256, 1024\}$）及多窗口 Helly 批量测试（$W = 16, n \in \{1{,}000, 10{,}000\}, K \in \{1, 16, 256\}$）均保持 **100% 逐比特一致（`Parity = True`）**。

### D.6 Claim 4：在线尾延迟、零拷贝克隆分离与视界驱动内存有界性

来自 [`pilot/REPORT.md`](file:///home/heyang-li/research/Rv/benchmarks/results/pilot/REPORT.md#L141-L206)：

1. **单步尾延迟分布（$n = 20{,}000$，单位：`ns`）**：

| 工作负载 | 参数 | 监控器 | `p50` (ns) | `p99` (ns) | `p99.9` (ns) | `max` (ns) | 最大队列长度 |
|---|---|---|---:|---:|---:|---:|---:|
| `steady_window` | `W=10` | `SinceQueue_0inI` / `0notInI` | 50 / 50 | 160 / 110 | 200 / 150 | 3,900 / 210 | 7 / 7 |
| `steady_window` | `W=100` | `SingleAnchor` / `HellyDeque` | 60 / 120 | 100 / 250 | 100 / 290 | 16,660 / 17,580 | 1 / 35 |
| `steady_window` | `W=1000` | `SinceQueue_0notInI` / `SingleAnchor` / `HellyDeque` | 50 / 60 / 120 | 90 / 100 / 250 | 100 / 110 / 300 | 250 / 4,530 / 4,870 | 12 / 1 / 197 |
| `burst_jump_expiry` | `burst_q=100` | `SinceQueue_0notInI` / `SingleAnchor` / `HellyDeque` | 80 / 70 / 160 | 2,300 / 80 / 4,724 | 2,820 / 100 / 6,410 | 5,879 / 4,520 / 6,600 | 90 / 1 / 312 |
| `burst_jump_expiry` | `burst_q=1000` | `SinceQueue_0notInI` / `SingleAnchor` / `HellyDeque` | 90 / 70 / 160 | 130 / 80 / 230 | 664 / 100 / 5,344 | 35,680 / 4,560 / 62,580 | 824 / 1 / 3,059 |
| `burst_jump_expiry` | `burst_q=4000` | `SinceQueue_0notInI` / `SingleAnchor` / `HellyDeque` | 100 / 70 / 160 | 150 / 80 / 210 | 180 / **100** / 360 | 135,080 / **120** / 240,320 | 3,213 / **1** / 12,216 |

   - **关键洞察与诚实校验边界**：在 `burst_jump_expiry`（生成器参数 `burst_q = 4,000`，其中 `SinceQueue` 峰值队列长度为 3,213，`HellyDeque` 四个队列 `false_guards + deque_l + deque_u + excl_queue` 之和的峰值为 12,216）下，`SinceQueue` 与 `HellyDeque` 因批量弹出队列而在 `max` 呈现均摊重整尖峰（`135,080 ns` / `240,320 ns`），但其 `p99.9` 仍稳在 `180 ns` / `360 ns`；而 $0 \in I$ 时的专用监控器 **`SingleAnchor` 在 `burst_q = 4000` 下维持完全平坦的 `p50 = 70 ns`、`p99 = 80 ns`、`p99.9 = 100 ns`、`max = 120 ns`**。注：在 `claim4.rs` 基准脚手架中，`SinceQueue` 与 `SingleAnchor` 行均动态对照离线 `MergeRank` 参考输出断言 `parity_ok`；而 `HellyDeque` 在 `claim4.rs` 中的 `parity_ok: true` 为静态占位标志（多窗 Helly 奇偶正确性另在 RQ1/RQ3 的 Z3 与 CUDA 模拟器基准中检验）。

2. **零过期增长窗口克隆分离（`step_pure` vs `step_in_place`）**：
   - 纯函数持久化步进 `since_pure` 在 $n = 5{,}000$ 时耗时 **`102.1442 ms`**，累计克隆 `12,497,500` 个对象（估算克隆内存 **`799,840,000` bytes $\approx$ `799.8 MB`**）；改用原地更新 `since_in_place` 后，耗时降至 **`0.1560 ms`**（提速 **654.8x**），累计克隆 **`0` bytes**（且在 $n = 20{,}000$ 时仅耗时 `0.6145 ms`）。
   - 同理，`helly_pure` 在 $n = 2{,}000$ 时耗时 `129.3470 ms`、克隆 `5,997,000` 项（`863,568,000` bytes $\approx$ `863.6 MB`）；而 `helly_in_place` 仅需 `0.7156 ms`（提速 **180.7x**）且零克隆。

3. **`WindowBuffer::evict` 水位线有界内存（`[M-17]` Horizon Parity）**：
   - 在 $n = 250{,}000, W = 1{,}000, \text{stride} = 1{,}000$ 下，关闭驱逐时进程峰值物理内存 `VmHWM` 膨胀至 **`513,480 KiB`**（`250,000` 条活跃事件，`170.97 ms`）；启用 `WindowBuffer::evict` 后，驱动驱逐 `248,999` 条过期事件（`final_active_len = 1,001`, `max_active_len = 2,000`），`VmHWM` 降至 **`9,232 KiB`**（**55.6x** 内存压缩，耗时降至 `96.14 ms`），且保持 `Horizon Parity = True`。
   - 在逐事件步进驱逐（$n = 50{,}000, W = 1{,}000, \text{stride} = 1$）下，`VmHWM` 从 `164,564 KiB` 降至 `65,028 KiB`（`48,999` 条事件被驱逐，`max_active_len = 1,001`, `Horizon Parity = True`）。
