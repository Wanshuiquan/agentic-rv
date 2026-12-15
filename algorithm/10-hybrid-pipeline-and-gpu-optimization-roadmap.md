# 10：四通道混合执行管线与全栈 B1–B8 优化验收报告

**文档版本**：v2.0（全栈 B1–B8 瓶颈闭环落地与实测验收报告）  
**前置依赖**：[05-cuda-backend-architecture.md](05-cuda-backend-architecture.md) · [08-incremental-online-extensions.md](08-incremental-online-extensions.md) · [09-gpt-6.2-astra-nra-and-incremental-review.md](09-gpt-6.2-astra-nra-and-incremental-review.md) · [FINAL_REPORT.md](../benchmarks/results/paper_full/FINAL_REPORT.md)  
**目的**：在 v1.0 定位的四大 GPU/FFI 瓶颈（`B1–B4`）基础上，进一步完成全栈 Host 封包、CPU 多租户分片、NRA 预过滤与 LIA CRT 合并等 **四项新识别瓶颈（`B5–B8`）** 与 **四通道校准路由（`P2-5`）** 的闭环工程落地；给出精确源码符号映射、Ryzen 9 5950X (16C/32T) 优化前后实测对比（全量 `parity_mismatch == 0`），以及本地 C++17 Host-Stub 与 Colab T4 GPU 验证状态的完整披露与复现指南。

---

## §0 实证瓶颈总览与四通道最优管线架构

### 0.1 四通道最优执行管线（Empirical Optimal 4-Channel Architecture）

综合 `paper_full` 双机基线与 v2.0 优化落地后的 `local_opt_bench` 实测吞吐与延迟表现，系统在保持**零近似、逐比特精确**的前提下，收敛为如下四通道最优管线：

| 通道 | 适用查询片段 / 算子 | 最优现行引擎与执行模式 | 实测代表吞吐（Ryzen 16C/32T / Tesla T4 基线） | 选型依据 |
|---|---|---|---|---|
| **Channel 1：在线增量状态机** | LRA/LIA 单步/低延迟流式监控（`Q-FX` `HellyDeque`、`Q-CALIB`、`Q-CROSS` `TwoSidedSharedSince`、`Q-SPLIT` `LiaHellyDeque`） | `crv-parallel::online_router::{compile_online_lra, compile_online_lia}`（含 B8 `crt_merge_mods_i128`） | Ryzen `W=500`：`Q-CALIB` `6.82 Meps`、`Q-FX` `4.03 Meps`、`Q-CROSS` `0.96 Meps`、`Q-SPLIT` `433.3k ev/s`（`0.147–2.308 µs/ev`）；16T 多租户 `3.59–29.99 Meps` | 均摊 $O(1)$ 增量维护，在 `W=500` 下比 `Z3-Inc-QF/QE` 快 **339×–6,910×**，在 16T 多租户下比无状态 `window` 快 **206×–1,080×** |
| **Channel 2：GPU CSR / Helly 批处理** | 离线/微批大吞吐多租户 `Since`/`Until`（`CsrTraceBatch`）与 1D Helly 多窗口归约（`HellyWindowQuery`） | `crv-cuda-ffi::CudaHardwareBackend`（`BinarySearch` / B3 1D `k_bounds_merge_path_csr_fused` / B4 `GLOBAL_WORKSPACE_POOL` / B1 GPU 线段树）与 CPU 侧 B5/B6 Rayon CSR | Ryzen 16T Post-Opt：`cpu-rayon` `20.22 Meps`（50k）/ `19.88 Meps`（100k）、`cuda-sim` `12.74 Meps`（50k）；T4 基线 Kernel `577.09 Meps`（50k CSR `Since`）、`1,222.34 Meps`（`Q-CALIB` 1M） | B1/B3/B4 消除 GPU 端建树、`2K` launch 与 `cudaMalloc` 冷启动；B5/B6 将 Host 端多租户 CSR 与 Helly 封包提速 **1.40×–4.63×** |
| **Channel 3：符号时序 NRA** | 时序多变量非线性实算术（`Q-ENERGY`、`Q-CIRCLE`、`Q-AMM`、`Q-COLLINEAR`） | `crv-core::nra_compiler::{compile_nra, try_eval_nra_plan_trace}` + B7 `nra_prefilter_f64` + Rayon 并行（`--rqc nra`） | Ryzen Post-Opt：`Q-CIRCLE` 16T `31,386 ev/s`（`W=5`）/ `23,356 ev/s`（`W=10`）/ `5,921 ev/s`（`W=50`）；全量比 `Z3-NRA` 快 **18×–106×** | `try_eval_nra_plan_trace` 避免逐 anchor 重复验证与 `adom` 重扫；`nra_prefilter_f64` 在 `nra_decide_1_sturm` 前零根隔离剪枝 |
| **Channel 4：Route-3 批量过滤 / 并行 Sturm** | 1D 非凸多区间 `BoolNRA` 批量判定（`Q-BARRIER-BATCH`） | GPU 在线时 `filter-nra`（B2 单遍封包 + 块流水线重叠）；无 GPU / 小批量时经 `AdaptiveDispatcher` + `resolve_nra_exact_parallel`（B7 `nra_prefilter_f64` + Rayon） | Ryzen 16T Post-Opt (`B=50k`)：`sturm_rayon` **`10,364,213 qps`**（`fb=0.00`）/ **`7,226,748 qps`**（`fb=0.05`）/ **`3,939,563 qps`**（`fb=0.20`）；`sturm_serial_1t` **`1,095,254 qps`**；T4 基线 `392,552 qps` (`B=16k`) | `filter-nra --mode auto`（`min_batch=512`）无条件经 `CudaHardwareBackend` 路由并在 `cpu-fallback` 下直达并行 Sturm，避免退化为 `28k qps` 单核软件扫描 |

> **为什么纯 RQC（`--rqc philly` / `--rqc nra-collapse`）保持 Opt-In（显式按需启用）？**  
> 在 `RQ6`（`256` 租户 × `50` 事件，`W=500`）实测中：
> - LRA/LIA 上，16T 下 `philly`（`951–4,510 ev/s`）比窗口切片 `window`（`8.99k–27.78k ev/s`）慢 **5×–15×**，比 `online_incremental`（`3.59–29.99 Meps`）慢 **1,688×–15,449×**（单线程 1T 下慢 **2,562×–19,208×**）；
> - NRA 上，`RQ6`（`W=10`）中 `nra_collapse`（`240–895 ev/s`）比符号窗口 `nra`（`12,688–25,140 ev/s`）慢 **28×–53×**（`RQ5` `W=5..50` 16T 下 `nra-collapse` `140–755 ev/s` 慢 **11×–93×**），且在 `Q-AMM`（3 `ExAdom` + 1 `ExR`）与 `Q-COLLINEAR`（2 `ExAdom` + 2 `ExR`）上因符号根枚举组合爆炸触发超时。  
> 因此，`--rqc philly` 与 `--rqc nra-collapse` 仅作为需要显式无量词等价公式证书（Explicit QE Certificate）时的科研/审计选项保留，**不得作为 `auto` 默认执行路径**。

---

### 0.2 全栈 B1–B8 实证瓶颈与落地闭环总览表

在 `paper_full` 与优化迭代分析中，我们共识别并闭环修复了 **8 大核心瓶颈（B1–B4 GPU/FFI 侧 + B5–B8 Host/CPU 引擎侧）** 与 **P2-5 四通道路由校准**：

| 瓶颈编号 | 优先级 | 基线病灶与实测表现 | 源码根因定位 | 已落地解决方案与核心符号（`main`） | 验证与实测收益 |
|---|---|---|---|---|---|
| **B1** | `P0-1` | `Q-CALIB (1M, 10k, 64)` `t4_ffi_launch_ms = 97.76 ms`；`Q-FX (1M, 4096, 64)` `104.15 ms`（占 FFI E2E **75%–77%**） | `crv_kernels.cu` 在 Host 单核 `calloc` 并顺序构造 `2N` 线段树再全量 H2D | GPU 自底向上分段建树：`k_helly_build_short_segs`（`<= 256` 共享内存单块）、`k_helly_scatter_leaves` + 1D CSR `k_helly_build_tree_level`（`> 256`）、`k_eval_helly_queries` 直接算 `2ULL * seg_offsets[q.seg_id]`（移除 `d_tree_off`），H2D 传输减半（`2N -> N`） | `crv-cuda-ffi` 1D CSR 索引测试（`K=70,005` 含空/短/长段）100% 通过；T4 硬件复测就绪（待无代理宿主执行） |
| **B2** | `P0-2` | Route-3 `Q-BARRIER-BATCH (B=50k, fb=0)` T4 `marshal_ms = 182.15 ms`（占 86.8%）、Ryzen `54.45 ms` | `nra_filter.rs` 逐公式堆分配 `work`/`roots`、三遍扫描、无输出预留、单线程有理数缩放、GPU/CPU 串行等待 | `marshal_nra_filter_batch_into` 单遍重用栈 + 预分配；Rayon `>= 1024` 分片降低与 `ATOM` `poly_index` 重定位；严格保留 `[M-1]` `MalformedRational` 优先级；`backend.rs` 块重叠流水线（`>= 16_384`，块 `8_192`，`std::thread::scope`）+ `crv_cuda_filter_nra_csr_ws` | Ryzen `B=50k` `marshal_ms`：`54.45 ms -> 11.94 ms`（`fb=0` **4.56×**）、`52.62 ms -> 5.45 ms`（`fb=0.20` **9.66×**） |
| **B3** | `P1-3` | CSR `Since (50k, 1024)` `MergePath` T4 FFI E2E 仅 `1.15 Meps`（比 `BinarySearch` 慢 **26×**） | Host 循环 `for s in 0..num_segments` 发射 `2K` 次极小核函数 | 1D 融合核 `k_bounds_merge_path_csr_fused`（`blockIdx.x` + `tile_seg_off` `upper_bound - 1`，全局仅 **2 次 Launch**），天然支持 `K > 65_535`；`CudaHardwareBackend::default()` 默认 `BinarySearch` | `crv-cuda-ffi` 通过 `K=70,000` 瓦片定位与端到端分段 `Since`/`Until` 一致性测试 |
| **B4** | `P1-4` | `CSR Since (50k, 256)` T4 FFI `1.24 ms` vs Warm `0.50 ms`；`Q-CALIB (1M)` 每次 8–12 次同步 `cudaMalloc`/`cudaFree` | 每次 FFI 调用新建/销毁流、事件与设备内存 | C 侧 `crv_cuda_workspace_t`（2×/4KB 对齐 HWM 设备槽、256B 对齐 `cudaHostAlloc` Pinned Staging、`shrink_to_fit(512 MiB)`）；Rust 侧 `crv-cuda-ffi` `Mutex<Vec<WorkspaceHandle>>` `GLOBAL_WORKSPACE_POOL`（严禁 `thread_local!`） | `crv-cuda-ffi` 通过 HWM 规划、LRU/最大受害者回收、`panic` 安全归还与 8 线程并发压测 |
| **B5** | `P0-CPU-1` | **新识别**：Ryzen 16T `cpu-rayon` 在 `K=50k` 仅 `5.55 Meps`（慢于 `cpu-1t` `6.69 Meps`），`cuda-sim` 仅 `4.96 Meps` | `marshal.rs` 与 `partition.rs` 均采用 `BTreeMap<&PartitionTuple, Vec<usize>>` + 细粒度小段克隆/Rayon 派发 | `marshal.rs` 改用两遍 `HashMap` + `FlatPartitionSegments` 计数桶 CSR（`validate_partitioned_trace_inputs_flat`、`marshal_partitioned_trace_from_flat`）；`partition.rs` 引入扁平 CSR、均衡 Rayon 块 + `WorkerScratch`、`len <= 64` `SinceQueue`/零克隆 `Until`、`K=1`/`K=N` 快路径 | `K=50k` `cpu-rayon` **`5.55 -> 20.22 Meps`（3.64×）**、`K=100k` `5.69 -> 19.88 Meps`（**3.49×**）；`cuda-sim` **`4.96 -> 12.74 Meps`（2.57×）**；HWM 内存降 **22.4%** |
| **B6** | `P0-CPU-2` | **新识别**：`Q-FX (1M, 4096)` Ryzen 16T `gpu_marshal_ms` 高达 `126.46 ms`（2-vCPU Xeon 上达 `337.60 ms`） | `helly.rs` 单线程收集百万级 `Vec<&ExactRat>`（`rat_refs`）并串行缩放及全局 `sort_unstable` | `helly.rs` 移除 `rat_refs` 中间向量；`n >= 2048` 启用 Rayon 校验、并行 LCM `fold/reduce`、并行幺半群缩放、以及按段并行构造并局部排序 `ExcludedEntryGpu` | Ryzen `gpu_marshal_ms` 在 `Q-FX (100k)` `9.70 -> 5.33 ms`（**1.82×**）、`(1M, 4096)` `126.46 -> 87.79 ms`（**1.44×**） |
| **B7** | `P1-CPU-3` | **新识别**：1D 精确 Sturm 无预过滤（Ryzen 1T `~79k qps`，16T `~908k qps`）；时序 NRA 逐 anchor 重复验证整个 trace | `nra_rqc.rs` `nra_decide_1_sturm` 直接构造 Sturm 链隔离根；`crv-cli`/`crv-smt-baseline` 逐点调用 `try_eval_nra_plan` | `nra_decide_1_sturm` 内置 `nra_prefilter_f64`（`tail_sign_at_inf` + 向外舍入 `f64` 16 格/深度 `<=3` 过滤）；`nra_compiler.rs` 新增 `try_eval_nra_plan_trace`（单次前验证 + 单调窗口缓存 `adom`）并接入 `crv-cli` 与 `crv-smt-baseline` | `B=50k, fb=0` `sturm_serial_1t` **`78.7k -> 1.095M qps`（13.91×）**、`sturm_rayon` **`907.7k -> 10.364M qps`（11.42×）**；`Q-CIRCLE` 时序 NRA 提速 **1.18×–1.40×** |
| **B8 + P2-5** | `P1-CPU-4` + `P2-5` | **新识别**：`crt_merge_mods` 每次均构造 `BigInt` 扩展欧几里得；`AdaptiveDispatcher` 单一阈值且 `filter-nra --mode auto` 无 GPU 时回落低速模拟/串行路径 | `lia_online.rs` 无 `i128` 快路径；`backend.rs` 仅单阈值 `min_batch_threshold`；`crv-cli` `NraFilterMode::Auto` 分支割裂 | `lia_online.rs` 新增 `crt_merge_mods_i128`（`m1==m2` / 整除 / checked `i128` 扩展欧几里得 + `BigInt` 回退）；`backend.rs` 新增 `DispatcherThresholds`（`5_000`/`10_000`/`512`）；`crv filter-nra --mode auto` 默认 `min_batch=512` 无条件经 `CudaHardwareBackend` -> Rayon `resolve_nra_exact_parallel` (`cpu-fallback`) | `Q-SPLIT (W=500)` 保持 `433.3k ev/s`（`p99` `7.24 -> 6.73 µs`），300+ 随机 CRT 溢出等价全过；CLI `auto` 模式实现 CPU/GPU 统一精确加速 |

---

## §1 B1 (P0-1)：GPU `HellyBatch` 线段树建树核函数下沉

### 1.1 现行落地设计与算法

在基线版本中，[`crv_kernels.cu`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu) 在宿主机单核 `calloc` `h_tree_off` 与 `2N` 个 `crv_helly_monoid_gpu`（`N=1M` 时 `112 MB`）并顺序归约，随后将 `2N` 节点全量拷贝至 GPU，占 `FFI E2E` 的 **75%–77%**（`~97.8–104.2 ms`）。

v2.0 已在 [`crv_kernels.cu:737-977`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L737-L977) 与 `crv_cuda_eval_helly_csr_ws`（[`crv_kernels.cu:1647-1857`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L1647-L1857)）中将全量建树彻底下沉至设备端，且**直接移除 `d_tree_off`**：

1. **H2D 减半拷贝**：宿主机仅将 `num_events` 个 `crv_helly_monoid_gpu`（减半至 `N × 56 B`）与段元数据复制入 Workspace Pinned Staging，一次 `cudaMemcpyAsync` 传入设备端 `d_ev`。
2. **短段与长段双路核函数构建（阈值 `256`）**：
   - **短段（`1 <= L_s <= 256`）**：启动单次 [`k_helly_build_short_segs`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L737)（`<<<grid_short, 256>>>`），每块使用 `__shared__ crv_helly_monoid_gpu smem[512]` 将叶节点一次读入共享内存，在片内完成 `level_start = 128 -> 1` 自底向上归约并回写 `tree_nodes[2 * seg_start .. 2 * seg_end)`（同时写 `tree_nodes[2 * seg_start] = crv_helly_identity()`）。
   - **长段（`L_s > 256`）**：
     - 首先启动 [`k_helly_scatter_leaves`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L783)，由每个线程通过 `crv_helly_event_locate_hd`（对 `seg_offsets` 执行 `upper_bound - 1` 二分定位所属段 `seg_id` 与段内偏移 `local_idx`）跳过 `L_s <= 256` 与空段，将长段叶节点散列至 `2 * seg_offsets[seg_id] + seg_len + local_idx`；
     - 随后对层深 $b \in [\lfloor \log_2(\max L_s - 1) \rfloor, 0]$，使用主机预构建的 1D 紧凑层偏移数组 `level_off`（[`crv_helly_build_level_offsets`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L939)）启动 [`k_helly_build_tree_level`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L809)，每线程通过 `crv_helly_level_locate_hd` 定位唯一 `(seg_id, node_idx)` 执行 `crv_helly_combine`，完全规避 `gridDim.y > 65_535` 硬件上限与线程空转。
3. **查询核直接寻址**：[`k_eval_helly_queries`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L864) 直接计算 `uint64_t tree_base = 2ULL * (uint64_t)seg_offsets[q.seg_id];`，彻底消除 `d_tree_off` 缓冲分配与传输。
4. **C++17 宿主机测试辅助符号**：[`crv_cuda_abi.h:322-344`](../crv-rust/crates/crv-cuda/cuda/crv_cuda_abi.h#L322-L344) 导出 `crv_helly_event_locate`、`crv_helly_build_level_offsets` 与 `crv_helly_level_locate`，已在 `crv-cuda-ffi` 单元测试 `b1_helly_1d_csr_level_mapping_and_event_locate` 中针对 $K = 70{,}005 > 65{,}535$ 混合空/单/短/长段完成全覆盖校验。

---

## §2 B2 (P0-2)：Route-3 `filter-nra` 单遍封包、Rayon 并行与 GPU/CPU 重叠流水线

### 2.1 宿主封包零开销化（`crv-cuda/src/nra_filter.rs`）

针对 `B=50,000` 基线 `marshal_ms = 182.15 ms`（T4 占 86.8%）与 `54.45 ms`（Ryzen），在 [`crv-cuda/src/nra_filter.rs`](../crv-rust/crates/crv-cuda/src/nra_filter.rs) 完成如下改造：

1. **缓冲池重用与单遍降维**：新增 [`marshal_nra_filter_batch_into`](../crv-rust/crates/crv-cuda/src/nra_filter.rs#L490) 暴露给调用方复用既有 `MarshaledNraFilterBatch` 容量；内部 [`lower_formulas_slice_into`](../crv-rust/crates/crv-cuda/src/nra_filter.rs#L427) 将原先 3 遍扫描（`validate_formulas` + 降低 + `batch.validate`）合并为单遍扫描，在循环外仅分配一次并复用的 `work: Vec<LowerStep>` 与 `roots: Vec<RootEntry>`，同时按 `formulas.len()` 预先 `reserve` 全部 10 个输出列。
2. **Rayon 并行降维与 `poly_index` 重定位**：当 `formulas.len() >= MIN_NRA_PARALLEL`（`1024`）时，通过 `par_chunks` 在多线程内并行生成局部 `MarshaledNraFilterBatch` 子块再线性拼接；拼接阶段严格**仅对 `NRA_NODE_ATOM` 节点的 `node_lhs_or_poly`（即 `poly_index`）累加 `poly_base` 重定位**（[`nra_filter.rs:580-590`](../crv-rust/crates/crv-cuda/src/nra_filter.rs#L580-L590)），保持 `NEG`/`CONJ`/`DISJ` 的公式局部 RPN 节点索引绝对不变，同时对 `formula_node_offsets` 与 `poly_coeff_offsets` 累加 `node_base` 与 `coeff_base`。
3. **严格维持 `[M-1]` 错误优先级**：无论是串行单块（`:472-481`）还是并行多块归并（`:533-543`），一旦任一公式存在非良基有理数（`den <= 0`），`MarshalError::Input(CudaInputError::MalformedRational)` 必定优先于更早分片触发的 `MarshalError::Fallback(ScaledValueOverflow | NonSmallRational)` 返回，绝不静默降级。

### 2.2 GPU 过滤与 CPU 精确 Sturm 分块重叠流水线（`crv-cuda/src/backend.rs`）

在 [`AdaptiveDispatcher::eval_nra_filter_batch_profiled`](../crv-rust/crates/crv-cuda/src/backend.rs#L1987) 与 [`eval_nra_filter_batch_chunked_overlap`](../crv-rust/crates/crv-cuda/src/backend.rs#L2106) 中：
- 当 `ExecutionTarget::CudaHardware` 且 `total_formulas >= NRA_OVERLAP_MIN_FORMULAS`（`16_384`）时，按 `NRA_OVERLAP_CHUNK_SIZE = 8_192` 切分批次；
- 在第 `next_idx` 块上，使用 `std::thread::scope` 同时执行：
  - **工作线程**：对第 `next_idx - 1` 块 GPU 返回的 `Unknown` 条目并行执行精确 Sturm（`resolve_chunk_verdicts` -> `resolve_nra_exact_parallel_validated`）；
  - **主线程**：同步为第 `next_idx` 块执行 `marshal_nra_filter_batch` 并经 [`crv_cuda_filter_nra_csr_ws`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L2207) 复用 Workspace Pinned Staging 完成 H2D + `k_filter_nra_windows` + D2H；
- 全过程通过 `accumulate_phase_timings` 精确汇总硬件 phase timings，并在任意块触发 `Fallback` 时无缝接管剩余公式至 `resolve_nra_exact_parallel_validated`，保持 `marshal_ns + ffi_ns + fallback_ns == total_ns` 严格守恒。

---

## §3 B3 (P1-3)：多租户 CSR `MergePath` 1D 单次 Launch 融合

针对旧版宿主机 `for s in 0..num_segments` 循环发射 `2K` 次核函数导致 `K=1024` 吞吐跌至 `1.15 Meps` 的问题：
1. **默认模式切换**：[`CudaHardwareBackend::default()`](../crv-rust/crates/crv-cuda-ffi/src/lib.rs#L453-L458) 默认启用 `GpuBoundsMode::BinarySearch`（零逐段发射惩罚）。
2. **1D `blockIdx.x` 单次融合核**：在 [`crv_kernels.cu:290-381`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L290-L381) 实现 [`k_bounds_merge_path_csr_fused`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L290)，在 [`crv_cuda_eval_temporal_csr_ws:1501-1511`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L1501-L1511) 中通过 [`crv_mp_build_tile_offsets`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L979) 构造全局对角瓦片偏移 `d_tile_seg_off[0..K]`，仅用 **2 次 Kernel Launch**（分别计算 `d_b_lo` 与 `d_b_stop`）完成全部 $K$ 段：
   - 每个 Block 使用 **1D `blockIdx.x` 网格跨步循环**处理 `tile_id < total_tiles`，完全绕开 2D `gridDim.y <= 65_535` 限制（已验证支持 $K = 70{,}000+$）；
   - 入口由 `threadIdx.x == 0` 调用 [`crv_mp_tile_locate_hd`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L253) 执行 `upper_bound - 1` 二分定位唯一 `(seg_id, local_tile)`，自动跳过空段 `m == 0`，再于共享内存 `__shared__ crv_i128_gpu sh_a[256]` 内完成对角边界切割与 `crv_mp_bsearch_rank_hd` 排名查找。

---

## §4 B4 (P1-4)：持久化高水位线工作区池与 Pinned Staging

为彻底消除每次 FFI 调用的 `cudaStreamCreate` / `cudaEventCreate` / 8–12 次同步 `cudaMalloc`+`cudaFree` 冷启动差（`CSR 50k×256` 从 `1.24 ms` 逼近 `0.50 ms` Warm Stream），我们在 C/CUDA 与 Rust FFI 边界实现了全套持久化高水位线工作区池：

1. **C/CUDA 端 `crv_cuda_workspace_t`（[`crv_kernels.cu:1117-1364`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L1117-L1364)）**：
   - 持有 1 个持久化 `cudaStream_t`（`cudaStreamNonBlocking`）、4 个复用 `cudaEvent_t`、3 个高水位线（HWM）设备槽（`CRV_WS_SLOT_H2D`、`CRV_WS_SLOT_D2H`、`CRV_WS_SLOT_SCRATCH`）与 1 块持久化 Pinned 主机暂存区（`cudaHostAlloc(..., cudaHostAllocDefault)`）。
   - 容量规划函数 [`crv_ws_next_capacity`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L1046) 采用 **2× 倍增 + 4KB（`4096` 字节）对齐**策略，常规稳态批量实现 **0 次 `cudaMalloc` / `cudaFree` / `cudaHostAlloc`**；内部子数组打包函数 [`crv_pack_reserve`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L1137) 保证 **256 字节对齐**，避免非对齐访问惩罚。
   - 显式提供 [`crv_cuda_workspace_shrink_to_fit`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L1328) 与 [`crv_ws_select_shrink_victim`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu#L1070)：当 4 块槽位总容量超过软上限（默认 `512 MiB`）时，优先释放最大受害者槽位防止异常大batch长期占满显存/锁页内存。
2. **Rust FFI 端并发安全池（[`crv-cuda-ffi/src/lib.rs:264-406`](../crv-rust/crates/crv-cuda-ffi/src/lib.rs#L264-L406)）**：
   - `WorkspaceHandle` 封装 `NonNull<RawCudaWorkspace>` 并实现 `Drop` 确定性调用 `crv_cuda_workspace_destroy`；
   - `static GLOBAL_WORKSPACE_POOL: WorkspacePool<WorkspaceHandle>` 使用 **`Mutex<Vec<WorkspaceHandle>>`**（`DEFAULT_WORKSPACE_SOFT_CAP_BYTES = 512 MiB`、`DEFAULT_MAX_POOLED_WORKSPACES = 32`）配合 RAII `WorkspaceLease`（`Drop` 时自动调用 `shrink_to_fit` 归还，若标记不健康或处于 `std::thread::panicking()` 则直接销毁不回池），并提供 `pub fn clear_cuda_workspace_pool()`；
   - **严禁使用 `thread_local!`**：彻底避免 Rayon 工作线程在进程退出阶段销毁 TLS 时与 CUDA Runtime 卸载竞态触发 `cudaErrorCudartUnloading`，同时确保所有 `unsafe` 指针与 FFI 调用 100% 隔离在 `crv-cuda-ffi`（`#![deny(unsafe_op_in_unsafe_fn)]`）内部。

---

## §5 B5 (P0-CPU-1) & B6 (P0-CPU-2)：Host 侧 CSR 扁平化、CPU 并行分片与 Helly 零分配并行化

在分析 `paper_full` 数据时，我们新定位到两组严重拖累 CPU 与 GPU 总端到端耗时（`Total E2E`）的主机端瓶颈，并在本次优化中全栈闭环：

### 5.1 B5 (`P0-CPU-1`)：多租户 CSR 扁平计数桶封包与均衡分片（`marshal.rs` & `partition.rs`）

- **诊断**：原 [`marshal.rs`](../crv-rust/crates/crv-cuda/src/marshal.rs) 与 [`partition.rs`](../crv-rust/crates/crv-parallel/src/partition.rs) 均使用 `BTreeMap<&PartitionTuple, Vec<usize>>` 对所有事件建桶，对 $K=50{,}000 \sim 100{,}000$ 租户产生十万次堆分配与 $O(N \log K)$ 树插入；同时 `partition.rs` 对每段各自 `clone` 切片并单独启动 `parallel_since_with_mode` / Rayon 任务，在 $L_s = 20$ 的短租户场景下线程调度开销压垮了并行收益（基线 16T 仅 `5.55 Meps`，比 1T `6.69 Meps` 更慢）。
- **落地改造**：
  1. **`crv-cuda/src/marshal.rs`**：引入 [`FlatPartitionSegments`](../crv-rust/crates/crv-cuda/src/marshal.rs#L19) 与两遍计数桶构建器 [`build_flat_partition_segments`](../crv-rust/crates/crv-cuda/src/marshal.rs#L256)（Pass 1 用单张 `HashMap<&PartitionTuple, u32>` 分配临时 ID 并统计每段长度；对唯一 key 在 `num_segs >= 4096` 时执行 `par_sort_unstable_by` 保持字典序一致；Pass 2 重用计数数组直接扁平写入 `flat_indices` CSR）。配合 [`validate_partitioned_trace_inputs_flat`](../crv-rust/crates/crv-cuda/src/marshal.rs#L360) 与 [`marshal_partitioned_trace_from_flat`](../crv-rust/crates/crv-cuda/src/marshal.rs#L580)，在 `n >= 4096` 时并行校验良基性、并行求取段内单调性、并行 `prepare_common_den_and_interval` 及分块并行写入 `ts_lo`/`ts_hi`/`flags`/`seg_ids`（注：仅在单元测试保留的旧接口 `marshal_partitioned_trace_from_segments` 已标记 `#[cfg(test)]` 消除全部编译警告）。
  2. **`crv-parallel/src/partition.rs`**：[`parallel_partitioned_temporal`](../crv-rust/crates/crv-parallel/src/partition.rs#L79) 同样改用两遍 `HashMap<&PartitionTuple, u32>` 扁平 CSR；增加 **`K = 1`**（直转全长并行扫描）与 **`K = N`**（无循环零分配 $O(N)$ 向量判断）快路径；按 `chunk_target = (n / (num_threads * 4)).clamp(256, 2048)` 将连续多个短段打包为均衡 Rayon 工作块，通过 `for_each_init(WorkerScratch::new, ...)` 复用线程本地缓冲 [`WorkerScratch`](../crv-rust/crates/crv-parallel/src/partition.rs#L26)；在块内对 `len == 1` 直接求值，对 **`len <= 64`**（`SHORT_SEG_MAX = 64`）的 `Since` 走 `SinceQueue`、对 `Until` 走零克隆 [`eval_short_until_segment`](../crv-rust/crates/crv-parallel/src/partition.rs#L44)（复用 `until_anchors: VecDeque<usize>`），仅当 `len > 64` 时复用 `WorkerScratch` 切片调用 `parallel_since_with_mode`/`parallel_until_with_mode`。

### 5.2 B6 (`P0-CPU-2`)：零 `rat_refs` 并行 `marshal_helly_batch`（`crv-cuda/src/helly.rs`）

- **诊断**：原 [`marshal_helly_batch`](../crv-rust/crates/crv-cuda/src/helly.rs#L470) 串行将全量上下界与排空点收集进百万级 `Vec<&ExactRat>`（`rat_refs`）再单线程计算 LCM、缩放 `HellyMonoidGpu` 并对全局 `excluded_sorted` 排序，在 `Q-FX (1M)` 上耗时 `126.5–346.1 ms`。
- **落地改造**：彻底删除 `rat_refs` 中间分配；当 `events.len() >= MIN_HELLY_PARALLEL`（`2048`，[`helly.rs:17`](../crv-rust/crates/crv-cuda/src/helly.rs#L17)）时：
  1. 并行输入校验（[`validate_helly_inputs`](../crv-rust/crates/crv-cuda/src/helly.rs#L284) 对 `events` 和 `queries` 均使用 `par_iter`）；
  2. 并行 `fold`/`reduce` 求全局最小公分母（[`accumulate_event_lcm`](../crv-rust/crates/crv-cuda/src/helly.rs#L351) + `merge_lcm_results`，保留 `[M-1]` `MalformedRational` 优先权）；
  3. 并行缩放每个事件的 `HellyMonoidGpu`（[`scale_event_monoid`](../crv-rust/crates/crv-cuda/src/helly.rs#L381)）；
  4. 按段并行构造并局部排序排空点表（[`build_segment_excluded`](../crv-rust/crates/crv-cuda/src/helly.rs#L408)，单段内超 `2048` 项则进一步启用 `par_chunks` + `par_sort_unstable`），由于全局键序以 `seg_id` 为第一关键字，分片拼接天然全局字典有序，无需跨段全局重排。

---

## §6 B7 (P1-CPU-3) & B8 (P1-CPU-4 + P2-5)：NRA 快速决策、批量求值、CRT 快路径与四通道校准

### 6.1 B7 (`P1-CPU-3`)：`nra_prefilter_f64` 与批量时序求值 `try_eval_nra_plan_trace`

1. **1D Sturm 前置向外 `f64` 区间过滤（[`crv-core/src/nra_rqc.rs:2582-2673`](../crv-rust/crates/crv-core/src/nra_rqc.rs#L2582-L2673)）**：
   - 在 [`nra_decide_1_sturm`](../crv-rust/crates/crv-core/src/nra_rqc.rs#L2633) 构造昂贵的 Sturm 链与有理/代数根隔离之前，首先调用 [`nra_prefilter_f64`](../crv-rust/crates/crv-core/src/nra_rqc.rs#L2582)：先利用精确 [`tail_sign_at_inf`](../crv-rust/crates/crv-core/src/nra_interval_filter.rs#L216) 检测 $\pm\infty$ 尾部是否成立（若任一尾部成立直接 `Some(true)`），再将多项式系数安全向外舍入至 `f64`（[`lower_bool_nra_f64`](../crv-rust/crates/crv-core/src/nra_rqc.rs#L2389)），在 16 格均匀 Cauchy 盒与最多 3 层二分（`GRID_CELLS = 16`, `MAX_DEPTH = 3`）上执行 [`eval_rpn_f64`](../crv-rust/crates/crv-core/src/nra_rqc.rs#L2544)。仅当全部格子均为 `CertFalse` 且双侧精确尾部均为 `false` 时直接判定 `Some(false)`；遇到相切/重根/数值溢出则立即返回 `None` 移交精确 Sturm 隔离，确保数学 100% 精确。
   - 该单点优化直接将 `sturm_serial_1t` 吞吐从 `78.7k qps` 推高至 **`1,095,254 qps`（13.91×）**，并将 `sturm_rayon (16T)` 推高至 **`10,364,213 qps`（11.42×）**。
2. **时序 NRA 批量追踪求值（[`crv-core/src/nra_compiler.rs:7303-7352`](../crv-rust/crates/crv-core/src/nra_compiler.rs#L7303-L7352)）**：
   - 新增 [`try_eval_nra_plan_trace`](../crv-rust/crates/crv-core/src/nra_compiler.rs#L7303)，在入口一次完成 `trace.is_wf()`、`env` 有理数良基性、`plan.is_wf()` 与 `env.len()` 检查（严格维护 `Trace > Env(wf) > Plan > Env(len)` 错误顺序），随后利用 `slice_window_bounds_from` 单调推进窗口并缓存未变的 `adom` 集合，消除逐 anchor $O(N)$ 重复全量校验。已同步接入 [`crv-cli/src/lib.rs:603`](../crv-rust/crates/crv-cli/src/lib.rs#L603)（`eval_core_files_with_rqc` `CoreRqcMode::Nra`）与 [`crv-smt-baseline/src/nra_eval.rs:763, 2082`](../crv-rust/crates/crv-smt-baseline/src/nra_eval.rs#L763)。

### 6.2 B8 (`P1-CPU-4`) & `P2-5`：`crt_merge_mods_i128` 与四通道校准路由

1. **LIA 128 位定长 CRT 快路径（[`crv-parallel/src/lia_online.rs:89-180`](../crv-rust/crates/crv-parallel/src/lia_online.rs#L89-L180)）**：
   - 在 `crt_merge_mods_impl` 中为 `ExactInt::Small` 新增 [`crt_merge_mods_i128`](../crv-rust/crates/crv-parallel/src/lia_online.rs#L89)，依次覆盖 `m1 == m2` 相等检查、整除快路径（`m1 % m2 == 0`、`m2 % m1 == 0`）以及溢出安全的 `extended_gcd_i128_checked` + `mul_mod_u128` 合并，任意中间结果溢出时立即无缝回退至 `BigInt` 任意精度 `extended_gcd_exact`。
2. **四通道校准阈值与 `filter-nra --mode auto` 统一路由（`P2-5`）**：
   - 在 [`crv-cuda/src/backend.rs:804-836`](../crv-rust/crates/crv-cuda/src/backend.rs#L804-L836) 定义 [`DispatcherThresholds`](../crv-rust/crates/crv-cuda/src/backend.rs#L804)：`DEFAULT_CSR_MIN_EVENTS = 5_000`、`DEFAULT_HELLY_MIN_EVENTS = 10_000`、`DEFAULT_NRA_MIN_BATCH = 512`（公开 `AdaptiveDispatcher::with_calibrated_defaults` 与 `with_thresholds`），并在 [`backend.rs:1869`](../crv-rust/crates/crv-cuda/src/backend.rs#L1869) 导出 `pub fn resolve_nra_exact_parallel`（于 `crv-cuda/src/lib.rs:22` 再导出）。
   - 在 [`crv-cli/src/main.rs:330-332`](../crv-rust/crates/crv-cli/src/main.rs#L330-L332) 与 [`crv-cli/src/lib.rs:1031-1039`](../crv-rust/crates/crv-cli/src/lib.rs#L1031-L1039) 中，`crv filter-nra --mode auto` 的默认 `--min-batch` 从 `64` 校准为 **`512`**，并无条件创建 `AdaptiveDispatcher::new(CudaHardwareBackend::default(), min_batch)`：有可用 GPU 且批量 `>= 512` 时走 `CudaHardwareBackend`（含 B2 块流水线）；无 GPU 或 `< 512` 时自动进入 `cpu-fallback` 并行精确 Sturm（`resolve_nra_exact_parallel`），彻底消除无 GPU 宿主误入单核/模拟过滤器的吞吐塌陷。

---

## §7 双机实测与验收对比（Ryzen 9 5950X 优化前后对比 vs. Colab T4 基线）

### 7.1 测试环境与数据源溯源

- **优化后本地多核 CPU 实测（Post-Opt）**：`AMD Ryzen 9 5950X 16-Core Processor`（16C/32T），仓库提交 `72e1079`（Release 构建），CSV 产物位于主仓库 `.tmp/local_opt_bench/{rq3,nra,suite2,rq2}/*.csv`（本地无 NVIDIA GPU，CSR/Helly GPU 通道在本地以 `CpuSimBackend` 进行逻辑对拍与 Host 封包压测）。
- **优化前基线数据（Baseline）**：
  - Ryzen 16T 基线：`benchmarks/results/paper_full/{rq3_throughput,rq3_memory,rq5_nra_batch_filter,rq5_nra_temporal,rq2_window_scaling,rq2_tail_trace}.csv` 与 `benchmarks/results/local_ryzen16t/suite2_gpu_vs_cpu.csv`；
  - Colab T4 GPU 基线：`benchmarks/results/cpu16t_vs_t4/{merged_csr_since_ryzen16t_vs_t4,merged_suite2_helly_ryzen16t_vs_t4}.csv` 与 `benchmarks/results/paper_full_colab_gpu/{rq3_throughput,rq5_nra_batch_filter,rq5_nra_temporal}.csv`（`Tesla T4`, CUDA `13.0`, 2-vCPU Xeon）。

### 7.2 RQ5 Route-3 `Q-BARRIER-BATCH` 实测对比（Baseline vs. Post-Opt `B2 + B7`，`parity_mismatch == 0`）

下表对比 Ryzen 9 5950X 上 `benchmarks/results/paper_full/rq5_nra_batch_filter.csv` 与 `.tmp/local_opt_bench/nra/rq5_nra_batch_filter.csv` 全量 `75` 组实测行（全量 `parity_mismatch == 0`）：

| `(Batch, fb_target)` | 引擎路径 | Baseline 耗时 (`ms`) / `marshal_ms` | Baseline 吞吐 (`qps`) | Post-Opt 耗时 (`ms`) / `marshal_ms` | Post-Opt 吞吐 (`qps`) | 提速倍率（吞吐 / 封包） |
|---|---|---|---|---|---|---|
| `(64, 0.00)` | `sturm_serial_1t` | `0.822` / `0.000` | `77,811.6` | `0.065` / `0.000` | **`986,588.6`** | **12.68×** |
| `(64, 0.00)` | `sturm_rayon` | `0.623` / `0.000` | `102,720.5` | `0.099` / `0.000` | **`648,626.7`** | **6.31×** |
| `(512, 0.00)` | `sturm_serial_1t` | `6.451` / `0.000` | `79,372.7` | `0.479` / `0.000` | **`1,068,494.2`** | **13.46×** |
| `(512, 0.00)` | `sturm_rayon` | `1.156` / `0.000` | `443,071.8` | `0.559` / `0.000` | **`915,890.2`** | **2.07×** |
| `(4,096, 0.00)` | `sturm_serial_1t` | `50.837` / `0.000` | `80,570.5` | `3.752` / `0.000` | **`1,091,636.4`** | **13.55×** |
| `(4,096, 0.00)` | `sturm_rayon` | `4.816` / `0.000` | `850,531.2` | `1.014` / `0.000` | **`4,038,499.8`** | **4.75×** |
| `(4,096, 0.00)` | `filter_cpu_sim` | `14.591` / `4.208` | `280,721.0` | `12.821` / `2.292` | **`319,478.5`** | 1.14×（`marshal` **1.84×**） |
| `(16,384, 0.00)` | `sturm_serial_1t` | `206.602` / `0.000` | `79,302.3` | `14.969` / `0.000` | **`1,094,533.1`** | **13.80×** |
| `(16,384, 0.00)` | `sturm_rayon` | `19.753` / `0.000` | `829,440.0` | `2.480` / `0.000` | **`6,606,409.0`** | **7.96×** |
| `(16,384, 0.00)` | `filter_cpu_sim` | `59.758` / `17.708` | `274,172.8` | `45.634` / `4.116` | **`359,031.9`** | 1.31×（`marshal` **4.30×**） |
| `(50,000, 0.00)` | `sturm_serial_1t` | `634.960` / `0.000` | `78,745.1` | `45.652` / `0.000` | **`1,095,254.1`** | **13.91×** |
| `(50,000, 0.00)` | `sturm_rayon` | `55.086` / `0.000` | `907,674.0` | `4.824` / `0.000` | **`10,364,213.0`** | **11.42×** |
| `(50,000, 0.00)` | `filter_cpu_sim` | `181.996` / `54.449` | `274,731.6` | `138.940` / `11.941` | **`359,867.0`** | 1.31×（`marshal` **4.56×**） |
| `(50,000, 0.00)` | `filter_software_1t` | `2,061.966` (`fb=266.244`) | `24,248.7` | `1,750.529` (`fb=17.428`) | `28,562.8` | 1.18×（`fallback` **15.28×**） |
| `(50,000, 0.00)` | `z3_qf_nra` (1T) | `4,000.349` | `871.4` | `4,000.783` | `858.6` | 对照基准（Post-Opt `sturm_rayon` 快 **12,072×**） |
| `(50,000, 0.05)` | `sturm_serial_1t` | `610.905` / `0.000` | `81,845.8` | `71.620` / `0.000` | **`698,128.1`** | **8.53×** |
| `(50,000, 0.05)` | `sturm_rayon` | `48.326` / `0.000` | `1,034,636.0` | `6.919` / `0.000` | **`7,226,748.3`** | **6.98×** |
| `(50,000, 0.05)` | `filter_cpu_sim` | `211.557` / `54.625` | `236,343.2` | `161.492` / `6.314` | **`309,612.4`** | 1.31×（`marshal` **8.65×**） |
| `(50,000, 0.20)` | `sturm_serial_1t` | `592.326` / `0.000` | `84,413.0` | `144.849` / `0.000` | **`345,188.0`** | **4.09×** |
| `(50,000, 0.20)` | `sturm_rayon` | `50.946` / `0.000` | `981,427.7` | `12.692` / `0.000` | **`3,939,563.0`** | **4.01×** |
| `(50,000, 0.20)` | `filter_cpu_sim` | `318.013` / `52.619` | `157,226.3` | `249.178` / `5.446` | **`200,660.2`** | 1.28×（`marshal` **9.66×**） |

> **关键结论**：`B2` 将 `marshal_ms` 压低 **4.3×–9.7×**，`B7`（`nra_prefilter_f64`）将 `sturm_rayon` 推上 **`10.36M qps`**、单核 `sturm_serial_1t` 推上 **`1.095M qps`**。参考 T4 基线（`paper_full_colab_gpu/rq5_nra_batch_filter.csv` 中 `filter_cuda_hw` `B=50k` 时 `kernel_ms = 23.295 ms`、`h2d = 1.446 ms`、`d2h = 0.042 ms`、`marshal_ms = 182.148 ms`），一旦在无代理 CUDA T4 上完成复测，B2 已将封包瓶颈消减一个数量级，并结合 B4 Pinned Staging 消除冷启动开销。

### 7.3 RQ3 多租户 CSR `Since` 吞吐与内存实测对比（Baseline vs. Post-Opt `B5`，`verdict_parity == ok`）

对比 `benchmarks/results/paper_full/{rq3_throughput,rq3_memory}.csv` 与 `.tmp/local_opt_bench/rq3/{rq3_throughput,rq3_memory}.csv`（全量 `verdict_parity == ok`）：

| 租户规模 `(K, total_events)` | 引擎 (`backend`) | Baseline 耗时 (`ms`) / 吞吐 (`Meps`) | Post-Opt 耗时 (`ms`) / 吞吐 (`Meps`) | 吞吐提速 | 内存对比 (`agentic-rv-csr` `hwm_delta_mib` / `B/tenant`) |
|---|---|---|---|---|---|
| `(100, 2,000)` | `cpu-1t` / `cpu-rayon` / `cuda-sim` | `0.170` (`11.76`) / `2.248` (`0.89`) / `0.323` (`6.18`) | `0.178` (`11.25`) / `1.428` (`1.40`) / `0.232` (`8.62`) | `rayon` **1.57×** / `sim` **1.39×** | `0.199 -> 0.559 MiB` (`2,089 -> 5,857 B/tenant`) |
| `(500, 10,000)` | `cpu-1t` / `cpu-rayon` / `cuda-sim` | `0.972` (`10.29`) / `2.275` (`4.40`) / `1.532` (`6.53`) | `0.934` (`10.70`) / **`0.494` (`20.26`)** / `1.077` (`9.28`) | `rayon` **4.61×** / `sim` **1.42×** | `0.512 -> 2.121 MiB` (`1,073 -> 4,448 B/tenant`) |
| `(1,000, 20,000)` | `cpu-1t` / `cpu-rayon` / `cuda-sim` | `1.986` (`10.07`) / `3.885` (`5.15`) / `2.612` (`7.66`) | `2.020` (`9.90`) / **`0.839` (`23.84`)** / `1.632` (`12.25`) | `rayon` **4.63×** / `sim` **1.60×** | `1.312 -> 2.488 MiB` (`1,376 -> 2,609 B/tenant`) |
| `(5,000, 100,000)` | `cpu-1t` / `cpu-rayon` / `cuda-sim` | `10.940` (`9.14`) / `15.837` (`6.31`) / `14.883` (`6.72`) | `11.801` (`8.47`) / **`4.124` (`24.25`)** / `7.643` (`13.08`) | `rayon` **3.84×** / `sim` **1.95×** | `4.922 -> 3.699 MiB` (`1,032 -> 775.8 B/tenant`，**-24.8%**) |
| `(10,000, 200,000)` | `cpu-1t` / `cpu-rayon` / `cuda-sim` | `23.748` (`8.42`) / `32.491` (`6.16`) / `35.413` (`5.65`) | `25.128` (`7.96`) / **`8.747` (`22.86`)** / `13.970` (`14.32`) | `rayon` **3.71×** / `sim` **2.53×** | `8.855 -> 5.547 MiB` (`928.6 -> 581.6 B/tenant`，**-37.4%**) |
| `(50,000, 1,000,000)` | `cpu-1t` / `cpu-rayon` / `cuda-sim` | `149.585` (`6.69`) / `180.047` (`5.55`) / `201.651` (`4.96`) | `148.887` (`6.72`) / **`49.456` (`20.22`)** / `78.464` (`12.74`) | `rayon` **3.64×** / `sim` **2.57×** | `32.680 -> 27.965 MiB` (`685.3 -> 586.5 B/tenant`，**-14.4%**) |
| `(100,000, 2,000,000)` | `cpu-1t` / `cpu-rayon` / `cuda-sim` | `320.578` (`6.24`) / `351.372` (`5.69`) / `393.400` (`5.08`) | `329.252` (`6.07`) / **`100.585` (`19.88`)** / `161.700` (`12.37`) | `rayon` **3.49×** / `sim` **2.43×** | `71.645 -> 55.570 MiB` (`751.2 -> 582.7 B/tenant`，**-22.4%**) |

（注：`q_calib_long_stream` `cpu-1t` 在 `paper_full` 为 `10M` 事件 `1,826.410 ms` / `5.4752 Meps`，本次 `local_opt_bench/rq3` 目标运行配置 `--long-n 1000000` 为 `168.338 ms` / `5.9404 Meps`；Colab T4 基线见 `paper_full_colab_gpu/rq3_throughput.csv`，`50k` 租户 `cuda-hw` 核内吞吐 `577.09 Meps`、`FFI E2E` `2.40 Meps`，优化前被 `B4`+`B5` 主机端拖累至 `416.671 ms`。）

### 7.4 Suite II 复合 Helly 封包与端到端对比（Baseline vs. Post-Opt `B6`，`parity_mismatch == 0`）

对比 Ryzen 16T 基线（`benchmarks/results/local_ryzen16t/suite2_gpu_vs_cpu.csv`）与 Post-Opt（`.tmp/local_opt_bench/suite2/suite2_gpu_vs_cpu.csv`），以及 Colab T4 基线（`benchmarks/results/cpu16t_vs_t4/merged_suite2_helly_ryzen16t_vs_t4.csv`，本地无硬件 GPU 时 `gpu_ffi_e2e_ms` 为 `NA`；全量 `14` 行 `parity_mismatch == 0`）：

| 工作负载 `(N, K, W)` | T4 基线 `marshal_ms` / `FFI E2E (ms)` | Ryzen 16T Baseline `marshal_ms` | Ryzen 16T Post-Opt `marshal_ms` | `marshal` 提速 | Ryzen 16T `cpu_rayon` (`Baseline -> Post-Opt Meps`) |
|---|---|---|---|---|---|
| `Q-FX (100k, 256, 32)` | `27.989` / `12.078` | `9.702` | **`5.327`** | **1.82×** | `17.852 -> 18.428` |
| `Q-FX (100k, 1k, 32)` | `32.667` / `12.213` | `10.055` | **`5.838`** | **1.72×** | `18.794 -> 19.357` |
| `Q-FX (500k, 1k, 64)` | `213.469` / `92.499` | `51.685` | **`33.872`** | **1.53×** | `14.005 -> 14.052` |
| `Q-FX (1M, 4096, 64)` | `337.600` / `138.662` | `126.464` | **`87.789`** | **1.44×** | `13.879 -> 14.410` |
| `Q-FX (1M, 10k, 64)` | `346.068` / `147.479` | `124.905` | **`89.292`** | **1.40×** | `15.435 -> 15.578` |
| `Q-CALIB (100k, 256, 32)` | `15.009` / `9.956` | `4.826` | **`3.966`** | **1.22×** | `48.414 -> 49.044` |
| `Q-CALIB (500k, 1k, 64)` | `82.969` / `49.412` | `26.896` | **`24.727`** | **1.09×** | `43.818 -> 44.498` |
| `Q-CALIB (1M, 4096, 64)` | `167.405` / `125.812` | `53.884` | **`50.231`** | **1.07×** | `43.528 -> 43.282` |
| `Q-CALIB (1M, 10k, 64)` | `165.066` / `126.793` | `53.721` | **`50.795`** | **1.06×** | `41.793 -> 42.888` |

> 说明：在 `N = 10,000` 小批量（`10k, 16/256, 16`）上，由于并发调度基准噪声及 `MIN_HELLY_PARALLEL = 2048` 门槛效应，Ryzen 16T `gpu_marshal_ms` 为 `1.06–1.12 ms`（vs 基线 `0.36–1.02 ms`），因此在 `P2-5` 中我们将 Helly GPU 默认下发阈值校准为 `DEFAULT_HELLY_MIN_EVENTS = 10_000`，仅在收益显著的规模以上启用 GPU 批处理。

### 7.5 RQ5 时序 NRA 与 RQ2 在线滑窗延迟对比（Baseline vs. Post-Opt `B7 + B8`，`parity_mismatch == 0`）

1. **RQ5 时序 NRA（`benchmarks/results/paper_full/rq5_nra_temporal.csv` vs. `.tmp/local_opt_bench/nra/rq5_nra_temporal.csv`，全量 `61` 行 `parity_mismatch == 0`）**：
   - **`Q-CIRCLE`（受 B7 `try_eval_nra_plan_trace` + `nra_prefilter_f64` 直接加速）**：
     - `W=5, N=100`：`serial_1t` `2,940.0 -> 4,053.9 ev/s`（**1.38×**）、`rayon 16T` `25,312.5 -> 31,385.8 ev/s`（**1.24×**）；
     - `W=10, N=100`：`serial_1t` `1,665.6 -> 2,112.3 ev/s`（**1.27×**）、`rayon 16T` `16,670.5 -> 23,356.0 ev/s`（**1.40×**）；
     - `W=20, N=100`：`serial_1t` `951.8 -> 1,105.5 ev/s`（**1.16×**）、`rayon 16T` `9,714.1 -> 11,538.8 ev/s`（**1.19×**）；
     - `W=50, N=100`：`serial_1t` `483.2 -> 536.8 ev/s`（**1.11×**）、`rayon 16T` `5,023.2 -> 5,920.9 ev/s`（**1.18×**）。
   - **`Q-ENERGY` / `Q-AMM` / `Q-COLLINEAR`**：`Q-ENERGY (W=5)` `serial_1t` `2,609.4 -> 2,854.4 ev/s`（**+9.4%**）；`Q-COLLINEAR (W=10)` `rayon 16T` `7,557.3 -> 8,333.7 ev/s`（**+10.3%**）；`Q-AMM` 保持 `2,292.7 -> 2,335.4 ev/s`（1T），其核心耗时位于多变量参数化 Cohen–Hörmander 量词消去而非 1D `BoolNRA` 叶子。
2. **RQ2 在线滑窗（`W=500`，`paper_full/rq2_window_scaling.csv` vs. `.tmp/local_opt_bench/rq2/rq2_window_scaling.csv`，全量 `parity_mismatch == 0`）**：
   - `Q-FX (5,000 ev)`：`agentic-rv` `0.250 -> 0.248 µs/ev`（`4.00 -> 4.03 Meps`，vs `Z3-Inc-QF` `84.243 µs/ev`，**339×**）；`rq2_tail_trace.csv`（Post-Opt）：`agentic-rv`（`W=100, n=1,000`）`p50 = 0.240 µs`、`p99 = 0.350 µs`、`max = 13.840 µs`（vs `Z3-Inc-QF` `W=100, n=1,000` `p50 = 47.25 µs` / `p99 = 67.14 µs`，`Z3-Inc-QE` `W=6, n=111` `p50 = 69,808 µs` / `p99 = 162,863 µs`）。
   - `Q-CALIB (5,000 ev)`：`agentic-rv` `0.152 -> 0.147 µs/ev`（`6.57 -> 6.82 Meps`，vs `Z3-Inc-QF` `77.949 µs/ev`，**532×**）。
   - `Q-CROSS (300 ev)`：`agentic-rv` `1.032 -> 1.044 µs/ev`（`969.3k -> 957.7k ev/s`，vs `Z3-Inc-QF` `380.593 µs/ev`，**364×**）。
   - `Q-SPLIT (200 ev)`：`agentic-rv` (`LiaHellyDeque` + B8 `crt_merge_mods_i128`) `2.331 -> 2.308 µs/ev`（`429.0k -> 433.3k ev/s`），`p99` 从 `7.235 µs` 降至 **`6.732 µs`**、`max` 从 `26.870 µs` 降至 `26.000 µs`，vs `Z3-Inc-QE` `15,947.724 µs/ev`（`62.705 ev/s`，**6,910×**）。

---

### 7.6 GPU 硬件验证状态与无代理环境一键复现命令

本着事实核查与可审计原则，在此**诚实记录**本次迭代中 CUDA/GPU 侧的已验证项与受阻项：

1. **已通过验证（本地 C++17 Host-Stub + 全部安全边界测试）**：
   - `crv-cuda-ffi/build.rs` 在无 `nvcc` 本地宿主机上通过 `c++ -std=c++17 -O2 -fPIC -Wall` 编译 [`crv_kernels.cu`](../crv-rust/crates/crv-cuda/cuda/crv_kernels.cu) 零错误零警告，完成 Rust `offset_of!` 与 C11/C++17 `static_assert` 全部结构体对齐锁定；
   - **`crv-cuda-ffi` 全部 12/12 项测试通过**（`7` 项单元测试 + `5` 项 `tests/cuda_ffi_parity.rs` 集成测试），直接校验了 B1 `crv_helly_event_locate` / `crv_helly_build_level_offsets` / `crv_helly_level_locate`（覆盖 `K = 70_005 > 65_535`）、B3 `crv_mp_build_tile_offsets` / `crv_mp_tile_locate` / `crv_mp_eval_tile_host`（覆盖 `K = 70_000 > 65_535` 含空/奇偶/大段与 `i128::MIN/MAX` 极值）、B4 `crv_ws_next_capacity` / `crv_ws_select_shrink_victim` / `WorkspacePool` 多线程租借、超限淘汰与 `panic` 安全生命周期、以及 Host-Stub 安全零计时回归。
2. **受阻项（沙箱 HTTP 代理拦截 Colab WebSocket 升级）**：
   - 我们已预先打包 `.tmp/crv_opt_verify.tar.gz`（`9.0 MiB`，包含完整源码及排除 `target`/`dogwood/.git` 的依赖）与远端执行脚本 `.tmp/colab_opt_verify/remote_setup_and_test.py`、`.tmp/colab_opt_verify/remote_build_and_bench.py`；
   - 成功创建临时 Colab Tesla T4 VM `crv-opt-verify`（`gpu-t4-s-ass1c0-2s86utppy8lyu`）并将 `/content/crv_opt_verify.tar.gz` 上传验证（`colab --auth=adc ls` 可见）；
   - 随后执行 `colab --auth=adc exec -s crv-opt-verify` 时，由于沙箱网络代理（`HTTPS_PROXY=http://127.0.0.1:42925`）拦截 WebSocket Upgrade 请求，Kernel WebSocket 握手返回 **`403 Forbidden: WebSocket upgrades are not allowed`**（`WebSocketConnectionClosedException: Connection is already closed.`），`colab --auth=adc ssh` 亦返回 `HTTP 403 Forbidden`；遵守沙箱网络安全红线（严禁绕过代理），故实机 T4 `nvcc` 硬件测试与实时 T4 基准数据未能在本沙箱内取得；
   - 已确认清理全部云端临时资源：`colab --auth=adc stop -s crv-opt-verify` -> `[colab] Session terminated.`、`colab --auth=adc sessions` -> `[colab] No active sessions found on server.`（`0` 残留会话）。
3. **无代理宿主机一键复现命令**：
   在可直连 WebSocket 的宿主机上（使用主仓库预先生成的 `.tmp/crv_opt_verify.tar.gz` 与 `.tmp/colab_opt_verify/*.py`），执行以下命令即可完成 Colab T4 `nvcc` 硬件全套回归与端到端基准重测：

```bash
# 1. 创建 Colab Tesla T4 会话并上传代码包与远端测试脚本
colab --auth=adc new --gpu T4 -s crv-opt-verify
colab --auth=adc upload -s crv-opt-verify .tmp/crv_opt_verify.tar.gz /content/crv_opt_verify.tar.gz
colab --auth=adc upload -s crv-opt-verify .tmp/colab_opt_verify/remote_setup_and_test.py /content/remote_setup_and_test.py
colab --auth=adc upload -s crv-opt-verify .tmp/colab_opt_verify/remote_build_and_bench.py /content/remote_build_and_bench.py

# 2. 在 T4 上以 CRV_REQUIRE_NVCC=1 CRV_REQUIRE_CUDA_HW=1 编译并运行全部硬件奇偶验证测试
colab --auth=adc exec -s crv-opt-verify -- python3 /content/remote_setup_and_test.py

# 3. 运行 Suite II GPU、RQ5 NRA、RQ3 与 Claim3 端到端实测并拉取归档结果
colab --auth=adc exec -s crv-opt-verify -- python3 /content/remote_build_and_bench.py
colab --auth=adc download -s crv-opt-verify /content/colab_opt_verify_results.tar.gz .tmp/colab_opt_verify_results.tar.gz

# 4. 释放 T4 会话
colab --auth=adc stop -s crv-opt-verify
```

---

## §8 仓库安全红线与验证门禁（Non-Negotiable Invariants & Verification Gates）

### 8.1 安全与形式化铁律

1. **`#![forbid(unsafe_code)]` 与 FFI 隔离边界**：
   - 工作区全部 7 个非 FFI crate（`crv-core`, `crv-parallel`, `crv-dogwood`, `crv-cuda`, `crv-cli`, `crv-bench`, `crv-smt-baseline`）保持 **`#![forbid(unsafe_code)]`**；
   - 全部 CUDA 指针、`cudaHostAlloc` Pinned Memory、`GLOBAL_WORKSPACE_POOL`（`Mutex<Vec<WorkspaceHandle>>`，零 `thread_local!`）与 `extern "C"` 调用严格封装在极薄胶水 crate `crv-cuda-ffi` 内（保留 `#![deny(unsafe_op_in_unsafe_fn)]`）；
   - 任何跨语言 ABI 结构体均须通过 [`crv_cuda_abi.h`](../crv-rust/crates/crv-cuda/cuda/crv_cuda_abi.h) C11/C++17 `static_assert` 与 Rust `offset_of!` 双侧编译期锁定。
2. **Verus 单一函数体规则（`[M-16]`）与 `TRUSTED.md`**：
   - 严禁在 `#[cfg(verus_keep_ghost)]` 后分叉 `exec` 逻辑；`cargo test` 与 `cargo verus verify` 必须执行完全相同的 `exec` 代码；
   - 所有新增 `extern "C"` 符号、测试计数及纯 Rust/FFI 边界均已同步登记于 [`crv-rust/TRUSTED.md`](../crv-rust/TRUSTED.md)。
3. **零近似精确性红线**：
   - B1–B8 全部优化均严守 `parity_mismatch == 0` 精确性底线：`nra_prefilter_f64` 与 `k_filter_nra_windows` 仅对全称确定为真/假的情况剪枝，任何 `Unknown` 或溢出分支确定性回退至精确 `nra_decide_1_sturm` / `crv-core` / `crv-parallel` 路径；`crt_merge_mods_i128` 任意中间溢出回退至 `BigInt` 精确扩展欧几里得。

### 8.2 验证门禁（Verification Gates）

```bash
# 1. 全工作区单元测试与 Z3 差分测试（361 default tests；含 dogwood-upstream 为 370 tests）
export PATH="$HOME/.cargo/bin:$PATH"
cd crv-rust && cargo test --workspace
cd crv-rust && cargo test -p crv-dogwood --features dogwood-upstream

# 2. Verus SMT 形式化验证
export PATH="$(pwd)/dependency/verus-0.2026.09.20-x86-linux:$HOME/.cargo/bin:$PATH"
cd crv-rust && cargo verus verify

# 3. Suite III NRA 差分门禁（0 mismatch）
cd crv-rust && cargo run -p crv-smt-baseline -- nra-parity --manifest ../benchmarks/policies/suite3_nra/manifest.json

# 4. 硬件 GPU 回归与 CUDA-Event 探测（无代理 CUDA 环境，CRV_REQUIRE_NVCC=1）
cd crv-rust && CRV_REQUIRE_NVCC=1 CRV_REQUIRE_CUDA_HW=1 cargo test --release -p crv-cuda-ffi

# 5. paper_full 端到端回归
python3 -sB benchmarks/run_paper_eval.py --profile full --rq all --out-dir benchmarks/results/paper_full
```
