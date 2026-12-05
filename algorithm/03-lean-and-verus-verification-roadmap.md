# 03：Phase 2 Lean 4 形式化分块设计与 Phase 3 Verus 契约抽取蓝图

**文档版本**：Draft v1.1（2026-12-04，已吸收 `gpt-6.2-astra` 评审意见 `[C-1]`–`[C-5]`, `[M-1]`, `[M-4]`–`[M-18]`）  
**目的**：将 `00`–`02` 设计的算法与数据结构拆分为互不耦合的 Lean 4 形式化模块（供 `gpt-6.1-sol` 统筹 `deepseek-official-flash` 子代理分块完成证明），并定义经由离散可执行规约向 Rust/Verus 抽取的完整精化契约。

---

## 1. Phase 2：Lean 4 形式化规划（`crv-lean/` 独立包）

### 1.1 工程组织与只读保护原则
- **零侵入原则**：**严禁修改**既有目录 `formalization/` 与 `formalization-final/`，保持其哈希和编译产物完全不变。
- **新建独立 Lake 工程 `/home/heyang-li/research/Rv/crv-lean/`**：
  - 使用与 `formalization-final/lean-toolchain` 一致的工具链（`leanprover/lean4:v4.36.0`）和 Mathlib 修订版（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），复用缓存依赖；
  - 建置强制审计模块 `CrvAudit.lean`：验证全部声明不含 `sorryAx` 与 `native_decide`，仅依赖 `[propext, Classical.choice, Quot.sound]`。

### 1.2 三层语义-执行架构与 5 个解耦 Lean 模块

为了彻底打通实数数学语义与 Rust/Verus 可执行契约（解决 `[C-3]`, `[M-18]`），Lean 4 形式化采用**双层定理结构**：(1) 全实数域 `ℝ` 抽象模型论正确性定理；(2) 有理输入 `ℚ` 下的**可计算离散可执行规约（Computable Discrete Spec）**及其与实数语义的等价性证明 + 显式代价计数函数证明。

#### 模块 A：`CrvCore/TwoSidedLogic.lean`（双侧核心逻辑与基础引理）
- **核心定义**：
  - `IndexedTrace σ`（含非递减时间戳 `ts : Array ℚ` / `List ℚ`、`snapshots` 与全局起始索引 `baseIdx : Nat`）、`StrictTimes` 谓词；
  - `CoreFormula σ V`（采用 `Option V` 绑定表示，所有区间显式附带 `Interval.WellFormed` 前提），支持 LRA/NRA 原子、`rel`、可选 `tp`、布尔连接词、`Y_I, P_I, S_I, X_I, F_I, U_I`、`exAdom`、`exR`；
  - `CoreFormula.sat` 与仅保留公共片段 `{atom, rel, neg, conj, F_I, U_I, ex, exAdom}` 向 `EventSequence` 的嵌入式样板。
- **必证定理**：
  1. `indexedTrace_iff_eventSequence_of_strict`：在良构区间、严格递增时间戳与公共片段前提下，`IndexedTrace` 与 `Logic.lean` 语义完全等价；
  2. `sat_rename`、`bool_deMorgan_sound`（仅做布尔层 De Morgan 改写，**不盲目推动 $\neg$ 穿透时间算子**）以及作用域下推白名单 4 条引理（`exR_disj`, `exR_conj_indep`, `exR_once`, `exR_prev` 及 `F/X` 对偶）。

#### 模块 B：`CrvCore/HorizonAndBridge.lean`（视界局部性、前缀/水位线稳定与 Dogwood 双入口等价桥接）
- **核心定义**：
  - `horizon : CoreFormula σ V → Horizon`（$(\Delta^-, \Delta^+)$）、`PastOnly : CoreFormula σ V → Bool`、`guaranteedBoundVars : CoreFormula σ V → Finset V`、`EventGuardedAdom : CoreFormula σ V → Prop`；
  - `sliceTrace`（按连续下标区间 `lo ..= hi` 保留所有并列同秒事件与偏移 `baseIdx + lo`）；
  - Dogwood 忠实抽象语法与值模型 `DogwoodValue`（`Null` / `Int` / `Decimal` / `String` / `Entity` / `Array` / `Object` 及递归 `dom_eq`、`canonical`），以及**独立分离的双求值入口 `evalBool` 与 `evalRows`**（镜像 `eval_condition`, `eval_and`, `eval_since`, `match_occurrences`, `project_dedup`, `sum_column` 的 `i128` 累加单次 clamp 与 `Term::Arith` 逐节点饱和）。
- **必证定理**：
  1. `witness_localization`：若 `x ∈ guaranteedBoundVars φ` 且满足 `φ`，则 `ν x` 必落入切片保留位置的 `adom(S_k)` 中；
  2. `horizon_locality`：当视界有限且 `EventGuardedAdom φ` 时，`CoreFormula.sat τ i ν φ ↔ CoreFormula.sat (sliceTrace τ i (horizon φ)) (i - lo) ν φ`；
  3. `past_only_prefix_invariance`（仅需 `PastOnly φ ∧ EventGuardedAdom φ`）与 `watermark_stability`（允许未来算子，需 `t_wm > t_i + Δ⁺`）；
  4. `dogwood_evalBool_evalRows_sound_bridge`：在合法 `check.rs` 静态条件（闭合并满足左右绑定流顺序）、单调非递减时间戳、无 `i64` 乘减饱和溢出（或启用显式饱和兼容模式）及规范 `Decimal` 前提下，Dogwood 片段到 `crv-core` 关系/布尔双计划的转译与 `evalBool`/`evalRows` 逐点等价；另证在有效 `PartitionKey` + `MirrorRule::Strict` + 无全局 `tp`/`previous` 依赖下分区模式等价定理。

#### 模块 C：`CrvCompiler/HellyRQC.lean`（一级符号分裂与二级 Helly 区间交集编译器）
- **核心定义**：
  - `LinearAtom1D`、`signSplitCompile`；
  - 泛型域 `K`（`[LinearOrderedField K]`）上的 `LowerBound K` / `UpperBound K`、`leLower` / `leUpper` 全序、`hellyDecide` 4 步可计算函数（特别地，当输入为 `ℚ` 时完全可计算，且 `hellyCostWork` / `hellyCostDepth` 按统一递归树模型同时计量 `|L|, |U|, |E|, |G_0|`）。
- **必证定理**：
  1. `signSplit_sound`：参数化线性原子 $A(\bar{x}) \cdot z \bowtie B(\bar{x})$ 的三路符号分裂保持全实数语义；
  2. `hellyDecide_iff_exists_real`：先在全实数域 `ℝ` 上证明 `hellyDecide ℝ = true ↔ ∃ z : ℝ, ...`（利用开区间不可数而 `E` 有限，或 `exists_rat_btwn`），再证当边界均在 `ℚ` 中时 `hellyDecide ℚ = hellyDecide ℝ`（**可计算有理算法精确判定遍历全实数的量词**！）；
  3. `helly_exact_complexity`：证明树归约求值深度 $\le O(\log(|L| + |U| + |E| + |G_0| + 1))$ 且扫描工作量线性（在未命中闭单点分支跳过 `E` 列表遍历）。

#### 模块 D：`CrvCompiler/SortedCellRQC.lean`（三级有序胞腔 RQC 编译器与 `compileLRA` 主正确性）
- **核心定义**：
  - `SupportedLRAFragment` 检查器与 `compileLRA : CoreFormula σ V → Except CompileError (CTRAPlan σ V)`（显式实现作用域白名单、窗口局部关系原子坐标展开 `instantiateRel`、嵌套常量系数符号胞腔投影、一级 `SignSplit`、二级 `Helly` 与三级 `SortedCell`）；
  - 泛型 `samplePointsK` 与有理可执行版 `samplePointsQ : List ℚ → List ℚ`（排序去重后产生长度 $\le 2s+1$ 集合，空得 `[0]`）。
- **必证定理**：
  1. `instantiateRel_sound`：局部窗口快照上关系原子的坐标等式析取展开与原关系语义等价；
  2. `sorted_cell_sign_invariant` & `sorted_cell_rqc_complete`：对全实数原子集 `ℝ` 上胞腔符号恒定，及在有理参数/数据条件下 `samplePointsQ` 对遍历 `ℝ` 的量词完备；
  3. `symbolic_nested_projection_sound`：常量系数嵌套量词符号根投影保持纯仿射 LRA 语义；
  4. `compileLRA_sound`：**主定理**——对任意输入 $P$，若 `compileLRA P = .ok plan`，则对任意有理输入轨迹 $\tau$、下标 $i$ 及有理自由变量估值 $\nu_{\mathbb{Q}}$（即使内部存在量词遍历全实数 $\mathbb{R}$！），$\mathrm{evalPlan}(plan, \tau, i, \nu_{\mathbb{Q}}) = \mathrm{true} \iff \tau, i \models_{\nu_{\mathbb{Q}} \hookrightarrow \mathbb{R}} P$；
  5. `sortedCell_complexity_bound`：对同一离散求值电路直接统计 $|C| \le 2m + 1$、排序+求值 work $O(m \log^2 m + (2s+1)p)$ 与电路深度 $O(\log^2 m + d)$。

#### 模块 E：`CrvRuntime/ParallelAndOnline.lean`（离线双扫描并行算法与在线流式状态机）
- **核心定义**：
  - 显式带并行深度/工作量计数的组合子 `ScanTree`、窗口界算子 `computeBoundsMerge`（并行归并）与 `computeBoundsBSearch`（独立二分）、`parallelUntil` & `parallelSince`（附长度保证 `res.size = ts.size` 及安全 `Option (Fin n)` / 下标守卫）；
  - `SinceQueue`（`step` 含 `while` 循环过期淘汰）与 `SingleAnchor`（$0 \in I$ 特例）；
  - `HellyDeque`（完整包含 `false_guards` 队列、严格性保序 `D_L`/`D_U`、独立过期 `excl_queue` + `excl_counts` 计数表）。
- **必证定理**：
  1. `parallelUntil_correct` & `parallelSince_correct`（含 `res.size = ts.size` 与重时间戳/开闭端等价）；
  2. `parallelUntil_work_span`：分别证出 C2 并行归并版为 $O(n)$ work / $O(\log n)$ span，C1 二分版为 $O(n \log n)$ work / $O(\log n)$ span；
  3. `sinceQueue_invariant_and_sound`（维护历史保序过滤序列不变式）与 `sinceQueue_amortized_work`（$n$ 步总推弹 $\le 2n$）及 `singleAnchor_worst_case_O1`；
  4. `hellyDeque_step_correct`（与直接对窗口内事件应用 `hellyDecide` 100% 一致）与 `hellyDeque_complexity`（`D_L`/`D_U`/`false_guards` 均摊 $O(1)$ + 有序计数映射操作 $O(\log |W|)$）。

---

## 2. Phase 3：Rust + Verus 精化工程骨架与严格契约抽取（修正 `[C-5]`, `[M-16]`–`[M-18]`）

### 2.1 构建与验证一致性原则（消除“两套实现”隐患）
1. **单一可执行函数原则**：普通 `cargo test` 与 `cargo verus verify` **必须编译和验证完全同一份 `exec` 算法实现体**，禁止因 `#[cfg(verus_keep_ghost)]` 切换不同计算逻辑！`#[cfg]` 仅允许隐藏幽灵规格函数（`spec fn`）、证明引理（`proof fn`）与不变量断言。
2. **可信边界清单（Trusted Boundary Manifest）**：在 `crv-rust/TRUSTED.md` 中显式登记每一个 `#[verifier::external_body]` 或 `assume_specification`（如并行调度 `rayon::join` 包装器、多字大有理数 `BigRational` 底层接口），其余全部核心数据结构与状态机逻辑均接受 Verus 完整校验。

### 2.2 三层精化对接与严格 Verus 契约表

| Lean 4 离散可执行规约 | Verus 目标函数 / 结构 | 修正后的严格 Verus 契约（`spec` / `requires` / `ensures` / `invariant`） |
|---|---|---|
| `IndexedTrace` | `crv_core::trace::IndexedTrace` | 不变量：`forall\|i: int, j: int\| 0 <= i < j < self.ts.len() ==> #[trigger] self.ts[i] <= #[trigger] self.ts[j]`，并携带全局 `base_idx: usize` |
| `Interval.Contains`, `WellFormed` | `crv_core::interval::Interval` | 规约直接操作**有理数视图 `(int, int)`（分母 `> 0`）**，不再使用裸 `int`（支持分数秒窗口和有理差值）：`spec fn contains_rat(self, d: (int, int)) -> bool` + `invariant: self.well_formed()` |
| `ExactRat`（`Small` + `BigRational`） | `crv_core::num::ExactRat` | 抽象视图 `spec fn view_rat(&self) -> (int, int)`（要求 `denom > 0`，并定义有理等价 `rat_eq(a, b) := a.0 * b.1 == b.0 * a.1` 或互质规范形 `(0, 1)`）。`Small` 溢出检查覆盖加减、取负、变窄、分母乘积、交叉乘积及防溢出中点 `a + (b - a)/2`；**`Small` 与 `Big` 双分支共同保证 `ensures rat_eq(res.view_rat(), spec_op(a.view_rat(), b.view_rat()))`** |
| `HellyRQC.hellyDecide` | `crv_core::rqc::helly_decide` | `ensures res == helly_spec(guards@, lowers@, uppers@, excl@)`；另附 `proof fn` 证明 `le_lower` / `le_upper` 的传递性与反对称性（不将不可观测的执行计数写入 `ensures`，转由 ghost 状态位 `checked_e: bool` 记录并在辅助 `ensures` 验证仅闭单点触发） |
| `SortedCellRQC.samplePointsQ` | `crv_core::rqc::build_sample_points` | **强契约（修复 `[C-5]`）**：`ensures res@ == sample_points_spec(roots@)`（蕴含：空根 $\implies [0]$；任意根 $r \in \text{roots}$ 必在 `res` 中；所有开区间胞腔均含代表元；严格递增去重；`res.len() <= 2 * roots.len() + 1`）。另由外部组合函数契约保证输入根涵盖实例化子公式的所有变号点 |
| `SortedCellRQC.compileLRA` & `evalPlan` | `crv_core::compiler::compile_lra` / `eval_plan` | 若返回 `Ok(plan)`，则 `ensures eval_plan_spec(plan@, trace@, idx, env@) == eval_lra_spec(formula@, trace@, idx, env@)` |
| `parallelUntil` & `parallelSince` | `crv_parallel::offline::{parallel_until, parallel_since}` | **修复 `[C-5]`**：`requires ts.len() == theta.len() == eta.len() && mono(ts) && interval.well_formed()`；`ensures res.len() == ts.len()` 且 `forall\|i: int\| 0 <= i < res.len() ==> #[trigger] res[i] == until_spec(ts@, theta@, eta@, interval@, i)` |
| `SinceQueue` | `crv_parallel::online::SinceQueue::step` | 结构体不变量：`self.queue_ts@` 等于 ghost 历史在当前视界下的**保序过滤子序列**（`surviving_anchors_seq(old_hist_with_curr, interval)`，保留重项！）；`ensures`：`res == since_spec(hist_with_curr, interval@, hist_len - 1)` 且 `self.inv(hist_with_curr, interval@)` |
| `HellyDeque`（新增） | `crv_parallel::online::HellyDeque::step` | 结构体不变量：4 组独立结构各自与窗口内历史贡献序列同步（`D_L` 保持时间严格递增/非递减与界严格递减支配、`D_U` 对称、`false_guards` 为精确未过期假守卫列表、`excl_counts` 精确等于 `excl_queue` 多重集计数）；`ensures`：`res == helly_window_spec(window_events@, interval@)` |
| `HorizonAndBridge.sliceTrace` | `crv_parallel::online::WindowBuffer::evict` | **修复 `[M-17]`**：`requires cutoff_ts <= now_ts - max_horizon`；仅删除时间严格早于 `cutoff_ts` 的连续前缀并递增 `self.base_idx`；`ensures`：对任意固定 `PastOnly` 且守卫且视界 $\le \text{max\_horizon}$ 的公式，在**当前位置 `now`（及之后保留位置对应的未来增量推进）**上求值与未淘汰历史全集一致（不再对已被裁去依赖前缀的中间旧位置声明虚假等价） |
| `HorizonAndBridge.dogwood_bridge` | `crv_dogwood::TemporalAdapter` | 覆盖 `try_observe` 先检验后更新不变式、`evaluate` 返回全部叶 ID，及在无溢出与支持片段内输出与离散 `DogwoodEval` 规约等价 |

### 2.3 Verus/Z3 工程化实践准则
1. **显式 Trigger 与分离 NIA 引理**：所有数组长度与索引量化不变式一律显式标注 `#[trigger]`（例如 `#[trigger] res[i]`、`#[trigger] ts[i]`），防止 Z3 quantifier matching 循环；`ExactRat` 交叉乘积保序等非线性性质集中在独立小 `proof fn` 中通过 `by(nonlinear_arith)` 一次性证明，上层只调用线性序公理。
2. **Z3 差分测试记录规范**：在借助本地 `/usr/bin/z3` 对编译后的可执行计划做属性测试时，若 Z3 针对某个高次/复杂边界测试用例返回 `unknown` 或超时，单独记录为 `OracleInconclusive` 而不误报通过或误掩蔽差异。
