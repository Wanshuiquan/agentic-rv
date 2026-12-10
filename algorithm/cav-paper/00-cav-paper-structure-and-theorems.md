# CAV 论文正文组织架构（Sections 1–6）与核心定理设计（基于 Lean 4 形式化与 Rust 原型实测提炼）

> **目标会议**：CAV（Springer LNCS 格式，正文建议 **16–18 页** + References + Appendix；对应可编译 LaTeX 稿件位于 [`overleaf/main.tex`](file:///home/heyang-li/research/Rv/overleaf/main.tex) 及 [`overleaf/sections/`](file:///home/heyang-li/research/Rv/overleaf/sections/)）  
> **核心定位**：面向 AI Agent 安全护栏与高吞吐遥测流监控的**机械化验证运行时验证引擎（`agentic-rv` / CRV）**——面向双排序、双向有界度量一阶时序逻辑（$\mathcal{L}_{\text{CRV}}$），既提供 AWS Dogwood 安全片段的双模式等价桥与严格单调迹等价桥，又支持**无限域线性实数与整数算术存在量词（LRA/LIA）**；通过分层静态量词坍缩编译为**迹无关的执行计划（在运行时无 SMT 调用地执行精确坍缩）**，在单元代价算术模型下实现在线均摊常数步双端队列维护（当 $0 \in I$ 时 `SingleAnchor` 达严格最坏 $O(1)$ 抽象步数与单槽空间）、离线并行 `DualScan` 的 Lean $O(N)$ Work / $O(\log N)$ Span 代价界（配合多租户 CSR CUDA 架构），以及固定规范化语言的 $\text{DLOGTIME-Uniform TC}^0$ 成员资格认证。

---

## 全局页数预算与材料索引（Page Budget & Source Map）

| 章节 | 建议页数 | 核心内容 | 对应详细萃取专题 |
|---|---:|---|---|
| **Section 1: Introduction** | ~2.25 页 | 动机案例（未观测连续参数与整数配额）、三大技术壁垒、四项核心贡献 | 综合 [`01`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/01-lean-semantics-horizon-dogwood.md)–[`05`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/05-rust-verus-cuda-and-experiments.md) |
| **Section 2: Preliminaries** | ~2.25 页 | 位置索引事件流 `IndexedTrace`、同时刻 Tie-Breaking、AWS Dogwood 安全片段、演示案例与基准策略区分 | [`01-lean-semantics-horizon-dogwood.md`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/01-lean-semantics-horizon-dogwood.md) |
| **Section 3: Query Language, Semantics, and Expressiveness** | ~3.5 页 | $\mathcal{L}_{\text{CRV}}$ 双分类语法与静态检查、**Lemma 1**（实/整数局部性与水位线稳定）、**Theorem 1–3**（Dogwood 双桥、$\mathcal{L}_{\mathrm{adom}}(<,=,C)$ 分离与 LIA/LRA 分离） | [`01`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/01-lean-semantics-horizon-dogwood.md), [`02`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/02-lean-lra-rqc-and-compiler.md), [`03`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/03-lean-lia-rqc-and-compiler.md) |
| **Section 4: Monitoring Algorithms, Complexity, and Mechanization** | ~5.0 页 | Tier 1–3 LRA/LIA RQC 与虚拟替换（**Theorem 4**）、在线队列与 `HellyDeque`（**Theorem 5**）、离线 `DualScan`/CUDA CSR/`Uniform-TC^0`（**Theorem 6**）、Lean 4 + Verus TCB 审计 | [`02`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/02-lean-lra-rqc-and-compiler.md), [`03`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/03-lean-lia-rqc-and-compiler.md), [`04`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/04-lean-online-parallel-and-tc0.md), [`05`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/05-rust-verus-cuda-and-experiments.md) |
| **Section 5: Experimental Evaluation** | ~3.5 页 | RQ1 一次编译复用与 Z3 闭包、RQ2 Dogwood 3 路对标（含 B2 近持平与 Suite C 聚合逆转）、RQ3 并行与大数交叉、RQ4 在线尾延迟与零拷贝/驱逐 | [`05-rust-verus-cuda-and-experiments.md`](file:///home/heyang-li/research/Rv/algorithm/cav-paper/05-rust-verus-cuda-and-experiments.md) |
| **Section 6: Related Work & Conclusion** | ~1.0 页 | 对比 MonPoly/VeriMon、嵌入式有限模型论（Benedikt–Libkin）、Cedar/Dogwood、流式并行扫瞄与 SMT 基线 | 综合 + [`legacy_fo_tc0.tex`](file:///home/heyang-li/research/Rv/overleaf/legacy_fo_tc0.tex) |

---

## Section 1. Introduction（约 2.25 页）

### 1.1 动机与核心矛盾（Motivating Scenario）
现代 AI Agent 工具调用网关（如基于 Cedar 策略的 AWS Dogwood）与高频金融/具身遥测总线不仅需要检查离散实体关系的历史时序约束，还越来越频繁地涉及**存在未知连续参数或离散整数配额的窗口一致性判定**：
* **未观测连续参数校准（演示案例 $\varphi_{\mathrm{cal}}$）**：在窗口 $[0,\Delta]$ 内，所有观测事件均要求存在同一未知基准 $x \in \mathbb{R}$：
  $$\varphi_{\mathrm{cal}} \equiv \exists x \in \mathbb{R}.\ \blacksquare_{[0, \Delta]}\ \forall_{\text{adom}} l, u, s.\ \big(\text{Obs}(l, u, s) \implies (l < x < u \land x \neq s)\big).$$
  当窗口收紧为开区间 $(b, c)$ 且 $b, c, s \notin (b, c)$ 时，真实证人（如中点 $x^\star = (b+c)/2$）从未出现在活跃域 $\text{adom}(\tau)$ 中，故直接枚举 $\text{adom}(\tau_{\le i})$ 的求值策略必然失败；更进一步，简单仿射合成查询如 $\exists_{\mathrm{adom}} a, b.\ (\text{Pair}(a, b) \land \exists x \in \mathbb{R}.\ (x = 2a \land x < b))$ 在仅含序和等号的活跃域逻辑 $\mathcal{L}_{\mathrm{adom}}(<, =, C)$ 中根本无法表达。
* **离散整数整除与格点空隙**：在整数域下，整除性查询 $\varphi_{\mathrm{even}} \equiv \exists_{\mathrm{adom}} y.\ (\text{Val}(y) \land \exists x \in \mathbb{Z}.\ 2x = y)$ 超出实闭域算术表达能力，而 $1 < 2x < 2$ 等格点空隙（以及实际基准 `Q-SPLIT` 中的模 2 约束 $z \equiv 0 \pmod 2$）也会令实数松弛与整数可行性分道扬镳。

传统监控器（Dogwood、MonPoly、VeriMon）主要面向基于观测常量的安全范围（Safe-Range）活跃域查询（以及 Dogwood 行模式中的局部等式绑定/聚合），不执行一般无限域线性算术存在量词消去。另一方面，尽管 Benedikt & Libkin (JACM 2000) 的自然-活跃坍缩定理在理论上表明未来时态、严格时间戳（无过去算子与同时刻关系）下的 $(\mathbb{R}; <, +, \cdot)$ 公式可坍缩为平坦数据库 $S^+(M)$ 上的活跃域 FO（从而建立 $\mathrm{TC}^0$ 数据复杂度**成员资格**），若朴素地按通用坍缩结果求值，可能将单变量时序窗口转化为跨多时间戳的 $\Theta(W^2)$–$\Theta(W^d)$ 关系连接，或在运行时按事件调用通用 SMT 量词消去而非编译为确定性、迹无关的算术计划。

### 1.2 三大技术挑战与四项核心贡献
三大技术挑战：（1）同时刻事件（$\tau_i = \tau_{i+1}$）下的位置索引语义与无活跃域泄露的视界安全驱逐；（2）将带无限域量词的策略一次性静态编译为不含运行时 SMT 调用的执行计划，实现单元算术下的 $O(1)$ 均摊双端队列维护（$0 \in I$ 时最坏 $O(1)$ 抽象步）与形式化 $O(N)$ Work / $O(\log N)$ Span 并行扫描；（3）跨 Lean 4、Verus 与可信边界（TCB）包装器的机械化一致性保证。四项核心贡献与实测指标同步对齐后文 Sections 3–5。

---

## Section 2. Preliminaries（约 2.25 页）

### 2.1 位置索引事件流与同时刻消歧（Event Sequences & Simultaneous Ties）
* **精确算术约定**：符号常量域 $\mathbb{S}$ 与数值域 $\mathbb{D} \in \{\mathbb{Q}, \mathbb{R}, \mathbb{Z}\}$ 严格分离；观测时间戳与元组在 Rust 中采用精确 `i128` 快路径 + `BigRational`/`BigInt` 溢出升级，GPU 端采用 8B 对齐双 64 位肢 `I128Gpu`/`U128Gpu` 公共分母通分。
* **两层迹模型与同时刻 Tie-Breaking**：理论静态翻译使用时间戳快照结构 `EventSequence`；运行时核心使用 **`IndexedTrace`**（要求正长度 $\text{len} > 0$、单调不减有理时间戳 $\tau_0 \le \tau_1 \le \dots \le \tau_{\text{len}-1}$ 及全局偏移 `baseIdx`），使得同时间戳下的相邻事件（`prev`/`next`/`once`/`since`/`eventually`/`until`/`.tp`）严格按位置索引区分先后，且区间 `Interval.WellFormed`（$l \ge 0$ 且非空）满足 `lowerOk_mono` 与 `upperOk_anti`。

### 2.2 AWS Dogwood 与 Safe-Range 活跃域监控器
* Dogwood 存在双求值模式（布尔授权 `evalBool` vs 关系行绑定 `evalRows`），Safe-Range 限制候选证人来自观测活跃域 $\text{adom}(\tau_{\le i})$、常量 $C_\varphi$ 或作用域内等式绑定，同时具备 4 位 Cedar 定点小数、`i128` 单次饱和 `sum`、逐运算饱和 `i64`、空值剥离与“未解析操作数下 `!=` 返 `false`”语义。

### 2.3 演示案例与实测基准策略区分（Illustrative Examples vs. Benchmarks）
* 明确区分用于理论说明的封闭演示式 $\varphi_{\mathrm{cal}}$（含 $\forall_{\text{adom}} l, u, s$ 绑定，展示直接活跃域见证枚举失效）、Section 5（RQ1）实测的 pilot 策略 `P3.2a`（`p3_2_calibration_offset.json`, $\exists c \in \mathbb{R}.\ \blacksquare_{[0,5]}\forall_{\mathrm{adom}} x,y.\ (\mathrm{M}(x,y) \implies |y - x - c| \le 1/4)$）与 `P3.2b`（闭单点与动态点排除），以及另行物化在 `benchmarks/policies/suite2/` 中的 Suite II 策略 `Q-CALIB`（`q_calib_drift.json`, 约束隐含零偏 $x \in [-1, 1]$ 落在每条读数自带容差包络 $\varepsilon_i$ 内）和 `Q-SPLIT`（`q_split_lia.json`, $x \equiv 0 \pmod 2$ 配窗内边界 $l \le x \le u$；放宽奇偶同余后奇数单点可行而完整 LIA+同余拒绝），避免把演示公式、pilot 评测与 Suite II 策略定义混为一谈。

---

## Section 3. Query Language $\mathcal{L}_{\text{CRV}}$, Semantics, and Expressiveness（约 3.5 页）

### 3.1 语法、双排序量化与静态检查
* 支持 $\exists_{\text{adom}} u$ 与 $\exists x \in \mathbb{D}$（$\mathbb{D} \in \{\mathbb{R}, \mathbb{Z}\}$）、全局序号 `.tp v`、LRA 仿射原子与 LIA 比较/同余原子 $\equiv_m$，以及双向有界度量时序算子。
* 四项静态检查（`CompilerChecks.lean`, `LiaCompiler.lean`）：区间良构性（`.malformedInterval`）、双向有限非负视界（`.unboundedHorizon`）、事件关系守卫（`.unguardedAdom`）及仿射线性性（`.nonAffineProduct`）。详细区分主路径 `compileBody`/`compileLiaBody`（要求常系数仿射）与回退路径 `compileProgram`/`compileLiaProgram`：后者可穿过布尔连接词、时序算子与 `exAdom` 上下文递归到达具外层已知参数斜率 $p(\vec{u}) \cdot z$ 的单绑定纯算术矩阵 `exR`/`exZ`（`compileParametricMatrix` / `ParametricLiaMatrix.compile`），但拒绝未知数之间的非线性相乘。通过白名单安全下推（`tightenRealScopes` / `tightenIntScopes`）缩小量词辖域。

### 3.2 形式化指称语义与视界局部性（Denotational Semantics & Horizon Locality）

> **Lemma 1 (Bounded Horizon Locality and Watermark Stability).**  
> *Let $\varphi \in \mathcal{L}_{\text{CRV}}(\mathbb{R})$ satisfy `AllWellFormed` and `EventGuardedAdom`, with finite non-negative horizon $(d_m, d_p) \in \mathbb{Q}_{\ge 0}^2$:*  
> 1. *(`witness_localization`): If $x \in \text{guaranteedBoundVars}(\varphi)$ and $\tau, i, \nu \models \varphi$, then $\nu(x)$ appears in a snapshot inside `windowSet τ i dm dp`.*  
> 2. *(`horizon_locality`): Evaluation at $i$ on $\tau$ agrees with evaluation at `sliceIndex` on `sliceTrace τ i dm dp` (retaining equal-timestamp tie-clusters and shifting `baseIdx := τ.baseIdx + windowLo`).*  
> 3. *(`past_only_prefix_invariance` & `watermark_stability`): Under any monotone `PrefixExtension` $\tau_{\text{ext}}$ of $\tau$, verdicts at $i < \tau.\text{len}$ are invariant when `φ.PastOnly = true`, and permanently frozen when $(\text{horizon}\;\varphi).2 = \text{some}\; d_p$ and every appended future timestamp satisfies the strict watermark $\tau_{\text{ext}}.\text{ts}(j) > \tau.\text{ts}(i) + d_p$.*  
> 4. *(`int_horizon_locality`, `CrvBlock5/LiaCompiler.lean`): For $\varphi \in \mathcal{L}_{\text{CRV}}(\mathbb{Z})$ satisfying `AllWellFormed`, `EventGuardedAdom`, and finite non-negative horizon $(d_m, d_p)$, evaluation on `IntIndexedTrace` at $i$ agrees with the bounded window slice at `windowIndex`.*

在线实现中，`WindowBuffer::evict_verified`（`crv-parallel/src/online.rs`）在 Verus 中验证了满足 `cutoff_ts <= now_ts - max_horizon` 时的**视界安全前缀驱逐（horizon-safe prefix eviction）**与 `base_idx` 单调推进（单次调用循环弹出过期前缀，不宣称 wait-free）。

### 3.3 表达力与兼容性定理体系（Theorems 1–3）

> **Theorem 1 (Dual-Mode Dogwood Soundness and Strict-Trace Bridge).**  
> 1. *(`dogwood_safe_fragment_sound`, `CrvBlock1/DogwoodBridge.lean`): For every certified `safe : SafeFragment`, trace `tr`, valid index $i < \text{tr.length}$, and `env` satisfying `NonOverflowing (boolAudit tr i env safe.formula)` and `NonOverflowing (rowsAudit tr i env safe.formula)`:*  
>    $$\text{evalCheckedPlan}\ (\text{toCorePlan}\ \text{safe}).1\ tr\ i\ env = \text{some}\ (\text{evalBool}\ tr\ i\ env\ \text{safe.formula}),$$  
>    $$\text{evalCheckedPlan}\ (\text{toCorePlan}\ \text{safe}).2\ tr\ i\ env = \text{some}\ (\text{evalRows}\ tr\ i\ env\ \text{safe.formula}).$$  
> 2. *(`open_tp_modes_diverge`, `exists_tp_modes_agree`): On `singletonTrace`, unclosed `openTpComparison` yields `evalBool = false` vs `(evalRows).length = 1`, whereas `.exists "t" openTpComparison` agrees (`evalBool = true`, `length = 1`).*  
> 3. *(`indexedTrace_iff_eventSequence_of_strict`, `CrvBlock1/StrictBridge.lean`): Whenever `τ : IndexedTrace σ` satisfies `StrictMono τ.ts` and `φ : TemporalFormula σ V` satisfies `φ.WellFormed`, `CoreFormula.sat τ i ν (embedCommon φ) ↔ TemporalFormula.sat τ.toEventSequence (τ.ts i) ν φ`.*  
> *(注：`CorePlan` 与 `CoreFormula` 在 Lean 中是两个独立的目标类型，本定理精确分别陈述上述三项已证明桥梁，不额外虚构未形式化的统一转换组合。)*

> **Theorem 2 (Strict Separation over $\mathbb{R}/\mathbb{Q}$ Beyond Order/Equality Active-Domain Monitors).**  
> *Let $\mathcal{L}_{\mathrm{adom}}(<, =, C)$ denote metric temporal logic whose atomic comparisons are restricted to order ($<$) and equality ($=$) over variables and a fixed finite constant set $C \subset \mathbb{R}$ (with no addition or multiplication terms), where quantifiers range over $\text{adom}(\tau_{\le i}) \cup C$. Consider the one-snapshot affine query in $\mathcal{L}_{\text{CRV}}(\mathbb{R})$:*  
> $$\varphi_{\mathrm{dbl}} \equiv \exists_{\mathrm{adom}} a, b.\ \big(\mathrm{Pair}(a, b) \land \exists x \in \mathbb{R}.\ (x = 2a \land x < b)\big).$$  
> *No formula $\phi \in \mathcal{L}_{\mathrm{adom}}(<, =, C)$ is equivalent to $\varphi_{\mathrm{dbl}}$ across all finite rational traces $\tau$.*

* **构造性证明与理论校准**：对任意给定 $\phi \in \mathcal{L}_{\mathrm{adom}}(<, =, C)$ 与有限常数集 $C \subset \mathbb{R}$，由阿基米德性质选取有理数 $M \in \mathbb{Q}$ 满足 $M \ge 1$ 且对所有 $c \in C$ 有 $M > c$，令 $a_1 = M+1$，$b_1 = M + 3/2$，$b_2 = 2M+3$，构造两条时间戳均为 $0$（$\mathrm{baseIdx} = 0$）的单事件有理迹 $\tau_1 = [\mathrm{Pair}(a_1, b_1)]$ 与 $\tau_2 = [\mathrm{Pair}(a_1, b_2)]$。因 $C < a_1 < b_1 < 2a_1 < b_2$，$(a_1 \mapsto a_1, b_1 \mapsto b_2, C \mapsto C)$ 构成保持时钟与 $(<, =, C)$ 结构的序同构，故 $\phi$ 无法区分 $\tau_1$ 与 $\tau_2$；但 $\tau_1 \not\models \varphi_{\mathrm{dbl}}$ 而 $\tau_2 \models \varphi_{\mathrm{dbl}}$。
* **为什么不以 $\varphi_{\mathrm{cal}}$ 充当对 $\mathcal{L}_{\mathrm{adom}}(<, =, C)$ 的分离定理、及如何协调 Benedikt–Libkin**：在稠密实数 $\mathbb{R}$ 的有限窗内，有限个排除点 $s_j$ 无法掏空非空开区间，因此 $\varphi_{\mathrm{cal}}$ 等价于对所有窗内事件对检查 $l_{t_1} < u_{t_2}$，这本身可在 $\mathcal{L}_{\mathrm{adom}}(<, =, C)$ 中通过两个带守卫的 $\blacklozenge$ 子句表达（且 Dogwood 行模式亦支持局部等式绑定）；$\varphi_{\mathrm{cal}}$ 的价值在于揭示“直接按 $\text{adom}(\tau)$ 枚举 $x$ 必定失败”。进一步结合 Benedikt & Libkin (2000)：将**未来时态、严格时间戳的 $\mathcal{L}_{\text{CRV}}(\mathbb{R})$ 片段**（`EventSequence` / `MFOLTL`，不含过去算子与同时刻关系）翻译为带完整实域算术 $(<, +, \cdot)$ 的平坦一阶查询后确实存在活跃域 FO 坍缩 $\chi(z)$（提供 $\mathrm{TC}^0$ 成员资格），但按通用坍缩做朴素关系求值可能需要 $\Theta(W^2)$–$\Theta(W^d)$ 跨时间戳连接或运行时代数 QE，而 CRV 的窗口局部 RQC 避免了连接膨胀。

> **Theorem 3 (One-Way Expressiveness Separation of Integer $\mathcal{L}_{\text{CRV}}(\mathbb{Z})$ on Integer-Valued Traces).**  
> *Over common integer-valued traces, $\mathcal{L}_{\text{CRV}}(\mathbb{Z})$ expresses queries inexpressible by any fixed formula $\phi$ in real-arithmetic temporal logic (arbitrary metric temporal logic over real-closed-field arithmetic $(<, +, \cdot)$ with active-domain and real quantifiers, without integer or modulo predicates, including real-arithmetic $\mathcal{L}_{\mathrm{CRV}}(\mathbb{R})$) or in $\mathcal{L}_{\mathrm{adom}}(<, =, C)$: the single-event divisibility query*  
> $$\varphi_{\mathrm{even}} \equiv \exists_{\mathrm{adom}} y.\ \big(\mathrm{Val}(y) \land \exists x \in \mathbb{Z}.\ (2x = y)\big)$$  
> *belongs to $\mathcal{L}_{\text{CRV}}(\mathbb{Z})$ yet is inexpressible by any such $\phi$ across all integer traces.*

* **证明要点与可行性事实分离**：固定单事件迹 $\tau_y = [\mathrm{Val}(y)]$（时间戳与 `baseIdx` 均为 $0$），展开有限迹、有界时序与单值活跃域后，任意不含整除/同余谓词的实数算术时序公式 $\phi$ 归约到 $(\mathbb{R}; 0, 1, +, \cdot, <)$ 上单自由变量 $y$ 的一阶公式 $\tilde\phi(y)$。由实闭域量词消去（o-minimality），$S_{\mathbb{R}} = \{y \in \mathbb{R} \mid \mathbb{R} \models \tilde\phi(y)\}$ 必为有限个点与区间的并，从而其整数迹切片 $S_{\mathbb{R}} \cap \mathbb{Z}$ 不可能与交替取值的偶数集 $\{2k \mid k \in \mathbb{Z}\}$ 一致。（此外，$1 < 2x < 2$ 的格点空隙与 `Q-SPLIT` 中的模同余约束 $x \equiv 0 \pmod 2$ 进一步说明同一公式下实数或去同余松弛与精确整数可行性的本质差异。）

---

## Section 4. Monitoring Algorithms, Complexity, and Mechanization（约 5.0 页）

### 4.1 分层静态量词坍缩编译器（Tiered LRA & LIA RQC Compilation）
编译器将合法策略编为**迹无关的执行计划（`CTRAPlan` / `LiaCTRAPlan`）**，其残余 `.project` / `.parametric` 节点在运行时执行无 SMT 的精确坍缩：
* **LRA Tier 1–3**：Tier 1 仿射等式代换与 $A = 0$ 退化守卫（`SignSplit.lean`）；Tier 2 1D Helly 区间坍缩（`hellyEvalWithCost_skips_E_when_open` 证明在所有非闭单点情形或守卫通过的非退化区间中**跳过排除表探测——探测仅可能发生在闭单点 $[l, l]$**）；Tier 3 已绑定参数有序胞腔采样（$\le 2|R|+1$ 点）与含自由外层参数时的**一侧 NNF Loos–Weispfenning 虚拟替换**（`SymbolicNested.lean`：`vsubstCandidates_length_le` 证得单次投影**候选数**线性 $\le k+1$，替代 Libkin §1.6.4 $\Theta(k^2)$ 成对中点；注：单步输出原子出现数仍可为 $O((k+1)m)$，多层嵌套深度 $d$ 上未建立单指数上界）。
* **LIA Tier 1–3**：`LiaSignSplit` 通过欧几里得 `floorDivPos`/`ceilDivPos` 将比较原子紧化为单位界（使不等式对同余周期 $M$ 贡献恒为 `1`）；Tier 2 `liaHelly_skips_E_when_wide` 证明当无界、$u < l$ 或 $|E| \le u - l$（鸽巢原理）时跳过排除集成员测试（`probedExcluded = false`；在给定预计算极值 $l, u$ 与常数时间排除计数 $|E|$ 后，该判断为 $O(1)$）；Tier 3 `buildLiaSamples` 实现零中点约化周期采样（$\le |\mathrm{cuts}|(M+1)+M$，当 $M=1$ 时 $\le 2|\mathrm{cuts}|+1$），嵌套消去采用系数 LCM 缩放与 $\pm M$ 邻域替换。

> **Theorem 4 (LRA and LIA Compiler Equivalence for Accepted Policies).**  
> *For every statically accepted policy (`compileLRA φ = .ok plan` or `compileLIA φ = .ok plan`), the compiled trace-independent plan preserves exact semantic equivalence over the bounded horizon slice (with SMT-free runtime projection):*  
> 1. *(`compileLRA_sound`): On `τ : RationalIndexedTrace σ`, $i < \tau.\mathrm{len}$, and $\nu : V \to \mathbb{Q}$, `evalPlan plan τ i ν = true ↔ φ.sat τ.toIndexedTrace i (v ↦ (ν v : ℝ))`.*  
> 2. *(`compileLRA_sound_indexedTrace`): On real-valued `τ : IndexedTrace σ` satisfying `hτ : rationalTrace τ`, $i < \tau.\mathrm{len}$, and $\nu : V \to \mathbb{Q}$, via noncomputable `evalPlanOnIndexedTrace plan τ hτ i ν = true ↔ φ.sat τ i (v ↦ (ν v : ℝ))` (with quantified witnesses ranging over $\mathbb{R}$).*  
> 3. *(`compileLIA_sound`): On `τ : IntIndexedTrace σ`, $i < \tau.\mathrm{len}$, and $\nu : V \to \mathbb{Z}$, `evalLiaPlan plan τ i ν = true ↔ φ.sat τ i ν`.*  
> *(All Tier 1–3 and nested symbolic components—`tieredDecide1_sound`, `symbolicElim1_sound`, `tieredLiaDecide1_sound`, `symbolicElimLia1_sound`—are sound and complete for their accepted inputs.)*

### 4.2 在线流式算法：逻辑操作数界与有界空间（Online Sliding-Window Algorithms）

> **Theorem 5 (Online Soundness, Logical Deque Counts, and Bounded Space).**  
> *Under unit-cost rational arithmetic over any monotone trace with at most $W_{\mathrm{active}}$ active events:*  
> 1. *(`HellyDeque`): On closed trailing windows $[t_{\mathrm{now}}-W, t_{\mathrm{now}}]$ from empty state, `step` preserves invariants and matches real satisfiability (`hellyDeque_step_correct_real`), uses $O(W_{\mathrm{active}})$ memory, and executes at most `8` amortized logical deque operations per contribution (`hellyDeque_amortized_bound`). Exclusion-map insertions, deletions on expiry, and probes are accounted separately (bounded by $W_{\mathrm{active}}$ lookup and $W_{\mathrm{active}}+1$ update visits in Lean's association list via `exclCounts_work_le`; $O(\log(1 + W_{\mathrm{active}}))$ key comparisons in Rust's `BTreeMap` under `step_in_place`), with probes occurring only on closed singletons `[l, l]`.*  
> 2. *(`SinceQueue` & `SingleAnchor`): `SinceQueue` preserves simultaneous-tie order, matches `sinceSpec`, and executes at most `2` amortized logical deque operations per step from empty state in $O(W_{\mathrm{active}})$ space (`sinceQueue_amortized_bound`, with $\Theta(q)$ single-step burst expiries). Whenever $0 \in I$, `SingleAnchor` agrees with `SinceQueue` (`singleAnchor_correct`) with `stepCost ≤ 4` abstract steps and state length `≤ 1` (`singleAnchor_worstCase_O1`), implemented in Rust via `SingleAnchor::step`/`step_pure` (cloning its `ExactRat` and `Interval` handles), while in-place state mutation via `&mut self` avoiding whole-state cloning (`step_in_place`) applies to `SinceQueue` and `HellyDeque`.*

### 4.3 离线并行双单调扫描（Lean 代价模型 vs. Rust 调度）、CUDA CSR 与 $\text{Uniform-TC}^0$
* **区分 Lean 代价模型与 Rust 并行调度**：`CrvBlock4/DualScan.lean` 是离线并行批量扫描（而非在线双栈），在**单元有理算术与等长数组 $\theta.\mathrm{size} = \eta.\mathrm{size} = N$ 假设**下，C2 共秩块归并 `parallelSinceMerge`/`parallelUntilMerge` 证明了 $\mathrm{work} \le 64(N+1)$ 与 $\mathrm{span} \le 64(\lceil \log_2(N+2) \rceil + 1)$，而 C1 `parallelUntilBSearchWithCost` 证明了 $O(N \log N)$ Work 与 $O(\log N)$ Span。而在 Rust 实现（`crv-parallel/src/offline.rs`）中，`compute_bounds_merge` 采用带 `partition_point` 分裂的 Rayon 递归中位数归并与串行 `i128` LCM 缩放（`try_scale_i128`），`parallel_until_with_mode` 在 C1 与 C2 下均串行反转并取反输入；因此 $O(N)$/$O(\log N)$ 严格归属 Lean 抽象并行代价模型，Rust 性能仅按实测报道。
* **多租户 CSR CUDA（`crv-cuda` / `crv-cuda-ffi`）**：SoA `CsrTraceBatch`、8B 对齐 `I128Gpu`/`U128Gpu`、`crv_u128_diff_nonneg` 无借位溢出减法、无移位 MergePath / C1 二分、三趟分块扫描与多窗 Helly 线段树（仅闭单点二分 `excl_sorted`），配合 `AdaptiveDispatcher` 前置验证与溢出无损 CPU 回退。
* **机械化 $\text{DLOGTIME-Uniform TC}^0$ 成员资格（`formalization-final`）**：`UniformCompletion.lean` 对固定规范化矩形编码的 **`MFOLTL`**（`Layout.NormalizedNRALanguage`）、**`FOFormula`**（`NRA.NormalizedFORealLanguage`）与 **`LIA.EmbeddedFormula`**（`LIA.NormalizedIntegerLanguage`）分别证明在 `InBinaryDirectConnectionUniformTC0` 与 `InStandardDLogTimeUniformTC0` 中的**成员资格**（6 条全封闭定理，不含旧变长原始流转换或内置可执行 QE 编译器）。

> **Theorem 6 (Offline Parallel Work-Span in Lean and Normalized $\text{Uniform-TC}^0$ Membership).**  
> 1. *(`DualScan.lean`): For monotone `ts` of length $N$ with $\theta.\mathrm{size} = \eta.\mathrm{size} = N$ and well-formed $I$, `parallelSince` and `parallelUntil` match exact `sinceSpec`/`untilSpec`. Under Lean's unit-cost model, C2 co-ranked merge satisfies $\mathrm{work} \le 64(N+1)$ and $\mathrm{span} \le 64(\lceil \log_2(N+2)\rceil + 1)$ (`parallelScan_merge_work_span`), and C1 `parallelUntilBSearchWithCost` satisfies $\mathrm{work} \le 64(N(\lceil \log_2(N+2)\rceil + 1) + 1)$ and $\mathrm{span} \le 64(\lceil \log_2(N+2)\rceil + 1)$ (`parallelScan_bsearch_work_span`).*  
> 2. *(`UniformCompletion.lean`): For any fixed vocabulary $\sigma$, relation ordering, arity $n$, and fixed formula $\varphi$ in `MFOLTL`, `FOFormula`, or `LIA.EmbeddedFormula`, the corresponding normalized language belongs to both `InBinaryDirectConnectionUniformTC0` and `InStandardDLogTimeUniformTC0`.*

### 4.4 机械化规模与可信计算基（TCB）诚实边界
* **Lean 4**：`crv-lean`（42 文件，14,823 LOC，677 定理，7,327 条审计声明）与 `formalization-final`（597+1 模块，21,525 条审计声明，6 条 $\mathrm{TC}^0$ 终点定理）仅依赖 `[propext, Classical.choice, Quot.sound]`，0 `sorry`、0 `native_decide`。
* **Rust 与 Verus**：8 个 crate 中 7 个非 FFI crate 强制 `#![forbid(unsafe_code)]`；Verus 检查其中 **3 个 crate**（`crv-core` 155 + `crv-parallel` 25 + `crv-dogwood` 3 = **183** 项验证，遵循 `[M-16]` 单体规则、0 `assume_specification`）。标准库容器（`VecDeque`、`BTreeMap`）、大数运算、离线扫描、部分在线包装器及编译器/求值器入口在 `TRUSTED.md` 中列为**受信任契约**（**18** 个外部类型规范 + **56** 个 `external_body` 函数），而 `crv-cuda` / `crv-cuda-ffi`（4 个 `extern "C"` 符号）位于 Verus 验证范围之外——这些受信任边界通过 Z3 `(then qe smt)` 参数化 XOR 等价检查、上游 Dogwood 差分和 350+ CUDA 模拟器测试**加以检验（exercised by differential tests），而非由差分测试替代形式化消除 TCB**。

---

## Section 5. Experimental Evaluation Highlights（约 3.5 页）

* **环境与可复现说明**：`AMD Ryzen 9 5950X`（16C/32T）、`31.24 GiB` RAM、`rustc 1.100.1`、Verus `0.2026.09.20`、Lean `v4.36.0`、Z3 `4.17.0`、`dogwood-language 1.2.1 (patched from dogwood/)`、`dogwood-local-engine 1.2.0`，记录自提交 `424b82d`（`dirty: true`，种子 `20261205`）。`pilot`（Claims 1, 3, 4）采用 3 次热身 + 10 次计时；`dogwood_compare` Suite B 采用 3 次热身 + 7 次计时（$n \ge 10{,}000$ 的二次基线 `InMemory` 与 `DogwoodTemporalEngine` 采用 1 次热身 + 3 次计时）。宿主机无 NVIDIA GPU（`gpu_device = "none (CpuSimBackend)"`），不外推硬件 GPU 加速比；工作区已构建同进程 Z3 基线 crate `crv-smt-baseline`，当前 pilot 数据集未纳入端到端 Z3 延迟曲线对比。
* **RQ1（一次编译与多预言机闭包）**：22 条策略编译 0.2–2.2 µs，94 点求值 0 重编译 / 0 SMT 调用；Z3 LRA **580/580**、CLI **81/81**、上游 Dogwood **17/17**、Z3 LIA **300+** 全一致。
* **RQ2（Dogwood 3 路对比与 Suite C 诚实逆转）**：Suite A **21/21** 步全一致；在**不含 Cedar 求值与连接的孤立时序片段（Suite B1）**上，`crv_single_anchor_on_events` 较 `dogwood-local-engine` 在 `formerly_*` 快 **13.76–35.06x**、在 `since_unpinned` 快 **167.57–190.30x**（`crv_since_queue_core` 达 **29.65–56.88M ev/s**）；而在启用**完整 Cedar `Authorizer::submit`（Suite B2）**时三者均在 **25.0–28.4k ev/s**；在带分组聚合的 **Suite C（`count_formerly_agg`, $K=64, n=5{,}000$）**上，`dogwood-local-engine` 凭借增量叶切片以 **143,509 ev/s**（实测 `0` memo hits / `1,418` misses）显著领先尚未接入 `crv-parallel` 的逆向参考适配器 `crv_dogwood_engine`（**16,649 ev/s**）。Suite E 峰值内存 `crv-window-evict` 为 `13,640 KiB` vs `in-memory` `100,544 KiB`。
* **RQ3（并行缩放、大数观测交叉与模拟一致性）**：16T C1 `BinarySearch` 在 `SmallI128`（$n=100{,}000$）达 **12.96M ev/s**（`uniform`）/ **15.79M ev/s**（`heavy_ties`）；在 `big_rational_exact`（$n=10{,}000$）上**实证观察到** Rust C2 `MergeRank` 以 **4.6811 ms** 反超 C1 **98.8645 ms**（**21.1x**，符合比较次数减少但实验未单独隔离比较耗时）；`CpuSimBackend` CSR 与多窗 Helly 保持 **100%** 一致并验证 `AdaptiveDispatcher` 溢出回退。
* **RQ4（在线尾延迟、零拷贝与视界驱逐）**：在突发参数 `burst_q = 4000`（`SinceQueue` 最大队列长度 3,213、`HellyDeque` 四个队列之和最大长度 12,216）下，`SingleAnchor` 保持完全平坦 **`p50 = 70 ns`, `p99.9 = 100 ns`, `max = 120 ns`**（注：`claim4.rs` 中 `SinceQueue`/`SingleAnchor` 动态对照离线 `MergeRank` 输出校验 `parity_ok`，`HellyDeque` 则在 `claim4` 中使用静态占位 `parity_ok = true` 而另有离线 Z3/CUDA 奇偶核验）；`step_in_place`（针对 `SinceQueue`/`HellyDeque`）在 $n=5{,}000$ 消除 `799.8 MB` 克隆（**654.8x**）；`WindowBuffer::evict` 将 $n=250{,}000$ `VmHWM` 从 `513,480 KiB` 降至 `9,232 KiB`（**55.6x**）。
