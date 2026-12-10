# CAV 论文技术萃取（一）：Lean Block 1 形式化语义、有界视界局部性、Dogwood 语义桥与表达力分离

> **定位与范围**：本文档面向 CAV 论文 Sections 2–3（Preliminaries、Query Language、Semantics 与 Expressiveness），精确萃取并转写 Lean 4 形式化层（`EventSequence.lean`、`Logic.lean`、`CrvBase.lean`、`CrvBlock1/StrictBridge.lean`、`CrvBlock1/HorizonLocality.lean`、`CrvBlock1/DogwoodBridge.lean`）及既有理论笔记（`overleaf/legacy_fo_tc0.tex`）中的全部核心定义、定理陈述、必要前提与边界说明。  
> **严格一致性声明**：文中出现的全部 Lean 4 文件路径、符号名、定理名及假设条件均直接核对自上述源码文件；关于与 `BenediktLibkin00` 的协调说明旨在确保论文 Sections 2–3 不出现任何与嵌入式有限模型论经典结论相抵触的表述。

---

## A. 时间戳事件流：`EventSequence` 与非空 `IndexedTrace`、同时刻 Tie-Breaking 及有理区间单调性

### A.1 为什么需要两层迹模型？（中文直观解释）

在形式化中，我们同时维护了两种迹表示：
1. **集合式动态数据库 `RV.EventSequence`（`EventSequence.lean`）**：把一条事件流看作一个带实数时间戳集合 $D \subseteq \mathbb{R}$ 的动态关系数据库 $M = (D, (S_t)_{t \in D})$。这种抽象与嵌入式有限模型论（`BenediktLibkin00`）完全对齐，便于把时序逻辑翻译成平坦一阶逻辑（Flattened FO）并证明 $\mathrm{TC}^0$ 数据复杂度。但它有一个固有局限（已在 `overleaf/legacy_fo_tc0.tex` 第 49–52 行明确指出）：**同一物理时间戳 $t$ 上只能有一个快照 $S_t$**，所有同时刻发生的事件会被合并进同一个集合里，无法区分先后顺序。
2. **位置索引式单调迹 `CRV.IndexedTrace`（`CrvBase.lean`）**：真实 AI Agent 网关和金融/遥测总线中，同一微秒/同一秒钟内经常连续到达多条事件（Simultaneous Ties：$\tau_i = \tau_{i+1}$），而策略往往依赖事件到达顺序（如 `.prev`、`.next`、`.since`、`.until` 以及全局事件序号 `.tp`）。因此，CRV 的核心运行时语义建立在 `IndexedTrace` 之上：
   * **`len > 0`（非空保证 `nonempty : 0 < len`）**：保证任何有效迹至少包含一个锚点位置 `i : Fin τ.len`，同时使滑动窗口集合 `windowSet` 在取最小/最大索引（`min'` / `max'`）时天然非空，无需为“空迹上的当前时刻”引入额外未定义分支。
   * **`ts : Fin len → ℚ` 与 `mono : Monotone ts`**：时间戳采用精确有理数 $\mathbb{Q}$ 且只需**单调不减**（$\tau_0 \le \tau_1 \le \dots \le \tau_{\text{len}-1}$），从而原生允许 $\tau_i = \tau_{i+1}$ 的同时刻事件。
   * **`baseIdx : Nat := 0`**：记录该迹（或切片子迹）在全局事件流中的起始索引偏移量，使得局部切片后 `.tp v` 仍能准确还原全局事件编号 `baseIdx + i.val`。

### A.2 索引级语义如何消解同时刻事件歧义（Simultaneous Ties）

在 `CrvBase.lean` 的 `CoreFormula.sat τ i ν` 中，所有时序与全局序号判断都在**离散索引 `i : Fin τ.len`** 上定义，而非仅仅比较时间戳大小：
* **全局序号 `.tp v`**：要求 `((τ.baseIdx + i.val : Nat) : ℝ) = ν v`。即使两个事件 $i \neq j$ 具有完全相同的时间戳 $\tau_i = \tau_j$，它们的全局位置编号也严格不同。
* **单步算子 `.prev I φ` / `.next I φ`**：严格按位置相邻关系 `j = i - 1`（要求 `0 < i.val`）或 `j = i + 1`（要求 `i.val + 1 < τ.len`）跳转，并检验时间差 $\tau_i - \tau_j \in I$（或 $\tau_j - \tau_i \in I$）。当 $\tau_i = \tau_{i-1}$ 时，时间差为 $0$，只要 $0 \in I$ 即可跨同时刻跳转，且不会跳过中间的同时刻事件。
* **区间算子 `.once I φ` / `.eventually I φ`**：分别在 `j ≤ i` 和 `i ≤ j` 上量化索引。因此，若 $j < i$ 且 $\tau_j = \tau_i$（且 $0 \in I$），$j$ 属于 $i$ 的**过去视界**（`.once` / `.since` 可见），但**不属于** $i$ 的未来视界（`.eventually` / `.until` 不可见），从而彻底消除了将同时刻快照合并后的方向性歧义。
* **二元算子 `.since I φ ψ` / `.until I φ ψ`**：严格按索引偏序约束中间位置：`since` 要求 `j ≤ i` 且 $\forall k \in (j, i]$ 满足 $\varphi$；`until` 要求 `i ≤ j` 且 $\forall k \in [i, j)$ 满足 $\varphi$。

> **细节提示（活跃域量词的细微差异）**：在 `EventSequence.lean` / `Logic.lean` 中，平坦一阶逻辑 `FOFormula.sat` 的 `.exAdom` 量化范围是 `M.activeDomain`（$B_M = D \cup A_M$，因此在 `legacy_fo_tc0.tex` 的翻译 $T_z$ 中需要显式加守卫 $\mathsf{Data}(x)$ 以限制回 $A_M$）；而时序逻辑 `TemporalFormula.sat`（`Logic.lean`）的 `.exAdom` 直接量化于 `M.dataDomain`（$A_M$），`CoreFormula.sat`（`CrvBase.lean`）的 `.exAdom` 量化于 `τ.dataDomain`。

### A.3 严格单调下的精确等价桥梁（`StrictBridge.lean`）

当一条 `IndexedTrace` 没有同时刻事件（即时间戳严格单调递增 `StrictMono τ.ts`）时，通过 `IndexedTrace.toEventSequence` 将同时间戳快照合并（在 `StrictMono` 下每个时间戳恰好只对应唯一索引 `i`），`CoreFormula.sat` 与 `TemporalFormula.sat` 精确等价。

> **Lemma A.1 (`indexedTrace_iff_eventSequence_of_strict`, `CrvBlock1/StrictBridge.lean`)**  
> *Let $\tau : \text{IndexedTrace}\ \sigma$ satisfy `strict : StrictMono τ.ts`. Let $\varphi : \text{TemporalFormula}\ \sigma\ V$ satisfy `wf : φ.WellFormed`. Then for every position $i : \text{Fin}\ \tau.\text{len}$ and valuation $\nu : V \to \mathbb{R}$:*
> $$\text{CoreFormula.sat}\ \tau\ i\ \nu\ (\text{embedCommon}\ \varphi) \iff \text{TemporalFormula.sat}\ \tau.\text{toEventSequence}\ (\tau.\text{ts}\ i : \mathbb{R})\ \nu\ \varphi.$$
> *Supporting lemmas in `CrvBlock1/StrictBridge.lean`: `idx_le_timestamp_iff`, `idx_lt_timestamp_iff`, `event_snapshot_of_strict`, `event_data_domain_of_strict`.*

**关键前提与边界提醒**：
1. **`StrictMono τ.ts` 不可或缺**：若允许 $\tau_i = \tau_{i+1}$，`toEventSequence` 会把多个位置的快照并入同一个时间戳集合中，导致索引顺序与先后语义丢失。
2. **`φ.WellFormed`（特别是区间非负性 `Interval.Nonnegative`）不可或缺**：反向证明（从 `TemporalFormula.sat` 推出 `CoreFormula.sat`）需要由 `I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ))` 推出 `i ≤ j`；这正是由 `Interval.nonnegative_of_contains_of_wellFormed`（`Logic.lean`）保证时间差非负，再经 `idx_le_timestamp_iff` 转回索引序 `i ≤ j`。

### A.4 有理区间 `Interval` 的良构性、可计算判定与单调性引理

在 `Logic.lean` 中，度量区间 `RV.Interval` 由左端点 `left : ℚ`、左开闭标记 `leftOpen : Openness`（`.open | .closed`）、右端点 `right : Upper`（`.finite (b : ℚ) | .infinite`）以及右开闭标记 `rightOpen : Openness` 组成：
* **良构性 `Interval.WellFormed`**：定义为 `I.Nonnegative ∧ I.Nonempty`，其中 `Nonnegative` 要求 `(0 : ℚ) ≤ I.left`，`Nonempty` 要求 `∃ x : ℝ, I.Contains x`。例如 `point_zero_wellFormed` 证明了 $[0, 0]$ 良构，而 `openInterval_zero_zero_not_wellFormed` 证明了 $(0, 0)$ 非良构。（注：`right = .infinite` 时 `rightOpen` 在 `Contains` 中被忽略。）
* **实数语义 vs. 可计算有理判定（`CrvBase.lean`）**：由于 `IndexedTrace.ts` 取值于 $\mathbb{Q}$，`CrvBase.lean` 定义了布尔可执行谓词 `lowerOkQ`、`upperOkQ` 与 `containsQ I d := lowerOkQ I d && upperOkQ I d`，并证明了它们与实数语义谓词 `Interval.lowerOk`、`Interval.upperOk`、`Interval.Contains` 的等价桥接：
  * `contains_iff_lowerOk_and_upperOk`
  * `lowerOkQ_iff`、`upperOkQ_iff`、`containsQ_iff`
* **单调性与反单调性（在线队列驱逐的核心依据）**：

> **Lemma A.2 (Interval Endpoint Monotonicity & Antitonicity, `CrvBase.lean` & `CrvBlock4/SinceQueue.lean`)**  
> *For any interval $I : \text{RV.Interval}$:*
> 1. *(`lowerOk_mono`, `CrvBase.lean`): If $d_1 \le d_2$ in $\mathbb{R}$ and `Interval.lowerOk I d₁`, then `Interval.lowerOk I d₂`.*
> 2. *(`upperOk_anti`, `CrvBase.lean`): If $d_1 \le d_2$ in $\mathbb{R}$ and `Interval.upperOk I d₂`, then `Interval.upperOk I d₁`.*
> 3. *Rational executable forms (`lower_at_mono`, `upper_at_anti` in `CrvBlock4/SinceQueue.lean`, proved from `lowerOk_mono`/`upperOk_anti` via `lowerOkQ_iff`/`upperOkQ_iff`): for $a \le b$ in $\mathbb{Q}$, `lowerOkQ I a = true → lowerOkQ I b = true`, and `upperOkQ I b = true → upperOkQ I a = true`.*

**直观含义**：当当前时间 $\tau_i$ 向后推进时，某个固定过去锚点 $a$ 的年龄 $d = \tau_i - a$ 单调增大。由 `upper_at_anti`，一旦 $a$ 违背右端点上界（年龄过大过期），它在未来永远不可能重新满足上界，因此可以从 `SinceQueue` 队首永久弹出；由 `lower_at_mono`，一旦未到期锚点跨过左端点下界，它在进入窗口后对更晚的时刻也持续满足下界。

---

## B. 有界视界局部性与水位线稳定性（`CrvBlock1/HorizonLocality.lean`）

### B.1 为什么滑动窗口裁剪（GC）需要三个精细条件？（中文直观解释）

在线流式监控要在有限内存下运行，必须定期丢弃过旧的历史事件，并在收到水位线（Watermark）时提前敲定含有界未来算子的历史判决。但直接按时间窗口 $[t_{\text{anchor}} - d_m, t_{\text{anchor}} + d_p]$ 截断事件流隐藏着**三个极易出错的陷阱**：
1. **未受保护的活跃域泄露**：如果公式里出现一个没有被任何关系原子正保护的 $\exists_{\mathrm{adom}} x$（例如 $\exists_{\mathrm{adom}} x.\ (x > 5)$），按原始定义它的取值域是**整条全局迹**的 `τ.dataDomain`。哪怕只关心 $[t_i - d_m, t_i + d_p]$ 内的时序子公式，窗口外部甚至未来的某个事件也会通过撑大 `dataDomain` 而改变公式真值！这正是 `overleaf/legacy_fo_tc0.tex` 第 161–167 行提到的“即使不含未来算子，前缀扩张改变活跃域也能翻转真值”的根源。
2. **边界同时刻 Tie-Cluster 被腰斩**：如果恰好在边界时间 $\tau_i - d_m$ 或 $\tau_i + d_p$ 处存在多个同时刻事件，只截取其中一个而丢掉同时间戳的其余事件，会破坏 `once` / `since` / `until` 对同时间戳不同索引事件的遍历。
3. **局部重编号破坏 `.tp` 坐标**：切片后如果直接把局部数组下标 $0, 1, \dots$ 当作 `.tp`，全局序号对比就会出错。

`CrvBlock1/HorizonLocality.lean` 用以下机制系统性地解决了上述全部问题：
* **静态视界函数 `horizon : CoreFormula σ V → Horizon × Horizon`**：递归汇总公式的过去视界 `dm` 与未来视界 `dp`（其中 `Horizon := Option ℚ`，`none` 表示无界；`prev`/`once` 向左累加 `upperSpan I`，`next`/`eventually` 向右累加 `upperSpan I`，`since`/`until` 在两分支间取 `Horizon.max` 再叠加 `upperSpan I`）。由 `finite_horizon_nonnegative`，只要 `φ.AllWellFormed` 且 `horizon φ = (some dm, some dp)`，必有 `0 ≤ dm ∧ 0 ≤ dp`。
* **关系守卫检查 `EventGuardedAdom φ`**：通过静态函数 `guaranteedBoundVars` 计算在真值成立时必然由某个关系原子 `.rel r xs` 在某快照中见证的变量集合（注意：`neg _` 返回 `∅`，`conj` 取并 `∪`，`disj` 取交 `∩`，`since`/`until` 取右操作数 `q` 的保证变量）。`EventGuardedAdom φ` 要求公式中**每一个 `.exAdom p` 节点都满足 `none ∈ guaranteedBoundVars p`**。在该条件下，引理 `guard_erase` 证明可以把全迹活跃域量词 `exAdom` 无损擦除为实数域量词 `exR`（`sat τ i ν φ ↔ sat τ i ν (eraseAdom φ)`）。
* **保 Tie 切片与 `baseIdx` 重定位（`sliceTrace` 与 `TraceRestriction`）**：`windowSet τ i dm dp` 收集所有满足 `τ.ts i - dm ≤ τ.ts j ∧ τ.ts j ≤ τ.ts i + dp` 的索引 $j$（等价于 `WithinHorizon τ i (some dm, some dp) j`），因此天然囊括边界时间戳上的全部 Tie-Cluster。随后 `sliceTrace` 用 `sliceTraceRange` 截取从 `windowLo` 到 `windowHi` 的连续区间，并将新迹的 `baseIdx` 设为 `τ.baseIdx + windowLo`（由 `TraceRestriction.base_eq : υ.baseIdx = τ.baseIdx + offset` 刻画），从而保证切片上新锚点 `sliceIndex` 处及任意窗口内位置的 `.tp` 坐标与原迹完全一致！

### B.2 四大核心局部性与稳定性定理

> **Theorem B.1 (`witness_localization`, `CrvBlock1/HorizonLocality.lean`)**  
> *Let $\tau : \text{IndexedTrace}\ \sigma$, $i : \text{Fin}\ \tau.\text{len}$, $\varphi : \text{CoreFormula}\ \sigma\ V$, $\nu : V \to \mathbb{R}$, and $x : V$. Assume:*
> * `hx : x ∈ guaranteedBoundVars φ`,
> * `hs : CoreFormula.sat τ i ν φ`,
> * `wf : φ.AllWellFormed`,
> * `hh : horizon φ = (some dm, some dp)` *(for $dm, dp : \mathbb{Q}$)*.  
> *Then there exists a position $k \in \text{windowSet}\ \tau\ i\ dm\ dp$ such that $\nu(x) \in \tau.\text{snapshotData}\ k$. Consequently (`witness_mem_slice_dataDomain`), for $0 \le dm, 0 \le dp$, $\nu(x) \in (\text{sliceTrace}\ \tau\ i\ dm\ dp\ hm\ hp).\text{dataDomain}$.*

> **Theorem B.2 (`horizon_locality`, `CrvBlock1/HorizonLocality.lean`)**  
> *Let $\tau : \text{IndexedTrace}\ \sigma$, $i : \text{Fin}\ \tau.\text{len}$, $\varphi : \text{CoreFormula}\ \sigma\ V$, and $\nu : V \to \mathbb{R}$. Assume:*
> * `wf : φ.AllWellFormed`,
> * `hg : EventGuardedAdom φ`,
> * `hh : horizon φ = (some dm, some dp)` with `hm : 0 ≤ dm` and `hp : 0 ≤ dp`.  
> *Then evaluating $\varphi$ on the full trace $\tau$ at $i$ is equivalent to evaluating $\varphi$ on the bounded window slice at `sliceIndex`:*
> $$\text{CoreFormula.sat}\ \tau\ i\ \nu\ \varphi \iff \text{CoreFormula.sat}\ (\text{sliceTrace}\ \tau\ i\ dm\ dp\ hm\ hp)\ (\text{sliceIndex}\ \tau\ i\ dm\ dp\ hm\ hp)\ \nu\ \varphi.$$

> **Theorem B.3 (`past_only_prefix_invariance`, `CrvBlock1/HorizonLocality.lean`)**  
> *Let $\text{ext} : \tau.\text{PrefixExtension}\ \tau_{\text{ext}}$ (so $\tau_{\text{ext}}$ appends a monotone suffix to $\tau$ while preserving `baseIdx`, timestamps, and snapshots on `Fin τ.len`). Assume:*
> * `past : φ.PastOnly = true` *(syntactically excludes `next`, `eventually`, and `until`, even on $[0, 0]$)*,
> * `_wf : φ.AllWellFormed`,
> * `hg : EventGuardedAdom φ`.  
> *Then for every $i : \text{Fin}\ \tau.\text{len}$ and $\nu : V \to \mathbb{R}$:*
> $$\text{CoreFormula.sat}\ \tau\ i\ \nu\ \varphi \iff \text{CoreFormula.sat}\ \tau_{\text{ext}}\ (\text{Fin.castLE}\ \text{ext.len\_le}\ i)\ \nu\ \varphi.$$

> **Theorem B.4 (`watermark_stability`, `CrvBlock1/HorizonLocality.lean`)**  
> *Let $\text{ext} : \tau.\text{PrefixExtension}\ \tau_{\text{ext}}$ and $i : \text{Fin}\ \tau.\text{len}$. Assume:*
> * `wf : φ.AllWellFormed`,
> * `hg : EventGuardedAdom φ`,
> * `hf : (horizon φ).2 = some dp` *(finite future horizon $dp : \mathbb{Q}$)*,
> * `wm : ∀ j : Fin τext.len, τ.len ≤ j.val → (τext.ts j : ℝ) > (τ.ts i : ℝ) + (dp : ℝ)` *(every newly appended event strictly exceeds $\tau_i + dp$)*.  
> *Then the verdict at $i$ is permanently frozen across any such future extension:*
> $$\text{CoreFormula.sat}\ \tau\ i\ \nu\ \varphi \iff \text{CoreFormula.sat}\ \tau_{\text{ext}}\ (\text{Fin.castLE}\ \text{ext.len\_le}\ i)\ \nu\ \varphi.$$

**实务意义**：
* `horizon_locality` 直接证明：流式监控器丢弃窗口 `[τ.ts i - dm, τ.ts i + dp]` 之外的历史事件（前提是保留边界 Tie-Cluster 并正确维护 `baseIdx`），对任意良构且关系守卫的公式在语义上是**完全无损的**。
* `watermark_stability` 要求水位线**严格大于** $\tau_i + d_p$（`>` 而非 `≥`），这是因为如果后续到达的新事件时间戳恰好等于 $\tau_i + d_p$，它仍落在闭区间视界 `WithinHorizon` 内并可能影响结果。

---

## C. 保守扩展与双模式 Dogwood 语义桥（`CrvBlock1/DogwoodBridge.lean`）

### C.1 什么是双模式执行（Boolean Authorization vs. Relational Row-Binding）？

在 AWS Dogwood（以及典型 Cedar + MFOTL 策略引擎）中，同一个子公式在不同的上下文中扮演着两种截然不同的计算角色：
1. **布尔授权模式（Boolean Mode, `evalBool` / `CorePlan Bool`）**：给定当前环境 `env`，直接判定当前事件是否允许通过（返回 `Bool`）。例如顶层策略判定、否定算子 `not` 内部、`since` 的左参数 `l`，以及 `and l r` 当左支是直接谓词（`withPredicate p`）时都只需布尔模式。
2. **关系行绑定模式（Relational Row-Binding Mode, `evalRows` / `CorePlan (List Row)`）**：返回所有能使子公式成立的自由变量绑定行集合 `List Row`。例如 `exists x f`、`agg kind vars f`（`sum`/`count` 分组聚合），以及 `and l r` 下的连接操作 `join` 都要求子表达式产出行表。

在 `CrvBlock1/DogwoodBridge.lean` 中，源语言 `DogwoodFormula`（覆盖过去时态片段 `predicate`、`tp`、`and`、`not`、`formerly`、`previous`、`since`、`exists`、`comparison`，以及 Cedar 数值类型 `DogwoodValue`、`canonicalize`/`domEq`、4 位定点小数解析 `canonicalDecimal` 和 `i64` 饱和/截断算术）通过共享代数的 `lowerFormula` 一次性编译为一对带类型执行计划 `(CorePlan Bool × CorePlan (List Row))`。

### C.2 为什么开时间点变量会导致模式分歧，而受保护存在量词下两者一致？

`CrvBlock1/DogwoodBridge.lean` 用一对极简的反例/正例定理揭示了双模式编译的精妙之处：考虑公式
$$\text{openTpComparison} \triangleq \text{tp}(\text{"t"}) \land (\text{"t"} = 0)$$
并在单事件空环境迹 `singletonTrace`（索引 `0`，空环境 `env = []`）上分别求值：
* **开放变量 `"t"` 时两模式分歧（`open_tp_modes_diverge`）**：
  * 在布尔模式 `evalBool` 下：左支 `pointTest "t"` 只做一致性测试 `(lookup [] "t").all (domEq · 0)`，因 `"t"` 未绑定而真空通过（`true`），但**不会**把 `"t" ↦ 0` 写入环境；右支 `compareTest` 在空环境中读取 `lookup [] "t"` 得到 `none`，比较失败返回 `false`！
  * 在关系模式 `evalRows` 下：左支 `pointScan "t"` 主动生成绑定行 `[("t", .int 0)]`，经 `join` 注入环境 `overlay [] [("t", .int 0)]`，右支 `compareRows` 读到 `"t" = 0` 成功通过，最终返回长度 `1` 的行表！
* **加上存在量词后两模式严格一致（`exists_tp_modes_agree`）**：
  * 一旦写成闭合安全公式 `.exists "t" openTpComparison`，`lowerFormula` 对 `.exists x f` 强制规定**布尔入口 `existsBool x` 也必须以关系模式 `(lowerFormula a f).2` 求值子公式 `f`** 并检查行表非空！因此 `evalBool` 返回 `true`，`(evalRows ...).length = 1`，两种模式完美对齐。

### C.3 静态安全检查与数值无溢出契约

为防止“自由未绑定变量”或“非安全范围表达式”导致上述分歧或运行时不可计算，`DogwoodBridge.lean` 定义了静态认证器 `certifySafeFragment : DogwoodFormula → Option SafeFragment`：
* **`Closed f`**：无自由变量（`f.freeVariables = []`）。
* **`RangeRestricted mode f`**（由左至右数据流分析 `rowFlow mode [] f` 判定）：
  * 谓词 `predicate p` 的参数只能是 `.var`、`.lit` 或 `.wildcard`（且在 `.rows` 模式下导出出现的变量）；
  * 合取 `and l r` 将左支（或 `directPredicate l`）绑定的变量传给右支 `scope`；
  * 否定 `not f` 强制切换至 `.bool` 模式检查且不导出新变量（返回 `[]`）；
  * `since _ l r` 先在当前模式检查锚点右支 `r` 得到行绑定 `rs`，再在 `bound ++ rs` 下以 `.bool` 模式检查持续条件 `l`；
  * `exists x f` 必须在 `.rows` 模式下检查 `f`（去除外层同名的 `x` 遮蔽），且要求返回列 `cols` 必须包含 `x`；
  * 等式比较 `comparison .eq l r` 在 `.rows` 模式下允许单侧为未绑定裸变量（且另一侧 `termScoped`）从而绑定该变量，其余比较均要求两侧都已 `termScoped`；
  * 聚合 `agg kind vars f` 要求 `f` 在 `.rows` 模式下产出的列覆盖所有分组变量 `vars`（且 `.sum name` 要求 `name ∈ vars`）。
* **`NonOverflowing` 数值审计**：`NumericAudit` 显式追踪每个访问节点上的窗口秒数乘法（`intervalMul`）、时间戳相减（`timestampSub`）和 `i64` 算术/索引转换（`i64Arithmetic`）是否全部满足 `FitsI64`（$[-2^{63}, 2^{63}-1]$）。

> **Theorem C.1 (`dogwood_safe_fragment_sound`, `open_tp_modes_diverge`, `exists_tp_modes_agree`, `CrvBlock1/DogwoodBridge.lean`)**  
> 1. **(`dogwood_safe_fragment_sound`)**: *For every certified `safe : SafeFragment`, trace `tr : Trace`, position `i : Fin tr.length`, and environment `env : Env`, if `hb : NonOverflowing (boolAudit tr i.val env safe.formula)` and `hr : NonOverflowing (rowsAudit tr i.val env safe.formula)`, then:*
>    $$\text{evalCheckedPlan}\ (\text{toCorePlan}\ \text{safe}).1\ tr\ i.\text{val}\ env = \text{some}\ (\text{evalBool}\ tr\ i.\text{val}\ env\ \text{safe.formula})$$
>    $$\land\quad \text{evalCheckedPlan}\ (\text{toCorePlan}\ \text{safe}).2\ tr\ i.\text{val}\ env = \text{some}\ (\text{evalRows}\ tr\ i.\text{val}\ env\ \text{safe.formula}).$$
> 2. **(`open_tp_modes_diverge`)**: *For the unclosed formula `openTpComparison` on `singletonTrace` at index `0` with `env = []`, `evalBool ... = false` whereas `(evalRows ...).length = 1`.*
> 3. **(`exists_tp_modes_agree`)**: *For the guarded existential `.exists "t" openTpComparison` on `singletonTrace` at index `0` with `env = []`, `evalBool ... = true` and `(evalRows ...).length = 1`.*

**与论文 Theorem 1（双模式与严格迹桥梁）的衔接说明（严守实事求是边界）**：
* `CrvBlock1/DogwoodBridge.lean` 在 Lean 4 中机械化证明了 Dogwood 安全片段到双模式 `CorePlan`（`CorePlan Bool × CorePlan (List Row)`）的编译与无溢出审计等价性（以及开闭 `tp` 行为差异）；
* `CrvBlock1/StrictBridge.lean` 机械化证明了 `TemporalFormula` 经 `embedCommon` 嵌入 `CoreFormula` 后在严格单调迹上的语义等价性；
* 注意 `CorePlan` 与 `CoreFormula` 在 Lean 中是两个独立的目标类型，目前形式化中并未额外证明将两者串联起来的单一 `DogwoodFormula → CoreFormula` 组合翻译定理，因此论文 Theorem 1 应严格按上述三项独立已证结论分条款精确陈述。

---

## D. 表达能力严格分离定理与对 `BenediktLibkin00`（`legacy_fo_tc0.tex` Prop. 2.3）的精确协调

本节旨在厘清论文 Section 3 最关键、也最容易被逻辑与数据库背景的审稿人误解的理论边界：**一方面，通过规范定义 $\mathcal{L}_{\mathrm{adom}}(<,=,C)$ 与实闭域 o-minimality，CRV 相比受限活跃域逻辑与实数算术时序逻辑建立了无懈可击的严格表达力分离；另一方面，该结论与 `BenediktLibkin00` 的自然-活跃坍缩及 `legacy_fo_tc0.tex` Proposition 2.3 完全一致，共同解释了 CRV 静态量词坍缩的工程价值。**

### D.1 `legacy_fo_tc0.tex`（基于 `BenediktLibkin00`）究竟证明了什么？

先精确还原 `overleaf/legacy_fo_tc0.tex` 中的三个理论陈述及两条显式备注：
1. **Proposition 2.1（`\label{prop:FO}`，直接援引 `BenediktLibkin00` 嵌入式有限模型论）**：  
   在扩展结构 $S^+(M)$ 上，底层算术解释为有序实域 $\mathcal{R} = (\mathbb{R}; 0, 1, +, -, \cdot, <)$，算术原子为有理系数多项式等式/不等式。对于任意带无限制实数量词（$\exists x \in \mathbb{R}$）的一阶公式 $\psi$，存在算法将其等价转换为一个**仅含活跃域量词**（$\exists^{\mathrm{adom}} x \in B_M$，其中 $B_M = D \cup A_M$）的一阶公式 $\psi'$。**注意**：$\psi'$ 的原子中仍然允许出现实域算术多项式（$+,-, \cdot, <$）！
2. **Corollary 2.2（`\label{corr:FO}`）**：  
   对于每个**固定**的 FO 公式，在时间戳、数据库条目与自由变量均以二进制有理数编码时，其数据复杂度属于 $\mathrm{TC}^0$ 成员界。作者明确标注 caveat（第 112 行）：*“This is a fixed-formula evaluation bound; it does not bound compilation cost.”*
3. **Proposition 2.3（`legacy_fo_tc0.tex` 第 172–179 行）**：  
   将未来时态、严格时间戳（无同时刻与过去算子）的实数算术 MFOLTL 公式 $\varphi$ 通过标准翻译 $T_z(\varphi)$ 翻译为 $S^+(M)$ 上的 FO 公式，再对其应用 Proposition 2.1，即得仅含活跃域量词的 FO 公式 $\chi(z)$，从而证明固定公式的批处理数据复杂度同样在 $\mathrm{TC}^0$ 中。
4. **Target-Language Remark（`legacy_fo_tc0.tex` 第 249–253 行的关键提醒）**：  
   *“The construction yields active-domain FO. Expressibility of its output in the original active-domain MFOLTL syntax would require a separate back-translation or expressiveness proof; no such claim is made here.”*  
   也就是说，**`BenediktLibkin00` 坍缩产出的是平坦结构 $S^+(M)$ 上的多变量一阶关系查询 $\chi(z)$，而不是原本的活跃域时序公式。**

### D.2 校准例子 $\varphi_{\mathrm{cal}}$ 与严格表达力分离定理的精确修正（`gpt-6.2-sol` 核查）

在阐述相对于活跃域监控的表达力优势时，必须严格区分**“直接见证枚举失败的直观动机例子”**与**“真正可证不可表达的严格语言分离定理”**：
1. **为什么 $\varphi_{\mathrm{cal}}$ 不能用来与顺序活跃域逻辑 $\mathcal{L}_{\mathrm{adom}}(<, =, C)$ 做表达力分离？**  
   考虑带有规范全称活跃域绑定的校准例式
   $$\varphi_{\mathrm{cal}} \equiv \exists x \in \mathbb{R}.\ \blacksquare_{[0, \Delta]}\ \forall_{\mathrm{adom}} l, u, s.\ \big(\mathrm{Obs}(l, u, s) \implies (l < x < u \land x \neq s)\big).$$
   若构造开区间 $(b, c)$ 并避开活跃域点，所有把 $\exists x$ 简单限制为在 $\mathrm{adom}(\sigma_{\le i}) \cup C_\varphi$ 中穷举候选证人的监控策略确实都会失败。**然而**，在有限时间窗口与稠密实数 $\mathbb{R}$ 上，有限多个排除点 $\{s_j\}$ **永远无法掏空**一个非空开区间 $(L, U)$！因此 $\varphi_{\mathrm{cal}}$ 成立**当且仅当**窗口内任意两条观测都满足 $l_a < u_b$——这恰好等价于仅使用两个受保护 $\blacklozenge$ 子句与序比较的活跃域公式 $\neg \exists^{\mathrm{adom}} l_a, u_b.\ (\blacklozenge_{[0,\Delta]} \mathrm{Obs}(l_a, \cdot, \cdot) \land \blacklozenge_{[0,\Delta]} \mathrm{Obs}(\cdot, u_b, \cdot) \land l_a \ge u_b)$！同时，Dogwood 的行绑定语义自身也支持对作用域内等式做绑定（`DogwoodBridge.lean:394` `rowsForComparison`）。因此不能笼统宣称 Dogwood/MonPoly/VeriMon 作为系统整体表达不了 $\varphi_{\mathrm{cal}}$。
2. **严格的语言分离反例（Theorem 2 的正确构造）**：  
   若定义明确排除加乘算术项的**仅含序与等号的活跃域逻辑 $\mathcal{L}_{\mathrm{adom}}(<, =, C)$**（原子仅为 $<, =$, 关系与有限常数集 $C \subset \mathbb{R}$），只需单步仿射见证查询
   $$\varphi_{\mathrm{dbl}} \equiv \exists_{\mathrm{adom}} a, b.\ \big(\mathrm{Pair}(a, b) \land \exists x \in \mathbb{R}.\ (x = 2a \land x < b)\big).$$
   取由阿基米德性质保证的有理数 $M \in \mathbb{Q}$ 满足 $M \ge 1$ 且对所有 $c \in C$ 有 $M > c$，设 $a_1 = M + 1, b_1 = M + 3/2, b_2 = 2M + 3$，并使两条单事件有理迹 $\tau_1 = [\mathrm{Pair}(a_1, b_1)]$ 与 $\tau_2 = [\mathrm{Pair}(a_1, b_2)]$ 具有相同时间戳 $0$ 与 `baseIdx = 0`，则在 $\mathrm{adom}(\tau) \cup C$ 上关于 $(<, =, C)$ 与时钟完全序同构，故任何 $\mathcal{L}_{\mathrm{adom}}(<, =, C)$ 公式对二者真值相同；而 $\tau_1 \not\models \varphi_{\mathrm{dbl}}$（因 $2a_1 > b_1$）、$\tau_2 \models \varphi_{\mathrm{dbl}}$（证人 $x = 2a_1 < b_2$）。
3. **整数域的严格分离（Theorem 3 的正确构造）**：  
   对带有 `+1` 算术的活跃域公式，有限窗内的离散整数排除查询 $\exists x \in \mathbb{Z}.\ \blacksquare_{[0,\Delta]}(l \le x \le u \land x \neq s)$ 其实也可以固定量词深度表达（即检查 $L \notin E$ 或存在某个 $e \in E \cap [L, U)$ 满足 $e + 1 \notin E$）。因此，离散整数域 $\mathcal{L}_{\text{CRV}}(\mathbb{Z})$ 对实数算术时序逻辑（$\mathcal{L}_{\text{CRV}}(\mathbb{R})$ 及一切无整数/模谓词的实闭域时序逻辑）的严格分离应采用单事件奇偶性查询 $\varphi_{\mathrm{even}} \equiv \exists_{\mathrm{adom}} y.\ (\mathrm{Val}(y) \land \exists x \in \mathbb{Z}.\ 2x = y)$，由 $(\mathbb{R}; 0,1,+,\cdot,<)$ 的 o-minimality 一举证毕！

> **Theorem D.1 (Refined Strict Expressiveness Separations)**  
> 1. *$\mathcal{L}_{\text{CRV}}(\mathbb{R})$ strictly separates from order/equality-only active-domain temporal logic $\mathcal{L}_{\mathrm{adom}}(<, =, C)$ via $\varphi_{\mathrm{dbl}}$.*  
> 2. *$\mathcal{L}_{\text{CRV}}(\mathbb{Z})$ strictly separates from real-arithmetic temporal logic without integer/modulo predicates (and from $\mathcal{L}_{\mathrm{adom}}(<, =, C)$) via $\varphi_{\mathrm{even}}$, while lattice-gap constraints such as $1 < 2x < 2$ demonstrate real-vs-integer feasibility divergence on the same formula.*

### D.3 关键协调：为什么这不与 `BenediktLibkin00` 矛盾？（理论可达 vs. 朴素求值开销）

如果审稿人读过 `BenediktLibkin00`（或看到本文提及 `legacy_fo_tc0.tex` Prop. 2.3），极可能会提出尖锐质疑：
> *“既然 `BenediktLibkin00` 已经证明在 $(\mathbb{R}; <, +, \times)$ 上任意无限制实数量词一阶公式都可以坍缩成等价的活跃域一阶公式 $\chi(z)$，那你们为什么还说活跃域监控受限？”*

论文必须用**极度清晰、毫无含糊的语言**给出以下三层精准区分，彻底消除任何表面矛盾：

| 对比维度 | **序/等号活跃域逻辑 $\mathcal{L}_{\mathrm{adom}}(<, =, C)$** | **Benedikt–Libkin 平坦活跃域 FO 坍缩**（`legacy_fo_tc0.tex` Prop. 2.1 & 2.3 over $S^+(M)$ with $(<,+,\times)$） | **CRV 窗口局部 RQC + 在线数据结构**（`L_CRV` + Tier 1–3 + `HellyDeque` / `DualScan`） |
| :--- | :--- | :--- | :--- |
| **理论表达力（$\mathbb{R}$ 上）** | **严格更弱**：不含加乘算术项，无法表达如 $\varphi_{\mathrm{dbl}}$ 的仿射关系（注：有限窗开区间纯序交集如 $\varphi_{\mathrm{cal}}$ 可通过成对 `Once` 表达，仅直接枚举 $x \in \mathrm{adom}(\tau)$ 失败）。 | **理论上等价（针对未来严格时间戳 FO over $S^+(M)$）**：通过实闭域量词消去，可将 $\exists x \in \mathbb{R}$ 改写为平坦数据库 $S^+(M)$ 上的活跃域 FO 公式 $\chi(z)$（提供固定公式 $\mathrm{TC}^0$ 数据复杂度**成员资格**）。 | **完整支持 $\exists x \in \mathbb{R}$ 与 $\exists x \in \mathbb{Z}$**：通过静态编译计划与运行时精确 RQC 保留无约束算术量词语义。 |
| **结果是否在原时序语言内** | 是（Safe-Range MFOTL）。 | **否**：`legacy_fo_tc0.tex` 第 249–253 行明确指出，针对未来严格时间戳 `EventSequence` 片段生成的 $\chi(z)$ 属于 $S^+(M)$ 上的平坦活跃域 FO，未必能回译为活跃域 MFOTL。 | **保留时序骨架与可执行消去节点**：静态接受公式编译为迹无关的 `CTRAPlan` / `LiaCTRAPlan`（运行时经无 SMT `.project`/`.parametric` 节点求值），保持时序与 `exAdom`/`allAdom` 结构。 |
| **流式单步 / 窗口计算复杂度** | 仅支持 `adom` 查询（无加乘算术消去），无法表达如 $\varphi_{\mathrm{dbl}}$ 的仿射关系或 $\varphi_{\mathrm{even}}$ 的整除关系；关系连接随活动窗口元组规模增长。 | **$\mathrm{TC}^0$ 成员界不等价于低常数流式算法**：`BenediktLibkin00` 仅给出固定公式数据复杂度 $\mathrm{TC}^0$ **成员资格（membership）**；通用自然-活跃坍缩将窗口量词化为跨时间戳多表连接，在朴素关系求值策略下代价可达 $\Theta(W^2)$ 至 $\Theta(W^d)$，一般还需代数 QE 预处理或运行时 SMT。 | **分层受限代价**：在线 `HellyDeque`（闭尾窗空态起点、单元有理算术下每步 $\le 8$ 次逻辑双端队列操作，外加独立排除表维护：Lean 线性关联表 / Rust 原地 `BTreeMap` $O(\log(1+W_{\mathrm{active}}))$）、`SinceQueue` $\le 2$ 次、`SingleAnchor` `stepCost <= 4`，空间 $O(W)$；离线扫描树在 Lean 抽象共秩模型（等长数组）下 Work $O(N)$、Span $O(\log N)$；规范化静态模板同享 `Uniform-TC^0` 成员界。 |
| **整数域 $\mathbb{Z}$（LIA）情形** | 缺乏整数见证与模同余消去，无法表达单事件奇偶性查询 $\varphi_{\mathrm{even}}$ 等线性整数关系。 | **`BenediktLibkin00` 的实域 o-minimal 坍缩不直接适用于整数域**：$(\mathbb{Z}; <, +, \times)$ 不可判定；$(\mathbb{R}; 0, 1, +, \cdot, <)$ 的 Tarski o-minimality 无法表达 $\varphi_{\mathrm{even}}$ 与整数格点/同余周期（Theorem 3）。 | 由 LIA 虚拟替换（`LIA Cut Sampling` 与 `lcm` 有限测试点，跳过非空有限集成员测试）及 `compileLiaProgram` 递归回退精确处理，无需运行时 SMT。 |

**一句话总结给审稿人的核心论点（Golden Takeaway）**：
1. **对 $\mathcal{L}_{\mathrm{adom}}(<, =, C)$ 与无整数谓词实数时序逻辑**：$\mathcal{L}_{\text{CRV}}(\mathbb{R})$ 借 $\varphi_{\mathrm{dbl}}$ 与 $\mathcal{L}_{\mathrm{adom}}(<, =, C)$ 严格分离，$\mathcal{L}_{\text{CRV}}(\mathbb{Z})$ 借 $\varphi_{\mathrm{even}}$ 与实数算术时序逻辑严格分离。
2. **对 `BenediktLibkin00` 平坦活跃域 FO 坍缩（`legacy_fo_tc0.tex` Prop. 2.3）**：在 $(\mathbb{R}; <, +, \times)$ 上，未来严格时间戳片段确实可理论上坍缩为 $S^+(M)$ 上的活跃域 FO（这是批处理落入 $\mathrm{TC}^0$ 成员资格的基石）；CRV 并非否定该坍缩，而是避免朴素求值带来的多时间戳连接膨胀，将窗口消去编译为确定性、无 SMT 的在线与并行核。
