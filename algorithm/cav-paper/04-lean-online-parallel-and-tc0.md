# Lean Block 4（在线滑动窗口与并行扫描）及 `formalization-final`（$\text{DLOGTIME-Uniform TC}^0$）精确抽取文档

> **定位与用途**：本文档为 CAV 论文 Section 4（4.2 在线流式算法、4.3 并行扫描与 $\text{Uniform-TC}^0$ 成员资格（Membership）、4.4 机械化证明与 TCB 边界）提供**严格对齐 Lean 4 源码的数学表述、定理边界、复杂度常数与勘误说明**。所有路径、符号名、假设条件与数值界均直接核对自 `formalization/crv-lean/CrvBlock4/` 与 `formalization/formalization-final/`。

---

## 一、在线滑动窗口算法（`CrvBlock4`: `WindowChain`, `QueueCost`, `HellyDeque`, `ExclCounts`, `SinceQueue`, `SingleAnchor`）

在线监控面临的核心难点在于：滑动窗口的约束（区间极值、守卫布尔值、时序锚点）通常只构成**无逆元半群（Monoid/Semigroup without Inverse）**——新事件到达时容易合并进来，旧事件滑出窗口时却无法通过“减法”直接撤销。`CrvBlock4` 针对不同逻辑片段机械化验证了三类在线数据结构。

### 1.1 `WindowChain`：从右向左的单调支配链（Monotone Dominance Chain）

* **直观理解**：在滑动窗口中维护最紧下界（或最紧上界）时，如果一个**更晚到达**的界比之前某个旧界**更强或一样强**，那么在后续任意时间窗口推进中，旧界永远不可能比新界晚过期，也不可能比新界更紧——因此旧界被“永久支配”，可以直接从队尾弹出。`windowChain` 将这一“去重保序的后缀未支配链”定义为纯函数规范。
* **Lean 核心定义**（`CrvBlock4/WindowChain.lean`）：
  * `windowChain {β : Type} [LinearOrder β] : List (ℚ × β) → List (ℚ × β)`，按从左到右折迭：每追加元素 `x`，过滤掉已有列表中满足 `x.2 < q.2` 之外的旧元素（即仅保留**严格更强**的旧元素；若界相等则保留较晚出现的新元素）。
  * `windowChain_decreasing`：存活链条的值严格递减 `(windowChain xs).Pairwise (fun a b => b.2 < a.2)`，因此**队首即全局极值**。

> **Lemma 4.1 (`WindowChain` Equivalence, Commutation, and Extremum)**
> *Let `xs : List (ℚ × β)` be timestamp-monotone (`xs.Pairwise (fun a b => a.1 ≤ b.1)`).*
> 1. *(Time-Filter Commutation)* `(windowChain xs).filter (fun a => decide (cut ≤ a.1)) = windowChain (xs.filter (fun a => decide (cut ≤ a.1)))`.
> 2. *(Recency & Strength Coverage)* `∀ a ∈ xs, ∃ b ∈ windowChain xs, a.1 ≤ b.1 ∧ a.2 ≤ b.2`.
> 3. *(Head Equals Window Fold)* For any bottom element `bot : β` satisfying `∀ b, bot ≤ b`, `((windowChain xs).head?.map Prod.snd).getD bot = xs.foldl (fun b p => max b p.2) bot`.
> *(Lean 4: `CrvBlock4/WindowChain.lean`: `windowChain_filter_time`, `windowChain_covers`, `windowChain_head_fold`)*

---

### 1.2 `QueueCost`：通用势能法均摊记账（Potential-Function Amortized Accounting）

* **直观理解**：虽然单步操作可能从队首批量弹出许多过期元素，或从队尾弹出许多被新元素支配的旧元素，但每个元素**至多被插入一次、至多被移除一次**。`QueueCost.lean` 用队列当前长度 `size s` 作为势能函数，抽象出通用 FIFO/双端队列的均摊上界定理。
* **Lean 记账模型**（`CrvBlock4/QueueCost.lean`）：
  * 单步代价定义为插入次数加上势能净流失：
    `queueStepCost size push step s a := push a + (size s + push a - size (step s a))`
  * 整个序列的累计代价记为 `(runQueueCost size push step s xs).1`。

> **Lemma 4.2 (Generic Queue Amortized Bound)**
> *Assume every transition satisfies `size (step s a) ≤ size s + push a` (`hstep`). Then:*
> 1. *(One-Step Potential Identity)* `queueStepCost size push step s a + size (step s a) = size s + 2 * push a`.
> 2. *(Trace Potential Identity)* Let `r := runQueueCost size push step s xs`. Then `r.1 + size r.2 = size s + 2 * (xs.map push).sum`.
> 3. *(Linear Aggregate Bound)* If `size empty = 0` and `∀ a, push a ≤ 1`, then `(runQueueCost size push step empty xs).1 ≤ 2 * xs.length`.
> *(Lean 4: `CrvBlock4/QueueCost.lean`: `queueStepCost_potential`, `runQueueCost_potential`, `runQueueCost_total_le`, `runQueueCost_total_le_two_mul`)*

---

### 1.3 `HellyDeque` & `ExclCounts`：Tier 2 在线 4 分量状态机与精确排除计数

* **直观理解**：对于 Tier 2 窗口合取型存在量词 $\exists x \in \mathbb{R}$，每个事件进入窗口时可能贡献一个 `HellyContribution`（时间戳 `ts : ℚ`、离散守卫 `guardOk : Bool`、可选下界 `optLower : Option (LowerBound ℚ)`、可选上界 `optUpper : Option (UpperBound ℚ)`、可选单点排除 `optExcl : Option ℚ`）。为了实现在线增量维护并避免 $O(W)$ 重扫，`HellyDequeState` 维护 **4 条独立生命周期的队列 + 1 张排除点多重度表**：
  1. `falseGuards : List ℚ`：仅记录违反守卫（`guardOk = false`）的事件时间戳 FIFO 队列；
  2. `dequeL : List (ℚ × LowerBound ℚ)`：按 `windowChain` 维护的单调下界双端队列（队头过期、队尾去支配）；
  3. `dequeU : List (ℚ × UpperBound ℚ)`：按对偶序 `(UpperBound ℚ)ᵒᵈ` 的 `upperChain` 维护的单调上界双端队列；
  4. `exclQueue : List (ℚ × ℚ)` 与 `exclCounts : ExclCounts`：按时间顺序记录活跃排除点的 FIFO 队列，以及同步维护各排除点活跃多重度的映射表（在 Lean 中为 `abbrev ExclCounts := List (ℚ × Nat)` 关联表）。
* **短路优化（Short-Circuit Exclusion Check）**：`excludedSingleton` 与 `decideState` 利用 Helly 坍缩的稠密性性质——当存在假守卫时直接返回 `false`；否则**仅当**上下界收紧为闭单点区间 $[l, l]$（即 `lowerHead st = [.finite l false]`、`upperHead st = [.finite u false]` 且 `l = u`）时，才查询 `0 < lookup l st.exclCounts`！任何非退化区间 $(l < u)$ 或无限端直接跳过排除表查询。

> **Theorem 4.3 (`HellyDeque` Correctness and Amortized Deque Complexity)**
> *Let `W : ℚ` with `0 ≤ W`, let `hist : List HellyContribution` be timestamp-monotone (`hist.Pairwise (fun a b => a.ts ≤ b.ts)`) with all timestamps `≤ prev`, and let `c : HellyContribution` satisfy `prev ≤ c.ts`. Under `Invariant W prev hist st`:*
> 1. *(Invariant Preservation)* `Invariant W c.ts (hist ++ [c]) (step W st c).2`.
> 2. *(Exact Equivalence to Full-Window Helly)* `(step W st c).1 = decideWindow (activeAt W c.ts (hist ++ [c]))`.
> 3. *(Real-Witness Completeness)* `(step W st c).1 = true ↔ ∃ z : ℝ, ∀ e ∈ activeAt W c.ts (hist ++ [c]), ContributionHolds e z`.
> 4. *(Amortized Deque Work)* Starting from `HellyDeque.empty` over any trace `hist`, the total logical deque operations satisfy `runCost W hist ≤ 8 * hist.length` (at most `4` pushes per contribution across the 4 queues, hence at most `8` logical deque push/pop operations amortized per step).
> *(Lean 4: `CrvBlock4/HellyDeque.lean`: `hellyDeque_inv_preserved`, `hellyDeque_step_correct`, `hellyDeque_step_correct_real`, `hellyDeque_amortized_bound`)*

* **重要边界与 Cost Model 说明（Lean 关联表 vs Rust `BTreeMap`）**：
  * **势能与抽象步数口径**：`hellyDeque_amortized_bound` 针对**闭尾窗 $[t_{\mathrm{now}}-W, t_{\mathrm{now}}]$** 从空状态出发计数，且 `queueSize` **仅统计 4 条队列的长度之和**（`falseGuards.length + dequeL.length + dequeU.length + exclQueue.length`），衡量的是**单元算术模型下的逻辑队列操作步数**，不包含 `exclCounts` 字典本身的插入、过期删减与查询代价（文档注释明确说明：*"The association list is accounted for separately"*）。
  * **Lean 中的 `ExclCounts` 代价**：`ExclCounts.lean` 将排除多重度表实现为确定性去重正计数关联表（维持 `Unique` 键无重复与 `Positive` 计数 $>0$ 不变量，满足 `length_le_live`: `table.length ≤ live.length`）。`HellyDeque.exclCounts_work_le` 证明了即使存在重复排除点键：
    $$\text{lookupVisits}(x, \text{exclCounts}) \le |\text{activeAt}(W, \text{now}, \text{hist})|, \qquad \text{adjustVisits}(f, x, \text{exclCounts}) \le |\text{activeAt}(W, \text{now}, \text{hist})| + 1$$
    即在 Lean 关联表模型下，单次查找/更新的最坏访表步数为活跃窗口事件数 $W_{\text{active}}$ 的线性界 $O(W_{\text{active}})$。
  * **Rust 中的工程实现**：在 `crv-rust/crates/crv-parallel/src/online.rs` 的原地路径（`step_in_place` / `helly_step_impl`）中，`ExclCountsMap` 底层采用 `std::collections::BTreeMap<ExactRat, usize>`（列为受信任外部类型契约 `ExExclCountsMap`）。因此在 Rust 实现中，排除点插入、过期删减与单点探测每次字典操作为 $O(\log(1 + W_{\text{active}}))$ 次键比较（而成员探测仅当闭单点 `[l, l]` 出现时触发）；对于大跨度时间戳跳跃导致一次过期 $k$ 个旧排除点时，该步同样执行 $k$ 次减计操作。

---

### 1.4 `SinceQueue` & `SingleAnchor`：保留同时刻顺序的 `SINCE` 在线队列与 $0 \in I$ 特化

* **直观理解**：监控度量算子 $\theta \ \mathcal{S}_I \ \eta$ 时，若当前步 $\theta$ 不成立，所有历史锚点全部作废（清空队列）；若当前步 $\eta$ 成立，当前时间戳 $t$ 作为新锚点压入队尾。由于同时刻可能到达多个事件（`τ_j = τ_{j+1}`），且 `Since` 的区间检查 $t - a \in I$ 在 $a$ 上单调反序，`SinceQueue` 必须使用**保留全部位置与同时刻重复时间戳的 FIFO 队列** `anchors : List ℚ`，每步先按 `upperOkQ I (t - a)` 从队头淘汰过期锚点，再检查最老存活锚点 `a` 是否满足 `lowerOkQ I (t - a)`（由有序性与 `lower_at_mono` 保证：最老存活锚点是所有存活锚点中 $t - a$ 最大的，若它不满足下界，则没有任何存活锚点满足）。
* **特化情形 `SingleAnchor`（当 $0 \in I$ 时）**：若度量区间包含零延迟（`I.Contains (0 : ℝ)`），那么任何最新到来的合规锚点只要未超过上界 `upperOkQ I (t - a)`，就已经自动满足下界（因为 $t - a \ge 0$ 且 `lowerOk I 0`）。此时**只需保留最新的一个合法锚点** `SingleAnchorState := Option ℚ`！

> **Theorem 4.4 (`SinceQueue` and `SingleAnchor` Correctness & Complexity)**
> *Let `hist : List (ℚ × Bool × Bool)` be timestamp-monotone (`hist.Pairwise (fun a b => a.1 ≤ b.1)`).*
> 1. *(Queue Invariant & Correctness)* `SinceQueue.step` preserves `SinceQueueInvariant I hist st` (`st.anchors = survivingAnchorsSpec I hist`), and for `(hist ++ [(t, θ, η)])` timestamp-monotone (with `I.WellFormed`), `(SinceQueue.step I (sinceQueueState I hist) t θ η).1 = true ↔ sinceSpec (historyTimes es) (historyTheta es) (historyEta es) I hist.length`.
> 2. *(Amortized vs. Burst Expiry Cost)* Over any trace `hist`, `sinceQueueRunCost I hist ≤ 2 * hist.length` (amortized $O(1)$, at most $2$ logical queue operations per step). On a single step ending a prefix of length `n` with `st.anchors.length < n`, `stepCost I st e ≤ n + 1` in general, and `stepCost I st e ≤ n` when `I.WellFormed` (a large timestamp jump or guard reset can trigger a linear batch expiry attaining this single-step bound).
> 3. *(Zero-Delay `SingleAnchor` Refinement & Strict Worst-Case $O(1)$)* When `I.Contains (0 : ℝ)`, under `s = q.anchors.getLast?`, `q.anchors.Pairwise (· ≤ ·)`, and `∀ a ∈ q.anchors, a ≤ t`, `SingleAnchor.step I s t θ η` returns the exact same Boolean verdict as `SinceQueue.step I q t θ η` and maintains `next_s = next_q.anchors.getLast?`. Furthermore, unconditionally,
>    `SingleAnchor.stepCost I s t θ η ≤ 4 ∧ ((SingleAnchor.step I s t θ η).2.toList).length ≤ 1`
>    (strict worst-case $O(1)$ time and $O(1)$ space).
> *(Lean 4: `CrvBlock4/SinceQueue.lean`: `sinceQueue_inv_preserved`, `sinceQueue_run_correct`, `sinceQueue_amortized_bound`, `sinceQueue_stepCost_le`, `sinceQueue_stepCost_le_of_wellFormed`, `singleAnchor_correct`, `singleAnchor_worstCase_O1`)*

---

## 二、离线并行双单调扫描（`CrvBlock4`: `DualScan.lean`, `ScanTree.lean`, `RankMerge.lean`）

> [!WARNING]
> **重要勘误（vs. 早期文档预览 `/tmp/cav_google_doc_preview.md` Sec 4.2）**：
> 早期提纲预览曾将 `DualScan` 误述为“在线 Front/Back 双栈惰性翻转半群队列”。**事实核查结果**：`CrvBlock4/DualScan.lean` 形式化的不是在线双栈队列，而是针对有限全长迹数组 `ts : Array ℚ`、`θ η : Array Bool` 的**离线并行双单调扫描（Offline Parallel Dual Monotone Scan）**——用于批量计算双向时序算子 `Since`（`parallelSince` / `parallelSinceBSearch`）与 `Until`（`parallelUntil` / `parallelUntilBSearch`）。（`DualScan.lean` 中没有任何在线双栈代码。）

### 2.1 算法核心架构：时间反演共轭 + 窗口边界定位 + 并行 `ScanTree`

1. **精确索引级规约与 `Until`/`Since` 反演对称性**：
   * `sinceSpec` 与 `untilSpec` 分别对应 `CoreFormula.sat` 的 `.since I φ ψ` 与 `.until I φ ψ` 语义（`sinceSpec_iff_sat`, `untilSpec_iff_sat`），严格区分同时刻下的不同数组下标（`Ties in timestamps do not identify positions`）。
   * **时间反演共轭（`sinceSpec_reverse_iff`）**：通过 `reverseMap Neg.neg ts`（取反时间戳并反转数组顺序）与 `reverseMap id θ`、`reverseMap id η`，索引 `i` 上的未来算子 `untilSpec ts θ η I i` **精确等价于**反转后索引 `N - 1 - i` 上的过去算子 `sinceSpec`！因此 `parallelUntil` 直接通过调用 `parallelSince` 并反转输出实现。
2. **两阶段并行计算（`evalSince`）**：
   * **阶段一：计算每个查询位置 $i$ 的有效历史窗口 `[lo_i, stop_i)`**（`ScanBounds := Array (Nat × Nat)`）。因为 `ts` 单调不减（`MonotoneTimes ts`），差值 `ts[i] - ts[j]` 随 `j` 增大而单调不增，所以满足 `upperOkQ I (ts[i] - ts[j])` 的下标形成后缀 `lo_i ≤ j`，而满足 `lowerOkQ I (ts[i] - ts[j])` 的下标形成前缀 `j < stop_i`（其中 `stop_i ≤ i + 1`）。`DualScan.lean` 为该阶段提供了两个已验证的边界引擎（**C2 对称秩归并**与 **C1 并行二分**）。
   * **阶段二：基于 `ScanTree` 的双并行前缀最大值扫描（`witnessScansCost`）**：
     * `ScanTree.lean` 实现了一棵平衡二叉树结构的包容性前缀最大值扫描 `prefixMaxScan n leaf`（Upsweep `ScanTree.build` 自底向上归约区间最大值，Downsweep `ScanTree.emit` 将左子树前缀携带值 `carry` 并行下推到互不相交的子树叶区间）。
     * 对 `η = true` 和 `θ = false` 分别计算一趟 `prefixMax`（使用 1-based 编码 `witnessCode xs want i := if bAt xs i = want then i + 1 else 0`，以 `0` 表示不存在）：
       * `good[stop - 1]!` 给出 `< stop` 范围内**最晚出现 `η = true`** 的位置（编码为 $j + 1$）；
       * `bad[i]!` 给出 `≤ i` 范围内**最晚违反 `θ = false`** 的位置（编码为 $k + 1$）。
     * 位置 $i$ 上 `sinceSpec` 为真，当且仅当窗口非空且最晚好点严格落在窗口左端之后、且不被任何更晚的坏点隔断：
       `lo < stop ∧ stop ≤ i + 1 ∧ lo < good[stop - 1]! ∧ bad[i]! ≤ good[stop - 1]!`。

### 2.2 `ScanTree` 与两套边界引擎的精确 Work/Span 定理

在 `CrvBase.lean` 的代价模型 `Cost := { work : Nat, span : Nat }`（`seq` 为功相加、跨度相加；`par` 为功相加、跨度取 `max`）下，各模块的精确界如下：

1. **`ScanTree` 前缀最大值扫描**（`CrvBlock4/ScanTree.lean`）：
   * `prefixMaxScan_correct`：`k < (prefixMaxScan n leaf)[i]! ↔ ∃ j ≤ i, k < leaf j`（对 `i < n`）。
   * `prefixMaxScan_work_span`：设 `c := (prefixMaxScanWithCost n leaf).2`，则
     $$\text{c.work} \le 5 n, \qquad \text{c.span} \le 2 (\lceil \log_2 n \rceil + 1) + 1$$
     （注：Lean 中 `Nat.clog 2 n` 即 $\lceil \log_2 n \rceil$）。

2. **引擎 C2：对称 Co-Rank 块归并（`RankMerge.lean` + `computeBoundsMerge`）**：
   * **原理**：无需对每个位置 $i$ 独立二分，而是将单调数组 `ts` 与平移数组 `shifted ts u := ts.map (· - u)` 作为两个有序数组，利用 `coRank` 对角二分切分（块宽 `blockWidth := Nat.clog 2 (nx + ny + 2)`）进行并行块归并（`mergeRanks`），借助相反的平局偏向标志（`rightFirst = decide (I.rightOpen = .closed)` 与 `decide (I.leftOpen = .open)`）一次性读出所有位置的精确秩边界。
   * `mergeRanks_work_span`（`RankMerge.lean`）：`c.work ≤ 8 * (xs.size + ys.size + 1)`，`c.span ≤ 4 * (Nat.clog 2 (xs.size + ys.size + 2) + 1)`。

3. **引擎 C1：独立二分探针（`computeBoundsBSearch` + `rankBinary`）**：
   * **原理**：每个查询行 $i$ 在 `[0, i + 1)` 上独立运行两次 `rankBinary`（`computeBoundsBSearch_probe_le` 证明每行总比较次数 `≤ 2 * Nat.clog 2 (ts.size + 2)`）。

> **Theorem 4.5 (Offline Parallel Dual Monotone Scan Correctness, Work, and Span in Lean Cost Model)**
> *Let `ts : Array ℚ` satisfy `MonotoneTimes ts`, with `θ.size = ts.size`, `η.size = ts.size`, and `N := ts.size`. Let `I : RV.Interval`.*
> 1. *(Functional Correctness)*
>    * For all `i < N`, `(parallelSince ts θ η I)[i]! = true ↔ sinceSpec ts θ η I i` (`parallelSince_correct`, requiring `I.WellFormed`) and `(parallelUntil ts θ η I)[i]! = true ↔ untilSpec ts θ η I i` (`parallelUntil_correct`, requiring `I.WellFormed`).
>    * The binary-search variants `parallelSinceBSearch_correct` and `parallelUntilBSearch_correct` establish the exact same equivalences (without even using `I.WellFormed` in their statements).
> 2. *(C2 Symmetric Rank-Merge in Lean Cost Model: $O(N)$ Work, $O(\log N)$ Span under Unit-Cost Rational Operations)* For every `c ∈ [(parallelUntilMergeWithCost ts θ η I).2, (parallelSinceMergeWithCost ts θ η I).2]`:
>    $$\text{c.work} \le 64 \cdot (N + 1), \qquad \text{c.span} \le 64 \cdot (\lceil \log_2 (N + 2) \rceil + 1).$$
>    *(Lean 4: `CrvBlock4/DualScan.lean`: `parallelScan_merge_work_span`)*
> 3. *(C1 Independent Binary Search on `Until` in Lean Cost Model: $O(N \log N)$ Work, $O(\log N)$ Span)* Let `c := (parallelUntilBSearchWithCost ts θ η I).2`. Then:
>    $$\text{c.work} \le 64 \cdot \big(N \cdot (\lceil \log_2 (N + 2) \rceil + 1) + 1\big), \qquad \text{c.span} \le 64 \cdot (\lceil \log_2 (N + 2) \rceil + 1).$$
>    *(Lean 4: `CrvBlock4/DualScan.lean`: `parallelScan_bsearch_work_span`; note the displayed C1 Lean theorem directly bounds the `Until` evaluator cost and Rust's `crv-parallel::offline` uses recursive median splitting with `partition_point` plus serial LCM scaling / serial `Until` reversal.)*

---

## 三、机械化 $\text{DLOGTIME-Uniform TC}^0$ 成员资格（`formalization-final`）

`formalization/formalization-final/` 是一个完全自包含（不依赖外部原目录，自带独立依赖锁与源码哈希清单）的 Lean 4 证明包，在规范化矩形编码（Normalized Rectangular Encoding）下，将固定公式的批量判定严格归约至 **$\text{DLOGTIME-Uniform TC}^0$** 常数深度阈值电路族。

### 3.1 六大封闭终点定理（`Extensions/UniformTC0/UniformCompletion.lean`）

对于任意签名 `σ : Vocabulary`、任意关系排序等价 `order : Fin (Fintype.card σ.Rel) ≃ σ.Rel`、任意自由变量数 `n : Nat` 以及任意固定公式 `φ`，`UniformCompletion.lean` 给出了**3 个逻辑片段 × 2 种一致性机模型**共 **6 条完全封闭（无任何未实例化叶子电路或一致性假设）的终点定理**：

| 逻辑片段（Fixed Formula `φ`） | 语言定义（Normalized Encoding） | 二进制直接连接一致性（`InBinaryDirectConnectionUniformTC0`） | 标准随机访问多带 $\text{DLOGTIME}$ 一致性（`InStandardDLogTimeUniformTC0`） |
|---|---|---|---|
| **NRA (Real MFOLTL)** `MFOLTL σ (Fin n)` | `Layout.NormalizedNRALanguage order φ` | `normalizedNRABinaryUniformTC0` | `normalizedNRAStandardUniformTC0` |
| **Arbitrary Real FO** `FOFormula σ (Fin n)` | `NRA.NormalizedFORealLanguage order φ` | `normalizedFOBinaryUniformTC0` | `normalizedFOStandardUniformTC0` |
| **All-Integer LIA** `LIA.EmbeddedFormula σ (Fin n)` | `LIA.NormalizedIntegerLanguage order φ` | `normalizedLIABinaryUniformTC0` | `normalizedLIAStandardUniformTC0` |

> **Theorem 4.6 (Mechanized $\text{DLOGTIME-Uniform TC}^0$ Membership for Fixed Normalized Policies)**
> *For every vocabulary `σ : Vocabulary`, relation ordering `order : Fin (Fintype.card σ.Rel) ≃ σ.Rel`, arity `n : Nat`, and fixed formula `φ` (ranging over real `MFOLTL σ (Fin n)`, arbitrary real first-order `FOFormula σ (Fin n)`, or integer `LIA.EmbeddedFormula σ (Fin n)`):*
> *The corresponding normalized language (`Layout.NormalizedNRALanguage`, `NRA.NormalizedFORealLanguage`, or `LIA.NormalizedIntegerLanguage`) belongs both to `Model.InBinaryDirectConnectionUniformTC0` and to `Model.RandomAccess.InStandardDLogTimeUniformTC0`.*
>
> *Specifically, `InStandardDLogTimeUniformTC0 L` (`StandardTC0.lean`) witnesses an `IndexedCircuit n` family with:*
> * uniform constant circuit depth `DepthAtMost depth` (`depth` independent of input length `n`);
> * polynomial size `gateCount ≤ coefficient * (n + 1) ^ exponent` (`0 < coefficient`);
> * `TotalLinearDirectConnection (localAnswer family)` (a concrete finite-control random-access multitape machine deciding raw query words, rejecting malformed encodings, in linear query-word time) and `IsStandardDLogTimeUniform family (coefficient + 1) (exponent + 1)`.
>
> *All arithmetic (`Arithmetic.RationalOperations.operations`), database, fixed-modulus congruence, and legality/denominator-one validator leaves (`Leaves.TimestampValidatorFamily.validator`) are concretely instantiated inside the theorems.*
> *(Lean 4: `formalization-final/Extensions/UniformTC0/UniformCompletion.lean`, `StandardNormalizedTargets.lean`, `NormalizedTargets.lean`, `Model/RandomAccess/StandardTC0.lean`)*

### 3.2 源码完整性与公理审计（`README.md`, `VALIDATION.md`, `FinalAudit.lean`）

* **字节级源码锁定与构建规模**：
  * `formalization-final` 包含 **597 个与原目录逐字节一致的 Lean 证明/定义文件**（由 `SOURCE-MANIFEST.sha256` 与 `./verify_sources.sh` 校验），加上默认构建目标 `FinalAudit.lean` 共计 **598 个本地模块**。
  * 在无原项目 `.olean` 缓存的纯净环境下执行 `UV_USE_IO_URING=0 LEAN_NUM_THREADS=2 lake build`，退出码 `0`（`Build completed successfully (19450 jobs)`）。
* **全量零 `sorry` 公理审计（`FinalAudit.lean`）**：
  * `FinalAudit.lean` 显式导入全部保留本地模块（覆盖 `EventSequence`、`Logic`、`Proof`、`Extensions` 以及打包的实代数几何库 `TauCeti`），对所有本地声明运行 `Lean.collectAxioms`：
  * 审计通过共计 **21,525 条本地定理/定义/公理声明**（`"Final package axiom audit passed for 21525 local theorem/definition/axiom declarations."`）；
  * 全部 21,525 条声明及 6 条最终定理**仅依赖 Lean 三个标准基础公理** `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`、无自定义 `axiom`（`crv-lean` 中的 `CrvAudit.lean` 同样审计全部 Block 1–5 仅依赖该三项标准公理）。

### 3.3 严格声明的理论边界与范围限定（Scope & Caveats）

为确保论文陈述不超出机械化证明的精确边界，必须明确以下四点限定（直接引自 `formalization-final/README.md` 与 `VALIDATION.md`）：
1. **固定公式与规范化矩形编码**：6 条 $\text{TC}^0$ 定理针对的是**固定公式 `φ`** 与**规范化矩形编码**（合法长度由 `Layout.width σ n k` 刻画；畸形输入由合法性校验电路拒绝）。
2. **NRA/FO 与 LIA 的语义分工**：`normalizedNRA*` 与 `normalizedFO*` 保留**不受限实数存在/全称量词**（实数语义）；`normalizedLIA*` 是独立的**全整数嵌入扩展**（`LIA.EmbeddedFormula`），带有具体固定模长同余叶子与分母为 1 的合法性检验器。
3. **无旧变长原始流编码转换定理**：`formalization-final` 明确声明**不主张**从早期变长原始事件流编码（`NRATotalLanguage` / `LIA.IntegerEncodedLanguage`）到新规范化编码的 $\text{TC}^0$ 转换定理（见 `README.md` 与 `NormalizedTargets.lean` 注释）。
4. **不含可执行公式级 QE 编译器**：`formalization-final` 证明的是每个固定公式对应规范化语言的电路族存在性与 $\text{DLOGTIME}$ 一致性，**不主张**在该包内提供可执行的公式级量词消去编译器（可执行分层编译与运行时数据结构由 `crv-lean` Block 2–5 与 `crv-rust` 承担）。
