# 08：面向共享证人、整数同余与 Dogwood 聚合的在线增量扩展设计

**文档版本**：Draft v1.0（2026-12-09）  
**前置依赖**：`02-parallel-and-online-algorithms.md`、`03-lean-and-verus-verification-roadmap.md`、`04-gpt-6.2-astra-review.md`  
**目的**：针对早期在线引擎仅覆盖命题 `SinceQueue`/`SingleAnchor`、LRA 闭滑窗 `HellyDeque` 与 `WindowBuffer` 的现状，补齐**三类关键在线增量状态机**（现已分别在 `crv-parallel::shared_since`、`crv-parallel::lia_online` 与 `crv-dogwood` `PartitionLeafEngine` 中落地）的数学规范、数据结构、精确复杂度界与形式化证明义务，消除 `Q-CROSS`、`Q-SPLIT` 与 `crv-dogwood` `TemporalAdapter` 在支持片段中的无状态重算开销（不支持的 AST 或溢出路径仍通过回退保证精确性）。

---

## §0 背景与实证动机

当前 `crv-rust` 的在线与离线执行路径呈现明显的“分层增量断层”：
1. **已具备严格在线增量的算子（`crv-parallel/src/online.rs`）**：
   - `SinceQueue`（一般合法区间 $I$ 下均摊 $O(1)$）与 `SingleAnchor`（$0 \in I$ 下严格最坏 $O(1)$）；
   - `HellyDeque`（仅适用于闭滑窗 $[0, W]$ 下的 1D 实数纯合取归约 $\exists z \in \mathbb{R}.\ \forall e \in W.\ \Phi(z, e)$，队列均摊 $O(1)$、有序排除点计数 $O(\log |W|)$）；
   - `WindowBuffer`（基于 `evict` 的前缀裁剪与固定 $O(|W|)$ 内存界，响应 `[M-17]`）。
2. **仍依赖逐事件窗口切片重算（Stateless Re-evaluation）的热点路径**：
   - **共享实数证人 `Since`（`Q-CROSS` / `p3_3e_since_shared_witness`）**：`crv-core/src/compiler.rs` 中的 `eval_plan` 在每个新事件到达时通过 `crv-core/src/trace.rs` 的 `slice_trace` 对窗口重新求值。实测在 `W = 500` 时，`eval_plan` 耗时高达 **`80.56 ms`**（`80,564 us`），反而比全增量编码的 `Z3-Inc-QF`（`0.46 ms` / `461.5 us`）慢两个数量级，并触发 10 ms SLA 红线违例。
   - **整数线性算术 + 同余 `Since`/`Once`（`Q-SPLIT` / Theorem 3）**：`crv-core/src/lia_compiler.rs` 的 `eval_lia_plan` 在 `W = 500` 时每事件耗时 **`1.68 ms`**（`1,679.6 us`），未利用 1D 凸整数区间与同余单调队列，在更大窗口下无法维持亚微秒级尾延迟。
   - **`crv-dogwood` `TemporalAdapter`（`crv-dogwood/src/adapter.rs`）**：现行 `TemporalAdapter::evaluate()` 已在每个分片（`partitioned_traces: BTreeMap<String, Vec<DogwoodEvent>>`）上**优先通过 `active_engines` 中的 `PartitionLeafEngine` 增量状态机**推进支持片段（参见 §3），仅当表达式不属于增量支持 AST 或发生溢出回退时，才经 `eval_checked_bool` / `eval_bool` 回退为全历史重算（早期未接入 `PartitionLeafEngine` 时在 `N = 10,000` 对比中，`crv_single_anchor_on_events` 可达 **`20.5 Meps`**，而全量回退路径存在 $\Theta(|W|)$ 甚至 $\Theta(n)$ 冗余扫描）。

---

## §1 1D 凸区间共享证人 `Since`（`Q-CROSS`）在线增量算法

### 1.1 精确语义与端点全序编码

设 `IndexedTrace` 序列为 $\tau = ((t_0, S_0), \dots, (t_{n-1}, S_{n-1}))$，满足时间戳单调非递减 $t_0 \le t_1 \le \dots \le t_{n-1}$（允许同时刻平局 $t_k = t_j, k > j$）。对于形如
$$\Phi_{\text{cross}}(i) \;\equiv\; \exists x \in \mathbb{R}.\ \big(\alpha(x)\ \mathbf{S}_I\ \beta(x)\big)$$
的公式，在每步 $i$，当前事件分别诱导：
- 锚点凸区间 $B_i = [L_i^\beta, U_i^\beta]$（来自 $\beta_i(x)$ 的 1D 实数区间约束；若 $\beta_i$ 恒假或无解则 $B_i = \emptyset$）；
- 持续性凸区间 $A_i = [\ell_i, u_i]$（来自 $\alpha_i(x)$ 的 1D 实数区间约束；若 $\alpha_i$ 恒假或无解则 $A_i = \emptyset$）。

于是 $\tau, i \models \Phi_{\text{cross}}$ 当且仅当存在锚点下标 $j \in \{0, \dots, i\}$ 满足：
1. **度量区间合法**：$t_i - t_j \in I$（遵循 `Interval::contains`，即 $\mathrm{LowerOk}(I, t_i - t_j) \wedge \mathrm{UpperOk}(I, t_i - t_j)$）；
2. **下标严格保序**：即使发生同时刻平局 $t_k = t_j$（$k > j$），持续性交集仅对**严格后继下标** $k \in (j, i]$ 生效（与 `crv-core` 及 `SinceQueue` 下标语义严格一致）；
3. **非空交集存在**：
   $$W_j(i) \;:=\; B_j \cap \bigcap_{k = j+1}^{i} A_k \;\neq\; \emptyset.$$

#### 端点全序编码（沿用 `crv-core::rqc`）
- **下界** $L \in \{-\infty\} \cup (\mathbb{Q} \times \{\mathrm{false}, \mathrm{true}\})$：`(val, strict)` 表示 $x \ge \mathrm{val}$（`strict = false`）或 $x > \mathrm{val}$（`strict = true`）。全序 $\prec_L$ 定义为：
  $$(v_1, s_1) \prec_L (v_2, s_2) \iff v_1 < v_2 \;\vee\; (v_1 = v_2 \wedge \neg s_1 \wedge s_2),$$
  即更紧的下界在 $\prec_L$ 下**更大**；$\max_L$ 取更紧下界。
- **上界** $U \in \{+\infty\} \cup (\mathbb{Q} \times \{\mathrm{false}, \mathrm{true}\})$：`(val, strict)` 表示 $x \le \mathrm{val}$ 或 $x < \mathrm{val}$。全序 $\prec_U$ 定义为：
  $$(v_1, s_1) \prec_U (v_2, s_2) \iff v_1 < v_2 \;\vee\; (v_1 = v_2 \wedge s_1 \wedge \neg s_2),$$
  即更紧的上界在 $\prec_U$ 下**更小**；$\min_U$ 取更紧上界。
- **非空判定 `nonempty(L, U)`**：若 $L = -\infty$ 或 $U = +\infty$ 直接返回 `true`；否则仅当 $L <_{\text{val}} U$，或 $L = (v, \mathrm{false}) \wedge U = (v, \mathrm{false})$ 时为 `true`（闭单点 $[v, v]$ 非空，任一端严格开则空）。

---

### 1.2 算法 1A：单侧约束 + $0 \in I$（`OneSidedSharedSinceDeque`）

当每步 $\alpha_k(x), \beta_j(x)$ 仅施加**同向下界约束**（例如 `Q-CROSS` 中 $\alpha_k: x \ge a_k$，$\beta_j: x \ge b_j$ 且 $x \le U$ 不受后续单侧扩张或仅含固定上界；下以双下界单侧情形为例，上界对称）且 $0 \in I$（即 $\mathrm{LowerOk}(I, 0) = \mathrm{true}$，只要 $\mathrm{UpperOk}(I, t_i - t_j)$ 成立则 $t_i - t_j \in I$ 必成立）时，存在极大简化：

**引理 1.1（单侧共享证人支配性引理 / Dominance Lemma）**：  
设窗口内存在两个满足 $\mathrm{UpperOk}(I, t_i - t_{j_1})$ 与 $\mathrm{UpperOk}(I, t_i - t_{j_2})$ 的候选锚点 $j_1 < j_2 \le i$，其存活下界分别为
$$L_{j_1}(i) = \max_L\big(L_{j_1}^\beta,\ \max_{k \in (j_1, i]} \ell_k\big), \qquad L_{j_2}(i) = \max_L\big(L_{j_2}^\beta,\ \max_{k \in (j_2, i]} \ell_k\big).$$
若 $L_{j_2}(i) \preceq_L L_{j_1}(i)$（即较新锚点 $j_2$ 的下界**不更紧**、从而可行集更大），则对于所有未来时刻 $i' \ge i$：
1. $j_2$ 永不比 $j_1$ 更早因上界过期（因 $t_{j_1} \le t_{j_2}$ 且 $j_1 < j_2$）；
2. 对任意后续序列 $\{\ell_k\}_{k > i}$，始终有 $L_{j_2}(i') \preceq_L L_{j_1}(i')$（因两者的后继交集均只需再与同一后缀 $\max_{k \in (i, i']} \ell_k$ 取 $\max_L$）。
因此 $j_1$ 被 $j_2$ **永久支配**，可安全淘汰！

#### 4 步状态转移（`OneSidedSharedSinceDeque`）
维护单调队列 `Q: VecDeque<(ExactRat, LowerBound)>`（队首至队尾时间戳单调不降、下界 $L$ 按 $\prec_L$ **严格递增**，即队首可行域最大、下界最松，同时也是最老的未过期项）以及全局持续性上界（若 $\alpha_k$ 对另一侧有紧上界则返回一般算法 1B）：
1. **持续性更新（$k = i$）**：若 $\alpha_i = \emptyset$（`!alpha_guard_i`），`Q.clear()`；否则对队内仍存活项隐式施加 $\ell_i$——由于 $\max_L(L, \ell_i)$ 保序且会将所有 $L \preceq_L \ell_i$ 的锚点统一抬升至 $\ell_i$，这些被抬升的旧锚点具有相同的有效下界 $\ell_i$，根据引理 1.1 **仅保留其中时间戳最新的一个（或直接在队首保留最老？注意：应保留时间戳最新的以延迟过期！）**：弹出所有满足 `L <=_L ell_i` 的队首/队中元素，并把其中时间戳最大者替换为 `(ts_last_dominated, ell_i)`（因队列按 `L` 严格递增，被 `ell_i` 支配的恰好是连续前缀！）。
2. **新锚点入队**：若 $\beta_i \neq \emptyset$，从队尾弹出所有满足 `back.L >=_L L_i^beta` 的被新锚点支配的旧项（注意：若新锚点下界更松 $\preceq_L$ 旧队尾，旧队尾被支配弹出！），再压入 `(t_i, L_i^beta)`。
3. **过期弹出**：`while front.ts` 不满足 `upper_ok(I, t_i - front.ts)` 则 `Q.pop_front()`。
4. **判定**：`!Q.is_empty()`（因单侧下界无穷远无上界限制；若外层还存在全局固定上界 $U_{\text{const}}$ 同时约束所有 $j$——包括 $j = i$——则检验 `nonempty(Q.front().L, U_const)`）。

**复杂度**：在按**总队列操作次数**（显式计入 Step 1 前缀抬升重插 `push_front` 与 Step 2 新锚点 `push_back` 及所有 `pop_front`/`pop_back`）记账时：尽管同一锚点时间戳可能在后续抬升中被重新插入队首，但**每步**至多发生 1 次抬升重插与 1 次新锚点入队（$n$ 步累计入队 $\le 2n$ 次），而每次弹出均消耗队列中已有元素（以势能 $\Phi = |Q| \ge 0$ 计，总弹出 $\le 2n$ 次），因此 $n$ 步总队列操作上界为精确的 **$\le 4n$**（单步均摊 **$O(1)$**，空间 $O(|W|)$；若如 Lean `stepWork` 仅计弹出与新锚点入队或原地覆写队首，则特化计数上界为 $\le 3n$）。此外，`OneSidedSharedSinceDeque` 仅针对单侧约束（如仅下界约束，且每事件不得混入相反方向的单侧约束 `alpha_hi`/`beta_hi`；若存在对侧约束或双侧界限则路由至 §1.3 `TwoSidedSharedSince`，纯上界单侧情形则须在接入前做显式保序反转归一）。

---

### 1.3 算法 1B：一般双侧 1D 凸区间 + 任意合法区间 $I$（`TwoSidedSharedSince`）

在一般双侧情形下（如 `q_cross_since.json` 中 $B_j = [\mathrm{lo}_j, \mathrm{hi}_j]$，$A_k = [a_k, +\infty)$ 或一般 $[a_k, b_k]$，且 $I$ 允许正下界 $0 \notin I$），不能再用单一方向支配淘汰，因为一个锚点可能下界更松而上界更紧（不可比）。

#### 核心结构定理
**定理 1.2（双侧诱导存活充要条件）**：  
定义当前累计持续性后缀交集指针与窗口极值：
- 若某步 $\alpha_k = \emptyset$，则令截断下标 $j_{\text{cut}} := k$（所有 $j < k$ 永久失效）；否则 $j_{\text{cut}}$ 不变。
- 在后缀 $(j, i]$ 上（$j \ge j_{\text{cut}}$），设前驱序列的累计交集为 $[\tilde{L}_k, \tilde{U}_k]$。令每个候选锚点 $j$ 维护其**历史出生快照** `(ts_j, L_j^beta, U_j^beta)`，以及自 $j$ 之后（严格 $k > j$）流入的所有 $\alpha_k$ 对其施加的约束。

然而，若直接对每个活锚点维护实时交集 $[L_j(i), U_j(i)]$，当新的 $\alpha_i = [\ell_i, u_i]$ 到来时，它同时收缩所有活锚点 $j < i$ 的区间：
$$L_j(i) = \max_L(L_j(i-1), \ell_i), \qquad U_j(i) = \min_U(U_j(i-1), u_i).$$
观察如下**永久单调死亡性质**：
1. **$U_j$ 永不增大，$L_j$ 永不减小**：一旦某个锚点 $j$ 的诱导区间 $W_j(i) = [L_j(i), U_j(i)]$ 变为空集，它在所有未来时刻 $i' > i$ 永远为空！
2. **两阶段分离判定**：$W_j(i) = B_j \cap \bigcap_{k=j+1}^i A_k \neq \emptyset$ 当且仅当：
   - **自身内部相容**：$B_j \neq \emptyset$ 且 $\forall k \in (j, i],\ A_k \neq \emptyset$；
   - **锚点上界不被持续下界击穿**：$\forall k \in (j, i],\ \mathrm{nonempty}(\ell_k, U_j^\beta)$；
   - **锚点下界不被持续上界击穿**：$\forall k \in (j, i],\ \mathrm{nonempty}(L_j^\beta, u_k)$；
   - **持续区间自身相容**：记 $\tilde{L}(j, i] = \max_{k \in (j, i]} \ell_k,\ \tilde{U}(j, i] = \min_{k \in (j, i]} u_k$，需 $\mathrm{nonempty}(\tilde{L}(j, i], \tilde{U}(j, i])$！

**引理 1.3（持续区间后缀相容的单调截断指针 $j_{\text{cut}}(i)$）**：  
定义 $\tilde{L}(j, i]$ 与 $\tilde{U}(j, i]$ 为 $(j, i]$ 上持续性区间交集。若对某个 $k_0 \le i$ 发生 $\alpha_{k_0} = \emptyset$ 或与后继某 $\alpha_{k_1}\ (k_1 > k_0)$ 矛盾（使得包含 $k_0$ 在内的后缀区间 $(j, i]$ 对所有 $j < k_0$ 均不可满足），则对所有严格早于 $k_0$ 的锚点 $j < k_0$ 必有 $k_0 \in (j, i]$，从而 $j$ 永久失效；而对于 $j = k_0$ 本身，其持续性后缀为 $(k_0, i]$（**不含 $k_0$**），因此不受 $k_0$ 处 $\alpha_{k_0}$ 为空或向后冲突的影响。
于是，令 $j_{\text{cut}}(i) := \max \{k_0 \mid \alpha_{k_0} = \emptyset \text{ 或 } \alpha_{k_0} \text{ 与后继某 } \alpha_{k_1}\ (k_1 > k_0) \text{ 冲突}\}$（空集取 $0$），则 $j_{\text{cut}}(i)$ **随 $i$ 单调不减**，可通过在后端维护 `alpha_L_deque` 与 `alpha_U_deque` 精确推进，并将所有严格满足 **$j < j_{\text{cut}}(i)$** 的锚点从 `fifo_all` 队首**永久退役**（与 $j = k_0$ 时 $\beta_{k_0}$ 仍可存活的语义严格一致，避免误用 $k_0 + 1$ 导致的差一错杀）！

**定理 1.4（双堆永久淘汰 + 两阶段延迟激活，实现均摊 $O(\log W)$）**：  
在 $j \ge j_{\text{cut}}(i)$ 的锚点中，由于 $(j, i]$ 自身的持续区间交集已保证相容，唯一可能导致 $W_j(i) = \emptyset$ 的原因只剩：
- $U_j^\beta$ 被某个 $\ell_k$（$k > j$）击穿：即 $\neg \mathrm{nonempty}(\ell_k, U_j^\beta)$；
- $L_j^\beta$ 被某个 $u_k$（$k > j$）击穿：即 $\neg \mathrm{nonempty}(L_j^\beta, u_k)$。

为此，我们在数据结构中维护（`LowerBound`/`UpperBound` 通过 `Ord` newtype 包装分别按 $\prec_L$ / $\prec_U$ 排序）：
1. **`pending: VecDeque<AnchorId>`**（尚未跨过下界年龄的锚点，仅当 $0 \notin I$ 时使用，满足 `ts_i - ts_anchor` 尚不满足 `LowerOk(I, ...)`）；
2. **两个按最易击穿端排序的全局堆**（涵盖所有未过期且 $j \ge j_{\text{cut}}(i)$ 的活锚点，无论处于 `pending` 还是 `mature`）：
   - `heap_by_U: BinaryHeap<Reverse<(UpperOrd, AnchorId)>>`（堆顶为 $U_j^\beta$ 最紧/最小的锚点）；
   - `heap_by_L: BinaryHeap<(LowerOrd, AnchorId)>`（堆顶为 $L_j^\beta$ 最紧/最大的锚点）。
3. **过期队列 `fifo_all: VecDeque<AnchorId>`**、全局计数器 **`mature_alive_count: usize`**（仅统计处于 `mature` 状态、未过期、未被淘汰的活锚点数）、`retired_heap_nodes: usize` 及槽位标记 `alive[id]`, `is_mature[id]`。

#### 算法 1B 伪代码（每步 $i$）
```text
Step 1 (持续性相容性与截断推进 — 对齐 `shared_since.rs:3754-3836`):
  if alpha_i == Empty:
      retire_all_anchors()   // 置所有活锚点 alive=false，mature_alive_count = 0，retired_heap_nodes = 0 并重置双堆/空窗 ID
      alpha_L_deque.clear(); alpha_U_deque.clear()
  else:
      // 1a. 用 alpha_i = [ell_i, u_i] 推进持续性冲突截断 j_cut(i) 并维护单调后缀包络
      //     (在 alpha_L_deque / alpha_U_deque 队首淘汰所有与 alpha_i 冲突的旧 alpha 索引 k，
      //      将 j_cut 推进至最大冲突索引；仅当 j_cut < next_step_id 时，先从队尾弹出被新端点支配的尾部项：
      //        while alpha_L_deque.back().bound <=_L ell_i: alpha_L_deque.pop_back()
      //        while u_i <=_U alpha_U_deque.back().bound: alpha_U_deque.pop_back()
      //      随后分别压入 (next_step_id, ell_i) 与 (next_step_id, u_i))
      //     接着在 Step 2 之前执行 FIFO 前缀退役（仅退役严格满足 slot.step_idx < j_cut 的槽位，
      //      绝不误退 j == j_cut 处后缀 (j_cut, i]）：
      //        while let Some(front) = fifo_all.front():
      //            if front.step_idx >= j_cut: break
      //            popped = fifo_all.pop_front(); base_id += 1
      //            if popped.alive:
      //                retired_heap_nodes += 2    // 其 heap_by_U 与 heap_by_L 两枚堆节点均成孤立死节点
      //                if popped.is_mature: mature_alive_count -= 1
      // 1b. 从 heap_by_U 堆顶弹出所有 !nonempty(ell_i, top.U_beta) 的节点 (top.U_beta, id)：
      //     if id >= base_id and (id - base_id) < |fifo_all| and fifo_all[id - base_id].alive:
      //         fifo_all[id - base_id].alive ← false
      //         retired_heap_nodes += 1    // heap_by_U 节点已弹出，显式计入对侧 heap_by_L 中刚产生的 1 个孤立死节点
      //         if fifo_all[id - base_id].is_mature: mature_alive_count -= 1
      //     else:
      //         retired_heap_nodes ← max(0, retired_heap_nodes - 1)  // 已被 1a 前置退役或 Step 4 过期淘汰，消耗 1 个既有死堆节点
      // 1c. 从 heap_by_L 堆顶弹出所有 !nonempty(top.L_beta, u_i) 的节点 (top.L_beta, id)：
      //     if id >= base_id and (id - base_id) < |fifo_all| and fifo_all[id - base_id].alive:
      //         fifo_all[id - base_id].alive ← false
      //         retired_heap_nodes += 1    // heap_by_L 节点已弹出，显式计入对侧 heap_by_U 中刚产生的 1 个孤立死节点
      //         if fifo_all[id - base_id].is_mature: mature_alive_count -= 1
      //     else:
      //         retired_heap_nodes ← max(0, retired_heap_nodes - 1)  // 已被 1a 前置退役或 Step 4 过期淘汰，消耗 1 个既有死堆节点

Step 2 (新锚点注入，必须先 Step 1 再 Step 2，因 (i, i] 不受 alpha_i 约束):
  if beta_i != Empty:
      id = alloc_anchor(ts_i, L_i^beta, U_i^beta)
      alive[id] = true; is_mature[id] = false
      fifo_all.push_back(id); pending.push_back(id)
      heap_by_U.push(Reverse((UpperOrd(U_i^beta), id)))
      heap_by_L.push((LowerOrd(L_i^beta), id))

Step 3 (延迟激活 pending -> mature — 对齐 `shared_since.rs:3861-3877`):
  while let Some(&id) = pending.front():
      if id < base_id:
          pending.pop_front(); continue        // 跳过已被前置退役出槽的老旧 ID，禁止越界读取 ts[id]
      if !lower_ok(I, ts_i - ts[id]): break
      pending.pop_front()
      if alive[id] && !is_mature[id]:
          is_mature[id] = true
          mature_alive_count += 1

Step 4 (上界过期淘汰、死前驱回收与全局空窗重置 — 对齐 `shared_since.rs:3890-3946`):
  while let Some(oldest) = slots.front():     // `slots` 即逻辑步序 FIFO 队列（对应抽象 `fifo_all`）
      if upper_ok(I, ts_i - oldest.ts): break
      popped = slots.pop_front(); base_id += 1
      if popped.alive:
          retired_heap_nodes += 2              // 其 heap_by_U 与 heap_by_L 两枚堆节点均成孤立死节点
          if popped.is_mature: mature_alive_count -= 1
  while let Some(front) = slots.front():
      if front.alive: break
      slots.pop_front(); base_id += 1          // 连续回收队首已被 Step 1 击杀的死槽位，推进基址 `base_id`
  if let Some(oldest) = slots.front():
      j_cut = max(j_cut, oldest.step_idx)      // 将冲突截断水位推进至最早存活槽位步号
      while let Some((k, _)) = alpha_L_deque.front():
          if k > j_cut: break
          alpha_L_deque.pop_front()            // 裁去不会再约束任何活锚点的过期 alpha_L 前缀
      while let Some((k, _)) = alpha_U_deque.front():
          if k > j_cut: break
          alpha_U_deque.pop_front()            // 裁去不会再约束任何活锚点的过期 alpha_U 前缀
      if pending.len() >= 2 * max(slots.len(), 64):
          pending.retain(|id| id >= base_id && slots[id - base_id].alive)   // 周期压缩 pending 中的死 ID

Step 5 (周期性堆压缩、步号重基与空窗全清):
      if retired_heap_nodes >= 2 * max(slots.len(), 64):
          rebuild_heaps()                      // 线性重建双堆并清零 retired_heap_nodes
      if next_step_id + 1 overflows:
          rebase_ids()                         // 致密保序重编号
      next_step_id += 1
  else:                                        // 窗空：无任何存活槽位
      alpha_L_deque.clear(); alpha_U_deque.clear()
      pending.clear(); heap_by_U.clear(); heap_by_L.clear()
      retired_heap_nodes = 0
      reset_zero_ids()                         // 将 base_id / next_step_id / logical_step 重置为零基准
  shrink_buffers()
  return mature_alive_count > 0
```

**同时刻平局、退役防越界检验与复杂度证明**：
- **同时刻平局**：Step 1 严格先于 Step 2；若 $t_i = t_j$（$i > j$），锚点 $j$ 早在 Step 1 被 $\alpha_i$ 检验，而锚点 $i$ 在 Step 2 才注入，绝不会被 $\alpha_i$ 误伤；若 $0 \in I$，Step 3 立刻将 $i$ 移入 `mature`；若 $0 \notin I$，Step 3 因 `lower_ok(I, 0) == false` 将 $i$ 留在 `pending`。
- **3 事件退役反例校验（$I=[0,1]$，时间戳 `0, 2, 3`，持久守卫 $\mathbb{R}, \mathbb{R}, [1, \infty)$）**：事件 0（`ts=0`, `id=0`, `next_step_id=0`）注入并压入双堆与 `fifo_all`（`base_id=0`）；事件 1（`ts=2`）因 $2 - 0 > 1$ 在 Step 4 触发过期弹出（若此前已失效或在 Step 4 `pop_front()`），或事件 2（`ts=3`, $\alpha_2 = [1, \infty)$）在 Step 1a 推进 `j_cut` 并弹出前缀槽位使 `base_id >= 1`（`id=0 < base_id`）；随后 Step 1b 从 `heap_by_U` 弹出与 $\ell_2 = 1$ 冲突的旧堆顶节点 `(top.U_beta, id=0)` 时，先检出 `id < base_id`，直接走 `else` 递减 `retired_heap_nodes ← max(0, retired_heap_nodes - 1)`，绝不越界或错误读取已被弹出退役的 `slot[0]`。
- **精确死节点计数、无冲突退化有界性与均摊 $O(\log |W|)$ 证明**：此处 **$|W|$ 定义为当前未过期窗口（满足 $j \ge j_{\text{cut}}$ 且尚未超出上界窗口长度）内保留事件与全部非退役后缀槽位的总规模**（涵盖 `fifo_all`、`slots` 以及 `alpha_L_deque`/`alpha_U_deque` 中的全部活跃后缀事件/槽位，而不仅仅指活跃 $\beta$-true 锚点数）。每个保留锚点在注入时同时写入 `heap_by_U` 与 `heap_by_L` 各 1 个节点；按上述精确记账（Step 1a/Step 4 弹出活槽 `retired_heap_nodes += 2`，Step 1b/1c 首次杀活计对侧孤立 `+1`，淘汰既死堆节点 `-1`），在步边界与任意压缩周期内，`retired_heap_nodes` **精确等于两堆中已退役但尚未弹出的死节点总数**，从而 Step 5（`retired_heap_nodes >= 2 * max(|slots|, 64)`）严格维持 $|H_L| + |H_U| = 2|A| + \text{retired\_heap\_nodes} \le 2|W| + 2\max(|W|, 64) = O(|W|)$。此外，在无 $\alpha$-冲突且窗口界单调递进的退化情形下（例如无死冲突但最老槽位不断随上界滑出），Step 4 会回收队首死槽、更新 `j_cut = max(j_cut, slots.front().step_idx)` 并弹出所有 `k <= j_cut` 的前端 `alpha_L_deque`/`alpha_U_deque` 项，并在 `slots` 清空时全量 `clear()` 并 `reset_zero_ids()`，从而保证单调无冲突后缀上仍有 **`|alpha_L_deque|, |alpha_U_deque| <= |W|`**（不会累积过期后缀队列）。即便在 **$|W|$ 个端点全部相等**的极端退化情形下，`LowerOrd`（`(val, strict)` 字典序全序，严格下界优先暴露）与 `UpperOrd`（`(val, !strict)` 反序全序，严格上界优先暴露）结合全序键值 `(UpperOrd, id)` / `(LowerOrd, id)` 仍使 `BinaryHeap` 单次 `push`/`pop` 严格保持 $O(\log |W|)$ 且相同边界不会引发虚假多次淘汰：每个锚点在其生命周期内至多贡献 $O(1)$ 次原始 `push`/`pop` 与 $\le 2$ 单位 `retired_heap_nodes` 增长；以势能 $\Phi = \text{retired\_heap\_nodes}$ 记账，每次触发 Step 5 重建两堆所需的 $O(|A| \le |W|)$ 工作（每次 `heap_rebuild` 对存活项就地重建的线性建堆时间为 $O(|W|)$，或在最坏排序意义下 $O(|W| \log |W|)$ 分摊到至少 `2 * max(|slots|, 64) >= 2|A|` 个退役事件上）使每个锚点摊销至多 $O(1)$ 次建堆份额（总计均摊 **$O(\log |W|)$**）。此外，每个保留锚点或 $\alpha$ 后缀项最多入队/出队 `fifo_all`、`pending`、`alpha_{L,U}_deque` 各 1 次（$O(1)$，配合 Step 4 的周期 `pending.retain` 保持 `|pending| <= 2 * max(|slots|, 64)`），最终判定为严格 **$O(1)$**，逻辑活跃空间 $O(|W|)$。在工程实现（`TwoSidedSharedSince`）中，为避免突发高峰（peak occupancy）过后容器底层容量长期滞留并防止 `next_step_id` 随超长流溢出，需对 `slots`、`pending`、`alpha_L_deque`/`alpha_U_deque` 与双堆实施**滞回缩容策略（hysteresis shrinking）**（仅当长度回落至容量阈值以下时按滞回比 `shrink_to` 回收内存，保留均摊复杂度），并在空窗或高水位触发时通过 `rebase_ids` 执行致密保序重编号（`reset_zero_ids` / 收集活跃逻辑步号 `j_cut`、存活 `slots` 与 `alpha_*_deque` 后排序去重 `sort_unstable + dedup` 并对存活项做二分查找秩重映射 `binary_search`）：每次 `rebase_ids` 全量重排的最坏时间复杂度为 **$O(|W| \log |W|)$**，其跨步均摊开销仅在触发高水位阈值显著高于活跃窗口大小（`id_high_water >= Ω(|W| log |W|)` 或至少为窗口规模的大常数倍 $\Omega(|W|)$）时才被摊薄；若人为将 `id_high_water` 设为极低阈值且活跃窗口持续增长，则会退化为每步触发 $O(|W| \log |W|)$ 全量重排。

---

## §2 1D LIA 区间 + 同余约束（`Q-SPLIT` / Theorem 3）在线增量算法（`LiaHellyDeque`）

### 2.1 数学模型与静态 CRT 合并

针对 `Q-SPLIT` 与 `IntFormula` 闭滑窗 $[0, W]$ 下的 1D 整数纯合取查询：
$$\exists k \in \mathbb{Z}.\ \Big(\forall e \in W.\ g_e \;\wedge\; L_e \le k \le U_e \;\wedge\; k \equiv r_e \pmod{m_e} \;\wedge\; k \neq x_e\Big).$$
其中边界与排除点均为 `ExactInt`（`i128` 快路径 + `BigInt` 回退）。注意整数离散化特性：严格不等式 $k > a$ 等价于 $k \ge a + 1$，$k < b$ 等价于 $k \le b - 1$，因此所有整数不等式边界均可无损归一为闭界 $[L_{\max}, U_{\min}]$（`Option<ExactInt>` 表示 $-\infty / +\infty$）。

**同余子系统处理（明确区分静态与动态两档）**：
- **档位 A（静态编译期同余，匹配 `Q-SPLIT`，推荐默认）**：策略同余约束在编译期合并为固定常数 `(m, r)`（$m > 0, 0 \le r < m$；若策略本身静态同余矛盾则直接编译期折叠为 `false`）。运行时无需维护同余滑窗队列，单步仅执行常数次算术/队列操作（操作次数 $O(1)$；当边界/模数退化为任意精度 `ExactInt::Big` 时，单次算术耗时随位长增长）。
- **档位 B（可选动态逐事件同余 `opt_congr`，基于 SWAG 滑窗单体）**：若窗口内不同事件贡献不同的 $(m_e, r_e)$，则不能将冲突永久写入 `false_guards`（否则当旧冲突事件滑出窗口后无法恢复）。为此，引入基于**双栈滑动窗口聚合器（Two-Stack Sliding-Window Aggregator, SWAG）**的 `CongrSwagDeque`，维护结合律 CRT 幺半群：
  $$\mathcal{M}_{\text{CRT}} ::= \mathbf{Any} \mid \mathbf{Mod}(m, r) \mid \mathbf{Inconsistent},$$
  其中二元结合操作 `crt_merge` 在 $r_a \equiv r_b \pmod{\gcd(m_a, m_b)}$ 时合并为 $\mathbf{Mod}(\mathrm{lcm}(m_a, m_b), r')$，否则返回吸收元 $\mathbf{Inconsistent}$。SWAG 通过前端出栈、后端入栈**均摊 $O(1)$ 次 `crt_merge` 调用**（注意：此处 $O(1)$ 仅指 `crt_merge` 调用**次数**的均摊界；单次任意精度 `crt_merge` 需执行扩展 GCD 与 `lcm` 运算，其算术耗时随窗口内 `ExactInt` 模数位长增长，而非固定字长 $O(1)$ 时间）精确维护当前未过期窗口的聚合结果：当窗口聚合为 $\mathbf{Inconsistent}$ 时本步直接判 `false`；一旦旧冲突事件出窗，当前窗口的 CRT 状态自动恢复为一致的 $(m, r)$！

### 2.2 非负欧几里得余数公式与 Rust `%` 陷阱警示

给定当前窗口极值下界 $L_{\max} \in \mathbb{Z}$ 与上界 $U_{\min} \in \mathbb{Z}$（若任意一侧无界，在同余模 $m > 0$ 下存在无穷多解，结合有限排除点 $|E_{\text{active}}|$ 必可满足，直接返回 `true`），且 $L_{\max} \le U_{\min}$：

**定理 2.1（精确整数同余最小合法见证点）**：  
在闭整数区间 $[L_{\max}, U_{\min}]$ 内，满足 $k \equiv r \pmod m$（$m > 0$）的**最小整数解**为：
$$k^* \;=\; L_{\max} + \big((r - L_{\max}) \bmod_{\text{euclid}} m\big),$$
其中欧几里得非负余数定义为：
$$a \bmod_{\text{euclid}} m \;:=\; ((a \bmod m) + m) \bmod m \;\in\; \{0, 1, \dots, m - 1\}.$$

> **工程安全警示（Rust `%` 截断陷阱）**：  
> Rust 原生运算符 `%` 对负被除数采用**向零截断（Truncated Remainder）**，例如 `(-1) % 2 == -1` 而非 `+1`！若直接使用 `(r - L_max) % m`，当 $r - L_{\max} < 0$ 时会算出 $k^* < L_{\max}$ 导致严重越界误判！  
> 实现中**必须**使用 `ExactInt::div_rem_euclid_pos(&m)`（与 Lean 4 `Int.emod` 语义 1-to-1 对齐）或 `rem_euclid` 计算非负余数。

由此，区间 $[L_{\max}, U_{\min}]$ 内满足 $k \equiv r \pmod m$ 的**全部合法整数解总数 $C$** 为：
$$C \;=\; \begin{cases} 0, & k^* > U_{\min}, \\ 1 + \left\lfloor \dfrac{U_{\min} - k^*}{m} \right\rfloor, & k^* \le U_{\min}. \end{cases}$$
注意此处 $U_{\min} - k^* \ge 0$ 且 $m > 0$，整数除法自动精确无负号歧义！

### 2.3 带排除点的高效判定（`LiaHellyDeque`）

`LiaHellyDeque` 沿用 `HellyDeque` 的 4 分量严格解耦结构：
1. `false_guards: VecDeque<ExactRat>`（处理 $0 \bowtie B$ 失败或同余矛盾）；
2. `deque_l: VecDeque<(ExactRat, ExactInt)>`（单调递减，队首为 $L_{\max}$）；
3. `deque_u: VecDeque<(ExactRat, ExactInt)>`（单调递增，队首为 $U_{\min}$）；
4. `excl_queue: VecDeque<(ExactRat, ExactInt)>` 与 `excl_counts: BTreeMap<ExactInt, usize>`（维护去重后的活跃排除点集合 $E_{\text{active}}$）。

**定理 2.2（排除点计数剪枝判定）**：  
设当前满足 `false_guards.is_empty()` 且 $L_{\max} \le U_{\min}$，最小同余解为 $k^* \le U_{\min}$，总同余候选数为 $C \ge 1$：
- **快速剪枝路径（$O(1)$）**：若 $C > |E_{\text{active}}|$（即 `C > excl_counts.len()`），由鸽巢原理至少存在 1 个同余解未被排除，**直接返回 `true`**，无需扫描 `excl_counts`！
- **精确检查路径（仅当 $C \le |E_{\text{active}}| \le |W|$ 时触发）**：严格对齐 [`lia_online.rs:1528-1534`](file:///home/heyang-li/research/Rv/crv-rust/crates/crv-parallel/src/lia_online.rs#L1528-L1534)，执行 `for t in 0..C` 枚举同余候选 `cand = k_star + t * m` 并调用 `!excl_counts.contains_key(&cand)` 进行候选成员探测，一旦命中首个未排除点立即短路返回 `true`（若全部 $C$ 个候选均命中 `excl_counts` 则返回 `false`）。由于此前已跳过 $C > |E_{\text{active}}|$ 分支，故最多执行 $C \le |E_{\text{active}}| \le |W|$ 次查找，单步最坏开销为 $O(C \log |E_{\text{active}}|) \le O(|W| \log |W|)$。

**复杂度（按操作因子精确拆分，不做虚假 $O(1)$ 声称）**：
- **无排除点或命中鸽巢剪枝（$C > |E_{\text{active}}|$ / 任意侧无界 / 队列为空）**：队列出入与 `CongrSwagDeque` 维护每步仅执行均摊 **$O(1)$ 次队列/CRT 合并操作**（若使用 `BTreeMap` 维护非空 `excl_counts` 则入/出队映射更新为 $O(\log |E_{\text{active}}|) \le O(\log |W|)$），判定本身仅需常数次边界与鸽巢算术比较（固定宽度 `i128` 下为 $O(1)$，任意精度 `BigInt` 下算术时间随模数与界限位长增长），逻辑空间 $O(|W|)$；
- **带点排除且落入精确探测区间（$1 \le C \le |E_{\text{active}}| \le |W|$）**：当连续每个窗口均恰好满足 $C \approx |E_{\text{active}}| = N$ 且全部 $N$ 个候选均被排除时（例如 $m=1$、$[0, N-1]$、窗宽 $N-1$ 并循环排除 $0, \dots, N-1$），**每步均必须执行 $C$ 次 `BTreeMap` 成员探测，探测操作可达 $O(C \log |W|) = O(|W| \log |W|)$ 且可长期持续（不存在均摊 $O(\log |W|)$ 界）**；仅当活跃排除点远少于候选点或早命中未排除见证时才触发短路提前返回。

---

## §3 `crv-dogwood` `TemporalAdapter` 增量路由与聚合状态机

为消除 `TemporalAdapter`（`crv-dogwood/src/adapter.rs`）在每事件到达时对 `partitioned_traces` 全量历史切片调用 `eval_bool` / `eval_rows` 的 $\Theta(|W|)$ 重算，设计按 `PartitionTuple`（如 `callerPrincipal` 或 `sessionId`）分片路由的增量状态机：

### 3.1 Per-Partition 时序算子路由
对每个独立分区键 $p \in \mathcal{P}$，`try_observe(ev)` 校验单调性后仅更新分区 $p$ 的局部增量节点：
- `Previous(I, phi)` $\to$ `PrevSlot { prev_ts: Option<i128>, prev_val: bool }`（严格最坏 $O(1)$）；
- `Formerly(I, phi)` / `Since(I, alpha, beta)` with $0 \in I$ $\to$ `SingleAnchor`（严格最坏 $O(1)$）；
- `Formerly(I, phi)` / `Since(I, alpha, beta)` with $0 \notin I$ $\to$ `SinceQueue`（均摊 $O(1)$）。

### 3.2 窗口 `sum` 增量状态机与饱和截断防污染不变量（呼应 `[M-8]`）

在 `p1_2_unpinned_spending_cap.json` 等含窗口求和 `Sum(W, attr)` 并带饱和截断（Clamp to `[i64::MIN, i64::MAX]`）的策略中，存在致命增量陷阱：

> **核心不变量（严禁内部状态饱和截断，对齐 `crv-dogwood/src/value.rs` & `eval.rs`）**：  
> 滑动窗口队列 `sum_window: VecDeque<(i128, ExactInt)>`（其中 `DogwoodValue::Int` 为 `i64`，`sum_column_i128` 累加至 `i128` 后通过 `clamp_i128_to_i64` 截断到 `[i64::MIN, i64::MAX]`）与累加器 **`running_sum: ExactInt`（`BigInt` / 防溢出精确整数）绝不能在内部累加状态上做饱和截断**！  
> **反例**：假设饱和上限为 $M = \text{i64::MAX}$，先后到达事件 $e_1 = M - 5$、$e_2 = +100$。若错误地在内部累加器截断为 `running_sum = clamp(e_1 + e_2, M) = M`，则当 $e_1 = M - 5$ 滑出窗口时，减去 $e_1$ 会得到错误结果 `M - (M - 5) = 5`（真实值应为 `100`）！  
> **正确做法**：维护精确无截断的 `running_sum: ExactInt`（正常 `i128` 快路径，溢出时无缝升级 `ExactInt::Big`），仅在**查询输出点**执行单次饱和截断 `clamp_exact_to_i64(&running_sum)`（输出至 `[i64::MIN, i64::MAX]`）！

### 3.3 窗口投影去重 `count`（`DedupCountWindow`）
针对 `(amount)` vs `(amount, tp)` 投影去重计数（`p1_2_dedup_and_i128_sum.jsonl`）：
- 维护按时间戳单调的 `fifo: VecDeque<(i128, ProjKey)>` 与有序引用计数映射 `counts: BTreeMap<ProjKey, usize>`；
- 新事件入队：若 `counts[key]` 从 `0` 变为 `1`，`distinct_count += 1`；
- 过期事件出队：若 `counts[key]` 减为 `0`，从 `BTreeMap` 移除且 `distinct_count -= 1`；
- 查询输出：严格 **$O(1)$** 返回 `distinct_count`；每步更新均摊 **$O(\log |W|)$**，空间 $O(|W|)$。

---

## §4 理论边界、静态碎片分类器与平滑退化策略

并非所有两栖 MFOLTL / LIA 公式都能降维为 $O(1)$ 或 $O(\log W)$ 的在线增量队列。为保证系统完备性与零误用，明确如下理论边界：

### 4.1 无法保持常数状态空间在线增量化的理论下界
1. **非凸可行见证集与有界域布尔判定 $\Omega(|W|)$ 状态空间下界**：
   - **可行见证集表示下界（无界域 $\mathbb{R}$）**：例如在无界实数域 $\mathbb{R}$ 上考虑 $\exists x.\ \forall e_k \in W.\ (|x - c_k| \ge 1)$（每事件排除一个开区间 $(c_k - 1, c_k + 1)$）。尽管可行域在滑窗后可分裂为 $\Theta(|W|)$ 个互不相交的连通分量、无法用常数个全局极值或单个连通区间表示完整见证集合，但其在无界域上的**布尔真值**仍可在 $O(1)$ 内（取证人 $x = 1 + \max_{k \in W} c_k$）恒返回 `true`。
   - **有界域布尔空集判定下界（在线状态空间 / 等价类下界）**：将上述存在量词限制至有界区间，例如在单位步长序列 $t = 0, 1, 2, \dots$ 与窗口容量满足 $w \ge 2(B + 1)$（具体取 $w = 2(B + 1)$，于是活动窗口事件数为 $|W| = w + 1 = 2B + 3$，从而 $B = \lfloor w/2 \rfloor - 1 = (|W| - 3)/2 = \Theta(|W|) \ge 1$）下考虑 $\exists x.\ (0 \le x \le B \land \forall e_k \in W.\ |x - c_k| \ge 1)$ 并取整中心 $c_k \in \{0, 1, \dots, B\}$。该布尔公式在任意活动窗 $W$ 为假**当且仅当**当前滑窗覆盖了全部 $\{0, 1, \dots, B\}$（若任一整数点 $m^* \in \{0, \dots, B\}$ 缺失，令 $x = m^*$ 即得 $|m^* - c_k| \ge 1$ 成立；反之若 $\{0, \dots, B\}$ 全覆盖，则 $\bigcup_{m=0}^B (m-1, m+1) \supseteq [0, B]$ 使任何 $x \in [0, B]$ 均被排除）。为构造至少 $2^B$ 个互不可区分的流前缀等价类，对任意两不同子集 $S \neq S' \subseteq \{1, \dots, B\}$ 取对称差分离点 $k^\star \in S \triangle S'$（不妨设 $k^\star \in S' \setminus S$），并构造如下三段式长度为 $3B + 3$ 的流：
     1. **第一段（中性填充，时刻 $t = 0, \dots, B + 2$，共 $B + 3$ 步）**：每步输入中性中心 $c_t = 0$；
     2. **第二段（子集编码，时刻 $t = B + 3, \dots, 2B + 2$，共 $B$ 步）**：对 $T \in \{S, S'\}$ 逐位编码——对 $m = 1, \dots, B$，若 $m \in T$ 则输入 $c_{B+2+m} = m$，否则输入 $c_{B+2+m} = 0$；
     3. **第三段（探测后缀，时刻 $t = 2B + 3, \dots, 3B + 2$，共 $B$ 步）**：输入覆盖 $\{1, \dots, B\} \setminus \{k^\star\}$ 全部 $B - 1$ 个点外加一个 $0$ 的共享后缀。
     在末尾时刻 $t_{\text{end}} = 3B + 2$，闭窗口 $[0, w] = [0, 2B + 2]$ 的活动事件下标区间恰为 $[t_{\text{end}} - w, t_{\text{end}}] = [B, 3B + 2]$（因 $B < B + 3$，该窗口恰好包含第 1 段尾部中性元素 $0$、**完整保留**第 2 段的 $T$ 编码段以及第 3 段探测后缀）。于是窗口 $[B, 3B + 2]$ 覆盖中心集为 $\{0\} \cup T \cup (\{1, \dots, B\} \setminus \{k^\star\})$：当 $T = S'$ 时覆盖全部 $\{0, \dots, B\}$ 而判定为 **`false`**；当 $T = S$ 时恰缺失 $k^\star$ 而以 $x = k^\star$ 见证判定为 **`true`**。因此任何合法在线监控器在处理前 $2B + 3$ 步后至少需区分 $2^B$ 种等价类状态，从而具有严格 **$\Omega(B) = \Omega(|W|)$ bit 在线状态空间下界**（直接排除了任何常数大小 Helly 极值摘要）。在算法上界方面，仅维护计数数组 `cnt[0..=B]` 与缺失计数器 `missing` 本身并不足以在窗口滑动时获知刚刚出窗的历史中心（例如在 $B = 1,\ w = 4,\ |W| = 5$ 下，前缀 `1, 0, 0, 0, 0` 与 `0, 0, 0, 0, 1` 的计数向量同为 `cnt = [4, 1]`、`missing = 0`，但下一步 $t = 5$ 分别淘汰 `1` 与 `0` 并导致后续判定分岔）；为此，字 RAM（word-RAM）模型下只需**额外维护一个存放最近 $w + 1$ 个输入中心（或紧邻出窗元素）的环形缓冲区**以在 $O(1)$ 时间内识别每次被淘汰的中心，配合 `cnt[0..=B]` 与 `missing`，即可实现每次更新与查询**最坏 $O(1)$ 次 word-RAM 操作**——代价是 **$O(w) = O(|W|)$ 个字（$\Theta(w \log w)$ bit）**的在线状态空间，与前述 $\Omega(B) = \Omega(|W|)$ bit 信息论下界及“不存在通用常数空间摘要”的结论严格吻合。
2. **多变量深度量词交替（$\exists x.\ \forall y \in \mathrm{adom}.\ \exists z \dots$）**：当内层量词与外层共享变量在时间算子内部发生非线性或非可分耦合时，不满足单变量凸区间或单调支配性。
3. **非单调两栖未来算子（`Eventually` / `Until` / `Next`）**：在在线流式前沿（Online Streaming Prefix）下，未来事件尚未到达，只能延迟输出（Horizon Buffering）或退化为带延迟缓存的局部批处理求值。

### 4.2 静态碎片分类器（`OnlineFragmentClassifier`）、生产在线路由器（`online_router`）与回退边界
在策略编译/计划准备期，生产编译器先由 `OnlineFragmentClassifier`（`classify_lra_online` / `classify_lia_online` / `compile_incremental_plan`）执行静态结构分类，并由 **`crv-parallel::online_router`**（`compile_online_lra` -> `CompiledOnlineLraMonitor`、`compile_online_lia` -> `CompiledOnlineLiaMonitor`）与 `crv-dogwood` `TemporalAdapter` 真实接线落地至对应增量状态机或滑窗回退引擎：

- **LRA 共享证人 / Helly 凸性准入与动态释放回退**：仅当单事件诱导约束构成单一 1D 凸区间（或经 `LraHellyMonitorSpec` 最多含单个排除点）时维持快路径。对于一般多行 `ExAdom`（如 $\exists y \in \mathrm{adom}.\ \mathrm{Auth}(y_{\text{lo}}, y_{\text{hi}}) \land y_{\text{lo}} \le x \le y_{\text{hi}}$ 在多元组下分裂为不交多区间），静态分类保守进入 `DynamicSharedSince`（或 `GeneralFallback`），且在线路由器在运行时通过 `eval_convex_at_event` / `LraHellyMonitorSpec::eval_event` 逐事件检查凸性与排除点数；一旦检测到非凸分裂、`LraHellyWindow` 同事件出现 $\ge 2$ 个排除点、超界算子或步号受限，即**立刻丢弃（`Drop`）原队列状态**并无缝切换至同步维护的滑窗 `CTRAPlan`（`LraFallbackWindow`）。此外，`OneSidedLower`/`OneSidedUpper` 仅接收同向单侧约束（出现对侧界亦触发释放回退）。
- **LIA 同余准入与动态回退边界**：`LiaHellyWindow`（`LiaHellyDeque`）的同余子系统仅接受**肯定单个同余（single positive residue）**约束 $A z + B \equiv r \pmod m$（$m > 0$，经标准化归约为 $z \equiv r' \pmod{m'}$ 或 `Inconsistent`）；**任何否定同余（如 $k \not\equiv 0 \pmod 3$）在静态分类期直接回退至 `GeneralFallback`（`LiaCTRAPlan`）**。在运行时通过 `LiaHellyMonitorSpec` 驱动 `LiaHellyDeque` 时，若同一事件出现 $\ge 2$ 个排除点或严格整数界（`lo_strict || hi_strict` 未消除），同样立刻 **`Drop` 原 `LiaHellyDeque` 并切换同步 `LiaCTRAPlan`（`LiaFallbackWindow`）**。
- **未来视野算子、`past_horizon() -> Option<ExactRat>` 与 `step_delayed` / `flush_delayed` 无丢帧窗口释放**：路由器通过 `past_horizon() -> Option<ExactRat>` 如实暴露回望视野——当公式含 `Once_[0, ∞)` 等无界过去算子时返回 `None`（绝不伪代为 `0`），仅当回望上界有限时返回 `Some(h)`。同时，`LraFallbackWindow` 与 `LiaFallbackWindow` 在构造期会深入检查已编译可执行算子树（`query_has_future_ops` / `lia_query_has_future_ops`）是否存在语法未来算子（包括 `future_horizon == 0` 的零宽算子如 `Next_[0,0]`）；一旦含未来算子即强制将 `requires_delayed()` 置真并路由至同步滑窗 `LraFallbackWindow` / `LiaFallbackWindow`，要求调用方通过 **`step_delayed` 与 `flush_delayed`** 结算：仅对满足 $t_{\text{anchor}} + \mathrm{future\_horizon} < t_{\text{now}}$ 的已决锚点发射有序 `(global_idx, verdict)`（流末尾由 `flush_delayed` 结算剩余锚点），同时按 **`oldest_pending_ts - past_horizon`**（`pending_anchors` 为空时按 `now_ts - past_horizon`）持续裁剪前缀事件缓冲区并做滞回缩容，消除未定前缀导致的历史泄漏与尾部漏判。

| 静态 / 运行时路由类别 | 语法与语义准入 / 动态触发特征 | 真实接线路由目标 | 均摊/最坏单步复杂度与内存策略 |
|---|---|---|---|
| `PropSinceZeroIn` | `PastOnly`，无自由实/整量词耦合，$0 \in I$ | **`SingleAnchor`**（`PropLraNode`/`PropLiaNode` 内嵌） | 严格最坏 **$O(1)$** |
| `PropSinceGeneral` | `PastOnly`，无自由量词耦合，$0 \notin I$ | **`SinceQueue`**（`PropLraNode`/`PropLiaNode` 内嵌） | 均摊 **$O(1)$** |
| `LraHellyWindow` | `ExR(Neg(Once([0,W], ...)))` + `LraHellyMonitorSpec`（单凸区间 + 至多 1 个同事件排除点） | **`HellyDeque`**（同事件 $\ge 2$ 排除点则 `Drop` 队列退回 `LraFallbackWindow` `CTRAPlan`） | 均摊 $O(\log \|W\|)$（无排除点 $O(1)$） |
| `OneSidedSharedSince`（`OneSidedLower` / `OneSidedUpper`） | `ExR(Since(I, alpha, beta))`，严格单侧单调 + $0 \in I$ + 无对侧界 | **`OneSidedSharedSinceDeque`** / **`OneSidedUpperSharedSinceDeque`**（动态非凸或对侧界触发 `Drop` 退回 `CTRAPlan`） | 均摊 **$O(1)$**（总操作 $\le 4n$，Verus 原生验证） |
| `TwoSidedShared` / `DynamicSharedSince` | `ExR(Since(I, alpha, beta))`，双侧 1D 凸区间或 `SharedSinceTemplate` 动态凸性监控 | **`TwoSidedSharedSince`**（非凸分裂或步号/约束超界时 `Drop` 队列退回 `CTRAPlan`） | 均摊 **$O(\log \|W\|)$**（含滞回缩容与致密 `rebase_ids`） |
| `LiaHellyWindow` | `ExZ` 闭滑窗 1D 整数区间 + **肯定单个同余** + `LiaHellyMonitorSpec`（否定同余静态回退） | **`LiaHellyDeque`**（多排除点或严格整数界动态 `Drop` 队列退回 `LiaFallbackWindow` `LiaCTRAPlan`） | 无排除点或 $C > \|E\|$ 鸽巢剪枝时均摊 $O(1)$ 次队列/CRT 操作（算术耗时随位长）；$1 \le C \le \|E\|$ 触发排除探测时最坏可达 **$O(\|W\| \log \|W\|)$** |
| `DogwoodSafePartitioned` | Safe-Range 片段 + `Sum` / `DedupCount` / `DedupSum` 聚合 | **`PartitionedDogwoodIncremental`**（`PartitionLeafEngine`） | $O(1)$–$O(\log \|W\|)$（精确大整数不截断，溢出无缝回退） |
| `GeneralFallback`（含未来视野） | 含未来算子 `Next`/`Eventually`/`Until`、多变量交替、否定同余或不可折叠非凸析取 | **`LraFallbackWindow`（`CTRAPlan`） / `LiaFallbackWindow`（`LiaCTRAPlan`）** + `step_delayed` / `flush_delayed` | 按 **`oldest_pending_ts - past_horizon`** 裁剪前缀与滞回缩容，无丢帧发射已决锚点 |

---

## §5 工程落地接口草案、差分验证矩阵与形式化证明义务

### 5.1 Rust 接口草案（遵守 `[M-16]` 单体规则与 `#![forbid(unsafe_code)]`）

所有新数据结构均置于 `crv-parallel`（或 `crv-dogwood` 聚合模块）的 `verus! { ... }` 块外围统一封装，严格遵守：
- **`#![forbid(unsafe_code)]`**：零 `unsafe` 块；
- **`[M-16]` 单体规则**：绝不在 `#[cfg(verus_keep_ghost)]` 后分叉 `exec` 逻辑，`cargo test` 与 `cargo verus verify` 执行完全同一份代码。

```rust
/// 统一在线增量监视器 Trait（单步推进，无状态泄漏）
pub trait OnlineStepMonitor<In> {
    fn step(&mut self, input: &In) -> bool;
    fn active_len(&self) -> usize;
}

/// §1.2 / §1.3 共享证人 Since 输入
pub struct SharedSinceInput {
    pub ts: ExactRat,
    pub alpha_guard: bool,
    pub alpha_lo: Option<LowerBound>,
    pub alpha_hi: Option<UpperBound>,
    pub beta_guard: bool,
    pub beta_lo: Option<LowerBound>,
    pub beta_hi: Option<UpperBound>,
}

pub struct OneSidedSharedSinceDeque { /* ... */ }
pub struct TwoSidedSharedSince { /* ... */ }

/// §2 整数区间 + 排除点输入（静态同余 (m, r) 在 LiaHellyDeque::new(window, m, r) 指定；
/// 动态多同余扩展模式可附加 opt_congr 由 CongrSwagDeque 处理）
pub struct LiaHellyContribution {
    pub ts: ExactRat,
    pub guard_ok: bool,
    pub opt_lower: Option<ExactInt>,
    pub opt_upper: Option<ExactInt>,
    pub opt_congr: Option<(usize, ExactInt)>, // 仅动态 SWAG 模式使用 (modulus > 0, remainder)
    pub opt_excl: Option<ExactInt>,
}

pub struct LiaHellyDeque { /* ... */ }
```

### 5.2 三方差分验证矩阵（`OnlineMonitor` vs `eval_plan`/`eval_lia_plan` vs `Z3`）

在正式合入 `crv-parallel` / `crv-dogwood` 前，必须通过以下全覆盖随机与对抗边界对拍测试（要求 `0` 分歧）：

| 测试维度 | 必测对抗边界用例 | 对拍基准 |
|---|---|---|
| **同时刻平局** | `ts = [0, 0, 1, 1, 1, 2, 2]`（`alpha_i` 不应约束同秒锚点 `beta_i`） | `eval_plan` + `Z3` |
| **开闭区间与 $0 \notin I$** | $I = (0, 2)$、$I = (1, 3]$、$I = [0, 0]$；验证 `pending -> mature` 延迟激活与 `right_open` 边界弹出 | `eval_plan` + `SinceQueue` |
| **严格端点与闭单点** | $x \ge 5 \wedge x < 5$（空）、$x \ge 5 \wedge x \le 5$（单点非空）、$x = 5$ 被排除 | `HellyDeque` + `Z3` |
| **负数同余与动态 SWAG** | $L_{\max} = -7, U_{\min} = -3, r = 1, m = 2$（验证欧几里得余数而非 Rust `%`）；$\pmod 2$ 与 $\pmod 4$ 冲突事件滑出后恢复 | `eval_lia_plan` + `Z3 LIA` |
| **大数 `sum` 滑出（`[M-8]`）** | `e0 = i64::MAX - 5`, `e1 = 100` 触发 `[i64::MIN, i64::MAX]` 输出饱和，随后 `e0` 滑出窗口检查是否恢复为 `100` | `crv-dogwood::eval_bool` |
| **大窗口与周期清理** | 随机 50,000 事件长流（`Q-FX`, `Q-SPLIT`, `Q-CROSS`, `Q-CALIB`）对比增量与切片输出 | `eval_plan` / `eval_lia_plan` |

### 5.3 Lean 4 与 Verus 形式化证明义务清单

1. **Lean 4（`formalization/crv-lean/` 扩展方向）**：
   - **定理 `one_sided_shared_since_sound`**：证明 `OneSidedSharedSinceDeque` 的历史不变式等价于 `Since` 规范语义（`CrvBlock4` 模式），重点机械化引理 1.1（后缀叠加单调保序与被支配前缀合并）。
   - **定理 `two_sided_shared_since_sound`**：证明截断指针 $j_{\text{cut}}(i)$ 与双堆淘汰（定理 1.2–1.4）满足：任一存活于 `mature` 的锚点必满足 $\mathrm{nonempty}(B_j \cap \bigcap_{k=j+1}^i A_k)$，且任意满足语义的锚点必在 `mature` 且未标记 `alive = false`。
   - **定理 `lia_helly_euclid_min_witness`（`CrvBlock5` 扩展）**：基于 Lean `Int.ediv` / `Int.emod` 证明 $k^* = L_{\max} + (r - L_{\max}) \bmod m$ 确为 $[L_{\max}, +\infty)$ 内最小同余解，从而 $k^* \le U_{\min}$ 当且仅当存在同余整数解（以及鸽巢剪枝 $C > |E_{\text{active}}|$ 的完备性）。
2. **Verus（`crv-parallel` 增量模块）**：
   - 每个 `step(&mut self, ...)` 方法携带完整 `requires self.inv_spec(old_hist)` 与 `ensures self.inv_spec(old_hist.push(ev)) && ans == spec_eval(old_hist.push(ev))`；
   - 索引与队列长度显式证明无整数溢出与无越界访问（延续 `CrvBlock4` 与 `[m-1]` 规范）。
