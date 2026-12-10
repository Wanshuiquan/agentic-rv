# 02：可并行化与在线增量算法设计

**文档版本**：Draft v1.1（2026-12-04，已吸收 `gpt-6.2-astra` 评审意见 `[m-1]`, `[M-5]`–`[M-7]`, `[M-13]`–`[M-15]`）  
**目的**：消除静态 `TC⁰` 展开中的平方级时序检查与高次候选爆炸，设计兼顾**离线批处理低工作量/对数并行深度**与**在线流式增量更新**的具体可执行算法，并给出严谨无隐藏因子的复杂度上界。

---

## 1. 离线时间轴并行算法：双单调扫描归约（Dual Monotone Scan）

### 1.1 消除 $O(n^2)$ 与 RMQ：面向 `Until` 与 `Since` 的纯扫描归约
在基于 `IndexedTrace` $\tau = ((t_0, S_0), \dots, (t_{n-1}, S_{n-1}))$（$t_0 \le \dots \le t_{n-1}$）且已获得子公式真值数组 $\theta, \eta \in \{\mathrm{true}, \mathrm{false}\}^n$ 上，对每个下标 $i \in \{0, \dots, n-1\}$ 计算 $\theta\,\mathbf{U}_I\,\eta$ 与 $\theta\,\mathbf{S}_I\,\eta$（其中 $I$ 满足 `Interval.WellFormed`）。

#### A. 未来算子 `Until`（$\theta\,\mathbf{U}_I\,\eta$）
定义在 $[i, n-1]$ 上满足 $t_j - t_i \in I$ 的连续窗口下标界（将哨兵并入集合内部）：
$$L_i := \min\big(\{j \in [i, n-1] \mid \mathrm{LowerOk}(I, t_j - t_i)\} \cup \{n\}\big),$$
$$R_i := \max\big(\{j \in [i, n-1] \mid \mathrm{UpperOk}(I, t_j - t_i)\} \cup \{-1\}\big).$$
定义两个后缀扫描数组（$\min$ 结合律）：
$$\mathrm{nextFalse}_\theta[i] := \min\big(\{k \in [i, n-1] \mid \neg \theta[k]\} \cup \{n\}\big), \qquad \mathrm{nextTrue}_\eta[i] := \min\big(\{j \in [i, n-1] \mid \eta[j]\} \cup \{n\}\big).$$

**定理 1.1（`Until` 双后缀扫描等价定理，已通过全穷举交叉验证）**：对所有 $i \in \{0, \dots, n-1\}$，
$$\tau, i \models \theta\,\mathbf{U}_I\,\eta \iff L_i \le R_i \;\wedge\; \mathrm{nextTrue}_\eta[L_i] \le \min\big(R_i,\ \mathrm{nextFalse}_\theta[i]\big).$$
**安全下标守卫（修复 `[m-1]`）**：仅当 `L_i <= R_i` 成立时才读取 `nextTrue_eta[L_i]`（此时必有 $i \le L_i \le R_i \le n-1$，绝不越界访问哨兵 $n$ 或 $-1$！形式化规范可用 `Option (Fin n)` 替代整数哨兵）。

#### B. 过去算子 `Since`（$\theta\,\mathbf{S}_I\,\eta$）
定义在 $[0, i]$ 上满足 $t_i - t_j \in I$ 的连续窗口下标界：
$$L_i := \min\big(\{j \in [0, i] \mid \mathrm{UpperOk}(I, t_i - t_j)\} \cup \{n\}\big),$$
$$R_i := \max\big(\{j \in [0, i] \mid \mathrm{LowerOk}(I, t_i - t_j)\} \cup \{-1\}\big).$$
定义两个前缀扫描数组（$\max$ 结合律）：
$$\mathrm{prevFalse}_\theta[i] := \max\big(\{k \in [0, i] \mid \neg \theta[k]\} \cup \{-1\}\big), \qquad \mathrm{prevTrue}_\eta[i] := \max\big(\{j \in [0, i] \mid \eta[j]\} \cup \{-1\}\big).$$

**定理 1.2（`Since` 双前缀扫描等价定理，已通过全穷举交叉验证）**：对所有 $i \in \{0, \dots, n-1\}$，
$$\tau, i \models \theta\,\mathbf{S}_I\,\eta \iff L_i \le R_i \;\wedge\; \mathrm{prevTrue}_\eta[R_i] \ge \max\big(L_i,\ \mathrm{prevFalse}_\theta[i]\big).$$
**安全下标守卫（修复 `[m-1]`）**：仅当 `L_i <= R_i` 成立时才读取 `prevTrue_eta[R_i]`（此时必有 $0 \le L_i \le R_i \le i$，绝不访问 $-1$！如在 `ts=[5,5], I=(0,1]` 时，$L_1 = 0, R_1 = -1$，前置判 `L_1 <= R_1` 直接短路返回 `false`，绝不读取 `prevTrue_eta[-1]`）。

#### C. 并行窗口界 $[L_i, R_i]$ 算法精确分档（修复 `[M-13]`）
给定已计算的 $L_i, R_i$，两趟 Blelloch 并行扫描需要严格 $O(n)$ 工作量与 $O(\log n)$ 并行深度。至于求窗口界 $[L_i, R_i]$ 本身，区分三种独立算法（绝不混淆工作量与深度）：
1. **算法 C1（独立并行二分查找——GPU / 零通信首选）**：对每个 $i$ 独立在有序数组 `ts[0..n)` 上用二分查找定位上下界（分别夹紧至 `[i, n-1]` 或 `[0, i]`），工作量 **$O(n \log n)$**，并行深度 **$O(\log n)$**。
2. **算法 C2（基于输出秩划分的并行有序归并——严格工作最优）**：
   - 当 $I$ 右端无界时，相应方向界直接取数组端点 $n-1$ 或 $0$（$O(1)$ 深度、$O(n)$ 工作量）；
   - 当端点为有限有理数时，构造偏移有序序列 $T' = [t_i \pm a]$，用标准的 **并行有序归并（Parallel Merge via Dual-Binary-Search Rank Partitioning）** 将 $T$ 与 $T'$ 切分为各大小 $O(\log n)$ 的独立均衡块并行归并，按区间开闭标志设定相等键的稳定偏向顺序（严格开端偏向最远不相等索引，闭端偏向最外相等索引），并夹紧至 $i$ 所在单侧半区间，达成严格 **$O(n)$ 总工作量与 $O(\log n)$ 并行深度**！
3. **移除错误分段假设**：此前提及的“按输入均分 $P$ 块每块双指针 $O(n/P)$”在出现大块重复时间戳簇 `0,...,0,1,...,1` 时会导致单块指针跨跃 $\Theta(n)$ 退化为线性深度，现已彻底废除，统一采用 C1 或 C2。

---

## 2. 在线流式增量算法（修复 `[M-5]`, `[M-6]`, `[M-7]`）

在**纯过去时（`PastOnly`）**与单调非递减时间戳输入流下，按每个固定外层自由变量绑定元组维护增量状态：

### 2.1 一般区间 `Since` 的 FIFO 锚点队列（`SinceQueue`）
维护按入队先后严格保序的存活锚点时间戳双端队列 $Q$（包含重复时间戳）。当第 $i$ 步到达，获得 $(t_i, \theta_i, \eta_i)$：
1. **持续性破坏截断**：`if !theta_i { Q.clear(); }`（所有严格早于 $i$ 的旧锚点永久失效）。
2. **新锚点入队**：`if eta_i { Q.push_back(t_i); }`（必须先第 1 步再第 2 步，因 $(i, i] = \emptyset$ 不检查 $\theta_i$）。
3. **循环弹出过期队首**：
   ```rust
   while let Some(&t_front) = Q.front() {
       if upper_ok(I, t_i - t_front) { break; }
       Q.pop_front();
   }
   ```
   *(注：必须使用 `while` 循环而非单次 `if`！反例：`ts=[0, 0, 3], I=(0, 1]` 且 0, 1 为锚时，若时刻 3 只弹出 1 次会残留过期同秒锚 `0` 导致假阳性！)*
4. **判定**：`!Q.is_empty() && lower_ok(I, t_i - *Q.front().unwrap())`。

**定理 2.1（`SinceQueue` 不变式与复杂度精确界）**：
- 第 3 步结束后，$Q$ 按先后顺序精确保存所有满足「$\eta_j \wedge (\forall k \in (j, i],\ \theta_k) \wedge \mathrm{UpperOk}(I, t_i - t_j)$」的存活锚点时间戳列表（保序、保留重项）。由于 $Q.\mathrm{front}()$ 时间戳最小、年龄最大，而 $\mathrm{LowerOk}(I, d)$ 对 $d$ 单调不减，只查 `Q.front()` 充要等价于存在性检验。
- **工作量与延迟精确区分**：在 $n$ 步交互中，每个元素最多入队 1 次、出队 1 次，总入出队工作量 $\le 2n$（**均摊 $O(1)$ 每步**）；但**单步最坏工作量**在批量过期或 `clear()` 析构时可达 $\Theta(|Q|)$（即一般情形下**不宣称最坏单步 $O(1)$**，若对简单无析构标量用循环缓冲区置空指针使 `clear()` 为 $O(1)$，批量过期仍可能 $\Theta(|Q|)$）。当区间上界为 $+\infty$ 且下界 $> 0$ 时，队列元素永不因上界弹出，空间可达 $\Theta(n)$。
- **重要特例（$0 \in I$）**：当 $I = [0, W]$（含 Dogwood `within W`）时，$\mathrm{LowerOk}$ 恒真，只需记录**最新存活锚点时间戳** `last_anchor: Option<Rat>`，空间与每步更新均达到**严格最坏 $O(1)$**！

### 2.2 一元 `Formerly`（$\mathbf{P}_I$）与 `Previous`（$\mathbf{Y}_I$）
- $\mathbf{P}_I \eta$ 即 $\theta \equiv \mathrm{true}$ 的 `SinceQueue` 特例；$0 \in I$ 时退化为单个 `Option<Rat>` 寄存器（最坏 $O(1)$ 时间与空间）。
- $\mathbf{Y}_I \theta$ 仅保存 `(prev_ts, prev_theta)`，最坏 $O(1)$ 时间与空间。

### 2.3 在线滑动窗口下的二级 Helly 增量双队列（`HellyDeque`，彻底重构修复 `[M-6]`, `[M-7]`）
**严格适用前提（防止误用）**：本数据结构**仅**用于由**窗口全称量词形成的闭滑窗 $I = [0, W]$ 纯合取归约**（即 $\exists z \in \mathbb{R}.\ \forall e \in [t_i - W, t_i].\ \Phi_{\text{conj}}(z, e)$，通过 $\neg \mathbf{P}_{[0,W]} \neg$ 等全称合取结构得到；**绝不可用于存在型 $\exists z.\ \mathbf{P}_I \phi(z)$**！对于正下界窗口 $I = (a, b]$ with $a > 0$，元素到达时须先进入延迟激活队列待年龄跨越 $a$ 后再写入下文 4 个独立结构，本节标准版本针对 $I = [0, W]$）。

每个满足条件的新事件贡献 `(ts_k, false_guard_k, opt_lower_k, opt_upper_k, opt_excl_k)`，其中四个子结构**严格解耦、各自独立按时间戳 $t_i - ts_k > W$ 过期**（绝不在淘汰被支配上下界时误删 `false_guard` 或排除点 `E`！）：
1. **无关假守卫滑窗队列 `false_guards: VecDeque<Rat>`**（修复 `[M-6]`）：
   若当前事件导致某个 $z$-无关守卫 $g \in G_0$ 为假（含 SignSplit 出的 $0 \bowtie B$ 失败），将 `ts_k` 压入 `false_guards` 队尾；每步弹出队首 `t_i - ts > W` 的过期条目。只要 `!false_guards.is_empty()`，全局直接判定 `false`（覆盖一切交集结果）！
2. **单调递减下界队列 `D_L: VecDeque<(Rat, LowerBound)>`**：
   入队新 `(ts_k, low)` 前，从队尾弹出所有满足 `back.bound <=_L low`（使用**含严格性布尔位的全序 $\le_L$**，例如旧 `z >= 1` 和 `z > 1` 会被新同秒或更晚的 `z > 1` 弹出，而旧 `z > 1` 不会被新 `z >= 1` 弹出！）的被支配旧项；随后从队首弹出所有 `t_i - front.ts > W` 项。队首即为 $L^*$（空时为 $-\infty$）。
3. **单调递增上界队列 `D_U: VecDeque<(Rat, UpperBound)>`**：
   对称地按**含严格性位的全序 $\ge_U$** 淘汰队尾被支配旧项，并从队首淘汰 `t_i - front.ts > W` 项。队首即为 $U^*$（空时为 $+\infty$）。
4. **独立排除点生命周期管理（`excl_queue` + `excl_counts`）**：
   若事件贡献了 $z \neq e_k$，将 `(ts_k, e_k)` 入队 `excl_queue` 并将 `excl_counts[e_k] += 1`（两个事件贡献相同排除值必须分别记账两次！）；每步仅在 `excl_queue.front()` 的时间戳满足 `t_i - front.ts > W` 时出队并对 `excl_counts` 减 1（归零移除）。
5. **组合判定**：先判 `false_guards.is_empty()`，再按 `Helly1DReduce` 定理 3.1 检查 `D_L.front()` 与 `D_U.front()`；**仅当 `L^* = U^* = (v, false)` 退化为单闭点时查询 `excl_counts.contains_key(v)`**。

---

## 3. 三轴并行执行模型与精确数值编码

1. **键分片并行**：按外层关系共享键分片，但在核心连接前必须验证分片键为所有参与连接表及局部时序算子的共同等价键；非共享键连接时显式触发跨分片重分区（Re-partition / Broadcast），并单独计入通信与中间关系物化大小 $J$。
2. **时间轴与胞腔并行**：离线对全 4 算子 $\mathbf{P}_I, \mathbf{F}_I, \mathbf{S}_I, \mathbf{U}_I$ 在 C2 双单调扫描与归并求界下实现 $O(n)$ work / $O(\log n)$ span（C1 独立二分求界为 $O(n \log n)$ work / $O(\log n)$ span）；三级 RQC 在排序时选用工作最优并行归并排序（$O(m \log m)$ work, $O(\log^2 m)$ span）或 Bitonic 排序（$O(m \log^2 m)$ work, $O(\log^2 m)$ span），并将 $2s+1$ 个采样点并行映射到实例化子公式树上求值。
3. **精确有理数双层编码（`ExactRat`）**：
   - 批内快路径采用归一化 `(num: i128, den: u64)`（`den > 0`），所有加减、乘、交叉相乘、中点均值（采用防中间和溢出公式，如 `a + (b - a) / 2` 或升阶检查）及时间差全部执行全路径 `checked_*` 溢出检测；
   - 一旦任意中间步骤存在溢出风险，**精确切入多字有理数 `BigRational` 路径**，数学语义与快路径完全同一（详见 `03` 契约）。

---

## 4. 精确复杂度与成本参数总表（修正 `[M-5]`, `[M-13]`–`[M-15]`）

记号约定：
- $n$：输入轨迹时间点总数；$|W|$：当前活跃滑动窗口事件数；$M(b)$：位宽 $b$ 下的精确有理数单次算术成本（在 `i128` 快路径下为 $O(1)$ 单位字操作，大数回退路径下为大整数位长多项式成本）；
- 针对三级 RQC：实例化后的矩阵公式规模（节点数）为 $p$，AST 求值深度为 $d$，收集到的非零边界项总数为 $m$，去重后的不同根数 $s \le m$；
- 针对关系连接与事件处理：单次事件推进可能产生多个赋值绑定行（连接输出规模记为 $J$），下表**明确区分“单赋值状态步进”与“整条事件全局代价”**。

| 算法模块 | 执行模式 | 工作量（Work，单位算术成本） | 并行深度（Span / Depth） | 空间复杂度（Space） |
|---|---|---|---|---|
| **$\mathbf{Y}_I, \mathbf{X}_I$（固定赋值）** | 离线批处理 | $O(n)$ | $O(1)$ | $O(n)$ |
| **$\mathbf{P}_I, \mathbf{F}_I, \mathbf{S}_I, \mathbf{U}_I$（含 C2 归并求界）** | 离线批处理 | $O(n)$ | $O(\log n)$ | $O(n)$ |
| **$\mathbf{P}_I, \mathbf{F}_I, \mathbf{S}_I, \mathbf{U}_I$（含 C1 独立二分求界）** | 离线批处理 | $O(n \log n)$ | $O(\log n)$ | $O(n)$ |
| **`SinceQueue::step_in_place`（固定赋值，一般 $I$；持久化 `SinceQueue::step` 委托给全克隆 `step_pure`，单步克隆 $O(|W|)$、退化总工作 $\Theta(n^2)$）** | 在线流式 | $n$ 步总工作量 $O(n)$（**均摊 $O(1)$**）；单步最坏 $\Theta(n)$ | 串行步进（非 $O(1)$ 最坏延迟） | 当前活跃锚点数 $\le |W_{\text{active}}|$（无界正下界时 $\le n$） |
| **`SingleAnchor::step`（$0 \in I$ 特例，对应验证原语 `step_pure`）** | 在线流式 | **最坏 $O(1)$ / 赋值步** | $O(1)$ / 赋值步 | **严格 $O(1)$** |
| **一级 `SignSplit`（单赋值行、常数个原子）** | 离线 & 在线 | $O(M(b))$ / 行 | $O(M(b))$ 级算术深度 | $O(1)$ |
| **二级 `Helly1DReduce`** | 离线批处理 | $O((|L| + |U| + |E| + |G_0|) \cdot M(b))$ | $O(\log(|L|+|U|+|E|+|G_0|+1))$（× 算术深度） | $O(|L|+|U|+|E|+|G_0|)$ |
| **二级 `HellyDeque`（$I=[0,W]$，使用有序 `BTreeMap` 计数）** | 在线流式 | 队列均摊 $O(1)$ + `E` 映射每入/出队 **$O(\log |W|)$ 确定性**（HashMap 为期望 $O(1)$；均摊至单步均受窗口出队均摊限制，批量过期单步最坏 $O(|W| \log |W|)$） | 串行步进 | $O(|W|)$（区分活跃条目与容器峰值容量） |
| **三级 `SortedCellEval`（Bitonic / 归并排序 + 并行采样）** | 离线批处理 | 排序 $O(m \log^2 m)$（Bitonic）或 $O(m \log m)$（MergeSort） + 采样求值 $O((2s+1) \cdot p \cdot M(b))$ | 排序 $O(\log^2 m)$ + 求值 $O(d + \log(s+1))$ | $O(m + (2s+1)\cdot p)$（并发物化时）或 $O(m+p)$（分批） |
| **整事件全局连接与推送** | 在线 & 离线 | $\Theta(\text{受影响赋值行数 } J \times \text{单赋值代价})$（若存在非唯一多对多连接，可达连接输出平方级） | 依赖重分区与连接树深度 | 随窗口内关系规模 $|S_W|$ 增长 |

> **关键说明**：在线流式算法对连续事件存在固有的时间因果依赖；本表不宣称在一般无约束关系连接下实现“每物理事件最坏常数时间”，而是明确将复杂性边界锁定在**每活跃赋值路径的均摊/确定性步进界**上，并显式保留所有算术位宽与连接扇出因子，以便在 Lean 4 中严密机械化证明。
