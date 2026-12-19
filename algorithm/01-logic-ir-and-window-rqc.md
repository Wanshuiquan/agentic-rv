# 01：核心双侧 MFOLTL 逻辑、局部视界定理与 LRA 窗口 RQC 编译器

**文档版本**：Draft v1.1（2026-12-04，已吸收 `gpt-6.2-astra` 评审意见 `[C-1]`–`[C-3]`, `[M-1]`–`[M-4]`）  
**目的**：给出兼容 `overleaf/main.tex` 与 `formalization-final/Logic.lean` 的双侧有限轨迹时序逻辑规范、局部视界定理（Horizon Locality）以及可完全独立于轨迹编译的三级 LRA 受限量词坍缩（RQC）算法。

---

## 1. 双侧扩展 MFOLTL 语法与语义

### 1.1 轨迹与良构区间模型
- **时间域与快照**：延续 `formalization-final/EventSequence.lean` 的定义，动态数据库 $M = (D, (S_t)_{t \in D})$ 由有限非空时间戳集合 $D \subseteq \mathbb{R}$（通常输入为 $\mathbb{Q} \subset \mathbb{R}$）及每个 $t \in D$ 的有限关系快照 $S_t$ 组成；或按 `00` 文档模式 B 推广为索引时间点序列 $\tau = ((t_0, S_0), \dots, (t_{n-1}, S_{n-1}))$（$t_0 \le \dots \le t_{n-1}$，带可选起始全局索引偏移 `baseIdx : ℕ`，缺省为 $0$）。定义：
  $$A_M = \bigcup_{t \in D} \mathrm{adom}(S_t), \qquad B_M = D \cup A_M.$$
- **良构度量区间 $I$（`Interval.WellFormed`）**：延续 `formalization-final/Logic.lean:120-169`，`Interval` 结构由 `{ left : ℚ, leftOpen : Openness, right : Upper, rightOpen : Openness }` 定义，并**在全部语义与算法中强制前提 `I.WellFormed`**：
  1. `I.Nonnegative`：$0 \le I.\mathrm{left}$；
  2. `I.Nonempty`：$\exists d \in \mathbb{R},\ I.\mathrm{Contains}(d)$（拒绝诸如 $(5, 5)$ 或 $[5, 3]$ 的空/负端点病态区间）。
  定义两个端点辅助谓词：
  $$\mathrm{LowerOk}(I, d) := \begin{cases} \ell < d & \text{if leftOpen = open} \\ \ell \le d & \text{if leftOpen = closed} \end{cases}, \qquad \mathrm{UpperOk}(I, d) := \begin{cases} \mathrm{True} & \text{if right = infinite} \\ d < u & \text{if rightOpen = open} \\ d \le u & \text{if rightOpen = closed} \end{cases}.$$
  记 $d \succ_{\mathrm{upper}} I$ 为 $\neg \mathrm{UpperOk}(I, d)$。显然 $d \in I \iff \mathrm{LowerOk}(I, d) \wedge \mathrm{UpperOk}(I, d)$。

### 1.2 核心语法（`CoreFormula`）与捕获安全绑定
使用 `Option V` 去名化/提升绑定器表示（对齐 `Logic.lean:172-203`，其中 `none` 表示最新绑定变量，`some v` 保持外层变量免捕获）。对有理系数多项式原子 $\alpha$（LRA 限制为仿射形式）：
$$\begin{aligned}
\varphi ::={} & R(\bar{x}) \mid \alpha \mid \neg \varphi \mid \varphi \wedge \varphi \mid \varphi \vee \varphi \\
&\mid \mathbf{Y}_I \varphi \mid \mathbf{P}_I \varphi \mid \varphi\,\mathbf{S}_I\,\varphi \qquad (\text{过去时算子：Previous, Once/Formerly, Since}) \\
&\mid \mathbf{X}_I \varphi \mid \mathbf{F}_I \varphi \mid \varphi\,\mathbf{U}_I\,\varphi \qquad (\text{未来时算子：Next, Eventually, Until}) \\
&\mid \exists^{\mathrm{adom}} x.\ \varphi \mid \exists x \in \mathbb{R}.\ \varphi.
\end{aligned}$$
全称量词 $\forall^{\mathrm{adom}} x.\varphi := \neg \exists^{\mathrm{adom}} x.\neg\varphi$ 与 $\forall x \in \mathbb{R}.\varphi := \neg \exists x \in \mathbb{R}.\neg\varphi$ 为派生缩写。**合法公式静态要求所有出现的度量区间均满足 `I.WellFormed`**。若需对接 Dogwood `tp(t)`，额外提供可选节点 $\mathrm{tp}(v)$（表示当前全局下标 `baseIdx + i == ν(v)`）。

### 1.3 有限轨迹二值语义（兼顾模式 A 与模式 B）
以索引序列 $\tau = ((t_0, S_0), \dots, (t_{n-1}, S_{n-1}))$（当 $t_0 < \dots < t_{n-1}$ 且仅使用公共子片段 `{atom, rel, neg, conj, F_I, U_I, ex, exAdom}` 时，精确等价于 `Logic.lean` 的 $M, t_i \models_\nu \varphi$）给出 $i \in \{0, \dots, n-1\}$ 与实数估值 $\nu : V \to \mathbb{R}$ 的满足定义：
1. $\tau, i \models_\nu R(\bar{x}) \iff \nu(\bar{x}) \in R^{S_i}$；$\tau, i \models_\nu \alpha \iff \mathcal{R}, \nu \models \alpha$。
2. 布尔联结词按经典二值语义解释。
3. **过去时算子**：
   - $\tau, i \models_\nu \mathbf{Y}_I \theta \iff i > 0 \wedge (t_i - t_{i-1} \in I) \wedge \tau, i-1 \models_\nu \theta$；
   - $\tau, i \models_\nu \mathbf{P}_I \theta \iff \exists j \in \{0, \dots, i\}:\ (t_i - t_j \in I) \wedge \tau, j \models_\nu \theta$；
   - $\tau, i \models_\nu \theta\,\mathbf{S}_I\,\eta \iff \exists j \in \{0, \dots, i\}:\ (t_i - t_j \in I) \wedge (\tau, j \models_\nu \eta) \wedge (\forall k \in \{j+1, \dots, i\},\ \tau, k \models_\nu \theta)$。
4. **未来时算子**（与 `Logic.lean` 严格一致）：
   - $\tau, i \models_\nu \mathbf{X}_I \theta \iff i + 1 < n \wedge (t_{i+1} - t_i \in I) \wedge \tau, i+1 \models_\nu \theta$；
   - $\tau, i \models_\nu \mathbf{F}_I \theta \iff \exists j \in \{i, \dots, n-1\}:\ (t_j - t_i \in I) \wedge \tau, j \models_\nu \theta$；
   - $\tau, i \models_\nu \theta\,\mathbf{U}_I\,\eta \iff \exists j \in \{i, \dots, n-1\}:\ (t_j - t_i \in I) \wedge (\tau, j \models_\nu \eta) \wedge (\forall k \in \{i, \dots, j-1\},\ \tau, k \models_\nu \theta)$。
5. **量词**：
   - $\tau, i \models_\nu \exists^{\mathrm{adom}} x.\ \theta \iff \exists a \in A_\tau:\ \tau, i \models_{\nu[x \mapsto a]} \theta$（其中 $A_\tau = \bigcup_{k=0}^{n-1} \mathrm{adom}(S_k)$）；
   - $\tau, i \models_\nu \exists x \in \mathbb{R}.\ \theta \iff \exists a \in \mathbb{R}:\ \tau, i \models_{\nu[x \mapsto a]} \theta$。

---

## 2. 局部视界定理（Horizon Locality）与窗口局部 RQC（修正 `[C-1]`, `[C-2]`, `[M-4]`）

### 2.1 组合时序视界（Temporal Horizon）与语法纯过去判据
定义区间上界函数 $\mathrm{upperSpan}(I) \in \mathbb{Q}_{\ge 0} \cup \{+\infty\}$（`I.right = .finite b` 时为 $b$，否则 $+\infty$）。递归定义 $(\Delta^-(\psi), \Delta^+(\psi))$：
- 原子 $R(\bar{x}), \alpha, \mathrm{tp}(v)$：$(0, 0)$；
- $\neg \theta, \exists^{\mathrm{adom}} x.\theta, \exists x \in \mathbb{R}.\theta$：保持 $(\Delta^-(\theta), \Delta^+(\theta))$；
- $\theta \wedge \eta, \theta \vee \eta$：$(\max(\Delta^-(\theta), \Delta^-(\eta)),\ \max(\Delta^+(\theta), \Delta^+(\eta)))$；
- $\mathbf{Y}_I \theta, \mathbf{P}_I \theta$：$(\mathrm{upperSpan}(I) + \Delta^-(\theta),\ \Delta^+(\theta))$；
- $\theta\,\mathbf{S}_I\,\eta$：$(\mathrm{upperSpan}(I) + \max(\Delta^-(\theta), \Delta^-(\eta)),\ \max(\Delta^+(\theta), \Delta^+(\eta)))$；
- $\mathbf{X}_I \theta, \mathbf{F}_I \theta$：$(\Delta^-(\theta),\ \mathrm{upperSpan}(I) + \Delta^+(\theta))$；
- $\theta\,\mathbf{U}_I\,\eta$：$(\max(\Delta^-(\theta), \Delta^-(\eta)),\ \mathrm{upperSpan}(I) + \max(\Delta^+(\theta), \Delta^+(\eta)))$。

同时定义严格的**语法纯过去谓词 `PastOnly(ψ)`**：`ψ` 的语法树中**不出现任何未来算子** $\mathbf{X}_I, \mathbf{F}_I, \mathbf{U}_I$（即使其区间为 $[0, 0]$ 也不允许！原因见 `[C-1]`：在非递减流 `ts=[5]` 后追加同秒事件 `ts=[5, 5]` 时，$\mathbf{F}_{[0,0]} R$ 与 $\mathbf{X}_{[0,0]} R$ 虽有 $\Delta^+ = 0$，但仍会因同秒新事件翻转！）。

### 2.2 可判定的归纳活动域守卫（`EventGuardedAdom`）
直接“要求量词出现于某个正原子中”会被析取 $\exists^{\mathrm{adom}} y.\ (R(y) \vee y = 7)$ 或双重否定 $\exists^{\mathrm{adom}} y.\ \neg \mathbf{P}_I \neg R(y)$ 或 `Since/Until` 左臂空路反例击穿（见 `[C-2]`）。因此必须定义**可判定的归纳正向绑定集 `guaranteedBoundVars : CoreFormula σ V → Finset V`**（在 `Option V` 上通过 `preimage some` 回拉）：
- `guaranteedBoundVars (rel r xs)` $= \{x \mid \exists k,\ xs_k = x\}$（注：若 `arity r = 0`，此集合为空）；
- `guaranteedBoundVars (atom _)` $= \emptyset$，`guaranteedBoundVars (tp _)` $= \emptyset$；
- `guaranteedBoundVars (neg _)` $= \emptyset$（**否定内部绝不导出任何守卫绑定**）；
- `guaranteedBoundVars (conj φ ψ)` $= \mathrm{guaranteedBoundVars}(\varphi) \cup \mathrm{guaranteedBoundVars}(\psi)$；
- `guaranteedBoundVars (disj φ ψ)` $= \mathrm{guaranteedBoundVars}(\varphi) \cap \mathrm{guaranteedBoundVars}(\psi)$（**析取必须取双分支绑定列的交集**）；
- `guaranteedBoundVars (Y_I φ)` $= \mathrm{guaranteedBoundVars}(X_I φ) = \mathrm{guaranteedBoundVars}(P_I φ) = \mathrm{guaranteedBoundVars}(F_I φ) = \mathrm{guaranteedBoundVars}(φ)$；
- `guaranteedBoundVars (S_I φ ψ)` $= \mathrm{guaranteedBoundVars}(U_I φ ψ) = \mathrm{guaranteedBoundVars}(ψ)$（**仅必经锚点 $\psi$ 导出绑定，因为当且仅当选当前点为锚时持续臂 $\varphi$ 可为空路而不求值**）；
- `guaranteedBoundVars (exR φ)` $= \{v \mid \mathrm{none} \text{ 不受影响，保留 } \mathrm{some}\ v \in \mathrm{guaranteedBoundVars}(\varphi)\}$；
- `guaranteedBoundVars (exAdom φ)` $= \{v \mid \mathrm{some}\ v \in \mathrm{guaranteedBoundVars}(\varphi)\}$。

**语法守卫定义 `EventGuardedAdom(ψ)`**：递归要求 $\psi$ 中**每一个** $\exists^{\mathrm{adom}}.\ \theta$ 子公式均满足 $\mathrm{none} \in \mathrm{guaranteedBoundVars}(\theta)$。  
*(反例拦截验证：对 $\exists^{\mathrm{adom}} y.\ (R(y) \vee y=7)$，右边分支导出 $\emptyset$，交集为 $\emptyset$，拒绝！对 $\exists^{\mathrm{adom}} y.\ \neg \mathbf{P}_I \neg R(y)$，最外层 $\neg$ 导出 $\emptyset$，拒绝！对 `Since` 左臂无约束变量同样被拒！)*

### 2.3 定理：局部连续切片视界、纯过去前缀不变性与水位线稳定性
对 `IndexedTrace` $\tau = ((t_0, S_0), \dots, (t_{n-1}, S_{n-1}))$、位置 $i \in [0, n-1]$ 以及有限视界 $(\Delta^-, \Delta^+) \in \mathbb{Q}_{\ge 0}^2$，定义**连续窗口切片 `sliceTrace τ i (Δ⁻, Δ⁺)`**：
$$\mathrm{lo} := \min\{j \in [0, i] \mid t_i - \Delta^- \le t_j\}, \qquad \mathrm{hi} := \max\{j \in [i, n-1] \mid t_j \le t_i + \Delta^+\}.$$
（由于 $\Delta^-, \Delta^+ \ge 0$，$i$ 恒同时属于两个集合，故 $0 \le \mathrm{lo} \le i \le \mathrm{hi} \le n-1$，切片保留原下标子区间 `lo ..= hi` 的**全部并列位置及先后顺序**，新基址 `baseIdx = τ.baseIdx + lo`，新评估下标 $i' = i - \mathrm{lo}$）。

**引理 2.1（局部见证定位引理）**：若 $x \in \mathrm{guaranteedBoundVars}(\psi)$，令 $\tau' = \mathrm{sliceTrace}\ \tau\ i\ (\Delta^-(\psi), \Delta^+(\psi))$。只要 $\tau, i \models_\nu \psi$，则必存在局部切片位置 $k \in [\mathrm{lo}, \mathrm{hi}]$ 使得 $\nu(x) \in \mathrm{adom}(S_k)$（从而 $\nu(x) \in A_{\tau'}$）。

**定理 2.2（Horizon Locality，修正版）**：若 $\Delta^-(\psi), \Delta^+(\psi) < +\infty$ 且 `EventGuardedAdom(ψ)` 成立，则：
$$\tau, i \models_\nu \psi \iff \mathrm{sliceTrace}\ \tau\ i\ (\Delta^-(\psi), \Delta^+(\psi)),\ (i - \mathrm{lo}) \models_\nu \psi.$$
特别地，对于外层 $\exists z \in \mathbb{R}.\ \psi(\bar{x}, z)$，该等价同样在保持 $\exists z \in \mathbb{R}$ 语义下成立。*(注：若在严格递增时间戳模型 `EventSequence` 上，即保留 $D' = \{u \in D \mid t_i - \Delta^- \le u \le t_i + \Delta^+\}$ 全部快照)。*

**推论 2.3（在线前缀不变性与水位线稳定性——严格拆分为两条定理，修复 `[C-1]`）**：
1. **纯过去前缀不变性（`PastOnly`）**：若 `PastOnly(Φ)` 且 `EventGuardedAdom(Φ)` 且 $\Delta^-(\Phi) < +\infty$，则对于向索引序列 $\tau$ 末尾追加任意符合单调非递减时间戳（甚至同秒 `t_new = t_i`！）的事件形成 $\tau \cdot \tau_{\mathrm{ext}}$，均有：
   $$(\tau \cdot \tau_{\mathrm{ext}}),\ i \models_\nu \Phi \iff \tau,\ i \models_\nu \Phi.$$
   （理由：`PastOnly` 永不访问 $> i$ 的下标，而 `EventGuardedAdom` 保证了所有 $\exists^{\mathrm{adom}}$ 的见证只能来自 $\le i$ 的快照）。此时，在当前位置 $i_{\mathrm{now}}$ 上一切时间戳 $t_u < t_{i_{\mathrm{now}}} - \Delta^-(\Phi)$ 的旧事件在判定 $i_{\mathrm{now}}$ 及后续新到达位置 $i' \ge i_{\mathrm{now}}$ 时均可安全物理删除（注意：删除 `< t_{i_now} - Δ⁻` 不会保持旧位置 $k < i_{\mathrm{now}}$ 的视界不变，只保持**当前及未来查询点**视界不变！）。
2. **水位线封闭稳定性（含未来算子 $\Delta^+ < \infty$）**：若 $\Phi$ 含未来算子（含 $\mathbf{F}_{[0,0]}, \mathbf{X}_{[0,0]}$）且 $\Delta^+(\Phi) < +\infty$ 且 `EventGuardedAdom(Φ)` 成立，当流式系统收到**水位线事件** $t_{\mathrm{wm}} > t_i + \Delta^+(\Phi)$（**严格大于**，确保不再有同秒或区间内未来事件到达）之后，对位置 $i$ 的真值自此永久冻结不变。

---

## 3. 约束-时序关系代数 IR 与三级 LRA 编译器（修正 `[C-3]`, `[M-1]`–`[M-3]`）

### 3.1 支持片段界定（`SupportedLRA`）与作用域收紧白名单
为确保静态可编译性并防止 NRA 渗入，明确定义 `compileLRA : SupportedLRA σ V → Except CompileError (CTRAPlan σ V)` 的输入片段与失败边界：
- **允许的算术构造**：
  1. 任意多项式算术中出现的变量分为两类：**已绑定数据/参数变量** $\bar{x}$（由外层自由变量、正向关系原子绑定或 `EventGuardedAdom` 绑定，在运行时代入后确定为常量）和**未绑定实数量词变量** $\bar{z} = (z_1, \dots, z_k)$。
  2. **LRA 合法性判据**：若从内到外消去 $\exists z_1 \dots \exists z_k$，在仅剩变量 $z_r$ 时，原公式及消去前序变量过程中，任一原子对未消去的多个无限域变量 $(z_1, \dots, z_k)$ **必须保持有理常数系数线性**；仅**最内层（或单层唯一）**无限域实数变量允许以**已绑定事件变量 $\bar{x}$ 的仿射/多项式函数 $A(\bar{x})$ 作为系数**（前提是 $A(\bar{x})$ 不含任何外层仍未实例化、且受 $\exists_{\mathbb{R}}$ 约束的变量，否则除法 $B / A$ 会把外层 $z_j$ 引入分母变成非线性 NRA！）。违反该条件、或包含未经守卫的全局 $\exists^{\mathrm{adom}}$（当用于在线窗口引擎时），`compileLRA` 显式返回 `Err(UnsupportedFragment)`！

**作用域下推白名单（仅限以下 4 条无条件等价，修复 `[M-2]`）**：
1. $\exists z \in \mathbb{R}.\ (\varphi \vee \psi) \iff (\exists z \in \mathbb{R}.\ \varphi) \vee (\exists z \in \mathbb{R}.\ \psi)$；
2. $\exists z \in \mathbb{R}.\ (\varphi \wedge \psi) \iff \varphi \wedge (\exists z \in \mathbb{R}.\ \psi)$（仅当 `none` 不在 $\varphi$ 中自由出现）；
3. $\exists z \in \mathbb{R}.\ \mathbf{P}_I \varphi \iff \mathbf{P}_I (\exists z \in \mathbb{R}.\ \varphi)$（以及 $\mathbf{F}_I$ 对偶；含空窗，双端无条件成立）；
4. $\exists z \in \mathbb{R}.\ \mathbf{Y}_I \varphi \iff \mathbf{Y}_I (\exists z \in \mathbb{R}.\ \varphi)$（以及 $\mathbf{X}_I$ 对偶；含首/末点及空窗，两侧皆假故无条件成立）。
- **明确禁止的下推**：$\exists z$ **禁止**下推穿透 $\wedge$（双边含 $z$）、$\neg$、$\mathbf{S}_I$、$\mathbf{U}_I$ 或 $\forall$；布尔 De Morgan 改写仅用于布尔结（$\neg(\varphi \wedge \psi), \neg(\varphi \vee \psi), \neg\neg\varphi, \neg\exists$），**绝不对原生时序算子盲目执行 $\neg \mathbf{X}_I \to \mathbf{X}_I \neg$**！

### 3.2 局部窗口展开与关系原子实例化（解决 `[M-1]` 漏根）
当作用域无法继续下推时，在局部窗口切片 `sliceTrace τ i (Δ⁻, Δ⁺)` 上执行 `instantiateToLinearBool(ψ, τ', ν)`（编译器为其生成确定性的 CTRA 算子组合计划，不在编译期依赖 $\tau$）：
- 对该局部窗口内所有 $\mathbf{P}_I / \mathbf{Y}_I / \mathbf{S}_I / \mathbf{F}_I / \mathbf{X}_I / \mathbf{U}_I$ 按有限下标集合 $[lo, hi]$ 语义展开为有限布尔组合（无界区间仅支持离线或作用域已下推消去的片段，若跨事件共享无限域变量且外层嵌套无界时序算子则归为有限活跃前缀上展开或拒绝）；
- **关键规则（关系原子坐标展开）**：每一个出现在 $\psi$ 内且引用待消去实数变量 $z$（或外层参数）的关系原子 $R(u_1, \dots, u_r)$ 在快照 $S_k$ 上被实例化为精确坐标等式析取：
  $$\bigvee_{(a_1, \dots, a_r) \in R^{S_k}} \bigwedge_{m=1}^{r} (u_m = a_m)$$
  （若 $R^{S_k} = \emptyset$ 则归约为 $\bot$）。
  *(反例消除验证：对 $\exists z.\ R(z)$（$R=\{7\}$），实例化得 $z = 7$，产生根 $7$；对 $\exists z.\ \neg R(z)$（$R=\{0\}$），实例化得 $\neg(z = 0)$，产生根 $0$ 并采样 $[-1, 0, 1]$ 命中见证！)*

### 3.3 实数域普遍性 vs 有理编码可执行性（解决 `[C-3]`）
必须将三类 RQC 定理在数学上拆分为**两层声明**：
1. **任意实数域层（`LinearOrderedField K`, 特别是 `K = ℝ`）**：
   即使输入轨迹快照、时间戳或自由变量估值 $\nu : V \to \mathbb{R}$ 包含无理数（例如 $\nu(x) = \sqrt{2}$），一级 `SignSplit`、二级 `Helly1DReduce(K)` 与三级 `SortedCellSample(K)` 的代数结构与代表元完备性**在全实数域 $\mathbb{R}$ 上依然无条件成立**！
2. **可计算有理输入层（`ℚ ↪ ℝ` 专门化）**：
   当输入时间戳、快照条目及供应的自由变量估值均属于有理数（$q \in \mathbb{Q} \subset \mathbb{R}$）时——注意**被消去的存在量词 $\exists z \in \mathbb{R}$ 仍然遍历全体实数（含所有无理数）**——由有理数在 $\mathbb{R}$ 中的加法/乘除法封闭性与稠密性（`exists_rat_btwn`），所提取的根 $r_k = B_k / A_k$、Helly 极值界以及有序胞腔样本点（包括 $b_1 - 1, \frac{b_i + b_{i+1}}{2}, b_s + 1$）**全部自动留在 $\mathbb{Q}$ 内**，从而无需任何实数逼近即可通过纯有理精确算术在可执行代码（Lean executable spec & Rust/Verus）中精确求值，且与全实数域语义 100% 一致！

### 3.4 三级 RQC 编译规则详述

#### 一级路径：参数化系数符号分裂（`SignSplit`）
对形如 $A(\bar{x}) \cdot z \bowtie B(\bar{x})$（$\bar{x}$ 为已绑定数据/参数变量）的原子：
- $A(\bar{x}) > 0 \implies z \bowtie B(\bar{x}) / A(\bar{x})$；
- $A(\bar{x}) = 0 \implies 0 \bowtie B(\bar{x})$（退化为 $z$-无关守卫）；
- $A(\bar{x}) < 0 \implies z \bowtie^{\mathrm{rev}} B(\bar{x}) / A(\bar{x})$（其中 $< \leftrightarrow >,\ \le \leftrightarrow \ge$，$=,\ \neq$ 不变）。
*(注意：若未做动态按行路由而静态全树展开，含 $k$ 个参数化原子会产生 $3^k$ 分支；因此在执行计划中作为“按绑定行计算 $A(\nu(\bar{x}))$ 符号后直达唯一有效分支”的条件节点运行，每行成本严格为 $O(1)$。)*

#### 二级路径：1D Helly 凸区间交集 + 有限排除点归约（`Helly1DReduce`）
针对纯合取形态（包括展开 $\exists z.\ \forall e \in W$ 窗口全称合取后）：
$$\Phi(z) \equiv \Big(\bigwedge_{g \in G_0} g\Big) \wedge \Big(\bigwedge_{i \in I_L} (z \triangleright_i \ell_i)\Big) \wedge \Big(\bigwedge_{j \in I_U} (z \triangleleft_j u_j)\Big) \wedge \Big(\bigwedge_{k \in I_E} (z \neq e_k)\Big),$$
扩展下界半格 $\mathcal{B}_L = \{-\infty\} \cup (K \times \mathrm{Bool})$（`true` 为严格 $>$）全序 $>_L$，扩展上界半格 $\mathcal{B}_U = \{+\infty\} \cup (K \times \mathrm{Bool})$（`true` 为严格 $<$）全序 $<_U$，计算 $L^* = \max_L L_i$、$U^* = \min_U U_j$：
1. 若存在 $g \in G_0$ 为假 $\implies \mathrm{false}$；
2. 若 $L^* = -\infty$ 或 $U^* = +\infty \implies \mathrm{true}$；
3. 若 $L^* = (\ell, s_L)$ 且 $U^* = (u, s_U)$：
   - $\ell < u \implies \mathrm{true}$（无限开区间减有限集非空，**无需遍历 $E$**）；
   - $\ell > u \implies \mathrm{false}$；
   - $\ell = u$：若 $s_L \vee s_U \implies \mathrm{false}$，否则返回 $\ell \notin E$。

#### 三级路径：有序 1D 胞腔采样与嵌套消去（`SortedCellEval`，修复 `[M-1]` 嵌套部分）
- **单变量基线**：收集当前层实例化后**所有**含 $z$ 线性原子（包括关系原子展开出的等式、以及外层来自参数符号分裂通过的 $A_k \neq 0$ 分支）的根 $r_k = B_k / A_k$，排序去重为 $b_1 < \dots < b_s$（$s \le m$），构造长度 $\le 2s+1$ 的完备采样集合 $C = [0]$（若 $s=0$）或 $[b_1 - 1, b_1, \frac{b_1+b_2}{2}, \dots, b_s, b_s + 1]$。并行检验 $\bigvee_{c \in C} \Phi(\bar{x}, c)$。
- **嵌套常量系数无限域量词 $\exists x \in \mathbb{R} \exists y \in \mathbb{R}.\ \Phi(x, y)$（解决 `[M-1]` 嵌套反例）**：
  对于内层 $y$ 中系数为常数有理数、外层含未定变量 $x$ 的原子 $a_k y - (c_k x + d_k) \bowtie 0$（以及外层仅涉及常数/数据变量的界），**绝不能在 $x$ 未知时对根 $r_k(x) = \frac{c_k}{a_k} x + \frac{d_k}{a_k}$ 排序**！编译器必须在编译期对符号边界集合 $\{r_1(x), \dots, r_m(x)\}$ 执行**符号胞腔投影（Symbolic Boundary Substitution）**：将 $\exists y.\ \Phi(x, y)$ 静态展开为无量词析取式
  $$\bigvee_{k=1}^{m} \Phi\big(x,\ r_k(x)\big) \;\vee\; \bigvee_{1 \le j < k \le m} \Phi\Big(x,\ \frac{r_j(x) + r_k(x)}{2}\Big) \;\vee\; \bigvee_{k=1}^{m} \Big(\Phi(x, r_k(x) - 1) \vee \Phi(x, r_k(x) + 1)\Big)$$
  （当 $m=0$ 时为 $\Phi(x, 0)$），再化简为仅含外层 $x$ 的线性表达式交给外层消去！（注：在 $\exists x \exists y.\ (y = x \wedge y = 4 - x)$ 中，展开后的符号根代入直接产生外层原子 $x = 4 - x$，随后外层 RQC 准确解出唯一根 $x = 2$！对于多层嵌套，这种符号投影保持每一步均为纯 LRA 仿射式，无任何漏根风险）。

### 3.5 向单变量有界次数 NRA 的预留接口（修正 `[M-3]`）
针对后续 Months 7–9 的单变量有界次数多项式约束 $P_k(z) \bowtie 0$（例如 $\exists z.\ z^2 = 2$），**绝不能只取孤立区间的中点/端点**，因为有理采样点无法命中无理根单点 $\sqrt{2}$！完整 NRA 扩展层必须：
1. 使用实代数数表示每个隔离实根 $\alpha_i = (P_{\mathrm{def}, i}, (l_i, r_i))$（其中 $P_{\mathrm{def}, i}$ 无平方因子且 $(l_i, r_i)$ 内恰含唯一实根，利用结式/最大公因式消去处理跨多项式共享根与重根，单独截断恒零多项式 $P_k \equiv 0$）；
2. 对每个单点胞腔 $\{\alpha_i\}$ 直接通过 Sturm 序列/符号表判定多项式在代数根 $\alpha_i$ 处的精确三值符号（$<0,=0,>0$）；对开区间胞腔 $(\alpha_i, \alpha_{i+1})$ 则仍选取有理中点或端点代表元进行快速有理求值！

---

## 4. Quantifier Elimination (QE) & RQC Mode Selection Guide

活动域消量词后的有限关系翻译、抽象 SQL 语义和在线稳定性证明见 [11 从活动域 RQC 到关系代数和 SQL](11-rqc-to-relational-algebra-and-sql.md)。

在完成两阶段 LRA/LIA/NRA/区间过滤扩展后，工作区共提供 **6 条量化消去（QE）与受限量词坍缩（RQC）路径**（对应 Rust `crv-core` / `crv-cuda` / `crv-cli` 统一调度）。下表与分节给出各模式的目标片段、理论依据、关键前提/错误处理及选型策略，避免误选导致编译拒绝或性能退化。

### 4.1 Window LRA（`--rqc window`：`crv_core::compiler::compile_lra`）
- **目标片段**：双侧有界视界（`horizon()` 两端有限）且满足 `EventGuardedAdom` 的 LRA 扩展 MFOLTL（含 `CoreFormula::Tp`、`Once`/`Eventually`/`Since`/`Until`/`Prev`/`Next` 及多层嵌套实数量词 `ExR`）。允许最内层（或唯一未绑定）`ExR` 变量出现由自由变量/已绑定 `ExAdom` 变量构造的多项式系数 $A(\bar{x}) \cdot z \bowtie B(\bar{x})$（即 §3.1 `SupportedLRA`）；禁止外层仍含未消去 `ExR` 变量与内层 `ExR` 相乘（返回 `CompileError::NonAffineProduct`）。
- **核心机制（`CrvBlock3/{SymbolicNested, CompiledRuntime, CompilerSoundness}.lean`）**：完全独立于具体轨迹进行单次编译，生成 `CTRAPlan`（封装 `ExecutableQuery` 与双侧视界 `(past, future)`）。采用单边 NNF Loos–Weispfenning 虚代换（`QFLinearFormula::symbolic_elim_1` / `symbolic_elim_many`）配合参数化 `SignSplit` + 1D `Helly1DReduce` + 有序采样 `SortedCellSample`。运行时按锚点切片 `IndexedTrace::slice_trace` 在局部窗口 $[t_i - \Delta^-, t_i + \Delta^+]$ 内求值（`try_eval_plan` / `try_eval_plan_trace`）。
- **优势与边界**：无需全局快照包含事件全局时间点（`Tp(v)` 可直接处于有界窗内而无需 `sep_tp` 或 `TimesInDataDomain`）；若公式含高次实数项 `z * z`、非仿射产品、无界区间（`CompileError::UnboundedHorizon`）或未经守卫的 `ExAdom`（`CompileError::UnguardedAdom`），必须切换至 NRA 路径或改写公式。

### 4.2 Philly LRA（`--rqc philly [--sep-tp]`：`crv_core::lra_rqc_philly::compile_lra_philly_rqc`）
- **目标片段**：双侧有界视界、`EventGuardedAdom` 成立且**所有 `ExR` 绑定变量在线性约束中仅以有理常数系数出现**（`has_linear_ex_r_targets`）的 LRA 公式；支持 `ExR` 量化的变量出现在关系原子 `Rel` 参数或（开启 `--sep-tp` 时）时间点谓词 `Tp(v)` 中。
- **核心机制（`CrvBlock3/RqcLRA.lean`）**：严格按 Philly 1996 文献自底向上执行 `rqc_collapse_lra_philly(sep_tp, f)`：
  1. **数据库分离（`separate_db`）**：将所有出现目标 `ExR` 变量的 `Rel(..., target, ...)` 原子替换为新鲜 `ExAdom` 槽位约束 $\exists^{\mathrm{adom}} s.\ (s = v \wedge \dots)$，从而将实数自由变量与离散关系查找解耦；
  2. **1-slot 虚点模板坍缩**：收集分离后的单位化线性边界模板 `(slots, boundary)`，在虚点集 `NegInf`、`Exact(t)` 与 `After(t)` 上分别做虚代换并析取（`eliminate_one_ex_r`），产出完全无 `ExR` 的 `CoreFormula`（`is_no_ex_r == true`），随后直接编译为 `LraPhillyCollapsedPlan`（内含 `CTRAPlan`、`sep_tp`、`requires_times_in_data_domain` 与 `min_env_len`）。
- **`--sep-tp` 关闭 vs 开启的关键差异**：
  - **`sep_tp = false`（默认）**：要求公式**绝不能**在任何 `ExR` 量词作用域内引用绑定实变量的 `Tp(v)`（`has_no_bound_real_lra_tp`），否则静态拒绝并返回 `LraPhillyRqcError::BoundRealTpRequiresTimesInDomain`。运行时 `try_eval_lra_philly_plan` 无需额外快照检查（`requires_times_in_data_domain == false`）。
  - **`sep_tp = true`（`--sep-tp`）**：`separate_db` 将 `ExR` 作用域内的 `Tp(v)` 改写为 $\exists^{\mathrm{adom}} s.\ (s = v+1 \wedge \mathrm{Tp}(0))$；此时编译期置位 `requires_times_in_data_domain = true`，求值器在运行前强制校验 **`CRV.LraEventTimesInSnapshot`**（即轨迹中每个事件 `base_idx + i` 的全局下标值都必须出现在**自身快照** $S_i$ 的活动域中，否则返回 `LraPhillyRqcError::TimesNotInDataDomain`）。该逐快照条件严格强于全局 `TimesInDataDomain`，并在 `CrvBlock3/RqcLRA.lean` 中被证明在窗口切片 `slice_trace` 下保持不变（`lemma_event_times_in_snapshot_slice`）。
- **错误与限制**：若 `ExR` 目标含参数化乘法 `x_bound * z`（违反 `hasLinearExRTargets`），返回 `LraPhillyRqcError::NonLinearExRTarget`（此时应改用 `--rqc window`）；`compile_body_direct` 对剩余自由/活动域变量仍拒绝非仿射积（`LraPhillyRqcError::Compile(CompileError::NonAffineProduct)`）。

### 4.3 Window LIA（`check-lia` / `eval-lia --rqc window`：`crv_core::lia_compiler::compile_lia`）
- **目标片段**：整数时间域/快照 `IntIndexedTrace` 上的双侧有界视界 Presburger/LIA MFOLTL（含线性整数不等式 `IntArithAtom::Cmp`、显式同余模原子 `IntArithAtom::Congr`、`EventGuardedAdom`、`ExAdom`、`ExZ` 与 `Tp`）。
- **核心机制（`CrvBlock5/{LiaSignSplit, LiaHelly, LiaCutSampling, LiaSymbolicElim, LiaCompiler}.lean`）**：
  - 支持系数 LCM 缩放后的带余切割邻域消去（`QFIntFormula::symbolic_elim_1_norm`）与单点精确高斯等式消去（`try_elim_one_point_eq` / `subst_scaled_var0`，不引入枚举周期）；
  - 通过 `compile_time_elim_pure_projects` 静态消除纯算术 `LiaQueryPlan::Project` 节点，并在编译期由抽象域总结器 `check_exec_abstract` / `check_plan_abstract`（跟踪 `must_eqs`、`cmp_scales`、`homog_content` 与 `MAX_LIA_ENUM_PERIOD = 16_384`）验证所有可达投影周期均在预算内（`LiaCTRAPlan::is_wf() == lia_query_is_wf`），彻底杜绝运行期周期溢出；
  - 保留参数化仿射矩阵 `ParametricLiaMatrix` 与 3 级整数 RQC 判定（`lia_sign_split_bound`、`lia_helly_decide_with_probe`、`try_build_lia_sample_points` + 任意精度 `BigInt` 扩展欧几里得 CRT 求解器）。
- **优势与限制**：允许未绑定整数与已绑定/自由整数之间的条件（符合 Presburger 线性规范）及任意 `Tp` 使用；若静/动态同余联立周期超过 `MAX_LIA_ENUM_PERIOD = 16_384`，返回 `LiaCompileError::ModulusPeriodOverflow`；非线性整数乘积返回 `LiaCompileError::NonAffineProduct`。

### 4.4 Philly LIA（`check-lia` / `eval-lia --rqc philly [--sep-tp]`：`crv_core::lia_rqc_philly::compile_lia_philly_rqc`）
- **目标片段**：双侧有界视界、`EventGuardedAdom` 成立、所有同余模数为正（`InvalidModulus`）且每个 `ExZ` 量化变量在所有原子中仅以整数常数系数线性出现的 Presburger 公式（`is_linear_in_ex_z`）。
- **核心机制（`CrvBlock5/RqcLIA.lean`）**：
  1. **关系/时间点数据库分离（`separate_db`）**：与 Philly LRA 同构，将出现 `target` 的 `Rel` 原子与（当 `sep_tp == true` 时）`Tp(v)` 剥离进新鲜 `ExAdom` 相等绑定；若 `sep_tp == false` 且存在受 `ExZ` 绑定的 `Tp(v)`（`!has_no_bound_ex_z_tp`），静态拒绝并返回 `LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain`。
  2. **系数 LCM 缩放与真联合周期 $M$ 计算（`target_coeff_lcm` & `scale_formula`）**：
     - 先扫描分离后子公式中所有引用当前 `ExZ` 目标的 `Cmp`/`Congr` 原子，计算非零整数系数绝对值的最小公倍数：
       $$L = \mathrm{lcm}\big(\{1\} \cup \{\,|c| \neq 0\,\}\big).$$
     - 令 $x = L \cdot z'$ 并将各原子中目标系数归一为单位 $\pm 1$：对系数 $c \neq 0$ 取倍乘因子 $q = L / |c| \ge 1$，比较算子按符号翻转（`scaled_cmp_op`），而每个带模同余原子 $(c \cdot x + \mathrm{rest} \equiv r \pmod{m_k})$ 在乘以 $\pm q$ 后等价模数膨胀为 $q \cdot m_k$。算法沿同一步遍历累积**真联合周期**：
       $$M = \mathrm{lcm}\big(\{L\} \cup \{\,q_k \cdot m_k : c_k \neq 0\,\}\big),$$
       并由 Verus 验证的 `checked_lcm_philly_period` 与 `check_lia_philly_period_budget` 强制 $1 \le M \le \mathrm{MAX\_LIA\_ENUM\_PERIOD} = 16\_384$（越界或零/整数溢出即返回 `LiaPhillyRqcError::PeriodOverflow`）。
  3. **整除守卫 + 割集 $\pm M$ 邻域代换（`eliminate_ex_z`）**：附带整除约束 $L \mid x_0$，在有限剩余类 `0..M` 以及由分离后单位原子提取的每个模板 `(slots, expr)` 的切割邻域 `expr + delta`（`-M <= delta <= M`）上展开析取，完全消去 `ExZ`。
  4. **无 `Project` 认证编译与逐快照 `Tp` 闭包特性**：折叠后的无 `ExZ` 公式编译为 **`LiaExecutableQuery::Affine`**，编译器强制 `matches_no_project` / `lia_query_no_project_spec` 成立（对应 Lean 定理 `compileLiaPhillyRqc_noProject` 与 `compileLiaPhillyRqcWith_noProject`）；当 `sep_tp == true` 时，`try_eval_lia_philly_plan` 强制验证逐快照条件 `CRV.LiaEventTimesInSnapshot`（由 `liaEventTimesInSnapshot_window` 定理保证在局部窗口切片下封闭），缺失事件时间点时返回 `LiaPhillyRqcError::TimesNotInDataDomain`。

### 4.5 General Two-Sided NRA（`--rqc nra` vs `--rqc nra-collapse`）
当公式包含非线性多项式约束（如 $z^2 \le x \cdot y$、多实变量乘积、或高次代数不等式）时，LRA/LIA 路径会返回 `NonAffineProduct`，必须选用 NRA 路径：
1. **`--rqc nra`（`crv_core::nra_compiler::compile_nra` -> `NraCTRAPlan` + `eval_nra_plan`）**：
   - **定位**：通用双侧有界视界（`horizon()` 有限）+ `EventGuardedAdom` 下的**轨迹无关**一次性编译方案（`CrvBlock6/SymbolicNRA.lean`）。
   - **机制**：先通过 `tighten_real_scopes` 收紧量词作用域，再编译为 `NraExecutableQuery`（内部按层级运行参数化 Cohen–Hörmander 实量词消去 `elim_nra_core_iter`、首项系数分层 `ParamPoly`、以及构造性 Sturm 实根隔离 `nra_decide_1`）。编译产物可跨多条未见 `IndexedTrace` 复用，每条轨迹按局部视界切片求值，无需 `TimesInDataDomain`。
2. **`--rqc nra-collapse`（`crv_core::nra_compiler::rqc_collapse_core_with` -> `CollapsedCoreFormula` + `eval_collapsed_core` / `eval_core_no_ex_r_window_local`）**：
   - **定位**：Libkin (`reference/fmt.pdf` Chapter 13 §13.4 Theorem 13.19) **RQC 预坍缩**模式（`CrvBlock6/RqcNRA.lean`）。
   - **机制**：编译期在公式（及 `sep_tp == true` 且含绑定 `Tp` 时的具体输入轨迹 `Some(trace)`）上直接执行 DB 分离与实代数根模板展开（`separate_db_with` + `elim_one_exr`），生成私有封装的无 `ExR` 证书 `CollapsedCoreFormula`。
   - **关键差异与限制**：
     - 当 `sep_tp == true` 且公式在 `ExR` 下绑定了 `Tp` 时，必须提供具体轨迹以核验全局 `trace_times_in_data_domain(trace)`（`TimesInDataDomain`，否则报 `RqcCollapseError::BoundRealTpRequiresTimesInDomain` / `TimesNotInDataDomain`），且结果只能通过 `eval_collapsed_core` 在**完整轨迹**上求值（不可无条件导出为裸 `CoreFormula` 或按局部窗口切片求值！）。
     - 若不含 `ExR` 绑定 `Tp`（`sep_tp == false` 或 `has_no_bound_real_tp`），且满足 `event_guarded_adom` 与有限 `horizon`，`try_formula()` 可安全导出后交由 `eval_core_no_ex_r_window_local` 做局部切片求值。
   - **形式化覆盖与 CLI 触发行为**：`check-policy --rqc nra-collapse --sep-tp` 因不传轨迹（`trace = None`），会对 `ExR` 下绑定 `Tp` 的公式直接报 `BoundRealTpRequiresTimesInDomain`；请在有具体轨迹时改用 `eval-core --rqc nra-collapse --sep-tp --trace <path>`（此时校验全局 `TimesInDataDomain` 并经 `eval_collapsed_core` 全轨迹求值）。`CrvBlock6/RqcNRA.lean` 中的有序实根集合由非可计算的 `Finset ℝ` 构造，而 Rust 侧构造性 Sturm 实根隔离 `nra_decide_1` 位于 `[Trusted external_body Boundary + Z3]` 边界内并通过 `/usr/bin/z3` 差动回归验证。

### 4.6 Route-3 非凸 1D NRA 区间过滤（`filter-nra (--batch <path> | --batch-json <json>) --mode <auto|software|cpu-sim|cuda-hw>`）
- **目标片段**：**无嵌套量词、无时序算子、单实数变量 $z$** 的布尔组合非线性实代数判定批处理（形式如 $\exists z \in \mathbb{R}.\ \Phi(z)$，其中 $\Phi$ 为 `BoolNRA::{Guard, Atom(UniPolyRat, CmpOp), Neg, Conj, Disj}`；全称查询 $\forall z.\ \Psi(z)$ 等价于判 $\neg \exists z.\ \neg\Psi(z)$）。当业务需要一次判定成百上千条互不耦合的 1D 非凸多项式约束（尤其常见于先提取出单变量窗口/参数约束后的大规模叶子判定）时，其吞吐远超通用 `compile_nra` / CAD 路径。
- **三阶段认证管线（`CrvBlock6/CertifiedIntervalFilter.lean` + `crv_core::nra_interval_filter` + `crv_cuda::{nra_filter, backend}`）**：
  1. **渐近尾部快捷判定（`tail_sign_at_inf`）**：精确计算当 $z \to +\infty$ 与 $z \to -\infty$ 时每个非零 `UniPolyRat` 的首项符号；若任一端渐近满足 $\Phi$，无需任何网格即直接认证 `NraFilterVerdict::DefiniteTrue`。
  2. **Cauchy 界与硬件定向外舍入区间网格过滤**：计算全局 Cauchy 根界 $B \ge 1$，将紧区间 $[-B, B]$ 均匀剖分为 `grid_cells`（默认 `DEFAULT_NRA_FILTER_GRID_CELLS = 64`）个子区间。host 打包函数 `marshal_nra_filter_batch` 将有理系数通过 `rational_outward` 外舍入为 IEEE-754 `f64` 区间 `[lo, hi]`；在 GPU 端 `k_filter_nra_windows`（`crv_kernels.cu`）中于 `#ifdef __CUDA_ARCH__` 下启用真硬件 IEEE-754 定向舍入指令 `__d{add,sub,mul}_{rd,ru}`（在 CPU host stub / `CpuSimBackend` 上采用 `next_down`/`next_up` 外扩），按 Kleene 三值真值表 `IntervalBool3`（`not3`/`and3`/`or3`）求值。任意格点输出 `CertTrue` 即认证 `DefiniteTrue`；若全部格点覆盖 $[-B, B]$ 且均为 `CertFalse`，认证 `DefiniteFalse`；否则返回 `Unknown`。
  3. **Verus 验证精确回退（`resolve_nra_batch_with_fallback`）**：对所有返回 `Unknown` 的公式——或者在 `AdaptiveDispatcher` 路径（`--mode auto` / `cpu-sim` / `cuda-hw`）下当硬件不可用（`HardwareUnavailable`）、批量小于阈值（`BelowGpuThreshold`，`--min-batch` 默认 **`64`**）、或系数超出 `f64` 有限表示范围（`ScaledValueOverflow`）触发 `CpuFallback` 时——自动逐条回退至 `nra_decide_1`（在多核 CPU 上通过 `resolve_nra_exact_parallel` 并行执行）。注意 `--mode cuda-hw` 在无 CUDA 硬件时直接报错退出（exit `1`），`--mode auto` 在无硬件时自动回退至 `CpuSimBackend`，而 `--mode software` 直接执行软件滤波 `filter_bool_nra_software` + `resolve_nra_batch_with_fallback`（不受 `--min-batch` 阈值切换）。Verus 定理 `resolve_nra_filter_with_fallback` 与 Lean 定理 `filterThenDecide_eq_nraDecide1` 保证：过滤+回退的最终布尔输出与直接运行精确 `nra_decide_1` **逐位等价**。

---

### 4.7 选型决策表与快速决策树

| 维度 / 适用场景 | Window LRA (`window`) | Philly LRA (`philly`) | Window LIA (`window`) | Philly LIA (`philly`) | General NRA (`nra` / `nra-collapse`) | Route-3 1D Filter (`filter-nra`) |
|---|---|---|---|---|---|---|
| **数值域** | 实数/有理 (`ExactRat`) | 实数/有理 (`ExactRat`) | 整数 (`ExactInt`) | 整数 (`ExactInt`) | 实数/有理 (`ExactRat`) | 实数/有理 (`ExactRat`) |
| **算术与阶数** | 仿射（支持参数系数 $A(\bar{x})z$） | 仿射（仅常数系数 $c \cdot z$） | Presburger 线性 + 同余 | Presburger 线性 + 同余 | 任意次数多项式 $P(\bar{x}, \bar{z})$ | 1D 单变量任意次数非凸多项式 |
| **时序算子 / 视界** | 双侧有界视界 | 双侧有界视界 | 双侧有界视界 | 双侧有界视界 | `nra` 需有界；`nra-collapse` 可无界/全局 | **无时序算子**（纯布尔 `BoolNRA`） |
| **量词结构** | 多层嵌套 `ExR`/`ExAdom` | 线性目标 `ExR` + `ExAdom` | 多层嵌套 `ExZ`/`ExAdom` | 线性目标 `ExZ` + `ExAdom` | 多层嵌套实变量 `ExR` + `ExAdom` | **单层 1D `ExR` 批查询** |
| **`Ex*` 下绑定 `Tp(v)`** | 直接支持，无快照条件 | **需 `--sep-tp`** + 逐快照时间点条件 | 直接支持，无快照条件 | **需 `--sep-tp`** + 逐快照时间点条件 | `nra` 直接支持；`nra-collapse --sep-tp` 需全局 `TimesInDataDomain` | 不适用 |
| **周期 / 预算上限** | 无周期参数 | 无周期参数 | 联合周期 $\le 16\_384$ | $M = \mathrm{lcm}(\{L\} \cup \{q_k m_k\}) \le 16\_384$ | 无整数周期，但高次多变量呈指数上升 | 默认 `--grid-cells 64` / `--min-batch 64`，超界外溢自动回退 |
| **CUDA 硬件加速** | 时序布尔算子可通过 `eval-temporal cuda-hw-*` | 同左（坍缩后为普通 LRA CTRA） | CPU 并行/在线 | CPU 并行/在线 | CPU 构造性 Sturm/Hörmander | **原生 CUDA GPU 批过滤 + `CpuFallback`** |
| **形式化覆盖** | Lean `CrvBlock3` + Z3 | Lean `RqcLRA` + Verus 辅助 + Z3 | Lean `CrvBlock5` + Z3 | Lean `RqcLIA` + Verus 引理 + Z3 | Lean `CrvBlock6`（Sturm 为 `external_body` + Z3） | Lean `CertifiedIntervalFilter` + Verus Kleene/回退 + Z3 |

```text
待求解公式 / 查询批处理
  ├─ 无时序算子、无嵌套量词、单变量 1D BoolNRA 批查询？
  │    └─ 是 ──▶ Route-3: `crv filter-nra (--batch <path> | --batch-json <json>)`（批量 >= min-batch [默认 64] 时 `auto`/`cuda-hw` 走硬件过滤，否则 `software`/`cpu-sim`）
  ├─ 仅含整数变量 + Presburger 线性不等式/同余？
  │    ├─ 需严格按照 Philly RQC 消去全量 ExZ 并保证无 Project 节点（且无 Tp-under-ExZ 或已满足每快照 Tp∈adom）？
  │    │    └─ 是 ──▶ Philly LIA: `crv check-lia / eval-lia [--anchor <usize>] --rqc philly [--sep-tp]`
  │    └─ 否则（含参数整数矩阵、不满足每快照 Tp∈adom）──▶ Window LIA: `crv check-lia / eval-lia [--anchor <usize>] --rqc window`
  ├─ 实数/有理线性公式（每个未消去实量词在每步保持线性）？
  │    ├─ 满足所有 ExR 目标仅具常数系数，且无 Tp-under-ExR 或满足每快照 LraEventTimesInSnapshot？
  │    │    └─ 是 ──▶ Philly LRA: `crv check-policy / eval-core --rqc philly [--sep-tp]`
  │    └─ 否则（需参数化系数 A(x_bound)*z 或自由 Tp-under-ExR）──▶ Window LRA: `crv check-policy / eval-core --rqc window`
  └─ 含非线性乘积 / 高次多项式（NonAffineProduct）？
       ├─ 需独立于具体轨迹一次性编译并在有界窗内跨轨迹评估 ──▶ `crv check-policy / eval-core --rqc nra`
       └─ 需显式导出/验证 ExR-free RQC 折叠证书（或含无界区间需全轨迹求值）──▶ `crv check-policy / eval-core --rqc nra-collapse [--sep-tp]`
```

### 4.8 常见选型陷阱与拒绝规则
1. **何时会因缺少 `--sep-tp` 失败**：只要 `ExR`/`ExZ` 作用域内引用了对应被量化变量的时间点原子 `Tp(v)`，Philly LRA/LIA 与 `nra-collapse` 在默认 `sep_tp = false` 下均直接返回 `BoundRealTpRequiresTimesInDomain` / `BoundIntTpRequiresTimesInDomain`；此时**要么**切回 `--rqc window` / `--rqc nra`（无需快照包含时间点），**要么**加上 `--sep-tp` 并确保输入轨迹每个快照都包含该事件全局时间点（Philly LRA/LIA 检查逐快照 `LraEventTimesInSnapshot` / `LiaEventTimesInSnapshot`；`nra-collapse` 检查全局 `TimesInDataDomain`）。
2. **不要对纯常数系数以外的 `A(x)*z` 参数化 LRA 强行使用 `--rqc philly`**：`Philly LRA` 只允许有理常数系数（`has_linear_ex_r_targets`），遇到已绑定变量乘以量化变量时会报 `NonLinearExRTarget`；此时应选择 `--rqc window`。
3. **不要用通用 `--rqc nra` 处理大规模无时序 1D 布尔批量检查**：通用 `compile_nra` 每次都要运行多维符号分层与构造性 Sturm 隔离；针对纯 1D `BoolNRA` 批量，`filter-nra` 可先用尾部测试与 GPU/软件定向舍入区间网筛掉绝大多数 `DefiniteTrue` / `DefiniteFalse` 项，再仅对极少数 `Unknown` 回退精确判定，且输出与 `nra_decide_1` 完全等价。
4. **Philly LIA 的 16,384 周期预算**：若公式包含多个大系数与带模同余，使 $M = \mathrm{lcm}(\{L\} \cup \{q_k m_k\}) > 16\_384$，Philly/Window LIA 均会安全拒绝并报 `PeriodOverflow` / `ModulusPeriodOverflow`，不会静默截断或溢出崩溃。
