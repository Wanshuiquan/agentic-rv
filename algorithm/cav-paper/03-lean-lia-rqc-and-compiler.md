# Lean 4 Block 5（LIA 整数域 RQC 与符号消去编译器）及 `CrvAudit` 全库机械化清单提取

> **对应论文位置**：Section 3.3（Theorem 3: LIA vs. LRA & Active-Domain Separation）、Section 4.1（Tier 1–3 整数 RQC 与符号消去编译器）、Section 4.4（Mechanization & TCB Audit）  
> **Lean 4 源文件**：[`CrvBlock5/`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5.lean)、[`LiaSignSplit.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSignSplit.lean)、[`LiaHelly.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean)、[`LiaCutSampling.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean)、[`LiaSymbolicElim.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean)、[`LiaCompiler.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean)、[`CrvAudit.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvAudit.lean)

---

## A. 为什么离散整数域（LIA）与实数松弛（LRA）及活跃域严格分离？

在监控拆单数量（split-order quantities）、离散配额（quota reconciliation）、批处理步长或整型计数器时，策略中的存在量词要求证人必须落在整数格点 $z \in \mathbb{Z}$ 上，而不能是任意实数或仅限于事件流中显式出现过的常数活跃域（$\text{adom}(\sigma)$）。这导致整数线性算术（LIA）与实数线性算术（LRA）及活跃域逻辑之间出现三类不可约的本质差异：

1. **格点空隙（Lattice Gaps）**：实数区间非空并不意味着存在整数证人。典型反例是约束 $1 < 2x \land 2x < 2$：
   - 在 $\mathbb{R}$ 上，$x = 3/4 \in (1/2, 1)$ 满足约束（LRA 的 Helly 交集 $(1/2, 1)$ 非空）；
   - 在 $\mathbb{Z}$ 上，经 [`liaSignSplit`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSignSplit.lean#L133-L139) 紧化后，$2x > 1$ 变为 $x \ge \lceil (1+1)/2 \rceil = 1$，$2x < 2$ 变为 $x \le \lfloor (2-1)/2 \rfloor = 0$，区间交集为 $1 \le x \le 0$，即整数不可满足。
2. **同余 / 整除约束（Divisibility & Congruences, $\equiv_m$）**：在 [`CongrIntAtom1D`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L65-L71) 与 [`IntArithAtom.congr`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean#L51-L53) 中，原子约束形式为 $(A \cdot z + B) \bmod m = r \bmod m$。非单位等式（如 $2z = 1$）或同余约束（如 $x \equiv 1 \pmod 2$ 与区间 $0 \le x \le 0$ 联立，或动态多模约束）在 $\mathbb{R}$ 上无法通过实数松弛捕获，哪怕实数区间有无限宽的解集。
3. **活跃域外未观测整数证人（Unseen Witnesses Outside $\text{adom}(\sigma)$）**：在 [`IntFormula`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean#L142-L156) 中，活跃域量词 `exAdom` 强制见证落在观测元组值域 `τ.dataValues` 内，而整数存在量词 `exZ` 量化整个 $\mathbb{Z}$。当观测仅给出上下界（如 $0 \le x \le 2$）与动态排除点（如 $x \neq 0, x \neq 2$）时，唯一合法证人 $x^\star = 1$ 从未在任何事件字段中出现（$1 \notin \text{adom}(\sigma)$）。

> **Remark (Scope of Formalization vs. Paper Theorem 3).**  
> `CrvBlock5` 机械化证明了面向整数语义 `IntFormula.sat` 的整除紧化（`liaSignSplit_sound`）、离散 Helly 鸽巢跳过（`liaHellyDecide_iff_exists`、`liaHelly_skips_E_when_wide`）、约化周期切点采样（`lia_rqc_complete`、`tieredLiaDecide1_sound`）以及整数时序编译健全性（`compileLIA_sound`）。对于论文 Theorem 3 的**严格语言表达力分离**，需注意若活跃域逻辑允许 `+1` 加法，有限窗整数排除查询可通过检查 $L \notin E \lor \exists^{\mathrm{adom}} e \in E \cap [L, U).\ (e+1 \notin E)$ 以固定量词秩表达，而独立的 $x \equiv r \pmod m$ ($m>0$) 总是可满足的；因此论文 Theorem 3 严格采用单事件奇偶性查询 $\varphi_{\mathrm{even}} \equiv \exists_{\mathrm{adom}} y.\ (\mathrm{Val}(y) \land \exists x \in \mathbb{Z}.\ 2x = y)$，利用实闭域 $(\mathbb{R}; 0,1,+,\cdot,<)$ 的 o-minimality 严格证明 $\mathcal{L}_{\mathrm{CRV}}(\mathbb{Z})$ 超越无整数/同余谓词的实数算术时序逻辑（以及 $\mathcal{L}_{\mathrm{adom}}(<,=,C)$），同时将格点空隙 $1 < 2x < 2$ 与 `Q-SPLIT` 作为**同式实-整可行性分离**事实单独陈述。

---

## B. 欧几里得整除紧化与“不等式零模周期膨胀”优化（`LiaSignSplit.lean`）

### 直觉与核心优化

在实数域中，归一化 $A z \bowtie B$ 会产生有理分母 $B / A$；而在整数域下，如果直接沿用有理通分或把所有比较系数都乘入统一 LCM，会让周期和常数规模急剧膨胀。[`LiaSignSplit.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSignSplit.lean) 利用正除数欧几里得地板/天花板除法：
$$\text{floorDivPos}(b, d) = \lfloor b / d \rfloor \ (\text{即 } b / d), \qquad \text{ceilDivPos}(b, d) = -\lfloor (-b) / d \rfloor$$
（其中 `/` 为 Lean `Int.ediv`），将**任意**一维整数线性比较 $A \cdot z \bowtie B$（$\bowtie \in \{=, \neq, <, \le, >, \ge\}$）直接紧化为**单位系数**整数边界 [`LiaSplitBound`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSignSplit.lean#L63-L69)：
- `A = 0`：退化为常量布尔守卫 `.guard (decide (op.eval 0 B))`；
- `A < 0`：先将 $(A, B, \bowtie)$ 翻转为 $(-A, -B, \bowtie.\text{rev})$，归约为正除数 $d = -A > 0$（[`cmp_neg_flip`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSignSplit.lean#L141-L143)）；
- `0 < d`（[`liaSignSplitPos`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSignSplit.lean#L100-L107)）：
  - `d * z ≤ s` $\iff z \le \text{floorDivPos}(s, d)$；`d * z < s` $\iff z \le \text{floorDivPos}(s - 1, d)$（`.upper`）；
  - `s ≤ d * z` $\iff \text{ceilDivPos}(s, d) \le z$；`s < d * z` $\iff \text{ceilDivPos}(s + 1, d) \le z$（`.lower`）；
  - `d * z = s`：若 `s % d = 0` 则化为 `.exact (s / d)`，否则直接坍缩为 `.guard false`；
  - `d * z ≠ s`：若 `s % d = 0` 则化为 `.neq (s / d)`，否则恒真坍缩为 `.guard true`。

**关键优化（不等式零模周期贡献）**：由于所有比较原子（包括 `<, ≤, >, ≥, =, ≠`）都被欧几里得整除直接消去了 $z$ 的系数 $A$，变成纯粹的整数单位比较（$z \le u, l \le z, z = c, z \neq c$），**所有比较原子对单变量 `BoolLIA` 的同余周期 $M$（[`BoolLIA.periodOf`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L177-L183)）贡献因子均为 `1`（即零膨胀）**！只有显式的同余原子 `.congr c`（形如 $A z + B \equiv r \pmod m$）才会进入 $M = \text{lcm}_k (m_k / \gcd(|A_k|, m_k))$ 的计算。

> **注意区分一维运行时与多变量符号消去**：在运行时一维求值（`BoolLIA` / `liaSignSplit`）中，所有外层变量已被代入为整数常数，因此比较系数直接被 `floorDivPos`/`ceilDivPos` 吸收，完全不进入周期 $M$；而在编译期**嵌套多变量符号消去**（[`LiaSymbolicElim.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean)）中，常数边界还带有外层未绑定符号变量 $g(\vec{v})$，因此需先按原子系数 $\text{coeffLcm}$ 将 `var none` 统一缩放为 $L \cdot z$ 并附加整除守卫 $L \mid t$（见第 E 节）。

### 形式化定理盒

> **Lemma B.1 (Euclidean Divisibility Tightening & Sign-Split Soundness).**  
> *For any divisor $d > 0$ and integers $b, s, z \in \mathbb{Z}$, the Euclidean floor/ceiling definitions `floorDivPos b d := b / d` and `ceilDivPos b d := -((-b) / d)` satisfy:*
> 1. $d \cdot z \le b \iff z \le \text{floorDivPos } b\ d$ \quad (`mul_le_iff_le_floorDivPos`)
> 2. $b \le d \cdot z \iff \text{ceilDivPos } b\ d \le z$ \quad (`le_mul_iff_ceilDivPos_le`)
> 3. $d \cdot z < b \iff z \le \text{floorDivPos } (b - 1)\ d$ \quad (`mul_lt_iff_le_floorDivPos_sub_one`)
> 4. $b < d \cdot z \iff \text{ceilDivPos } (b + 1)\ d \le z$ \quad (`lt_mul_iff_ceilDivPos_add_one_le`)
> 5. $d \cdot z = s \iff (s \bmod d = 0 \land z = s / d)$ \quad (`mul_eq_iff_divisible_pos`)
>
> *Consequently, for all $A, B \in \mathbb{Z}$, comparison operator `op : CmpOp`, and $z \in \mathbb{Z}$:*
> $$\text{(liaSignSplit } A\ B\ \text{op).holds } z \iff \text{op.eval } (A \cdot z)\ B.$$
> *(Lean 4: [`CrvBlock5/LiaSignSplit.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSignSplit.lean#L16-L155), `liaSignSplit_sound`)*

---

## C. Tier 2：离散一维 Helly 坍缩与鸽巢原理 $O(1)$ 跳过排除集（`LiaHelly.lean`）

### 直觉与算法机制

对于只包含合取式（且无非平凡同余原子）的一维整数约束系统，经过 `liaSignSplit` 后，所有原子全部化为布尔守卫 `guards`、下界列表 `lowers`（$l \le z$）、上界列表 `uppers`（$z \le u$）以及单点排除列表 `excluded`（$z \neq e$，记为集合/列表 $E$）。这三部分语义由 [`satisfiesLiaConj`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean#L17-L18) 定义。

与实数情形需要同时维护边界严格性 `(strict_L, strict_U)` 不同，在 $\mathbb{Z}$ 上所有边界均已被紧化为闭整数端点：
- 所有下界坍缩为最大下界 `maxOptionInt lowers`（[`lower_all_iff_maxOption`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean#L118-L127)）；
- 所有上界坍缩为最小上界 `minOptionInt uppers`（[`upper_all_iff_minOption`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean#L129-L138)）。

决定过程 [`liaHellyDecideWithProbe`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean#L200-L215) 返回 `(verdict, probedExcluded)`，其基于**有限鸽巢原理（Pigeonhole Principle）**的短路逻辑如下：
1. 若 `guards = false`，直接返回 `(false, false)`；
2. 若下界或上界为空（`maxOptionInt lowers = none` 或 `minOptionInt uppers = none`），区间至少有一侧无界，从而必然存在比 $E$ 中所有元素都大（[`exists_above_all`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean#L140-L152)）或都小（[`exists_below_all`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean#L154-L166)）的整数证人，直接返回 `(true, false)`，**完全不扫描 $E$**；
3. 若得到闭区间 $[l, u]$：
   - 若 $u < l$：整数区间为空，直接返回 `(false, false)`；
   - **鸽巢跳过分支**：闭整数区间 $[l, u] \cap \mathbb{Z}$ 共含 $u - l + 1$ 个互异整数。只要列表长度满足 $|E| \le u - l$（等价于 $|E| < u - l + 1$，且去重集合基数 $|E.\text{toFinset}| \le |E|$），由鸽巢原理（[`exists_int_interval_avoiding`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean#L168-L196)）必存在 $z \in [l, u] \setminus E$，在给定极值 $l, u$ 与列表长度 $|E|$ 下以 $O(1)$ 判断直接返回 `(true, false)`，**完全跳过对 $E$ 的成员探针测试（membership probes；注：计算 `excluded.length` 本身仍遍历列表）**；
   - 仅当区间非空且“极窄”（$0 \le u - l < |E|$）时，才遍历 $[l, u]$ 中的 `count := (u - l + 1).toNat` 个整数检查是否均落入 $E$，返回 `(sat, true)`。

### 形式化定理盒

> **Theorem C.1 (Discrete 1D Helly Completeness & $O(1)$ Pigeonhole Exclusion Skip).**  
> *Let `liaHellyDecide` denote `(liaHellyDecideWithProbe guards lowers uppers excluded).1`. Then:*
> 1. **(Exact Decision Equivalence):**  
>    $$\text{liaHellyDecide guards lowers uppers excluded} = \text{true} \iff \big(\text{guards} = \text{true} \land \exists z \in \mathbb{Z},\ \text{satisfiesLiaConj lowers uppers excluded } z\big).$$
> 2. **(Pigeonhole Exclusion Skip):** *Whenever `guards = false`, or `maxOptionInt lowers = none`, or `minOptionInt uppers = none`, or `maxOptionInt lowers = some l` and `minOptionInt uppers = some u` satisfy $u < l \lor (\text{excluded.length} : \mathbb{Z}) \le u - l$, the decision procedure sets `probedExcluded = false`:*
>    $$(\text{liaHellyDecideWithProbe guards lowers uppers excluded}).2 = \text{false}.$$
> *(Lean 4: [`CrvBlock5/LiaHelly.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean#L220-L292), `liaHellyDecide_iff_exists`, `liaHelly_skips_E_when_wide`)*

> **实现注记**：与 LRA 的 `hellyEvalWithCost_skips_E_when_open`（仅可能在守卫全过且交集坍缩为闭单点 $[l,l]$ 时触发扫描）相比，离散整数域在 $[0, 1]$ 等区间（宽度 $u - l = 1$）中若 $E = [0, 1]$ 则无法满足，因此跳过条件精准收紧为 $|E| \le u - l$；并且此处只需比较列表长度 `excluded.length`（无需先对 $E$ 去重即可保证健全性）。此外，`liaHelly_skips_E_when_wide` 形式化证明的是跳过对排除集的成员检查（`probedExcluded = false`）；只有当端点极值 $l, u$ 与 $|E|$ 已事先算好或以常数时间缓存时，极值后判定才达到 $O(1)$ 时间（Lean 实现中 `maxOptionInt`、`minOptionInt` 与 `List.length` 仍遍历对应列表）。

---

## D. Tier 3：约化周期整数切点采样与三层决策器（`LiaCutSampling.lean`）

### 直觉与关键设计（零中点采样 + 约化周期）

当公式包含否定 `neg`、析取 `disj` 或带非零系数的同余原子 `congr`（Tier 2 无法处理）时，Tier 3 将任意一维布尔组合 [`BoolLIA`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L134-L140) 坍缩为有限样本集上的直接布尔求值：

1. **约化周期（Reduced Period）**：对同余原子 $c = (A z + B \equiv r \pmod m)$（$m > 0$），[`CongrIntAtom1D.reducedPeriod`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L81-L82) 定义为：
   $$p_{\text{red}}(c) = \begin{cases} 1, & A = 0, \\ m / \gcd(|A|, m), & A \neq 0. \end{cases}$$
   引理 [`modulus_dvd_mul_reducedPeriod`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L91-L114) 证明 $m \mid A \cdot p_{\text{red}}(c)$。整条公式的周期 [`BoolLIA.periodOf`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L177-L183) 是所有原子周期的 $\text{lcm}$；如第 B 节所述，所有比较原子 `.cmp` 与 `.guard` 的周期贡献均为 `1`。
2. **切点有序不变量 + 同余周期不变性**：若两个整数 $x, y$ 对所有切点 `p.cutsOf` 拥有相同的有序关系（`SameIntCutOrder p.cutsOf x y`）且 $y \equiv x \pmod{p.\text{periodOf}}$，则 [`eval_congr_cell_period`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L223-L227) 保证 `p.eval x ↔ p.eval y`。
3. **一次成型紧致样本集 [`buildLiaSamples`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L233-L245)（完全无两两中点）**：
   - 与 LRA 的 `samplePointsQ` 在每对相邻根 $(r_i, r_{i+1})$ 之间插入中点 $\frac{r_i + r_{i+1}}{2}$ 不同，整数域下任取一个与 $x$ 同序且距最近切点不超过一个周期 $M$ 的代表元即可覆盖整个等价类（见 [`lia_sampleAbove_spec`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L400-L412) 与 [`lia_sampleBelow_spec`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L414-L426)）。
   - 对排重排序后的切点序列 `sortDedup cuts`：
     - 若为空：采样 `[0, 1, ..., M - 1]`；
     - 若为 `b₀ :: rest`：先生成左尾 `[b₀ - M, ..., b₀ - 1]`，再通过 `liaBlocks M` 在每个切点 `cur` 后仅生成 `min (M + 1) (nxt - cur).toNat` 个连续整数（遇到下一切点 `nxt` 立即截断，绝不重叠或重复），在最后一个切点后生成 `M + 1` 个连续整数 `[last, ..., last + M]`。
   - **当 $M = 1$（纯线性不等式/等式、无带未知数同余原子）时**，每个切点最多向右侧迈出 $1$ 步，总样本数至多 $2 \cdot |\text{cuts}| + 1$，**零中点、严格递增且无任何重叠**！

### 形式化定理盒

> **Theorem D.1 (Tight Reduced-Period LIA Cut Sampling & Completeness).**  
> *For any `cuts : List Int`, positive period $M > 0$, and `p : BoolLIA`:*
> 1. `buildLiaSamples_nonempty`: `buildLiaSamples cuts M ≠ []`.
> 2. `buildLiaSamples_length_le`: `(buildLiaSamples cuts M).length ≤ cuts.length * (M + 1) + M`.
> 3. `buildLiaSamples_length_le_unit`: `(buildLiaSamples cuts 1).length ≤ 2 * cuts.length + 1`.
> 4. `buildLiaSamples_strictMono`: `(buildLiaSamples cuts M).Pairwise (· < ·)`.
> 5. `mem_buildLiaSamples_of_mem`: `x ∈ cuts → x ∈ buildLiaSamples cuts M`.
> 6. `lia_rqc_complete`:
>    $$\text{(buildLiaSamples } p.\text{cutsOf } p.\text{periodOf}).\text{any } (\lambda z.\ p.\text{evalBool } z) = \text{true} \iff \exists z \in \mathbb{Z},\ p.\text{eval } z.$$
>
> *Moreover, the unified 3-tier dispatcher `tieredLiaDecide1 p`—which routes conjunctive comparison/constant-congruence formulas via `flattenLiaConj` to `liaHellyDecide` (handling Tier 1 exact equalities as degenerate `[c, c]` intervals and Tier 2 wide intervals via pigeonhole skip) and falls back to `buildLiaSamples` otherwise—is sound and complete:*
> $$\text{tieredLiaDecide1 } p = \text{true} \iff \exists z \in \mathbb{Z},\ p.\text{eval } z.$$
> *(Lean 4: [`CrvBlock5/LiaCutSampling.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean#L246-L624), `tieredLiaDecide1_sound`)*

---

## E. 嵌套常系数 Presburger 消去与时序 LIA 编译器（`LiaSymbolicElim.lean`, `LiaCompiler.lean`）

### 1. 嵌套常系数符号量词消去（`LiaSymbolicElim.lean`）

当存在多个嵌套整数存在量词 $\exists z_1 \cdots \exists z_n.\ \varphi(z_1, \dots, z_n)$ 时，内层公式的边界依赖于外层符号变量 $\vec{v}$，无法在编译期预先排序 `cuts`。[`LiaSymbolicElim.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean) 在无量词常系数仿射整式语法 [`ConstIntAffineExpr`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L17-L23) 与 [`QFIntFormula`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L122-L126) 上实现了完全符号化的逐层消去 [`symbolicElimLia1`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L552-L562)：

1. **系数 LCM 单位缩放（Coefficient-LCM Unit Scaling）**：
   - 计算当前待消去变量 `var none` 在所有原子中的非零系数最小公倍数 $L := p.\text{coeffLcm} > 0$（[`coeffLcm_pos`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L206-L212)）。
   - [`scaleFormula L p`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L470-L474) 利用 $q = L / |c|$ 将每个原子缩放为关于统一变量 $w = L \cdot z$ 的**单位系数**形式（[`UnitIntFormula`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L257-L261)），若是负系数则翻转比较算子 `op.rev`，若是同余原子则按 `q * m` 缩放模数与余数（[`scaleFormula_sound`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L476-L496)）。
   - 附加整除条件 `divCond := .unitCongr (.const 0) L hL 0`（要求 $L \mid w$），得到等价约束 $\psi := \text{divCond} \land \text{scaleFormula } L\ p$，周期 $M := \psi.\text{period}$。
2. **单切点 $\pm M$ 符号邻域代换（零两两中点）**：
   - 由于外层变量赋值未知，对每个符号切点表达式 $g \in \psi.\text{cuts}$ 生成邻域代换 $\{ g + (k - M) \mid 0 \le k \le 2M \}$（即 $[g - M, g + M]$），外加基余数 $\{ 0, \dots, M - 1 \}$。
   - [`unitSamples_cover`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L564-L616) 证明：对于任意外层赋值 $\nu$，紧致列表 `buildLiaSamples (psi.cuts.map (eval ν)) M` 中的每个样本都等于某个符号代换项 $t$ 在 $\nu$ 下的求值。因此析取 `orAll ((baseSamples ++ cutOffsets).map (psi.subst ·))` 精确等价于 $\exists z \in \mathbb{Z}.\ p(\nu, z)$。
   - 对最外层连续 $n$ 个存在量词递归调用即可得 [`symbolicElimLiaMany`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L655-L657)。

### 2. 双向扩展时序整数逻辑编译器（`LiaCompiler.lean`）

[`LiaCompiler.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean) 将上述算术消去引擎与双向有界度量时序逻辑 [`IntFormula`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean#L142-L156) 衔接：

- **整数迹模型 `IntIndexedTrace σ`**：时间戳仍为单调不减有理数 `ts : Fin len → ℚ`（完整保留同时刻事件），关系快照 `snapshot` 存储整数元组 `Fin (σ.arity r) → Int`，记录全局时间点偏移 `baseIdx : Nat`。
- **视界局部性（`int_horizon_locality`）**：对于区间良构（`AllWellFormed φ`）且所有活跃域量词受正关系守卫（`EventGuardedAdom φ`）的公式，只要静态计算的双侧时间视界 `horizon φ = (some dm, some dp)` 有界且非负，在完整迹 $\tau$ 的位置 $i$ 求值与在切片窗口 `τ.window i dm dp hm hp`（保留所有边界同时刻事件与 `baseIdx` 对齐）的对应位置 `τ.windowIndex i ...` 求值**完全等价**。
- **量词作用域收紧（`tightenIntScopes` / `pushInt`）**：将 `exZ` 向内推过 `disj`、与变量无关的 `conj` 分支（`lowerSomeInt`）、以及 `prev`、`once`、`next`、`eventually`（[`tightenIntScopes_sound`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean#L1182-L1200)）。
- **双路径编译 `compileLiaProgram` 与 `compileLIA`**：
  1. **静态良构性门槛**：[`compileLIA`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean#L1724-L1735) 依次检查 `wellFormedQ`（失败报 `.malformedInterval`）、`guardedAdomQ`（失败报 `.unguardedAdom`）及有界时间视界 `horizon`（失败报 `.unboundedHorizon`）。
  2. **仿射全局路径（`.affine`）**：优先尝试 `compileLiaBody p.tightenIntScopes`，将子公式编为 `LiaQueryPlan`（要求所有 `IntPoly` 乘法至少一侧为整数常数，编译为 `ConstIntAffineExpr`）。在实例化阶段，关系与时序算子展开为有界窗口上的 `QFIntFormula`，内层 `project` 节点调用 `symbolicElimLia1` 符号消去，最外层 `project` 节点线性化后交由 `tieredLiaDecide1`。
  3. **参数化外层斜率路径（`.parametric`）**：若 `compileLiaBody` 因存在“外层变量 × 内层绑定变量”的乘积而返回 `none`，编译器在外层结构（`exAdom`、布尔连接词、时序算子）下退回单绑定存在量词 `exZ body`，并调用 [`ParametricLiaMatrix.compile`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean#L1396-L1401)（经 `decomposeParamInt` 允许外层变量自由相乘构造斜率 `slope : Option (IntPoly V)`，仅拒绝内层变量自乘 `none * none`，否则报 `.nonAffineProduct`），运行时实例化为 `BoolLIA` 并交给 `tieredLiaDecide1`。

### 形式化定理盒

> **Theorem E.1 (Symbolic Presburger Elimination, Integer Horizon Locality & Compiler Soundness).**  
> 1. **Single & Nested Constant-Coefficient Elimination** ([`LiaSymbolicElim.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean#L618-L678)):  
>    For every `p : QFIntFormula (Option V)` and `ν : V → Int`,
>    $$(\text{symbolicElimLia1 } p).\text{sat } \nu \iff \exists z \in \mathbb{Z},\ p.\text{sat } (\text{intExtend } \nu\ z).$$
>    And for $n$ nested integer quantifiers `p : QFIntFormula (IntBind V n)`,
>    $$(\text{symbolicElimLiaMany } n\ p).\text{sat } \nu \iff \text{IntExistsMany } n\ \nu\ (\lambda \rho.\ p.\text{sat } \rho).$$
> 2. **Integer Horizon Locality** ([`LiaCompiler.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean#L910-L955)):  
>    Let `τ : IntIndexedTrace σ`, `i : Fin τ.len`, `φ : IntFormula σ V`, `ν : V → Int`. If `φ.AllWellFormed`, `EventGuardedAdom φ`, and `IntFormula.horizon φ = (some dm, some dp)` with $0 \le dm$ and $0 \le dp$, then:
>    $$\text{sat } \tau\ i\ \nu\ \varphi \iff \text{sat } (\tau.\text{window } i\ dm\ dp\ hm\ hp)\ (\tau.\text{windowIndex } i\ dm\ dp\ hm\ hp)\ \nu\ \varphi.$$
> 3. **LIA Compiler Soundness** ([`LiaCompiler.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean#L1907-L1916)):  
>    For any `p : IntFormula σ V` accepted by `compileLIA p = .ok plan`, any `τ : IntIndexedTrace σ`, `i : Fin τ.len`, and valuation `ν : V → Int`, evaluating the trace-independent `LiaCTRAPlan` on the local window satisfies:
>    $$\text{evalLiaPlan plan } \tau\ i\ \nu = \text{true} \iff p.\text{sat } \tau\ i\ \nu.$$

> **范围与限制（Explicit Scope & Caveats）**：  
> - **符号消去 vs. 参数化矩阵边界**：`symbolicElimLia1` / `symbolicElimLiaMany` 及 `LiaQueryPlan` 要求所有算术表达式可编译为常系数仿射表达式 `ConstIntAffineExpr`；带外层变斜率（如 `u * z ≤ b`）仅受单绑定纯算术布尔矩阵 `ParametricLiaMatrix` 支持（其内部不允许再出现 `rel`、`tp`、时序算子或嵌套量词）。非线性自乘（`z * z`）会被静态拒绝（`.nonAffineProduct`）。  
> - **参考求值器语义**：`evalLiaPlan` / `evalLiaProgram` 在切片窗口上提供可执行的布尔参考语义；并行 `ScanTree` / 在线 `DualScan` / `HellyDeque` 的工作量与均摊复杂度界在 `CrvBlock4` 中证明。

---

## F. `CrvAudit.lean` 全库机械化清单（Mechanization Inventory）

### 1. 总体审计状态与工具链

- **Lean 版本**：`leanprover/lean4:v4.36.0`（见 [`lean-toolchain`](file:///home/heyang-li/research/Rv/formalization/crv-lean/lean-toolchain)）。
- **全库源码扫描统计**（统计对象为 `formalization/crv-lean/` 顶层及 `CrvBlock1`–`CrvBlock5` 子目录共 **42 个 `.lean` 文件**）：
  - **总代码行数（LOC）**：**14,823 行**；
  - **总定理数**：**677 条 `theorem` 声明**（其中 `616` 条行首为 `(private | protected )?theorem`，另有 `61` 条带 `@[simp]` 属性前缀的 `theorem`；全库无 `lemma` 关键字声明）；
  - **占位与信任隐患检查**：全库 `sorry` = **0**（唯一文本匹配为 [`CrvAudit.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvAudit.lean#L15) 的文档注释），`native_decide` = **0**，自定义 `axiom` = **0**。
- **内核公理审计（[`CrvAudit.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvAudit.lean#L98-L115)）**：
  - `CrvAudit` 对核心声明执行了 66 条显式 `#check`（覆盖 Block 1–5 全部核心定理），并运行 `Lean.collectAxioms` 遍历 `EventSequence`、`Logic`、`CrvBase`、`CrvBlock1`–`CrvBlock5` 中的全部 `.thmInfo`、`.defnInfo` 与 `.axiomInfo` 声明，强制要求依赖公理集仅限于 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`。
  - 已构建的编译追踪文件 `.lake/build/lib/lean/CrvAudit.trace`（构建时间戳 Dec 7 12:15）输出：
    > `CrvAudit axiom audit passed for 7327 local theorem/definition/axiom declarations.`  
    *(注：`AGENTS.md` 中记录的 `4,952` 条为加入 `CrvBlock5` 之前的旧快照数据；当前纳入 `CrvBlock5` 后的完整审计总量为 **7,327** 条本地定理/定义/公理声明。本次只读提取未重新执行 `lake build`。)*

### 2. 分模块代码行数与定理数总表

| 模块组 / 顶层文件 | 文件数 | LOC | `theorem` 总数（含 `@[simp]`） | 裸 `theorem` 数 | 核心形式化内容 |
|---|---:|---:|---:|---:|---|
| `EventSequence.lean` | 1 | 563 | 49 | 33 | 动态数据库与时间戳事件流基础模型 |
| `Logic.lean` | 1 | 743 | 19 | 17 | 实数算术一阶公式与有界度量时序逻辑语义 |
| `CrvBase.lean` | 1 | 286 | 17 | 6 | `Cost(work, span)` 代数、有理区间判定与基础设施 |
| `CrvBlock1/`（含入口） | 4 | 1,966 | 76 | 69 | `StrictBridge`、`HorizonLocality`、`DogwoodBridge`（保守扩展） |
| `CrvBlock2/`（含入口） | 4 | 744 | 54 | 44 | `SignSplit`、1D `HellyRQC`、`HellyComplexity`（$O(n)$/$O(\log n)$） |
| `CrvBlock3/`（含入口） | 15 | 3,951 | 167 | 160 | `SortedCells`、嵌套 `SymbolicNested`、时序 `compileLRA_sound` 与并行排序代价 |
| `CrvBlock4/`（含入口） | 9 | 2,765 | 160 | 158 | `DualScan`、`ScanTree`、`SinceQueue`/`SingleAnchor`、`HellyDeque`、`ExclCounts` |
| `CrvBlock5/`（含入口） | 6 | 3,690 | 135 | 129 | `LiaSignSplit`、`LiaHelly`、`LiaCutSampling`、`LiaSymbolicElim`、`LiaCompiler` |
| `CrvAudit.lean` | 1 | 115 | 0 | 0 | 全库 66 条标题定理 `#check` 与 7,327 条声明公理审计脚本 |
| **合计（Total）** | **42** | **14,823** | **677** | **616** | **0 `sorry` · 0 `native_decide` · 0 自定义 `axiom`** |

### 3. `CrvBlock5` 子模块逐文件明细

| 文件路径 | LOC | `theorem` 总数（含 `@[simp]`） | 裸 `theorem` 数 | 主要导出定理（及是否纳入 `CrvAudit`） |
|---|---:|---:|---:|---|
| [`CrvBlock5.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5.lean) | 13 | 0 | 0 | 聚合导出 `CrvBase`, `CrvBlock1`–`3` 及 Block 5 全部子模块 |
| [`CrvBlock5/LiaSignSplit.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSignSplit.lean) | 157 | 10 | 10 | `liaSignSplit_sound`（✓ `CrvAudit`）、`floorDivPos`/`ceilDivPos` 紧化引理 |
| [`CrvBlock5/LiaHelly.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaHelly.lean) | 294 | 13 | 13 | `liaHellyDecide_iff_exists`（✓）、`liaHelly_skips_E_when_wide`（✓） |
| [`CrvBlock5/LiaCutSampling.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCutSampling.lean) | 626 | 30 | 30 | `buildLiaSamples_nonempty`（✓）、`_length_le`（✓）、`_length_le_unit`（✓）、`_strictMono`（✓）、`mem_buildLiaSamples_of_mem`（✓）、`lia_rqc_complete`（✓）、`tieredLiaDecide1_sound`（✓） |
| [`CrvBlock5/LiaSymbolicElim.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaSymbolicElim.lean) | 682 | 26 | 22 | `symbolicElimLia1_sound`（✓ `CrvAudit`）、`symbolicElimLiaMany_sound`、`scaleFormula_sound` |
| [`CrvBlock5/LiaCompiler.lean`](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock5/LiaCompiler.lean) | 1,918 | 56 | 54 | `int_horizon_locality`、`tightenIntScopes_sound`、`compileLiaBody_sound`、`compileLIA_sound`（✓ `CrvAudit`） |
| **Block 5 小计** | **3,690** | **135** | **129** | **12 条核心定理显式列入 `CrvAudit.lean` 第 83–94 行** |

### 4. `CrvAudit.lean` 显式核验的 Block 1–5 标题定理清单

- **Block 1 (15 checks)**：`indexedTrace_iff_eventSequence_of_strict`, `CoreFormula.sat_rename`, `exR_disj`, `exR_conj_indep`, `exR_once`, `exR_eventually`, `exR_prev`, `exR_next`, `witness_localization`, `horizon_locality`, `past_only_prefix_invariance`, `watermark_stability`, `Dogwood.dogwood_safe_fragment_sound`, `Dogwood.open_tp_modes_diverge`, `Dogwood.exists_tp_modes_agree`.
- **Block 2 (8 checks)**：`signSplit_sound`, `signSplitBoundQ_sound`, `hellyDecideK_iff_exists`, `hellyDecideQ_iff_exists_real`, `hellyEvalWithCost_fst_eq`, `hellyEvalWithCost_work_le`, `hellyEvalWithCost_span_le`, `hellyEvalWithCost_skips_E_when_open`.
- **Block 3 (15 checks)**：`samplePointsQ_nonempty`, `samplePointsQ_length_le`, `samplePointsQ_strictMono`, `mem_samplePointsQ_of_mem`, `sorted_cell_sign_invariant`, `sorted_cell_rqc_complete_Q_to_R`, `QFLinearFormula.symbolicElim1_sound`, `QFLinearFormula.vsubstCandidates_length_le`, `QFLinearFormula.symbolicElimMany_sound`, `nested_example_m1`, `instantiateRel_sound`, `rel_example_m1`, `compileLRA_sound`, `compileLRA_sound_indexedTrace`, `sortedCell_cost_bound`.
- **Block 4 (16 checks)**：`parallelUntil_length`, `parallelSince_length`, `parallelUntil_correct`, `parallelSince_correct`, `parallelScan_merge_work_span`, `parallelScan_bsearch_work_span`, `sinceQueue_inv_preserved`, `sinceQueue_run_correct`, `sinceQueue_amortized_bound`, `singleAnchor_correct`, `singleAnchor_worstCase_O1`, `hellyDeque_inv_preserved`, `hellyDeque_step_correct`, `hellyDeque_step_correct_real`, `hellyDeque_amortized_bound`, `HellyDeque.exclCounts_work_le`.
- **Block 5 (12 checks)**：`liaSignSplit_sound`, `liaHellyDecide_iff_exists`, `liaHelly_skips_E_when_wide`, `buildLiaSamples_nonempty`, `buildLiaSamples_length_le`, `buildLiaSamples_length_le_unit`, `buildLiaSamples_strictMono`, `mem_buildLiaSamples_of_mem`, `lia_rqc_complete`, `tieredLiaDecide1_sound`, `QFIntFormula.symbolicElimLia1_sound`, `compileLIA_sound`.
