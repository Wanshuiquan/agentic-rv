# Lean 4 形式化提取报告（Block 2 & Block 3）：LRA 量词坍缩（RQC）与符号编译器

> **对应论文章节：** Section 3.1（静态良构性检查）& Section 4.1（分层量词坍缩编译器、一侧 NNF 虚拟替换与编译执行健全性）  
> **Lean 4 模块范围：** `CrvBlock2`（`SignSplit`, `HellyRQC`, `HellyComplexity`）与 `CrvBlock3`（`CompilerChecks`, `ScopeTightening`, `ParametricAtoms`, `ParametricMatrix`, `SortedCells`, `RankMerge`, `MergePartition`, `ParallelRootSort`, `SortedCellCost`, `SymbolicNested`, `RQCTiers`, `CompiledRuntime`, `RationalEncoding`, `CompilerSoundness`），并交叉核对 `CrvBlock1/StrictBridge.lean`、`CrvBlock1/HorizonLocality.lean`、`CrvAudit.lean` 及 [07-gpt-6.2-astra-lra-vsubst-review.md](file:///home/heyang-li/research/Rv/algorithm/07-gpt-6.2-astra-lra-vsubst-review.md)。  
> **审计基线：** 所有定理均通过 [CrvAudit.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvAudit.lean) 检查，仅依赖 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`，零 `sorry`、零自定义 `axiom`、零 `native_decide`。

---

## 总览：LRA 静态编译与分层量词坍缩流水线

在将带无限实数量词 $\exists x \in \mathbb{R}$ 与离散活跃域量词 $\exists_{\text{adom}} u$ 的时序策略 $\varphi$ 编译为无量词可执行计划时，Lean 形式化把整个管道拆成四个逐层验证的阶段：

1. **静态准入与作用域收紧（Static Checks & Scope Tightening）**：先拒绝无界时间视界、非法区间、未受事件守卫的活跃域变量及非线性乘积，再按白名单规则将 $\exists_{\text{adom}} / \exists_{\mathbb{R}}$ 尽可能向内推进以缩小量词管辖范围。
2. **Tier 1 / Tier 2（符号分裂 + 1D Helly 区间坍缩）**：当存在量词的管辖核展开为仿射原子或纯合取时，通过符号分裂（`SignSplit`）处理参数系数正负号与退化零系数分支，并将任意长度的窗口合取边界坍缩为单一最优下界 $L$、单一最优上界 $U$ 及排除集 $E$；仅当区间退化为闭单点 $[l, l]$ 时才需扫描 $E$。
3. **Tier 3（参数化根提取 + 有序胞腔采样 / 一侧 NNF 虚拟替换）**：
   - 当核中只剩单个实变量且参数已实例化为有理数时（含否定、析取或时间关系实例化后的复杂布尔组合），使用 `SortedCells` 与并行归并排序（`ParallelRootSort` / `RankMerge`）生成至多 $2|R|+1$ 个采样点。
   - 当存在**未消去的外层自由参数**（如嵌套量词 $\exists x \exists z$ 或未展开矩阵）时，无法在编译期排序未知参数表达的根；`SymbolicNested.lean` 采用**一侧 NNF Loos–Weispfenning 虚拟替换**，将 Libkin §1.6.4 的 $\Theta(k^2)$ 成对中点构造替换为至多 $k+1$ 个单侧候选项（`negInf`、`exact(t)`、`after(t)`）。
4. **端到端理性迹编译与执行（Compilation & Execution Soundness）**：通过 `compileLRA` 生成带有限双侧视界 $(d_m, d_p)$ 的 `CTRAPlan`，在窗口切片迹 `τ.window` 上运行 `evalPlan`，并严格证明其与真实实数语义 `CoreFormula.sat` 的充要等价性。

---

## A. 静态编译器检查与作用域收紧（Static Compiler Checks & Scope Tightening）

### A.1 静态良构性检查（`CompilerChecks.lean` & `CompilerSoundness.lean`）

**核心直觉：** 运行时监控器只能在有限滑动窗口上工作，且有理数/仿射编译器无法消去两个未知实变量相乘的非线性项（如 $x \cdot y$）。因此编译器前端 `compileLRA` 必须在编译期一票否决四类危险公式（对应 [CompilerSoundness.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompilerSoundness.lean#L20-L25) 中的 `CompileError`）：

| `CompileError` 构造子 | 静态检查函数（Lean 4） | 对应语义谓词 / 拒斥条件 |
|---|---|---|
| `.malformedInterval` | `wellFormedQ p` ([CompilerChecks.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompilerChecks.lean#L120-L128)) 及 `0 ≤ dm ∧ 0 ≤ dp` | 检查所有时序区间非负且非空（`intervalWellFormedQ` 要求 `0 ≤ I.left`，且若 `I.right = .finite u` 则 `I.left < u` 或闭单点 `I.left = u` 且两端均 `.closed`） |
| `.unguardedAdom` | `guardedAdomQ p` ([CompilerChecks.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompilerChecks.lean#L169-L175)) | 检查每个 `exAdom q` 的绑定变量 `none` 必出现在 `bindsWhere Option.isNone q` 中（即受正关系原子保护，而非仅出现在否定或算术原子中） |
| `.unboundedHorizon` | `horizon p` ([HorizonLocality.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock1/HorizonLocality.lean#L71-L97)) | 若 `horizon p` 返回的过去视界或未来视界不是 `(some dm, some dp)`（即含无界算子 `[a, ∞)`），则拒绝 |
| `.nonAffineProduct` | `compileProgram p` ([CompilerSoundness.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompilerSoundness.lean#L83-L99)) | 若既无法由 `compileBody` 线性化为常量系数仿射表达式（`compileAffineExpr` 要求乘法至少一侧为封闭有理表达式 `polyConstant`），又不在裸 `exR` 单层参数矩阵分支 `compileParametricMatrix` 内，则拒绝 |

> **Lemma A.1 (Computable Static Check Equivalence).**  
> *For every core formula $p : \mathrm{CoreFormula}\ \sigma\ V$ and interval $I : \mathrm{Interval}$:*
> 1. $\mathrm{intervalWellFormedQ}\ I = \mathrm{true} \iff I.\mathrm{WellFormed}$.  
> 2. $\mathrm{wellFormedQ}\ p = \mathrm{true} \iff p.\mathrm{AllWellFormed}$.  
> 3. *(Assuming `[DecidableEq V]`)* $\mathrm{guardedAdomQ}\ p = \mathrm{true} \iff \mathrm{EventGuardedAdom}\ p$.  
> 4. *If $\mathrm{compileAffineExpr}\ e = \mathrm{some}\ a$, then $a.\mathrm{eval}\ \nu = e.\mathrm{eval}\ \nu$ for all $\nu : V \to \mathbb{R}$; similarly, $\mathrm{compileAffineAtom}\ \alpha = \mathrm{some}\ a' \implies (a'.\mathrm{eval}\ \nu \iff \alpha.\mathrm{eval}\ \nu)$.*  
> *(Lean 4: [CompilerChecks.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompilerChecks.lean#L42-L189): `compileAffineExpr_sound`, `compileAffineAtom_sound`, `intervalWellFormedQ_iff`, `wellFormedQ_iff`, `guardedAdomQ_iff`)*

**注意事项与边界（Caveats）：**
* `compileAffineExpr` 要求乘法节点 `mul a b` 至少一侧通过 `polyConstant` 静态求值为闭有理数 $q \in \mathbb{Q}$（即线性常系数仿射，生成 `ConstAffineExpr`）。
* 在 `compileProgram` 中，对于无法整体转成 `QueryPlan` 的情况，`compileProgram` 会穿过布尔连接词、时序算子与 `exAdom` 上下文继续递归，直到抵达 `.exR body` 且 `body` 为无时序纯算术矩阵时调用 `compileParametricMatrix`（[ParametricMatrix.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/ParametricMatrix.lean#L34-L46)），此时允许形如 $p(\vec{u}) \cdot z$ 的参数斜率（由外层时序/`exAdom` 上下文或环境 $\nu$ 供应具体外层参数，仅要求乘法至少一侧独立于当前绑定变量 `none`）。而一旦在外层无具体值或存在未知量之间非线性相乘时，`compileProgram` 返回 `none` 并由 `compileLRA` 报 `.nonAffineProduct`。
* 注意 `compileLRA` 产出的 `CTRAPlan` 是**迹无关的编译计划**，内部仍保留 `.project` 与 `.parametric` 节点；它们在运行时对实例化后的有理矩阵执行无 SMT 的精确 RQC / 虚拟替换（`evalPlan` 接受 `RationalIndexedTrace` 与 $\nu : V \to \mathbb{Q}$，`evalPlanOnIndexedTrace` 要求 `rationalTrace τ` 与 $\nu : V \to \mathbb{Q}$，而底层量词见证仍取遍整个 $\mathbb{R}$）。

---

### A.2 白名单量词作用域收紧（`ScopeTightening.lean` & `StrictBridge.lean`）

**核心直觉：** 存在量词 $\exists x \in \mathbb{R}$ 管辖的范围越宽，后续窗口展开的联合边界就越复杂。例如 $\exists x.\ (\text{TenantOk}(u) \land \blacklozenge_I (l < x))$ 中，$x$ 根本没在 $\text{TenantOk}(u)$ 里出现，且存在量词可以穿过析取 $\lor$、单目存在型过去/未来算子（$\blacklozenge_I, \Diamond_I, \bullet_I, \circ_I$）。`tightenRealScopes` 按严格的白名单递归向内推，且利用带正确性证书的降维函数 `lowerCore` / `lowerSome`（构造 `{q : CoreFormula σ V // q.rename some = p}`）保证**绝对不发生变量捕获（capture-safe）**。

> **Theorem A.2 (Whitelist Quantifier Pushing & Scope Tightening Soundness).**  
> *For every indexed trace $\tau$, index $i : \mathrm{Fin}\ \tau.\mathrm{len}$, valuation $\nu : V \to \mathbb{R}$, interval $I$, and formulas $\varphi, \psi$:*  
> *1. Basic whitelist equivalences ([CrvBlock1/StrictBridge.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock1/StrictBridge.lean#L120-L185)):*
> $$\begin{aligned}
> \mathrm{exR\_disj}:&\quad \exists x. (\varphi(x) \lor \psi(x)) \iff (\exists x.\varphi(x)) \lor (\exists x.\psi(x)) \\
> \mathrm{exR\_conj\_indep}:&\quad \exists x. (\varphi_{\text{indep}} \land \psi(x)) \iff \varphi_{\text{indep}} \land (\exists x.\psi(x)) \\
> \mathrm{exR\_once}:&\quad \exists x.\ \blacklozenge_I \varphi(x) \iff \blacklozenge_I (\exists x.\varphi(x)) \\
> \mathrm{exR\_eventually}:&\quad \exists x.\ \Diamond_I \varphi(x) \iff \Diamond_I (\exists x.\varphi(x)) \\
> \mathrm{exR\_prev}:&\quad \exists x.\ \bullet_I \varphi(x) \iff \bullet_I (\exists x.\varphi(x)) \\
> \mathrm{exR\_next}:&\quad \exists x.\ \circ_I \varphi(x) \iff \circ_I (\exists x.\varphi(x))
> \end{aligned}$$
> *2. Global pass soundness ([ScopeTightening.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/ScopeTightening.lean#L212-L255)):*
> $$\mathrm{sat}\ \tau\ i\ \nu\ (\mathrm{pushReal}\ p) \iff \mathrm{sat}\ \tau\ i\ \nu\ (\mathrm{.exR}\ p), \qquad \mathrm{sat}\ \tau\ i\ \nu\ (\mathrm{tightenRealScopes}\ p) \iff \mathrm{sat}\ \tau\ i\ \nu\ p.$$

**显式白名单限制（Caveats）：**
* `pushRealStep` **仅**对 `disj`、左合取支 `lowerSome p = some p'` 成功的 `conj`、以及四个单目存在型时序算子（`once`, `eventually`, `prev`, `next`）下推；
* 它**特意保留不推** `neg`（$\exists x. \neg \varphi(x) \not\equiv \neg \exists x. \varphi(x)$）、`since` / `until`（因为 `since` 要求单个共享证人 $x$ 同时满足过去所有中间步与锚点步，不可分配进时序算子）、`exAdom` / `exR`（嵌套量化不重排）、以及左支依赖 $x$ 的 `conj`（否则强行分配将破坏共享证人语义）。
* 燃料函数 `pushRealFuel (pushDepth p) p` 通过结构深度 `pushDepth` 保证终止与全覆盖。

---

## B. Tier 1 与 Tier 2：符号分裂与 1D Helly 窗口坍缩（`CrvBlock2`）

### B.1 Tier 1 仿射等式守卫与零系数退化处理

**核心直觉：** 面对一条关于未知实数 $z$ 的仿射约束 $A \cdot z \bowtie B$，最危险的边界情况不是正负号，而是运行时参数恰好让斜率退化为 $A = 0$。此时绝对不能做除法 $B/A$！如果 $A = 0$，约束 $0 \bowtie B$ 已经与 $z$ 无关，必须立即转化为一个纯布尔守卫（`.guard (decide (op.eval 0 B))`）；而当 $A \neq 0$ 且算符为 `=`（Tier 1 等式代换）时，$z$ 被唯一锁死为 $B/A$。

在 Lean 4 形式化中，这一逻辑体现在两处互补结构中：
1. **运行时有理数分裂（[SignSplit.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock2/SignSplit.lean#L101-L119) + [RQCTiers.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/RQCTiers.lean#L29-L48)）**：`signSplitBoundQ A B op` 在 $A = 0$ 时直接返回 `.guard (decide (op.eval 0 B))`；当 $A \neq 0$ 且 `op = .eq` 时，`boundOf (.bound .eq q)` 生成双侧闭界 `lowers := [.finite q false], uppers := [.finite q false]`（即闭单点 $[q, q]$）。
2. **符号矩阵级直接处理（[SymbolicNested.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/SymbolicNested.lean#L279-L291)）**：`normAtom1D` 在系数差 $k = 0$ 时直接折叠为与绑定变量无关的 `.free (.cmp effOp xl.2 xr.2)`；当 $k \neq 0$ 且 `θ = .eq` 时，唯一局部障碍为 `.exact t`，无需除以运行时变量（因 $k \in \mathbb{Q}$ 为编译期常量有理数）。
*(注：Rust 编译器在此基础上进一步对顶层含单条受保护等式 $az = b$ 的公式走了零额外分配的 Tier 1 显式代换快速路径，见 [07-gpt-6.2-astra-lra-vsubst-review.md](file:///home/heyang-li/research/Rv/algorithm/07-gpt-6.2-astra-lra-vsubst-review.md#L50)。)*

---

### B.2 运行时符号分裂（`SignSplit.lean`）

**核心直觉：** 除数 $A$ 为正时不等号不变向，$A$ 为负时不等号反向（`CmpOp.rev`：`<` ↔ `>`，`≤` ↔ `≥`，`=` / `≠` 自反）；同时为支持下文的 NNF 化，还需要比较算符取反（`CmpOp.neg`：`=` ↔ `≠`，`<` ↔ `≥`，`≤` ↔ `>`）。

> **Theorem B.1 (Sign-Splitting Normalization & Comparison Negation).**  
> *1. (`CmpOp.eval_neg`, [SignSplit.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock2/SignSplit.lean#L56-L59)): Over any `[LinearOrder α]`, for every `op : CmpOp` and $x, y : \alpha$,*
> $$(op.\mathrm{neg}).\mathrm{eval}\ x\ y \iff \neg\ op.\mathrm{eval}\ x\ y.$$
> *2. (`signSplit_sound`, [SignSplit.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock2/SignSplit.lean#L78-L88)): Over any `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`, defining*
> $$\mathrm{signSplitEval}\ A\ B\ op\ z := \begin{cases} op.\mathrm{eval}\ z\ (B/A) & \text{if } 0 < A, \\ op.\mathrm{eval}\ 0\ B & \text{if } A = 0, \\ (op.\mathrm{rev}).\mathrm{eval}\ z\ (B/A) & \text{otherwise } (A < 0), \end{cases}$$
> *we have $\mathrm{signSplitEval}\ A\ B\ op\ z \iff op.\mathrm{eval}\ (A * z)\ B$.*  
> *3. (`signSplitBoundQ_sound`, [SignSplit.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock2/SignSplit.lean#L107-L119)): For rational coefficients $A, B \in \mathbb{Q}$ and any real witness $z \in \mathbb{R}$,*
> $$(\mathrm{signSplitBoundQ}\ A\ B\ op).\mathrm{holds}\ z \iff op.\mathrm{eval}\ ((A : \mathbb{R}) * z)\ (B : \mathbb{R}).$$

**前提假定（Hypotheses）：** 注意 `CmpOp.eval` 仅要求 `[LT α] [LE α]`，而 `CmpOp.eval_neg` 必须依赖全序公理 `[LinearOrder α]`（需要 `not_lt` 与 `not_le` 补关系）；`signSplit_sound` 依赖 `[Field K] [LinearOrder K] [IsStrictOrderedRing K]` 以保证正负乘除法单调性。

---

### B.3 1D Helly 窗口区间与排除点坍缩（`HellyRQC.lean` & `HellyComplexity.lean`）

**核心直觉：** 当滑动窗口内的所有约束都是关于同一个 $z \in \mathbb{R}$ 的合取时，任何数量的 $z > l_i / z \ge l_i$ 下界只需保留**最紧的唯一最大下界** $L = \max_i (l_i, s_i)$，任何数量的上界只需保留**最紧的唯一最小上界** $U = \min_j (u_j, s'_j)$。如果两端点数值相等（$l = u$），严格不等号比非严格不等号更紧——即在相同数值上，下界 `(l, true)` 大于 `(l, false)`，而上界 `(u, true)` 小于 `(u, false)`。

最妙的是排除点列表 $E$（来自 $z \neq e$）：在稠密有序域（如 $\mathbb{R}$ 或 $\mathbb{Q}$）中，**任何非空开区间 $(l, u)$（哪怕被挖掉有限个孤立点 $E$）永远还剩下无穷多个合法点！** 因此：
* 只要区间不是闭单点（即 $L = -\infty$、$U = +\infty$ 或 $l < u$），**根本不需要扫描 $E$**，答案直接是 `true`；
* 只有当区间坍缩成**闭单点 $[l, l]$**（`l = u` 且 `ls = false ∧ us = false`）时，才检查 `!E.contains l`。

> **Theorem B.2 (1D Helly Interval + Exclusion Collapse & Real Witness Bridge).**  
> *Let `LowerBound K` be ordered lexicographically with `negInf < finite a false < finite a true` (`leLower_finite`: $a < b \lor (a = b \land s_a \le s_b)$) and `UpperBound K` with `finite a true < finite a false < posInf` (`leUpper_finite`: $a < b \lor (a = b \land s_b \le s_a)$).*  
> *1. (`hellyDecideK_iff_exists`, [HellyRQC.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock2/HellyRQC.lean#L270-L277)): Over `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`,*
> $$\mathrm{hellyDecideK}\ \mathrm{guards}\ L\ U\ E = \mathrm{true} \iff (\mathrm{guards} = \mathrm{true} \land \exists z : K,\ \mathrm{satisfiesConj}\ K\ L\ U\ E\ z).$$
> *2. (`hellyDecideQ_iff_exists_real`, [HellyRQC.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock2/HellyRQC.lean#L335-L348)): Deciding over rational inputs `L : List (LowerBound ℚ)`, `U : List (UpperBound ℚ)`, `E : List ℚ` is equivalent to real satisfiability over $\mathbb{R}$:*
> $$\mathrm{hellyDecideQ}\ \mathrm{guards}\ L\ U\ E = \mathrm{true} \iff \big(\mathrm{guards} = \mathrm{true} \land \exists z : \mathbb{R},\ \mathrm{satisfiesConjR}\ (L.\mathrm{map}\ \mathrm{castLower})\ (U.\mathrm{map}\ \mathrm{castUpper})\ (E.\mathrm{map}\ (\uparrow))\ z\big).$$

> **Theorem B.3 (Balanced Parallel Cost & Lazy Exclusion Scan).**  
> *For `hellyEvalWithCost G0 L U E` built from balanced binary `treeReduce` trees ([HellyComplexity.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock2/HellyComplexity.lean#L194-L263)):*  
> *1. Correctness (`hellyEvalWithCost_fst_eq`):* $(\mathrm{hellyEvalWithCost}\ G_0\ L\ U\ E).1 = \mathrm{hellyDecideQ}\ (G_0.\mathrm{all}\ \mathrm{id})\ L\ U\ E$.  
> *2. Work bound (`hellyEvalWithCost_work_le`):*
> $$\mathrm{work} \le 4 \cdot (|G_0| + |L| + |U| + |E| + 1).$$
> *3. Span bound (`hellyEvalWithCost_span_le`):*
> $$\mathrm{span} \le 4 \cdot (\lceil \log_2(|G_0| + |L| + |U| + |E| + 2) \rceil + 1).$$
> *4. Exclusion-scan skip on non-singleton intervals (`hellyEvalWithCost_skips_E_when_open`):* If $L.\mathrm{foldl}\ \mathrm{maxLower}\ .\mathrm{negInf} = .\mathrm{negInf}$, or $U.\mathrm{foldl}\ \mathrm{minUpper}\ .\mathrm{posInf} = .\mathrm{posInf}$, or they reduce to `.finite l ls` and `.finite u us` with $l < u$, then for **any** two exclusion lists $E, E' : \mathrm{List}\ \mathbb{Q}$,
> $$(\mathrm{hellyEvalWithCost}\ G_0\ L\ U\ E).2.\mathrm{work} = (\mathrm{hellyEvalWithCost}\ G_0\ L\ U\ E').2.\mathrm{work}$$
> *(即：排除列表扫描**仅可能**在守卫全过且交集坍缩为闭单点 $[l, l]$ 时触发；实际 `boundsWithCost` 仅当 `L = .finite l false`、`U = .finite u false` 且 `l = u` 时才对 `E` 调用 `treeReduce`)。*

**证明关键与前提：** `hellyDecideK_iff_exists` 依赖于构造性辅助引理 `exists_between_avoiding`，在任意稠密有序域 $K$ 上将左端点推过所有满足 $e < u$ 的排除点后再取中点，保证开区间内永远能找到避开有限列表 $E$ 的见证。在 `HellyComplexity.lean` 中，由于 `boundsWithCost` 在非闭单点情形不调用 `treeReduce` 扫描 `E`（仅花费 `Cost.step 4 4`），故工作量与 $|E|$ 完全无关。

---

## C. Tier 3：参数化边界提取、有序胞腔采样与一侧 NNF 虚拟替换（`CrvBlock3`）

当量词内部包含析取 $\lor$、否定 $\neg$、时间算子实例化展开后的多子句组合，或存在未固定的外层自由参数时，单靠 1D Helly 区间上下界不再够用。`CrvBlock3` 针对“参数已绑定（Runtime 1D 有理数矩阵）”和“含自由外层参数（Symbolic Nested / Compile-Time）”两种场景分别给出了形式化完备方案。

### C.1 参数化边界提取（`ParametricAtoms.lean` & `ParametricMatrix.lean`）

**核心直觉：** 针对单层 $\exists z.\ \psi(\vec{u}, z)$（其中 $\psi$ 是不含时序算子的布尔算术矩阵，但允许外层参数 $\vec{u}$ 以任意多项式系数出现，如 $u_1 \cdot z + u_2 \le u_3$），`decompose` 在编译期将任意 `RV.Poly (Option V)` 拆解为关于当前变量 `none` 的斜率与截距 `{ slope : Option (Poly V), intercept : Poly V }`。

> **Theorem C.1 (Parametric Atom & Matrix Compilation Soundness).**  
> *1. (`decompose_sound`, [ParametricAtoms.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/ParametricAtoms.lean#L56-L87)): If $\mathrm{decompose}\ p = \mathrm{some}\ s$, then for all $\nu : V \to \mathbb{R}$ and $z : \mathbb{R}$,*
> $$p.\mathrm{eval}\ (\mathrm{extend}\ \nu\ z) = (s.\mathrm{slope}.\mathrm{map}\ (\mathrm{eval}\ \nu)).\mathrm{getD}\ 0 \cdot z + s.\mathrm{intercept}.\mathrm{eval}\ \nu.$$
> *2. (`compileParamAtom_sound` & `ParametricAtom.instantiate_sound`, [ParametricAtoms.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/ParametricAtoms.lean#L160-L169)): For `pa ← compileParamAtom a`, $a.\mathrm{eval}\ (\mathrm{extend}\ \nu\ z) \iff \mathrm{pa}.\mathrm{holds}\ \nu\ z$, and instantiating parameters with $\nu_{\mathbb{Q}} : V \to \mathbb{Q}$ yields a `LinearAtom1D ℚ` whose real evaluation equals `pa.holds (fun v => (ν_Q v : ℝ)) z`.*  
> *3. (`compileParametricMatrix_sound`, [ParametricMatrix.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/ParametricMatrix.lean#L48-L69)): For a trace-free core formula $p$ accepted by `compileParametricMatrix`, instantiating its `ParametricMatrix` with $\nu_{\mathbb{Q}}$ produces a `BoolLRA ℚ V` satisfying*
> $$(\mathrm{ParametricMatrix.instantiate}\ \nu_{\mathbb{Q}}\ q).\mathrm{evalR}\ z \iff p.\mathrm{sat}\ \tau\ i\ (\mathrm{extend}\ (\mathrm{fun}\ v \Rightarrow (\nu_{\mathbb{Q}}\ v : \mathbb{R}))\ z).$$

---

### C.2 运行时 1D 有序胞腔采样与并行排序归并代价

**核心直觉：** 一旦所有外层参数都已确定为有理数，公式退化为 `BoolLRA ℚ V`。每个斜率非零的原子 $A_j z \bowtie B_j$ 最多切出 1 个有理数根 $r_j = B_j / A_j$。将所有根去重排序成 $r_1 < r_2 < \dots < r_s$ 后，整条实轴被切成 $s$ 个点胞腔 $\{r_k\}$ 和 $s+1$ 个开区间胞腔 $(-\infty, r_1), (r_1, r_2), \dots, (r_s, +\infty)$。同一胞腔内任意两个实数对所有根 $r_k$ 具有完全相同的严格偏序（`<` 与 `>`），因此**所有原子（包括 $=$ 和 $\neq$）的真值在每个胞腔内恒定不变**！只需在每个胞腔取 1 个有理数代表点（$r_1 - 1$, $r_k$, $(r_k + r_{k+1})/2$, $r_s + 1$，空根集取 $[0]$），共 $2s + 1 \le 2|R| + 1$ 个测试点。

> **Theorem C.2 (Sorted-Cell Sampling Soundness, Completeness & Properties, `SortedCells.lean`).**  
> *For `samplePointsQ rs := samplePointsK (sortDedup rs)` over `rs : List ℚ` ([SortedCells.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/SortedCells.lean#L350-L471)):*  
> *1. Structural properties:*  
>   - `samplePointsQ_nonempty`: $\mathrm{samplePointsQ}\ rs \neq []$.  
>   - `samplePointsQ_length_le`: $(\mathrm{samplePointsQ}\ rs).\mathrm{length} \le 2 \cdot rs.\mathrm{length} + 1$ (exact length is $2 \cdot (\mathrm{sortDedup}\ rs).\mathrm{length} + 1$).  
>   - `samplePointsQ_strictMono`: $(\mathrm{samplePointsQ}\ rs).\mathrm{Pairwise}\ (\cdot < \cdot)$.  
>   - `mem_samplePointsQ_of_mem`: $r \in rs \implies r \in \mathrm{samplePointsQ}\ rs$.  
> *2. Cell sign invariance (`sorted_cell_sign_invariant`): Over any ordered field $K$, if $(a.A \neq 0 \to a.B / a.A \in rs)$ and $x, y$ lie in the same cell relative to $rs$ ($\forall r \in rs,\ (x < r \iff y < r) \land (r < x \iff r < y)$), then $a.\mathrm{eval}\ x \iff a.\mathrm{eval}\ y$.*  
> *3. Completeness from $\mathbb{Q}$ samples to $\mathbb{R}$ witnesses (`sorted_cell_rqc_complete_Q_to_R`):*
> $$(\exists z : \mathbb{R},\ \mathrm{evalBoolLRAR}\ p.\mathrm{cast}\ z) \iff (\mathrm{samplePointsQ}\ (p.\mathrm{rootsOf})).\mathrm{any}\ (p.\mathrm{evalBoolLRAQ}) = \mathrm{true}.$$

**并行根排序与胞腔求值代价模型（`ParallelRootSort.lean`, `MergePartition.lean`, `RankMerge.lean`, `SortedCellCost.lean`）：**  
为了证明 Tier 3 在批处理/多核上的可并行性，Lean 在独立位置索引信道上形式化了基于**协同秩二分查找（Co-Rank Binary Search, `firstTrue` / `rankMerge`）**的并行归并排序 `parallelRootSort`，以及去重稀疏采样树 `sortedCellEvalWithCost`（相等相邻根仅由首根及跨距生成采样点，`evalLane`）：

> **Theorem C.3 (Parallel Root-Sort & Sorted-Cell Circuit Cost Bounds).**  
> *1. Binary co-rank search (`firstTrueWithProbes_snd`, [ParallelRootSort.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/ParallelRootSort.lean#L129-L130)):* $\le \lceil \log_2(n + 1) \rceil$ probes; merge splitting proved via `merge_eq_merge_take_append_merge_drop` ([MergePartition.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/MergePartition.lean#L12-L41)).  
> *2. Parallel root sort (`parallelRootSort_fst` & `parallelRootSort_cost`, [RankMerge.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/RankMerge.lean#L370-L393)):* Sorts any `xs : Array ℚ` identically to `mergeSort`, with $c = 20$ such that
> $$\mathrm{work} \le 20 \cdot |\mathrm{xs}| \cdot (\lceil \log_2(|\mathrm{xs}| + 2) \rceil + 1)^2, \qquad \mathrm{span} \le 20 \cdot (\lceil \log_2(|\mathrm{xs}| + 2) \rceil + 1)^2.$$
> *3. Sorted-cell evaluation circuit (`sortedCellEvalWithCost_fst` & `sortedCell_cost_bound`, [SortedCellCost.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/SortedCellCost.lean#L277-L319)):* For input circuit with $p = \mathrm{nodeCount}$, depth $d = \mathrm{depth}$, $m = |\mathrm{boundaries}|$, and $s = |\mathrm{sortDedup}\ \mathrm{boundaries}| \le m$, $(\mathrm{sortedCellEvalWithCost}\ \mathrm{input}).1$ equals `(samplePointsQ rootsOf).any (evalBoolLRAQ matrix)` and with $c = 40$:
> $$\mathrm{work} \le 40 \cdot \Big(m \cdot (\lceil \log_2(m+2) \rceil + 1)^2 + (2s + 1) p + 1\Big),$$
> $$\mathrm{span} \le 40 \cdot \Big((\lceil \log_2(m+2) \rceil + 1)^2 + d + \lceil \log_2(s+2) \rceil + 1\Big).$$

---

### C.3 一侧 NNF Loos–Weispfenning 虚拟替换（`SymbolicNested.lean`）

**核心直觉（为什么放弃 $\Theta(k^2)$ 成对中点）：**  
当存在嵌套量词 $\exists x \exists z.\ \varphi(x, z)$ 时，在消去内层 $z$ 的瞬间，外层变量 $x$ 的取值还未知，因此无法排序 $z$ 的依赖边界 $t_1(x), \dots, t_k(x)$。传统教材（如 Libkin *Finite Model Theory and its Applications*, §1.6.4）在无法排序时，只能暴力生成 $k$ 个边界点加所有 $\binom{k}{2}$ 个两两中点 $(t_i + t_j)/2$ 与上下偏移，导致单步消除就产生 $\Theta(k^2)$ 个分支。

`SymbolicNested.lean` 实现了经过 `gpt-6.2-astra` 严格审校的**一侧 NNF Loos–Weispfenning 虚拟替换（One-Sided NNF Virtual Substitution）**：
1. **双极性 NNF 标准化（`normNNF`）**：先把矩阵中的所有否定 $\neg$ 推到原子层（`CmpOp.neg`），同时用 `split` 拆分每个仿射原子相对于当前绑定变量 `none` 的斜率 $k \in \mathbb{Q}$：
   - 若 $k = 0$，转化为不含绑定变量的 `.free` 原子（不计入 $z$-依赖原子数）；
   - 若 $k \neq 0$，按 $k$ 的正负号归一化为 `.unit θ t`（表示 $z\ \theta\ t(\vec{u})$，其中 $t(\vec{u}) = (r_2 - l_2) / k$ 为外层环境变量的仿射表达式）。
   - 整个过程总节点数严格不增，且依赖原子出现次数满足 `zDepAtomCount_le_atomCount`（[SymbolicNested.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/SymbolicNested.lean#L410-L422)）。
2. **一侧障碍物收集（单调性核心洞察）**：因为 NNF 核 `q : NormNNF V` 中只含 $\land$ 和 $\lor$（**全正单调**），对于任意满足 $q(\nu, z_0)$ 的实见证 $z_0 \in \mathbb{R}$，我们把 $z_0$ 持续向左推，直到触及某个**阻碍继续左移的活跃下界障碍物（`actObstacles`）**：
   - 上界原子 $z < t$、$z \le t$ 在 $z$ 变小时**只可能由假变真或保持真**，永远不阻止向左移动——因此**绝对不产生候选点**！
   - 只有下界或等式障碍物会产生一侧候选 `LraVTerm`：
     - $z = t$、$z \ge t$ $\implies$ `.exact t`（若取到它就停在 $t(\nu)$ 处）；
     - $z > t$、$z \neq t$ $\implies$ `.after t`（若受它阻挡就停在紧贴 $t(\nu)$ 右侧的无穷小间隙 $t(\nu) + \varepsilon$ 处）；
     - 若没有任何障碍物在 $z_0$ 左侧（`actObstacles ν z₀ = []`），则一直推到负无穷开端 $\implies$ `.negInf`。
   - 若同一点 $t_1(\nu) = t_2(\nu)$ 同时出现 `.exact` 和 `.after`（由 $z \neq t_2$ 与 $z \ge t_1$ 重合导致），`exists_best_obstacle` 严格规定**`isExact = false`（`.after`）优先于 `isExact = true`（`.exact`）**，从而保证不会踩中排除点！
3. **无 $\varepsilon$ / $-\infty$ 语法污点的虚拟替换表（`vsubstTerm`）**：`negInf` 与 `after b` 不向 AST 引入无穷小符号 $\varepsilon$，直接按如下规则将每个 `.unit θ t` 重写为普通 `QFLinearFormula V`：
   - `vsubstAtomNegInf`: `<, ≤, ≠` $\mapsto \top$（`verum`）；`>, ≥, =` $\mapsto \bot$（`falsum`）。
   - `vsubstAtomExact b`: `θ` $\mapsto \mathrm{cmp}\ \theta\ b\ t$。
   - `vsubstAtomAfter b`: `=` $\mapsto \bot$；`≠` $\mapsto \top$；`<, ≤` $\mapsto b < t$；`>, ≥` $\mapsto b \ge t$。

> **Theorem C.4 (One-Sided NNF Virtual Substitution: Candidate Bound & Soundness/Completeness).**  
> *For any quantifier-free affine matrix $p : \mathrm{QFLinearFormula}\ (\mathrm{Option}\ V)$ with normalized NNF $q = \mathrm{normNNF}\ \mathrm{true}\ p$ having $k = q.\mathrm{zDepAtomCount} \le p.\mathrm{atomCount}$ dependent atom occurrences ([SymbolicNested.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/SymbolicNested.lean#L465-L488), [L860-L900]):*  
> *1. Linear candidate bound (`vsubstCandidates_length_le` & `vsubstCandidates_length_le_atomCount`):*
> $$|\mathrm{vsubstCandidates}\ q| \le q.\mathrm{zDepAtomCount} + 1 \le p.\mathrm{atomCount} + 1.$$
> *2. Single-binder equivalence (`symbolicElim1_sound`): For every valuation $\nu : V \to \mathbb{R}$,*
> $$(\exists z : \mathbb{R},\ \mathrm{sat}\ (\mathrm{extend}\ \nu\ z)\ p) \iff \mathrm{sat}\ \nu\ (\mathrm{symbolicElim1}\ p).$$
> *3. Multi-binder iterated equivalence (`symbolicElimMany_sound`): For $n$ nested real binders over `Bind V n`,*
> $$\mathrm{ExistsMany}\ n\ \nu\ (\mathrm{fun}\ \rho \Rightarrow \mathrm{sat}\ \rho\ p) \iff \mathrm{sat}\ \nu\ (\mathrm{symbolicElimMany}\ n\ p).$$

**重要限制与复杂度边界声明（Explicit Caveats, 对齐 [07-gpt-6.2-astra-lra-vsubst-review.md](file:///home/heyang-li/research/Rv/algorithm/07-gpt-6.2-astra-lra-vsubst-review.md)）：**
1. **单步 vs 嵌套膨胀边界：** $\le k + 1$ 界严格针对**单次投影（一个 NNF 核）的候选数**。由于每个分支都会复制一份 $m$ 个原子的骨架（做变量替换），单步投影生成的**输出原子出现总数**为 $O((k+1)m)$；若对 $d$ 个嵌套实量词连续迭代 `symbolicElimMany`，最坏情况每层乘以 $O(k+1)$，理论最坏原子数仍可能呈 $m^{2^d}$ 式增长。去掉 $\binom{k}{2}$ 中点带来的核心收益是把单步扇出从 $\Theta(k^2)$ 压到 $\le k+1$，且消除了中点除法引入的分母位宽翻倍源。
2. **全边界间隙见证与 `(kind, term)` 分离：** 证明 `exists_vsubstCandidate_of_sat`（[SymbolicNested.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/SymbolicNested.lean#L814-L854)）在取 `.after bstar` 间隙见证 `z₁` 时，**必须**将 `q.allBoundaries` 中的**所有**边界（包括未生成候选的上界 `<, ≤`）都纳入 `exists_gt_in_gap` 约束中，否则 $0 < z \land z < u$ 的见证可能越过 $u$。同时在 Rust 去重时必须按 `(exact, term)` 与 `(after, term)` 严格分桶（不能只按 `term` 去重），防止诸如 $z \ge a \land ((u = 0 \land z \le a) \lor (u \neq 0 \land z \neq a))$ 在不同外层赋值下分别依赖 `exact(a)` 与 `after(a)`。
3. **Lean 可计算性与无 `[DecidableEq V]`：** 为保持 `symbolicElim1` 对任意变量类型 `V` 可计算而不强迫 `[DecidableEq V]`，Lean 版 `vsubstCandidates` 保留为列表形式（允许同构重复项，由归纳法直接证得 $\le k + 1$ 上界）；Rust 实现则在构造时对分桶列表做结构去重，并在投影前按当前绑定变量展平合取脊、剥离无关因子，避免对一般合取做无界 `Conj`-over-`Disj` 分配引起的 $2^m$ 爆炸。
4. **`gpt-6.2-astra` 独立交叉检验记录：** [07-gpt-6.2-astra-lra-vsubst-review.md](file:///home/heyang-li/research/Rv/algorithm/07-gpt-6.2-astra-lra-vsubst-review.md#L10-L12) 记录了对 4 原子归一化比较与边界弱序（含重合边界）的全部 `97,200` 组序组合及 `701,136` 个点/区间胞腔的穷举核验，确认每个满足胞腔均存在对应保真候选。

---

## D. 端到端 LRA 编译与执行健全性（End-to-End LRA Compilation & Execution Soundness）

### D.1 分层调度器（`RQCTiers.lean`）与运行时关系实例化（`CompiledRuntime.lean`, `RationalEncoding.lean`）

在底层 1D 有理决策接口 `tieredDecide1` 中（[RQCTiers.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/RQCTiers.lean#L44-L100)）：
* 首先调用 `flattenConj p` 尝试将 `BoolLRA ℚ V` 展平为单一 `ConjBounds`（记录布尔守卫 `guards`、下界列表 `lowers`、上界列表 `uppers` 与排除列表 `excluded`，其中每个原子通过 `atomBounds` 调 `signSplitBoundQ` 与 `boundOf` 转换）；
* 若成功（纯合取且无 `neg`/`disj`），立即分派至 **Tier 2** `hellyDecideQ`；
* 若失败（返回 `none`，含否定或析取），自动回退至 **Tier 3** `(samplePointsQ p.rootsOf).any (BoolLRA.evalBoolLRAQ · p)`。

对于含时序与事件关系的查询，[CompiledRuntime.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompiledRuntime.lean) 定义了可执行的有理数事件迹 `RationalIndexedTrace σ`（其语义投影 `τ.toIndexedTrace` 为实数域 `IndexedTrace σ`）与编译计划 `QueryPlan σ V`：
* **关系原子实例化（`instantiateRel`）**：将第 `i` 步快照中的每个元组 `a ∈ τ.snapshot i r` 转为各分量相等的合取 `instantiateTuple xs a`，整张表转为它们的析取 `orAll`；若为负关系出现（`positive = false`），对外层析取整体取 `.neg`，从而完整保留所有等式边界根（避免丢根）。
* **时序与量化展开（`instantiatePlan`）**：`once` / `eventually` / `since` / `until` 通过 `windowMap` 与有理数区间判定 `containsQ` 展开为有限索引上的 `orAll` / `andAll`；`.adom` 展开为在有限活跃数据域 `τ.dataValues` 上的代换析取；而 `.project p`（即 $\exists x \in \mathbb{R}$）直接调用符号消去 `symbolicElim1 (instantiatePlan τ i p)`！

> **Theorem D.1 (Tier Dispatch, Relation Instantiation & Plan Instantiation Soundness).**  
> *1. (`tieredDecide1_sound`, [RQCTiers.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/RQCTiers.lean#L92-L100)):* $\mathrm{tieredDecide1}\ p = \mathrm{true} \iff \exists z : \mathbb{R},\ p.\mathrm{evalR}\ z$.  
> *2. (`instantiateRel_sound`, [CompiledRuntime.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompiledRuntime.lean#L128-L139)):*
> $$(\mathrm{instantiateRel}\ \tau\ i\ \mathrm{positive}\ r\ xs).\mathrm{sat}\ \nu \iff \begin{cases} \tau.\mathrm{toIndexedTrace}.\mathrm{Holds}\ i\ r\ (\lambda k.\ (xs\ k).\mathrm{eval}\ \nu) & \text{if } \mathrm{positive} = \mathrm{true}, \\ \neg\ \tau.\mathrm{toIndexedTrace}.\mathrm{Holds}\ i\ r\ (\lambda k.\ (xs\ k).\mathrm{eval}\ \nu) & \text{otherwise.} \end{cases}$$
> *3. (`instantiatePlan_sound`, [CompiledRuntime.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompiledRuntime.lean#L234-L271)):*
> $$(\mathrm{instantiatePlan}\ \tau\ i\ p).\mathrm{sat}\ \nu \iff p.\mathrm{sat}\ \tau.\mathrm{toIndexedTrace}\ i\ \nu.$$

---

### D.2 端到端编译器与双侧有限视界执行（`CompilerSoundness.lean` & `RationalEncoding.lean`）

顶层编译器 `compileLRA : CoreFormula σ V → Except CompileError (CTRAPlan σ V)` 按如下流程串联全局验证管线：
1. 检查 `wellFormedQ p` 与 `guardedAdomQ p`；
2. 计算 `horizon p` 并检验两侧视界均为有限非负有理数 `(some dm, some dp)` 且 `0 ≤ dm ∧ 0 ≤ dp`；
3. 调用 `compileProgram p`：优先尝试 `compileBody p.tightenRealScopes` 将整体编译为 `.affine` 计划（先做作用域收紧，再做常系数仿射转换）；若存在仅最外层变量线性而参数系数为表达式的情形，则递归拆解至底层 `.exR body` 并调用 `compileParametricMatrix body` 生成 `.parametric` 节点；
4. 运行时 `evalPlan plan τ i ν` 利用 `horizon_locality` 仅截取当前时间锚点 $i$ 周围的有限有理数窗口切片 $w = \tau.\mathrm{window}\ i\ \mathrm{plan.past}\ \mathrm{plan.future}$，在窗口内部调用 `evalProgram`：
   - `.affine q` 节点若为 `.project`，调用 `linearizeQ ν (instantiatePlan w j _)` 把其余自由参数求值为 `ℚ` 并交给 `tieredDecide1` 裁决（否则直接 `evalQFormula`）；
   - `.parametric m` 节点直接由 `tieredDecide1 (m.instantiate ν)` 裁决。

对于输入迹本身以实数类型 `IndexedTrace σ` 存储但满足有理坐标条件 `rationalTrace τ` 的情形，[RationalEncoding.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/RationalEncoding.lean#L14-L76) 提供非可计算兼容性桥梁 `RationalIndexedTrace.ofIndexedTrace τ hτ`，并证明 `toIndexedTrace_ofIndexedTrace` 还原原始实数迹。

> **Theorem D.2 (End-to-End LRA Compiler & Windowed Execution Soundness).**  
> *Let $p : \mathrm{CoreFormula}\ \sigma\ V$ and suppose $\mathrm{compileLRA}\ p = \mathrm{.ok}\ \mathrm{plan}$ ([CompilerSoundness.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompilerSoundness.lean#L388-L415)).*  
> *1. (`compileLRA_sound`): For every rational trace $\tau : \mathrm{RationalIndexedTrace}\ \sigma$, index $i : \mathrm{Fin}\ \tau.\mathrm{len}$, and rational assignment $\nu : V \to \mathbb{Q}$,*
> $$\mathrm{evalPlan}\ \mathrm{plan}\ \tau\ i\ \nu = \mathrm{true} \iff p.\mathrm{sat}\ \tau.\mathrm{toIndexedTrace}\ i\ (\mathrm{fun}\ v \Rightarrow (\nu\ v : \mathbb{R})).$$
> *2. (`compileLRA_sound_indexedTrace`): For every real-valued trace $\tau : \mathrm{IndexedTrace}\ \sigma$ satisfying `hτ : rationalTrace τ` (every snapshot tuple coordinate is a rational number),*
> $$\mathrm{evalPlanOnIndexedTrace}\ \mathrm{plan}\ \tau\ h_\tau\ i\ \nu = \mathrm{true} \iff p.\mathrm{sat}\ \tau\ i\ (\mathrm{fun}\ v \Rightarrow (\nu\ v : \mathbb{R})).$$

---

### D.3 机械化端到端验证实例（Concrete Verified Examples）

Lean 4 代码库还直接证明了两个从高层公式到求值布尔结果的端到端具体实例定理，确保整个符号消去与关系实例化通道无退化：

1. **双层嵌套实数量词实例 `nested_example_m1`**（[SymbolicNested.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/SymbolicNested.lean#L903-L925)）：
   * 矩阵 `m1Matrix` 编码 $\exists x \exists y.\ (y = x \land y = 4 - x)$。
   * 证明：消去内层 $y$ 后得到单自由变量公式 `symbolicElim1 m1Matrix` 对任意 $x \in \mathbb{R}$ 严格等价于 $x = 2$；再消去外层 $x$ 后，纯有理数求值器 `evalQFormula ... (symbolicElimMany 2 m1Matrix)` 直接归约为 `true`。
2. **正负关系原子下的有序胞腔示例 `rel_example_m1`**（[CompilerSoundness.lean](file:///home/heyang-li/research/Rv/formalization/crv-lean/CrvBlock3/CompilerSoundness.lean#L417-L476)）：
   * 单位置一元关系迹 `relM1Trace q` 在位置 `0` 仅含元组 `[q]`，查询 `relM1Query positive` 为 $\exists z.\ R(z)$（`positive = true`）或 $\exists z.\ \neg R(z)$（`positive = false`）。
   * 证明：正负查询经 `instantiateRel` 与 `linearizeQ` 后分别提取出精确根列表 `[7]` 与 `[0]`（`relM1Roots`）；对负查询，有序胞腔生成器明确产出 `samplePointsQ [0] = [-1, 0, 1]`（以 `-1` 或 `1` 作为存在但不在活跃域 `{0}` 中的证人），`tieredDecide1` 均求值为 `true` 且与实数语义 `CoreFormula.sat` 严格吻合。
