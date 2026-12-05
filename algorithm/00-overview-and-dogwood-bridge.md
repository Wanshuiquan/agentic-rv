# 00：总体架构与 Dogwood 语义/工程桥接规范

**文档版本**：Draft v1.1（2026-12-04，已吸收 `gpt-6.2-astra` 评审意见 `[C-4]`, `[M-4]`, `[M-8]`–`[M-12]`）  
**适用范围**：Constrained Runtime Verification (`Rv`) 项目算法规范、Lean 4 形式化规划与 Verus Rust 原型架构。  
**关联基线**：
- 理论规范：[overleaf/main.tex](../overleaf/main.tex)
- 既有 Lean 形式化终点：[formalization-final/EventSequence.lean](../formalization-final/EventSequence.lean)、[formalization-final/Logic.lean](../formalization-final/Logic.lean)
- 固定 Dogwood 参考版本：[dogwood/](../dogwood)（commit `7da064a89a2812ba229665f0440c2a16d9f5050c`, workspace `1.2.1`）

---

## 1. 总体系统架构与验证链条

本项目采用**“独立验证核心引擎 + Dogwood 薄适配层”**的三层解耦设计，彻底避免在 Dogwood 内部解释器中直接魔改，同时通过官方接口无缝接入 Cedar/Dogwood 鉴权与测试生态：

1. **`crv-core`（独立逻辑内核与 RQC 编译器）**
   - 实现双侧扩展度量一阶时序逻辑（Two-Sided Extended MFOLTL）：完整支持过去时算子（$\mathbf{Y}_I, \mathbf{P}_I, \mathbf{S}_I$）与未来时算子（$\mathbf{X}_I, \mathbf{F}_I, \mathbf{U}_I$）、活动域存在量词 $\exists^{\mathrm{adom}}$、**无限域实数量词 $\exists_{\mathbb{R}}$**，以及精确有理数/实数多项式算术。
   - 实现**轨迹无关（Trace-Independent）的窗口局部受限量词坍缩（Window-Local RQC）编译器**，将支持片段内的策略编译为“约束-时序关系代数（Constraint-Temporal Relational Algebra, CTRA）”物理执行计划，运行时**零 SMT 求解器调用**；超出可编译片段（如未经绑定守卫的全局自由算术量词或未实现的多变量 NRA）在静态检查阶段显式报错拒绝。
2. **`crv-parallel`（三轴并行与在线增量执行引擎）**
   - 离线审计后端：基于时间轴双单调前缀/后缀扫描（Dual Monotone Scan）的 $O(n)$ 工作量、$O(\log n)$ 并行深度算子 + 键分片（Key-Slicing） + 分母归一化 `i128` 向量化快速路径（溢出自动回退精确 `BigRational`）。
   - 在线拦截后端：针对纯过去时（`PastOnly`）且活动域局部守卫的策略，基于窗口局部 RQC 的单调双端队列（`HellyDeque`）与 `Since` FIFO 锚点队列（`SinceQueue`），实现均摊 $O(1)$ 每赋值更新（无需保留和重扫全历史）。
3. **`crv-dogwood`（Dogwood 薄适配层与前端桥接）**
   - 向下实现 `dogwood_language::TemporalEngine`（见 [engine.rs:316-422](../dogwood/dogwood-language/src/engine.rs#L316-L422)）与 `PolicyEngine` 协同接口，复用 Dogwood 的 `compile-to-Cedar` 槽位提升、`.log` 轨迹解析器与 578 个时序回归语料库（`--features corpus`）。
   - 为包含无限域实数量词 $\exists (x: \mathrm{Real})$、实数算术与未来时/一般区间算子的扩展策略提供独立前端解析旁路，直接生成 `crv-core` AST。

**端到端形式化验证链条（Verification Chain）**：
$$\text{algorithm/*.md} \xrightarrow{\text{Phase 2 形式化}} \text{crv-lean/ (Lean 4 实数与离散规格及复杂度定理)} \xrightarrow{\text{Phase 3 精化与契约抽取}} \text{crv-rust/ (Verus spec/requires/ensures/invariant)}$$

---

## 2. Core 模型与 Dogwood 数据/语义模型的精确对应关系

### 2.1 核心数据结构与值域对比

| 维度 | `main.tex` / `crv-core`（数学模型） | Dogwood `7da064a`（参考实现） | 桥接语义规则（严格对齐 `[M-8]`–`[M-10]`） |
|---|---|---|---|
| **时间轴模型** | 有限非空集合 $D \subseteq \mathbb{R}$，自然序 $\le$；每个 $t \in D$ 对应快照 $S_t$（允许空快照与同快照多事实） | `Trace { points: Vec<Event> }`（[value.rs:1240](../dogwood/dogwood-language/src/interpreter/value.rs#L1240)）；整数下标 $i \in \{0,\dots,n-1\}$，每位置**仅含单个扁平 `Event`**，带 `ts: i64`（秒） | 提供**严格递增时间戳同构（模式 A）**与**非递减索引时间点嵌入（模式 B）**双模式（详见 2.2 节） |
| **活动域与有限域来源** | 数据域 $A_M = \bigcup_{t \in D} \mathrm{adom}(S_t)$，展平 FO 域 $B_M = D \cup A_M$ | 绑定来源包括：谓词日志字段、`tp(t)`（**时间点下标 `i`**，即使零元谓词也可生成绑定）、以及 `(agg) == x` 等计算结果（[eval.rs:278-381](../dogwood/dogwood-language/src/interpreter/eval.rs#L278-L381)） | 桥接层区分带类型有限来源：`tp(idx)`（下标域）、`EventData`（日志域）、`ComputedVal`（聚合/上下文计算值），不能简化为单一 $A_M$ |
| **时间窗口 $I$** | 一般非空良构区间 $I \subseteq [0, \infty)$（`WellFormed`：左端 $\ge 0$ 且非空），支持有理端点与开闭标志及 $+\infty$ | `within <n> <unit>`（`Interval { amount: i64, unit }`），`seconds()` 使用 `saturating_mul`（[ast.rs:299-313](../dogwood/dogwood-language/src/extension/temporal/ast.rs#L299-L313)）；`in_window` 使用 `ts(i).saturating_sub(ts(j))` 并判 `0 <= delta <= W`（[eval.rs:593-596](../dogwood/dogwood-language/src/interpreter/eval.rs#L593-L596)） | 等价同构定理仅在**无溢出边界前提**下成立：`amount * unit.seconds() ≤ i64::MAX` 且 `0 ≤ ts(i) - ts(j) ≤ i64::MAX`（且对 `0 <= ts(j)` 或非负差值不发生饱和）；兼容运行模式若需 1:1 匹配未校验边界，则显式启用 `saturating` 算子 |
| **时序算子** | 过去：$\mathbf{Y}_I, \mathbf{P}_I, \mathbf{S}_I$；未来：$\mathbf{F}_I, \mathbf{U}_I, \mathbf{X}_I$；另含独立关系代数聚合算子 | 仅过去：`previous`、`formerly`、`since`；聚合 `count` / `sum`；且存在**布尔模式 `eval_condition`** 与**关系模式 `match_occurrences`** 两套求值入口 | `crv-dogwood` 精确镜像 `evalBool` 与 `evalRows` 双求值入口及调用边界（见 2.3 节） |
| **量词与作用域** | $\exists^{\mathrm{adom}} x$、局部守卫 $\exists_{\mathrm{rel}} x$ 与无限域 $\exists x \in \mathbb{R}$ | 仅范围受限 `exists (x: T). φ`（内部调用 `match_occurrences` 遮蔽同名外层绑定后投影去重） | Dogwood `exists` 映射至 `evalRows` 非空判定，外部自由变量严格按左至右绑定传递与遮蔽规则对齐 |
| **数值、算术与比较** | 精确有理数与实数域 $\mathcal{R}$；全比较符均严格按 $\mathbb{R}$ 序定义 | `Long`（`i64` **每步饱和**加减乘，见 [eval.rs:690-698](../dogwood/dogwood-language/src/interpreter/eval.rs#L690-L698)）；`Decimal`（`i64 / 10^4` 仅判等，有序比较 `<, <=, >, >=` 只接受双 `Int`）；`sum` 用 `i128` 累加末尾单次 clamp 到 `i64`；**任一侧解析失败时 `a != b` 返回 `false`**，而非 `!(a == b)`（[eval.rs:647-675](../dogwood/dogwood-language/src/interpreter/eval.rs#L647-L675)） | 保留带类型标签的 `DogwoodValue`：`Int`（在无溢出片段等价于整数 $\mathbb{Z}$；兼容模式按节点饱和）、`Decimal`（按 `canonical_decimal` 规范化后判等）、不可比较/未解析分支保留 `Resolved` 守卫，**严禁将 `a != b` 直接编译为逻辑否定 `!(a == b)`** |
| **Null、数组与记录** | 关系元组集合成员判定 | `Value::Null` 表示字段缺失（连 `*` 通配符都不匹配）；数组按集合语义忽略 `Null`、顺序与重复；记录递归忽略 `Null` 成员（[value.rs:51-73, 107-152](../dogwood/dogwood-language/src/interpreter/value.rs#L51-L73)） | 接入层在输入规范化阶段剥离记录与数组中的 `Null`、按规范顺序规范化集合与 `Decimal`，仅对非 `Null` 且路径完全匹配的字段触发谓词匹配 |

---

### 2.2 双模式轨迹嵌入（解决同时间戳多事件差异）

Dogwood 的 `LiveAuthorizer` 接受**非递减时间戳**（`ts[0] <= ts[1] <= ... <= ts[n-1]`），允许相邻下标 `i, i+1` 共享同一整数秒时间戳；同时参考实现 `eval.rs:527-538` 对乱序事件会 `continue` 全扫而非截断。若将同时间戳事件强行合并入单一 $S_t$，会破坏 `previous` 与 `since` 对中间时间点与索引序号 `tp(t)` 的语义。

因此，`crv-core` 明确定义两层模型及其精确桥接条件：

1. **模式 A：严格时间戳 `EventSequence` 模式（`main.tex` / `formalization-final` 理论对齐模式）**
   - 动态数据库 $M = (D, (S_t)_{t \in D})$，$D \subseteq \mathbb{Q} \subset \mathbb{R}$ 为有限非空严格递增序列 $t_0 < t_1 < \dots < t_{n-1}$，每个时间戳可包含任意有限多个关系事实。
   - **公共片段等价**：当仅使用公共语法构造（`atom, rel, neg, conj, F_I, U_I, ex, exAdom`）且区间满足 `Interval.WellFormed` 时，模式 A 与模式 B 在严格递增时间戳序列上**逐公式完全等价**（由时间点下标与实数时间戳之间的保序双射保证）。

2. **模式 B：索引时间点模型 `IndexedTrace`（通用流式与 Dogwood 兼容模式）**
   - 轨迹 $\tau = ((t_0, S_0), (t_1, S_1), \dots, (t_{n-1}, S_{n-1}))$ 满足单调非递减 $t_0 \le t_1 \le \dots \le t_{n-1}$（$t_i \in \mathbb{Q}$），每步自带显式全局时间点编号 `idx = i`（供 `tp(idx)` 读取，即使在视界切片后仍保留原始索引编号 `globalIdx`！）。
   - 语义上，所有时序邻接与区间持续性均基于**下标序**与**时间戳差值**：
     - $\tau, i \models_\nu \mathbf{Y}_I \theta \iff i > 0 \wedge (t_i - t_{i-1} \in I) \wedge \tau, i-1 \models_\nu \theta$；
     - $\tau, i \models_\nu \mathbf{P}_I \theta \iff \exists j \in \{0, \dots, i\}:\ (t_i - t_j \in I) \wedge \tau, j \models_\nu \theta$；
     - $\tau, i \models_\nu \theta\,\mathbf{S}_I\,\eta \iff \exists j \in \{0, \dots, i\}:\ (t_i - t_j \in I) \wedge (\tau, j \models_\nu \eta) \wedge (\forall k \in \{j+1, \dots, i\},\ \tau, k \models_\nu \theta)$；
     - $\mathbf{X}_I, \mathbf{F}_I, \mathbf{U}_I$ 与上完全对称（向前索引 $j \in [i, n-1]$）。
   - **乱序处理契约**：由于重排乱序事件会改变 `previous`、`tp` 与 `since` 的索引语义，适配层**绝不私自重排时间戳并宣称等价**；`try_observe` 严格强制时间戳非递减单调契约，遇到 `ts_new < ts_last` 时返回 `Rejection::Nonconforming`（仅在离线回放显式开启兼容扫描模式时才允许退回 `eval.rs` 防御式全扫语义）。

---

### 2.3 Dogwood 双求值模式（`evalBool` vs `evalRows`）与聚合精确对齐（解决 `[C-4]`, `[M-8]`）

在 [eval.rs](../dogwood/dogwood-language/src/interpreter/eval.rs#L36-L522) 中，Dogwood 存在两个行为迥异的求值入口，不能合并成单一连接模型：
1. **布尔求值器 `evalBool`（`eval_condition`）**：
   - 在 `And { left, right }`（`eval_and`）中，**仅当 `left` 直接为 `Predicate` 时**才把新绑定传入 `right`；若 `left` 为 `Tp`、`And` 嵌套或 `Comparison`，则只判定布尔真假，**不向 `right` 传递绑定**（例如开放片段 `tp(t) && t == 0` 在空环境下 `eval_and` 返回 `false`！）。
   - 在 `Since { left, within, right }`（`eval_since`）中，仅在 `j` 处检验 `right` 的布尔真假，**不把 `right` 产生的绑定传给中间点 `k ∈ (j, i]` 的 `left`**。
2. **关系求值器 `evalRows`（`match_occurrences`，用于 `Exists` 与 `Sum`/`Count` 体）**：
   - 返回行集合 `Vec<Row>`；`And` 对左右行做自然连接（`join_rows`，逐列 `dom_eq` 一致性合并）；
   - `Since` 将锚点 `right` 在 `j` 处产出的每行绑定注入环境，检查每个中间点 `k ∈ (j, i]` 的 `left`（调用 `evalBool`）；
   - `Exists { var, body }` 先从输入环境剥离 `var`（防变量捕获与保证 $\alpha$-等价），调用 `evalRows(body)` 判断非空（布尔入口）或投掉 `var` 列后去重返回（关系入口）；
   - `AggExpr`（`Sum` / `Count`）：先仅剥离本层 `for_vars`（保留外层相关自由变量如外层 `exists` 绑定），对 `evalRows(body)` 运行 `project_dedup`（严格按 `for_vars` 顺序投影、缺失列直接跳过、`rows_eq` 按列名与 `dom_eq` 去重；空输入得 `0` 行，匹配但投影列全缺得 `1` 个空行 `[]`）。`count` 返回去重行数 `as i64`；`sum` 跳过非 `Int` 列，在 `i128` 累加器求和后单次夹紧到 `[i64::MIN, i64::MAX]`。

**`crv-dogwood` 对齐原则**：
- 转译 Dogwood 叶子时，完全保留布尔顶层与关系子句（`Exists` / `Agg`）的边界，**分别编译为 `BoolEval` 计划与 `RelEval`（`Join` / `ProjectDistinct` / `GroupAgg`）计划**；
- 仅针对经过 Dogwood `check.rs` 静态校验通过（已闭合并满足 `check_demands` 左至右绑定流顺序）的合法策略片段，形式化证明编译后的 `crv-core` 执行计划与 Dogwood 参考求值器（`evalBool` + `evalRows`）在无溢出前提下逐时间点完全等价。

---

## 3. `crv-dogwood` 适配层接口边界与生命周期契约（解决 `[M-11]`, `[M-12]`）

### 3.1 `TemporalEngine` 完整生命周期与故障隔离
实现 `dogwood_language::TemporalEngine`（[engine.rs:316-422](../dogwood/dogwood-language/src/engine.rs#L316-L422)）必须严格遵守以下钩子顺序与语义：
1. **配置与构建期**：
   - 若启用分片模式，Authorizer 先调用 `supports_partitioning() -> true` 与 `set_partition_keys(&[PartitionKey])`；
   - 每次部署或更新前，Authorizer 依次调用 `set_generation(u64)`、`set_authored_leaves(&[TemporalField])`，然后调用 `prepare(leaves, schema, events)`。
   - **策略热更新**：`supports_policy_update()` 默认返回 `false`（只有当引擎显式配置为保留足够历史窗口的回溯缓冲且策略视界不超过已保留历史时才允许热更新，否则按旧策略1秒窗口切新策略1小时窗口会产生残缺历史错误）。
2. **事件摄入期（`try_observe` 强于 `observe`）**：
   - 必须**显式覆写 `try_observe`**（因为默认 `try_observe` 永远返回 `Ok(())`）：在状态发生任何变更之前，先检查字段完备性、数值解析合法性与时间戳单调非递减；违约时返回 `Rejection::Nonconforming`（或存储故障 `Rejection::Unavailable`），**保证拒绝事件不会半途污染增量队列或触发后续 `evaluate` 误判**！
3. **决策求值期（`evaluate`）**：
   - 必须为 `prepare` 安装的**全部叶子 ID** 返回明确的布尔值（包括对当前动作无可读性的叶子按契约返回 `false`）；若尚未观察到任何事件，返回 `Err("no event observed".into())`。
   - **在线模式限制**：由于 Cedar 决策需要即时的布尔槽位 `TemporalBindings`，通过 `TemporalEngine` 运行的策略**仅允许纯过去时（`PastOnly`）或已完成水位线封闭的叶子**；含未决未来算子的策略必须在离线轨迹审计路径下运行。

### 3.2 请求环境 `ν_req` 与增量状态缓存边界（解决 `[M-12]`）
Dogwood 的 `context.input.*` 与 `principal.*` / `resource.*`（`request_env`）绑定在**当前决策事件**上，历史事件中匹配时序算子体内的 `context.*` 也引用当前决策的 $\nu_{\mathrm{req}}$（例如“过去1小时内是否存在某笔交易金额 > 当前请求限额”）。
- **严禁缓存含动态 `ν_req` 的历史子公式布尔结果**：因为当前限额随每次请求变化，历史到达时算出的 `false` 在当前限额更低时可以变成 `true`。
- **正确增量策略**：
  1. 静态无外部 `ν_req` 依赖的子公式：直接维护纯布尔增量状态（`SinceQueue`）；
  2. 含 `ν_req` 自由变量的子公式：对 `Formerly` / `Since` 窗口仅维护**参数化约束摘要**（如二级 Helly 边界、或按索引维护历史窗口元组及 `ν_req` 索引表），在决策到达代入 $\nu_{\mathrm{req}}$ 时以 $O(1)$ 或 $O(\log |W|)$ 查表判定！

### 3.3 分区（`PartitionKey`）等价精确前提（解决 `[M-11]`）
Dogwood 原生分区路由并非对任意公式无条件等价，适配层开启 `supports_partitioning` 仅在以下三个条件同时满足时与全局 $\mu$-相对化语义等价：
1. **Routing Key 一致**：每个事件严格按有序 `PartitionKey` 元组的 **logged `field_path`**（经过 `partition_value_key` 规范编码，缺失与 `Null` 均映射至同一 `<none>` 分量）路由，绝不使用请求侧 `context_path` 路由历史事件（历史 `response` 事件不含请求侧字段）；
2. **决策镜像契约**：所有决策点均已通过 Dogwood `MirrorRule::Strict` 检验（`logged[field_path] == request_side[context_path]`）；
3. **非全局时间点与非跨区邻接前提**：在分区子序列上，第 `k` 个事件的局部索引是分区内序（不同于全局 `Trace` 绝对索引），且分区的 `previous` 仅回看同分区的上一事件。因此，仅当叶子不含暴露绝对全局索引的 `tp(t)` 且逻辑上以 $\mu$-相对化（将 `previous`/`since` 限定在同分区事件流）为基准时，分区模式才与全局模式等价！此外，`crv-core` 自身的多表连接 Key-Slicing 必须另行证明连接键不变性，不能直接套用 Dogwood 单流 `PartitionKey` 定理。
