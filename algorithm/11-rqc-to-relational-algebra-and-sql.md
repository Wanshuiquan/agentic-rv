# 11　从活动域 RQC 到关系代数和 SQL

[核心语义与视界](01-logic-ir-and-window-rqc.md) · [在线算法](02-parallel-and-online-algorithms.md) · [增量扩展](08-incremental-online-extensions.md) · [Lean 入口](../formalization/crv-lean/CrvBlock7.lean)

## 1. 设计目标和证明边界

给定一个公式和自由变量赋值，编译一次，得到一个对任意有限轨迹都可解释的查询。输出是**所有满足公式的位置组成的集合**。在一条轨迹上求所有位置、在前缀上求最新位置、在局部切片中求某个锚点，共用同一条语义保持定理。

本章采用已有的活动域 RQC 路线。先消去无限域量词，再将剩下的活动域量词和时序算子编译为有限关系运算。已有的逐窗实例化、Helly 和并行扫描后端仍然可以作为独立执行方案。

~~~text
CoreFormula / IntFormula  +  自由变量赋值 ν
     │
     ├─ LRA   rqcCollapseLraPhilly
     ├─ NRA   rqcCollapseCoreWith
     └─ LIA   rqcCollapseLiaPhillyWith
     ↓
NoExR / NoExZ 证明 + 仍含 exAdom 和时序算子的公式
     ↓  lowerReal / lowerInt
有类型的有限关系代数 RA
     ↓  RA.sql + 最外层 DISTINCT
无 NULL 的抽象 SQL 查询
     ↓  SQL.rows
满足公式的位置列表，无重复，顺序不参与正确性
~~~

**已证明的终点是抽象 SQL 的行语义。** Lean 中每个行类型表示一个模式，投影使用类型化函数，筛选使用精确的二值谓词。定义位于 `noncomputable section` 内。实数、任意精度整数与有理时间按数学语义解释。这个模型尚未给出列名分配、标量表达式到数据库类型的翻译、SQL 文本生成器或数据库内核的正确性证明。它也没有断言查询计划的成本或增量更新复杂度。

外部已有 Lean 4 数据库形式化工作，例如 [provenance-lean](https://github.com/PierreSenellart/provenance-lean) 研究带注解的关系代数，[database-stream-processing-theory](https://github.com/tchajed/database-stream-processing-theory) 研究 DBSP。这里直接用当前项目的 Mathlib、`Finset` 和 `List` 定义所需子集，复用项目的依赖类型词汇表和轨迹，未引入外部库或新的公理。

## 2. 从轨迹到数据库

形式化每次处理一条有限非空轨迹。用 $n$ 表示轨迹长度，$D$ 表示 $\mathbb R$ 或 $\mathbb Z$。时间戳 $\tau_i\in\mathbb Q$ 非递减。每个关系符号 $r$ 的元数由 `σ.arity r` 静态确定。

| Lean 输入 | 数据库实现建议 | 语义契约 |
|---|---|---|
| `Source.seed` | `VALUES (1)` | 恰好一个空上下文，保证空活动域上的闭公式仍能求值 |
| `Source.ticks` 与 `Clock` | `ticks(pos, ts, global_pos)` | 每个位置一行，含空快照。局部序号为 $i$，全局序号为 $\mathrm{baseIdx}+i$ |
| `Source.relation r` | `r_facts(pos, a₁,…,aₖ)` | 同一快照可有多条事实，关系匹配按元组相等 |
| `Source.adom` | 各事实表数据列的并集 | 取当前输入轨迹中所有实际数据值，空集合合法 |

`realTables` 从 `IndexedTrace` 生成表，`intTables` 从 `IntIndexedTrace` 生成表，后者允许原始输入列表有重复。时钟和序号与事实值分开。不能仅因为某个值出现在时间戳或位置列，就把它加入活动域。切片后要保留全局序号，`tp(v)` 比较该序号和变量值。

合并多条轨迹时，建议以 `(trace_id, pos)` 标识位置，所有连接、差集、活动域和窗口都要带上轨迹键。把同一条轨迹按用户拆分还需要证明公式在该分片下保持语义。当前 Lean 定理以单条轨迹为单位。

## 3. 编译接口与适用条件

主要入口在 [CrvBlock7.lean](../formalization/crv-lean/CrvBlock7.lean)，命名空间为 `CRV.Relational`。

| 入口 | 选择条件 | 正确性定理 |
|---|---|---|
| `compileReal p ν` | 默认 `sepTp = false`。线性目标检查和 `noBoundRealLraTp` 通过时选择 LRA。否则检查 `NoBoundRealTp` 并使用 NRA | `compileReal_correct` |
| `compileInt p ν` | `LinearInExZ` 和 `NoBoundExZTp` 均成立 | `compileInt_correct` |
| `lraSQL`, `nraSQL`, `liaSQL` | 显式选择消量词算法与 `sepTp`，调用者提供相应定理的前提 | `lraSQL_correct`, `nraSQL_correct`, `liaSQL_correct` |

受检查的入口返回 `Option (Program σ D)`。`none` 表示此路径不接受公式，由调用者决定诊断或回退，不能当作假。`Program` 是以轨迹长度 $n$ 为索引的查询族。计划的结构不需要读取事实、时间戳或活动域。$n$ 用于行模式中的 `Fin n`。给定外层赋值 $\nu$，成功编译的含义为

$$
\mathrm{compile}(p,\nu)=\mathrm{some}(q)
\ \Longrightarrow\
\forall \tau,\ \forall i\in\mathrm{Fin}(|\tau|),\quad
i\in\mathrm{rows}(q_{|\tau|},\mathrm{tables}(\tau))
\iff \tau,i,\nu\models p.
$$

两个显式模式沿用已有的 RQC 前提。

- `sepTp = false` 要求通过对应的绑定变量 `tp` 使用检查。
- `sepTp = true` 要求每个全局位置编号的数值都存在于输入数据域，分别对应 `LraTimesInDataDomain`、`TimesInDataDomain`、`IntTimesInDataDomain`。这个条件针对实际求值的输入，全轨迹满足条件时局部切片未必满足。
- 两个模式下，Philly LRA 都要求 `isLinearTargetFormula LraTargeting.none`，Philly LIA 都要求 `LinearInExZ`。NRA 使用已有的非线性消量词定理。

## 4. 关系代数翻译

### 4.1 归纳不变式

令 $C$ 为外层上下文关系，行类型为 $A$，令 $\rho:A\to(V\to D)$ 解码每行携带的变量值。位置全集记作 $T$，数据活动域记作 $D_\tau$。子公式 $p$ 返回的关系为 $H_C(p)\subseteq C\times T$。

[lowerReal_correct 和 lowerInt_correct](../formalization/crv-lean/CrvBlock7/Lowering.lean) 对任意上下文证明

$$
(x,i)\in H_C(p)\iff x\in C\land \tau,i,\rho(x)\models p.
$$

左侧保留上下文行，直到对应的量词离开作用域。整条查询从单行 `seed` 开始，使用给定的 $\nu$，最终只投影位置。这个接口也允许底层对多个外层赋值共同求值。

| 公式 | 关系表达式或操作 |
|---|---|
| 算术原子 $a$ | 在 $C\times T$ 上按 $a(\rho(x))$ 筛选 |
| $r(v_1,\ldots,v_k)$ | 连接 $C$ 和带位置的事实表，检查每列等于相应变量，再投影 $(x,i)$ |
| $\mathrm{tp}(v)$ | 在 $C\times T$ 上检查 $\mathrm{baseIdx}+i=\rho(x)(v)$ |
| $\neg p$ | $(C\times T)\setminus H_C(p)$ |
| $p\land q$、$p\lor q$ | 同一模式下的交、并 |
| $\exists_{\mathrm{adom}}z.\ p$ | 先形成 $C'=C\times D_\tau$，扩展赋值后求 $H_{C'}(p)$，再投影掉新列 |
| 无限制的 $\exists_\mathbb R$、$\exists_\mathbb Z$ | 由上游 RQC 消去。`lowerReal` 和 `lowerInt` 的参数分别要求 `NoExR` 和 `NoExZ` 证明 |

例如 $\exists z.\ \mathbf{H}_I P(z)$ 的见证要贯穿整个窗口。在窗口内各自求 $\exists z.\ P(z)$ 会改变结果。假设两条读数分别只允许 $z=0$ 和 $z=1$，每条各有见证，整个窗口却没有公共见证。翻译时必须按消量词后公式的作用域保留所有活动域绑定。

### 4.2 时间连接和反例排除

[Operators.lean](../formalization/crv-lean/CrvBlock7/Operators.lean) 定义两个由基本关系操作展开的组合。`shift` 从命中位置 $j$ 生成满足边条件 $E(i,j)$ 的目标位置 $i$。`guarded` 还要排除持续段中存在反例的候选。

| 算子 | 位置约束 | 度量约束 | 要求左式成立的范围 |
|---|---|---|---|
| Previous | $j+1=i$ | $\tau_i-\tau_j\in I$ | — |
| Next | $i+1=j$ | $\tau_j-\tau_i\in I$ | — |
| Once | $j\le i$ | $\tau_i-\tau_j\in I$ | — |
| Eventually | $i\le j$ | $\tau_j-\tau_i\in I$ | — |
| Since | $j\le i$ | $\tau_i-\tau_j\in I$ | $j<k\le i$ |
| Until | $i\le j$ | $\tau_j-\tau_i\in I$ | $i\le k<j$ |

区间测试复用 `containsQ`，保留开闭端点和无穷上界。相同时间戳下仍按位置判定方向和相邻关系。例如时间戳为 $[5,5]$ 且右式只在位置 1 成立，位置 0 上的 $\mathbf P_{[0,0]}$ 为假。只按时间戳处理同值行会读到后一个事件。

以 $p\ \mathbf S_I\ q$ 为例，令 $M=(C\times T)\setminus H_C(p)$。构造

$$
\begin{aligned}
J &= \{(x,i,j)\mid (x,j)\in H_C(q),\,j\le i,\,\tau_i-\tau_j\in I\},\\
B &= \{(x,i,j)\mid \exists k.\ (x,k)\in M\land j<k\le i\},\\
H_C(p\ \mathbf S_I\ q)&=\pi_{x,i}(J\setminus B).
\end{aligned}
$$

差集必须在投影掉 $j$ 之前执行。若旧锚点已失效、新锚点仍有效，先投影再相减会把有效结果一起删掉。$j=i$ 时持续段为空，锚点自身可同时满足 $q$ 和 $\neg p$。`Until` 使用表中对称的持续段。

### 4.3 从集合到 SQL 行

[Relational.lean](../formalization/crv-lean/CrvBlock7/Relational.lean) 给出两个独立解释器。`RA.eval` 用 `Finset` 解释集合语义，`SQL.rows` 用 `List` 表示可能重复的行。`FROM`、`CROSS JOIN` 可保留重复。选择和投影生成 `SELECT DISTINCT`，并、交、差生成 `UNION`、`INTERSECT`、`EXCEPT` 的去重版本。

`RA.sql_correct` 证明两端的成员关系等价。`RA.query` 增加最外层去重，`RA.query_correct` 与 `RA.query_nodup` 合起来保证输出的每个命中位置恰好出现一次。这个结论不依赖返回顺序。需要每个位置的真值时，可从 `ticks` 出发，用成员测试补出假值。未达到最终水位线的位置仍应由调度器标为待定。

## 5. 可在 DuckDB 检查的例子

设一条轨迹上只有两个一元关系 $P,Q$，检查

$$
\exists_{\mathrm{adom}}u.\ \exists z\in\mathbb R.\
z=u+1\land z>0\land (P(u)\ \mathbf S_{[0,2]}\ Q(u)).
$$

由等式代入，消去 $z$ 后留下 $u+1>0$。以下手写 SQL 展示对应的关系计算，合并了几处选择。设 `ticks(pos,ts)` 每位置一行，`p_facts(pos,u)` 和 `q_facts(pos,u)` 可以有重复，所有列非空。示例用小整数保证运算精确。

~~~sql
WITH
adom(u) AS (
    SELECT u FROM p_facts
    UNION
    SELECT u FROM q_facts
),
contexts AS (
    SELECT u FROM adom WHERE u + 1 > 0
),
missing AS (
    SELECT c.u, t.pos FROM contexts c CROSS JOIN ticks t
    EXCEPT
    SELECT u, pos FROM p_facts
),
anchors AS (
    SELECT c.u, i.pos AS target, j.pos AS witness
    FROM contexts c
    JOIN q_facts q ON q.u = c.u
    JOIN ticks j ON j.pos = q.pos
    JOIN ticks i ON j.pos <= i.pos AND i.ts - j.ts BETWEEN 0 AND 2
),
bad AS (
    SELECT m.u, i.pos AS target, j.pos AS witness
    FROM missing m
    JOIN ticks i ON m.pos <= i.pos
    JOIN ticks j ON j.pos < m.pos
),
live AS (
    SELECT * FROM anchors
    EXCEPT
    SELECT * FROM bad
)
SELECT DISTINCT target FROM live;
~~~

用 DuckDB 1.4.4 对这段 SQL 做了独立抽查。Python `random.Random(920)` 生成 100 条轨迹，长度均匀选自 1 到 10，时间戳从 0 到 5 有放回抽样后排序。每个关系在每个位置对 $u\in\{-2,-1,0,1,2\}$ 独立以 $1/3$ 概率加入事实，每个事实写入两次。每十条轨迹清空首快照，第一条清空全部事实。逐位置枚举锚点和守卫，576 个位置结果一致。该检查仅覆盖手写示例。

## 6. 在线语义与存储设计

### 6.1 已证明的局部性和稳定性

- `lraSQL_window`、`nraSQL_window`、`liaSQL_window` 在默认模式下证明，原式良构、满足 `EventGuardedAdom`、双侧视界为有限非负值且对应消量词条件成立时，对局部切片执行 SQL 并读取局部锚点，等价于全轨迹原式判定。证明先对原式应用局部性，再在切片上应用 RQC，避免对新生成的活动域量词附加未经证明的守卫假设。
- `past_stable` 对 `compileReal` 成功、良构且有守卫的纯过去式证明，任何保持前缀的追加都保留旧位置的判定。
- `watermark_stable` 对同一实数入口证明，若未来视界为 $d^+$，且扩展中的每个新增时间戳均严格大于 $\tau_i+d^+$，则位置 $i$ 的旧判定保持不变。等号不充分，尤其要防止零宽 `Next` 读到随后追加的同秒事件。

完整有限轨迹的编译正确性无需以上局部性前提。不能把未守卫的全局活动域替换成滚动窗口的局部域。整数路径本章证明了全轨迹和窗口等价，尚未增加整数前缀稳定性的直接推论。

### 6.2 建议的物理实现与待证明事项

1. **事件存储。** 保留追加式位置表和按关系分表的事实。一次快照的时钟与事实必须同时可见。在线执行器按轨迹键维护必要的状态，历史表服务于回放、策略变更与审计。若允许异步落盘，明确标明判定已发出、数据已提交与恢复检查点三者的关系。
2. **类型与 SQL 生成。** 将当前模型中的函数和谓词具体化为列引用、常量、算术、比较及布尔表达式，证明变量到列的映射不发生捕获。输出的 SQL 需要保持精确比较，整数同余尤其要处理负数。采用缩放整数前证明中间运算不溢出，超出界限时转回精确算术。空快照、缺字段和 SQL NULL 要分别定义。
3. **执行计划。** 当前 `guarded` 直接展开可产生 $O(|C|n^3)$ 规模的候选中间结果。它适合作为正确性参照。对于有序输入，优先把 `Since` 改写为最近反例位置和满足时间界的锚点搜索，并与[双扫描](02-parallel-and-online-algorithms.md)核对。对共享见证保留上下文键。多条策略可以共享事实筛选和连接。对每次改写单独证明成员等价。
4. **增量维护。** 对可增量化的连接、去重和聚合，研究 [DBSP](https://arxiv.org/abs/2203.16684) 或 [OpenIVM](https://duckdb.org/community_extensions/extensions/openivm)。窗口过期需要删除增量，重复见证需要维护计数。使用普通 [DuckDB 视图](https://duckdb.org/docs/sql/statements/create_view) 时，应单独设计跨批状态。这里的稳定性定理仅保证已发布结果不改变，未证明任何增量执行器。
5. **评测。** 同一输入、输出位置和耐久性下，分别比较即时 Rust、微批 SQL、整批回放、增量 SQL。记录逐点差异、包含攒批等待的 p99、吞吐和峰值状态。对照必须包含专用增量算子及手工化简后的公式，以免把消除通用回退路径的收益归给数据库并行。

## 7. 验证

项目根目录执行以下命令。`CrvAudit` 已导入 Block 7，并把整个模块树纳入公理检查。

~~~bash
export TMPDIR="$PWD/.tmp" TMP="$PWD/.tmp" TEMP="$PWD/.tmp" GOTMPDIR="$PWD/.tmp" SQLITE_TMPDIR="$PWD/.tmp"
mkdir -p "$TMPDIR"
export PATH="$HOME/.elan/bin:$PATH"
cd formalization/crv-lean
UV_USE_IO_URING=0 LEAN_NUM_THREADS=2 lake build
~~~

审计只允许 `propext`、`Classical.choice`、`Quot.sound`。验证日志中的总声明数会随其他模块变化，应以该次构建输出为准。
