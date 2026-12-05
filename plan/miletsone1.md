# Milestone 1：形式化成果与后续算法路线

记录日期：2026-12-01。

本文整理本阶段已经达到的形式化结果，以及围绕 CAV 投稿、在线并行监控和 Dogwood 集成的讨论。严格区分已验证的 Lean 结论、文献支持的判断与尚待实现的研究方案。本文不修改原形式化目录，也不改变现有定理。

## 1. 已完成的形式化

最终独立证明包位于 `formalization-final/`。本次整理核对了其中的 `README.md` 和 `VALIDATION.md`；下面的编译及审计数字来自 2026-11-30 的验证记录，本次文档整理没有重新运行完整构建。

### 1.1 逻辑与语义

`overleaf/main.tex` 的实数核心定义如下：

- 事件轨迹是有限非空时间戳集合 D，以及每个时间戳对应的有限关系数据库快照 S_t。允许空快照；同一时间戳的同时事实位于同一快照。
- 数据活动域 A_M 是整段轨迹中所有数据库数据值的并集，不自动包含时间戳；展平 FO 数据库的活动域 B_M = D ∪ A_M。
- 算术原子是有理系数的实数多项式等式或不等式；LRA 限制为仿射表达式。
- 无限域量词遍历实数 R，不能替换为输入有理数或活动域枚举。输入时间戳、数据和外部赋值可以用有限二进制有理数编码。
- 时间逻辑含关系原子、算术原子、否定、合取、未来 eventually、未来 until，以及无限域和活动域存在量词。其他布尔连接词及全称量词可作为缩写。
- 时间区间支持有理有限端点、开闭端点及无穷上界。
- 满足关系是给定有限轨迹上的二值语义，不是关于所有未来延伸的在线三值判定。

形式化主线包含事件与逻辑定义、活动域归约、时序到 FO 的连接，以及从规范化有限输入到位级电路和标准一致性模型的证明依赖。活动域归约的方向是从含无限域量词的公式得到等价的活动域 FO 公式；不声称输出必然能重新写回原来的活动域时间逻辑语法。

### 1.2 最终复杂度端点

`formalization-final/Extensions/UniformTC0/UniformCompletion.lean` 保留六个最终定理：

1. `normalizedNRABinaryUniformTC0`
2. `normalizedFOBinaryUniformTC0`
3. `normalizedLIABinaryUniformTC0`
4. `normalizedNRAStandardUniformTC0`
5. `normalizedFOStandardUniformTC0`
6. `normalizedLIAStandardUniformTC0`

其范围是：固定公式，在已经授权采用的规范化输入编码下，得到相应的 uniform TC⁰ 结论，并连接至标准有限控制机器模型下的 DLOGTIME 一致性。依赖闭包包括具体算术、数据库和合法性检查叶电路，实际限时局部查询机器、非法查询处理，以及标准模型连接。

NRA 和实数 FO 保留无限域实数见证语义。LIA 是独立的全整数 `EmbeddedFormula` 扩展，不能将它描述成 `main.tex` 实数语义中的同一个定理。

### 1.3 构建、审计和自包含

根据最终验证记录：

- `lake build` 退出码为 0，共 19,450 jobs。
- 597 个保留的证明／定义源文件，加上新增的 `FinalAudit.lean`，共 598 个本地 Lean 模块均生成了独立编译产物。
- 597 个保留文件与原目录逐字节一致，六个最终定理及其 Statement 未改变。
- 对 21,525 个本地声明进行传递公理依赖审计，只允许 `propext`、`Classical.choice`、`Quot.sound`；没有 `sorryAx` 或新增公理。
- 保留最终端点的全部本地传递导入闭包，不依赖原目录的源码、路径或编译产物。
- Lean、Mathlib 等标准依赖由工具链及依赖锁文件固定；“自包含”不意味着没有这些标准外部依赖。
- 原目录 1,049 个非构建文件的内容和修改时间在整理前后不变，原目录缓存也未被修改。

证据位置：`formalization-final/VALIDATION.md`、`validation/build.log`、`FinalAudit.lean`、`SOURCE-MANIFEST.sha256`。

### 1.4 不在已完成结论之内的内容

- 旧的任意连续变长事件流到规范化编码的 TC⁰ 转换。
- 公式级可执行量词消去编译器及其成本界。
- 公式作为输入时的组合复杂度上界。
- 高效在线增量监控、低更新工作量或低空间界。
- Dogwood 全语言、其授权协议或其实现的正确性与 TC⁰ 证明。
- GPU 实现、硬件常数延迟或实际性能优势。

## 2. CAV 论文定位与创新性判断

### 2.1 篇幅安排

此前按完整展开数学及机器证明估算，长篇技术报告可能需要约 65–95 页；这只是组织写作的估计，不是逐行翻译 Lean 的页数预测。

若投稿 CAV regular paper，建议组织为 18 页正文、约 30–50 页技术附录以及 Lean artifact。CAV 2027 的官方规则允许正文最多 18 页，参考文献及附录不计入，但审稿人没有义务阅读附录。正文必须独立讲清问题、主定理范围、关键构造和贡献。

可采用的主线是：保持事件逻辑及无限域量化语义，将模型论上的活动域归约落实为可验证的位级统一电路构造。NRA／实数语义作为主线，LIA 的差异作为扩展说明。

### 2.2 当前对创新性的谨慎判断

仅凭“固定公式的 NRA／LIA 查询属于 DLOGTIME-uniform TC⁰”这一上界，理论创新性可能有限：实数域及 Presburger 算术的 restricted quantifier collapse 有既有基础，位级 uniform TC⁰ 算术也有经典结果。规则编码下，固定活动域公式可以通过常数层 AND/OR 与算术子电路组合求值。

这是初步文献核查后的判断，不是已经证明我们的每个精确陈述都曾发表，也没有完成系统的优先权核查。形式化规模和实现难度本身不能替代理论新颖性论证。

潜在更强贡献包括：

- 可复用、经过验证的语义到统一电路编译框架。
- 可执行的公式编译算法及其正确性。
- 利用事件或公式结构减少量词笛卡尔积展开的新算法。
- 有明确工作量、空间或更新界的增量监控。
- 在实际系统中实现并展示可复现的收益。

仅增加伪代码不会自动增加创新性；既有文献已经包含量词归约算法。

## 3. 在线与并行算法：已厘清的边界

### 3.1 时间顺序不强制计算串行

事件按时间排列，但对已收到轨迹，可以并行检查不同位置、事件对、变量赋值和子公式。时间顺序通过索引及时间戳条件保留。

例如“每个请求在之后五秒内有相同 ID 的响应”，可并行计算所有事件对的匹配位，再对响应位置取 OR、对请求位置取 AND。朴素方法可能需要平方数量的事件对检查；常数深度不等于低工作量。

### 3.2 两种在线目标

第一种是每次收到事件后重新求值整个前缀。沿用相同编码和有限轨迹语义，可以调用静态 TC⁰ 求值族，但可能重复大量工作，且需要另计输入编码的维护成本。

第二种是维护状态：

    S_(n+1) = U_phi(S_n, e_(n+1))
    verdict_n = O_phi(S_n)

目标是证明更新函数和输出函数由 DLOGTIME-uniform TC⁰ 电路族计算，并给出初始化、状态不变量、状态大小和更新电路规模。这是新的待证结果，不能直接由静态上界推出。

DLOGTIME 限制的是电路局部连接信息的生成时间，不是每个事件的处理时间。连续多次有状态更新仍有先后依赖。

### 3.3 在线语义

未来事件尚未到达时不能提前知道其内容。若要求“满足／违反／待定”，需要另外定义与证明该判定语义。当前 `main.tex` 对有限前缀仍采用二值满足关系；在最后时间点，严格未来 eventually 没有见证而为假。

轨迹扩展也可能增加活动域，即使没有未来时算子，含全轨迹活动域量词的公式也可能改变真假。增量状态设计必须处理新值产生的新赋值。

### 3.4 CPU 与 GPU

CPU 多核及 GPU 均可实现并行检查。GPU 比较适合大量结构一致的事件匹配、关系筛选和归约；小规模、分支复杂的状态更新可能更适合 CPU。

无界扇入逻辑门或阈值门在真实硬件上通常需要多级计算。精确有理数和多字整数不能未经证明地改成浮点数。GPU 启动、传输、内存、中间表规模及批处理延迟都要单独测量。

候选架构是 CPU 接入和调度、GPU 常驻关系表并处理批量匹配与聚合；目前尚未实现或验证其收益。

## 4. Dogwood：现有能力与复杂度判断

本节依据查阅时的官方文档；开发中的实现可能变化，后续实验必须固定源码提交。

- Dogwood 的时序子语言是有界过去时片段，含 `formerly`、`previous`、`since`，以及 `count`、`sum`。
- `exists` 有变量范围限制，不能直接解释为无限域实数量化。
- 官方参考实现和 Local Engine 是 CPU 上运行的 Rust 实现；查阅资料未显示 GPU 监控后端。
- Local Engine 已有按时序条件维护摘要的增量机制。不能把它描述成每次重新扫描完整日志的朴素解释器。
- 官方说明更新／求值仍可能扫描窗口内相关事件；事件提交、持久化和求值还涉及锁与同步写盘。
- API 支持替换时序引擎，可作为接入新后端的候选接口。

对于每条相关策略只扫描一次窗口、字段操作成本固定的简单情形，可以用 O(PW) 粗估计算工作量，其中 P 是相关策略数、W 是窗口事件数。这不是整个语言或实现的统一最坏情况定理。连接、嵌套时态和聚合可能产生更大的中间关系，需要源码级分析。

对于固定的简单窗口存在性查询，规则编码下可构造 AC⁰ 电路；一般计数、求和、乘法可使用 TC⁰ 算术技术。整个 Dogwood 时序内核的 DLOGTIME-uniform TC⁰ 结论尚未证明，其现有代码也没有因而自动获得该保证。

## 5. 将 main.tex 的逻辑集成到 Dogwood

以下表面写法仅是设计建议，不是现有 Dogwood 语法。

| 所需能力 | 建议扩展 | 必须保留的含义 |
|---|---|---|
| 精确实数多项式约束 | `Real`、`rat(p,q)`、`+ - *` 与比较 | 有理数输入，实数域解释；不能使用近似浮点替代 |
| 无限域量化 | `exists (x: Real). phi` | x 可为未出现在输入中的无理数 |
| 活动域量化 | `exists (x: Real) in data. phi` | 遍历给定轨迹的数据集合 A_M |
| 未来 eventually | `eventually during I (phi)` | 在给定轨迹中寻找未来／当前见证，是否允许当前由 I 决定 |
| 未来 until | `(phi) until during I (psi)` | 保留 main.tex 对 [t,u) 的检查 |
| 一般区间 | `[a,b]`、`[a,b)`、`(a,b]`、`(a,b)`、无穷上界 | 有理端点及精确开闭边界 |

`forall`、`||`、`=>` 可以作为缩写。字符串和整数不是当前 `main.tex` 实数核心已有的排序；与 Cedar 的类型系统连接需要额外定义。

例如 `exists (x: Real). x*x == 2` 为真，而在全为有理数的活动域上 `exists (x: Real) in data. x*x == 2` 为假。两类量词不能合并。

输入适配层必须支持每个时间戳的关系快照、同时多事实、空快照和固定元数关系。可通过事件字段到关系的映射实现，不一定新增位置式关系语法。不能把同时事实随意拆成有先后顺序的时间点。

若暴露独立 FO 层，还需访问 `Time`、`Data` 及带时间参数的展平关系，区分 FO 活动域 D ∪ A_M 与时间逻辑活动域 A_M。

建议保留原 Dogwood 模块，新增独立约束逻辑模块，并提供类似 `evaluate(trace, at=t, formula)` 的有限轨迹求值接口。过去时算子、候选请求插入和授权结果之间的协议是额外扩展，当前 main.tex 已明确不将它们视为未来时语法的一部分。

尤其不能因为量词消去输出了活动域 FO，就假定它可被直接编译成现有 Dogwood 的有界过去时语法；需要新的 FO 后端或单独的可表达性证明。

## 6. 候选研究路线与完成标准

### 6.1 Dogwood 风格的增量并行后端

为固定公式的子公式维护关系表或摘要，新事件到达后并行更新原子匹配、合取、投影、时序候选和聚合。对适用片段先建立明确的状态表示。

主要缺口：

1. 新数据值和新赋值的历史信息如何恢复或保存。
2. `since` 的持续条件、窗口失效和候选删除如何正确维护。
3. 聚合的分组、去重、溢出及错误语义如何与 Dogwood 一致。
4. 状态和门地址布局如何支持 DLOGTIME 局部连线查询。
5. 状态大小及更新工作量是否优于完整重算。

有界时间窗不意味着常数空间：窗口内事件数可以任意增长。只有另加速率约束时，才能由时间窗推出事件数上界。

### 6.2 分阶段交付

- 第一阶段：固定 Dogwood 版本，定义共同语义片段、输入编码、事件映射和性能基线。
- 第二阶段：给出明确的增量状态及更新算法，证明状态不变量和求值正确性。
- 第三阶段：证明更新／输出的 uniform TC⁰ 上界及具体规模、空间界。
- 第四阶段：实现 CPU 原型，必要时增加 GPU 后端，比较延迟、吞吐量、总工作量和内存。
- 第五阶段：建立无限域 NRA／LIA 消去结果与新后端的连接；保持原逻辑结论，不用 Dogwood 子片段替代它。

宣称完成在线算法，需要证明和实现共同支持相同的语义范围。宣称性能优势，需要在相同语义、窗口和数据条件下实验；不能用“TC⁰ 常数深度”直接推出比 CPU 线性扫描更快。

## 7. 参考资料

- 本地规范：`overleaf/main.tex`。
- 最终证明与验证：`formalization-final/README.md`、`formalization-final/VALIDATION.md`。
- CAV 2027 CFP：https://conferences.i-cav.org/2027/cfp/
- Benedikt–Libkin, Relational Queries over Interpreted Structures：https://homepages.inf.ed.ac.uk/libkin/papers/jacm-pods97.pdf
- Benedikt–Hrushovski, Embedded Finite Models Beyond Restricted Quantifier Collapse：https://arxiv.org/abs/2304.09231
- Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication：https://www.cs.rutgers.edu/~allender/papers/division.pdf
- Dogwood 时序语言：https://dogwood-policy.github.io/dogwood/guide/04-temporal-expressions.html
- Dogwood 形式规范：https://dogwood-policy.github.io/dogwood/guide/08-formal-specification.html
- Dogwood API：https://github.com/dogwood-policy/dogwood/blob/main/dogwood-docs/guide/07-api-and-workflow.md
- Dogwood Local Engine 实现及性能说明：https://aws.amazon.com/blogs/opensource/introducing-the-dogwood-local-engine-temporal-governance-for-agent-actions/
