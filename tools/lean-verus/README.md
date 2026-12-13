# 从 Lean 生成 crv-core 的 Verus 接口与规格

编译器读取 Lean 检查过的定义和定理类型，按登记的 Rust 类型、方法和借用规则生成 Verus 声明。它能生成完整的 `spec fn` 和带有合约的 `exec`、`proof fn` 接口。Rust 实现、Verus 证明体和循环不变量留在 [crv-core](../../crv-rust/crates/crv-core/src) 中。Cargo 和 Verus 共用同一份可执行代码。规格翻译只用本地规则，不调用 LLM 或外部服务。

[覆盖清单](COVERAGE.md) 给出每个已接入符号的 Lean 来源，以及逐模块的分母。普通 Rust 函数、已有 `external_body` 和无解释规格单独计数。主表只统计公开与受限公开声明。外部函数变动表另计私有执行函数。索引器不展开其他宏。七个私有执行合约在 [baseline.py](baseline.py) 中逐名登记，绑定器会拒绝其他私有目标、可见性变化，以及将已登记函数改回外部实现。

目前覆盖所有已索引的公开和受限公开 Verus 规格、执行函数合约、证明函数合约和外部函数合约。登记的直接来源分为原工程、工具内的 Lean 模型与定理、Lean 库声明。工具内的模型负责表示约定、错误优先级等工程语义。每一类都可能用到手写的翻译规则。

## 从无解释规格迁移到可检查定义

[baseline.py](baseline.py) 固定了 `2fc1065` 时的 31 个公开无解释规格及 55 个公开外部函数。检查要求这 31 个符号逐一保留、具有定义并关联 Lean 生成入口。Rust 索引器也会拒绝在所解析的生产 `verus!` 块中引入私有无解释规格、私有公理和未检查的私有证明。删除函数、移到普通 Rust 或只生成外部合约都不会计为已验证实现。

截至 `562408c`，已有 14 个原有外部函数转由 Verus 检查实现，剩余 41 个公开和 4 个私有外部函数。外部类型规格从 11 个降为 2 个。

## 数值层的验证范围

[覆盖清单](COVERAGE.md#外部函数变动) 对照 `562408c` 时的 45 个外部函数，分别列出同名实现、新增外部函数和无法确认去向的符号。截至 `8d7d766`，16 个公开数值实现已通过检查。加入两个私有转换函数后，当时有 25 个公开和 6 个私有外部函数。[TRUSTED.md](../../crv-rust/TRUSTED.md) 记录每项假设和外部类型规格。

- [整数实现](../../crv-rust/crates/crv-core/src/int_num.rs) 保留 `i128` 快路径。大数使用带符号、小端的 32 位数位。Verus 检查进位、借位、逐行乘法和长除法。正除数时，负被除数也满足 `a = d * q + r` 和 `0 ≤ r < d`。除数能转成 `usize` 时按字做除余，多字除数先跳过短于除数的高位前缀。
- [有理数实现](../../crv-rust/crates/crv-core/src/num.rs) 保留同分母捷径。构造和四则运算使用欧几里得算法约分。内部证明检查正分母、交叉乘积等式和互素性。[Rational.lean](Rational.lean) 也覆盖原始分母非法时的比较规则。四则运算的合约只适用于合法输入。
- [数位模型](Big.lean) 给出数位的整数值、转换和乘积比较合约。[NumericLower.lean](NumericLower.lean) 只接受 `Ordering` 的三个构造器均有方程的比较定义。两类大数通过 `Arc` 共享不可变存储，克隆保留完整表示。
- 原生 `BigInt`、`BigRational` 通过 `OnceLock` 缓存。外部传入的值保留原始载荷，算术结果在首次借用原生表示时按数位构造。原生包装类型的比较、哈希和调试格式化也可能触发首次借用。重建需要 O(数位数) 时间，可能分配内存或等待其他线程初始化。Verus 的数学值只依赖数位。缓存新增一个不透明外部类型规格，原生值和数位的一致性仍依赖普通 Rust 互操作代码。

大数逐行乘法对长度为 m 和 n 的非空数位数组进行 m × n 次乘加。相比第三方库，较大输入的成本可能变化。这些数学正确性证明没有给出 Rust 的完整复杂度或性能保证。

以下表示选择会影响接入代码。

- `BigIntVal(value)` 和 `BigRat(value)` 仍能构造大数，`.0` 通过只读解引用访问。原元组结构体的解构、移出字段和原地修改不再支持。大数分支为带符号的 32 位数位及其封装增加堆存储。小数值分支不需要这份存储。
- `int_formula_horizon_spec` 的 ghost 端点采用可选的数学整数对，便于精确表示有理数运算。Rust 的运行时端点类型保持不变。
- LRA 的常规环境长度按 `usize::MAX` 饱和。Philly 编译器在转换前用 `core_formula_exact_env_spec` 计算精确需求。变量下标至多为 `usize::MAX`，因此需求上界为 `usize::MAX + 1`。Verus 检查了边界 `Tp(usize::MAX)` 的两种长度。
- `IndexedTrace::active_domain_values` 在一次遍历中按有理数值全局去重。后置条件保证合法性、无重复、来源及覆盖，返回顺序由测试检查。逐项查重的最坏比较次数随输入元素个数呈平方增长，未证明 Rust 的复杂度界。

## 排序、快照和量词检查

与 `8d7d766` 相比，以下 7 个原外部实现都有 Lean 生成合约并通过 Verus 检查。提交 `c3886fd` 时还剩 22 个公开和 2 个私有外部函数。

- [SortDedup.lean](SortDedup.lean) 在整数和有理数上实例化同一定理，使用 [CRV.sortDedup](../../formalization/crv-lean/CrvBlock3/SortedCells.lean) 的长度、严格有序和成员等价定理。两个私有排序函数都保证按值双向包含。有理数要求正分母，按照交叉乘积比较。实现稳定归并原始下标，等值时保留最早的输入表示。这一选择由 [差分测试](../../crv-rust/crates/crv-core/tests/sort_snapshot_refinement.rs) 和私有单元测试检查。
- [Big.lean](Big.lean) 的 `cloneRep_view` 生成两种快照克隆的 `res == *s` 合约。`Snapshot` 和 `IntSnapshot` 通过 `Arc` 共享只读关系。空快照需要一次堆分配，克隆成本为常数。对共享副本首次写入时，普通 Rust 的 `Arc::make_mut` 会复制关系数据。切片后的读写隔离由测试覆盖。
- [LiaStructure.lean](LiaStructure.lean) 和 [LraViews.lean](LraViews.lean) 生成 `is_no_ex_z`、`has_no_bound_ex_z_tp` 和 `has_no_bound_real_lra_tp` 的合约。遍历使用显式栈，检查 `Tp` 时按深度复用同一组绑定标记。测试覆盖兄弟分支的作用域恢复，以及 128 KiB 栈上的 16,384 层公式。

归并使用两组线性大小的下标缓冲区。非降序输入可以跳过归并。严格降序输入可直接反向读取，遇到相等项则回到稳定归并。这两种有序情形和全等输入只需 O(n) 次比较。接近降序的输入可能先扫描较长前缀。

[SortDedup.lean](SortDedup.lean) 中的 `sortDedupComparisonBudget` 证明了抽象比较次数上界。归并两个总长为 n 的非空段，先比较一次边界，实际合并至多再比较 n − 1 次。按两半递归，每层合计至多 n 次。若前置扫描和最终去重各至多比较 n 次，则总计至多 n × (⌈log₂ n⌉ + 2) 次。零长度时预算为零。该证明未把 Rust 的每一次调用与预算模型形式化关联。Verus 检查功能合约和终止性。实际耗时还受分配开销和数位长度影响。

## 查询、投影和区间滤波

相对 `065fd7f`，5 个编译入口、两个 Philly 折叠和 LRA 求值入口的执行体通过 Verus，剩余 4 个外部函数都有 Lean 生成合约。绑定器按字节只读核对这些合约，连 `write` 也不能改写。检查还会拒绝新增外部函数、丢失原有公开接口、把接口移到普通 Rust，或漏掉已登记的生成来源。

| 运行路径 | 已检查的性质 | 仍需验证的实现 |
|---|---|---|
| LRA | `compile_lra`、仿射与参数矩阵的语义、查询良构、环境宽度、时间窗、求值前置检查、参数矩阵的实例化和一维实数判定、`try_eval_plan` 的一般仿射查询实例化、虚拟代入和时序执行 | 批量入口的调度 |
| LIA | `compile_lia`、仿射与参数矩阵、互补上下界、参数周期与样本数、单侧单位不等式和零切片见证、求值前置检查、有界周期的一维切点判定 | `lia_query_is_wf` 的一般仿射摘要和投影、`try_eval_lia_plan` 的 Cooper 消元与执行 |
| 两类 Philly | `compile_lra_philly_rqc`、`compile_lia_philly_rqc`、输入检查、窗口内语义和错误顺序。两条折叠路径均已证明变量分离、候选完备性、代入、嵌套消元和错误条件。整数路径还证明了缩放和整除约束 | 编译后的通用求值入口，见 LRA、LIA 两行 |
| NRA | `compile_nra`、查询良构、环境长度、有理多项式与原子求值、布尔短路、精确有理点采样、区间滤波的确定结论、稠密多项式加减乘、Horner 求值、有理根剥离、部分 Sturm 与多项式除法步骤 | `eval_nra_plan` 的嵌套消元和执行、`nra_decide_1` 的一般实根隔离及覆盖 |

[locality.rs](../../crv-rust/crates/crv-core/src/locality.rs) 证明按过去和未来跨度截取窗口后，锚点处的语义保持不变。实数与整数两条路径都覆盖活动域量词、相同时间戳、双向时序算子和切片中的全局事件编号。批量入口和普通 Rust 方法不自动继承单锚点的 Verus 证明。

通用编译器在显式工作栈上构造计划。LRA 和 LIA 直接保留投影，NRA 保留实数量词。旧的作用域收紧与部分编译期消元不再是这些入口的必经路径。LIA 在编译时折叠相同表达式上的互补非严格不等式，并为消掉的自由变量补足环境需求。NRA 的求值器对单个原子中统一的高次幂按奇偶性降次。小型 NRA 计划在首次通过校验后可缓存与环境和轨迹无关的符号投影，降次与缓存仍依赖求值入口的可信合约。推迟消元可能改变重复求值成本、计划的形状以及 LIA 周期预算的判定时机。生成的通用编译合约约束成功结果，未证明所有输入的接受集合或资源成本与旧版相同。

[PresburgerEvalModel.lean](PresburgerEvalModel.lean) 证明，对缩放后只含同向单位不等式与不等关系的合取或析取，任意正周期都有一个满足公式的整数倍。Verus 证明 `unit_has_unbounded_solution` 成功时，每个环境都有这样的倍数。未命中该充分条件时仍走通用投影逻辑。原实现对两个嵌套投影下的 256 条同向约束预留 8,405,248 项，在 192 MiB 地址空间限制下返回 `ModulusPeriodOverflow`。现在该查询直接得到真值。

对于连续两层存在投影，候选向量的预估字节数超过 16 MiB 或预留失败时，求值器先试 `project_on_zero_slice`。对比较合取，它固定外层变量为零，用整数区间算法找内层见证。生成器检查 `CRV.ConstIntAffineExpr.split_reconstruct` 的仿射等式和 `zeroSlice_sound` 的量词顺序。Verus 证明有见证时原查询为真。若排除表有 E 项，逐个核对候选在最坏情况下需要 O(E²) 次比较。

零切片没有见证时，求值器按联合周期和切点逐个代入 Cooper 候选。完整矩阵保留依赖外层变量的守卫。只要一个候选有解就可以返回真，全部判假才返回假。符号消元与流式求值共用候选枚举器。阈值只控制单个向量的策略选择。若整式周期过大，按阈值切换的路径会重试原来的分解算法。

Lean 的 `liaStreamTwo_exists` 证明两层存在量词的等价变换。`liaStreamTwo_decide` 进一步把实际单变量决定器 `CRV.tieredLiaDecide1` 接到短路扫描，要求规范化和去重后仍覆盖所有原始切点值。Rust 中的规范化、遍历、替换和单变量决定器与该模型的一致性仍需验证。

若两个投影之间有一层否定，查询要求存在同一个外层值，使所有内层候选都不成立。此时不能逐个交换量词。求值器先试外层零点，再取联合周期的基础余数与每个外层切点左右各一个周期内的整数，逐点在原矩阵上判定内层无解。联合周期包括与内层变量无关的同余原子。`liaStreamAlternating_any` 将外层切点去重、逐点判断和 `CRV.tieredLiaDecide1` 连到原始交替量词语义。证明使用仿射线性化保真、周期整除与单切点采样定理，仍要求内层切点值覆盖。Rust 端维护访问过的不同切点，并且一次只生成一个切点的邻域。

`liaStreamCandidates_length` 与 `liaStreamOuterSamples_length` 分别给出内层替换和外层样本的完整列表长度。各自有 D 个切点、周期为 M 时，长度为 M + D × (2M + 1)。短路可以减少探测次数。公式没有计入构造每个替换式和单变量判定的成本。切点集合和单次判定仍需要内存，整个求值器没有 16 MiB 的空间保证。

[资源回归](lia-resource-regression.sh) 在隔离副本中基于现有合约验证预期结果，再对测试进程施加 192 MiB 地址空间限制。前三组输入分别保留所有下界、把最后一项换成上界 16384、把上界降至 16383。第三组需要非零外层见证。第四组对第三组的内层投影取反，外层零点即为见证。脚本还在同一个内存限制下对 192 个带区间守卫和同余关系的有界查询进行穷举，分别与两种候选存储策略比较。其他量词结构仍可能因分配失败而返回错误，底层无条件成功分支仍属于信任边界。

[NraPrimitives.lean](NraPrimitives.lean)、[Representation.lean](Representation.lean) 和 [FiniteFallback.lean](FiniteFallback.lean) 把 Horner 求值、Cauchy 界两端的符号以及确定判定的可靠性关联到 [CertifiedIntervalFilter](../../formalization/crv-lean/CrvBlock6/CertifiedIntervalFilter.lean)。Verus 在每个 Horner 步骤证明四个端点乘积包住整个区间的取值，再按三值逻辑组合。确定真提供实数见证。确定假要求两端为假，网格覆盖中间的闭区间，且所有网格单元都为假。合约容许返回 `Unknown`，没有声称与 Lean 的每个 verdict 一致。若公式节点及系数总数为 n，网格有 g 个单元，直接计数的上界为 O(n(g+1)+g log(g+1)) 次节点访问及有理数操作。这个估计不包括精确大数位运算成本，也没有建立 Rust 总运行时间的机器证明。

## 使用

在仓库根目录运行。默认命令只检查源码，临时产物在根目录的 `.tmp/lean-verus/`。

| 命令 | 作用 |
|---|---|
| `./tools/lean-verus/run.sh interfaces` | 只跑 Lean，输出带实现空位的 `interfaces/*.rs.in`。空位使用 `compile_error!`，避免把未实现代码当成已证明代码。 |
| `./tools/lean-verus/run.sh check` | 生成、解析并比较生产声明及覆盖清单。出现差异时输出 diff 并返回非零。 |
| `./tools/lean-verus/run.sh write` | 通过签名和范围检查后，原位更新受管理的声明和清单。保留执行体与证明体。 |
| `./tools/lean-verus/run.sh test` | 运行 check、覆盖完整性检查、Lean 输入变更测试、Rust 解析测试和 Python 绑定测试。 |
| `./tools/lean-verus/run.sh verify` | 运行 test、`cargo verus verify -p crv-core`、31 个错误实现的反例测试和 `cargo test -p crv-core`。 |
| `./tools/lean-verus/lia-resource-regression.sh` | 在 Linux 上独立复核受限内存的整数投影样例。 |

Linux 环境需要 Bash、Python 3.10+、Elan、[项目指定的 Lean](../../formalization/crv-lean/lean-toolchain)、Rust 2024 工具链、Cargo 和仓库的共享 Mathlib 构建缓存。先按根目录 [AGENTS.md](../../AGENTS.md) 准备 `formalization/.lake/packages`。Rust 索引器有独立的 [Cargo.lock](index/Cargo.lock)，首次构建可能需要下载依赖。已有缓存时可以设 `CARGO_NET_OFFLINE=true`。验证还需仓库 [Rust 环境](../../crv-rust/README.md) 的 Verus、Z3 和路径依赖。脚本优先使用 `dependency/verus-0.2026.09.20-x86-linux`。

[lean_build.py](lean_build.py) 用 `lean --src-deps` 查找依赖，从源码构建所需的 crv-lean 模块。共享包只读，不复用原工程的本地编译结果。缓存键包含 Lean 工具链、Lake 锁文件、Mathlib 入口和本地传递依赖。运行时临时目录、Cargo target 与本地 Lean 模块都在仓库 `.tmp/` 内。首次运行需要编译依赖，后续运行会重用本地缓存并重新执行入口。

## 一个完整例子

[CRV.signSplitBoundQ](../../formalization/crv-lean/CrvBlock2/SignSplit.lean) 为 `A * z op B` 计算常量判定或阈值。原函数仅保证返回值表示合法。[Frontend.lean](Frontend.lean) 现在还生成 [sign_split_bound_spec](../../crv-rust/crates/crv-core/src/rqc.rs)，由以下后置条件引用。

```rust
ensures
    res.wf(),
    sign_split_bound_spec(a.view_rat(), b.view_rat(), op, res),
```

系数为零时，常量判定必须与比较结果一致。非零时，比较方向取决于系数的符号，阈值必须等于 B/A。规格通过整数交叉乘积表示等式，允许同一有理数使用不同分母。[NumericSignSplitModel.lean](NumericSignSplitModel.lean) 在正分母前提下证明了该关系的 Lean 模型等价于原函数，并复用了原有实数语义定理。这个证明没有覆盖生成的 Rust 文本或 `BigRat` 的实际内存表示。

[test_source.py](test_source.py) 在隔离副本中把 Lean 模型 `Interval.wf` 中左右边界判定的 `∧` 改为 `∨`，重新编译这个模块，并要求生成的 Verus 表达式从 `&&` 变成 `||`。另一项测试在 Lean 中把有理数比较的“小于”分支改写为交换左右参数的“大于”，并检查生成合约中对应分支的运算符及投影下标。交换 Lean 排序成员等价式的左右两侧时，整数和有理数的两条包含断言也必须交换顺序。交换 Lean 环境长度判定的两个分支时，生成的LRA 执行合约也要交换这两项。各 Lean 入口还在编译时检查不支持的实例、缺少的构造器、布尔优先级等情况。

[verify.sh](verify.sh) 在临时工作区注入错误实现，涵盖算术、归并、快照、变量作用域、查询和线性判定、事件时间检查、整数投影、无穷远方向和网格缺口。每个变体都必须在指定的生成后置条件处被 Verus 拒绝。编译失败或其他错误不能代替该检查。日志保存在 `verify.log`、`mutant-*.log` 和 `tests.log`。

## 接入新声明

1. 找到原始 Lean 定义或定理。如果 Rust 有额外的表示约束，就在工具内定义显式模型并证明它和原定义的关系。类型映射、借用策略、位宽和错误返回约定需要单独审查。
2. 在现有入口中登记映射，或把新的 Lean 入口加到 [driver.py](driver.py) 的 `ENTRIES`。用 [LeanVerus.emit](Emit.lean) 输出模块、所属类型、名字、模式、Lean 来源和声明文本。每行一条 JSON，禁止打印其他内容。为新规则加入不能接受的输入，并把新模型定理纳入公理检查。
3. 执行 `interfaces` 预览。对已有代码，生成的签名必须匹配可见性、参数名、借用、返回绑定和类型。新函数可从预览中取出接口，在对应的 `verus!` 块中提供单一实现。需要把原本普通的 Rust 函数移入 Verus 时，单独审查该次迁移。
4. 运行 `check` 查看差异，确认没有弱化前置条件与结论的对应关系，再执行 `write` 和 `verify`。提交源定义、编译规则、生成后的 Rust 及清单。不要提交临时预览。

[index](index) 使用与仓库匹配的 `verus_syn` 解析 Rust 和 `verus!`。绑定键是模块、所属类型和函数名。[binding.py](binding.py) 在临时目录复解析整个候选模块并核对签名 token 与 UTF-8 字节范围。重名、缺失、模式错误、无解释目标、越界替换以及外部合约变化都会使绑定失败。所有补丁通过检查才写回。公开声明和登记的私有合约索引在 `.tmp/lean-verus/inventory.jsonl`，其中 `private` 标记私有目标，`signature` 为 Rust 签名，`emitter` 为编译入口，`source` 为 null 表示尚未接入。完整性测试也会拒绝漏接的外部合约。

## 证明和信任边界

| 证据 | 范围 |
|---|---|
| [NumericModel](NumericModel.lean)、[Interval](Interval.lean)、[FrontendBoundsModel](FrontendBoundsModel.lean) | 有理数视图、计算型区间判定、上下界次序和原数学定义之间的关系。 |
| [Finite](Finite.lean)、[FiniteFallback](FiniteFallback.lean) | 对登记的有限构造器求值，检查分支覆盖。回退行为依赖输入判定的可靠性和已有精确判定规格。 |
| [TraceWindowsModel](TraceWindowsModel.lean)、[PlansModel](PlansModel.lean) | 轨迹切片、索引和查询计划投影。快照、查询编码和环境大小的对应关系有显式前提。 |
| [LiaSamples](LiaSamples.lean)、[LiaHellyContracts](LiaHellyContracts.lean)、[RqcExtras](RqcExtras.lean) | 样本数量、有序性、原始根的覆盖及是否进入排除表扫描路径。这些结论不提供整个 Rust 程序的工作量、并行跨度或墙钟时间保证。 |
| [LraTemplates](LraTemplates.lean)、[LraVirtual](LraVirtual.lean)、[LraCollapseIndices](LraCollapseIndices.lean) | 模板变量重编号、消去目标变量后的投影、候选下标范围等。依赖合法非负下标、机器范围和公式编码。 |
| [LraRuntimeModel](LraRuntimeModel.lean) | 区分输入错误、执行错误和求值语义。将原始折叠与编译定理用于满足视图对应条件的输入。公式与仿射查询的视图已有定义。编译、求值和部分判定仍依赖外部合约。 |
| [Big](Big.lean)、[Snapshot](Snapshot.lean) | 数位的数学值、嵌套关系、合法性和快照成员谓词。原生大数与数位的一致性依赖转换代码。 |
| [RealAst](RealAst.lean)、[RealEnv](RealEnv.lean)、[RealEval](RealEval.lean)、[RealExpr](RealExpr.lean) | 实数表达式、公式和计划视图、环境需求、窗口内求值与时间索引。外部入口尚未证明其实现满足这些定义。 |
| [PresburgerEvalModel](PresburgerEvalModel.lean)、[PresburgerEnv](PresburgerEnv.lean)、[LiaAdmission](LiaAdmission.lean) | Lean 模型中的整数公式与计划求值、重定基址、编译正确性和查询结构。私有 Verus 辅助定义描述准入策略，集合折叠与 Rust 有序映射的对应、形状预算和实现的一致性仍需证明。 |
| [NraPrimitives](NraPrimitives.lean)、[NraPlan](NraPlan.lean) | 布尔公式良定义、无穷远符号、实数存在量词语义和计划求值。Sturm 实根隔离及精确判定程序仍受信任。 |
| [Audit](Audit.lean) 和各入口的检查 | 模型定理使用的公理限于 `propext`、`Classical.choice`、`Quot.sound`。Verus 检查非外部实现的证明义务。 |

[LraSeparation](LraSeparation.lean) 按 Lean 方程修正了原手写规格在两种边界输入上的行为。穿过绑定器时，负数表示的缺失目标仍然缺失。关系分离的剩余计数超过参数个数时，先递减到有效范围再处理。正常调用使用实际参数长度和非负变量下标。两处变动都在 ghost 定义中。

生成器只支持登记过的 Lean 片段。Lean 内核没有验证整个编译器、名称与表示映射、Verus 打印器或 Rust 绑定器。Verus 验证通过也无法排除翻译遗漏或规格过弱。代码评审应同时核对模型与原定义的桥接、生成后的条件以及 [TRUSTED.md](../../crv-rust/TRUSTED.md) 中的假设。普通 Rust 的解析器、优化器和调度路径仍需独立验证。
