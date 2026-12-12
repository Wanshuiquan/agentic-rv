# Lean → Peregrine → Rust 可行性实验

本实验将在线 Since 监控器的三个控制函数从 Lean 生成 Rust，在独立的 Cargo 包里运行。**目前可以自动生成控制逻辑，直接抽取含有理数和队列的完整状态转移仍有阻碍。** 生产版 `crv-rust` 和原有 Lean 工程保持原样。生成的 Rust 可在 [generated/](generated/) 直接审阅。

## 复现

在仓库根目录运行以下命令。默认路径面向 Linux x86_64 和 glibc，需要 Bash、curl、sha256sum、tar、Elan、Lean 4.36.0、Cargo、Rust 2024 edition 和命令行 Z3。首次运行需联网获取固定版本的工具和 Cargo 依赖。

```bash
./experiments/lean-peregrine/run.sh
./experiments/lean-peregrine/run.sh all
```

| 模式 | 检查内容 |
|---|---|
| 默认 `test` | 重新抽取，逐字节比对 3 个 Rust 文件和 44 行 Lean 求值表，运行 release 测试 |
| `bench` | 在 `test` 之后测量增长趋势 |
| `proofs` | 在 `test` 之后用 Lean 检查 [Proofs.lean](Proofs.lean) |
| `all` | 运行 `test`、证明检查、基准测量，并与 `peregrine rust Kernels.lean --entry …` 直接生成的原始 Rust 逐字节比对 |
| `probe` | 单独尝试原始的两个 `step` 定义，失败返回非零，保留诊断 |
| `parts` | 单独测试普通布尔分支、列表尾部追加、有理数减法和区间上界检查 |
| `refresh` | 有意更新内核或工具链时，写入新的 [生成物](generated/) 并测试 |

`proofs`、`all`、`probe` 和 `parts` 读取已有的 `formalization/crv-lean` 构建结果和共享的 Mathlib 缓存。需保证本地 `CrvBlock4.SinceQueue` 及其依赖已从当前源码构建。冷加载整个 Mathlib 在机械硬盘上可能耗时数分钟。脚本将工具、原始 AST、Peregrine 原始输出和 Cargo 构建目录放在仓库的 `.tmp/lean-peregrine/` 下。

工具链固定在 [lean-to-lambdabox 的 baa1fb6](https://github.com/peregrine-project/lean-to-lambdabox/tree/baa1fb64c6db3a39edb5c3b00a007727699640e2) 和 [peregrine-tool 的 2aff869](https://github.com/peregrine-project/peregrine-tool/tree/2aff8695b947062d7da358c932c21abe80ee4b05)。[run.sh](run.sh) 从上游公开的 Cachix 构建缓存获取 CLI，校验 SHA-256，用主机的动态加载器执行，无需系统级 Nix 或 Rocq。缓存失效或其他平台可以指定 `PEREGRINE_BIN` 为兼容 CLI 路径。

## 抽取范围与信任边界

[Extract.lean](Extract.lean) 通过 `#erase` 生成 LambdaBox AST 和内联指令，再交给 `peregrine rust`。前端打印 ML 签名时对自定义枚举给出 `emitting unit instead` 警告。Rust 后端读取 AST 并推断类型，输出保留了全部动作构造子。为适配 Rust 的 `include!`，脚本把文件头的 lint 属性移到模块外侧，并加上生成来源注释。函数体未经编辑。

| 位置 | 职责 |
|---|---|
| [Kernels.lean](Kernels.lean) | `singleAction` 决定清除、保留或替换唯一锚点。`queueStart` 决定清空、入队或进入扫描。`queueNext` 决定弹出队首或返回判定 |
| [Proofs.lean](Proofs.lean) | 用有理数和列表解释这些动作，连接到 [CrvBlock4 的状态转移和时序规格](../../formalization/crv-lean/CrvBlock4/SinceQueue.lean)，对扫描调用次数计费 |
| [src/bindings.rs](src/bindings.rs) | 布尔量和动作类型的桥接。每个控制器复用一个分配区，每次调用前重置，返回值不保留任何生成代码中的引用 |
| [src/lib.rs](src/lib.rs) | Rust 手写的执行循环、状态存储、`VecDeque` 原地更新、`ExactRat` 算术、区间检查和计数器 |

普通 Lean `if` 在这个版本上会将 `Decidable` 投影带入 AST，生成 Rust 时遇到 `unhandled tProj on .Decidable`。直接匹配布尔值可以通过，但初版在热路径上产生闭包。最终使用 `Bool.casesOn`，使非柯里化入口直接生成 Rust 的 `match`。

### 检验设计

- [Oracle.lean](Oracle.lean) 在 Lean 中求值所有 32 + 4 + 8 组输入，包括宿主不会构造的情况。Rust 测试逐项比对，另外检查每个控制器预热后重复 65,536 次调用的分配区容量。
- [parity.rs](tests/parity.rs) 对 7 个区间、8 种时间增量序列、256 种布尔轨迹逐前缀检查。14,336 个四事件实例共做 57,344 次前缀检查，覆盖相同时间戳、开闭端点及无穷上界。对照包括直接枚举历史见证和现有 Rust 原地实现。另测大有理数和 4,096 项批量过期、清空。
- [z3.rs](tests/z3.rs) 用独立的 QF_LRA 公式检查五个区间和十二个前缀，共 60 项，拒绝 `unknown` 或结果条数不符。
- [scaling.rs](benches/scaling.rs) 固定重复时间戳。FIFO 采用区间 `[1,∞)`，每次入队且从不过期。单锚点采用 `[0,0]`，混合清空、保留和替换。每次从新状态开始，预热一轮，原地版取 31 次中位数，克隆版取 5 次中位数。输出为整条轨迹的耗时，单位是纳秒。

## 结果与解释

2026-12-12 在仓库基线 `6c77c70` 上运行，AMD Ryzen 9 5950X，Linux x86_64，rustc 1.100.1，Z3 4.17.0。实验包的六个测试全部通过。五条主要 Lean 定理的 `#print axioms` 均只列出 `propext`、`Classical.choice`、`Quot.sound`。

### 直接抽取的边界

[Probe.lean](Probe.lean) 直接引用生产规格中的两个入口。`probe` 和 `parts` 是诊断命令，此版本预期返回非零。默认对每个 Rust 生成任务分别限时 120 秒和 30 秒，可通过 `PROBE_SECONDS` 覆盖。详细日志在命令打印的独立输出目录中。

| Lean 输入 | AST 校验和无类型中间处理 | Rust 后端结果 |
|---|---|---|
| 三个动作函数 | 通过 | 成功生成并由 Cargo 编译 |
| 原始 `SingleAnchor.step`、`SinceQueue.step` | 通过 | 各自 120 秒超时，未产出 Rust 文件 |
| `if x then false else true` | 通过 | `unhandled tProj on .Decidable` |
| `(xs : List ℚ) ++ [x]` | 通过 | `unhandled tProj on .HAppend` |
| `(x : ℚ) - y`、`CRV.upperOkQ` | 通过 | 各自 30 秒超时 |

另外手动对两个完整 AST 运行 `peregrine ast typed`，各自 30 秒超时。两者分别用 `rust -O0` 重试也在 75 秒内未完成。由此可把复现范围缩小到需要类型重建的路径。超时本身无法证明编译永不终止，也无法确定内部根因。

### 可运行版本的耗时

下表是一轮 release 测量的中位数，单位为微秒，数值对应全部 n 个事件。每次复跑会打印新的 CSV 数据。

| n | FIFO 生成控制 | FIFO 手写原地 | FIFO 手写克隆 | 单锚点生成控制 | 单锚点手写 |
|---:|---:|---:|---:|---:|---:|
| 1,024 | 28.55 | 19.75 | 6,322.88 | 13.00 | 46.94 |
| 2,048 | 51.21 | 38.98 | 14,056.39 | 25.93 | 93.25 |
| 4,096 | 101.95 | 77.50 | 65,521.09 | 50.68 | 186.65 |
| 8,192 | 204.50 | 155.30 | 254,156.14 | 98.98 | 362.03 |

在这条 FIFO 轨迹上，最后一次翻倍时两个原地版本约耗时两倍，克隆版约为 3.9 倍。8,192 个事件时生成控制版 FIFO 比手写原地版多耗时约 32%。生成版还包括调用计数和分配区重置。单锚点实验版原地更新，直接用零表示新候选的年龄，现有 Rust 的 `step` 会通过 `step_pure` 重建状态并克隆区间。两者的常数差不能单独归因于编译器。

### 证明能覆盖到哪里

在良构区间和非递减时间戳下，`queueStep_correct` 对接了 `sinceSpec`。当区间包含零且单锚点保存 FIFO 中最新的候选时，`singleStep_refines_queue` 给出判定一致性和下一状态关系。`queueRunScanCalls_empty_le` 证明从空队列处理 n 个事件时，Lean 解释器调用 `queueNext` 至多 2n 次，每次扫描的最终返回也计入其中。每个事件至多两次调用 `queueStart`，每个锚点至多入队和移除各一次。

这些结论支持在队列原语均摊常数、精确算术和单次控制决策按单位计费的模型下分析线性总工作量。大整数位复杂度、内存分配器、编译器、Rust 执行循环与 Lean 解释器之间的精化，均未纳入该机器证明。Rust 侧的调用计数是实验观测。队列可保留历史峰值容量，重复时间戳还可让有限时间窗包含任意多个候选。分配区测试只覆盖生成函数的临时存储。

建议目前保留手写的数据结构和精确数值层。下一步优先验证 Rust 执行循环与 Lean 动作解释器的对应关系，再决定是否扩大自动生成的范围。
