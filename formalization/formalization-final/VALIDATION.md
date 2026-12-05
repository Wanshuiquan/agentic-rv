# 最终验证记录

日期：2026-11-30。验证目录：`formalization-final`。

## 1. 全部 Lean 编译通过

运行命令：

```sh
UV_USE_IO_URING=0 LEAN_NUM_THREADS=2 lake build
```

最终退出码 **0**，`Build completed successfully (19450 jobs)`。
597 个保留的原始 Lean 源文件，加上新增的 `FinalAudit.lean`，共 **598 个本地模块**均有本目录生成的 `.olean`。
开始验证时，本项目的 `.lake/build` 不存在；未复制或使用原项目的编译产物。
只独立复制了固定版本的第三方依赖缓存。

初次完整编译已通过全部原始证明；新增审计脚本的文档注释及计数变量类型修正后，默认构建全部通过。两次日志均保留。

- [最终构建日志](validation/build.log)
- [首次源码重编译日志](validation/build-initial.log)
- [编译产物覆盖](validation/artifact-coverage.json)

## 2. 待证结论未改变

597 个保留的 Lean 证明／定义文件与原目录逐字节一致。
六个最终定理的文件、Statement 定义和传递语义依赖均未修改；审计输出再次检查了它们的类型。
构建配置只增加了默认执行的 `FinalAudit` 目标。

范围保持原样：固定公式、已授权的规范化编码；NRA／FO 保留实数语义和不受限实数量词；LIA 是独立的整数 `EmbeddedFormula` 语义。没有新增旧变长事件流到新编码的 TC⁰ 转换结论。

- [六个最终定理](Extensions/UniformTC0/UniformCompletion.lean)
- [迁移记录](validation/migration.json)
- [源码哈希](SOURCE-MANIFEST.sha256)

## 3. 证明依赖自包含

保留了最终端点的全部本地传递导入闭包，包括 EventSequence、Logic、Proof、实数量词消去、整数消去、电路、实际限时查询机器、标准模型连接及所需 TauCeti 源码和许可证。
不依赖原目录的源码、编译产物或路径；实际 `LEAN_PATH` 已检查，没有原项目路径。
Lean 工具链和 Mathlib 等标准依赖由 `lean-toolchain` 与 `lake-manifest.json` 锁定；独立依赖副本的 git 提交号均与锁定文件一致。

`FinalAudit` 导入全部保留模块，按声明所属模块检查传递公理依赖，包含 TauCeti 而不限于 RV 命名空间：

> Final package axiom audit passed for 21525 local theorem/definition/axiom declarations.

仅允许 `propext`、`Classical.choice`、`Quot.sound`。六个最终定理分别也只依赖这三个基础公理，无 `sorryAx` 或新增公理。

- [完整审计](FinalAudit.lean)
- [实际 Lean 搜索路径](validation/lean-path.txt)

## 原目录只读核验

原目录的 **1049 个非构建文件**在整理前后内容哈希和修改时间均完全一致；没有新增或删除文件。
原目录 `.lake` 中没有文件在快照之后被修改。

- [原目录只读核验](validation/original-readonly.json)
- [源码校验输出](validation/source-check.log)

本报告之后没有修改任何 Lean 证明或构建配置。
