"""Generate, bind, and audit crv-core's Lean-derived Verus declarations."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import difflib
import fcntl
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import binding
from baseline import (EXTERNAL_562408C, EXTERNAL_C3886FD, ORIGINAL_EXTERNAL,
                      ORIGINAL_OPAQUE, PRIVATE_EXEC, TRUSTED_EXEC)
from lean_build import HERE, build_imports
from test_source import (check_fallible_change, check_model_change, check_order_change,
                         check_projection_dispatch, check_sort_change)

ROOT = HERE.parents[1]
SRC = ROOT / "crv-rust/crates/crv-core/src"
WORK = ROOT / ".tmp/lean-verus"
INDEX = HERE / "index/Cargo.toml"
ENTRIES = [
    "Frontend", "RqcExtras", "Representation", "Interval", "Horizon",
    "Numeric", "LiaArithmetic", "LiaHellyContracts", "LiaSamples", "SortDedup", "LiaProofs",
    "LiaPhillyProofs", "LiaStructure", "Finite", "FiniteFallback",
    "LraStructure", "LraSubstitution", "LraViews", "LraCandidates", "LraSeparation",
    "LraAffine", "LraRuntime", "LraCollapseIndices", "LraTemplates", "LraVirtual",
    "Snapshot", "Trace", "TraceWindows", "TraceMembership", "Plans",
    "Big", "Rational", "NraPrimitives", "NraPlan", "Presburger", "PresburgerEnv", "PresburgerEval", "LiaAdmission",
    "RealAst", "RealEval", "RealEnv", "RealExpr",
]
REPORT = HERE / "COVERAGE.md"


def category(d):
    if not d["verus"]:
        return "Rust"
    if d["external"]:
        return "external"
    if d["uninterp"]:
        return "uninterp"
    return d["kind"]


def require_defined(inventory):
    opaque = [k for k, d in inventory.items()
              if d["verus"] and d["kind"] == "spec"
              and (d["uninterp"] or d["bodyless"] or d["external"])]
    if opaque:
        raise binding.BindingError("undefined or trusted specification: " + ", ".join(sorted(opaque)))


def migration(inventory, records, opaque=ORIGINAL_OPAQUE, external=ORIGINAL_EXTERNAL):
    """Count definitions and proof migrations, never removals or changes to pure Rust."""
    missing = {k for k in opaque if k not in records or k not in inventory
               or category(inventory[k]) != "spec"}
    if missing:
        raise binding.BindingError("missing former opaque specification: " + ", ".join(sorted(missing)))
    verified = {k for k in external if k in records and k in inventory
                and category(inventory[k]) == "exec"}
    return verified


def require_complete(inventory, records):
    missing = [k for k, d in inventory.items()
               if category(d) in ("spec", "proof", "exec", "external") and k not in records]
    if missing:
        raise binding.BindingError("missing Lean generator for " + ", ".join(sorted(missing)))


def require_trust_boundary(entries, records, trusted=TRUSTED_EXEC, original=ORIGINAL_EXTERNAL):
    """Treat an external signature as a read-only contract, never as a verified body."""
    actual = {k for k, d in entries.items() if category(d) == "external"}
    if unexpected := actual - trusted:
        raise binding.BindingError("unexpected external body: " + ", ".join(sorted(unexpected)))
    for k in sorted(original | actual):
        d = entries.get(k)
        if (not d or d["private"] or d["bodyless"] or d["kind"] != "exec"
                or category(d) not in ("exec", "external") or k not in records):
            raise binding.BindingError(f"{k}: expected a public generated execution contract")


def require_private_exec(entries, records):
    for k in sorted(PRIVATE_EXEC):
        d = entries.get(k)
        if (not d or not d["private"] or category(d) != "exec" or d["bodyless"]
                or k not in records or not binding.private_slot(records[k])):
            raise binding.BindingError(f"{k}: expected a generated, checked private exec")


def source_group(source):
    if source.startswith("LeanVerus."):
        return "工具内的 Lean 模型或定理"
    if source.startswith(("CRV.", "RV.", "CrvBlock", "_private.CrvBlock")):
        return "原工程声明"
    return "Lean 库声明"


def trust_report(inventory, records, baseline=EXTERNAL_562408C):
    """Count actual external functions, including private implementation adapters."""
    trusted = {k for k, d in inventory.items() if category(d) == "external"}
    private = {k for k in trusted if inventory[k]["private"]}
    checked = {k for k in baseline if k in inventory and category(inventory[k]) == "exec"
               and not inventory[k]["bodyless"] and (k in records or inventory[k]["private"])}
    missing = baseline - trusted - checked
    added = trusted - baseline
    rows = ["## 外部函数变动", "",
            f"以 `562408c` 的 {len(baseline)} 个外部函数为基准，"
            f"{len(checked)} 个同名实现已纳入 Verus 检查，新增 {len(added)} 个外部函数。"
            f"当前共 {len(trusted)} 个，其中公开或受限公开 {len(trusted - private)} 个，"
            f"私有 {len(private)} 个。外部类型规格另见 [TRUSTED.md](../../crv-rust/TRUSTED.md)。",
            "", "| 状态 | 函数 |", "|---|---|"]
    for label, keys in [("转为检查实现", checked), ("新增外部", added),
                        ("未确认去向", missing), ("保留私有外部", private - added)]:
        rows.extend(f"| {label} | `{k}` |" for k in sorted(keys))
    return rows


def report(modules, all_entries, records):
    inventory = {k: d for k, d in all_entries.items() if not d["private"]}
    groups = ["spec", "exec", "proof", "external", "uninterp", "Rust"]
    rows = [
        "# crv-core 规格编译覆盖清单",
        "",
        "由 `./tools/lean-verus/run.sh write` 生成。各列为生成数 / 声明数。"
        "统计普通与受限公开的顶层函数及固有方法，包括 `verus!` 块。"
        "未展开其他宏，不计测试及隐式可见的 trait 实现。私有函数单独统计。",
        "",
        "前三列只计有定义且非外部的 Verus 声明。exec 和 proof 生成签名与合约，保留原函数体。"
        "external 只读核对完整合约，函数体仍受信。uninterp 为无解释规格。"
        "Rust 列为 Verus 块外的函数。覆盖率不表示翻译已经证明保持语义。",
        "",
        "| 模块 | " + " | ".join(groups) + " |",
        "|---|" + "---:|" * len(groups),
    ]
    for mod in [*modules, None]:
        subset = [(k, category(d)) for k, d in inventory.items() if not mod or d["module"] == mod]
        counts = Counter(c for _, c in subset)
        covered = Counter(c for k, c in subset if k in records)
        cells = [f"{covered[c]}/{counts[c]}" if counts[c] else "—" for c in groups]
        rows.append(f"| {mod or '**总计**'} | " + " | ".join(cells) + " |")
    rows.extend(["", "## 私有执行合约", "",
                 f"另有 {len(PRIVATE_EXEC)} 个显式登记的私有执行合约。"
                 "这些函数必须保留私有可见性并接受 Verus 检查。", "",
                 *trust_report(all_entries, records)])
    recent = migration(all_entries, records, opaque=set(), external=EXTERNAL_C3886FD)
    added = {k for k, d in all_entries.items() if category(d) == "external"} - EXTERNAL_C3886FD
    rows.extend(["", f"与 `c3886fd` 的 {len(EXTERNAL_C3886FD)} 个外部函数相比，"
                 f"{len(recent)} 个同名实现已有生成合约并纳入检查，新增 {len(added)} 个外部函数。"])
    rows.extend(f"- `{k}`" for k in sorted(recent))
    removed = EXTERNAL_C3886FD - all_entries.keys()
    if removed:
        rows.extend(["", "已删除的外部函数（不计入已验证实现）"])
        rows.extend(f"- `{k}`" for k in sorted(removed))
    verified = migration(inventory, records)
    rows.extend(["", "## 与 2fc1065 的对照", "",
                 f"原有 {len(ORIGINAL_OPAQUE)} 个公开无解释规格均保留同名定义并接入生成器。"
                 f"原有 {len(ORIGINAL_EXTERNAL)} 个公开外部函数中，{len(verified)} 个已转为由 Verus 检查实现的执行函数。"
                 "删除、移出 Verus 或缺少生成来源的函数均不计入。"
                 "下列数字按原始声明计算，新增规格与辅助函数不进入分子。", "",
                 "| 模块 | 已定义原无解释规格 | 原外部函数已验证 / 原总数 |",
                 "|---|---:|---:|"])
    for mod in modules:
        start = mod + "::"
        specs, execs, total = [sum(k.startswith(start) for k in keys)
                               for keys in (ORIGINAL_OPAQUE, verified, ORIGINAL_EXTERNAL)]
        if specs or total:
            cells = f"{execs}/{total}" if total else "—"
            rows.append(f"| {mod} | {specs or '—'} | {cells} |")
    rows.extend(["", "## 直接来源", "",
                 "按生成器登记的主声明分组。原工程声明也可能使用专用翻译规则，"
                 "模型可能另有定理连接原工程。下表包含登记的私有合约，不统计已证明语义等价的数量。", "",
                 "| 来源 | spec | exec | proof | external |", "|---|---:|---:|---:|---:|"])
    counts = Counter((source_group(row["source"]), category(all_entries[k]))
                     for k, row in records.items())
    for origin in sorted({s for s, _ in counts}):
        rows.append(f"| {origin} | " + " | ".join(str(counts[origin, c]) for c in groups[:4]) + " |")
    rows.extend(["", "## 已生成的声明", "",
                 "全量未覆盖项见运行后生成的 `.tmp/lean-verus/inventory.jsonl`。", "",
                 "| Rust 声明 | 类别 | Lean 来源 | 编译入口 | 2fc1065 |", "|---|---|---|---|---|"])
    for k, row in sorted(records.items()):
        emitter = row["emitter"]
        prior = "uninterp" if k in ORIGINAL_OPAQUE else "external" if k in ORIGINAL_EXTERNAL else ""
        kind = "private exec" if all_entries[k]["private"] else category(all_entries[k])
        rows.append(f"| `{k}` | {kind} | `{row['source']}` | [{emitter}]({emitter}) | {prior} |")
    return ("\n".join(rows) + "\n").encode()


def compile_entry(path):
    run = subprocess.run(["lean", path.name], cwd=HERE, stdout=subprocess.PIPE, text=True)
    if run.returncode:
        print(run.stdout, file=sys.stderr)
        raise binding.BindingError(f"{path.name} failed")
    if path.name == "Audit.lean":
        if run.stdout.strip():
            raise binding.BindingError(run.stdout)
        return []
    return [dict(row, emitter=path.name) for row in binding.read_output(run.stdout, path.name)]


def generate():
    entries = [HERE / f"{name}.lean" for name in [*ENTRIES, "Audit"]]
    build_imports(entries, WORK / "imports")
    records = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        for path, part in zip(entries, pool.map(compile_entry, entries)):
            if part:
                print(f"{path.name}: {len(part)} declarations", file=sys.stderr)
                records.extend(part)
    return binding.unique(records)


def save_inventory(inventory, records):
    entries = []
    for k, d in sorted(inventory.items()):
        entries.append(json.dumps(dict(symbol=k, category=category(d), mode=d["kind"],
                                       private=d["private"], restricted=d["restricted"], signature=d["sig_tokens"],
                                       source=records.get(k, {}).get("source"),
                                       emitter=records.get(k, {}).get("emitter")),
                                  ensure_ascii=False))
    (WORK / "inventory.jsonl").write_text("\n".join(entries) + "\n")


def save_interfaces(records):
    folder = WORK / "interfaces"
    folder.mkdir(exist_ok=True)
    views = binding.interfaces(records)
    for old in folder.glob("*.rs.in"):
        if old.name not in views:
            old.unlink()
    for filename, code in views.items():
        (folder / filename).write_text(code)


def update(changes, write):
    if not changes:
        return
    for path, (old, _) in changes.items():
        if (path.read_bytes() if path.exists() else b"") != old:
            raise binding.BindingError(f"{path}: changed during generation")
    for path, (old, new) in changes.items():
        name = str(path.relative_to(ROOT))
        if write:
            path.write_bytes(new)
            print(f"updated {name}")
        else:
            sys.stdout.writelines(difflib.unified_diff(
                old.decode().splitlines(True), new.decode().splitlines(True),
                fromfile=name, tofile=f"generated/{name}"))
    if not write:
        raise binding.BindingError("generated output drifted; inspect the diff before using 'write'")


def build_index():
    # Respect the actual Cargo artifact location, including configured target triples.
    output = subprocess.check_output([
        "cargo", "build", "--locked", "--manifest-path", INDEX,
        "--target-dir", WORK / "target", "--message-format=json-render-diagnostics",
    ], text=True)
    executables = [item["executable"] for item in map(json.loads, output.splitlines())
                   if item["reason"] == "compiler-artifact" and item["target"]["name"] == "lean-verus-index"
                   and item.get("executable")]
    if len(executables) != 1:
        raise binding.BindingError("Cargo did not return exactly one lean-verus-index executable")
    return Path(executables[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["check", "write", "interfaces", "test", "verify"],
                        nargs="?", default="check")
    args = parser.parse_args()
    records = generate()
    save_interfaces(records)
    print(f"{len(records)} generated; preview in {WORK / 'interfaces'}")
    if args.action == "interfaces":
        return
    binary = build_index()
    with tempfile.TemporaryDirectory(dir=WORK) as stage:
        changes, entries = binding.plan(binary, SRC, Path(stage), records)
    require_private_exec(entries, records)
    require_trust_boundary(entries, records)
    inventory = {k: d for k, d in entries.items() if not d["private"] or k in PRIVATE_EXEC}
    save_inventory(inventory, records)
    require_defined(inventory)
    content = report(sorted(p.stem for p in SRC.rglob("*.rs")), entries, records)
    old = REPORT.read_bytes() if REPORT.exists() else b""
    if old != content:
        changes[REPORT] = old, content
    print(f"{len(inventory)} declarations indexed")
    update(changes, args.action == "write")
    if args.action in ("test", "verify"):
        require_complete(inventory, records)
        check_model_change(records, WORK)
        check_order_change(records, WORK)
        check_sort_change(records, WORK)
        check_fallible_change(records, WORK)
        check_projection_dispatch(WORK)
        subprocess.run(["cargo", "test", "--locked", "--manifest-path", INDEX], check=True)
        subprocess.run([sys.executable, "-B", HERE / "test_binding.py"], check=True)
    if args.action == "verify":
        subprocess.run(["bash", HERE / "verify.sh"], check=True)


if __name__ == "__main__":
    try:
        with (WORK / "compiler.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            main()
    except (binding.BindingError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"lean-verus: {err}")
