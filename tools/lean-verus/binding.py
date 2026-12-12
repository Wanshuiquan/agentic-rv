"""Reconcile Lean declarations with the parsed Rust surface, before any write."""
from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
from textwrap import indent

from baseline import PRIVATE_EXEC


class BindingError(ValueError):
    pass


def key(row):
    return "::".join(filter(None, (row["module"], row["owner"], row["name"])))


def unique(rows):
    result = {}
    for row in rows:
        k = key(row)
        if k in result:
            raise BindingError(f"ambiguous declaration {k}")
        result[k] = row
    return result


def private_slot(row):
    return (row["kind"] == "exec" and not row["owner"] and key(row) in PRIVATE_EXEC
            and row["code"].startswith("fn "))


def read_output(lines, origin):
    fields = {"module", "owner", "name", "kind", "source", "code"}
    count = 0
    for line in lines.splitlines():
        try:
            row = json.loads(line)
        except json.JSONDecodeError as err:
            raise BindingError(f"{origin}: unexpected compiler output: {line}") from err
        if (not isinstance(row, dict) or set(row) != fields
                or any(not isinstance(v, str) or (not v and k != "owner") for k, v in row.items())
                or not row["module"].isascii() or not row["module"].isidentifier()
                or row["kind"] not in ("spec", "exec", "proof")
                or not (row["code"].startswith(("pub ", "pub(crate) ")) or private_slot(row))
                or row["code"].endswith("\n")):
            raise BindingError(f"{origin}: invalid generated declaration: {row}")
        count += 1
        yield row
    if not count:
        raise BindingError(f"{origin}: empty output")


def index(binary, directory):
    paths = sorted(directory.rglob("*.rs"))
    if not paths:
        raise BindingError(f"no Rust files in {directory}")
    output = subprocess.check_output([binary, *paths], text=True)
    return unique(json.loads(line) for line in output.splitlines())


@dataclass
class Patch:
    start: int
    end: int
    code: bytes


def replacement(src, decl, record):
    k = key(decl)
    if (decl["private"] != private_slot(record) or not decl["verus"] or decl["bodyless"] or decl["uninterp"]
            or decl["restricted"] != record["code"].startswith("pub(crate) ")
            or decl["module_path"] or decl["trait_impl"]
            or decl["kind"] != record["kind"]):
        raise BindingError(f"{k}: unsupported target or wrong mode")
    start = decl["start"]
    pad = src[src.rfind(b"\n", 0, start) + 1:start]
    if pad.strip():
        raise BindingError(f"{k}: expected a declaration on its own line")
    code = record["code"].encode().replace(b"\n", b"\n" + pad)
    if decl["kind"] == "spec":
        end = decl["end"]
    else:
        end = decl["body"]
        code += b"\n" + pad
    # A generated signature cannot justify a change to an assumed contract.
    if decl["external"] and src[start:end] != code:
        raise BindingError(f"{k}: refusing to change an external contract")
    return Patch(start, end, code)


def plan(binary: Path, src: Path, stage: Path, records):
    """Parse both sides. Never patch exec/proof bodies or reprint unrelated Rust."""
    # The parser and the splicer must see identical bytes. An editor may save
    # the live file at any point during generation.
    snapshot = stage / "before"
    candidate = stage / "after"
    snapshot.mkdir()
    candidate.mkdir()
    originals, paths = {}, {}
    for path in sorted(src.rglob("*.rs")):
        mod = path.stem
        if mod in paths:
            raise BindingError(f"ambiguous module {mod}")
        paths[mod] = path
        originals[mod] = path.read_bytes()
        (snapshot / path.name).write_bytes(originals[mod])
    current = index(binary, snapshot)
    edits = defaultdict(list)
    for k, row in records.items():
        if k not in current:
            raise BindingError(f"{k}: no matching Rust declaration")
        decl = current[k]
        mod = decl["module"]
        edits[mod].append((k, replacement(originals[mod], decl, row)))

    changes = {}
    expected = {}
    for mod, patches in edits.items():
        buf = bytearray()
        old = originals[mod]
        cursor = 0
        for k, patch in sorted(patches, key=lambda pair: pair[1].start):
            if patch.start < cursor:
                raise BindingError(f"{k}: overlapping replacements")
            buf.extend(old[cursor:patch.start])
            expected[k] = len(buf), len(buf) + len(patch.code)
            buf.extend(patch.code)
            cursor = patch.end
        buf.extend(old[cursor:])
        path = f"{mod}.rs"
        (candidate / path).write_bytes(buf)
        if buf != old:
            changes[paths[mod]] = (old, bytes(buf))

    parsed = index(binary, candidate)
    if set(parsed) != {k for k, d in current.items() if d["module"] in edits}:
        raise BindingError("generated output crossed a declaration boundary and changed the set of declarations")
    errors = []
    for k, (start, end) in expected.items():
        before, after = current[k], parsed[k]
        if before["sig_tokens"] != after["sig_tokens"]:
            errors.append(f"{k}: incompatible signature\nRust: {before['sig_tokens']}\nLean: {after['sig_tokens']}")
        if (after["start"] != start or (after["end"] if after["kind"] == "spec"
                                       else after["body"]) != end):
            raise BindingError(f"{k}: generated text crosses a declaration boundary")
    if errors:
        raise BindingError("\n".join(errors))
    for mod, path in paths.items():
        if path.read_bytes() != originals[mod]:
            raise BindingError(f"{path}: changed during generation")
    return changes, current


def interfaces(records):
    """Display implementation slots without admitting an empty body as a proof."""
    groups = defaultdict(list)
    for k, row in sorted(records.items()):
        code = row["code"]
        if row["kind"] != "spec":
            code += '\n{\n    compile_error!("missing body for ' + k + '");\n}'
        groups[row["module"], row["owner"]].append(f"// {row['source']}\n{code}")
    result = defaultdict(list)
    for (mod, owner), items in groups.items():
        code = "\n\n".join(items)
        if owner:
            code = f"impl {owner} {{\n" + indent(code, "    ") + "\n}"
        result[mod].append(code)
    return {f"{m}.rs.in": "verus! {\n\n" + "\n\n".join(chunks) + "\n\n}\n"
            for m, chunks in result.items()}
