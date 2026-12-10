#!/usr/bin/env python3
"""Shared benchmark helpers: Cargo target locator, CSV provenance parsing, and source tree SHA-256."""

import csv
import hashlib
import io
import json
import os
import subprocess
from pathlib import Path
from typing import Any, Dict, Iterator, List, Mapping, Optional, Tuple


def _reject_duplicate_json_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"Duplicate JSON object key `{key}`")
        out[key] = val
    return out


def json_loads_unique(text: str) -> Any:
    """Parse JSON while rejecting duplicate object keys at every nesting depth."""
    return json.loads(text, object_pairs_hook=_reject_duplicate_json_keys)


def resolve_cargo_target_dir(
    rust_dir: Path,
    env: Optional[Mapping[str, str]] = None,
) -> Path:
    effective_env = dict(os.environ) if env is None else dict(env)
    override = effective_env.get("CARGO_TARGET_DIR", "").strip()
    if override:
        p = Path(override)
        return p if p.is_absolute() else (rust_dir / p).resolve()

    try:
        res = subprocess.run(
            ["cargo", "metadata", "--no-deps", "--format-version", "1"],
            cwd=str(rust_dir),
            env=effective_env,
            check=True,
            text=True,
            capture_output=True,
        )
        meta = json_loads_unique(res.stdout)
        tdir = meta.get("target_directory") if isinstance(meta, dict) else None
        if isinstance(tdir, str) and tdir.strip():
            return Path(tdir)
    except (OSError, subprocess.CalledProcessError, ValueError):
        pass

    return rust_dir / "target"


def extract_csv_provenance_body(path: Path) -> Tuple[Optional[Dict[str, Any]], str]:
    """Extract leading `# provenance: {...}` metadata and return the untouched raw CSV body.

    Consumes only consecutive leading `#`-comment lines (and leading blank lines
    before the first non-empty, non-`#` line). Once the CSV header starts, the
    remaining raw text is returned verbatim with line endings intact so callers
    using `io.StringIO(body, newline="")` preserve multiline quoted fields
    (including embedded blank lines or `#...` lines inside quotes).
    """
    prov: Optional[Dict[str, Any]] = None
    with path.open("r", encoding="utf-8", newline="") as f:
        raw_text = f.read()

    lines = raw_text.splitlines(keepends=True)
    body_start = 0
    for idx, raw_ln in enumerate(lines):
        stripped = raw_ln.lstrip()
        if stripped.startswith("#"):
            if prov is None and stripped.startswith("# provenance:"):
                raw_json = stripped.split(":", 1)[1].strip()
                try:
                    parsed = json_loads_unique(raw_json)
                    if isinstance(parsed, dict):
                        prov = parsed
                    else:
                        prov = {"value": parsed}
                except json.JSONDecodeError:
                    prov = {"raw": raw_json}
            body_start = idx + 1
            continue
        if not raw_ln.strip():
            body_start = idx + 1
            continue
        break
    else:
        body_start = len(lines)

    body = "".join(lines[body_start:])
    return prov, body


def extract_csv_provenance(path: Path) -> Tuple[Optional[Dict[str, Any]], List[str]]:
    """Extract leading `# provenance: {...}` metadata (if any) and return body lines."""
    prov, body = extract_csv_provenance_body(path)
    if not body.strip():
        return prov, []
    return prov, body.splitlines()


def iter_csv_rows(path: Path) -> Iterator[Dict[str, str]]:
    """Yield DictReader rows after consuming only leading `# provenance:` / `#` lines."""
    _, body = extract_csv_provenance_body(path)
    if not body.strip():
        return
    yield from csv.DictReader(io.StringIO(body, newline=""))


def read_csv_with_provenance(path: Path) -> Tuple[List[Dict[str, str]], Optional[Dict[str, Any]]]:
    """Read `(rows, inline_provenance)` from a CSV with optional leading `# provenance:` header."""
    prov, body = extract_csv_provenance_body(path)
    if not body.strip():
        return [], prov
    return list(csv.DictReader(io.StringIO(body, newline=""))), prov


def compute_source_tree_sha256(repo_root: Path) -> Tuple[str, int]:
    """Deterministically hash workspace Rust/CUDA sources + top-level benchmark Python scripts.

    Matches `crv-bench::provenance::compute_source_tree_sha256` byte-for-byte:
    1. Recursively collect regular files with suffix `.rs`, `.toml`, `.cu`, `.h` under
       `<repo_root>/crv-rust/crates` (skipping `target` and `.git` directories; intentionally
       excluding top-level `<repo_root>/crv-rust/Cargo.toml`).
    2. Collect direct child regular files (depth 1) with suffix `.py` under `<repo_root>/benchmarks`.
    3. Sort relative POSIX paths ascending by UTF-8 bytes and feed
       `"{rel_posix}\\0{file_sha256_lower_hex}\\n"` into an outer SHA-256 hasher.
    """
    root = repo_root.resolve()
    crates_dir = root / "crv-rust" / "crates"
    bench_dir = root / "benchmarks"
    collected: List[Tuple[str, Path]] = []

    if crates_dir.is_dir():
        for dirpath, dirnames, filenames in os.walk(crates_dir, followlinks=False):
            dirnames[:] = sorted(d for d in dirnames if d not in ("target", ".git"))
            dp = Path(dirpath)
            for fname in filenames:
                fp = dp / fname
                if fp.suffix in (".rs", ".toml", ".cu", ".h") and not fp.is_symlink() and fp.is_file():
                    collected.append((fp.relative_to(root).as_posix(), fp))

    if bench_dir.is_dir():
        for fp in bench_dir.iterdir():
            if fp.suffix == ".py" and not fp.is_symlink() and fp.is_file():
                collected.append((fp.relative_to(root).as_posix(), fp))

    collected.sort(key=lambda item: item[0].encode("utf-8"))
    outer = hashlib.sha256()
    for rel_posix, fp in collected:
        inner = hashlib.sha256()
        with fp.open("rb") as f:
            while True:
                chunk = f.read(1 << 20)
                if not chunk:
                    break
                inner.update(chunk)
        record = f"{rel_posix}\0{inner.hexdigest().lower()}\n".encode("utf-8")
        outer.update(record)
    return outer.hexdigest().lower(), len(collected)
