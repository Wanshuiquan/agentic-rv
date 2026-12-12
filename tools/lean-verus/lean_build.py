"""Compile the project imports in .tmp, never against stale project oleans."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1] / "formalization" / "crv-lean"
PACKAGES = PROJECT.parent / ".lake/packages"


def configure(cache):
    packages = sorted(PACKAGES.glob("*/.lake/build/lib/lean"))
    if not any((d / "Mathlib.olean").is_file() for d in packages):
        raise SystemExit("Build crv-lean's shared Mathlib cache first (see README.md).")
    os.environ["ELAN_TOOLCHAIN"] = (PROJECT / "lean-toolchain").read_text().strip()
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [cache, *packages]))
    os.environ["LEAN_SRC_PATH"] = os.pathsep.join(map(str, [PROJECT, HERE, PACKAGES / "mathlib"]))


def build_imports(entries, cache):
    """Lean resolves imports. Only local modules are built. The caller locks the cache."""
    configure(cache)
    context = sha256((PROJECT / "lean-toolchain").read_bytes()
                     + (PROJECT / "lake-manifest.json").read_bytes())
    # The shared Mathlib build is read-only and pinned by the lock file.
    context.update((PACKAGES / "mathlib/.lake/build/lib/lean/Mathlib.olean").read_bytes())
    fingerprints = {}
    imports = set()

    def visit(path):
        if path in fingerprints:
            return fingerprints[path]
        digest = context.copy()
        digest.update(path.read_bytes())
        deps = subprocess.check_output(["lean", "--src-deps", path], text=True)
        for dep in dict.fromkeys(deps.splitlines()):
            src = Path(dep).resolve()
            if src.is_relative_to(PROJECT) or src.is_relative_to(HERE):
                imports.add(src)
                digest.update(visit(src))
        fingerprints[path] = digest.digest()
        return fingerprints[path]

    for path in entries:
        visit(path)

    # Insertion order is topological. An emitter can itself be imported by
    # another emitter, even when it appeared first in the entry list.
    for path, digest in fingerprints.items():
        if path not in imports:
            continue
        base = PROJECT if path.is_relative_to(PROJECT) else HERE
        rel = path.relative_to(base)
        stamp = (cache / rel).with_suffix(".sha256")
        out = stamp.with_suffix(".olean")
        if not out.exists() or not stamp.exists() or stamp.read_bytes() != digest:
            print(f"lean {rel}", file=sys.stderr)
            out.parent.mkdir(parents=True, exist_ok=True)
            stamp.unlink(missing_ok=True)
            compile_module = subprocess.run(["lean", "-o", out, rel], cwd=base,
                                            stdout=subprocess.PIPE, text=True)
            if path not in entries or compile_module.returncode:
                sys.stderr.write(compile_module.stdout)
            compile_module.check_returncode()
            stamp.write_bytes(digest)
