#!/usr/bin/env bash
# Single entry point. Keep both generated previews and tool output outside source trees.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
export TMPDIR="$root/.tmp"
export TMP="$TMPDIR" TEMP="$TMPDIR" GOTMPDIR="$TMPDIR" SQLITE_TMPDIR="$TMPDIR"
export UV_USE_IO_URING=0 LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export PATH="$root/dependency/verus-0.2026.09.20-x86-linux:$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
export CARGO_TARGET_DIR="$TMPDIR/lean-verus/target"
mkdir -p "$TMPDIR/lean-verus"
cd "$root"
exec python3 -B "$here/driver.py" "$@"
