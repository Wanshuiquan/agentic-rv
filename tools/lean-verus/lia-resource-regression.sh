#!/usr/bin/env bash
# Check the expected results against the current contracts, then run the
# same witnesses under a 192 MiB address-space limit on Linux.
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
export TMPDIR="$root/.tmp"
export TMP="$TMPDIR" TEMP="$TMPDIR" GOTMPDIR="$TMPDIR" SQLITE_TMPDIR="$TMPDIR"
export PATH="$root/dependency/verus-0.2026.09.20-x86-linux:$HOME/.cargo/bin:$PATH"

if [[ $(uname -s) != Linux ]]; then
    echo "The LIA address-space regression requires Linux." >&2
    exit 1
fi

work="$TMPDIR/lean-verus/resource-replay"
mkdir -p "$work"
isolated=$(mktemp -d "$work/check.XXXXXXXX")
export CARGO_TARGET_DIR="$isolated/target"

# Keep the workspace members and local patch path so Cargo can reuse the lockfile.
mkdir -p "$isolated/crv-rust"
cp -R "$root/crv-rust/crates" "$isolated/crv-rust/"
cp "$root/crv-rust/Cargo.toml" "$root/crv-rust/Cargo.lock" "$isolated/crv-rust/"
ln -s "$root/dogwood" "$isolated/dogwood"
cd "$isolated/crv-rust"
printf '\n' >> crates/crv-core/src/lia_compiler.rs
cat "$here/lia-resource-regression.rs" >> crates/crv-core/src/lia_compiler.rs
printf 'LIA resource regression logs are in %s\n' "$PWD"

if ! cargo verus focus -p crv-core --locked -- --verify-module lia_compiler --triggers-mode silent > verify.log 2>&1; then
    tail -n 60 verify.log >&2
    exit 1
fi
grep '^verification results' verify.log

# Apply the limit only to the compiled test process. Cargo and Verus need
# more virtual memory and cannot serve as part of the constrained process.
if ! cargo test -p crv-core --locked --lib --no-run --message-format=json > build.jsonl 2> build.log; then
    tail -n 60 build.log >&2
    exit 1
fi
binary=$(python3 -B - build.jsonl <<'PY'
import json
import sys

binaries = []
with open(sys.argv[1], encoding="utf-8") as log:
    for line in log:
        event = json.loads(line)
        if event["reason"] != "compiler-artifact":
            continue
        if event["target"]["name"] == "crv_core" and event["profile"]["test"] and event["executable"]:
            binaries.append(event["executable"])
if len(binaries) != 1:
    raise SystemExit("Expected one crv-core unit test executable.")
print(binaries[0])
PY
)

(
    ulimit -v 196608
    exec "$binary" \
        lia_compiler::resource_regression:: \
        --test-threads=1
) 2>&1 | tee run.log
grep -Fq 'test result: ok. 6 passed;' run.log
