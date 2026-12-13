#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd -- "$here/../../../.." && pwd -P)
verus_dir="$root/dependency/verus-0.2026.09.20-x86-linux"

export TMPDIR="$root/.tmp"
export TMP="$TMPDIR" TEMP="$TMPDIR" GOTMPDIR="$TMPDIR" SQLITE_TMPDIR="$TMPDIR"
export PATH="$verus_dir:$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
export UV_USE_IO_URING=0 LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" CARGO_NET_OFFLINE=true

for tool in verus z3; do
    if [[ ! -x "$verus_dir/$tool" ]]; then
        printf 'The pinned %s executable is missing from %s\n' "$tool" "$verus_dir" >&2
        exit 1
    fi
done

output_root="$TMPDIR/lean-verus/real-existence"
mkdir -p "$output_root"
out=$(mktemp -d "$output_root/run.XXXXXXXX")
cd "$out"
printf 'Experiment logs are in %s\n' "$out"

for probe in native-sqrt-two boxed-sqrt-two native-iv-{1,2,3,4}; do
    "$verus_dir/z3" "$here/$probe.smt2" > "$out/$probe.log"
    verdict=$(head -n 1 "$out/$probe.log")
    case "$verdict" in
        sat|unsat|unknown) printf '%s %s\n' "$probe" "$verdict" ;;
        *) cat "$out/$probe.log" >&2; exit 1 ;;
    esac
done

if [[ $(head -n 1 "$out/native-sqrt-two.log") != unsat ]]; then
    echo 'The bundled Z3 did not refute the native square-root counterexample.' >&2
    exit 1
fi

if ! "$verus_dir/verus" "$here/supremum.rs" --rlimit 10 --num-threads 1 \
    > "$out/supremum.log" 2>&1; then
    cat "$out/supremum.log" >&2
    exit 1
fi
grep '^verification results' "$out/supremum.log"

probe_verus() {
    local name=$1 function=$2 limit=$3
    shift 3
    local status=0
    mkdir -p "$out/$name"
    timeout --kill-after=3s 18s "$verus_dir/verus" "$here/existence.rs" \
        --verify-root --verify-function "$function" --rlimit "$limit" \
        --num-threads 1 --triggers-mode silent --log smt --log-dir "$out/$name" "$@" \
        > "$out/$name.log" 2>&1 || status=$?
    printf '%s\n' "$status" > "$out/$name.status"
    case "$status" in
        0) printf '%s verified\n' "$name" ;;
        1)
            if ! grep -Eq '^error: (postcondition not satisfied|assertion failed|.*[Rr]esource limit)' \
                    "$out/$name.log"; then
                cat "$out/$name.log" >&2
                return 1
            fi
            printf '%s did not verify\n' "$name"
            ;;
        124) printf '%s timed out\n' "$name" ;;
        *) cat "$out/$name.log" >&2; return "$status" ;;
    esac
}

probe_verus fixed-default fixed_wrapped 3
probe_verus fixed-mbqi fixed_wrapped 3 --smt-option smt.mbqi=true
probe_verus fixed-nonlinear fixed_nonlinear 4 --smt-option smt.mbqi=true

if ! (cd "$root/formalization/crv-lean" && lake env lean "$here/LeanIv.lean") \
    > "$out/lean.log" 2>&1; then
    cat "$out/lean.log" >&2
    exit 1
fi
cat "$out/lean.log"


# Verify the logical obligation using the real generated contracts and
# polynomial evaluator. The isolated workspace keeps the source tree intact.
mkdir -p "$out/internal/crates"
cp -R "$root/crv-rust/crates/crv-core" "$out/internal/crates/"
cp "$root/crv-rust/Cargo.lock" "$out/internal/"
sed '/^members = /,/^]/c members = ["crates/crv-core"]' "$root/crv-rust/Cargo.toml" |
    sed '/^\[patch.crates-io\]/,$d' > "$out/internal/Cargo.toml"
cat "$here/contract.rs" >> "$out/internal/crates/crv-core/src/nra_rqc.rs"
export CARGO_TARGET_DIR="$out/target"
if ! (cd "$out/internal" && cargo verus focus -p crv-core -- \
        --verify-only-module nra_rqc --verify-function 'sqrt2_contract_*' \
        --triggers-mode silent) > "$out/contract.log" 2>&1; then
    tail -n 60 "$out/contract.log" >&2
    exit 1
fi
grep '^verification results' "$out/contract.log"
