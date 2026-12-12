#!/usr/bin/env bash
# Called by run.sh with a root-local target directory and checked-in sources.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
export TMPDIR="$root/.tmp"
export TMP="$TMPDIR" TEMP="$TMPDIR" GOTMPDIR="$TMPDIR" SQLITE_TMPDIR="$TMPDIR"
cd "$root"
work="$TMPDIR/lean-verus"
mkdir -p "$work"
(
    cd crv-rust
    cargo verus verify -p crv-core --locked
) > "$work/verify.log" 2>&1 || { tail -n 60 "$work/verify.log"; exit 1; }
grep 'verification results' "$work/verify.log" || echo 'cargo verus verify succeeded with no fresh counts'

# Change only the implementation in a throwaway workspace. Require a specific
# failed proof at the generated postcondition, not just a non-zero exit status.
mutant=$(mktemp -d "$work/mutant.XXXXXXXX")
mkdir -p "$mutant/crates"
cp -R crv-rust/crates/crv-core "$mutant/crates/"
cp crv-rust/Cargo.lock "$mutant/"
sed '/^members = /,/^]/c members = ["crates/crv-core"]' crv-rust/Cargo.toml |
    sed '/^\[patch.crates-io\]/,$d' > "$mutant/Cargo.toml"

expect_rejection() {
    local module=$1 expected=$2 log="$work/mutant-$1.log"
    if (cd "$mutant" && cargo verus focus -p crv-core -- --verify-module "$module") > "$log" 2>&1; then
        echo "Verus accepted the $module mutant" >&2
        exit 1
    fi
    if ! grep -A5 '^error: postcondition not satisfied' "$log" | grep -F "$expected" >/dev/null; then
        tail -n 60 "$log" >&2
        exit 1
    fi
    echo "$module mutant rejected at the generated postcondition"
}

rqc="$mutant/crates/crv-core/src/rqc.rs"
grep -Fq 'let norm_op = if a.is_positive() { op } else { op.rev() };' "$rqc"
sed -i 's/let norm_op = if a.is_positive() { op } else { op.rev() };/let norm_op = op;/' "$rqc"
expect_rejection rqc 'sign_split_bound_spec(a.view_rat()'
cp crv-rust/crates/crv-core/src/rqc.rs "$rqc"

formula="$mutant/crates/crv-core/src/formula.rs"
sed -i '/^pub fn horizon_max(/,/^}/s/Some(y.clone_rat())/Some(x.clone_rat())/' "$formula"
expect_rejection formula 'match (*a, *b, res)'

(
    cd crv-rust
    cargo test --locked -p crv-core
) > "$work/tests.log" 2>&1 || { tail -n 60 "$work/tests.log"; exit 1; }
grep 'test result:' "$work/tests.log"
