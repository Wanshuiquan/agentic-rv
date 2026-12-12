#!/usr/bin/env bash
# Build the pinned Lean frontend and extract the three controller functions.
set -euo pipefail
mode=${1:-test}
case "$mode" in
    test|refresh|proofs|bench|probe|parts|all) ;;
    *) echo "Usage: $0 [test|refresh|proofs|bench|probe|parts|all]" >&2; exit 2 ;;
esac
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
export TMPDIR="$root/.tmp"
export TMP="$TMPDIR" TEMP="$TMPDIR" GOTMPDIR="$TMPDIR" SQLITE_TMPDIR="$TMPDIR"
export UV_USE_IO_URING=0 LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
work="$TMPDIR/lean-peregrine"
export CARGO_TARGET_DIR="$work/target"
mkdir -p "$work"
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(<"$root/formalization/crv-lean/lean-toolchain")
cd "$here"

# Both GitHub source and the Linux CLI come from the upstream project.
# Verify the bytes even on subsequent runs before executing cached tools.
fetch() {
    local url=$1 file=$2 digest=$3
    if [[ ! -f "$file" ]]; then
        curl --fail --location --silent --show-error --retry 3 --connect-timeout 20 --max-time 180 "$url" -o "$file.part"
        echo "$digest  $file.part" | sha256sum --check
        mv "$file.part" "$file"
    else
        echo "$digest  $file" | sha256sum --check
    fi
}

frontend=baa1fb64c6db3a39edb5c3b00a007727699640e2
front="$work/lean-to-lambdabox-$frontend"
fetch "https://codeload.github.com/peregrine-project/lean-to-lambdabox/tar.gz/$frontend" \
    "$front.tar.gz" 06887113cb7cdf3a6963d8df8d78d20a44f6aa98e1999f37af5f31715c2db60e
if [[ ! -f "$front/.unpacked" ]]; then
    mkdir -p "$front"
    tar -xzf "$front.tar.gz" --strip-components=1 -C "$front"
    touch "$front/.unpacked"
fi
(cd "$front" && lake build LeanToLambdaBox)
export LEAN_PATH="$front/.lake/build/lib/lean"

if [[ -n ${PEREGRINE_BIN:-} ]]; then
    cli=("$(realpath "$PEREGRINE_BIN")")
else
    # Linux x86_64, peregrine-tool 2aff8695b947062d7da358c932c21abe80ee4b05.
    # Run the Cachix binary with the host loader instead of installing /nix.
    if [[ $(uname -sm) != "Linux x86_64" || ! -x /lib64/ld-linux-x86-64.so.2 ]]; then
        echo "Set PEREGRINE_BIN to the path of a compatible Peregrine CLI." >&2
        exit 1
    fi
    store=x7dzv700jiw01f46gjw2a0r24qgpr8wa
    fetch "https://app.cachix.org/api/v1/cache/peregrine/serve/$store/bin/peregrine" \
        "$work/peregrine" a1f26182968f45431f6a15864cd8c85a429bac90ffe5be92ffd9352c8e6dcd4f
    chmod +x "$work/peregrine"
    cli=(/lib64/ld-linux-x86-64.so.2 "$work/peregrine")
fi
"${cli[@]}" --version

if [[ $mode == proofs || $mode == all || $mode == probe || $mode == parts ]]; then
    crv="$root/formalization/crv-lean/.lake/build/lib/lean"
    if [[ ! -f "$crv/CrvBlock4/SinceQueue.olean" ]]; then
        echo "Build CrvBlock4.SinceQueue in formalization/crv-lean first." >&2
        exit 1
    fi
    LEAN_PATH="$LEAN_PATH:$crv"
    for lib in "$root"/formalization/.lake/packages/*/.lake/build/lib/lean; do
        LEAN_PATH="$LEAN_PATH:$lib"
    done
fi

if [[ $mode == probe || $mode == parts ]]; then
    # Keep failing probes separate. Never reuse an earlier run's AST.
    output=$(mktemp -d "$work/probe.XXXXXXXX")
    echo "Probing unmodified CrvBlock4 definitions in $output"
    cd "$output"
    status=0
    lean "$here/Probe.lean" || status=1
    probe_step() {
        local entry=$1 limit=${PROBE_SECONDS:-120} code
        if [[ ! -s $entry.ast ]]; then
            echo "No AST emitted for $entry" >&2
            return 1
        fi
        "${cli[@]}" validate "$entry.ast" --attributes="$entry.ast.inlinings" || return 1
        "${cli[@]}" ast box "$entry.ast" --attributes="$entry.ast.inlinings" -o "$entry.box.ast" || return 1
        echo "[$entry] untyped AST validated, testing Rust generation (limit ${limit}s)"
        if timeout "$limit" "${cli[@]}" rust "$entry.ast" --attributes="$entry.ast.inlinings" -o "$entry.rs"; then
            echo "[$entry] generated Rust"
        else
            code=$?
            echo "[$entry] Rust backend exited $code (124 means timeout)" >&2
            return 1
        fi
    }
    entries=(singleStep queueStep)
    if [[ $mode == parts ]]; then
        entries=(boolIf appendTime subtractTime upperOk)
        PROBE_SECONDS=${PROBE_SECONDS:-30}
    fi
    pids=()
    for entry in "${entries[@]}"; do
        probe_step "$entry" > "$entry.log" 2>&1 &
        pids+=("$!")
    done
    for i in "${!entries[@]}"; do
        wait "${pids[i]}" || status=1
        head -n 12 "${entries[i]}.log"
    done
    exit "$status"
fi

outputs=$(mktemp -d "$work/extract.XXXXXXXX")
mkdir -p "$outputs/raw"
echo "Raw extraction output in $outputs/raw"
export LEAN_PATH="$outputs:$LEAN_PATH"
lean -o "$outputs/Kernels.olean" Kernels.lean
(cd "$outputs/raw" && lean "$here/Extract.lean")
lean --run Oracle.lean > "$outputs/oracle.txt"
for entry in singleAction queueStart queueNext; do
    ast="$outputs/raw/$entry.ast"
    "${cli[@]}" validate "$ast" --attributes="$ast.inlinings"
    "${cli[@]}" rust "$ast" --attributes="$ast.inlinings" -o "$outputs/raw/$entry.rs"
    # include! cannot consume crate-level lint attributes. Move those
    # allowances to bindings.rs and leave all emitted definitions intact.
    {
        echo '// Generated by ./run.sh refresh from Kernels.lean. Do not edit.'
        sed '/^#!\[allow(/d' "$outputs/raw/$entry.rs"
    } > "$outputs/$entry.rs"
done
for artifact in singleAction.rs queueStart.rs queueNext.rs oracle.txt; do
    if [[ $mode == refresh ]]; then
        mkdir -p generated
        cp "$outputs/$artifact" "generated/$artifact"
    else
        diff -u "generated/$artifact" "$outputs/$artifact"
    fi
done

if [[ $mode == all ]]; then
    # Compare against the official one-command path in an isolated Lake project.
    (
        cd "$outputs"
        cp "$here/Kernels.lean" .
        printf 'name = "crvPeregrineProbe"\n[[require]]\nname = "lean_to_lambdabox"\npath = "../lean-to-lambdabox-%s"\n' \
            "$frontend" > lakefile.toml
        lake update
        for entry in singleAction queueStart queueNext; do
            "${cli[@]}" rust Kernels.lean --entry "$entry" -o "$entry.direct.rs"
            cmp "$entry.direct.rs" "raw/$entry.rs"
        done
    )
fi

cargo test --locked --release
if [[ $mode == proofs || $mode == all ]]; then
    lean -DwarningAsError=true Proofs.lean
fi
if [[ $mode == bench || $mode == all ]]; then
    cargo bench --locked --bench scaling
fi
