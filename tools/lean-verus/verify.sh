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
cp -R "$mutant/crates/crv-core/src" "$mutant/pristine"
cp crv-rust/Cargo.lock "$mutant/"
sed '/^members = /,/^]/c members = ["crates/crv-core"]' crv-rust/Cargo.toml |
    sed '/^\[patch.crates-io\]/,$d' > "$mutant/Cargo.toml"

expect_rejection() {
    local module=$1 expected=$2 log="$work/mutant-${3:-$1}.log"
    if cmp -s "$mutant/pristine/$module.rs" "$mutant/crates/crv-core/src/$module.rs"; then
        echo "$module mutation did not apply" >&2
        exit 1
    fi
    # The unmodified crate passed full verification above. Focus each
    # mutation on the changed function when the name is unambiguous.
    local -a focus=(--verify-only-module "$module")
    if [[ -n ${4:-} ]]; then focus+=(--verify-function "$4"); fi
    if (cd "$mutant" && cargo verus focus -p crv-core -- "${focus[@]}") > "$log" 2>&1; then
        echo "Verus accepted the $module mutant" >&2
        exit 1
    fi
    if ! sed -n '/^error: postcondition not satisfied/,/failed this postcondition/p' "$log" | grep -F "$expected" >/dev/null; then
        tail -n 60 "$log" >&2
        exit 1
    fi
    echo "${3:-$module} mutant rejected at the generated postcondition"
}

rqc="$mutant/crates/crv-core/src/rqc.rs"
grep -Fq 'let norm_op = if a.is_positive() { op } else { op.rev() };' "$rqc"
sed -i 's/let norm_op = if a.is_positive() { op } else { op.rev() };/let norm_op = op;/' "$rqc"
expect_rejection rqc 'sign_split_bound_spec(a.view_rat()'
cp "$mutant/pristine/rqc.rs" "$rqc"

formula="$mutant/crates/crv-core/src/formula.rs"
sed -i '/^pub fn horizon_max(/,/^}/s/Some(y.clone_rat())/Some(x.clone_rat())/' "$formula"
expect_rejection formula 'match (*a, *b, res)'

cp "$mutant/pristine/formula.rs" "$formula"

# Check two former trust boundaries against their now verified bodies.
trace="$mutant/crates/crv-core/src/trace.rs"
grep -Fq 'if !exact_rat_is_wf(&row[k])' "$trace"
sed -i '/if !exact_rat_is_wf(\&row\[k\])/,+3 s/return false;/return true;/' "$trace"
expect_rejection trace 'b == snapshot_wf_spec(*s)'
cp "$mutant/pristine/trace.rs" "$trace"

integer="$mutant/crates/crv-core/src/int_num.rs"
grep -Fq 'matches!(self.compare_verified(rhs), Ordering::Less)' "$integer"
sed -i 's/matches!(self.compare_verified(rhs), Ordering::Less)/matches!(self.compare_verified(rhs), Ordering::Greater)/' "$integer"
expect_rejection int_num 'b <==> (self.view_int() < rhs.view_int())'

# Exercise overflow paths even on machines where the small cases dominate.
cp "$mutant/pristine/int_num.rs" "$integer"
sed -i 's/self.add_or_sub_large(rhs, false)/self.add_or_sub_large(rhs, true)/' "$integer"
expect_rejection int_num 'res.view_int() == self.view_int() + rhs.view_int()' int-add
cp "$mutant/pristine/int_num.rs" "$integer"

rational="$mutant/crates/crv-core/src/num.rs"
sed -i '/^    pub fn mul(/,/^    }/s/Self::from_pair_verified(num, den)/Self::from_pair_verified(num.neg(), den)/' "$rational"
expect_rejection num 'rat_eq(res.view_rat(), rat_mul(' rat-mul
cp "$mutant/pristine/num.rs" "$rational"

# A missing result on an exact square violates the reverse implication.
sed -i '/^    pub(crate) fn exact_sqrt(/,/^    }/s/^        Some(root)$/        None/' "$rational"
expect_rejection num 'root.is_some() <==> (exists|p: int, q: int|' rat-sqrt '*exact_sqrt'
cp "$mutant/pristine/num.rs" "$rational"

# [0, 1] on [0, 0] satisfies the old length, order and coverage clauses.
# Only the reverse implication from CRV.mem_sortDedup rules out the extra 1.
for kind in int rat; do
    if [[ $kind == int ]]; then
        module=lia_rqc input=cuts ty=ExactInt
    else
        module=rqc input=roots ty=ExactRat
    fi
    file="$mutant/crates/crv-core/src/$module.rs"
    cat > "$mutant/extra-value" <<EOF
    if $input.len() == 2 && ${input}[0].is_zero() && ${input}[1].is_zero() {
        return vec![$ty::zero(), $ty::one()];
    }
EOF
    sed -i "/^\(pub(crate) \)\?fn sort_and_dedup_/,/^}/ {
        /^{$/r $mutant/extra-value
    }" "$file"
    expect_rejection "$module" "contains_${kind}_elem($input@," "sort-$kind"
    cp "$mutant/pristine/$module.rs" "$file"
done

for module in trace lia_compiler; do
    file="$mutant/crates/crv-core/src/$module.rs"
    sed -i '/^fn clone_.*snapshot(/,/^}/s/s.relations.clone()/Arc::new(Vec::new())/' "$file"
    expect_rejection "$module" 'res == *s' "clone-$module" 'clone_*'
    cp "$mutant/pristine/$module.rs" "$file"
done

lia="$mutant/crates/crv-core/src/lia_rqc_philly.rs"
sed -i '/^pub fn is_no_ex_z(/,/^}/s/IntFormula::ExZ(_) => return false/IntFormula::ExZ(_) => return true/' "$lia"
expect_rejection lia_rqc_philly 'res == is_no_ex_z_spec(*f)'
cp "$mutant/pristine/lia_rqc_philly.rs" "$lia"

sed -i '/^pub fn has_no_bound_ex_z_tp(/,/^}/s/^    check_lia_binders/    !check_lia_binders/' "$lia"
expect_rejection lia_rqc_philly 'res == has_no_bound_ex_z_tp_spec(*f)' lia-bound-tp has_no_bound_ex_z_tp
cp "$mutant/pristine/lia_rqc_philly.rs" "$lia"

sed -i '/^pub fn is_linear_in_ex_z(/,/^}/s/^    check_lia_binders/    !check_lia_binders/' "$lia"
expect_rejection lia_rqc_philly 'res == is_linear_in_ex_z_spec(*f)' lia-linear is_linear_in_ex_z
cp "$mutant/pristine/lia_rqc_philly.rs" "$lia"

lra="$mutant/crates/crv-core/src/lra_rqc_philly.rs"
sed -i '/^pub fn has_no_bound_real_lra_tp(/,/^}/s/^    check_lra_binder_scope/    !check_lra_binder_scope/' "$lra"
expect_rejection lra_rqc_philly 'result == has_no_bound_real_lra_tp_spec(*f)' lra-bound-tp has_no_bound_real_lra_tp
cp "$mutant/pristine/lra_rqc_philly.rs" "$lra"

sed -i '/^pub fn has_linear_ex_r_targets(/,/^}/s/^    check_lra_binder_scope/    !check_lra_binder_scope/' "$lra"
expect_rejection lra_rqc_philly 'result == has_linear_ex_r_targets_spec(*f)' lra-linear has_linear_ex_r_targets
cp "$mutant/pristine/lra_rqc_philly.rs" "$lra"

# Replacing a verified output with a different body or result must fail at
# the public source-derived contract, even after the local proofs succeeded.
compiler="$mutant/crates/crv-core/src/compiler.rs"
sed -i '/^pub fn compile_lra(/,/^}/s/^    Ok(plan)$/    Ok(build_lra_ctra(ExecutableQuery::Affine(QueryPlan::Tp(0)), plan.past, plan.future))/' "$compiler"
expect_rejection compiler 'Ok(plan) => plan.wf()' lra-compile compile_lra
cp "$mutant/pristine/compiler.rs" "$compiler"

sed -i '/^pub fn try_eval_plan(/,/^}/s/^    try_eval_plan_checked(plan, trace, anchor, env, &proj_eliminate)$/    Err(NraEvalError::MalformedEnv)/' "$compiler"
expect_rejection compiler '==> res == Ok(eval_plan_spec(' lra-eval try_eval_plan
cp "$mutant/pristine/compiler.rs" "$compiler"

lia_compiler="$mutant/crates/crv-core/src/lia_compiler.rs"
sed -i '/^pub fn compile_lia(/,/^}/s/^    Ok(plan)$/    Ok(build_lia_ctra(LiaExecutableQuery::Affine(LiaQueryPlan::Tp(0)), plan.past, plan.future))/' "$lia_compiler"
expect_rejection lia_compiler 'Ok(plan) => plan.wf()' lia-compile compile_lia
cp "$mutant/pristine/lia_compiler.rs" "$lia_compiler"

sed -i '/^pub fn lia_query_is_wf(/,/^}/s/^    lia_exec_admission_verified(q)$/    true/' "$lia_compiler"
expect_rejection lia_compiler 'b == lia_query_wf_spec(*q)' lia-query lia_query_is_wf
cp "$mutant/pristine/lia_compiler.rs" "$lia_compiler"

sed -i '/^pub fn try_eval_lia_plan(/,/^}/s/^    lia_mixed_try_eval_plan(plan, trace, anchor, env, lia_eval_affine_query)$/    Err(LiaEvalError::MalformedEnv)/' "$lia_compiler"
expect_rejection lia_compiler '==> res == Ok(eval_lia_plan_spec(' lia-eval try_eval_lia_plan
cp "$mutant/pristine/lia_compiler.rs" "$lia_compiler"

nra="$mutant/crates/crv-core/src/nra_compiler.rs"
sed -i '/^pub fn compile_nra(/,/^}/s/^    Ok(plan)$/    Ok(NraCTRAPlan { body: NraExecutableQuery::Tp(0), past: plan.past, future: plan.future, projected: OnceLock::default() })/' "$nra"
expect_rejection nra_compiler 'Ok(plan) => plan.wf()' nra-compile compile_nra
cp "$mutant/pristine/nra_compiler.rs" "$nra"

sed -i '/^pub fn eval_nra_plan(/,/^}/s/^        eval_nra_closed(.*)$/        Err(NraEvalError::MalformedEnv)/' "$nra"
expect_rejection nra_compiler '==> res == Ok(eval_nra_plan_spec(' nra-eval eval_nra_plan
cp "$mutant/pristine/nra_compiler.rs" "$nra"

decision="$mutant/crates/crv-core/src/nra_rqc.rs"
sed -i '/^pub fn nra_decide_1(/,/^}/s/^            return Ok(true);$/            return Ok(false);/' "$decision"
expect_rejection nra_rqc 'bool_nra_wf_spec(*phi) ==> res == Ok(nra_decide_1_spec(*phi))' nra-witness nra_decide_1
cp "$mutant/pristine/nra_rqc.rs" "$decision"

sed -i '/^pub fn compile_lia_philly_rqc(/,/^}/s/^    Ok(plan)$/    Err(LiaPhillyRqcError::NonLinearExZTarget)/' "$lia"
expect_rejection lia_rqc_philly 'match res {' lia-philly-compile compile_lia_philly_rqc
cp "$mutant/pristine/lia_rqc_philly.rs" "$lia"

sed -i '/^pub fn compile_lra_philly_rqc(/,/^}/s/^    Ok(plan)$/    Err(LraPhillyRqcError::BinderIndexOverflow)/' "$lra"
expect_rejection lra_rqc_philly 'match lra_philly_input_error_spec(' lra-philly-compile compile_lra_philly_rqc
cp "$mutant/pristine/lra_rqc_philly.rs" "$lra"

# Even a quantifier-free replacement with valid machine indices has to
# agree with the exact Lean collapse and preserve the original semantics.
sed -i '/^pub fn rqc_collapse_lra_philly(/,/^}/s/^    Ok(p)$/    Ok(CoreFormula::Tp(0))/' "$lra"
expect_rejection lra_rqc_philly 'if !has_linear_ex_r_targets_spec(*f)' lra-collapse rqc_collapse_lra_philly
cp "$mutant/pristine/lra_rqc_philly.rs" "$lra"

# An integer result still has to implement the source semantics.
sed -i '/^pub fn rqc_collapse_lia_philly(/,/^}/s/^    Ok(out)$/    Ok(IntFormula::Tp(0))/' "$lia"
expect_rejection lia_rqc_philly 'Ok(collapsed) => is_no_ex_z_spec(collapsed)' lia-collapse rqc_collapse_lia_philly
cp "$mutant/pristine/lia_rqc_philly.rs" "$lia"

# A missing event time must never be treated as a successful evaluation.
sed -i '/^pub fn try_eval_lia_philly_plan(/,/^}/s/return Err(LiaPhillyRqcError::TimesNotInDataDomain);/return Ok(true);/' "$lia"
expect_rejection lia_rqc_philly 'let trace_ok = int_trace_wf_spec(*trace)' lia-time try_eval_lia_philly_plan
cp "$mutant/pristine/lia_rqc_philly.rs" "$lia"
sed -i '/^pub fn try_eval_lra_philly_plan(/,/^}/s/return Err(LraPhillyRqcError::TimesNotInDataDomain);/return Ok(true);/' "$lra"
expect_rejection lra_rqc_philly 'result == match lra_philly_eval_error_spec(' lra-time try_eval_lra_philly_plan
cp "$mutant/pristine/lra_rqc_philly.rs" "$lra"

# The common ray test must decline unsupported mixed constraints.
project="$mutant/crates/crv-core/src/lia_compiler.rs"
sed -i '/^fn unit_has_unbounded_solution(/,/^}/s/^        false$/        true/' "$project"
expect_rejection lia_compiler 'ok ==> forall|env: Seq<int>|' unit-projection unit_has_unbounded_solution
cp "$mutant/pristine/lia_compiler.rs" "$project"

# An unsuccessful slice search must never certify the full projection.
sed -i '/^fn project_on_zero_slice(/,/^}/s/^    found$/    Some(false)/' "$project"
expect_rejection lia_compiler 'found.is_some() ==> forall|t: IntIndexedTrace' zero-slice project_on_zero_slice
cp "$mutant/pristine/lia_compiler.rs" "$project"

sed -i '/^pub fn lra_query_is_wf(/,/^}/s/^    true$/    false/' "$compiler"
expect_rejection compiler 'b == lra_query_wf_spec(*q)' lra-query lra_query_is_wf
cp "$mutant/pristine/compiler.rs" "$compiler"

sed -i '/^pub fn nra_query_is_wf(/,/^}/s/^    nra_query_validate(q).is_some()$/    nra_query_validate(q).is_none()/' "$nra"
expect_rejection nra_compiler 'b == nra_query_wf_spec(*q)' nra-query nra_query_is_wf
cp "$mutant/pristine/nra_compiler.rs" "$nra"

filter="$mutant/crates/crv-core/src/nra_interval_filter.rs"
sed -i '/^pub fn tail_sign_at_inf(/,/^}/s/Ok(eval_tail(phi, positive_inf))/Ok(eval_tail(phi, !positive_inf))/' "$filter"
expect_rejection nra_interval_filter 'bool_nra_wf_spec(*phi) ==> match res' tail-direction tail_sign_at_inf
cp "$mutant/pristine/nra_interval_filter.rs" "$filter"

# An interval gap can never justify reporting unsatisfiability.
sed -i '/^pub fn filter_bool_nra_software(/,/^}/s/Ok(NraFilterVerdict::Unknown)/Ok(NraFilterVerdict::DefiniteFalse)/' "$filter"
expect_rejection nra_interval_filter 'grid_intervals_wf_spec(grid@)) ==> match res' filter-gap filter_bool_nra_software
cp "$mutant/pristine/nra_interval_filter.rs" "$filter"

(
    cd crv-rust
    cargo test --locked -p crv-core
) > "$work/tests.log" 2>&1 || { tail -n 60 "$work/tests.log"; exit 1; }
grep 'test result:' "$work/tests.log"
