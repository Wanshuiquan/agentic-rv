"""Verus trust boundaries in crv-core at 2fc1065, 562408c and 8d7d766.

Store the names here so shallow checkouts do not need a Git history.
ORIGINAL_* cover public functions. EXTERNAL_* include private ones.
External type specifications are counted separately in TRUSTED.md.
"""

ORIGINAL_OPAQUE = frozenset({
    "compiler::core_formula_min_env_spec",
    "compiler::eval_lra_spec",
    "compiler::eval_plan_spec",
    "compiler::formula_past_only_spec",
    "compiler::lra_query_min_env_spec",
    "compiler::lra_query_wf_spec",
    "int_num::big_int_view",
    "lia_compiler::eval_lia_plan_spec",
    "lia_compiler::eval_lia_spec",
    "lia_compiler::int_formula_min_env_spec",
    "lia_compiler::lia_query_min_env_spec",
    "lia_compiler::lia_query_wf_spec",
    "lia_rqc_philly::int_formula_binder_view",
    "lia_rqc_philly::int_formula_guarded_adom_spec",
    "lia_rqc_philly::int_formula_horizon_spec",
    "lia_rqc_philly::int_formula_intervals_wf_spec",
    "lia_rqc_philly::int_formula_moduli_valid_spec",
    "lia_rqc_philly::int_snapshot_contains_spec",
    "lia_rqc_philly::lia_affine_query_view",
    "lra_rqc_philly::lra_affine_query_view",
    "lra_rqc_philly::lra_formula_view",
    "nra_compiler::eval_nra_plan_spec",
    "nra_compiler::eval_nra_spec",
    "nra_compiler::nra_query_min_env_spec",
    "nra_compiler::nra_query_wf_spec",
    "nra_interval_filter::tail_sign_spec",
    "nra_rqc::bool_nra_wf_spec",
    "nra_rqc::nra_decide_1_spec",
    "num::big_rat_view",
    "trace::snapshot_contains_rat",
    "trace::snapshot_wf_spec",
})

ORIGINAL_EXTERNAL = frozenset({
    "compiler::compile_lra",
    "compiler::eval_plan",
    "compiler::lra_query_is_wf",
    "compiler::try_eval_plan",
    "int_num::ExactInt::add",
    "int_num::ExactInt::clone_int",
    "int_num::ExactInt::div_rem_euclid_pos",
    "int_num::ExactInt::eq_int",
    "int_num::ExactInt::is_negative",
    "int_num::ExactInt::is_positive",
    "int_num::ExactInt::is_zero",
    "int_num::ExactInt::le_int",
    "int_num::ExactInt::lt_int",
    "int_num::ExactInt::mul",
    "int_num::ExactInt::neg",
    "int_num::ExactInt::sub",
    "int_num::ExactInt::try_to_usize",
    "lia_compiler::compile_lia",
    "lia_compiler::eval_lia_plan",
    "lia_compiler::lia_query_is_wf",
    "lia_compiler::try_eval_lia_plan",
    "lia_rqc_philly::compile_lia_philly_rqc",
    "lia_rqc_philly::has_no_bound_ex_z_tp",
    "lia_rqc_philly::is_linear_in_ex_z",
    "lia_rqc_philly::is_no_ex_z",
    "lia_rqc_philly::rqc_collapse_lia_philly",
    "lia_rqc_philly::try_eval_lia_philly_plan",
    "lra_rqc_philly::compile_lra_philly_rqc",
    "lra_rqc_philly::has_linear_ex_r_targets",
    "lra_rqc_philly::has_no_bound_real_lra_tp",
    "lra_rqc_philly::is_no_ex_r",
    "lra_rqc_philly::rqc_collapse_lra_philly",
    "lra_rqc_philly::try_eval_lra_philly_plan",
    "nra_compiler::compile_nra",
    "nra_compiler::eval_nra_plan",
    "nra_compiler::nra_query_is_wf",
    "nra_interval_filter::filter_bool_nra_software",
    "nra_interval_filter::tail_sign_at_inf",
    "nra_rqc::bool_nra_is_wf",
    "nra_rqc::nra_decide_1",
    "num::ExactRat::add",
    "num::ExactRat::clone_rat",
    "num::ExactRat::div_checked",
    "num::ExactRat::eq_rat",
    "num::ExactRat::is_positive",
    "num::ExactRat::is_zero",
    "num::ExactRat::le_rat",
    "num::ExactRat::lt_rat",
    "num::ExactRat::mul",
    "num::ExactRat::neg",
    "num::ExactRat::new",
    "num::ExactRat::sub",
    "trace::IndexedTrace::active_domain_values",
    "trace::exact_rat_is_wf",
    "trace::snapshot_is_wf",
})

_ORIGINAL_PRIVATE = frozenset({
    "lia_compiler::clone_int_snapshot",
    "lia_rqc::sort_and_dedup_ints",
    "rqc::sort_and_dedup_roots",
    "trace::clone_snapshot",
})

# Count the original 45 by name. Moving a contract to a new private wrapper
# does not reduce the reported net trust boundary.
EXTERNAL_562408C = (ORIGINAL_EXTERNAL - {
    "int_num::ExactInt::eq_int",
    "int_num::ExactInt::is_negative",
    "int_num::ExactInt::is_positive",
    "int_num::ExactInt::is_zero",
    "int_num::ExactInt::le_int",
    "int_num::ExactInt::lt_int",
    "int_num::ExactInt::try_to_usize",
    "lra_rqc_philly::is_no_ex_r",
    "nra_rqc::bool_nra_is_wf",
    "num::ExactRat::is_positive",
    "num::ExactRat::is_zero",
    "trace::IndexedTrace::active_domain_values",
    "trace::exact_rat_is_wf",
    "trace::snapshot_is_wf",
}) | _ORIGINAL_PRIVATE

# All remaining numeric methods acquired proofs. Only the two conversions
# to native payloads were added to the trusted set.
EXTERNAL_8D7D766 = frozenset(
    k for k in EXTERNAL_562408C if not k.startswith(("int_num::", "num::"))
) | {"int_num::native_from_digits", "num::native_ratio"}

# Private Verus exec slots managed by Lean. Registration never changes visibility.
PRIVATE_EXEC = _ORIGINAL_PRIVATE | {
    "lia_compiler::unit_ray",
    "lia_compiler::unit_has_unbounded_solution",
    "lia_compiler::affine_axis",
    "lia_compiler::project_on_zero_slice",
}

# The previous release had two private conversions in addition to the public
# trusted API. Their removal must not be reported as two verified functions.
EXTERNAL_C3886FD = EXTERNAL_8D7D766 - _ORIGINAL_PRIVATE - {
    "lia_rqc_philly::is_no_ex_z",
    "lia_rqc_philly::has_no_bound_ex_z_tp",
    "lra_rqc_philly::has_no_bound_real_lra_tp",
}

# These are the only remaining assumed function bodies. The compiler checks
# each contract read-only. Shrinking this set does not require updating the
# historical baselines. Moving a body out of Verus fails the migration gate.
TRUSTED_EXEC = frozenset({
    "compiler::compile_lra",
    "compiler::try_eval_plan",
    "lia_compiler::compile_lia",
    "lia_compiler::lia_query_is_wf",
    "lia_compiler::try_eval_lia_plan",
    "lia_rqc_philly::compile_lia_philly_rqc",
    "lia_rqc_philly::rqc_collapse_lia_philly",
    "lra_rqc_philly::compile_lra_philly_rqc",
    "lra_rqc_philly::rqc_collapse_lra_philly",
    "nra_compiler::compile_nra",
    "nra_compiler::eval_nra_plan",
    "nra_rqc::nra_decide_1",
})
