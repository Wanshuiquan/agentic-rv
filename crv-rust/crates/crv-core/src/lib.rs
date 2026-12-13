#![forbid(unsafe_code)]

//! Independent core logic, window-local semantics, and 3-tier RQC compiler
//! for two-sided Extended MFOLTL.
//!
//! Run `./tools/lean-verus/run.sh check` at the repository root to check the
//! Lean-derived contracts. The generated inventory in `tools/lean-verus/COVERAGE.md`
//! identifies their sources. Other contracts and loop invariants are maintained by hand.

#[macro_use]
mod ast_macros;

pub mod compiler;
pub mod formula;
pub mod int_num;
pub mod interval;
pub mod iter_json;
pub mod lia_compiler;
pub mod lia_rqc;
pub mod lia_rqc_philly;
mod locality;
pub mod lra_rqc_philly;
pub mod nra_compiler;
pub mod nra_interval_filter;
pub mod nra_rqc;
pub mod num;
pub mod online_classifier;
pub mod rqc;
pub mod trace;

pub use compiler::{
    CTRAPlan, CompileError, ConstAffineAtom, ConstAffineExpr, ExecutableQuery, ParametricAtom,
    ParametricMatrix, QFLinearFormula, QueryPlan, compile_lra, eval_plan, instantiate_rel,
    lra_query_is_wf, try_eval_plan, try_eval_plan_trace,
};
pub use formula::{ArithAtom, CoreFormula, HorizonPair, Poly, VarId, VarRenameError};
pub use int_num::ExactInt;
pub use interval::{Interval, RightBound};
pub use lia_compiler::{
    ConstIntAffineExpr, ConstIntAtom, IntArithAtom, IntFormula, IntIndexedTrace, IntPoly,
    IntSnapshot, LiaCTRAPlan, LiaCompileError, LiaEvalError, LiaExecutableQuery, LiaQueryPlan,
    ParametricLiaAtom, ParametricLiaMatrix, QFIntFormula, compile_lia, eval_lia_plan,
    instantiate_int_rel, lia_query_is_wf, try_eval_lia_plan, try_eval_lia_plan_trace,
};
pub use lia_rqc::{
    BoolLIA, CongrIntAtom1D, LiaConjBounds, LiaRqcTierUsed, LiaSplitBound, LinearIntAtom1D,
    MAX_LIA_ENUM_PERIOD, build_lia_sample_points, ceil_div_pos, floor_div_pos, lia_helly_decide,
    lia_helly_decide_with_probe, lia_sign_split_bound, tiered_lia_decide_1,
    try_build_lia_sample_points,
};
pub use lia_rqc_philly::{
    LiaPhillyCollapsedPlan, LiaPhillyRqcError, compile_lia_philly_rqc, has_no_bound_ex_z_tp,
    is_linear_in_ex_z, is_no_ex_z, rqc_collapse_lia_philly, try_eval_lia_philly_plan,
};
pub use lra_rqc_philly::{
    LraPhillyCollapsedPlan, LraPhillyRqcError, compile_lra_philly_rqc, eval_after_cmp,
    eval_exact_cmp, eval_neg_inf_cmp, has_linear_ex_r_targets, has_no_bound_real_lra_tp,
    rqc_collapse_lra_philly, try_eval_lra_philly_plan,
};
pub use nra_compiler::{
    CanonicalSignKey, CollapsedCoreFormula, Monomial, NraCTRAPlan, NraEvalError,
    NraExecutableQuery, ObservationTemplate, ParamPoly, PureNRA, QFPolyFormula, RqcCollapseError,
    SignKey, canonical_sign_key, compile_nra, elim_pure_nra, eval_collapsed_core,
    eval_core_no_ex_r, eval_core_no_ex_r_window_local, eval_nra_plan, has_no_bound_real_tp,
    is_no_ex_r, nra_query_is_wf, poly_all_consts_wf, poly_and_all, poly_or_all, rqc_collapse_core,
    rqc_collapse_core_with, separate_db_with, trace_times_in_data_domain, try_canonical_sign_key,
    try_elim_pure_nra, try_eval_nra_plan,
};
pub use nra_interval_filter::{
    DEFAULT_NRA_FILTER_GRID_CELLS, IntervalBool3, NraFilterVerdict, and3,
    filter_bool_nra_software, not3, or3, resolve_nra_batch_with_fallback,
    resolve_nra_filter_with_fallback, tail_sign_at_inf,
};
pub use nra_rqc::{
    AlgebraicRoot, BoolNRA, IsolatedRoot, IsolatedRootError, Sign3, UniPolyRat, bool_nra_is_wf,
    cmp_holds_sign, composed_avg_poly, default_jth_root, hormander_interval_split,
    hormander_table_1d, isolate_ordered_real_roots, nra_decide_1, split_insert_table,
    sturm_variations, trim_trailing_zeros, try_default_jth_root, try_hormander_table_1d,
    try_isolate_ordered_real_roots,
};
pub use num::ExactRat;
pub use online_classifier::{
    ExAdomIntervalClause, LiaHellyEventEval, LiaHellyMonitorSpec, LraEventWitnessTemplate,
    LraHellyEventEval, LraHellyMonitorSpec, OnlineLiaClass, OnlineLraClass, RuntimeConvexWitness,
    RuntimeRatBound, RuntimeRatInterval, SharedSinceTemplate, SlotAffineExpr, TemplateSlotError,
    TemplateVar, TupleAtomConstraint, classify_lia_online, classify_lra_online,
    extract_shared_since_template,
};
pub use rqc::{
    BoolLRA, CmpOp, ConjBounds, LinearAtom1D, LowerBound, RqcTierUsed, SignSplitBound, UpperBound,
    build_sample_points, helly_decide, sign_split_bound, tiered_decide_1,
};
pub use trace::{IndexedTrace, Snapshot};
