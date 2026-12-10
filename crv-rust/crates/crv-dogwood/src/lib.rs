#![forbid(unsafe_code)]

//! Dual-mode Dogwood bridge and optional upstream `dogwood_language::TemporalEngine` adapter.
//!
//! Semantics and `SafeFragment` certification contracts match `crv-lean/CrvBlock1/DogwoodBridge.lean`.

pub mod adapter;
pub mod compiler;
pub mod eval;
pub mod incremental;
#[cfg(feature = "dogwood-upstream")]
pub mod upstream;
pub mod value;

pub use adapter::{AdapterRejection, PreparedLeaf, TemporalAdapter};
pub use compiler::{
    BoolPlan, Mode, RowsPlan, SafeFragment, certify_safe_fragment, eval_checked_bool,
    eval_checked_rows, is_closed, row_flow, to_core_plan, try_to_core_plan,
};
pub use eval::{
    Agg, Arith, Cmp, DogwoodEvent, DogwoodFormula, Identity, NumericAudit, Predicate, Term,
    TimeUnit, Window, eval_bool, eval_bool_with_audit, eval_comparison, eval_rows,
    eval_rows_with_audit, validate_formula_field_paths, validate_term_field_paths,
};
pub use incremental::{
    AggWindowEngine, AggWindowPlan, DedupCountWindow, DedupKey, DedupSumWindow,
    DogwoodIncrementalNode, ExactCountWindow, ExactSumWindow, IncrementalPlan,
    IncrementalTermNode, IncrementalTermPlan, PartitionLeafEngine, PrevSlot,
    clamp_exact_int_to_i64, compile_incremental_plan, compile_incremental_term_plan,
    is_incrementally_supported,
};
#[cfg(feature = "dogwood-upstream")]
pub use upstream::DogwoodTemporalEngine;
pub use value::{
    DogwoodValue, Env, Row, arith_saturate_i64, canonical_decimal, clamp_i128_to_i64,
    distinct_rows, encode_field_path, join_rows, project_dedup, rows_eq, sum_clamp_i64,
    try_encode_field_path,
};
