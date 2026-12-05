#![forbid(unsafe_code)]

//! Dual-mode Dogwood bridge and optional upstream `dogwood_language::TemporalEngine` adapter.
//!
//! Semantics and `SafeFragment` certification contracts match `crv-lean/CrvBlock1/DogwoodBridge.lean`.

pub mod adapter;
pub mod compiler;
pub mod eval;
#[cfg(feature = "dogwood-upstream")]
pub mod upstream;
pub mod value;

pub use adapter::{AdapterRejection, PreparedLeaf, TemporalAdapter};
pub use compiler::{
    BoolPlan, Mode, RowsPlan, SafeFragment, certify_safe_fragment, eval_checked_bool,
    eval_checked_rows, is_closed, row_flow, to_core_plan,
};
pub use eval::{
    Agg, Arith, Cmp, DogwoodEvent, DogwoodFormula, Identity, NumericAudit, Predicate, Term,
    TimeUnit, Window, eval_bool, eval_bool_with_audit, eval_comparison, eval_rows,
    eval_rows_with_audit,
};
#[cfg(feature = "dogwood-upstream")]
pub use upstream::DogwoodTemporalEngine;
pub use value::{
    DogwoodValue, Env, Row, arith_saturate_i64, canonical_decimal, clamp_i128_to_i64,
    distinct_rows, join_rows, project_dedup, rows_eq, sum_clamp_i64,
};
