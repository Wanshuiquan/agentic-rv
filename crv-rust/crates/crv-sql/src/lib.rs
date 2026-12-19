#![forbid(unsafe_code)]

//! Relational Algebra and DuckDB SQL backend for RQC-collapsed two-sided
//! Extended MFOLTL (`algorithm/11-rqc-to-relational-algebra-and-sql.md`,
//! `formalization/crv-lean/CrvBlock7.lean`).

use std::fmt;

use crv_core::{CoreFormula, ExactInt, ExactRat, IndexedTrace, IntFormula, IntIndexedTrace, IntSnapshot, Snapshot};

pub mod arith;
pub mod duckdb_exec;
pub mod lowering;
mod opt_plan;
pub mod ra;

pub use duckdb_exec::{DuckDbEngine, DuckDbIntStreamMonitor, DuckDbRealStreamMonitor};
pub use lowering::{IntSqlProgram, RealSqlProgram, compile_int, compile_real, lia_sql, lra_sql, nra_sql};

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum SqlPlanMode {
    Reference,
    Optimized,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum SqlArithTier {
    ScaledHugeInt,
    ExactBigArith,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SqlCompileError {
    MalformedFormula(String),
    MalformedEnv(String),
    ShortEnv { required: usize, provided: usize },
    CollapseError(String),
}

impl fmt::Display for SqlCompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SqlCompileError::MalformedFormula(msg) => write!(f, "malformed formula: {msg}"),
            SqlCompileError::MalformedEnv(msg) => write!(f, "malformed environment: {msg}"),
            SqlCompileError::ShortEnv { required, provided } => {
                write!(f, "environment too short: required {required}, provided {provided}")
            }
            SqlCompileError::CollapseError(msg) => write!(f, "RQC collapse failed: {msg}"),
        }
    }
}

impl std::error::Error for SqlCompileError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SqlExecError {
    MalformedTrace(String),
    TimesNotInDataDomain,
    OutOfBoundsAnchor { anchor: usize, len: usize },
    DuckDb(String),
}

impl fmt::Display for SqlExecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SqlExecError::MalformedTrace(msg) => write!(f, "malformed trace: {msg}"),
            SqlExecError::TimesNotInDataDomain => {
                write!(f, "trace global timepoints missing from active data domain")
            }
            SqlExecError::OutOfBoundsAnchor { anchor, len } => {
                write!(f, "anchor {anchor} out of bounds for trace length {len}")
            }
            SqlExecError::DuckDb(msg) => write!(f, "DuckDB error: {msg}"),
        }
    }
}

impl std::error::Error for SqlExecError {}

#[derive(Debug, Clone, serde::Serialize)]
pub struct SqlEvalStats {
    pub plan_mode: SqlPlanMode,
    pub arith_tier: SqlArithTier,
    pub threads: usize,
    pub load_ns: u128,
    pub query_ns: u128,
    pub total_ns: u128,
    pub sql_text: String,
}

#[allow(dead_code)]
pub(crate) fn _type_check_imports(
    _cf: &CoreFormula,
    _if: &IntFormula,
    _er: &ExactRat,
    _ei: &ExactInt,
    _it: &IndexedTrace,
    _iit: &IntIndexedTrace,
    _s: &Snapshot,
    _is: &IntSnapshot,
) {
}
