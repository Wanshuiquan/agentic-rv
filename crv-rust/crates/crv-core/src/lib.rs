#![forbid(unsafe_code)]

//! Independent core logic, window-local semantics, and 3-tier RQC compiler
//! for two-sided Extended MFOLTL.
//!
//! Contracts (`spec fn`, `requires`, `ensures`, `invariant`, `proof fn`) inside
//! `verus! { ... }` blocks are extracted 1-to-1 from the Lean 4 formalization in
//! `crv-lean/`.

pub mod compiler;
pub mod formula;
pub mod interval;
pub mod num;
pub mod rqc;
pub mod trace;

pub use compiler::{
    CTRAPlan, CompileError, ConstAffineAtom, ConstAffineExpr, ExecutableQuery, ParametricAtom,
    ParametricMatrix, QFLinearFormula, QueryPlan, compile_lra, eval_plan, instantiate_rel,
};
pub use formula::{ArithAtom, CoreFormula, HorizonPair, Poly, VarId};
pub use interval::{Interval, RightBound};
pub use num::ExactRat;
pub use rqc::{
    BoolLRA, CmpOp, ConjBounds, LinearAtom1D, LowerBound, RqcTierUsed, SignSplitBound, UpperBound,
    build_sample_points, helly_decide, sign_split_bound, tiered_decide_1,
};
pub use trace::{IndexedTrace, Snapshot};
