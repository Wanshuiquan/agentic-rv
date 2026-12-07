#![forbid(unsafe_code)]

//! Independent core logic, window-local semantics, and 3-tier RQC compiler
//! for two-sided Extended MFOLTL.
//!
//! Contracts (`spec fn`, `requires`, `ensures`, `invariant`, `proof fn`) inside
//! `verus! { ... }` blocks are extracted 1-to-1 from the Lean 4 formalization in
//! `crv-lean/`.

pub mod compiler;
pub mod formula;
pub mod int_num;
pub mod interval;
pub mod lia_compiler;
pub mod lia_rqc;
pub mod num;
pub mod rqc;
pub mod trace;

pub use compiler::{
    CTRAPlan, CompileError, ConstAffineAtom, ConstAffineExpr, ExecutableQuery, ParametricAtom,
    ParametricMatrix, QFLinearFormula, QueryPlan, compile_lra, eval_plan, instantiate_rel,
};
pub use formula::{ArithAtom, CoreFormula, HorizonPair, Poly, VarId};
pub use int_num::ExactInt;
pub use interval::{Interval, RightBound};
pub use lia_compiler::{
    ConstIntAffineExpr, ConstIntAtom, IntArithAtom, IntFormula, IntIndexedTrace, IntPoly,
    IntSnapshot, LiaCTRAPlan, LiaCompileError, LiaExecutableQuery, LiaQueryPlan,
    ParametricLiaAtom, ParametricLiaMatrix, QFIntFormula, compile_lia, eval_lia_plan,
    instantiate_int_rel,
};
pub use lia_rqc::{
    BoolLIA, CongrIntAtom1D, LiaConjBounds, LiaRqcTierUsed, LiaSplitBound, LinearIntAtom1D,
    build_lia_sample_points, ceil_div_pos, floor_div_pos, lia_helly_decide,
    lia_helly_decide_with_probe, lia_sign_split_bound, tiered_lia_decide_1,
};
pub use num::ExactRat;
pub use rqc::{
    BoolLRA, CmpOp, ConjBounds, LinearAtom1D, LowerBound, RqcTierUsed, SignSplitBound, UpperBound,
    build_sample_points, helly_decide, sign_split_bound, tiered_decide_1,
};
pub use trace::{IndexedTrace, Snapshot};
