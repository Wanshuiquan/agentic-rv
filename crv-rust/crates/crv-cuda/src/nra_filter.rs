//! Flat CSR/SoA batch packing, outward-rounded IEEE-754 interval evaluation, and
//! GPU/CpuSim filter backend traits for unbounded 1D `BoolNRA` trees
//! (`CrvBlock6/CertifiedIntervalFilter.lean`).
//!
//! Exact fallback resolves formulas that the outward interval filter leaves unknown.

use std::{cmp::Ordering, thread};

pub use crv_core::nra_interval_filter::NraFilterVerdict;
use crv_core::nra_interval_filter::{
    IntervalBool3, and3, not3, or3, resolve_nra_batch_with_fallback,
};
use crv_core::nra_rqc::{BoolNRA, Sign3, UniPolyRat, cmp_holds_sign};
use crv_core::num::ExactRat;
use crv_core::rqc::CmpOp;
use crv_core::trace::exact_rat_is_wf;
use num_bigint::{BigInt, Sign};
use num_traits::ToPrimitive;
use rayon::prelude::*;

use crate::backend::{CpuSimBackend, CudaPhaseTimings, ExecutionTarget};
use crate::marshal::MarshalError;
use crate::types::{CudaFallbackReason, CudaInputError};

pub const NRA_NODE_GUARD_FALSE: u8 = 0;
pub const NRA_NODE_GUARD_TRUE: u8 = 1;
pub const NRA_NODE_ATOM: u8 = 2;
pub const NRA_NODE_NEG: u8 = 3;
pub const NRA_NODE_CONJ: u8 = 4;
pub const NRA_NODE_DISJ: u8 = 5;

pub const NRA_CMP_EQ: u8 = 0;
pub const NRA_CMP_NE: u8 = 1;
pub const NRA_CMP_LT: u8 = 2;
pub const NRA_CMP_LE: u8 = 3;
pub const NRA_CMP_GT: u8 = 4;
pub const NRA_CMP_GE: u8 = 5;

pub const NRA_TAIL_POS_TRUE: u8 = 0b0000_0001;
pub const NRA_TAIL_NEG_TRUE: u8 = 0b0000_0010;

/// CSR-packed, GPU-ready batch of 1D `BoolNRA` formulas with outward-rounded
/// `f64` coefficient intervals, Cauchy box radii `[-b_i, b_i]`, and exact
/// asymptotic tail shortcut flags.
#[derive(Debug, Clone, PartialEq)]
pub struct MarshaledNraFilterBatch {
    formula_node_offsets: Vec<u32>,
    node_kinds: Vec<u8>,
    node_op_or_val: Vec<u8>,
    node_lhs_or_poly: Vec<u32>,
    node_rhs: Vec<u32>,
    poly_coeff_offsets: Vec<u32>,
    poly_coeff_lo: Vec<f64>,
    poly_coeff_hi: Vec<f64>,
    cauchy_bounds: Vec<f64>,
    tail_true_flags: Vec<u8>,
    grid_cells: u32,
}

impl MarshaledNraFilterBatch {
    #[allow(clippy::too_many_arguments)]
    pub fn try_new(
        formula_node_offsets: Vec<u32>,
        node_kinds: Vec<u8>,
        node_op_or_val: Vec<u8>,
        node_lhs_or_poly: Vec<u32>,
        node_rhs: Vec<u32>,
        poly_coeff_offsets: Vec<u32>,
        poly_coeff_lo: Vec<f64>,
        poly_coeff_hi: Vec<f64>,
        cauchy_bounds: Vec<f64>,
        tail_true_flags: Vec<u8>,
        grid_cells: u32,
    ) -> Result<Self, CudaInputError> {
        let batch = Self {
            formula_node_offsets,
            node_kinds,
            node_op_or_val,
            node_lhs_or_poly,
            node_rhs,
            poly_coeff_offsets,
            poly_coeff_lo,
            poly_coeff_hi,
            cauchy_bounds,
            tail_true_flags,
            grid_cells,
        };
        batch.validate()?;
        Ok(batch)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn from_validated_parts(
        formula_node_offsets: Vec<u32>,
        node_kinds: Vec<u8>,
        node_op_or_val: Vec<u8>,
        node_lhs_or_poly: Vec<u32>,
        node_rhs: Vec<u32>,
        poly_coeff_offsets: Vec<u32>,
        poly_coeff_lo: Vec<f64>,
        poly_coeff_hi: Vec<f64>,
        cauchy_bounds: Vec<f64>,
        tail_true_flags: Vec<u8>,
        grid_cells: u32,
    ) -> Self {
        let batch = Self {
            formula_node_offsets,
            node_kinds,
            node_op_or_val,
            node_lhs_or_poly,
            node_rhs,
            poly_coeff_offsets,
            poly_coeff_lo,
            poly_coeff_hi,
            cauchy_bounds,
            tail_true_flags,
            grid_cells,
        };
        debug_assert!(batch.validate().is_ok());
        batch
    }

    pub fn validate(&self) -> Result<(), CudaInputError> {
        validate_grid_cells(self.grid_cells)?;
        let nodes = self.node_count();
        let formulas = self.formula_count();
        if u32::try_from(formulas).is_err() || u32::try_from(self.poly_count()).is_err() {
            return Err(CudaInputError::InvalidCsrLayout(
                "NRA row count exceeds u32",
            ));
        }
        if self.node_op_or_val.len() != nodes
            || self.node_lhs_or_poly.len() != nodes
            || self.node_rhs.len() != nodes
            || self.cauchy_bounds.len() != formulas
            || self.tail_true_flags.len() != formulas
            || self.poly_coeff_lo.len() != self.poly_coeff_hi.len()
        {
            return Err(CudaInputError::MismatchedLengths);
        }
        let valid_offsets = |offsets: &[u32], total| {
            offsets.first() == Some(&0)
                && offsets.last().is_some_and(|&last| last as usize == total)
                && offsets.windows(2).all(|pair| pair[0] <= pair[1])
        };
        if !valid_offsets(&self.formula_node_offsets, nodes)
            || !valid_offsets(&self.poly_coeff_offsets, self.poly_coeff_lo.len())
        {
            return Err(CudaInputError::InvalidCsrLayout("invalid NRA offsets"));
        }
        if self
            .cauchy_bounds
            .iter()
            .any(|&b| !b.is_finite() || b < 1.0)
            || self
                .tail_true_flags
                .iter()
                .any(|&flags| flags & !TAIL_MASK != 0)
            || self
                .poly_coeff_lo
                .iter()
                .zip(&self.poly_coeff_hi)
                .any(|(&lo, &hi)| !lo.is_finite() || !hi.is_finite() || lo > hi)
        {
            return Err(CudaInputError::InvalidCsrLayout(
                "invalid NRA interval or tail flags",
            ));
        }

        let mut roots = Vec::new();
        for pair in self.formula_node_offsets.windows(2) {
            let (start, end) = (pair[0] as usize, pair[1] as usize);
            roots.clear();
            for node in start..end {
                let lhs = self.node_lhs_or_poly[node];
                let rhs = self.node_rhs[node];
                match self.node_kinds[node] {
                    NRA_NODE_GUARD_FALSE | NRA_NODE_GUARD_TRUE => {}
                    NRA_NODE_ATOM
                        if (lhs as usize) < self.poly_count()
                            && self.node_op_or_val[node] <= NRA_CMP_GE => {}
                    NRA_NODE_NEG if roots.pop() == Some(lhs) => {}
                    NRA_NODE_CONJ | NRA_NODE_DISJ
                        if roots.pop() == Some(rhs) && roots.pop() == Some(lhs) => {}
                    _ => {
                        return Err(CudaInputError::InvalidCsrLayout(
                            "invalid NRA postorder node",
                        ));
                    }
                }
                roots.push((node - start) as u32);
            }
            if roots.len() != 1 {
                return Err(CudaInputError::InvalidCsrLayout("invalid NRA formula root"));
            }
        }
        Ok(())
    }

    pub fn formula_count(&self) -> usize {
        self.formula_node_offsets.len().saturating_sub(1)
    }

    pub fn node_count(&self) -> usize {
        self.node_kinds.len()
    }

    pub fn poly_count(&self) -> usize {
        self.poly_coeff_offsets.len().saturating_sub(1)
    }

    pub fn grid_cells(&self) -> u32 {
        self.grid_cells
    }

    pub fn formula_node_offsets(&self) -> &[u32] {
        &self.formula_node_offsets
    }

    pub fn node_kinds(&self) -> &[u8] {
        &self.node_kinds
    }

    pub fn node_op_or_val(&self) -> &[u8] {
        &self.node_op_or_val
    }

    pub fn node_lhs_or_poly(&self) -> &[u32] {
        &self.node_lhs_or_poly
    }

    pub fn node_rhs(&self) -> &[u32] {
        &self.node_rhs
    }

    pub fn poly_coeff_offsets(&self) -> &[u32] {
        &self.poly_coeff_offsets
    }

    pub fn poly_coeff_lo(&self) -> &[f64] {
        &self.poly_coeff_lo
    }

    pub fn poly_coeff_hi(&self) -> &[f64] {
        &self.poly_coeff_hi
    }

    pub fn cauchy_bounds(&self) -> &[f64] {
        &self.cauchy_bounds
    }

    pub fn tail_true_flags(&self) -> &[u8] {
        &self.tail_true_flags
    }
}

/// Telemetry returned alongside exact batch NRA filter + fallback verdicts.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct NraFilterStats {
    pub target: ExecutionTarget,
    pub total_formulas: usize,
    pub definite_true_count: usize,
    pub definite_false_count: usize,
    pub unknown_fallback_count: usize,
    pub grid_cells: u32,
    pub phase_timings: Option<CudaPhaseTimings>,
}

const MIN_NRA_PARALLEL: usize = 1024;

#[derive(Clone, Copy)]
struct RootEntry {
    idx: u32,
    pos_tail: bool,
    neg_tail: bool,
}

#[inline]
fn atom_tail_signs(poly: &UniPolyRat, op: CmpOp) -> (bool, bool) {
    let (pos_sign, neg_sign) = poly
        .coeffs
        .iter()
        .enumerate()
        .rfind(|(_, c)| !c.is_zero())
        .map_or((Sign3::Zero, Sign3::Zero), |(degree, leading)| {
            let s = Sign3::from_rat(leading);
            let neg_s = if degree % 2 == 1 { s.neg_sign() } else { s };
            (s, neg_s)
        });
    (cmp_holds_sign(op, pos_sign), cmp_holds_sign(op, neg_sign))
}

fn reset_nra_batch_empty(batch: &mut MarshaledNraFilterBatch, grid_cells: u32) {
    batch.formula_node_offsets.clear();
    batch.formula_node_offsets.push(0);
    batch.node_kinds.clear();
    batch.node_op_or_val.clear();
    batch.node_lhs_or_poly.clear();
    batch.node_rhs.clear();
    batch.poly_coeff_offsets.clear();
    batch.poly_coeff_offsets.push(0);
    batch.poly_coeff_lo.clear();
    batch.poly_coeff_hi.clear();
    batch.cauchy_bounds.clear();
    batch.tail_true_flags.clear();
    batch.grid_cells = grid_cells;
}

fn lower_single_formula_into<'a>(
    phi: &'a BoolNRA,
    batch: &mut MarshaledNraFilterBatch,
    work: &mut Vec<LowerStep<'a>>,
    roots: &mut Vec<RootEntry>,
) -> Result<(), MarshalError> {
    let start = batch.node_count();
    let mut bound = ExactRat::one();
    work.clear();
    roots.clear();
    work.push(LowerStep::Visit(phi));

    while let Some(step) = work.pop() {
        let (kind, op, lhs, rhs, pos_tail, neg_tail) = match step {
            LowerStep::Visit(BoolNRA::Guard(value)) => {
                let kind = if *value {
                    NRA_NODE_GUARD_TRUE
                } else {
                    NRA_NODE_GUARD_FALSE
                };
                (kind, 0, 0, 0, *value, *value)
            }
            LowerStep::Visit(BoolNRA::Atom { poly, op }) => {
                let poly_index = checked_index(batch.poly_count())?;
                checked_index(batch.poly_count() + 1)?;
                let next_coeffs = batch
                    .poly_coeff_lo
                    .len()
                    .checked_add(poly.coeffs.len())
                    .ok_or(CudaFallbackReason::IndexExceedsU32)?;
                checked_index(next_coeffs)?;
                for coeff in &poly.coeffs {
                    let (lo, hi) = rational_outward(coeff)?;
                    batch.poly_coeff_lo.push(lo);
                    batch.poly_coeff_hi.push(hi);
                }
                batch
                    .poly_coeff_offsets
                    .push(checked_index(batch.poly_coeff_lo.len())?);
                let candidate = poly.cauchy_bound();
                if bound.lt_rat(&candidate) {
                    bound = candidate;
                }
                let (pos_tail, neg_tail) = atom_tail_signs(poly, *op);
                (
                    NRA_NODE_ATOM,
                    cmp_opcode(*op),
                    poly_index,
                    0,
                    pos_tail,
                    neg_tail,
                )
            }
            LowerStep::Visit(BoolNRA::Neg(child)) => {
                work.push(LowerStep::Neg);
                work.push(LowerStep::Visit(child));
                continue;
            }
            LowerStep::Visit(
                node @ (BoolNRA::Conj(left, right) | BoolNRA::Disj(left, right)),
            ) => {
                let kind = if matches!(node, BoolNRA::Conj(..)) {
                    NRA_NODE_CONJ
                } else {
                    NRA_NODE_DISJ
                };
                work.push(LowerStep::Binary(kind));
                work.push(LowerStep::Visit(right));
                work.push(LowerStep::Visit(left));
                continue;
            }
            LowerStep::Neg => {
                let child = roots.pop().expect("unary operand");
                (
                    NRA_NODE_NEG,
                    0,
                    child.idx,
                    0,
                    !child.pos_tail,
                    !child.neg_tail,
                )
            }
            LowerStep::Binary(kind) => {
                let rhs = roots.pop().expect("right operand");
                let lhs = roots.pop().expect("left operand");
                let (pos_tail, neg_tail) = if kind == NRA_NODE_CONJ {
                    (lhs.pos_tail && rhs.pos_tail, lhs.neg_tail && rhs.neg_tail)
                } else {
                    (lhs.pos_tail || rhs.pos_tail, lhs.neg_tail || rhs.neg_tail)
                };
                (kind, 0, lhs.idx, rhs.idx, pos_tail, neg_tail)
            }
        };
        checked_index(batch.node_count() + 1)?;
        let local_idx = checked_index(batch.node_count() - start)?;
        roots.push(RootEntry {
            idx: local_idx,
            pos_tail,
            neg_tail,
        });
        batch.node_kinds.push(kind);
        batch.node_op_or_val.push(op);
        batch.node_lhs_or_poly.push(lhs);
        batch.node_rhs.push(rhs);
    }

    let root = roots.pop().expect("formula root");
    debug_assert!(roots.is_empty());
    batch
        .formula_node_offsets
        .push(checked_index(batch.node_count())?);
    batch.cauchy_bounds.push(rational_upper(&bound)?);
    let flags = (if root.pos_tail { NRA_TAIL_POS_TRUE } else { 0 })
        | (if root.neg_tail { NRA_TAIL_NEG_TRUE } else { 0 });
    batch.tail_true_flags.push(flags);
    Ok(())
}

fn lower_formulas_slice_into(
    formulas: &[BoolNRA],
    grid_cells: u32,
    batch: &mut MarshaledNraFilterBatch,
) -> Result<(), MarshalError> {
    reset_nra_batch_empty(batch, grid_cells);
    if checked_index(formulas.len()).is_err() {
        if !formulas.iter().all(BoolNRA::is_wf) {
            return Err(malformed_rational().into());
        }
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }
    if formulas.is_empty() {
        return Ok(());
    }

    batch.formula_node_offsets.reserve(formulas.len());
    batch
        .node_kinds
        .reserve(formulas.len().saturating_mul(4));
    batch
        .node_op_or_val
        .reserve(formulas.len().saturating_mul(4));
    batch
        .node_lhs_or_poly
        .reserve(formulas.len().saturating_mul(4));
    batch.node_rhs.reserve(formulas.len().saturating_mul(4));
    batch
        .poly_coeff_offsets
        .reserve(formulas.len().saturating_mul(2));
    batch
        .poly_coeff_lo
        .reserve(formulas.len().saturating_mul(8));
    batch
        .poly_coeff_hi
        .reserve(formulas.len().saturating_mul(8));
    batch.cauchy_bounds.reserve(formulas.len());
    batch.tail_true_flags.reserve(formulas.len());

    let mut work: Vec<LowerStep<'_>> = Vec::new();
    let mut roots: Vec<RootEntry> = Vec::new();

    for (idx, phi) in formulas.iter().enumerate() {
        if let Err(err) = lower_single_formula_into(phi, batch, &mut work, &mut roots) {
            reset_nra_batch_empty(batch, grid_cells);
            return match err {
                MarshalError::Input(e) => Err(MarshalError::Input(e)),
                MarshalError::Fallback(reason) => {
                    if !formulas[idx..].iter().all(BoolNRA::is_wf) {
                        Err(MarshalError::Input(malformed_rational()))
                    } else {
                        Err(MarshalError::Fallback(reason))
                    }
                }
            };
        }
    }

    Ok(())
}

/// Validate and marshal a batch of 1D [`BoolNRA`] formulas into an existing
/// [`MarshaledNraFilterBatch`], reusing its buffer allocations across calls.
pub fn marshal_nra_filter_batch_into(
    formulas: &[BoolNRA],
    grid_cells: u32,
    batch: &mut MarshaledNraFilterBatch,
) -> Result<(), MarshalError> {
    validate_grid_cells(grid_cells)?;
    if formulas.len() < MIN_NRA_PARALLEL {
        lower_formulas_slice_into(formulas, grid_cells, batch)?;
        debug_assert!(batch.validate().is_ok());
        return Ok(());
    }

    reset_nra_batch_empty(batch, grid_cells);
    if checked_index(formulas.len()).is_err() {
        if !formulas.par_iter().all(BoolNRA::is_wf) {
            return Err(malformed_rational().into());
        }
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }

    let target_chunks = (rayon::current_num_threads() * 2).max(4);
    let chunk_size = formulas.len().div_ceil(target_chunks).max(64);
    let chunk_results: Vec<Result<MarshaledNraFilterBatch, MarshalError>> = formulas
        .par_chunks(chunk_size)
        .map(|chunk| {
            let mut local = MarshaledNraFilterBatch {
                formula_node_offsets: Vec::new(),
                node_kinds: Vec::new(),
                node_op_or_val: Vec::new(),
                node_lhs_or_poly: Vec::new(),
                node_rhs: Vec::new(),
                poly_coeff_offsets: Vec::new(),
                poly_coeff_lo: Vec::new(),
                poly_coeff_hi: Vec::new(),
                cauchy_bounds: Vec::new(),
                tail_true_flags: Vec::new(),
                grid_cells,
            };
            lower_formulas_slice_into(chunk, grid_cells, &mut local)?;
            Ok(local)
        })
        .collect();

    // `[M-1]`: Input(MalformedRational) ALWAYS wins over any Fallback across chunks.
    for res in &chunk_results {
        if let Err(MarshalError::Input(e)) = res {
            return Err(MarshalError::Input(e.clone()));
        }
    }
    for res in &chunk_results {
        if let Err(MarshalError::Fallback(reason)) = res {
            return Err(MarshalError::Fallback(*reason));
        }
    }

    let chunks: Vec<MarshaledNraFilterBatch> = chunk_results
        .into_iter()
        .map(|r| r.expect("checked above"))
        .collect();
    let total_nodes: usize = chunks.iter().map(|c| c.node_kinds.len()).sum();
    let total_polys: usize = chunks.iter().map(MarshaledNraFilterBatch::poly_count).sum();
    let total_coeffs: usize = chunks.iter().map(|c| c.poly_coeff_lo.len()).sum();
    if u32::try_from(total_nodes).is_err()
        || u32::try_from(total_polys).is_err()
        || u32::try_from(total_coeffs).is_err()
    {
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }

    batch.formula_node_offsets.reserve(formulas.len());
    batch.node_kinds.reserve(total_nodes);
    batch.node_op_or_val.reserve(total_nodes);
    batch.node_lhs_or_poly.reserve(total_nodes);
    batch.node_rhs.reserve(total_nodes);
    batch.poly_coeff_offsets.reserve(total_polys);
    batch.poly_coeff_lo.reserve(total_coeffs);
    batch.poly_coeff_hi.reserve(total_coeffs);
    batch.cauchy_bounds.reserve(formulas.len());
    batch.tail_true_flags.reserve(formulas.len());

    for mut chunk in chunks {
        let node_base = batch.node_kinds.len() as u32;
        let poly_base = batch.poly_count() as u32;
        let coeff_base = batch.poly_coeff_lo.len() as u32;

        batch.formula_node_offsets.extend(
            chunk.formula_node_offsets[1..]
                .iter()
                .map(|&off| node_base + off),
        );
        if poly_base != 0 {
            for (&kind, lhs) in chunk
                .node_kinds
                .iter()
                .zip(chunk.node_lhs_or_poly.iter_mut())
            {
                if kind == NRA_NODE_ATOM {
                    *lhs += poly_base;
                }
            }
        }
        batch.node_kinds.extend_from_slice(&chunk.node_kinds);
        batch
            .node_op_or_val
            .extend_from_slice(&chunk.node_op_or_val);
        batch
            .node_lhs_or_poly
            .extend_from_slice(&chunk.node_lhs_or_poly);
        batch.node_rhs.extend_from_slice(&chunk.node_rhs);
        batch.poly_coeff_offsets.extend(
            chunk.poly_coeff_offsets[1..]
                .iter()
                .map(|&off| coeff_base + off),
        );
        batch.poly_coeff_lo.extend_from_slice(&chunk.poly_coeff_lo);
        batch.poly_coeff_hi.extend_from_slice(&chunk.poly_coeff_hi);
        batch.cauchy_bounds.extend_from_slice(&chunk.cauchy_bounds);
        batch
            .tail_true_flags
            .extend_from_slice(&chunk.tail_true_flags);
    }

    debug_assert!(batch.validate().is_ok());
    Ok(())
}

/// Validate and marshal a batch of 1D [`BoolNRA`] formulas into GPU-ready flat
/// outward-rounded interval CSR arrays.
pub fn marshal_nra_filter_batch(
    formulas: &[BoolNRA],
    grid_cells: u32,
) -> Result<MarshaledNraFilterBatch, MarshalError> {
    validate_grid_cells(grid_cells)?;
    let mut batch = MarshaledNraFilterBatch::from_validated_parts(
        vec![0],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        vec![0],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        grid_cells,
    );
    marshal_nra_filter_batch_into(formulas, grid_cells, &mut batch)?;
    Ok(batch)
}

/// Abstract GPU/simulator batch executor for certified 1D NRA interval filtering.
pub trait GpuNraFilterBackend {
    fn filter_backend_name(&self) -> &'static str;
    fn filter_execution_target(&self) -> ExecutionTarget;
    fn is_nra_filter_hardware_available(&self) -> bool;

    fn launch_nra_filter_batch(
        &self,
        batch: &MarshaledNraFilterBatch,
    ) -> Result<Vec<NraFilterVerdict>, CudaFallbackReason>;

    fn launch_nra_filter_batch_timed(
        &self,
        batch: &MarshaledNraFilterBatch,
    ) -> Result<(Vec<NraFilterVerdict>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        self.launch_nra_filter_batch(batch).map(|v| (v, None))
    }
}

impl GpuNraFilterBackend for CpuSimBackend {
    fn filter_backend_name(&self) -> &'static str {
        "cpu-sim-cuda-model"
    }

    fn filter_execution_target(&self) -> ExecutionTarget {
        ExecutionTarget::CpuSim
    }

    fn is_nra_filter_hardware_available(&self) -> bool {
        true
    }

    fn launch_nra_filter_batch(
        &self,
        batch: &MarshaledNraFilterBatch,
    ) -> Result<Vec<NraFilterVerdict>, CudaFallbackReason> {
        batch
            .validate()
            .map_err(|_| CudaFallbackReason::DeviceRuntimeFailure)?;
        Ok((0..batch.formula_count())
            .map(|fid| filter_formula(batch, fid))
            .collect())
    }
}

/// Exact certified filter-then-fallback batch decision driver combining
/// [`GpuNraFilterBackend`] with [`crv_core::nra_interval_filter::resolve_nra_batch_with_fallback`].
pub fn decide_nra_batch_with_filter<B: GpuNraFilterBackend>(
    backend: &B,
    formulas: &[BoolNRA],
    grid_cells: u32,
    min_batch_threshold: usize,
) -> Result<(Vec<bool>, NraFilterStats), CudaInputError> {
    validate_grid_cells(grid_cells)?;
    validate_formulas(formulas)?;
    let total_formulas = formulas.len();
    let stats = |target, definite_true_count, definite_false_count, phase_timings| NraFilterStats {
        target,
        total_formulas,
        definite_true_count,
        definite_false_count,
        unknown_fallback_count: total_formulas - definite_true_count - definite_false_count,
        grid_cells,
        phase_timings,
    };
    let fallback = |reason| {
        let out = resolve_exact(formulas)?;
        Ok((out, stats(ExecutionTarget::CpuFallback(reason), 0, 0, None)))
    };
    if !backend.is_nra_filter_hardware_available() {
        return fallback(CudaFallbackReason::HardwareUnavailable);
    }
    if formulas.is_empty() {
        return Ok((
            Vec::new(),
            stats(backend.filter_execution_target(), 0, 0, None),
        ));
    }
    if total_formulas < min_batch_threshold {
        return fallback(CudaFallbackReason::BelowGpuThreshold);
    }
    let batch = match marshal_nra_filter_batch(formulas, grid_cells) {
        Ok(batch) => batch,
        Err(MarshalError::Input(err)) => return Err(err),
        Err(MarshalError::Fallback(reason)) => return fallback(reason),
    };
    let (verdicts, timings) = match backend.launch_nra_filter_batch_timed(&batch) {
        Ok(result) => result,
        Err(reason) => return fallback(reason),
    };
    if verdicts.len() != total_formulas {
        return Err(CudaInputError::InvalidBackendOutput("NRA verdict count"));
    }

    let definite_true_count = verdicts
        .iter()
        .filter(|&&v| v == NraFilterVerdict::DefiniteTrue)
        .count();
    let definite_false_count = verdicts
        .iter()
        .filter(|&&v| v == NraFilterVerdict::DefiniteFalse)
        .count();
    let unknown_fallback_count = total_formulas - definite_true_count - definite_false_count;
    let out = if unknown_fallback_count == total_formulas {
        resolve_exact(formulas)?
    } else {
        let unknown_formulas: Vec<_> = formulas
            .iter()
            .zip(&verdicts)
            .filter(|&(_, v)| *v == NraFilterVerdict::Unknown)
            .map(|(phi, _)| phi.clone())
            .collect();
        let mut exact = resolve_exact(&unknown_formulas)?.into_iter();
        verdicts
            .into_iter()
            .map(|verdict| match verdict {
                NraFilterVerdict::DefiniteFalse => false,
                NraFilterVerdict::DefiniteTrue => true,
                NraFilterVerdict::Unknown => exact.next().expect("one exact result per unknown"),
            })
            .collect()
    };
    let target = backend.filter_execution_target();
    let phase_timings = timings.filter(|_| matches!(target, ExecutionTarget::CudaHardware));
    Ok((
        out,
        stats(
            target,
            definite_true_count,
            definite_false_count,
            phase_timings,
        ),
    ))
}

const TAIL_MASK: u8 = NRA_TAIL_POS_TRUE | NRA_TAIL_NEG_TRUE;
const MAX_RPN_STACK: usize = 64;
const MAX_BISECT_STACK: usize = 64;
const MAX_BISECT_DEPTH: u8 = 6;
const MIN_EXACT_CHUNK: usize = 32;

enum LowerStep<'a> {
    Visit(&'a BoolNRA),
    Neg,
    Binary(u8),
}

fn validate_grid_cells(grid_cells: u32) -> Result<(), CudaInputError> {
    if grid_cells == 0 {
        return Err(CudaInputError::InvalidCsrLayout(
            "NRA grid must have at least one cell",
        ));
    }
    Ok(())
}

fn malformed_rational() -> CudaInputError {
    CudaInputError::MalformedRational("NRA coefficient is not a well-formed rational")
}

fn validate_formulas(formulas: &[BoolNRA]) -> Result<(), CudaInputError> {
    if !formulas.iter().all(BoolNRA::is_wf) {
        return Err(malformed_rational());
    }
    Ok(())
}

fn checked_index(value: usize) -> Result<u32, CudaFallbackReason> {
    u32::try_from(value).map_err(|_| CudaFallbackReason::IndexExceedsU32)
}

fn cmp_opcode(op: CmpOp) -> u8 {
    match op {
        CmpOp::Eq => NRA_CMP_EQ,
        CmpOp::Ne => NRA_CMP_NE,
        CmpOp::Lt => NRA_CMP_LT,
        CmpOp::Le => NRA_CMP_LE,
        CmpOp::Gt => NRA_CMP_GT,
        CmpOp::Ge => NRA_CMP_GE,
    }
}

// Compare a nonnegative finite binary64 with num/den by cross multiplication.
fn compare_binary64(value: f64, num: &BigInt, den: &BigInt) -> Ordering {
    const FRACTION: u64 = (1 << 52) - 1;
    let bits = value.to_bits();
    let exponent = (bits >> 52) as i32;
    let (significand, shift) = if exponent == 0 {
        (bits & FRACTION, -1074)
    } else {
        ((1 << 52) | (bits & FRACTION), exponent - 1075)
    };
    let lhs = den * significand;
    if shift < 0 {
        lhs.cmp(&(num << (-shift) as usize))
    } else {
        (lhs << shift as usize).cmp(num)
    }
}

fn rational_outward(q: &ExactRat) -> Result<(f64, f64), MarshalError> {
    if !exact_rat_is_wf(q) {
        return Err(malformed_rational().into());
    }
    let (mut num, den) = match q {
        ExactRat::Small { num, den } => (BigInt::from(*num), BigInt::from(*den)),
        ExactRat::Big(q) => (q.num_bigint().clone(), q.den_bigint().clone()),
    };
    let negative = num.sign() == Sign::Minus;
    if num.sign() == Sign::NoSign {
        return Ok((0.0, 0.0));
    }
    if negative {
        num = -num;
    }

    let overflow = CudaFallbackReason::ScaledValueOverflow;
    let mut exponent = i128::from(num.bits()) - i128::from(den.bits());
    if exponent > 1024 {
        return Err(overflow.into());
    }
    let lo = if exponent < -1074 {
        0.0
    } else {
        // Bit lengths bound the true exponent to these two adjacent choices.
        let below_power = if exponent >= 0 {
            num < (&den << exponent as usize)
        } else {
            (&num << (-exponent) as usize) < den
        };
        if below_power {
            exponent -= 1;
        }
        if exponent > 1023 {
            return Err(overflow.into());
        }

        let shift = exponent.max(-1022) - 52;
        let significand = if shift < 0 {
            (&num << (-shift) as usize) / &den
        } else {
            &num / (&den << shift as usize)
        };
        let significand = significand.to_u64().ok_or(overflow)?;
        let bits = if exponent < -1022 {
            significand
        } else {
            ((exponent + 1023) as u64) << 52 | (significand - (1 << 52))
        };
        f64::from_bits(bits)
    };

    let hi = match compare_binary64(lo, &num, &den) {
        Ordering::Equal => lo,
        Ordering::Less => lo.next_up(),
        Ordering::Greater => return Err(overflow.into()),
    };
    if !hi.is_finite() || compare_binary64(hi, &num, &den) == Ordering::Less {
        return Err(overflow.into());
    }
    Ok(if negative { (-hi, -lo) } else { (lo, hi) })
}

fn rational_upper(q: &ExactRat) -> Result<f64, MarshalError> {
    rational_outward(q).map(|(_, hi)| hi)
}

#[derive(Clone, Copy)]
enum ExtInterval {
    Bounded { lo: f64, hi: f64 },
    Unknown,
}

impl ExtInterval {
    fn outward(lo: f64, hi: f64) -> Self {
        let (lo, hi) = (lo.next_down(), hi.next_up());
        if lo.is_finite() && hi.is_finite() {
            Self::Bounded { lo, hi }
        } else {
            Self::Unknown
        }
    }

    fn add(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Bounded { lo, hi }, Self::Bounded { lo: a, hi: b }) => {
                Self::outward(lo + a, hi + b)
            }
            _ => Self::Unknown,
        }
    }

    fn mul(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Bounded { lo, hi }, Self::Bounded { lo: a, hi: b }) => {
                let products = [lo * a, lo * b, hi * a, hi * b];
                if products.iter().any(|v| !v.is_finite()) {
                    return Self::Unknown;
                }
                let min = products.into_iter().fold(f64::INFINITY, f64::min);
                let max = products.into_iter().fold(f64::NEG_INFINITY, f64::max);
                Self::outward(min, max)
            }
            _ => Self::Unknown,
        }
    }
}

fn eval_poly(
    batch: &MarshaledNraFilterBatch,
    poly: usize,
    x: ExtInterval,
) -> Result<ExtInterval, ()> {
    if poly >= batch.poly_count() {
        return Err(());
    }
    let start = batch.poly_coeff_offsets[poly] as usize;
    let end = batch.poly_coeff_offsets[poly + 1] as usize;
    if start > end || end > batch.poly_coeff_lo.len() {
        return Err(());
    }
    let mut acc = None;
    for i in (start..end).rev() {
        let lo = batch.poly_coeff_lo[i];
        let hi = batch.poly_coeff_hi[i];
        if !lo.is_finite() || !hi.is_finite() || lo > hi {
            return Err(());
        }
        let c = ExtInterval::Bounded { lo, hi };
        acc = Some(acc.map_or(c, |prev: ExtInterval| c.add(x.mul(prev))));
    }
    Ok(acc.unwrap_or(ExtInterval::Bounded { lo: 0.0, hi: 0.0 }))
}

fn eval_atom(op: u8, value: ExtInterval) -> Result<IntervalBool3, ()> {
    use IntervalBool3::*;
    if op > NRA_CMP_GE {
        return Err(());
    }
    let ExtInterval::Bounded { lo, hi } = value else {
        return Ok(Unknown);
    };
    let zero = lo == 0.0 && hi == 0.0;
    let excludes_zero = hi < 0.0 || lo > 0.0;
    let (certain, impossible) = match op {
        NRA_CMP_EQ => (zero, excludes_zero),
        NRA_CMP_NE => (excludes_zero, zero),
        NRA_CMP_LT => (hi < 0.0, lo >= 0.0),
        NRA_CMP_LE => (hi <= 0.0, lo > 0.0),
        NRA_CMP_GT => (lo > 0.0, hi <= 0.0),
        NRA_CMP_GE => (lo >= 0.0, hi < 0.0),
        _ => return Err(()),
    };
    Ok(if certain {
        CertTrue
    } else if impossible {
        CertFalse
    } else {
        Unknown
    })
}

fn eval_rpn(
    batch: &MarshaledNraFilterBatch,
    start: usize,
    end: usize,
    x: ExtInterval,
) -> Result<IntervalBool3, ()> {
    use IntervalBool3::*;
    let mut stack = [(0, Unknown); MAX_RPN_STACK];
    let mut depth = 0;
    for node in start..end {
        let kind = batch.node_kinds[node];
        let lhs = batch.node_lhs_or_poly[node];
        let rhs = batch.node_rhs[node];
        let value = match kind {
            NRA_NODE_GUARD_FALSE => CertFalse,
            NRA_NODE_GUARD_TRUE => CertTrue,
            NRA_NODE_ATOM => eval_atom(
                batch.node_op_or_val[node],
                eval_poly(batch, lhs as usize, x)?,
            )?,
            NRA_NODE_NEG if depth >= 1 && stack[depth - 1].0 == lhs => {
                depth -= 1;
                not3(stack[depth].1)
            }
            NRA_NODE_CONJ | NRA_NODE_DISJ
                if depth >= 2 && stack[depth - 2].0 == lhs && stack[depth - 1].0 == rhs =>
            {
                depth -= 2;
                let left = stack[depth].1;
                let right = stack[depth + 1].1;
                if kind == NRA_NODE_CONJ {
                    and3(left, right)
                } else {
                    or3(left, right)
                }
            }
            _ => return Err(()),
        };
        let entry = stack.get_mut(depth).ok_or(())?;
        *entry = ((node - start) as u32, value);
        depth += 1;
    }
    if depth != 1 {
        return Err(());
    }
    Ok(stack[0].1)
}

fn filter_formula(batch: &MarshaledNraFilterBatch, fid: usize) -> NraFilterVerdict {
    use NraFilterVerdict::*;
    let start = batch.formula_node_offsets[fid] as usize;
    let end = batch.formula_node_offsets[fid + 1] as usize;
    if start >= end || end > batch.node_count() {
        return Unknown;
    }
    if batch.tail_true_flags[fid] & TAIL_MASK != 0 {
        return DefiniteTrue;
    }
    let b = batch.cauchy_bounds[fid];
    if !b.is_finite() || b < 1.0 || batch.grid_cells == 0 {
        return Unknown;
    }

    let mut all_false = true;
    let mut cur_lo = -b;
    let mut work = [(0.0, 0.0, 0); MAX_BISECT_STACK];
    for k in 0..batch.grid_cells {
        let cur_hi = if k + 1 == batch.grid_cells {
            b
        } else {
            (((2.0 * f64::from(k + 1) / f64::from(batch.grid_cells)) - 1.0) * b).clamp(cur_lo, b)
        };
        work[0] = (cur_lo, cur_hi, 0);
        let mut len = 1;
        while len > 0 {
            len -= 1;
            let (lo, hi, depth) = work[len];
            match eval_rpn(batch, start, end, ExtInterval::Bounded { lo, hi }) {
                Ok(IntervalBool3::CertTrue) => return DefiniteTrue,
                Ok(IntervalBool3::CertFalse) => {}
                Ok(IntervalBool3::Unknown) => {
                    let mid = lo * 0.5 + hi * 0.5;
                    if depth < MAX_BISECT_DEPTH && lo < mid && mid < hi {
                        if len + 2 > MAX_BISECT_STACK {
                            return Unknown;
                        }
                        work[len] = (mid, hi, depth + 1);
                        work[len + 1] = (lo, mid, depth + 1);
                        len += 2;
                    } else {
                        all_false = false;
                    }
                }
                Err(()) => return Unknown,
            }
        }
        cur_lo = cur_hi;
    }
    if all_false { DefiniteFalse } else { Unknown }
}

fn resolve_exact(formulas: &[BoolNRA]) -> Result<Vec<bool>, CudaInputError> {
    if formulas.is_empty() {
        return Ok(Vec::new());
    }
    let verdicts = vec![NraFilterVerdict::Unknown; formulas.len()];
    let workers = thread::available_parallelism().map_or(1, usize::from);
    let chunk_size = formulas.len().div_ceil(workers).max(MIN_EXACT_CHUNK);
    let resolve = |phis: &[BoolNRA], verdicts: &[NraFilterVerdict]| {
        resolve_nra_batch_with_fallback(phis, verdicts)
            .map_err(|_| CudaInputError::MalformedInterval)
    };
    if formulas.len() <= chunk_size {
        return resolve(formulas, &verdicts);
    }
    thread::scope(|scope| {
        let handles: Vec<_> = formulas
            .chunks(chunk_size)
            .zip(verdicts.chunks(chunk_size))
            .map(|(phis, verdicts)| scope.spawn(move || resolve(phis, verdicts)))
            .collect();
        let mut out = Vec::with_capacity(formulas.len());
        for handle in handles {
            out.extend(handle.join().expect("NRA exact fallback worker")?);
        }
        Ok(out)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use NraFilterVerdict::*;
    use crv_core::nra_rqc::{UniPolyRat, nra_decide_1};
    use num_rational::BigRational;

    fn atom(coeffs: &[i64], op: CmpOp) -> BoolNRA {
        BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(coeffs.iter().map(|&c| ExactRat::from_i64(c)).collect()),
            op,
        }
    }

    fn from_fraction(num: BigInt, den: BigInt) -> ExactRat {
        ExactRat::from_big_rational(BigRational::new(num, den))
    }

    #[test]
    fn rational_rounding_encloses_exact_normal_subnormal_and_large_operands() {
        let one = BigInt::from(1);
        let big = &one << 1500usize;
        let tiny = from_fraction(one.clone(), &one << 1075usize);
        let min_subnormal = from_fraction(one.clone(), &one << 1074usize);
        let max_finite = ExactRat::from_big_rational(BigRational::from_float(f64::MAX).unwrap());
        for q in [
            ExactRat::zero(),
            ExactRat::new(1, 3),
            ExactRat::new(-1, 10),
            from_fraction(&big + &one, big.clone()),
            from_fraction(&big - &one, big),
            tiny.clone(),
            tiny.neg(),
            min_subnormal,
            max_finite.clone(),
            max_finite.neg(),
        ] {
            let (lo, hi) = rational_outward(&q).unwrap();
            let exact = q.to_big_rational();
            let lower = BigRational::from_float(lo).unwrap();
            let upper = BigRational::from_float(hi).unwrap();
            assert!(lower <= exact && exact <= upper);
            if lo != hi {
                assert_eq!(lo.next_up(), hi);
                assert!(lower < exact && exact < upper);
            }
            assert_eq!(rational_upper(&q).unwrap(), hi);
        }
        assert_eq!(rational_outward(&tiny), Ok((0.0, f64::from_bits(1))));
        assert_eq!(
            rational_outward(&tiny.neg()),
            Ok((-f64::from_bits(1), -0.0))
        );
        assert_eq!(
            rational_outward(&max_finite.add(&ExactRat::one())),
            Err(MarshalError::Fallback(
                CudaFallbackReason::ScaledValueOverflow
            )),
        );
        let invalid = ExactRat::Small { num: 0, den: 0 };
        assert_eq!(
            rational_outward(&invalid),
            Err(MarshalError::Input(malformed_rational()))
        );
    }

    #[test]
    fn layout_validation_checks_rpn_links_lengths_offsets_and_numeric_data() {
        let phi = BoolNRA::Conj(
            Box::new(atom(&[0, 1], CmpOp::Ge)),
            Box::new(BoolNRA::Neg(Box::new(atom(&[], CmpOp::Ne)))),
        );
        let batch = marshal_nra_filter_batch(&[phi], 3).unwrap();
        assert_eq!(batch.formula_node_offsets(), [0, 4]);
        assert_eq!(batch.poly_coeff_offsets(), [0, 2, 2]);
        assert_eq!(
            batch.node_kinds(),
            [NRA_NODE_ATOM, NRA_NODE_ATOM, NRA_NODE_NEG, NRA_NODE_CONJ]
        );
        assert_eq!(batch.node_lhs_or_poly(), [0, 1, 1, 0]);
        assert_eq!(batch.node_rhs(), [0, 0, 0, 2]);
        assert_eq!(batch.tail_true_flags(), [NRA_TAIL_POS_TRUE]);
        assert_eq!(batch.cauchy_bounds(), [2.0]);

        let mutations: [fn(&mut MarshaledNraFilterBatch); 11] = [
            |b| b.formula_node_offsets[0] = 1,
            |b| b.formula_node_offsets[1] = 0,
            |b| b.poly_coeff_offsets[1] = 3,
            |b| b.node_rhs.clear(),
            |b| b.node_rhs[3] = 1,
            |b| b.node_lhs_or_poly[2] = 0,
            |b| b.node_lhs_or_poly[0] = 2,
            |b| b.node_op_or_val[0] = NRA_CMP_GE + 1,
            |b| b.tail_true_flags[0] = 4,
            |b| b.poly_coeff_hi[0] = f64::NAN,
            |b| b.cauchy_bounds[0] = 0.5,
        ];
        for mutate in mutations {
            let mut bad = batch.clone();
            mutate(&mut bad);
            assert!(bad.validate().is_err());
        }
    }

    #[test]
    fn simulator_uses_bisection_and_exact_fallback_in_formula_order() {
        let phis = [
            atom(&[0, 1], CmpOp::Gt),
            atom(&[1, 0, 1], CmpOp::Lt),
            atom(&[0, 1], CmpOp::Eq),
            atom(&[-1, 0, 1], CmpOp::Lt),
            BoolNRA::Guard(false),
        ];
        let backend = CpuSimBackend::default();
        let batch = marshal_nra_filter_batch(&phis, 1).unwrap();
        assert_eq!(
            backend.launch_nra_filter_batch(&batch).unwrap(),
            [
                DefiniteTrue,
                DefiniteFalse,
                Unknown,
                DefiniteTrue,
                DefiniteFalse
            ],
        );
        let (out, stats) = decide_nra_batch_with_filter(&backend, &phis, 1, 1).unwrap();
        assert_eq!(
            out,
            phis.iter()
                .map(|p| nra_decide_1(p).unwrap())
                .collect::<Vec<_>>()
        );
        assert_eq!(
            stats,
            NraFilterStats {
                target: ExecutionTarget::CpuSim,
                total_formulas: 5,
                definite_true_count: 2,
                definite_false_count: 2,
                unknown_fallback_count: 1,
                grid_cells: 1,
                phase_timings: None,
            }
        );
    }

    #[test]
    fn rpn_errors_are_fatal_even_under_negation_and_kleene_shortcuts() {
        let mut deep = BoolNRA::Guard(true);
        for _ in 0..MAX_RPN_STACK {
            deep = BoolNRA::Conj(Box::new(BoolNRA::Guard(true)), Box::new(deep));
        }
        let phi = BoolNRA::Neg(Box::new(deep));
        let backend = CpuSimBackend::default();
        let batch = marshal_nra_filter_batch(&[phi], 1).unwrap();
        assert_eq!(backend.launch_nra_filter_batch(&batch), Ok(vec![Unknown]));

        let phi = BoolNRA::Conj(
            Box::new(BoolNRA::Guard(false)),
            Box::new(BoolNRA::Neg(Box::new(atom(&[0, 1], CmpOp::Eq)))),
        );
        let mut bad = marshal_nra_filter_batch(&[phi], 1).unwrap();
        bad.poly_coeff_lo[0] = f64::INFINITY;
        assert_eq!(filter_formula(&bad, 0), Unknown);
        bad.poly_coeff_lo[0] = 0.0;
        bad.node_op_or_val[1] = u8::MAX;
        assert_eq!(filter_formula(&bad, 0), Unknown);
    }

    #[test]
    fn arithmetic_overflow_yields_an_unknown_atom() {
        let mut batch = marshal_nra_filter_batch(&[atom(&[1, 1], CmpOp::Lt)], 1).unwrap();
        batch.tail_true_flags[0] = 0;
        batch.cauchy_bounds[0] = f64::MAX;
        batch.poly_coeff_lo[1] = f64::MAX;
        batch.poly_coeff_hi[1] = f64::MAX;
        let x = ExtInterval::Bounded {
            lo: f64::MAX / 2.0,
            hi: f64::MAX,
        };
        assert!(matches!(eval_poly(&batch, 0, x), Ok(ExtInterval::Unknown)));
        assert_eq!(eval_rpn(&batch, 0, 1, x), Ok(IntervalBool3::Unknown));
    }

    #[test]
    fn iterative_marshaling_and_simulation_handle_deep_negation() {
        let mut phi = BoolNRA::Guard(false);
        for _ in 0..32_768 {
            phi = BoolNRA::Neg(Box::new(phi));
        }
        let batch = marshal_nra_filter_batch(&[phi], 1).unwrap();
        assert_eq!(batch.node_count(), 32_769);
        assert_eq!(
            CpuSimBackend::default().launch_nra_filter_batch(&batch),
            Ok(vec![DefiniteFalse])
        );
    }

    struct TestBackend {
        target: ExecutionTarget,
        available: bool,
        response: Result<Vec<NraFilterVerdict>, CudaFallbackReason>,
    }

    impl GpuNraFilterBackend for TestBackend {
        fn filter_backend_name(&self) -> &'static str {
            "test"
        }
        fn filter_execution_target(&self) -> ExecutionTarget {
            self.target
        }
        fn is_nra_filter_hardware_available(&self) -> bool {
            self.available
        }
        fn launch_nra_filter_batch(
            &self,
            _: &MarshaledNraFilterBatch,
        ) -> Result<Vec<NraFilterVerdict>, CudaFallbackReason> {
            self.response.clone()
        }
        fn launch_nra_filter_batch_timed(
            &self,
            batch: &MarshaledNraFilterBatch,
        ) -> Result<(Vec<NraFilterVerdict>, Option<CudaPhaseTimings>), CudaFallbackReason> {
            self.launch_nra_filter_batch(batch).map(|out| {
                (
                    out,
                    Some(CudaPhaseTimings {
                        h2d_ms: 1.0,
                        kernel_ms: 2.0,
                        d2h_ms: 3.0,
                    }),
                )
            })
        }
    }

    #[test]
    fn dispatcher_checks_inputs_and_fallback_order() {
        use CudaFallbackReason::*;
        let mut backend = TestBackend {
            target: ExecutionTarget::CudaHardware,
            available: false,
            response: Err(DeviceRuntimeFailure),
        };
        let empty =
            |backend: &TestBackend| decide_nra_batch_with_filter(backend, &[], 1, 10).unwrap().1;
        assert_eq!(
            empty(&backend).target,
            ExecutionTarget::CpuFallback(HardwareUnavailable)
        );
        assert!(matches!(
            decide_nra_batch_with_filter(&backend, &[], 0, 0),
            Err(CudaInputError::InvalidCsrLayout(_))
        ));
        let invalid = BoolNRA::Atom {
            poly: UniPolyRat::constant(ExactRat::Small { num: 0, den: 0 }),
            op: CmpOp::Eq,
        };
        assert_eq!(
            decide_nra_batch_with_filter(&backend, &[invalid], 1, 0),
            Err(malformed_rational())
        );
        backend.available = true;
        assert_eq!(empty(&backend).target, ExecutionTarget::CudaHardware);
        let too_large = BoolNRA::Atom {
            poly: UniPolyRat::constant(from_fraction(
                BigInt::from(1) << 1024usize,
                BigInt::from(1),
            )),
            op: CmpOp::Gt,
        };
        for (threshold, reason) in [(2, BelowGpuThreshold), (0, ScaledValueOverflow)] {
            let (out, stats) = decide_nra_batch_with_filter(
                &backend,
                std::slice::from_ref(&too_large),
                1,
                threshold,
            )
            .unwrap();
            assert_eq!(out, [true]);
            assert_eq!(stats.target, ExecutionTarget::CpuFallback(reason));
            assert_eq!(stats.unknown_fallback_count, 1);
            assert_eq!(stats.phase_timings, None);
        }
        let (_, stats) =
            decide_nra_batch_with_filter(&backend, &[BoolNRA::Guard(false)], 1, 0).unwrap();
        assert_eq!(
            stats.target,
            ExecutionTarget::CpuFallback(DeviceRuntimeFailure)
        );
        backend.response = Ok(vec![]);
        assert!(matches!(
            decide_nra_batch_with_filter(&backend, &[BoolNRA::Guard(false)], 1, 0),
            Err(CudaInputError::InvalidBackendOutput(_)),
        ));
    }

    #[test]
    fn large_unknown_subset_is_resolved_and_only_hardware_keeps_timings() {
        let phis: Vec<_> = (0..256).map(|i| BoolNRA::Guard(i % 3 == 0)).collect();
        let mut verdicts = vec![Unknown; phis.len()];
        verdicts[0] = DefiniteTrue;
        verdicts[1] = DefiniteFalse;
        let mut backend = TestBackend {
            target: ExecutionTarget::CudaHardware,
            available: true,
            response: Ok(verdicts),
        };
        let (out, gpu) = decide_nra_batch_with_filter(&backend, &phis, 1, 0).unwrap();
        backend.target = ExecutionTarget::CpuSim;
        let (sim_out, sim) = decide_nra_batch_with_filter(&backend, &phis, 1, 0).unwrap();
        assert_eq!(out, (0..phis.len()).map(|i| i % 3 == 0).collect::<Vec<_>>());
        assert_eq!(sim_out, out);
        assert_eq!(
            (
                gpu.definite_true_count,
                gpu.definite_false_count,
                gpu.unknown_fallback_count
            ),
            (1, 1, 254)
        );
        assert_eq!(gpu.phase_timings.unwrap().kernel_ms, 2.0);
        assert_eq!(sim.phase_timings, None);
    }

    fn build_diverse_nra_formulas(count: usize) -> Vec<BoolNRA> {
        (0..count)
            .map(|i| match i % 5 {
                0 => BoolNRA::Guard(i % 2 == 0),
                1 => atom(&[(i as i64 % 11) - 5, 1, (i as i64 % 3) + 1], CmpOp::Gt),
                2 => BoolNRA::Neg(Box::new(atom(&[-(i as i64 % 7) - 1, 0, 1], CmpOp::Lt))),
                3 => BoolNRA::Conj(
                    Box::new(atom(&[0, 1], CmpOp::Ge)),
                    Box::new(BoolNRA::Neg(Box::new(atom(&[1, 0, 1], CmpOp::Lt)))),
                ),
                _ => BoolNRA::Disj(
                    Box::new(BoolNRA::Neg(Box::new(atom(&[-1, 0, 1], CmpOp::Eq)))),
                    Box::new(BoolNRA::Conj(
                        Box::new(atom(&[2, -3, 1], CmpOp::Le)),
                        Box::new(BoolNRA::Guard(true)),
                    )),
                ),
            })
            .collect()
    }

    #[test]
    fn rayon_nra_chunk_rebasing_matches_sequential_lowering_and_sim() {
        let phis = build_diverse_nra_formulas(2_048);
        let par_batch = marshal_nra_filter_batch(&phis, 8).unwrap();
        par_batch.validate().unwrap();

        let mut seq_batch = MarshaledNraFilterBatch::from_validated_parts(
            vec![0],
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![0],
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            8,
        );
        lower_formulas_slice_into(&phis, 8, &mut seq_batch).unwrap();
        assert_eq!(par_batch, seq_batch);

        // Verify NEG/CONJ/DISJ local RPN offsets remain formula-relative while ATOM poly ids rebase.
        for fid in [1023usize, 1024, 1500, 2047] {
            let single = marshal_nra_filter_batch(std::slice::from_ref(&phis[fid]), 8).unwrap();
            let s = par_batch.formula_node_offsets()[fid] as usize;
            let e = par_batch.formula_node_offsets()[fid + 1] as usize;
            assert_eq!(&par_batch.node_kinds()[s..e], single.node_kinds());
            assert_eq!(&par_batch.node_op_or_val()[s..e], single.node_op_or_val());
            assert_eq!(&par_batch.node_rhs()[s..e], single.node_rhs());
            for (local_i, &kind) in single.node_kinds().iter().enumerate() {
                if kind != NRA_NODE_ATOM {
                    assert_eq!(
                        par_batch.node_lhs_or_poly()[s + local_i],
                        single.node_lhs_or_poly()[local_i]
                    );
                }
            }
            assert_eq!(par_batch.tail_true_flags()[fid], single.tail_true_flags()[0]);
            assert_eq!(par_batch.cauchy_bounds()[fid], single.cauchy_bounds()[0]);
        }

        let sim = CpuSimBackend::default();
        let (out, stats) = decide_nra_batch_with_filter(&sim, &phis, 8, 1).unwrap();
        assert_eq!(stats.target, ExecutionTarget::CpuSim);
        for i in (0..phis.len()).step_by(37) {
            assert_eq!(out[i], nra_decide_1(&phis[i]).unwrap());
        }
    }

    #[test]
    fn marshal_nra_filter_batch_into_reuses_buffers_and_preserves_valid_batch_on_grid_error() {
        let big_phis = build_diverse_nra_formulas(1_600);
        let mut batch = marshal_nra_filter_batch(&big_phis, 8).unwrap();
        let cap_nodes = batch.node_kinds.capacity();
        let cap_coeffs = batch.poly_coeff_lo.capacity();
        let cap_bounds = batch.cauchy_bounds.capacity();

        let small_phis = build_diverse_nra_formulas(15);
        marshal_nra_filter_batch_into(&small_phis, 4, &mut batch).unwrap();
        assert_eq!(batch, marshal_nra_filter_batch(&small_phis, 4).unwrap());
        assert!(batch.node_kinds.capacity() >= cap_nodes);
        assert!(batch.poly_coeff_lo.capacity() >= cap_coeffs);
        assert!(batch.cauchy_bounds.capacity() >= cap_bounds);

        let snapshot = batch.clone();
        assert!(matches!(
            marshal_nra_filter_batch_into(&small_phis, 0, &mut batch),
            Err(MarshalError::Input(CudaInputError::InvalidCsrLayout(_)))
        ));
        assert_eq!(batch, snapshot);
    }

    #[test]
    fn m1_precedence_across_parallel_nra_chunks_prefers_malformed_over_overflow() {
        let overflow_atom = BoolNRA::Atom {
            poly: UniPolyRat::constant(from_fraction(BigInt::from(1) << 1100usize, BigInt::from(1))),
            op: CmpOp::Gt,
        };
        let malformed_atom = BoolNRA::Atom {
            poly: UniPolyRat::constant(ExactRat::Small { num: 1, den: 0 }),
            op: CmpOp::Eq,
        };

        // Parallel path (>= 1024): overflow at idx 0, malformed rational at idx 1500.
        let mut phis = build_diverse_nra_formulas(2_048);
        phis[0] = overflow_atom.clone();
        phis[1500] = malformed_atom.clone();
        assert!(matches!(
            marshal_nra_filter_batch(&phis, 8),
            Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
        ));
        assert!(matches!(
            decide_nra_batch_with_filter(&CpuSimBackend::default(), &phis, 8, 1),
            Err(CudaInputError::MalformedRational(_))
        ));

        // Same batch with idx 1500 repaired must yield ScaledValueOverflow fallback.
        phis[1500] = BoolNRA::Guard(true);
        assert_eq!(
            marshal_nra_filter_batch(&phis, 8),
            Err(MarshalError::Fallback(
                CudaFallbackReason::ScaledValueOverflow
            ))
        );

        // Sequential path (< 1024): overflow at idx 0 + malformed at idx 50, and single-formula Conj.
        let mut small = build_diverse_nra_formulas(64);
        small[0] = overflow_atom.clone();
        small[50] = BoolNRA::Atom {
            poly: UniPolyRat::constant(ExactRat::Small { num: 3, den: -5 }),
            op: CmpOp::Lt,
        };
        assert!(matches!(
            marshal_nra_filter_batch(&small, 8),
            Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
        ));

        let mixed_single = BoolNRA::Conj(Box::new(overflow_atom), Box::new(malformed_atom));
        assert!(matches!(
            marshal_nra_filter_batch(&[mixed_single], 8),
            Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
        ));
    }
}
