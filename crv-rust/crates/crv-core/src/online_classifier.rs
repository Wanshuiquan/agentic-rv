//! Compile-time static fragment classifier (`OnlineFragmentClassifier`) routing
//! Extended MFOLTL-LRA (`CoreFormula`) and Presburger LIA (`IntFormula`) policies
//! to specialized online incremental engines or `GeneralFallback`, matching
//! `algorithm/08-incremental-online-extensions.md` §4.2.

use std::cmp::Ordering;
use std::fmt;

use crate::compiler::{ConstAffineAtom, ConstAffineExpr};
use crate::formula::{ArithAtom, CoreFormula, Poly, VarId, var_req_at_depth};
use crate::int_num::ExactInt;
use crate::interval::{Interval, RightBound};
use crate::lia_compiler::{
    ConstIntAffineExpr, ConstIntAtom, IntArithAtom, IntFormula, IntPoly, IntSnapshot,
};
use crate::lia_rqc::{LiaSplitBound, lia_sign_split_bound};
use crate::num::ExactRat;
use crate::rqc::{CmpOp, LowerBound, SignSplitBound, UpperBound, sign_split_bound};
use crate::trace::Snapshot;

/// Static online incremental fragment classification for `CoreFormula` (`algorithm/08` §4.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OnlineLraClass {
    PropSinceZeroIn,
    PropSinceGeneral,
    LraHellyWindow,
    OneSidedSharedSince,
    TwoSidedSharedSince,
    GeneralFallback,
}

/// Static online incremental fragment classification for `IntFormula` (`algorithm/08` §4.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OnlineLiaClass {
    PropSinceZeroIn,
    PropSinceGeneral,
    LiaHellyWindow,
    GeneralFallback,
}

// ============================================================================
// Shared Structural Predicates & Unified HellyDomain Trait
// ============================================================================

#[derive(Default)]
struct AstFeatures {
    has_tp: bool,
    has_rel: bool,
    has_ex_adom: bool,
    has_ex_target: bool,
    has_temporal: bool,
    all_affine: bool,
}

enum FormulaView<'a, F, A> {
    Atom(&'a A),
    Rel { rel: &'a str, args: &'a [VarId] },
    Tp(VarId),
    Neg(&'a F),
    Conj(&'a F, &'a F),
    Disj(&'a F, &'a F),
    ExAdom(&'a F),
    ExTarget(&'a F),
    Prev(&'a Interval, &'a F),
    Once(&'a Interval, &'a F),
    Since(&'a Interval, &'a F, &'a F),
    FutureUnary(&'a F),
    FutureBinary(&'a F, &'a F),
}

enum AffineView<'a, E, V> {
    Const(&'a V),
    Var(VarId),
    Add(&'a E, &'a E),
    Sub(&'a E, &'a E),
    Smul(&'a V, &'a E),
}

enum TargetFreeAtomEval {
    NonAffine,
    ShortEnv,
    Bool(bool),
}

trait HellyEvalAcc {
    fn guard_ok(&self) -> bool;
    fn and_guard_ok(&mut self, ok: bool);
    fn multi_excl(&self) -> bool;
    fn set_multi_excl(&mut self);
}

trait HellyDomain: Sized {
    type Formula: Clone + 'static;
    type Atom: 'static;
    type Snap;
    type Val: Clone + 'static;
    type AffineExpr: 'static;
    type Acc: HellyEvalAcc;
    type MonitorSpec;
    type ExtractState: Default;

    fn view(f: &Self::Formula) -> FormulaView<'_, Self::Formula, Self::Atom>;
    fn atom_is_affine(a: &Self::Atom) -> bool;
    fn atom_mentions_var(a: &Self::Atom, target: VarId) -> bool;
    fn atom_mentions_any_below(a: &Self::Atom, bound: VarId) -> bool;
    fn classify_atom_target(
        a: &Self::Atom,
        target: VarId,
        negated: bool,
        allow_ne: bool,
    ) -> Option<BoundDir>;

    fn affine_view(e: &Self::AffineExpr) -> AffineView<'_, Self::AffineExpr, Self::Val>;
    fn val_zero() -> Self::Val;
    fn val_one() -> Self::Val;
    fn val_add(a: &Self::Val, b: &Self::Val) -> Self::Val;
    fn val_mul(a: &Self::Val, b: &Self::Val) -> Self::Val;
    fn val_neg(a: &Self::Val) -> Self::Val;
    fn val_eq(a: &Self::Val, b: &Self::Val) -> bool;

    fn snap_holds(snap: &Self::Snap, rel: &str, tuple: &[Self::Val]) -> bool;
    fn snap_tuples_for<'a>(snap: &'a Self::Snap, rel: &str) -> &'a [Vec<Self::Val>];

    fn try_absorb_static_factor(
        factor: &Self::Formula,
        state: &mut Self::ExtractState,
    ) -> Option<bool>;
    fn build_monitor_spec(
        window: ExactRat,
        state: Self::ExtractState,
        static_factors: Vec<Self::Formula>,
        once_bodies: Vec<Self::Formula>,
    ) -> Option<Self::MonitorSpec>;

    fn eval_target_free_atom(
        a: &Self::Atom,
        stack: &[Option<Self::Val>],
        env: &[Self::Val],
    ) -> TargetFreeAtomEval;

    fn eval_helly_atom(
        a: &Self::Atom,
        negated: bool,
        stack: &[Option<Self::Val>],
        env: &[Self::Val],
        acc: &mut Self::Acc,
    ) -> Option<()>;
}

enum LraDomain {}
enum LiaDomain {}

fn poly_mentions_any(p: &Poly, pred: impl Fn(VarId) -> bool) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            Poly::Const(_) => {}
            Poly::Var(v) => {
                if pred(*v) {
                    return true;
                }
            }
            Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    false
}

fn int_poly_mentions_any(p: &IntPoly, pred: impl Fn(VarId) -> bool) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            IntPoly::Const(_) => {}
            IntPoly::Var(v) => {
                if pred(*v) {
                    return true;
                }
            }
            IntPoly::Add(a, b) | IntPoly::Sub(a, b) | IntPoly::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    false
}

fn int_atom_mentions_any(a: &IntArithAtom, pred: impl Fn(VarId) -> bool) -> bool {
    match a {
        IntArithAtom::Cmp { lhs, rhs, .. } => {
            int_poly_mentions_any(lhs, &pred) || int_poly_mentions_any(rhs, pred)
        }
        IntArithAtom::Congr { expr, .. } => int_poly_mentions_any(expr, pred),
    }
}

fn scan_features<D: HellyDomain>(f: &D::Formula) -> AstFeatures {
    let mut feat = AstFeatures {
        all_affine: true,
        ..AstFeatures::default()
    };
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match D::view(node) {
            FormulaView::Atom(a) => {
                if !D::atom_is_affine(a) {
                    feat.all_affine = false;
                }
            }
            FormulaView::Rel { .. } => feat.has_rel = true,
            FormulaView::Tp(_) => feat.has_tp = true,
            FormulaView::Neg(p) => stack.push(p),
            FormulaView::Conj(p, q) | FormulaView::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            FormulaView::ExAdom(p) => {
                feat.has_ex_adom = true;
                stack.push(p);
            }
            FormulaView::ExTarget(p) => {
                feat.has_ex_target = true;
                stack.push(p);
            }
            FormulaView::Prev(_, p) | FormulaView::Once(_, p) | FormulaView::FutureUnary(p) => {
                feat.has_temporal = true;
                stack.push(p);
            }
            FormulaView::Since(_, p, q) | FormulaView::FutureBinary(p, q) => {
                feat.has_temporal = true;
                stack.push(q);
                stack.push(p);
            }
        }
        if feat.has_tp
            && feat.has_rel
            && feat.has_ex_adom
            && feat.has_ex_target
            && feat.has_temporal
            && !feat.all_affine
        {
            break;
        }
    }
    feat
}

fn mentions_var<D: HellyDomain>(f: &D::Formula, target: VarId) -> bool {
    let mut stack = vec![(f, target)];
    while let Some((node, cur_target)) = stack.pop() {
        match D::view(node) {
            FormulaView::Atom(a) => {
                if D::atom_mentions_var(a, cur_target) {
                    return true;
                }
            }
            FormulaView::Rel { args, .. } => {
                if args.contains(&cur_target) {
                    return true;
                }
            }
            FormulaView::Tp(v) => {
                if v == cur_target {
                    return true;
                }
            }
            FormulaView::Neg(p)
            | FormulaView::Prev(_, p)
            | FormulaView::Once(_, p)
            | FormulaView::FutureUnary(p) => stack.push((p, cur_target)),
            FormulaView::Conj(p, q)
            | FormulaView::Disj(p, q)
            | FormulaView::Since(_, p, q)
            | FormulaView::FutureBinary(p, q) => {
                stack.push((q, cur_target));
                stack.push((p, cur_target));
            }
            FormulaView::ExAdom(p) | FormulaView::ExTarget(p) => {
                if let Some(next_target) = cur_target.checked_add(1) {
                    stack.push((p, next_target));
                }
            }
        }
    }
    false
}

/// Check that no outer `ExAdom`/`ExR`/`ExZ` bound variable is referenced across a temporal operator.
fn check_prop_past<D: HellyDomain>(
    f: &D::Formula,
    bound_depth: usize,
    all_zero_in: &mut bool,
) -> bool {
    let mut stack = vec![(f, bound_depth)];
    while let Some((node, depth)) = stack.pop() {
        match D::view(node) {
            FormulaView::Atom(a) => {
                if !D::atom_is_affine(a) || D::atom_mentions_any_below(a, depth) {
                    return false;
                }
            }
            FormulaView::Rel { args, .. } => {
                if !args.iter().all(|&v| v >= depth) {
                    return false;
                }
            }
            FormulaView::Tp(v) => {
                if v < depth {
                    return false;
                }
            }
            FormulaView::Neg(p) => stack.push((p, depth)),
            FormulaView::Conj(p, q) | FormulaView::Disj(p, q) => {
                stack.push((q, depth));
                stack.push((p, depth));
            }
            FormulaView::ExAdom(p) => {
                let feat = scan_features::<D>(p);
                if feat.has_temporal || !feat.all_affine {
                    return false;
                }
            }
            FormulaView::ExTarget(_) => return false,
            FormulaView::Prev(iv, p) | FormulaView::Once(iv, p) => {
                if depth > 0 {
                    return false;
                }
                if !iv.contains(&ExactRat::zero()) {
                    *all_zero_in = false;
                }
                stack.push((p, 0));
            }
            FormulaView::Since(iv, p, q) => {
                if depth > 0 {
                    return false;
                }
                if !iv.contains(&ExactRat::zero()) {
                    *all_zero_in = false;
                }
                stack.push((q, 0));
                stack.push((p, 0));
            }
            FormulaView::FutureUnary(_) | FormulaView::FutureBinary(_, _) => return false,
        }
    }
    true
}

fn is_closed_zero_window(iv: &Interval) -> bool {
    iv.left.is_zero()
        && !iv.left_open
        && !iv.right_open
        && matches!(iv.right, RightBound::Finite(_))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BoundDir {
    None,
    LowerOnly,
    UpperOnly,
    Mixed,
}

impl BoundDir {
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (BoundDir::None, x) | (x, BoundDir::None) => x,
            (BoundDir::LowerOnly, BoundDir::LowerOnly) => BoundDir::LowerOnly,
            (BoundDir::UpperOnly, BoundDir::UpperOnly) => BoundDir::UpperOnly,
            _ => BoundDir::Mixed,
        }
    }
}

fn neg_cmp_op(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::Ne,
        CmpOp::Ne => CmpOp::Eq,
        CmpOp::Lt => CmpOp::Ge,
        CmpOp::Le => CmpOp::Gt,
        CmpOp::Gt => CmpOp::Le,
        CmpOp::Ge => CmpOp::Lt,
    }
}

/// Check if an arithmetic atom is linear in `target` (constant coeff or linear parametric in other
/// vars) and extract its convex bound direction if `allow_ne` permits `Ne`.
fn classify_lra_atom_target(
    a: &ArithAtom,
    target: VarId,
    negated: bool,
    allow_ne: bool,
) -> Option<BoundDir> {
    let eff_op = if negated { neg_cmp_op(a.op) } else { a.op };
    if eff_op == CmpOp::Ne && !allow_ne {
        return None;
    }
    if !poly_mentions_any(&a.lhs, |v| v == target) && !poly_mentions_any(&a.rhs, |v| v == target) {
        return ConstAffineAtom::from_arith_atom(a).map(|_| BoundDir::None);
    }
    let ca = ConstAffineAtom::from_arith_atom(a)?;
    // Compute constant coefficient of `target` by evaluating the `target`-linear term.
    let coeff = extract_var_const_coeff(&ca.lhs, target)
        .sub(&extract_var_const_coeff(&ca.rhs, target));
    if coeff.is_zero() {
        return Some(BoundDir::None);
    }
    let norm_op = if coeff.is_positive() {
        eff_op
    } else {
        eff_op.rev()
    };
    Some(match norm_op {
        CmpOp::Gt | CmpOp::Ge => BoundDir::LowerOnly,
        CmpOp::Lt | CmpOp::Le => BoundDir::UpperOnly,
        CmpOp::Eq | CmpOp::Ne => BoundDir::Mixed,
    })
}

fn extract_var_const_coeff(e: &ConstAffineExpr, target: VarId) -> ExactRat {
    let mut acc = ExactRat::zero();
    let mut stack = vec![(e, ExactRat::one())];
    while let Some((node, scale)) = stack.pop() {
        match node {
            ConstAffineExpr::Const(_) => {}
            ConstAffineExpr::Var(v) => {
                if *v == target {
                    acc = acc.add(&scale);
                }
            }
            ConstAffineExpr::Add(a, b) => {
                stack.push((b, scale.clone()));
                stack.push((a, scale));
            }
            ConstAffineExpr::Sub(a, b) => {
                stack.push((b, scale.neg()));
                stack.push((a, scale));
            }
            ConstAffineExpr::Smul(q, a) => {
                stack.push((a, scale.mul(q)));
            }
        }
    }
    acc
}

fn check_convex_1d<D: HellyDomain>(
    f: &D::Formula,
    target: VarId,
    negated: bool,
    allow_ne: bool,
    allow_positive_ex_adom: bool,
) -> Option<BoundDir> {
    let feat = scan_features::<D>(f);
    if feat.has_temporal || feat.has_ex_target {
        return None;
    }
    enum Op<'a, F> {
        Enter(&'a F, VarId, bool),
        ExitMerge,
        ExitExAdom,
    }
    let mut ops = vec![Op::Enter(f, target, negated)];
    let mut vals: Vec<BoundDir> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, cur_target, cur_neg) => match D::view(node) {
                FormulaView::Atom(a) => {
                    vals.push(D::classify_atom_target(a, cur_target, cur_neg, allow_ne)?);
                }
                FormulaView::Rel { args, .. } => {
                    if args.contains(&cur_target) {
                        return None;
                    }
                    vals.push(BoundDir::None);
                }
                FormulaView::Tp(v) => {
                    if v == cur_target {
                        return None;
                    }
                    vals.push(BoundDir::None);
                }
                FormulaView::Neg(p) => {
                    ops.push(Op::Enter(p, cur_target, !cur_neg));
                }
                FormulaView::ExAdom(p) => {
                    let next_target = cur_target.checked_add(1)?;
                    if cur_neg {
                        ops.push(Op::Enter(p, next_target, true));
                    } else if !mentions_var::<D>(p, next_target) {
                        vals.push(BoundDir::None);
                    } else if allow_positive_ex_adom && !allow_ne {
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p, next_target, false));
                    } else {
                        return None;
                    }
                }
                FormulaView::Conj(p, q) => {
                    if !cur_neg {
                        ops.push(Op::ExitMerge);
                        ops.push(Op::Enter(q, cur_target, false));
                        ops.push(Op::Enter(p, cur_target, false));
                    } else {
                        let m1 = mentions_var::<D>(p, cur_target);
                        let m2 = mentions_var::<D>(q, cur_target);
                        match (m1, m2) {
                            (false, _) => ops.push(Op::Enter(q, cur_target, true)),
                            (_, false) => ops.push(Op::Enter(p, cur_target, true)),
                            (true, true) => return None,
                        }
                    }
                }
                FormulaView::Disj(p, q) => {
                    if cur_neg {
                        ops.push(Op::ExitMerge);
                        ops.push(Op::Enter(q, cur_target, true));
                        ops.push(Op::Enter(p, cur_target, true));
                    } else {
                        let m1 = mentions_var::<D>(p, cur_target);
                        let m2 = mentions_var::<D>(q, cur_target);
                        match (m1, m2) {
                            (false, false) => vals.push(BoundDir::None),
                            (false, true) => ops.push(Op::Enter(q, cur_target, false)),
                            (true, false) => ops.push(Op::Enter(p, cur_target, false)),
                            (true, true) => return None,
                        }
                    }
                }
                _ => return None,
            },
            Op::ExitMerge => {
                let d2 = vals.pop().unwrap();
                let d1 = vals.pop().unwrap();
                vals.push(d1.merge(d2));
            }
            Op::ExitExAdom => {
                let inner_dir = vals.pop().unwrap();
                match inner_dir {
                    BoundDir::None | BoundDir::LowerOnly | BoundDir::UpperOnly => {
                        vals.push(inner_dir);
                    }
                    BoundDir::Mixed => return None,
                }
            }
        }
    }
    vals.pop()
}

fn collect_conj_refs<'a, D: HellyDomain>(f: &'a D::Formula, out: &mut Vec<&'a D::Formula>) {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match D::view(node) {
            FormulaView::Conj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            _ => out.push(node),
        }
    }
}

/// Statically classify a `CoreFormula` into its optimal online incremental LRA execution tier.
pub fn classify_lra_online(f: &CoreFormula) -> OnlineLraClass {
    if !f.is_past_only() || !f.all_intervals_well_formed() || !f.event_guarded_adom() {
        return OnlineLraClass::GeneralFallback;
    }

    if let CoreFormula::ExR(body) = f {
        if extract_helly_from_body::<LraDomain>(body, false).is_some() {
            return OnlineLraClass::LraHellyWindow;
        }
        if let CoreFormula::Since(iv, lhs, rhs) = body.as_ref() {
            let d_lhs = check_convex_1d::<LraDomain>(lhs, 0, false, false, true);
            let d_rhs = check_convex_1d::<LraDomain>(rhs, 0, false, false, true);
            if let (Some(dl), Some(dr)) = (d_lhs, d_rhs) {
                let combined = dl.merge(dr);
                if matches!(combined, BoundDir::LowerOnly | BoundDir::UpperOnly)
                    && iv.contains(&ExactRat::zero())
                {
                    return OnlineLraClass::OneSidedSharedSince;
                }
                return OnlineLraClass::TwoSidedSharedSince;
            }
        }
        return OnlineLraClass::GeneralFallback;
    }

    if !scan_features::<LraDomain>(f).has_ex_target {
        let mut all_zero_in = true;
        if check_prop_past::<LraDomain>(f, 0, &mut all_zero_in) {
            return if all_zero_in {
                OnlineLraClass::PropSinceZeroIn
            } else {
                OnlineLraClass::PropSinceGeneral
            };
        }
    }

    OnlineLraClass::GeneralFallback
}

/// Statically classify an `IntFormula` into its optimal online incremental LIA execution tier.
pub fn classify_lia_online(f: &IntFormula) -> OnlineLiaClass {
    if !f.is_past_only()
        || !f.all_intervals_well_formed()
        || !f.event_guarded_adom()
        || !f.all_moduli_valid()
    {
        return OnlineLiaClass::GeneralFallback;
    }

    if let IntFormula::ExZ(body) = f {
        if extract_helly_from_body::<LiaDomain>(body, false).is_some() {
            return OnlineLiaClass::LiaHellyWindow;
        }
        return OnlineLiaClass::GeneralFallback;
    }

    if !scan_features::<LiaDomain>(f).has_ex_target {
        let mut all_zero_in = true;
        if check_prop_past::<LiaDomain>(f, 0, &mut all_zero_in) {
            return if all_zero_in {
                OnlineLiaClass::PropSinceZeroIn
            } else {
                OnlineLiaClass::PropSinceGeneral
            };
        }
    }

    OnlineLiaClass::GeneralFallback
}

// ============================================================================
// Dynamic `ExAdom` Witness-Interval Extraction & Runtime Convexity Helper
// (for `crv-parallel::online_router` dynamic routing on `GeneralFallback` Since)
// ============================================================================

/// Variable reference inside an extracted event-local [`ExAdomIntervalClause`]:
/// either an existential `ExAdom` tuple slot (outermost = `0`) or an outer free variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TemplateVar {
    Slot(usize),
    OuterEnv(usize),
}

/// Affine expression `constant + sum_i coeffs[i] * var_i` over [`TemplateVar`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotAffineExpr {
    pub constant: ExactRat,
    pub coeffs: Vec<(TemplateVar, ExactRat)>,
}

impl SlotAffineExpr {
    fn min_outer_env_len(&self) -> usize {
        let mut req = 0usize;
        for (tv, _) in &self.coeffs {
            if let TemplateVar::OuterEnv(idx) = *tv {
                req = req.max(var_req_at_depth(idx, 0));
            }
        }
        req
    }

    fn eval_sparse(
        &self,
        used_slots: &[usize],
        slot_vals: &[Option<ExactRat>],
        env: &[ExactRat],
    ) -> Option<ExactRat> {
        let mut acc = self.constant.clone();
        for (tv, coeff) in &self.coeffs {
            let v = tv_ready_value(*tv, used_slots, slot_vals, env)?;
            acc = acc.add(&coeff.mul(&v));
        }
        Some(acc)
    }

    fn coeffs_wf(&self) -> bool {
        crate::trace::exact_rat_is_wf(&self.constant)
            && self
                .coeffs
                .iter()
                .all(|(_, c)| crate::trace::exact_rat_is_wf(c))
    }
}

/// Single linear/relational atom inside an [`ExAdomIntervalClause`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TupleAtomConstraint {
    /// Target-free affine guard `expr op 0`.
    Guard { op: CmpOp, expr: SlotAffineExpr },
    /// Relational tuple check (`negated` if under odd negation).
    Rel {
        negated: bool,
        rel: String,
        args: Vec<TemplateVar>,
    },
    /// Timepoint equality check `var == global_idx` (`negated` if under odd negation).
    Tp { negated: bool, var: TemplateVar },
    /// Lower bound on target `x`: `x > bound` (`strict = true`) or `x >= bound` (`strict = false`).
    Lower { strict: bool, bound: SlotAffineExpr },
    /// Upper bound on target `x`: `x < bound` (`strict = true`) or `x <= bound` (`strict = false`).
    Upper { strict: bool, bound: SlotAffineExpr },
    /// Equality constraint on target `x`: `x == bound`.
    Eq { bound: SlotAffineExpr },
}

/// Error returned when constructing [`ExAdomIntervalClause`] with an out-of-range
/// [`TemplateVar::Slot`] index (`slot >= ex_adom_slots`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TemplateSlotError {
    SlotOutOfBounds { slot: usize, ex_adom_slots: usize },
}

impl fmt::Display for TemplateSlotError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TemplateSlotError::SlotOutOfBounds {
                slot,
                ex_adom_slots,
            } => write!(
                f,
                "template slot {slot} out of bounds for ex_adom_slots={ex_adom_slots}"
            ),
        }
    }
}

impl std::error::Error for TemplateSlotError {}

/// Validated existential conjunction clause `∃ slot_0..slot_{ex_adom_slots-1} ∈ adom. ∧ constraints`.
///
/// Fields are private so every constructed instance guarantees all [`TemplateVar::Slot`] indices
/// satisfy `slot < ex_adom_slots`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExAdomIntervalClause {
    ex_adom_slots: usize,
    constraints: Vec<TupleAtomConstraint>,
}

impl ExAdomIntervalClause {
    fn validate_var(tv: &TemplateVar, ex_adom_slots: usize) -> Result<(), TemplateSlotError> {
        if let TemplateVar::Slot(slot) = *tv {
            if slot >= ex_adom_slots {
                return Err(TemplateSlotError::SlotOutOfBounds {
                    slot,
                    ex_adom_slots,
                });
            }
        }
        Ok(())
    }

    fn validate_expr(expr: &SlotAffineExpr, ex_adom_slots: usize) -> Result<(), TemplateSlotError> {
        for (tv, _) in &expr.coeffs {
            Self::validate_var(tv, ex_adom_slots)?;
        }
        Ok(())
    }

    pub fn try_new(
        ex_adom_slots: usize,
        constraints: Vec<TupleAtomConstraint>,
    ) -> Result<Self, TemplateSlotError> {
        for c in &constraints {
            match c {
                TupleAtomConstraint::Guard { expr, .. } => {
                    Self::validate_expr(expr, ex_adom_slots)?;
                }
                TupleAtomConstraint::Rel { args, .. } => {
                    for tv in args {
                        Self::validate_var(tv, ex_adom_slots)?;
                    }
                }
                TupleAtomConstraint::Tp { var, .. } => {
                    Self::validate_var(var, ex_adom_slots)?;
                }
                TupleAtomConstraint::Lower { bound, .. }
                | TupleAtomConstraint::Upper { bound, .. }
                | TupleAtomConstraint::Eq { bound } => {
                    Self::validate_expr(bound, ex_adom_slots)?;
                }
            }
        }
        Ok(Self {
            ex_adom_slots,
            constraints,
        })
    }

    pub fn ex_adom_slots(&self) -> usize {
        self.ex_adom_slots
    }

    pub fn constraints(&self) -> &[TupleAtomConstraint] {
        &self.constraints
    }

    fn referenced_slots(&self) -> Vec<usize> {
        let mut used = Vec::new();
        let mut push_var = |tv: &TemplateVar| {
            if let TemplateVar::Slot(s) = *tv {
                used.push(s);
            }
        };
        for c in &self.constraints {
            match c {
                TupleAtomConstraint::Guard { expr, .. } => {
                    for (tv, _) in &expr.coeffs {
                        push_var(tv);
                    }
                }
                TupleAtomConstraint::Rel { args, .. } => {
                    for tv in args {
                        push_var(tv);
                    }
                }
                TupleAtomConstraint::Tp { var, .. } => push_var(var),
                TupleAtomConstraint::Lower { bound, .. }
                | TupleAtomConstraint::Upper { bound, .. }
                | TupleAtomConstraint::Eq { bound } => {
                    for (tv, _) in &bound.coeffs {
                        push_var(tv);
                    }
                }
            }
        }
        used.sort_unstable();
        used.dedup();
        used
    }

    fn all_rats_wf(&self) -> bool {
        self.constraints.iter().all(|c| match c {
            TupleAtomConstraint::Guard { expr, .. } => expr.coeffs_wf(),
            TupleAtomConstraint::Lower { bound, .. }
            | TupleAtomConstraint::Upper { bound, .. }
            | TupleAtomConstraint::Eq { bound } => bound.coeffs_wf(),
            TupleAtomConstraint::Rel { .. } | TupleAtomConstraint::Tp { .. } => true,
        })
    }

    pub fn min_outer_env_len(&self) -> usize {
        let mut req = 0usize;
        for c in &self.constraints {
            match c {
                TupleAtomConstraint::Guard { expr, .. }
                | TupleAtomConstraint::Lower { bound: expr, .. }
                | TupleAtomConstraint::Upper { bound: expr, .. }
                | TupleAtomConstraint::Eq { bound: expr } => {
                    req = req.max(expr.min_outer_env_len());
                }
                TupleAtomConstraint::Rel { args, .. } => {
                    for tv in args {
                        if let TemplateVar::OuterEnv(idx) = *tv {
                            req = req.max(var_req_at_depth(idx, 0));
                        }
                    }
                }
                TupleAtomConstraint::Tp { var, .. } => {
                    if let TemplateVar::OuterEnv(idx) = *var {
                        req = req.max(var_req_at_depth(idx, 0));
                    }
                }
            }
        }
        req
    }
}

/// Event-local existential DNF witness template (`∨ branches`) extracted from one side
/// (`lhs` or `rhs`) of an LRA `Since`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LraEventWitnessTemplate {
    branches: Vec<ExAdomIntervalClause>,
}

impl LraEventWitnessTemplate {
    pub fn try_new(branches: Vec<ExAdomIntervalClause>) -> Result<Self, TemplateSlotError> {
        Ok(Self { branches })
    }

    pub fn branches(&self) -> &[ExAdomIntervalClause] {
        &self.branches
    }

    pub fn min_outer_env_len(&self) -> usize {
        self.branches
            .iter()
            .map(ExAdomIntervalClause::min_outer_env_len)
            .max()
            .unwrap_or(0)
    }
}

/// Extracted `ExR(Since(interval, lhs, rhs))` template for dynamic runtime convexity
/// checking in `crv-parallel::online_router` when static [`classify_lra_online`] returns
/// `GeneralFallback` due to positive `ExAdom` / `Disj` witness expressions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedSinceTemplate {
    interval: Interval,
    lhs: LraEventWitnessTemplate,
    rhs: LraEventWitnessTemplate,
}

impl SharedSinceTemplate {
    pub fn new(
        interval: Interval,
        lhs: LraEventWitnessTemplate,
        rhs: LraEventWitnessTemplate,
    ) -> Self {
        Self { interval, lhs, rhs }
    }

    pub fn interval(&self) -> &Interval {
        &self.interval
    }

    pub fn lhs(&self) -> &LraEventWitnessTemplate {
        &self.lhs
    }

    pub fn rhs(&self) -> &LraEventWitnessTemplate {
        &self.rhs
    }

    pub fn min_outer_env_len(&self) -> usize {
        self.lhs
            .min_outer_env_len()
            .max(self.rhs.min_outer_env_len())
    }
}

/// Endpoint `(value, strict)` for runtime witness intervals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeRatBound {
    pub value: ExactRat,
    pub strict: bool,
}

/// Non-empty connected rational interval `(lower, upper)` (`None` denotes unbounded `∓∞`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeRatInterval {
    pub lower: Option<RuntimeRatBound>,
    pub upper: Option<RuntimeRatBound>,
}

/// Result of checking witness-set convexity at a single event:
/// `Empty`, single connected `Interval`, or `None` (returned by `eval_convex_at_event`
/// when >= 2 disconnected intervals arise, signaling fallback to `CTRAPlan`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RuntimeConvexWitness {
    Empty,
    Interval(RuntimeRatInterval),
}

fn decompose_const_affine(
    e: &ConstAffineExpr,
    slot_depth: usize,
    target_var: VarId,
) -> (ExactRat, ExactRat, Vec<(TemplateVar, ExactRat)>) {
    // Returns `(target_coeff, constant, linear_terms)`.
    fn add_terms(dst: &mut Vec<(TemplateVar, ExactRat)>, tv: TemplateVar, c: &ExactRat) {
        if matches!(tv, TemplateVar::Slot(_)) && c.is_zero() {
            return;
        }
        for (existing_tv, existing_c) in dst.iter_mut() {
            if *existing_tv == tv {
                *existing_c = existing_c.add(c);
                return;
            }
        }
        dst.push((tv, c.clone()));
    }

    let mut target_coeff = ExactRat::zero();
    let mut constant = ExactRat::zero();
    let mut terms = Vec::new();
    let mut stack: Vec<(&ConstAffineExpr, ExactRat)> = vec![(e, ExactRat::one())];
    while let Some((node, scale)) = stack.pop() {
        match node {
            ConstAffineExpr::Const(q) => {
                constant = constant.add(&scale.mul(q));
            }
            ConstAffineExpr::Var(v) => {
                if *v == target_var {
                    target_coeff = target_coeff.add(&scale);
                } else if *v < target_var {
                    // `target_var == slot_depth`: innermost is `0`, outermost is `slot_depth - 1`.
                    add_terms(&mut terms, TemplateVar::Slot(slot_depth - 1 - *v), &scale);
                } else {
                    add_terms(&mut terms, TemplateVar::OuterEnv(*v - target_var - 1), &scale);
                }
            }
            ConstAffineExpr::Add(a, b) => {
                stack.push((b, scale.clone()));
                stack.push((a, scale));
            }
            ConstAffineExpr::Sub(a, b) => {
                let neg_scale = scale.neg();
                stack.push((b, neg_scale));
                stack.push((a, scale));
            }
            ConstAffineExpr::Smul(q, a) => {
                let next_scale = scale.mul(q);
                stack.push((a, next_scale));
            }
        }
    }
    terms.retain(|(tv, c)| matches!(tv, TemplateVar::OuterEnv(_)) || !c.is_zero());
    (target_coeff, constant, terms)
}

fn atom_to_tuple_constraint(
    a: &ArithAtom,
    negated: bool,
    slot_depth: usize,
) -> Option<TupleAtomConstraint> {
    let eff_op = if negated { neg_cmp_op(a.op) } else { a.op };
    if eff_op == CmpOp::Ne {
        return None;
    }
    let ca = ConstAffineAtom::from_arith_atom(a)?;
    let diff = ConstAffineExpr::Sub(Box::new(ca.lhs), Box::new(ca.rhs));
    let (target_coeff, constant, terms) = decompose_const_affine(&diff, slot_depth, slot_depth);
    if target_coeff.is_zero() {
        return Some(TupleAtomConstraint::Guard {
            op: eff_op,
            expr: SlotAffineExpr {
                constant,
                coeffs: terms,
            },
        });
    }
    let norm_op = if target_coeff.is_positive() {
        eff_op
    } else {
        eff_op.rev()
    };
    let scale = ExactRat::from_i64(-1).div_checked(&target_coeff)?;
    let bound = SlotAffineExpr {
        constant: constant.mul(&scale),
        coeffs: terms
            .into_iter()
            .map(|(tv, c)| (tv, c.mul(&scale)))
            .filter(|(tv, c)| matches!(tv, TemplateVar::OuterEnv(_)) || !c.is_zero())
            .collect(),
    };
    Some(match norm_op {
        CmpOp::Gt => TupleAtomConstraint::Lower {
            strict: true,
            bound,
        },
        CmpOp::Ge => TupleAtomConstraint::Lower {
            strict: false,
            bound,
        },
        CmpOp::Lt => TupleAtomConstraint::Upper {
            strict: true,
            bound,
        },
        CmpOp::Le => TupleAtomConstraint::Upper {
            strict: false,
            bound,
        },
        CmpOp::Eq => TupleAtomConstraint::Eq { bound },
        CmpOp::Ne => return None,
    })
}

fn map_template_var(v: VarId, slot_depth: usize) -> Option<TemplateVar> {
    if v == slot_depth {
        None
    } else if v < slot_depth {
        Some(TemplateVar::Slot(slot_depth - 1 - v))
    } else {
        Some(TemplateVar::OuterEnv(v - slot_depth - 1))
    }
}

fn extract_clauses_rec(
    f: &CoreFormula,
    negated: bool,
    slot_depth: usize,
) -> Option<Vec<ExAdomIntervalClause>> {
    let feat = scan_features::<LraDomain>(f);
    if feat.has_temporal || feat.has_ex_target {
        return None;
    }
    enum Op<'a> {
        Enter(&'a CoreFormula, bool, usize),
        ExitConj(usize),
        ExitDisj,
    }
    let mut ops = vec![Op::Enter(f, negated, slot_depth)];
    let mut vals: Vec<Vec<ExAdomIntervalClause>> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, cur_neg, cur_depth) => match node {
                CoreFormula::Atom(a) => {
                    let c = atom_to_tuple_constraint(a, cur_neg, cur_depth)?;
                    let clause = ExAdomIntervalClause::try_new(cur_depth, vec![c]).ok()?;
                    vals.push(vec![clause]);
                }
                CoreFormula::Rel { rel, args } => {
                    let mut tv_args = Vec::with_capacity(args.len());
                    for &v in args {
                        tv_args.push(map_template_var(v, cur_depth)?);
                    }
                    let clause = ExAdomIntervalClause::try_new(
                        cur_depth,
                        vec![TupleAtomConstraint::Rel {
                            negated: cur_neg,
                            rel: rel.clone(),
                            args: tv_args,
                        }],
                    )
                    .ok()?;
                    vals.push(vec![clause]);
                }
                CoreFormula::Tp(v) => {
                    let tv = map_template_var(*v, cur_depth)?;
                    let clause = ExAdomIntervalClause::try_new(
                        cur_depth,
                        vec![TupleAtomConstraint::Tp {
                            negated: cur_neg,
                            var: tv,
                        }],
                    )
                    .ok()?;
                    vals.push(vec![clause]);
                }
                CoreFormula::Neg(p) => {
                    ops.push(Op::Enter(p, !cur_neg, cur_depth));
                }
                CoreFormula::ExAdom(p) => {
                    if cur_neg {
                        return None;
                    }
                    let next_depth = cur_depth.checked_add(1)?;
                    ops.push(Op::Enter(p, false, next_depth));
                }
                CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                    let is_conj_branch = matches!(node, CoreFormula::Conj(..)) != cur_neg;
                    ops.push(if is_conj_branch {
                        Op::ExitConj(cur_depth)
                    } else {
                        Op::ExitDisj
                    });
                    ops.push(Op::Enter(q, cur_neg, cur_depth));
                    ops.push(Op::Enter(p, cur_neg, cur_depth));
                }
                _ => return None,
            },
            Op::ExitConj(cur_depth) => {
                let right = vals.pop().unwrap();
                let left = vals.pop().unwrap();
                let cap = left.len().checked_mul(right.len())?;
                let mut combined = Vec::with_capacity(cap);
                for lc in &left {
                    for rc in &right {
                        let lc_extra = lc.ex_adom_slots() - cur_depth;
                        let mut constraints = lc.constraints().to_vec();
                        for c in rc.constraints() {
                            constraints.push(shift_above_prefix(c, cur_depth, lc_extra));
                        }
                        let total_slots = lc
                            .ex_adom_slots()
                            .checked_add(rc.ex_adom_slots() - cur_depth)?;
                        let clause = ExAdomIntervalClause::try_new(total_slots, constraints).ok()?;
                        combined.push(clause);
                    }
                }
                vals.push(combined);
            }
            Op::ExitDisj => {
                let right = vals.pop().unwrap();
                let mut left = vals.pop().unwrap();
                left.extend(right);
                vals.push(left);
            }
        }
    }
    vals.pop()
}

fn shift_above_prefix(
    c: &TupleAtomConstraint,
    prefix_slots: usize,
    shift_by: usize,
) -> TupleAtomConstraint {
    if shift_by == 0 {
        return c.clone();
    }
    let shift_tv = |tv: &TemplateVar| match tv {
        TemplateVar::Slot(s) if *s >= prefix_slots => TemplateVar::Slot(*s + shift_by),
        other => *other,
    };
    let shift_expr = |e: &SlotAffineExpr| SlotAffineExpr {
        constant: e.constant.clone(),
        coeffs: e.coeffs.iter().map(|(tv, q)| (shift_tv(tv), q.clone())).collect(),
    };
    match c {
        TupleAtomConstraint::Guard { op, expr } => TupleAtomConstraint::Guard {
            op: *op,
            expr: shift_expr(expr),
        },
        TupleAtomConstraint::Rel { negated, rel, args } => TupleAtomConstraint::Rel {
            negated: *negated,
            rel: rel.clone(),
            args: args.iter().map(shift_tv).collect(),
        },
        TupleAtomConstraint::Tp { negated, var } => TupleAtomConstraint::Tp {
            negated: *negated,
            var: shift_tv(var),
        },
        TupleAtomConstraint::Lower { strict, bound } => TupleAtomConstraint::Lower {
            strict: *strict,
            bound: shift_expr(bound),
        },
        TupleAtomConstraint::Upper { strict, bound } => TupleAtomConstraint::Upper {
            strict: *strict,
            bound: shift_expr(bound),
        },
        TupleAtomConstraint::Eq { bound } => TupleAtomConstraint::Eq {
            bound: shift_expr(bound),
        },
    }
}

impl LraEventWitnessTemplate {
    /// Extract an event-local existential witness template from a formula with free `Var(0) = x`.
    pub fn extract(f: &CoreFormula) -> Option<Self> {
        let branches = extract_clauses_rec(f, false, 0)?;
        Some(Self { branches })
    }

    /// Evaluate the exact witness set at `(snap, global_idx, env)` and verify whether it forms
    /// a single convex interval ([`RuntimeConvexWitness::Empty`] or [`RuntimeConvexWitness::Interval`]).
    ///
    /// Returns `None` if `snap` / `env` / constraints contain invalid rationals, or if two or
    /// more disconnected intervals remain after merging adjacent tuple intervals, signaling
    /// dynamic fallback to `CTRAPlan`.
    pub fn eval_convex_at_event(
        &self,
        snap: &Snapshot,
        global_idx: usize,
        env: &[ExactRat],
    ) -> Option<RuntimeConvexWitness> {
        if !snap.is_wf()
            || !env.iter().all(crate::trace::exact_rat_is_wf)
            || !self.branches.iter().all(ExAdomIntervalClause::all_rats_wf)
            || env.len() < self.min_outer_env_len()
        {
            return None;
        }
        let adom = snap.active_domain_values();
        let mut raw_intervals = Vec::new();
        for clause in &self.branches {
            let used_slots = clause.referenced_slots();
            let has_unused_slots = clause.ex_adom_slots() > used_slots.len();
            if has_unused_slots && adom.is_empty() {
                continue;
            }
            let mut bound_slots = vec![None; used_slots.len()];
            if !collect_clause_intervals(
                clause,
                &used_slots,
                snap,
                &adom,
                global_idx,
                env,
                &mut bound_slots,
                &mut raw_intervals,
            ) {
                return None;
            }
        }
        merge_intervals_if_convex(raw_intervals)
    }
}

impl SharedSinceTemplate {
    /// Extract existential `ExAdom` linear interval templates from `ExR(Since(I, lhs, rhs))`
    /// when `f` is past-only, interval-well-formed, and event-guarded.
    pub fn extract(f: &CoreFormula) -> Option<Self> {
        if !f.is_past_only() || !f.all_intervals_well_formed() || !f.event_guarded_adom() {
            return None;
        }
        let CoreFormula::ExR(body) = f else {
            return None;
        };
        let CoreFormula::Since(iv, lhs, rhs) = body.as_ref() else {
            return None;
        };
        Some(Self {
            interval: iv.clone(),
            lhs: LraEventWitnessTemplate::extract(lhs)?,
            rhs: LraEventWitnessTemplate::extract(rhs)?,
        })
    }

    /// Check whether BOTH `lhs` and `rhs` evaluate to convex witness sets at `(snap, global_idx, env)`.
    /// Returns `None` if `snap`/`env` is malformed, `env` is shorter than `min_outer_env_len()`,
    /// or either witness set is disconnected (`>= 2` disjoint intervals).
    pub fn eval_convex_at_event(
        &self,
        snap: &Snapshot,
        global_idx: usize,
        env: &[ExactRat],
    ) -> Option<(RuntimeConvexWitness, RuntimeConvexWitness)> {
        if !snap.is_wf()
            || !env.iter().all(crate::trace::exact_rat_is_wf)
            || env.len() < self.min_outer_env_len()
        {
            return None;
        }
        let l = self.lhs.eval_convex_at_event(snap, global_idx, env)?;
        let r = self.rhs.eval_convex_at_event(snap, global_idx, env)?;
        Some((l, r))
    }
}

/// Public convenience wrapper for extracting [`SharedSinceTemplate`] from a `CoreFormula`.
pub fn extract_shared_since_template(f: &CoreFormula) -> Option<SharedSinceTemplate> {
    SharedSinceTemplate::extract(f)
}

fn slot_pos(used_slots: &[usize], slot: usize) -> Option<usize> {
    used_slots.binary_search(&slot).ok()
}

fn clear_slot_positions<T>(slots: &mut [Option<T>], positions: &mut Vec<usize>) {
    for pos in positions.drain(..) {
        if let Some(slot_ref) = slots.get_mut(pos) {
            *slot_ref = None;
        }
    }
}

fn tv_ready_value(
    tv: TemplateVar,
    used_slots: &[usize],
    slots: &[Option<ExactRat>],
    env: &[ExactRat],
) -> Option<ExactRat> {
    match tv {
        TemplateVar::Slot(s) => slot_pos(used_slots, s)
            .and_then(|pos| slots.get(pos))
            .and_then(|o| o.clone()),
        TemplateVar::OuterEnv(e) => env.get(e).cloned(),
    }
}

fn expr_all_slots_bound(
    expr: &SlotAffineExpr,
    used_slots: &[usize],
    slots: &[Option<ExactRat>],
) -> bool {
    expr.coeffs.iter().all(|(tv, _)| match tv {
        TemplateVar::Slot(s) => slot_pos(used_slots, *s)
            .and_then(|pos| slots.get(pos))
            .is_some_and(|o| o.is_some()),
        TemplateVar::OuterEnv(_) => true,
    })
}

fn bound_slots_check_ready(
    clause: &ExAdomIntervalClause,
    used_slots: &[usize],
    snap: &Snapshot,
    global_idx: usize,
    env: &[ExactRat],
    slots: &[Option<ExactRat>],
) -> Option<bool> {
    let tp_rat = ExactRat::from_i128(global_idx as i128);
    for c in &clause.constraints {
        match c {
            TupleAtomConstraint::Guard { op, expr }
                if expr_all_slots_bound(expr, used_slots, slots) =>
            {
                let val = expr.eval_sparse(used_slots, slots, env)?;
                if !op.eval_rat(&val, &ExactRat::zero()) {
                    return Some(false);
                }
            }
            TupleAtomConstraint::Rel { negated, rel, args } => {
                let mut tuple = Vec::with_capacity(args.len());
                let mut ready = true;
                for &tv in args {
                    if let TemplateVar::OuterEnv(e) = tv {
                        if e >= env.len() {
                            return None;
                        }
                    }
                    if let Some(v) = tv_ready_value(tv, used_slots, slots, env) {
                        tuple.push(v);
                    } else {
                        ready = false;
                        break;
                    }
                }
                if ready && (snap.holds(rel, &tuple) == *negated) {
                    return Some(false);
                }
            }
            TupleAtomConstraint::Tp { negated, var } => {
                if let TemplateVar::OuterEnv(e) = *var {
                    if e >= env.len() {
                        return None;
                    }
                }
                if let Some(v) = tv_ready_value(*var, used_slots, slots, env) {
                    if v.eq_rat(&tp_rat) == *negated {
                        return Some(false);
                    }
                }
            }
            _ => {}
        }
    }
    Some(true)
}

#[allow(clippy::too_many_arguments)]
fn collect_clause_intervals(
    clause: &ExAdomIntervalClause,
    used_slots: &[usize],
    snap: &Snapshot,
    adom: &[ExactRat],
    global_idx: usize,
    env: &[ExactRat],
    slots: &mut [Option<ExactRat>],
    out: &mut Vec<RuntimeRatInterval>,
) -> bool {
    enum Frame<'a> {
        Enter,
        RelIter {
            args: &'a [TemplateVar],
            tuples: &'a [Vec<ExactRat>],
            idx: usize,
            set_positions: Vec<usize>,
        },
        AdomIter {
            fallback_pos: usize,
            idx: usize,
        },
    }

    let mut frames = vec![Frame::Enter];
    while let Some(frame) = frames.pop() {
        match frame {
            Frame::Enter => {
                let Some(ok) = bound_slots_check_ready(clause, used_slots, snap, global_idx, env, slots)
                else {
                    return false;
                };
                if !ok {
                    continue;
                }

                let first_unbound = slots.iter().position(|o| o.is_none());
                let Some(fallback_pos) = first_unbound else {
                    let mut lo: Option<RuntimeRatBound> = None;
                    let mut hi: Option<RuntimeRatBound> = None;
                    let mut push_lo = |value: ExactRat, strict: bool| {
                        let b = RuntimeRatBound { value, strict };
                        lo = Some(match lo.take() {
                            None => b,
                            Some(prev) => merge_rat_bound(prev, b, true, false),
                        });
                    };
                    let mut push_hi = |value: ExactRat, strict: bool| {
                        let b = RuntimeRatBound { value, strict };
                        hi = Some(match hi.take() {
                            None => b,
                            Some(prev) => merge_rat_bound(prev, b, false, false),
                        });
                    };
                    for c in &clause.constraints {
                        match c {
                            TupleAtomConstraint::Lower { strict, bound } => {
                                let Some(value) = bound.eval_sparse(used_slots, slots, env) else {
                                    return false;
                                };
                                push_lo(value, *strict);
                            }
                            TupleAtomConstraint::Upper { strict, bound } => {
                                let Some(value) = bound.eval_sparse(used_slots, slots, env) else {
                                    return false;
                                };
                                push_hi(value, *strict);
                            }
                            TupleAtomConstraint::Eq { bound } => {
                                let Some(v) = bound.eval_sparse(used_slots, slots, env) else {
                                    return false;
                                };
                                push_lo(v.clone(), false);
                                push_hi(v, false);
                            }
                            TupleAtomConstraint::Guard { .. }
                            | TupleAtomConstraint::Rel { .. }
                            | TupleAtomConstraint::Tp { .. } => {}
                        }
                    }
                    if !interval_is_empty(&lo, &hi) {
                        out.push(RuntimeRatInterval {
                            lower: lo,
                            upper: hi,
                        });
                    }
                    continue;
                };

                let mut matched_rel: Option<(&[TemplateVar], &[Vec<ExactRat>])> = None;
                for c in clause.constraints() {
                    if let TupleAtomConstraint::Rel {
                        negated: false,
                        rel,
                        args,
                    } = c
                    {
                        let binds_unbound = args.iter().any(|tv| {
                            matches!(tv, TemplateVar::Slot(s) if slot_pos(used_slots, *s)
                                .and_then(|pos| slots.get(pos))
                                .is_some_and(|o| o.is_none()))
                        });
                        if binds_unbound {
                            matched_rel = Some((args.as_slice(), snap.tuples_for(rel)));
                            break;
                        }
                    }
                }
                if let Some((args, tuples)) = matched_rel {
                    frames.push(Frame::RelIter {
                        args,
                        tuples,
                        idx: 0,
                        set_positions: Vec::new(),
                    });
                } else {
                    frames.push(Frame::AdomIter {
                        fallback_pos,
                        idx: 0,
                    });
                }
            }
            Frame::RelIter {
                args,
                tuples,
                mut idx,
                mut set_positions,
            } => loop {
                clear_slot_positions(slots, &mut set_positions);
                if idx >= tuples.len() {
                    break;
                }
                let tuple = &tuples[idx];
                idx += 1;
                if tuple.len() != args.len() {
                    continue;
                }
                let mut ok = true;
                for (&tv, val) in args.iter().zip(tuple.iter()) {
                    match tv {
                        TemplateVar::Slot(s) => {
                            match slot_pos(used_slots, s)
                                .and_then(|pos| slots.get_mut(pos).map(|r| (pos, r)))
                            {
                                Some((pos, slot_ref)) => {
                                    if let Some(existing) = slot_ref {
                                        if !existing.eq_rat(val) {
                                            ok = false;
                                            break;
                                        }
                                    } else {
                                        *slot_ref = Some(val.clone());
                                        set_positions.push(pos);
                                    }
                                }
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        TemplateVar::OuterEnv(e) => {
                            let Some(ev) = env.get(e) else {
                                return false;
                            };
                            if !ev.eq_rat(val) {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if ok {
                    frames.push(Frame::RelIter {
                        args,
                        tuples,
                        idx,
                        set_positions,
                    });
                    frames.push(Frame::Enter);
                    break;
                }
            },
            Frame::AdomIter { fallback_pos, idx } => {
                if idx > 0 {
                    if let Some(slot_ref) = slots.get_mut(fallback_pos) {
                        *slot_ref = None;
                    }
                }
                if idx < adom.len() {
                    if let Some(slot_ref) = slots.get_mut(fallback_pos) {
                        *slot_ref = Some(adom[idx].clone());
                    }
                    frames.push(Frame::AdomIter {
                        fallback_pos,
                        idx: idx + 1,
                    });
                    frames.push(Frame::Enter);
                }
            }
        }
    }
    true
}

fn merge_rat_bound(
    a: RuntimeRatBound,
    b: RuntimeRatBound,
    prefer_greater: bool,
    strict_and: bool,
) -> RuntimeRatBound {
    match a.value.cmp(&b.value) {
        Ordering::Equal => RuntimeRatBound {
            value: a.value,
            strict: if strict_and {
                a.strict && b.strict
            } else {
                a.strict || b.strict
            },
        },
        ord => {
            if (ord == Ordering::Greater) == prefer_greater {
                a
            } else {
                b
            }
        }
    }
}

fn interval_is_empty(lo: &Option<RuntimeRatBound>, hi: &Option<RuntimeRatBound>) -> bool {
    let (Some(l), Some(u)) = (lo, hi) else {
        return false;
    };
    match l.value.cmp(&u.value) {
        Ordering::Greater => true,
        Ordering::Equal => l.strict || u.strict,
        Ordering::Less => false,
    }
}

fn cmp_lower_bounds(a: &Option<RuntimeRatBound>, b: &Option<RuntimeRatBound>) -> Ordering {
    match (a, b) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(la), Some(lb)) => la
            .value
            .cmp(&lb.value)
            .then_with(|| la.strict.cmp(&lb.strict)),
    }
}

fn intervals_touch_or_overlap(
    cur_hi: &Option<RuntimeRatBound>,
    next_lo: &Option<RuntimeRatBound>,
) -> bool {
    let (Some(u), Some(l)) = (cur_hi, next_lo) else {
        return true;
    };
    match l.value.cmp(&u.value) {
        Ordering::Less => true,
        Ordering::Equal => !(u.strict && l.strict),
        Ordering::Greater => false,
    }
}

fn merge_intervals_if_convex(mut intervals: Vec<RuntimeRatInterval>) -> Option<RuntimeConvexWitness> {
    if intervals.is_empty() {
        return Some(RuntimeConvexWitness::Empty);
    }
    intervals.sort_by(|a, b| cmp_lower_bounds(&a.lower, &b.lower));
    let mut it = intervals.into_iter();
    let mut cur = it.next().expect("non-empty intervals");
    for nxt in it {
        if !intervals_touch_or_overlap(&cur.upper, &nxt.lower) {
            return None;
        }
        cur.upper = match (cur.upper, nxt.upper) {
            (None, _) | (_, None) => None,
            (Some(u1), Some(u2)) => Some(merge_rat_bound(u1, u2, true, true)),
        };
    }
    Some(RuntimeConvexWitness::Interval(cur))
}

// ============================================================================
// Executable 1D Helly-Window Extractors (`LraHellyMonitorSpec`, `LiaHellyMonitorSpec`)
// for `crv-parallel::online_router` routing to `HellyDeque` and `LiaHellyDeque`
// ============================================================================

/// Per-event 1D LRA contribution produced by [`LraHellyMonitorSpec::eval_event`]
/// for direct consumption by `HellyDeque`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LraHellyEventEval {
    pub guard_ok: bool,
    pub lower: Option<(ExactRat, bool)>,
    pub upper: Option<(ExactRat, bool)>,
    pub excl: Option<ExactRat>,
}

/// Extracted executable specification for a 1D closed-window `[0, W]` LRA policy
/// (`OnlineLraClass::LraHellyWindow`) backed incrementally by `HellyDeque`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LraHellyMonitorSpec {
    window: ExactRat,
    static_factors: Vec<CoreFormula>,
    once_bodies: Vec<CoreFormula>,
}

/// Per-event 1D LIA contribution produced by [`LiaHellyMonitorSpec::eval_event`]
/// for direct consumption by `LiaHellyDeque`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiaHellyEventEval {
    pub guard_ok: bool,
    pub lower: Option<(ExactInt, bool)>,
    pub upper: Option<(ExactInt, bool)>,
    pub congr: Option<(ExactInt, ExactInt)>,
    pub excl: Option<ExactInt>,
}

/// Extracted executable specification for a 1D closed-window `[0, W]` LIA policy
/// (`OnlineLiaClass::LiaHellyWindow`) backed incrementally by `LiaHellyDeque`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiaHellyMonitorSpec {
    window: ExactRat,
    static_congr: Option<(ExactInt, ExactInt)>,
    static_factors: Vec<IntFormula>,
    once_bodies: Vec<IntFormula>,
}

fn extended_gcd_int(a: &ExactInt, b: &ExactInt) -> (ExactInt, ExactInt, ExactInt) {
    // Assumes b > 0, a >= 0; returns (g, s, t) with g > 0 and s * a + t * b == g.
    let mut old_r = a.clone();
    let mut r = b.clone();
    let mut old_s = ExactInt::one();
    let mut s = ExactInt::zero();
    let mut old_t = ExactInt::zero();
    let mut t = ExactInt::one();
    while !r.is_zero() {
        let (q, rem) = old_r.div_rem_euclid_pos(&r);
        old_r = r;
        r = rem;
        let next_s = old_s.sub(&q.mul(&s));
        old_s = s;
        s = next_s;
        let next_t = old_t.sub(&q.mul(&t));
        old_t = t;
        t = next_t;
    }
    (old_r, old_s, old_t)
}

fn int_congr_holds(val: &ExactInt, rem: &ExactInt, modulus: usize) -> bool {
    let m = ExactInt::from_usize(modulus);
    let (_, diff_rem) = val.sub(rem).div_rem_euclid_pos(&m);
    diff_rem.is_zero()
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
enum ExactCrtAcc {
    #[default]
    Any,
    Mod {
        m: ExactInt,
        r: ExactInt,
    },
    Inconsistent,
}

impl ExactCrtAcc {
    fn from_linear_congr(coeff: &ExactInt, rhs: &ExactInt, modulus: usize) -> Self {
        let m = ExactInt::from_usize(modulus);
        if coeff.is_zero() {
            let (_, rem) = rhs.div_rem_euclid_pos(&m);
            return if rem.is_zero() {
                ExactCrtAcc::Any
            } else {
                ExactCrtAcc::Inconsistent
            };
        }
        let abs_c = coeff.abs_int();
        let (g, s, _) = extended_gcd_int(&abs_c, &m);
        let (rhs_div, rhs_rem) = rhs.div_rem_euclid_pos(&g);
        if !rhs_rem.is_zero() {
            return ExactCrtAcc::Inconsistent;
        }
        let (m_red, _) = m.div_rem_euclid_pos(&g);
        if m_red.eq_int(&ExactInt::one()) {
            return ExactCrtAcc::Any;
        }
        let inv = if coeff.is_negative() { s.neg() } else { s };
        let (_, r_norm) = rhs_div.mul(&inv).div_rem_euclid_pos(&m_red);
        ExactCrtAcc::Mod {
            m: m_red,
            r: r_norm,
        }
    }

    fn merge(&mut self, other: ExactCrtAcc) {
        match (&*self, other) {
            (ExactCrtAcc::Inconsistent, _) | (_, ExactCrtAcc::Any) => {}
            (_, ExactCrtAcc::Inconsistent) => *self = ExactCrtAcc::Inconsistent,
            (ExactCrtAcc::Any, x) => *self = x,
            (ExactCrtAcc::Mod { m: m1, r: r1 }, ExactCrtAcc::Mod { m: m2, r: r2 }) => {
                let (g, u, _) = extended_gcd_int(m1, &m2);
                let diff = r2.sub(r1);
                let (k_step, rem) = diff.div_rem_euclid_pos(&g);
                if !rem.is_zero() {
                    *self = ExactCrtAcc::Inconsistent;
                    return;
                }
                let (m1_red, _) = m1.div_rem_euclid_pos(&g);
                let new_m = m1_red.mul(&m2);
                let raw_r = r1.add(&m1.mul(&k_step.mul(&u)));
                let (_, new_r) = raw_r.div_rem_euclid_pos(&new_m);
                *self = ExactCrtAcc::Mod { m: new_m, r: new_r };
            }
        }
    }

    fn into_pair(self) -> Option<Option<(ExactInt, ExactInt)>> {
        match self {
            ExactCrtAcc::Any => Some(None),
            ExactCrtAcc::Mod { m, r } => Some(Some((m, r))),
            ExactCrtAcc::Inconsistent => None,
        }
    }
}

fn record_excl<V>(
    excl: &mut Option<V>,
    multi_excl: &mut bool,
    val: V,
    eq: impl Fn(&V, &V) -> bool,
) {
    if let Some(prev) = excl {
        if !eq(prev, &val) {
            *multi_excl = true;
        }
    } else {
        *excl = Some(val);
    }
}

struct LraEvalAcc {
    guard_ok: bool,
    lower: Option<LowerBound>,
    upper: Option<UpperBound>,
    excl: Option<ExactRat>,
    multi_excl: bool,
}

impl LraEvalAcc {
    fn new() -> Self {
        Self {
            guard_ok: true,
            lower: None,
            upper: None,
            excl: None,
            multi_excl: false,
        }
    }

    fn tighten_lower(&mut self, lb: LowerBound) {
        if let LowerBound::NegInf = lb {
            return;
        }
        self.lower = Some(match self.lower.take() {
            None => lb,
            Some(prev) => prev.max_bound(&lb),
        });
    }

    fn tighten_upper(&mut self, ub: UpperBound) {
        if let UpperBound::PosInf = ub {
            return;
        }
        self.upper = Some(match self.upper.take() {
            None => ub,
            Some(prev) => prev.min_bound(&ub),
        });
    }

    fn add_excl(&mut self, x: ExactRat) {
        record_excl(&mut self.excl, &mut self.multi_excl, x, |a, b| a.eq_rat(b));
    }
}

impl HellyEvalAcc for LraEvalAcc {
    fn guard_ok(&self) -> bool {
        self.guard_ok
    }

    fn and_guard_ok(&mut self, ok: bool) {
        self.guard_ok &= ok;
    }

    fn multi_excl(&self) -> bool {
        self.multi_excl
    }

    fn set_multi_excl(&mut self) {
        self.multi_excl = true;
    }
}

struct LiaEvalAcc {
    guard_ok: bool,
    lower: Option<ExactInt>,
    upper: Option<ExactInt>,
    congr: ExactCrtAcc,
    excl: Option<ExactInt>,
    multi_excl: bool,
}

impl LiaEvalAcc {
    fn new() -> Self {
        Self {
            guard_ok: true,
            lower: None,
            upper: None,
            congr: ExactCrtAcc::Any,
            excl: None,
            multi_excl: false,
        }
    }

    fn tighten_lower(&mut self, lb: ExactInt) {
        self.lower = Some(match self.lower.take() {
            None => lb,
            Some(prev) => if prev.lt_int(&lb) { lb } else { prev },
        });
    }

    fn tighten_upper(&mut self, ub: ExactInt) {
        self.upper = Some(match self.upper.take() {
            None => ub,
            Some(prev) => if ub.lt_int(&prev) { ub } else { prev },
        });
    }

    fn add_excl(&mut self, x: ExactInt) {
        record_excl(&mut self.excl, &mut self.multi_excl, x, |a, b| a.eq_int(b));
    }
}

impl HellyEvalAcc for LiaEvalAcc {
    fn guard_ok(&self) -> bool {
        self.guard_ok
    }

    fn and_guard_ok(&mut self, ok: bool) {
        self.guard_ok &= ok;
    }

    fn multi_excl(&self) -> bool {
        self.multi_excl
    }

    fn set_multi_excl(&mut self) {
        self.multi_excl = true;
    }
}

fn eval_affine_with_stack<D: HellyDomain>(
    e: &D::AffineExpr,
    stack: &[Option<D::Val>],
    env: &[D::Val],
) -> Option<(D::Val, D::Val)> {
    // Target variable `x` is always at `stack[0]` (`v == stack.len() - 1`).
    let target_v = stack.len() - 1;
    let mut c_acc = D::val_zero();
    let mut r_acc = D::val_zero();
    let mut ops = vec![(e, D::val_one())];
    while let Some((node, scale)) = ops.pop() {
        match D::affine_view(node) {
            AffineView::Const(q) => {
                r_acc = D::val_add(&r_acc, &D::val_mul(&scale, q));
            }
            AffineView::Var(v) => {
                if v == target_v {
                    c_acc = D::val_add(&c_acc, &scale);
                } else {
                    let val = if v < stack.len() {
                        stack[stack.len() - 1 - v].clone()?
                    } else {
                        env.get(v - stack.len()).cloned()?
                    };
                    r_acc = D::val_add(&r_acc, &D::val_mul(&scale, &val));
                }
            }
            AffineView::Add(a, b) => {
                ops.push((b, scale.clone()));
                ops.push((a, scale));
            }
            AffineView::Sub(a, b) => {
                ops.push((b, D::val_neg(&scale)));
                ops.push((a, scale));
            }
            AffineView::Smul(q, a) => {
                ops.push((a, D::val_mul(&scale, q)));
            }
        }
    }
    Some((c_acc, r_acc))
}

fn resolve_rel_tuple<V: Clone>(
    args: &[VarId],
    stack: &[Option<V>],
    env: &[V],
) -> Option<Option<Vec<V>>> {
    let mut tuple = Vec::with_capacity(args.len());
    for &v in args {
        if v < stack.len() {
            let Some(val) = stack[stack.len() - 1 - v].clone() else {
                return Some(None);
            };
            tuple.push(val);
        } else {
            let Some(val) = env.get(v - stack.len()).cloned() else {
                return None;
            };
            tuple.push(val);
        }
    }
    Some(Some(tuple))
}

fn eval_target_free<D: HellyDomain>(
    f: &D::Formula,
    snap: &D::Snap,
    adom: &[D::Val],
    stack: &mut Vec<Option<D::Val>>,
    env: &[D::Val],
) -> Option<bool> {
    enum Op<'a, F> {
        Enter(&'a F),
        ExitNeg,
        AfterConjLeft(&'a F),
        AfterDisjLeft(&'a F),
        ExAdomStep { p: &'a F, idx: usize },
    }
    let orig_len = stack.len();
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<bool> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match D::view(node) {
                FormulaView::Atom(a) => match D::eval_target_free_atom(a, stack, env) {
                    TargetFreeAtomEval::NonAffine => {
                        stack.truncate(orig_len);
                        return Some(false);
                    }
                    TargetFreeAtomEval::ShortEnv => {
                        stack.truncate(orig_len);
                        return None;
                    }
                    TargetFreeAtomEval::Bool(b) => vals.push(b),
                },
                FormulaView::Rel { rel, args } => {
                    let Some(maybe_tuple) = resolve_rel_tuple(args, stack, env) else {
                        stack.truncate(orig_len);
                        return None;
                    };
                    vals.push(maybe_tuple.is_some_and(|tuple| D::snap_holds(snap, rel, &tuple)));
                }
                FormulaView::Tp(_) => vals.push(false),
                FormulaView::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                FormulaView::Conj(p, q) => {
                    ops.push(Op::AfterConjLeft(q));
                    ops.push(Op::Enter(p));
                }
                FormulaView::Disj(p, q) => {
                    ops.push(Op::AfterDisjLeft(q));
                    ops.push(Op::Enter(p));
                }
                FormulaView::ExAdom(p) => {
                    if adom.is_empty() {
                        vals.push(false);
                    } else {
                        stack.push(Some(adom[0].clone()));
                        ops.push(Op::ExAdomStep { p, idx: 0 });
                        ops.push(Op::Enter(p));
                    }
                }
                _ => vals.push(false),
            },
            Op::ExitNeg => {
                let b = vals.pop().unwrap();
                vals.push(!b);
            }
            Op::AfterConjLeft(q) => {
                if *vals.last().unwrap() {
                    vals.pop();
                    ops.push(Op::Enter(q));
                }
            }
            Op::AfterDisjLeft(q) => {
                if !*vals.last().unwrap() {
                    vals.pop();
                    ops.push(Op::Enter(q));
                }
            }
            Op::ExAdomStep { p, mut idx } => {
                stack.pop();
                if vals.pop().unwrap() {
                    vals.push(true);
                    continue;
                }
                idx += 1;
                if idx < adom.len() {
                    stack.push(Some(adom[idx].clone()));
                    ops.push(Op::ExAdomStep { p, idx });
                    ops.push(Op::Enter(p));
                } else {
                    vals.push(false);
                }
            }
        }
    }
    stack.truncate(orig_len);
    vals.pop()
}

fn eval_helly_node<D: HellyDomain>(
    node: &D::Formula,
    negated: bool,
    snap: &D::Snap,
    adom: &[D::Val],
    stack: &mut Vec<Option<D::Val>>,
    env: &[D::Val],
    acc: &mut D::Acc,
) -> Option<()> {
    enum Op<'a, F, V> {
        Eval(&'a F, bool),
        PopStack(usize),
        TupleStep {
            inner: &'a F,
            top_conjs: Vec<&'a F>,
            base_len: usize,
            extra_slots: usize,
        },
        RelIter {
            inner: &'a F,
            top_conjs: Vec<&'a F>,
            base_len: usize,
            extra_slots: usize,
            args: &'a [VarId],
            tuples: &'a [Vec<V>],
            idx: usize,
            set_positions: Vec<usize>,
        },
        AdomIter {
            inner: &'a F,
            top_conjs: Vec<&'a F>,
            base_len: usize,
            extra_slots: usize,
            fallback_idx: usize,
            idx: usize,
        },
    }

    let mut ops = vec![Op::Eval(node, negated)];
    while let Some(op) = ops.pop() {
        match op {
            Op::Eval(cur_node, cur_neg) => {
                if !acc.guard_ok() || acc.multi_excl() {
                    continue;
                }
                let target_v = stack.len() - 1;
                let view = D::view(cur_node);
                match view {
                    FormulaView::Atom(a) => {
                        D::eval_helly_atom(a, cur_neg, stack, env, acc)?;
                    }
                    FormulaView::Rel { .. } => {
                        let holds = eval_target_free::<D>(cur_node, snap, adom, stack, env)?;
                        acc.and_guard_ok(if cur_neg { !holds } else { holds });
                    }
                    FormulaView::Neg(p) => ops.push(Op::Eval(p, !cur_neg)),
                    FormulaView::Conj(p, q) | FormulaView::Disj(p, q) => {
                        let is_and_branch = matches!(view, FormulaView::Conj(..)) != cur_neg;
                        if is_and_branch {
                            ops.push(Op::Eval(q, cur_neg));
                            ops.push(Op::Eval(p, cur_neg));
                        } else {
                            let m1 = mentions_var::<D>(p, target_v);
                            let m2 = mentions_var::<D>(q, target_v);
                            let lit_true = |b: bool| if cur_neg { !b } else { b };
                            match (m1, m2) {
                                (false, false) => {
                                    let ok = lit_true(eval_target_free::<D>(
                                        p, snap, adom, stack, env,
                                    )?) || lit_true(eval_target_free::<D>(
                                        q, snap, adom, stack, env,
                                    )?);
                                    acc.and_guard_ok(ok);
                                }
                                (false, true) => {
                                    if !lit_true(eval_target_free::<D>(p, snap, adom, stack, env)?)
                                    {
                                        ops.push(Op::Eval(q, cur_neg));
                                    }
                                }
                                (true, false) => {
                                    if !lit_true(eval_target_free::<D>(q, snap, adom, stack, env)?)
                                    {
                                        ops.push(Op::Eval(p, cur_neg));
                                    }
                                }
                                (true, true) => acc.set_multi_excl(),
                            }
                        }
                    }
                    FormulaView::ExAdom(p) => {
                        let Some(next_target) = target_v.checked_add(1) else {
                            acc.set_multi_excl();
                            continue;
                        };
                        if !mentions_var::<D>(p, next_target) {
                            let inner_ok =
                                eval_target_free::<D>(cur_node, snap, adom, stack, env)?;
                            acc.and_guard_ok(if cur_neg { !inner_ok } else { inner_ok });
                            continue;
                        }
                        if !cur_neg {
                            acc.set_multi_excl();
                            continue;
                        }
                        let mut inner: &D::Formula = p;
                        let mut extra_slots: usize = 1;
                        while let FormulaView::ExAdom(next) = D::view(inner) {
                            extra_slots += 1;
                            inner = next;
                        }
                        let base_len = stack.len();
                        for _ in 0..extra_slots {
                            stack.push(None);
                        }
                        let mut top_conjs = Vec::new();
                        collect_conj_refs::<D>(inner, &mut top_conjs);
                        ops.push(Op::PopStack(extra_slots));
                        ops.push(Op::TupleStep {
                            inner,
                            top_conjs,
                            base_len,
                            extra_slots,
                        });
                    }
                    _ => acc.set_multi_excl(),
                }
            }
            Op::PopStack(count) => {
                stack.truncate(stack.len() - count);
            }
            Op::TupleStep {
                inner,
                top_conjs,
                base_len,
                extra_slots,
            } => {
                if !acc.guard_ok() || acc.multi_excl() {
                    continue;
                }
                let full_len = base_len + extra_slots;
                let first_unbound = (base_len..full_len).find(|&idx| stack[idx].is_none());
                let Some(fallback_idx) = first_unbound else {
                    ops.push(Op::Eval(inner, true));
                    continue;
                };
                let mut matched_rel: Option<(&[VarId], &[Vec<D::Val>])> = None;
                for &c in &top_conjs {
                    if let FormulaView::Rel { rel, args } = D::view(c) {
                        let binds_unbound = args.iter().any(|&v| {
                            v < full_len
                                && full_len - 1 - v >= base_len
                                && stack[full_len - 1 - v].is_none()
                        });
                        if binds_unbound {
                            matched_rel = Some((args, D::snap_tuples_for(snap, rel)));
                            break;
                        }
                    }
                }
                if let Some((args, tuples)) = matched_rel {
                    ops.push(Op::RelIter {
                        inner,
                        top_conjs,
                        base_len,
                        extra_slots,
                        args,
                        tuples,
                        idx: 0,
                        set_positions: Vec::new(),
                    });
                } else {
                    ops.push(Op::AdomIter {
                        inner,
                        top_conjs,
                        base_len,
                        extra_slots,
                        fallback_idx,
                        idx: 0,
                    });
                }
            }
            Op::RelIter {
                inner,
                top_conjs,
                base_len,
                extra_slots,
                args,
                tuples,
                mut idx,
                mut set_positions,
            } => loop {
                clear_slot_positions(stack, &mut set_positions);
                if !acc.guard_ok() || acc.multi_excl() || idx >= tuples.len() {
                    break;
                }
                let tuple = &tuples[idx];
                idx += 1;
                if tuple.len() != args.len() {
                    continue;
                }
                let full_len = base_len + extra_slots;
                let mut ok = true;
                for (&v, val) in args.iter().zip(tuple.iter()) {
                    if v < full_len {
                        let s_idx = full_len - 1 - v;
                        if s_idx == 0 {
                            ok = false;
                            break;
                        }
                        if let Some(existing) = &stack[s_idx] {
                            if !D::val_eq(existing, val) {
                                ok = false;
                                break;
                            }
                        } else {
                            stack[s_idx] = Some(val.clone());
                            set_positions.push(s_idx);
                        }
                    } else {
                        let Some(ev) = env.get(v - full_len) else {
                            return None;
                        };
                        if !D::val_eq(ev, val) {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    ops.push(Op::RelIter {
                        inner,
                        top_conjs: top_conjs.clone(),
                        base_len,
                        extra_slots,
                        args,
                        tuples,
                        idx,
                        set_positions,
                    });
                    ops.push(Op::TupleStep {
                        inner,
                        top_conjs,
                        base_len,
                        extra_slots,
                    });
                    break;
                }
            },
            Op::AdomIter {
                inner,
                top_conjs,
                base_len,
                extra_slots,
                fallback_idx,
                idx,
            } => {
                if idx > 0 {
                    stack[fallback_idx] = None;
                }
                if !acc.guard_ok() || acc.multi_excl() {
                    continue;
                }
                if idx < adom.len() {
                    stack[fallback_idx] = Some(adom[idx].clone());
                    ops.push(Op::AdomIter {
                        inner,
                        top_conjs: top_conjs.clone(),
                        base_len,
                        extra_slots,
                        fallback_idx,
                        idx: idx + 1,
                    });
                    ops.push(Op::TupleStep {
                        inner,
                        top_conjs,
                        base_len,
                        extra_slots,
                    });
                }
            }
        }
    }
    Some(())
}

fn eval_helly_factors<D: HellyDomain>(
    static_factors: &[D::Formula],
    once_bodies: &[D::Formula],
    snap: &D::Snap,
    adom: &[D::Val],
    env: &[D::Val],
    acc: &mut D::Acc,
) -> Option<()> {
    let mut stack = vec![None];
    for sf in static_factors {
        if !acc.guard_ok() || acc.multi_excl() {
            break;
        }
        eval_helly_node::<D>(sf, false, snap, adom, &mut stack, env, acc)?;
    }
    for ob in once_bodies {
        if !acc.guard_ok() || acc.multi_excl() {
            break;
        }
        eval_helly_node::<D>(ob, true, snap, adom, &mut stack, env, acc)?;
    }
    Some(())
}

fn extract_helly_from_body<D: HellyDomain>(
    body: &D::Formula,
    build_spec: bool,
) -> Option<Option<D::MonitorSpec>> {
    if scan_features::<D>(body).has_tp {
        return None;
    }
    let mut factors = Vec::new();
    collect_conj_refs::<D>(body, &mut factors);
    let mut window: Option<&ExactRat> = None;
    let mut state = D::ExtractState::default();
    let mut static_factors = Vec::new();
    let mut once_bodies = Vec::new();

    for factor in factors {
        if let FormulaView::Neg(inner) = D::view(factor) {
            if let FormulaView::Once(iv, once_body) = D::view(inner) {
                if is_closed_zero_window(iv) {
                    let RightBound::Finite(w) = &iv.right else {
                        return None;
                    };
                    if let Some(prev_w) = window {
                        if !w.eq_rat(prev_w) {
                            return None;
                        }
                    } else {
                        window = Some(w);
                    }
                    check_convex_1d::<D>(once_body, 0, true, true, false)?;
                    if build_spec {
                        once_bodies.push(once_body.clone());
                    }
                    continue;
                }
            }
        }
        if D::try_absorb_static_factor(factor, &mut state)? {
            continue;
        }
        let feat = scan_features::<D>(factor);
        if feat.has_rel || feat.has_ex_adom || feat.has_temporal || feat.has_ex_target {
            return None;
        }
        check_convex_1d::<D>(factor, 0, false, true, false)?;
        if build_spec {
            static_factors.push(factor.clone());
        }
    }

    let window = window?;
    if !build_spec {
        return Some(None);
    }
    Some(Some(D::build_monitor_spec(
        window.clone(),
        state,
        static_factors,
        once_bodies,
    )?))
}

impl HellyDomain for LraDomain {
    type Formula = CoreFormula;
    type Atom = ArithAtom;
    type Snap = Snapshot;
    type Val = ExactRat;
    type AffineExpr = ConstAffineExpr;
    type Acc = LraEvalAcc;
    type MonitorSpec = LraHellyMonitorSpec;
    type ExtractState = ();

    fn view(f: &CoreFormula) -> FormulaView<'_, CoreFormula, ArithAtom> {
        match f {
            CoreFormula::Atom(a) => FormulaView::Atom(a),
            CoreFormula::Rel { rel, args } => FormulaView::Rel { rel, args },
            CoreFormula::Tp(v) => FormulaView::Tp(*v),
            CoreFormula::Neg(p) => FormulaView::Neg(p),
            CoreFormula::Conj(p, q) => FormulaView::Conj(p, q),
            CoreFormula::Disj(p, q) => FormulaView::Disj(p, q),
            CoreFormula::ExAdom(p) => FormulaView::ExAdom(p),
            CoreFormula::ExR(p) => FormulaView::ExTarget(p),
            CoreFormula::Prev(iv, p) => FormulaView::Prev(iv, p),
            CoreFormula::Once(iv, p) => FormulaView::Once(iv, p),
            CoreFormula::Since(iv, p, q) => FormulaView::Since(iv, p, q),
            CoreFormula::Next(_, p) | CoreFormula::Eventually(_, p) => FormulaView::FutureUnary(p),
            CoreFormula::Until(_, p, q) => FormulaView::FutureBinary(p, q),
        }
    }

    fn atom_is_affine(a: &ArithAtom) -> bool {
        ConstAffineAtom::from_arith_atom(a).is_some()
    }

    fn atom_mentions_var(a: &ArithAtom, target: VarId) -> bool {
        poly_mentions_any(&a.lhs, |v| v == target) || poly_mentions_any(&a.rhs, |v| v == target)
    }

    fn atom_mentions_any_below(a: &ArithAtom, bound: VarId) -> bool {
        poly_mentions_any(&a.lhs, |v| v < bound) || poly_mentions_any(&a.rhs, |v| v < bound)
    }

    fn classify_atom_target(
        a: &ArithAtom,
        target: VarId,
        negated: bool,
        allow_ne: bool,
    ) -> Option<BoundDir> {
        classify_lra_atom_target(a, target, negated, allow_ne)
    }

    fn affine_view(e: &ConstAffineExpr) -> AffineView<'_, ConstAffineExpr, ExactRat> {
        match e {
            ConstAffineExpr::Const(q) => AffineView::Const(q),
            ConstAffineExpr::Var(v) => AffineView::Var(*v),
            ConstAffineExpr::Add(a, b) => AffineView::Add(a, b),
            ConstAffineExpr::Sub(a, b) => AffineView::Sub(a, b),
            ConstAffineExpr::Smul(q, a) => AffineView::Smul(q, a),
        }
    }

    fn val_zero() -> ExactRat {
        ExactRat::zero()
    }

    fn val_one() -> ExactRat {
        ExactRat::one()
    }

    fn val_add(a: &ExactRat, b: &ExactRat) -> ExactRat {
        a.add(b)
    }

    fn val_mul(a: &ExactRat, b: &ExactRat) -> ExactRat {
        a.mul(b)
    }

    fn val_neg(a: &ExactRat) -> ExactRat {
        a.neg()
    }

    fn val_eq(a: &ExactRat, b: &ExactRat) -> bool {
        a.eq_rat(b)
    }

    fn snap_holds(snap: &Snapshot, rel: &str, tuple: &[ExactRat]) -> bool {
        snap.holds(rel, tuple)
    }

    fn snap_tuples_for<'a>(snap: &'a Snapshot, rel: &str) -> &'a [Vec<ExactRat>] {
        snap.tuples_for(rel)
    }

    fn try_absorb_static_factor(_: &CoreFormula, _: &mut ()) -> Option<bool> {
        Some(false)
    }

    fn build_monitor_spec(
        window: ExactRat,
        _: (),
        static_factors: Vec<CoreFormula>,
        once_bodies: Vec<CoreFormula>,
    ) -> Option<LraHellyMonitorSpec> {
        Some(LraHellyMonitorSpec {
            window,
            static_factors,
            once_bodies,
        })
    }

    fn eval_target_free_atom(
        a: &ArithAtom,
        stack: &[Option<ExactRat>],
        env: &[ExactRat],
    ) -> TargetFreeAtomEval {
        let Some(ca) = ConstAffineAtom::from_arith_atom(a) else {
            return TargetFreeAtomEval::NonAffine;
        };
        let Some((_, l)) = eval_affine_with_stack::<Self>(&ca.lhs, stack, env) else {
            return TargetFreeAtomEval::ShortEnv;
        };
        let Some((_, r)) = eval_affine_with_stack::<Self>(&ca.rhs, stack, env) else {
            return TargetFreeAtomEval::ShortEnv;
        };
        TargetFreeAtomEval::Bool(ca.op.eval_rat(&l, &r))
    }

    fn eval_helly_atom(
        a: &ArithAtom,
        negated: bool,
        stack: &[Option<ExactRat>],
        env: &[ExactRat],
        acc: &mut LraEvalAcc,
    ) -> Option<()> {
        let Some(ca) = ConstAffineAtom::from_arith_atom(a) else {
            acc.multi_excl = true;
            return Some(());
        };
        let (cl, rl) = eval_affine_with_stack::<Self>(&ca.lhs, stack, env)?;
        let (cr, rr) = eval_affine_with_stack::<Self>(&ca.rhs, stack, env)?;
        let coeff = cl.sub(&cr);
        let rhs = rr.sub(&rl);
        let eff_op = if negated { neg_cmp_op(ca.op) } else { ca.op };
        match sign_split_bound(&coeff, &rhs, eff_op) {
            SignSplitBound::Guard(ok) => acc.guard_ok &= ok,
            SignSplitBound::Bound { op, threshold } => match op {
                CmpOp::Gt | CmpOp::Ge => acc.tighten_lower(LowerBound::Finite {
                    val: threshold,
                    strict: op == CmpOp::Gt,
                }),
                CmpOp::Lt | CmpOp::Le => acc.tighten_upper(UpperBound::Finite {
                    val: threshold,
                    strict: op == CmpOp::Lt,
                }),
                CmpOp::Eq => {
                    acc.tighten_lower(LowerBound::Finite {
                        val: threshold.clone(),
                        strict: false,
                    });
                    acc.tighten_upper(UpperBound::Finite {
                        val: threshold,
                        strict: false,
                    });
                }
                CmpOp::Ne => acc.add_excl(threshold),
            },
        }
        Some(())
    }
}

impl HellyDomain for LiaDomain {
    type Formula = IntFormula;
    type Atom = IntArithAtom;
    type Snap = IntSnapshot;
    type Val = ExactInt;
    type AffineExpr = ConstIntAffineExpr;
    type Acc = LiaEvalAcc;
    type MonitorSpec = LiaHellyMonitorSpec;
    type ExtractState = ExactCrtAcc;

    fn view(f: &IntFormula) -> FormulaView<'_, IntFormula, IntArithAtom> {
        match f {
            IntFormula::Atom(a) => FormulaView::Atom(a),
            IntFormula::Rel { rel, args } => FormulaView::Rel { rel, args },
            IntFormula::Tp(v) => FormulaView::Tp(*v),
            IntFormula::Neg(p) => FormulaView::Neg(p),
            IntFormula::Conj(p, q) => FormulaView::Conj(p, q),
            IntFormula::Disj(p, q) => FormulaView::Disj(p, q),
            IntFormula::ExAdom(p) => FormulaView::ExAdom(p),
            IntFormula::ExZ(p) => FormulaView::ExTarget(p),
            IntFormula::Prev(iv, p) => FormulaView::Prev(iv, p),
            IntFormula::Once(iv, p) => FormulaView::Once(iv, p),
            IntFormula::Since(iv, p, q) => FormulaView::Since(iv, p, q),
            IntFormula::Next(_, p) | IntFormula::Eventually(_, p) => FormulaView::FutureUnary(p),
            IntFormula::Until(_, p, q) => FormulaView::FutureBinary(p, q),
        }
    }

    fn atom_is_affine(a: &IntArithAtom) -> bool {
        matches!(ConstIntAtom::from_int_atom(a), Ok(Some(_)))
    }

    fn atom_mentions_var(a: &IntArithAtom, target: VarId) -> bool {
        int_atom_mentions_any(a, |v| v == target)
    }

    fn atom_mentions_any_below(a: &IntArithAtom, bound: VarId) -> bool {
        int_atom_mentions_any(a, |v| v < bound)
    }

    fn classify_atom_target(
        a: &IntArithAtom,
        target: VarId,
        negated: bool,
        _allow_ne: bool,
    ) -> Option<BoundDir> {
        let Ok(Some(ca)) = ConstIntAtom::from_int_atom(a) else {
            return None;
        };
        if !Self::atom_mentions_var(a, target) {
            return Some(BoundDir::None);
        }
        match ca {
            ConstIntAtom::Cmp { .. } => Some(BoundDir::None),
            ConstIntAtom::Congr { .. } => (!negated).then_some(BoundDir::None),
        }
    }

    fn affine_view(e: &ConstIntAffineExpr) -> AffineView<'_, ConstIntAffineExpr, ExactInt> {
        match e {
            ConstIntAffineExpr::Const(c) => AffineView::Const(c),
            ConstIntAffineExpr::Var(v) => AffineView::Var(*v),
            ConstIntAffineExpr::Add(a, b) => AffineView::Add(a, b),
            ConstIntAffineExpr::Sub(a, b) => AffineView::Sub(a, b),
            ConstIntAffineExpr::Smul(q, a) => AffineView::Smul(q, a),
        }
    }

    fn val_zero() -> ExactInt {
        ExactInt::zero()
    }

    fn val_one() -> ExactInt {
        ExactInt::one()
    }

    fn val_add(a: &ExactInt, b: &ExactInt) -> ExactInt {
        a.add(b)
    }

    fn val_mul(a: &ExactInt, b: &ExactInt) -> ExactInt {
        a.mul(b)
    }

    fn val_neg(a: &ExactInt) -> ExactInt {
        a.neg()
    }

    fn val_eq(a: &ExactInt, b: &ExactInt) -> bool {
        a.eq_int(b)
    }

    fn snap_holds(snap: &IntSnapshot, rel: &str, tuple: &[ExactInt]) -> bool {
        snap.holds(rel, tuple)
    }

    fn snap_tuples_for<'a>(snap: &'a IntSnapshot, rel: &str) -> &'a [Vec<ExactInt>] {
        snap.tuples_for(rel)
    }

    fn try_absorb_static_factor(
        factor: &IntFormula,
        state: &mut ExactCrtAcc,
    ) -> Option<bool> {
        let IntFormula::Atom(a @ IntArithAtom::Congr { expr, modulus, rem }) = factor else {
            return Some(false);
        };
        if *modulus == 0 || int_poly_mentions_any(expr, |v| v >= 1) {
            return Some(false);
        }
        let Ok(Some(ConstIntAtom::Congr { expr: ce, .. })) = ConstIntAtom::from_int_atom(a)
        else {
            return None;
        };
        let (c, r_off) = eval_affine_with_stack::<Self>(&ce, &[None], &[])?;
        let piece = ExactCrtAcc::from_linear_congr(&c, &rem.sub(&r_off), *modulus);
        state.merge(piece);
        if matches!(state, ExactCrtAcc::Inconsistent) {
            return None;
        }
        Some(true)
    }

    fn build_monitor_spec(
        window: ExactRat,
        state: ExactCrtAcc,
        static_factors: Vec<IntFormula>,
        once_bodies: Vec<IntFormula>,
    ) -> Option<LiaHellyMonitorSpec> {
        let static_congr = state.into_pair()?;
        Some(LiaHellyMonitorSpec {
            window,
            static_congr,
            static_factors,
            once_bodies,
        })
    }

    fn eval_target_free_atom(
        a: &IntArithAtom,
        stack: &[Option<ExactInt>],
        env: &[ExactInt],
    ) -> TargetFreeAtomEval {
        let Ok(Some(ca)) = ConstIntAtom::from_int_atom(a) else {
            return TargetFreeAtomEval::NonAffine;
        };
        let b = match ca {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                let Some((_, l)) = eval_affine_with_stack::<Self>(&lhs, stack, env) else {
                    return TargetFreeAtomEval::ShortEnv;
                };
                let Some((_, r)) = eval_affine_with_stack::<Self>(&rhs, stack, env) else {
                    return TargetFreeAtomEval::ShortEnv;
                };
                match op {
                    CmpOp::Eq => l.eq_int(&r),
                    CmpOp::Ne => !l.eq_int(&r),
                    CmpOp::Lt => l.lt_int(&r),
                    CmpOp::Le => l.le_int(&r),
                    CmpOp::Gt => r.lt_int(&l),
                    CmpOp::Ge => r.le_int(&l),
                }
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                let Some((_, val)) = eval_affine_with_stack::<Self>(&expr, stack, env) else {
                    return TargetFreeAtomEval::ShortEnv;
                };
                int_congr_holds(&val, &rem, modulus)
            }
        };
        TargetFreeAtomEval::Bool(b)
    }

    fn eval_helly_atom(
        a: &IntArithAtom,
        negated: bool,
        stack: &[Option<ExactInt>],
        env: &[ExactInt],
        acc: &mut LiaEvalAcc,
    ) -> Option<()> {
        let Ok(Some(ca)) = ConstIntAtom::from_int_atom(a) else {
            acc.multi_excl = true;
            return Some(());
        };
        match ca {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                let (cl, rl) = eval_affine_with_stack::<Self>(&lhs, stack, env)?;
                let (cr, rr) = eval_affine_with_stack::<Self>(&rhs, stack, env)?;
                let coeff = cl.sub(&cr);
                let rhs_val = rr.sub(&rl);
                let eff_op = if negated { neg_cmp_op(op) } else { op };
                match lia_sign_split_bound(&coeff, &rhs_val, eff_op) {
                    LiaSplitBound::Guard(ok) => acc.guard_ok &= ok,
                    LiaSplitBound::Lower(lb) => acc.tighten_lower(lb),
                    LiaSplitBound::Upper(ub) => acc.tighten_upper(ub),
                    LiaSplitBound::Exact(x) => {
                        acc.tighten_lower(x.clone());
                        acc.tighten_upper(x);
                    }
                    LiaSplitBound::Neq(x) => acc.add_excl(x),
                }
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                let (coeff, off) = eval_affine_with_stack::<Self>(&expr, stack, env)?;
                if coeff.is_zero() {
                    let holds = int_congr_holds(&off, &rem, modulus);
                    acc.guard_ok &= if negated { !holds } else { holds };
                } else if negated {
                    acc.multi_excl = true;
                } else {
                    let piece = ExactCrtAcc::from_linear_congr(&coeff, &rem.sub(&off), modulus);
                    acc.congr.merge(piece);
                    if matches!(acc.congr, ExactCrtAcc::Inconsistent) {
                        acc.guard_ok = false;
                    }
                }
            }
        }
        Some(())
    }
}

impl LraHellyMonitorSpec {
    /// Extract a validated `LraHellyMonitorSpec` from `ExR(body)` if and only if
    /// [`classify_lra_online`] returns [`OnlineLraClass::LraHellyWindow`].
    pub fn extract(f: &CoreFormula) -> Option<Self> {
        if !f.is_past_only() || !f.all_intervals_well_formed() || !f.event_guarded_adom() {
            return None;
        }
        let CoreFormula::ExR(body) = f else {
            return None;
        };
        extract_helly_from_body::<LraDomain>(body, true).flatten()
    }

    pub fn window(&self) -> &ExactRat {
        &self.window
    }

    pub fn min_env_len(&self) -> usize {
        self.static_factors
            .iter()
            .chain(self.once_bodies.iter())
            .map(|f| f.min_env_len_at(1))
            .max()
            .unwrap_or(0)
    }

    /// Evaluate all active-domain universal constraints at a single event `(snap, env)`.
    ///
    /// Returns `None` if `snap`/`env` contains malformed rationals, `env` is shorter than
    /// `self.min_env_len()`, or two or more distinct finite exclusions hold simultaneously at this
    /// event while `guard_ok == true`, signaling safe dynamic fallback to `CTRAPlan`.
    pub fn eval_event(&self, snap: &Snapshot, env: &[ExactRat]) -> Option<LraHellyEventEval> {
        if !snap.is_wf()
            || !env.iter().all(crate::trace::exact_rat_is_wf)
            || env.len() < self.min_env_len()
        {
            return None;
        }
        let adom = snap.active_domain_values();
        let mut acc = LraEvalAcc::new();
        eval_helly_factors::<LraDomain>(
            &self.static_factors,
            &self.once_bodies,
            snap,
            &adom,
            env,
            &mut acc,
        )?;
        if !acc.guard_ok {
            return Some(LraHellyEventEval {
                guard_ok: false,
                lower: None,
                upper: None,
                excl: None,
            });
        }
        if acc.multi_excl {
            return None;
        }
        let lower = match acc.lower {
            Some(LowerBound::Finite { val, strict }) => Some((val, strict)),
            _ => None,
        };
        let upper = match acc.upper {
            Some(UpperBound::Finite { val, strict }) => Some((val, strict)),
            _ => None,
        };
        Some(LraHellyEventEval {
            guard_ok: true,
            lower,
            upper,
            excl: acc.excl,
        })
    }
}

impl LiaHellyMonitorSpec {
    /// Extract a validated `LiaHellyMonitorSpec` from `ExZ(body)` if and only if
    /// [`classify_lia_online`] returns [`OnlineLiaClass::LiaHellyWindow`].
    pub fn extract(f: &IntFormula) -> Option<Self> {
        if !f.is_past_only()
            || !f.all_intervals_well_formed()
            || !f.event_guarded_adom()
            || !f.all_moduli_valid()
        {
            return None;
        }
        let IntFormula::ExZ(body) = f else {
            return None;
        };
        extract_helly_from_body::<LiaDomain>(body, true).flatten()
    }

    pub fn window(&self) -> &ExactRat {
        &self.window
    }

    pub fn static_congr(&self) -> Option<(ExactInt, ExactInt)> {
        self.static_congr.clone()
    }

    pub fn min_env_len(&self) -> usize {
        self.static_factors
            .iter()
            .chain(self.once_bodies.iter())
            .map(|f| f.min_env_len_at(1))
            .max()
            .unwrap_or(0)
    }

    /// Evaluate all active-domain universal constraints at a single integer event `(snap, env)`.
    ///
    /// Returns `None` if `env` is shorter than `self.min_env_len()` or two or more distinct integer
    /// exclusions hold simultaneously at this event while `guard_ok == true`, signaling safe dynamic
    /// fallback to `LiaCTRAPlan`.
    pub fn eval_event(&self, snap: &IntSnapshot, env: &[ExactInt]) -> Option<LiaHellyEventEval> {
        if env.len() < self.min_env_len() {
            return None;
        }
        let adom = snap.active_domain_values();
        let mut acc = LiaEvalAcc::new();
        eval_helly_factors::<LiaDomain>(
            &self.static_factors,
            &self.once_bodies,
            snap,
            &adom,
            env,
            &mut acc,
        )?;
        if !acc.guard_ok {
            return Some(LiaHellyEventEval {
                guard_ok: false,
                lower: None,
                upper: None,
                congr: None,
                excl: None,
            });
        }
        if acc.multi_excl {
            return None;
        }
        let Some(congr) = acc.congr.into_pair() else {
            return Some(LiaHellyEventEval {
                guard_ok: false,
                lower: None,
                upper: None,
                congr: None,
                excl: None,
            });
        };
        Some(LiaHellyEventEval {
            guard_ok: true,
            lower: acc.lower.map(|v| (v, false)),
            upper: acc.upper.map(|v| (v, false)),
            congr,
            excl: acc.excl,
        })
    }
}
