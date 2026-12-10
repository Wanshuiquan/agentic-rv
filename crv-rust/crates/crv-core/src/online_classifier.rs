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
// Shared Structural Predicates
// ============================================================================

fn poly_mentions_var(p: &Poly, target: VarId) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            Poly::Const(_) => {}
            Poly::Var(v) => {
                if *v == target {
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

fn poly_mentions_any_below(p: &Poly, bound: VarId) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            Poly::Const(_) => {}
            Poly::Var(v) => {
                if *v < bound {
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

fn core_mentions_var(f: &CoreFormula, target: VarId) -> bool {
    let mut stack = vec![(f, target)];
    while let Some((node, cur_target)) = stack.pop() {
        match node {
            CoreFormula::Atom(a) => {
                if poly_mentions_var(&a.lhs, cur_target) || poly_mentions_var(&a.rhs, cur_target) {
                    return true;
                }
            }
            CoreFormula::Rel { args, .. } => {
                if args.contains(&cur_target) {
                    return true;
                }
            }
            CoreFormula::Tp(v) => {
                if *v == cur_target {
                    return true;
                }
            }
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p) => stack.push((p, cur_target)),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push((q, cur_target));
                stack.push((p, cur_target));
            }
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                if let Some(next_target) = cur_target.checked_add(1) {
                    stack.push((p, next_target));
                }
            }
        }
    }
    false
}

fn core_has_tp(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } => {}
            CoreFormula::Tp(_) => return true,
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExAdom(p)
            | CoreFormula::ExR(p) => stack.push(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    false
}

fn core_has_rel(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(_) | CoreFormula::Tp(_) => {}
            CoreFormula::Rel { .. } => return true,
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExAdom(p)
            | CoreFormula::ExR(p) => stack.push(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    false
}

fn core_has_ex_adom(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::ExAdom(_) => return true,
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExR(p) => stack.push(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    false
}

fn core_has_ex_r(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExAdom(p) => stack.push(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
            CoreFormula::ExR(_) => return true,
        }
    }
    false
}

fn core_has_temporal(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => stack.push(p),
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            CoreFormula::Prev(_, _)
            | CoreFormula::Once(_, _)
            | CoreFormula::Since(_, _, _)
            | CoreFormula::Next(_, _)
            | CoreFormula::Eventually(_, _)
            | CoreFormula::Until(_, _, _) => return true,
        }
    }
    false
}

fn core_all_affine(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(a) => {
                if ConstAffineAtom::from_arith_atom(a).is_none() {
                    return false;
                }
            }
            CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExAdom(p)
            | CoreFormula::ExR(p) => stack.push(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    true
}

/// Check that no outer `ExAdom`/`ExR` bound variable is referenced across a temporal operator.
fn core_check_prop_past(f: &CoreFormula, bound_depth: usize, all_zero_in: &mut bool) -> bool {
    let mut stack = vec![(f, bound_depth)];
    while let Some((node, depth)) = stack.pop() {
        match node {
            CoreFormula::Atom(a) => {
                if ConstAffineAtom::from_arith_atom(a).is_none()
                    || poly_mentions_any_below(&a.lhs, depth)
                    || poly_mentions_any_below(&a.rhs, depth)
                {
                    return false;
                }
            }
            CoreFormula::Rel { args, .. } => {
                if !args.iter().all(|&v| v >= depth) {
                    return false;
                }
            }
            CoreFormula::Tp(v) => {
                if *v < depth {
                    return false;
                }
            }
            CoreFormula::Neg(p) => stack.push((p, depth)),
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push((q, depth));
                stack.push((p, depth));
            }
            CoreFormula::ExAdom(p) => {
                if core_has_temporal(p) || !core_all_affine(p) {
                    return false;
                }
            }
            CoreFormula::ExR(_) => return false,
            CoreFormula::Prev(iv, p) | CoreFormula::Once(iv, p) => {
                if depth > 0 {
                    return false;
                }
                if !iv.contains(&ExactRat::zero()) {
                    *all_zero_in = false;
                }
                stack.push((p, 0));
            }
            CoreFormula::Since(iv, p, q) => {
                if depth > 0 {
                    return false;
                }
                if !iv.contains(&ExactRat::zero()) {
                    *all_zero_in = false;
                }
                stack.push((q, 0));
                stack.push((p, 0));
            }
            CoreFormula::Next(_, _)
            | CoreFormula::Eventually(_, _)
            | CoreFormula::Until(_, _, _) => return false,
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
    if !poly_mentions_var(&a.lhs, target) && !poly_mentions_var(&a.rhs, target) {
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

fn extract_var_const_coeff(e: &crate::compiler::ConstAffineExpr, target: VarId) -> ExactRat {
    use crate::compiler::ConstAffineExpr;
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

fn check_lra_convex_1d(
    f: &CoreFormula,
    target: VarId,
    negated: bool,
    allow_ne: bool,
    allow_positive_ex_adom: bool,
) -> Option<BoundDir> {
    if core_has_temporal(f) || core_has_ex_r(f) {
        return None;
    }
    enum Op<'a> {
        Enter(&'a CoreFormula, VarId, bool),
        ExitMerge,
        ExitExAdom,
    }
    let mut ops = vec![Op::Enter(f, target, negated)];
    let mut vals: Vec<BoundDir> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, cur_target, cur_neg) => match node {
                CoreFormula::Atom(a) => {
                    vals.push(classify_lra_atom_target(a, cur_target, cur_neg, allow_ne)?);
                }
                CoreFormula::Rel { args, .. } => {
                    if args.contains(&cur_target) {
                        return None;
                    }
                    vals.push(BoundDir::None);
                }
                CoreFormula::Tp(v) => {
                    if *v == cur_target {
                        return None;
                    }
                    vals.push(BoundDir::None);
                }
                CoreFormula::Neg(p) => {
                    ops.push(Op::Enter(p, cur_target, !cur_neg));
                }
                CoreFormula::ExAdom(p) => {
                    let next_target = cur_target.checked_add(1)?;
                    if cur_neg {
                        ops.push(Op::Enter(p, next_target, true));
                    } else if !core_mentions_var(p, next_target) {
                        vals.push(BoundDir::None);
                    } else if allow_positive_ex_adom && !allow_ne {
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p, next_target, false));
                    } else {
                        return None;
                    }
                }
                CoreFormula::Conj(p, q) => {
                    if !cur_neg {
                        ops.push(Op::ExitMerge);
                        ops.push(Op::Enter(q, cur_target, false));
                        ops.push(Op::Enter(p, cur_target, false));
                    } else {
                        let m1 = core_mentions_var(p, cur_target);
                        let m2 = core_mentions_var(q, cur_target);
                        match (m1, m2) {
                            (false, _) => ops.push(Op::Enter(q, cur_target, true)),
                            (_, false) => ops.push(Op::Enter(p, cur_target, true)),
                            (true, true) => return None,
                        }
                    }
                }
                CoreFormula::Disj(p, q) => {
                    if cur_neg {
                        ops.push(Op::ExitMerge);
                        ops.push(Op::Enter(q, cur_target, true));
                        ops.push(Op::Enter(p, cur_target, true));
                    } else {
                        let m1 = core_mentions_var(p, cur_target);
                        let m2 = core_mentions_var(q, cur_target);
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

fn collect_conj_refs<'a>(f: &'a CoreFormula, out: &mut Vec<&'a CoreFormula>) {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Conj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            other => out.push(other),
        }
    }
}

fn is_lra_helly_window(body: &CoreFormula) -> bool {
    extract_lra_helly_from_body(body).is_some()
}

/// Statically classify a `CoreFormula` into its optimal online incremental LRA execution tier.
pub fn classify_lra_online(f: &CoreFormula) -> OnlineLraClass {
    if !f.is_past_only() || !f.all_intervals_well_formed() || !f.event_guarded_adom() {
        return OnlineLraClass::GeneralFallback;
    }

    if let CoreFormula::ExR(body) = f {
        if is_lra_helly_window(body) {
            return OnlineLraClass::LraHellyWindow;
        }
        if let CoreFormula::Since(iv, lhs, rhs) = body.as_ref() {
            let d_lhs = check_lra_convex_1d(lhs, 0, false, false, true);
            let d_rhs = check_lra_convex_1d(rhs, 0, false, false, true);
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

    if !core_has_ex_r(f) {
        let mut all_zero_in = true;
        if core_check_prop_past(f, 0, &mut all_zero_in) {
            return if all_zero_in {
                OnlineLraClass::PropSinceZeroIn
            } else {
                OnlineLraClass::PropSinceGeneral
            };
        }
    }

    OnlineLraClass::GeneralFallback
}

// ============================================================================
// LIA Structural Classification (`IntFormula`)
// ============================================================================

fn int_poly_mentions_var(p: &IntPoly, target: VarId) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            IntPoly::Const(_) => {}
            IntPoly::Var(v) => {
                if *v == target {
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

fn int_poly_mentions_any_below(p: &IntPoly, bound: VarId) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            IntPoly::Const(_) => {}
            IntPoly::Var(v) => {
                if *v < bound {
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

fn int_atom_mentions_var(a: &IntArithAtom, target: VarId) -> bool {
    match a {
        IntArithAtom::Cmp { lhs, rhs, .. } => {
            int_poly_mentions_var(lhs, target) || int_poly_mentions_var(rhs, target)
        }
        IntArithAtom::Congr { expr, .. } => int_poly_mentions_var(expr, target),
    }
}

fn int_atom_mentions_any_below(a: &IntArithAtom, bound: VarId) -> bool {
    match a {
        IntArithAtom::Cmp { lhs, rhs, .. } => {
            int_poly_mentions_any_below(lhs, bound) || int_poly_mentions_any_below(rhs, bound)
        }
        IntArithAtom::Congr { expr, .. } => int_poly_mentions_any_below(expr, bound),
    }
}

fn int_mentions_var(f: &IntFormula, target: VarId) -> bool {
    let mut stack = vec![(f, target)];
    while let Some((node, cur_target)) = stack.pop() {
        match node {
            IntFormula::Atom(a) => {
                if int_atom_mentions_var(a, cur_target) {
                    return true;
                }
            }
            IntFormula::Rel { args, .. } => {
                if args.contains(&cur_target) {
                    return true;
                }
            }
            IntFormula::Tp(v) => {
                if *v == cur_target {
                    return true;
                }
            }
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p) => stack.push((p, cur_target)),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => {
                stack.push((q, cur_target));
                stack.push((p, cur_target));
            }
            IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                if let Some(next_target) = cur_target.checked_add(1) {
                    stack.push((p, next_target));
                }
            }
        }
    }
    false
}

fn int_has_tp(f: &IntFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Atom(_) | IntFormula::Rel { .. } => {}
            IntFormula::Tp(_) => return true,
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p)
            | IntFormula::ExAdom(p)
            | IntFormula::ExZ(p) => stack.push(p),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    false
}

fn int_has_rel(f: &IntFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Atom(_) | IntFormula::Tp(_) => {}
            IntFormula::Rel { .. } => return true,
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p)
            | IntFormula::ExAdom(p)
            | IntFormula::ExZ(p) => stack.push(p),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    false
}

fn int_has_ex_adom(f: &IntFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
            IntFormula::ExAdom(_) => return true,
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p)
            | IntFormula::ExZ(p) => stack.push(p),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    false
}

fn int_has_ex_z(f: &IntFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p)
            | IntFormula::ExAdom(p) => stack.push(p),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
            IntFormula::ExZ(_) => return true,
        }
    }
    false
}

fn int_has_temporal(f: &IntFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
            IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => stack.push(p),
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            IntFormula::Prev(_, _)
            | IntFormula::Once(_, _)
            | IntFormula::Since(_, _, _)
            | IntFormula::Next(_, _)
            | IntFormula::Eventually(_, _)
            | IntFormula::Until(_, _, _) => return true,
        }
    }
    false
}

fn int_all_affine(f: &IntFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Atom(a) => {
                if !matches!(ConstIntAtom::from_int_atom(a), Ok(Some(_))) {
                    return false;
                }
            }
            IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p)
            | IntFormula::ExAdom(p)
            | IntFormula::ExZ(p) => stack.push(p),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    true
}

fn int_check_prop_past(f: &IntFormula, bound_depth: usize, all_zero_in: &mut bool) -> bool {
    let mut stack = vec![(f, bound_depth)];
    while let Some((node, depth)) = stack.pop() {
        match node {
            IntFormula::Atom(a) => {
                if !matches!(ConstIntAtom::from_int_atom(a), Ok(Some(_)))
                    || int_atom_mentions_any_below(a, depth)
                {
                    return false;
                }
            }
            IntFormula::Rel { args, .. } => {
                if !args.iter().all(|&v| v >= depth) {
                    return false;
                }
            }
            IntFormula::Tp(v) => {
                if *v < depth {
                    return false;
                }
            }
            IntFormula::Neg(p) => stack.push((p, depth)),
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                stack.push((q, depth));
                stack.push((p, depth));
            }
            IntFormula::ExAdom(p) => {
                if int_has_temporal(p) || !int_all_affine(p) {
                    return false;
                }
            }
            IntFormula::ExZ(_) => return false,
            IntFormula::Prev(iv, p) | IntFormula::Once(iv, p) => {
                if depth > 0 {
                    return false;
                }
                if !iv.contains(&ExactRat::zero()) {
                    *all_zero_in = false;
                }
                stack.push((p, 0));
            }
            IntFormula::Since(iv, p, q) => {
                if depth > 0 {
                    return false;
                }
                if !iv.contains(&ExactRat::zero()) {
                    *all_zero_in = false;
                }
                stack.push((q, 0));
                stack.push((p, 0));
            }
            IntFormula::Next(_, _)
            | IntFormula::Eventually(_, _)
            | IntFormula::Until(_, _, _) => return false,
        }
    }
    true
}

fn check_lia_convex_1d(f: &IntFormula, target: VarId, negated: bool) -> bool {
    if int_has_temporal(f) || int_has_ex_z(f) {
        return false;
    }
    let mut stack = vec![(f, target, negated)];
    while let Some((node, cur_target, cur_neg)) = stack.pop() {
        match node {
            IntFormula::Atom(a) => {
                let Ok(Some(ca)) = ConstIntAtom::from_int_atom(a) else {
                    return false;
                };
                if !int_atom_mentions_var(a, cur_target) {
                    continue;
                }
                match ca {
                    ConstIntAtom::Cmp { .. } => {}
                    ConstIntAtom::Congr { .. } => {
                        if cur_neg {
                            return false;
                        }
                    }
                }
            }
            IntFormula::Rel { args, .. } => {
                if args.contains(&cur_target) {
                    return false;
                }
            }
            IntFormula::Tp(v) => {
                if *v == cur_target {
                    return false;
                }
            }
            IntFormula::Neg(p) => stack.push((p, cur_target, !cur_neg)),
            IntFormula::ExAdom(p) => {
                let Some(next_target) = cur_target.checked_add(1) else {
                    return false;
                };
                if cur_neg {
                    stack.push((p, next_target, true));
                } else if int_mentions_var(p, next_target) {
                    return false;
                }
            }
            IntFormula::Conj(p, q) => {
                if !cur_neg {
                    stack.push((q, cur_target, false));
                    stack.push((p, cur_target, false));
                } else {
                    let m1 = int_mentions_var(p, cur_target);
                    let m2 = int_mentions_var(q, cur_target);
                    match (m1, m2) {
                        (false, _) => stack.push((q, cur_target, true)),
                        (_, false) => stack.push((p, cur_target, true)),
                        (true, true) => return false,
                    }
                }
            }
            IntFormula::Disj(p, q) => {
                if cur_neg {
                    stack.push((q, cur_target, true));
                    stack.push((p, cur_target, true));
                } else {
                    let m1 = int_mentions_var(p, cur_target);
                    let m2 = int_mentions_var(q, cur_target);
                    match (m1, m2) {
                        (false, false) => {}
                        (false, true) => stack.push((q, cur_target, false)),
                        (true, false) => stack.push((p, cur_target, false)),
                        (true, true) => return false,
                    }
                }
            }
            _ => return false,
        }
    }
    true
}

fn collect_int_conj_refs<'a>(f: &'a IntFormula, out: &mut Vec<&'a IntFormula>) {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Conj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            other => out.push(other),
        }
    }
}

fn is_lia_helly_window(body: &IntFormula) -> bool {
    extract_lia_helly_from_body(body).is_some()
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
        if is_lia_helly_window(body) {
            return OnlineLiaClass::LiaHellyWindow;
        }
        return OnlineLiaClass::GeneralFallback;
    }

    if !int_has_ex_z(f) {
        let mut all_zero_in = true;
        if int_check_prop_past(f, 0, &mut all_zero_in) {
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
            let v = match tv {
                TemplateVar::Slot(slot_id) => used_slots
                    .binary_search(slot_id)
                    .ok()
                    .and_then(|pos| slot_vals.get(pos))
                    .and_then(|o| o.clone())?,
                TemplateVar::OuterEnv(idx) => env.get(*idx)?.clone(),
            };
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
    if core_has_temporal(f) || core_has_ex_r(f) {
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
                CoreFormula::Conj(p, q) if !cur_neg => {
                    ops.push(Op::ExitConj(cur_depth));
                    ops.push(Op::Enter(q, false, cur_depth));
                    ops.push(Op::Enter(p, false, cur_depth));
                }
                CoreFormula::Conj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q, true, cur_depth));
                    ops.push(Op::Enter(p, true, cur_depth));
                }
                CoreFormula::Disj(p, q) if cur_neg => {
                    ops.push(Op::ExitConj(cur_depth));
                    ops.push(Op::Enter(q, true, cur_depth));
                    ops.push(Op::Enter(p, true, cur_depth));
                }
                CoreFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q, false, cur_depth));
                    ops.push(Op::Enter(p, false, cur_depth));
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

fn tv_ready_value(
    tv: TemplateVar,
    used_slots: &[usize],
    slots: &[Option<ExactRat>],
    env: &[ExactRat],
) -> Option<ExactRat> {
    match tv {
        TemplateVar::Slot(s) => used_slots
            .binary_search(&s)
            .ok()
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
        TemplateVar::Slot(s) => used_slots
            .binary_search(s)
            .ok()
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
                    for c in &clause.constraints {
                        match c {
                            TupleAtomConstraint::Lower { strict, bound } => {
                                let Some(value) = bound.eval_sparse(used_slots, slots, env) else {
                                    return false;
                                };
                                let b = RuntimeRatBound {
                                    value,
                                    strict: *strict,
                                };
                                lo = Some(match lo {
                                    None => b,
                                    Some(prev) => tighter_lower(prev, b),
                                });
                            }
                            TupleAtomConstraint::Upper { strict, bound } => {
                                let Some(value) = bound.eval_sparse(used_slots, slots, env) else {
                                    return false;
                                };
                                let b = RuntimeRatBound {
                                    value,
                                    strict: *strict,
                                };
                                hi = Some(match hi {
                                    None => b,
                                    Some(prev) => tighter_upper(prev, b),
                                });
                            }
                            TupleAtomConstraint::Eq { bound } => {
                                let Some(v) = bound.eval_sparse(used_slots, slots, env) else {
                                    return false;
                                };
                                let lb = RuntimeRatBound {
                                    value: v.clone(),
                                    strict: false,
                                };
                                let ub = RuntimeRatBound {
                                    value: v,
                                    strict: false,
                                };
                                lo = Some(match lo {
                                    None => lb,
                                    Some(prev) => tighter_lower(prev, lb),
                                });
                                hi = Some(match hi {
                                    None => ub,
                                    Some(prev) => tighter_upper(prev, ub),
                                });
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
                            matches!(tv, TemplateVar::Slot(s) if used_slots
                                .binary_search(s)
                                .ok()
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
            } => {
                for pos in set_positions.drain(..) {
                    if let Some(slot_ref) = slots.get_mut(pos) {
                        *slot_ref = None;
                    }
                }
                while idx < tuples.len() {
                    let tuple = &tuples[idx];
                    if tuple.len() != args.len() {
                        idx += 1;
                        continue;
                    }
                    let mut ok = true;
                    for (&tv, val) in args.iter().zip(tuple.iter()) {
                        match tv {
                            TemplateVar::Slot(s) => {
                                match used_slots
                                    .binary_search(&s)
                                    .ok()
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
                            idx: idx + 1,
                            set_positions,
                        });
                        frames.push(Frame::Enter);
                        break;
                    }
                    for pos in set_positions.drain(..) {
                        if let Some(slot_ref) = slots.get_mut(pos) {
                            *slot_ref = None;
                        }
                    }
                    idx += 1;
                }
            }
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

fn tighter_lower(a: RuntimeRatBound, b: RuntimeRatBound) -> RuntimeRatBound {
    match a.value.cmp(&b.value) {
        Ordering::Greater => a,
        Ordering::Less => b,
        Ordering::Equal => RuntimeRatBound {
            value: a.value,
            strict: a.strict || b.strict,
        },
    }
}

fn tighter_upper(a: RuntimeRatBound, b: RuntimeRatBound) -> RuntimeRatBound {
    match a.value.cmp(&b.value) {
        Ordering::Less => a,
        Ordering::Greater => b,
        Ordering::Equal => RuntimeRatBound {
            value: a.value,
            strict: a.strict || b.strict,
        },
    }
}

fn looser_upper(a: RuntimeRatBound, b: RuntimeRatBound) -> RuntimeRatBound {
    match a.value.cmp(&b.value) {
        Ordering::Greater => a,
        Ordering::Less => b,
        Ordering::Equal => RuntimeRatBound {
            value: a.value,
            strict: a.strict && b.strict,
        },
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
            (Some(u1), Some(u2)) => Some(looser_upper(u1, u2)),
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

fn extract_lra_helly_from_body(body: &CoreFormula) -> Option<LraHellyMonitorSpec> {
    if core_has_tp(body) {
        return None;
    }
    let mut factors = Vec::new();
    collect_conj_refs(body, &mut factors);
    let mut window: Option<ExactRat> = None;
    let mut static_factors = Vec::new();
    let mut once_bodies = Vec::new();

    for factor in factors {
        match factor {
            CoreFormula::Neg(inner) => match inner.as_ref() {
                CoreFormula::Once(iv, once_body) if is_closed_zero_window(iv) => {
                    let RightBound::Finite(w) = &iv.right else {
                        return None;
                    };
                    if let Some(prev_w) = &window {
                        if !w.eq_rat(prev_w) {
                            return None;
                        }
                    } else {
                        window = Some(w.clone());
                    }
                    check_lra_convex_1d(once_body, 0, true, true, false)?;
                    once_bodies.push((**once_body).clone());
                }
                _ => {
                    if core_has_rel(factor)
                        || core_has_ex_adom(factor)
                        || core_has_temporal(factor)
                        || core_has_ex_r(factor)
                    {
                        return None;
                    }
                    check_lra_convex_1d(factor, 0, false, true, false)?;
                    static_factors.push(factor.clone());
                }
            },
            _ => {
                if core_has_rel(factor)
                    || core_has_ex_adom(factor)
                    || core_has_temporal(factor)
                    || core_has_ex_r(factor)
                {
                    return None;
                }
                check_lra_convex_1d(factor, 0, false, true, false)?;
                static_factors.push(factor.clone());
            }
        }
    }

    let window = window?;
    Some(LraHellyMonitorSpec {
        window,
        static_factors,
        once_bodies,
    })
}

fn lra_lookup_val(stack: &[Option<ExactRat>], env: &[ExactRat], v: VarId) -> Option<ExactRat> {
    if v < stack.len() {
        stack[stack.len() - 1 - v].clone()
    } else {
        env.get(v - stack.len()).cloned()
    }
}

fn eval_const_affine_with_stack(
    e: &ConstAffineExpr,
    stack: &[Option<ExactRat>],
    env: &[ExactRat],
) -> Option<(ExactRat, ExactRat)> {
    // Target variable `x` is always at `stack[0]` (`v == stack.len() - 1`).
    let target_v = stack.len() - 1;
    let mut c_acc = ExactRat::zero();
    let mut r_acc = ExactRat::zero();
    let mut ops = vec![(e, ExactRat::one())];
    while let Some((node, scale)) = ops.pop() {
        match node {
            ConstAffineExpr::Const(q) => {
                r_acc = r_acc.add(&scale.mul(q));
            }
            ConstAffineExpr::Var(v) => {
                if *v == target_v {
                    c_acc = c_acc.add(&scale);
                } else {
                    let val = lra_lookup_val(stack, env, *v)?;
                    r_acc = r_acc.add(&scale.mul(&val));
                }
            }
            ConstAffineExpr::Add(a, b) => {
                ops.push((b, scale.clone()));
                ops.push((a, scale));
            }
            ConstAffineExpr::Sub(a, b) => {
                ops.push((b, scale.neg()));
                ops.push((a, scale));
            }
            ConstAffineExpr::Smul(q, a) => {
                ops.push((a, scale.mul(q)));
            }
        }
    }
    Some((c_acc, r_acc))
}

fn eval_target_free_core(
    f: &CoreFormula,
    snap: &Snapshot,
    adom: &[ExactRat],
    stack: &mut Vec<Option<ExactRat>>,
    env: &[ExactRat],
) -> Option<bool> {
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitNeg,
        AfterConjLeft(&'a CoreFormula),
        AfterDisjLeft(&'a CoreFormula),
        ExAdomStep { p: &'a CoreFormula, idx: usize },
    }
    let orig_len = stack.len();
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<bool> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                CoreFormula::Atom(a) => {
                    let Some(ca) = ConstAffineAtom::from_arith_atom(a) else {
                        stack.truncate(orig_len);
                        return Some(false);
                    };
                    let Some((_, l)) = eval_const_affine_with_stack(&ca.lhs, stack, env) else {
                        stack.truncate(orig_len);
                        return None;
                    };
                    let Some((_, r)) = eval_const_affine_with_stack(&ca.rhs, stack, env) else {
                        stack.truncate(orig_len);
                        return None;
                    };
                    vals.push(ca.op.eval_rat(&l, &r));
                }
                CoreFormula::Rel { rel, args } => {
                    let mut tuple = Vec::with_capacity(args.len());
                    let mut ok = true;
                    for &v in args {
                        if v < stack.len() {
                            let Some(val) = stack[stack.len() - 1 - v].clone() else {
                                ok = false;
                                break;
                            };
                            tuple.push(val);
                        } else {
                            let Some(val) = env.get(v - stack.len()).cloned() else {
                                stack.truncate(orig_len);
                                return None;
                            };
                            tuple.push(val);
                        }
                    }
                    vals.push(ok && snap.holds(rel, &tuple));
                }
                CoreFormula::Tp(_) => vals.push(false),
                CoreFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Conj(p, q) => {
                    ops.push(Op::AfterConjLeft(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Disj(p, q) => {
                    ops.push(Op::AfterDisjLeft(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::ExAdom(p) => {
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
        if let Some(prev) = &self.excl {
            if !prev.eq_rat(&x) {
                self.multi_excl = true;
            }
        } else {
            self.excl = Some(x);
        }
    }
}

fn eval_lra_helly_node(
    node: &CoreFormula,
    negated: bool,
    snap: &Snapshot,
    adom: &[ExactRat],
    stack: &mut Vec<Option<ExactRat>>,
    env: &[ExactRat],
    acc: &mut LraEvalAcc,
) -> Option<()> {
    enum Op<'a> {
        Eval(&'a CoreFormula, bool),
        PopStack(usize),
        TupleStep {
            inner: &'a CoreFormula,
            top_conjs: Vec<&'a CoreFormula>,
            base_len: usize,
            extra_slots: usize,
        },
        RelIter {
            inner: &'a CoreFormula,
            top_conjs: Vec<&'a CoreFormula>,
            base_len: usize,
            extra_slots: usize,
            args: &'a [VarId],
            tuples: &'a [Vec<ExactRat>],
            idx: usize,
            set_positions: Vec<usize>,
        },
        AdomIter {
            inner: &'a CoreFormula,
            top_conjs: Vec<&'a CoreFormula>,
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
                if !acc.guard_ok || acc.multi_excl {
                    continue;
                }
                let target_v = stack.len() - 1;
                match cur_node {
                    CoreFormula::Atom(a) => {
                        let Some(ca) = ConstAffineAtom::from_arith_atom(a) else {
                            acc.multi_excl = true;
                            continue;
                        };
                        let (cl, rl) = eval_const_affine_with_stack(&ca.lhs, stack, env)?;
                        let (cr, rr) = eval_const_affine_with_stack(&ca.rhs, stack, env)?;
                        let coeff = cl.sub(&cr);
                        let rhs = rr.sub(&rl);
                        let eff_op = if cur_neg { neg_cmp_op(ca.op) } else { ca.op };
                        match sign_split_bound(&coeff, &rhs, eff_op) {
                            SignSplitBound::Guard(ok) => {
                                acc.guard_ok &= ok;
                            }
                            SignSplitBound::Bound { op, threshold } => match op {
                                CmpOp::Gt => acc.tighten_lower(LowerBound::Finite {
                                    val: threshold,
                                    strict: true,
                                }),
                                CmpOp::Ge => acc.tighten_lower(LowerBound::Finite {
                                    val: threshold,
                                    strict: false,
                                }),
                                CmpOp::Lt => acc.tighten_upper(UpperBound::Finite {
                                    val: threshold,
                                    strict: true,
                                }),
                                CmpOp::Le => acc.tighten_upper(UpperBound::Finite {
                                    val: threshold,
                                    strict: false,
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
                    }
                    CoreFormula::Rel { .. } => {
                        let holds = eval_target_free_core(cur_node, snap, adom, stack, env)?;
                        let ok = if cur_neg { !holds } else { holds };
                        acc.guard_ok &= ok;
                    }
                    CoreFormula::Neg(p) => ops.push(Op::Eval(p, !cur_neg)),
                    CoreFormula::Conj(p, q) if !cur_neg => {
                        ops.push(Op::Eval(q, false));
                        ops.push(Op::Eval(p, false));
                    }
                    CoreFormula::Conj(p, q) => {
                        let m1 = core_mentions_var(p, target_v);
                        let m2 = core_mentions_var(q, target_v);
                        match (m1, m2) {
                            (false, false) => {
                                let ok = !(eval_target_free_core(p, snap, adom, stack, env)?
                                    && eval_target_free_core(q, snap, adom, stack, env)?);
                                acc.guard_ok &= ok;
                            }
                            (false, true) => {
                                if eval_target_free_core(p, snap, adom, stack, env)? {
                                    ops.push(Op::Eval(q, true));
                                }
                            }
                            (true, false) => {
                                if eval_target_free_core(q, snap, adom, stack, env)? {
                                    ops.push(Op::Eval(p, true));
                                }
                            }
                            (true, true) => acc.multi_excl = true,
                        }
                    }
                    CoreFormula::Disj(p, q) if cur_neg => {
                        ops.push(Op::Eval(q, true));
                        ops.push(Op::Eval(p, true));
                    }
                    CoreFormula::Disj(p, q) => {
                        let m1 = core_mentions_var(p, target_v);
                        let m2 = core_mentions_var(q, target_v);
                        match (m1, m2) {
                            (false, false) => {
                                let ok = eval_target_free_core(p, snap, adom, stack, env)?
                                    || eval_target_free_core(q, snap, adom, stack, env)?;
                                acc.guard_ok &= ok;
                            }
                            (false, true) => {
                                if !eval_target_free_core(p, snap, adom, stack, env)? {
                                    ops.push(Op::Eval(q, false));
                                }
                            }
                            (true, false) => {
                                if !eval_target_free_core(q, snap, adom, stack, env)? {
                                    ops.push(Op::Eval(p, false));
                                }
                            }
                            (true, true) => acc.multi_excl = true,
                        }
                    }
                    CoreFormula::ExAdom(p) => {
                        let Some(next_target) = target_v.checked_add(1) else {
                            acc.multi_excl = true;
                            continue;
                        };
                        if !core_mentions_var(p, next_target) {
                            let inner_ok =
                                eval_target_free_core(cur_node, snap, adom, stack, env)?;
                            let ok = if cur_neg { !inner_ok } else { inner_ok };
                            acc.guard_ok &= ok;
                            continue;
                        }
                        if !cur_neg {
                            acc.multi_excl = true;
                            continue;
                        }
                        let mut inner: &CoreFormula = p.as_ref();
                        let mut extra_slots: usize = 1;
                        while let CoreFormula::ExAdom(next) = inner {
                            extra_slots += 1;
                            inner = next.as_ref();
                        }
                        let base_len = stack.len();
                        for _ in 0..extra_slots {
                            stack.push(None);
                        }
                        let mut top_conjs = Vec::new();
                        collect_conj_refs(inner, &mut top_conjs);
                        ops.push(Op::PopStack(extra_slots));
                        ops.push(Op::TupleStep {
                            inner,
                            top_conjs,
                            base_len,
                            extra_slots,
                        });
                    }
                    _ => acc.multi_excl = true,
                }
            }
            Op::PopStack(count) => {
                for _ in 0..count {
                    stack.pop();
                }
            }
            Op::TupleStep {
                inner,
                top_conjs,
                base_len,
                extra_slots,
            } => {
                if !acc.guard_ok || acc.multi_excl {
                    continue;
                }
                let full_len = base_len + extra_slots;
                let first_unbound = (base_len..full_len).find(|&idx| stack[idx].is_none());
                let Some(fallback_idx) = first_unbound else {
                    ops.push(Op::Eval(inner, true));
                    continue;
                };
                let mut matched_rel: Option<(&[VarId], &[Vec<ExactRat>])> = None;
                for &c in &top_conjs {
                    if let CoreFormula::Rel { rel, args } = c {
                        let binds_unbound = args.iter().any(|&v| {
                            v < full_len
                                && full_len - 1 - v >= base_len
                                && stack[full_len - 1 - v].is_none()
                        });
                        if binds_unbound {
                            matched_rel = Some((args.as_slice(), snap.tuples_for(rel)));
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
            } => {
                for pos in set_positions.drain(..) {
                    stack[pos] = None;
                }
                if !acc.guard_ok || acc.multi_excl {
                    continue;
                }
                let full_len = base_len + extra_slots;
                while idx < tuples.len() {
                    let tuple = &tuples[idx];
                    if tuple.len() != args.len() {
                        idx += 1;
                        continue;
                    }
                    let mut ok = true;
                    for (&v, val) in args.iter().zip(tuple.iter()) {
                        if v < full_len {
                            let s_idx = full_len - 1 - v;
                            if s_idx == 0 {
                                ok = false;
                                break;
                            }
                            if let Some(existing) = &stack[s_idx] {
                                if !existing.eq_rat(val) {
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
                            if !ev.eq_rat(val) {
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
                            idx: idx + 1,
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
                    for pos in set_positions.drain(..) {
                        stack[pos] = None;
                    }
                    idx += 1;
                }
            }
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
                if !acc.guard_ok || acc.multi_excl {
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
        extract_lra_helly_from_body(body)
    }

    pub fn window(&self) -> &ExactRat {
        &self.window
    }

    pub fn min_env_len(&self) -> usize {
        let mut req = 0usize;
        for sf in &self.static_factors {
            req = req.max(sf.min_env_len_at(1));
        }
        for ob in &self.once_bodies {
            req = req.max(ob.min_env_len_at(1));
        }
        req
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
        let mut stack = vec![None];
        let mut acc = LraEvalAcc::new();
        for sf in &self.static_factors {
            eval_lra_helly_node(sf, false, snap, &adom, &mut stack, env, &mut acc)?;
        }
        for ob in &self.once_bodies {
            eval_lra_helly_node(ob, true, snap, &adom, &mut stack, env, &mut acc)?;
        }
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

// ----------------------------------------------------------------------------
// `LiaHellyMonitorSpec` (`IntFormula` -> `LiaHellyDeque`)
// ----------------------------------------------------------------------------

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

#[derive(Debug, Clone, PartialEq, Eq)]
enum ExactCrtAcc {
    Any,
    Mod { m: ExactInt, r: ExactInt },
    Inconsistent,
}

impl ExactCrtAcc {
    fn from_linear_congr(
        coeff: &ExactInt,
        rhs: &ExactInt,
        modulus: usize,
    ) -> Self {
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

fn int_poly_mentions_any_above(p: &IntPoly, min_excluded: VarId) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            IntPoly::Const(_) => {}
            IntPoly::Var(v) => {
                if *v >= min_excluded {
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

fn eval_const_int_affine_with_stack(
    e: &ConstIntAffineExpr,
    stack: &[Option<ExactInt>],
    env: &[ExactInt],
) -> Option<(ExactInt, ExactInt)> {
    let target_v = stack.len() - 1;
    let mut c_acc = ExactInt::zero();
    let mut r_acc = ExactInt::zero();
    let mut ops = vec![(e, ExactInt::one())];
    while let Some((node, scale)) = ops.pop() {
        match node {
            ConstIntAffineExpr::Const(c) => {
                r_acc = r_acc.add(&scale.mul(c));
            }
            ConstIntAffineExpr::Var(v) => {
                if *v == target_v {
                    c_acc = c_acc.add(&scale);
                } else {
                    let val = lia_lookup_val(stack, env, *v)?;
                    r_acc = r_acc.add(&scale.mul(&val));
                }
            }
            ConstIntAffineExpr::Add(a, b) => {
                ops.push((b, scale.clone()));
                ops.push((a, scale));
            }
            ConstIntAffineExpr::Sub(a, b) => {
                ops.push((b, scale.neg()));
                ops.push((a, scale));
            }
            ConstIntAffineExpr::Smul(q, a) => {
                ops.push((a, scale.mul(q)));
            }
        }
    }
    Some((c_acc, r_acc))
}

fn lia_lookup_val(stack: &[Option<ExactInt>], env: &[ExactInt], v: VarId) -> Option<ExactInt> {
    if v < stack.len() {
        stack[stack.len() - 1 - v].clone()
    } else {
        env.get(v - stack.len()).cloned()
    }
}

fn extract_lia_helly_from_body(body: &IntFormula) -> Option<LiaHellyMonitorSpec> {
    if int_has_tp(body) {
        return None;
    }
    let mut factors = Vec::new();
    collect_int_conj_refs(body, &mut factors);
    let mut window: Option<ExactRat> = None;
    let mut static_crt = ExactCrtAcc::Any;
    let mut static_factors = Vec::new();
    let mut once_bodies = Vec::new();

    for factor in factors {
        match factor {
            IntFormula::Neg(inner) => match inner.as_ref() {
                IntFormula::Once(iv, once_body) if is_closed_zero_window(iv) => {
                    let RightBound::Finite(w) = &iv.right else {
                        return None;
                    };
                    if let Some(prev_w) = &window {
                        if !w.eq_rat(prev_w) {
                            return None;
                        }
                    } else {
                        window = Some(w.clone());
                    }
                    if !check_lia_convex_1d(once_body, 0, true) {
                        return None;
                    }
                    once_bodies.push((**once_body).clone());
                }
                _ => {
                    if int_has_rel(factor)
                        || int_has_ex_adom(factor)
                        || int_has_temporal(factor)
                        || int_has_ex_z(factor)
                    {
                        return None;
                    }
                    if !check_lia_convex_1d(factor, 0, false) {
                        return None;
                    }
                    static_factors.push(factor.clone());
                }
            },
            IntFormula::Atom(IntArithAtom::Congr { expr, modulus, rem })
                if *modulus > 0 && !int_poly_mentions_any_above(expr, 1) =>
            {
                let Ok(Some(ConstIntAtom::Congr { expr: ce, .. })) =
                    ConstIntAtom::from_int_atom(&IntArithAtom::Congr {
                        expr: expr.clone(),
                        modulus: *modulus,
                        rem: rem.clone(),
                    })
                else {
                    return None;
                };
                let dummy_stack = vec![None];
                let (c, r_off) = eval_const_int_affine_with_stack(&ce, &dummy_stack, &[])?;
                let piece = ExactCrtAcc::from_linear_congr(&c, &rem.sub(&r_off), *modulus);
                static_crt.merge(piece);
                if matches!(static_crt, ExactCrtAcc::Inconsistent) {
                    return None;
                }
            }
            _ => {
                if int_has_rel(factor)
                    || int_has_ex_adom(factor)
                    || int_has_temporal(factor)
                    || int_has_ex_z(factor)
                {
                    return None;
                }
                if !check_lia_convex_1d(factor, 0, false) {
                    return None;
                }
                static_factors.push(factor.clone());
            }
        }
    }

    let window = window?;
    let static_congr = match static_crt {
        ExactCrtAcc::Any => None,
        ExactCrtAcc::Mod { m, r } => Some((m, r)),
        ExactCrtAcc::Inconsistent => return None,
    };
    Some(LiaHellyMonitorSpec {
        window,
        static_congr,
        static_factors,
        once_bodies,
    })
}

fn eval_target_free_int(
    f: &IntFormula,
    snap: &IntSnapshot,
    adom: &[ExactInt],
    stack: &mut Vec<Option<ExactInt>>,
    env: &[ExactInt],
) -> Option<bool> {
    enum Op<'a> {
        Enter(&'a IntFormula),
        ExitNeg,
        AfterConjLeft(&'a IntFormula),
        AfterDisjLeft(&'a IntFormula),
        ExAdomStep { p: &'a IntFormula, idx: usize },
    }
    let orig_len = stack.len();
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<bool> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntFormula::Atom(a) => {
                    let Ok(Some(ca)) = ConstIntAtom::from_int_atom(a) else {
                        stack.truncate(orig_len);
                        return Some(false);
                    };
                    let b = match ca {
                        ConstIntAtom::Cmp { op, lhs, rhs } => {
                            let Some((_, l)) = eval_const_int_affine_with_stack(&lhs, stack, env)
                            else {
                                stack.truncate(orig_len);
                                return None;
                            };
                            let Some((_, r)) = eval_const_int_affine_with_stack(&rhs, stack, env)
                            else {
                                stack.truncate(orig_len);
                                return None;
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
                            let Some((_, val)) =
                                eval_const_int_affine_with_stack(&expr, stack, env)
                            else {
                                stack.truncate(orig_len);
                                return None;
                            };
                            let m = ExactInt::from_usize(modulus);
                            let (_, diff_rem) = val.sub(&rem).div_rem_euclid_pos(&m);
                            diff_rem.is_zero()
                        }
                    };
                    vals.push(b);
                }
                IntFormula::Rel { rel, args } => {
                    let mut tuple = Vec::with_capacity(args.len());
                    let mut ok = true;
                    for &v in args {
                        if v < stack.len() {
                            let Some(val) = stack[stack.len() - 1 - v].clone() else {
                                ok = false;
                                break;
                            };
                            tuple.push(val);
                        } else {
                            let Some(val) = env.get(v - stack.len()).cloned() else {
                                stack.truncate(orig_len);
                                return None;
                            };
                            tuple.push(val);
                        }
                    }
                    vals.push(ok && snap.holds(rel, &tuple));
                }
                IntFormula::Tp(_) => vals.push(false),
                IntFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                IntFormula::Conj(p, q) => {
                    ops.push(Op::AfterConjLeft(q));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Disj(p, q) => {
                    ops.push(Op::AfterDisjLeft(q));
                    ops.push(Op::Enter(p));
                }
                IntFormula::ExAdom(p) => {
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
            Some(prev) => {
                if prev.lt_int(&lb) {
                    lb
                } else {
                    prev
                }
            }
        });
    }

    fn tighten_upper(&mut self, ub: ExactInt) {
        self.upper = Some(match self.upper.take() {
            None => ub,
            Some(prev) => {
                if ub.lt_int(&prev) {
                    ub
                } else {
                    prev
                }
            }
        });
    }

    fn add_excl(&mut self, x: ExactInt) {
        if let Some(prev) = &self.excl {
            if !prev.eq_int(&x) {
                self.multi_excl = true;
            }
        } else {
            self.excl = Some(x);
        }
    }
}

fn eval_lia_helly_node(
    node: &IntFormula,
    negated: bool,
    snap: &IntSnapshot,
    adom: &[ExactInt],
    stack: &mut Vec<Option<ExactInt>>,
    env: &[ExactInt],
    acc: &mut LiaEvalAcc,
) -> Option<()> {
    enum Op<'a> {
        Eval(&'a IntFormula, bool),
        PopStack(usize),
        TupleStep {
            inner: &'a IntFormula,
            top_conjs: Vec<&'a IntFormula>,
            base_len: usize,
            extra_slots: usize,
        },
        RelIter {
            inner: &'a IntFormula,
            top_conjs: Vec<&'a IntFormula>,
            base_len: usize,
            extra_slots: usize,
            args: &'a [VarId],
            tuples: &'a [Vec<ExactInt>],
            idx: usize,
            set_positions: Vec<usize>,
        },
        AdomIter {
            inner: &'a IntFormula,
            top_conjs: Vec<&'a IntFormula>,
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
                if !acc.guard_ok || acc.multi_excl {
                    continue;
                }
                let target_v = stack.len() - 1;
                match cur_node {
                    IntFormula::Atom(a) => {
                        let Ok(Some(ca)) = ConstIntAtom::from_int_atom(a) else {
                            acc.multi_excl = true;
                            continue;
                        };
                        match ca {
                            ConstIntAtom::Cmp { op, lhs, rhs } => {
                                let (cl, rl) = eval_const_int_affine_with_stack(&lhs, stack, env)?;
                                let (cr, rr) = eval_const_int_affine_with_stack(&rhs, stack, env)?;
                                let coeff = cl.sub(&cr);
                                let rhs_val = rr.sub(&rl);
                                let eff_op = if cur_neg { neg_cmp_op(op) } else { op };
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
                                let (coeff, off) =
                                    eval_const_int_affine_with_stack(&expr, stack, env)?;
                                if coeff.is_zero() {
                                    let m = ExactInt::from_usize(modulus);
                                    let (_, diff_rem) = off.sub(&rem).div_rem_euclid_pos(&m);
                                    let holds = diff_rem.is_zero();
                                    acc.guard_ok &= if cur_neg { !holds } else { holds };
                                } else if cur_neg {
                                    acc.multi_excl = true;
                                } else {
                                    let piece = ExactCrtAcc::from_linear_congr(
                                        &coeff,
                                        &rem.sub(&off),
                                        modulus,
                                    );
                                    acc.congr.merge(piece);
                                    if matches!(acc.congr, ExactCrtAcc::Inconsistent) {
                                        acc.guard_ok = false;
                                    }
                                }
                            }
                        }
                    }
                    IntFormula::Rel { .. } => {
                        let holds = eval_target_free_int(cur_node, snap, adom, stack, env)?;
                        let ok = if cur_neg { !holds } else { holds };
                        acc.guard_ok &= ok;
                    }
                    IntFormula::Neg(p) => ops.push(Op::Eval(p, !cur_neg)),
                    IntFormula::Conj(p, q) if !cur_neg => {
                        ops.push(Op::Eval(q, false));
                        ops.push(Op::Eval(p, false));
                    }
                    IntFormula::Conj(p, q) => {
                        let m1 = int_mentions_var(p, target_v);
                        let m2 = int_mentions_var(q, target_v);
                        match (m1, m2) {
                            (false, false) => {
                                let ok = !(eval_target_free_int(p, snap, adom, stack, env)?
                                    && eval_target_free_int(q, snap, adom, stack, env)?);
                                acc.guard_ok &= ok;
                            }
                            (false, true) => {
                                if eval_target_free_int(p, snap, adom, stack, env)? {
                                    ops.push(Op::Eval(q, true));
                                }
                            }
                            (true, false) => {
                                if eval_target_free_int(q, snap, adom, stack, env)? {
                                    ops.push(Op::Eval(p, true));
                                }
                            }
                            (true, true) => acc.multi_excl = true,
                        }
                    }
                    IntFormula::Disj(p, q) if cur_neg => {
                        ops.push(Op::Eval(q, true));
                        ops.push(Op::Eval(p, true));
                    }
                    IntFormula::Disj(p, q) => {
                        let m1 = int_mentions_var(p, target_v);
                        let m2 = int_mentions_var(q, target_v);
                        match (m1, m2) {
                            (false, false) => {
                                let ok = eval_target_free_int(p, snap, adom, stack, env)?
                                    || eval_target_free_int(q, snap, adom, stack, env)?;
                                acc.guard_ok &= ok;
                            }
                            (false, true) => {
                                if !eval_target_free_int(p, snap, adom, stack, env)? {
                                    ops.push(Op::Eval(q, false));
                                }
                            }
                            (true, false) => {
                                if !eval_target_free_int(q, snap, adom, stack, env)? {
                                    ops.push(Op::Eval(p, false));
                                }
                            }
                            (true, true) => acc.multi_excl = true,
                        }
                    }
                    IntFormula::ExAdom(p) => {
                        let Some(next_target) = target_v.checked_add(1) else {
                            acc.multi_excl = true;
                            continue;
                        };
                        if !int_mentions_var(p, next_target) {
                            let inner_ok =
                                eval_target_free_int(cur_node, snap, adom, stack, env)?;
                            let ok = if cur_neg { !inner_ok } else { inner_ok };
                            acc.guard_ok &= ok;
                            continue;
                        }
                        if !cur_neg {
                            acc.multi_excl = true;
                            continue;
                        }
                        let mut inner: &IntFormula = p.as_ref();
                        let mut extra_slots: usize = 1;
                        while let IntFormula::ExAdom(next) = inner {
                            extra_slots += 1;
                            inner = next.as_ref();
                        }
                        let base_len = stack.len();
                        for _ in 0..extra_slots {
                            stack.push(None);
                        }
                        let mut top_conjs = Vec::new();
                        collect_int_conj_refs(inner, &mut top_conjs);
                        ops.push(Op::PopStack(extra_slots));
                        ops.push(Op::TupleStep {
                            inner,
                            top_conjs,
                            base_len,
                            extra_slots,
                        });
                    }
                    _ => acc.multi_excl = true,
                }
            }
            Op::PopStack(count) => {
                for _ in 0..count {
                    stack.pop();
                }
            }
            Op::TupleStep {
                inner,
                top_conjs,
                base_len,
                extra_slots,
            } => {
                if !acc.guard_ok || acc.multi_excl {
                    continue;
                }
                let full_len = base_len + extra_slots;
                let first_unbound = (base_len..full_len).find(|&idx| stack[idx].is_none());
                let Some(fallback_idx) = first_unbound else {
                    ops.push(Op::Eval(inner, true));
                    continue;
                };
                let mut matched_rel: Option<(&[VarId], &[Vec<ExactInt>])> = None;
                for &c in &top_conjs {
                    if let IntFormula::Rel { rel, args } = c {
                        let binds_unbound = args.iter().any(|&v| {
                            v < full_len
                                && full_len - 1 - v >= base_len
                                && stack[full_len - 1 - v].is_none()
                        });
                        if binds_unbound {
                            matched_rel = Some((args.as_slice(), snap.tuples_for(rel)));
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
            } => {
                for pos in set_positions.drain(..) {
                    stack[pos] = None;
                }
                if !acc.guard_ok || acc.multi_excl {
                    continue;
                }
                let full_len = base_len + extra_slots;
                while idx < tuples.len() {
                    let tuple = &tuples[idx];
                    if tuple.len() != args.len() {
                        idx += 1;
                        continue;
                    }
                    let mut ok = true;
                    for (&v, val) in args.iter().zip(tuple.iter()) {
                        if v < full_len {
                            let s_idx = full_len - 1 - v;
                            if s_idx == 0 {
                                ok = false;
                                break;
                            }
                            if let Some(existing) = &stack[s_idx] {
                                if !existing.eq_int(val) {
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
                            if !ev.eq_int(val) {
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
                            idx: idx + 1,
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
                    for pos in set_positions.drain(..) {
                        stack[pos] = None;
                    }
                    idx += 1;
                }
            }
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
                if !acc.guard_ok || acc.multi_excl {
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
        extract_lia_helly_from_body(body)
    }

    pub fn window(&self) -> &ExactRat {
        &self.window
    }

    pub fn static_congr(&self) -> Option<(ExactInt, ExactInt)> {
        self.static_congr.clone()
    }

    pub fn min_env_len(&self) -> usize {
        let mut req = 0usize;
        for sf in &self.static_factors {
            req = req.max(sf.min_env_len_at(1));
        }
        for ob in &self.once_bodies {
            req = req.max(ob.min_env_len_at(1));
        }
        req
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
        let mut stack = vec![None];
        let mut acc = LiaEvalAcc::new();
        for sf in &self.static_factors {
            eval_lia_helly_node(sf, false, snap, &adom, &mut stack, env, &mut acc)?;
        }
        for ob in &self.once_bodies {
            eval_lia_helly_node(ob, true, snap, &adom, &mut stack, env, &mut acc)?;
        }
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
        let congr = match acc.congr {
            ExactCrtAcc::Any => None,
            ExactCrtAcc::Mod { m, r } => Some((m, r)),
            ExactCrtAcc::Inconsistent => {
                return Some(LiaHellyEventEval {
                    guard_ok: false,
                    lower: None,
                    upper: None,
                    congr: None,
                    excl: None,
                });
            }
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
