//! Certified relational-algebra optimizations for `SqlPlanMode::Optimized` (never used in `Reference`):
//! - Layer 2: General 1D convex interval + point-exclusion (+ integer congruence) past-window collapse
//!   for top-level `ExR` (incl. even-square bijection `w = r^2`) and `ExZ` in `ScaledHugeInt`.
//! - Layer 3: General 1D half-line `ExR(Since(I, p(z), q(z)))` window collapse in `ScaledHugeInt`.
//!   (Both fall back cleanly to Layer 1 relation-guarded `ExAdom^k` fusion in `lowering.rs` whenever
//!   a formula does not match or any `BigInt` intermediate bound exceeds `i128::MAX`.)

use std::collections::HashMap;

use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IntArithAtom, IntFormula, IntPoly, Interval,
    Poly, RightBound,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use crate::arith::{
    IntArithPlan, OptTraceStats, RealArithPlan, bigint_pow_bounded, check_int_poly_bound,
    gcd_bigint, hugeint_lit_big, i128_max_bigint, lcm_bigint, render_int_poly_scaled_with,
    render_real_poly_scaled_with, scale_rat_exact,
};
use crate::ra::RelSymbolTable;

// ============================================================================
// Shared AST helpers
// ============================================================================

fn flatten_core_conj<'a>(f: &'a CoreFormula, out: &mut Vec<&'a CoreFormula>) {
    let mut stack = vec![f];
    while let Some(n) = stack.pop() {
        match n {
            CoreFormula::Conj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            other => out.push(other),
        }
    }
}

fn flatten_int_conj<'a>(f: &'a IntFormula, out: &mut Vec<&'a IntFormula>) {
    let mut stack = vec![f];
    while let Some(n) = stack.pop() {
        match n {
            IntFormula::Conj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            other => out.push(other),
        }
    }
}

fn strip_core_ex_adom<'a>(mut f: &'a CoreFormula) -> (usize, &'a CoreFormula) {
    let mut k = 0usize;
    while let CoreFormula::ExAdom(inner) = f {
        k += 1;
        f = inner;
    }
    (k, f)
}

fn strip_int_ex_adom<'a>(mut f: &'a IntFormula) -> (usize, &'a IntFormula) {
    let mut k = 0usize;
    while let IntFormula::ExAdom(inner) = f {
        k += 1;
        f = inner;
    }
    (k, f)
}

fn poly_to_const_rat(p: &Poly) -> Option<BigRational> {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd,
        ExitSub,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<BigRational> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(n) => match n {
                Poly::Const(q) => vals.push(q.to_big_rational()),
                Poly::Var(_) => return None,
                Poly::Add(a, b) => {
                    ops.push(Op::ExitAdd);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Sub(a, b) => {
                    ops.push(Op::ExitSub);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Mul(a, b) => {
                    ops.push(Op::ExitMul);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitAdd => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a + b);
            }
            Op::ExitSub => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a - b);
            }
            Op::ExitMul => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a * b);
            }
        }
    }
    vals.pop()
}

/// Decompose `p` as `coeff * Var(target) + rest`, returning `None` if nonlinear in `target`.
fn split_linear_poly(p: &Poly, target: usize) -> Option<(BigRational, Poly)> {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd,
        ExitSub,
        ExitMul(&'a Poly, &'a Poly),
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<(BigRational, Poly, bool)> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(q) => vals.push((BigRational::zero(), Poly::Const(q.clone()), false)),
                Poly::Var(v) if *v == target => {
                    vals.push((BigRational::one(), Poly::Const(ExactRat::zero()), true));
                }
                Poly::Var(v) => vals.push((BigRational::zero(), Poly::Var(*v), false)),
                Poly::Add(a, b) => {
                    ops.push(Op::ExitAdd);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Sub(a, b) => {
                    ops.push(Op::ExitSub);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Mul(a, b) => {
                    ops.push(Op::ExitMul(a, b));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitAdd => {
                let (cb, rb, mb) = vals.pop()?;
                let (ca, ra, ma) = vals.pop()?;
                let rest = match (is_zero_poly(&ra), is_zero_poly(&rb)) {
                    (true, _) => rb,
                    (_, true) => ra,
                    _ => Poly::Add(Box::new(ra), Box::new(rb)),
                };
                vals.push((ca + cb, rest, ma || mb));
            }
            Op::ExitSub => {
                let (cb, rb, mb) = vals.pop()?;
                let (ca, ra, ma) = vals.pop()?;
                let rest = if is_zero_poly(&rb) {
                    ra
                } else {
                    Poly::Sub(Box::new(ra), Box::new(rb))
                };
                vals.push((ca - cb, rest, ma || mb));
            }
            Op::ExitMul(a, b) => {
                let (cb, rb, mb) = vals.pop()?;
                let (ca, ra, ma) = vals.pop()?;
                match (ma, mb) {
                    (false, false) => vals.push((
                        BigRational::zero(),
                        Poly::Mul(Box::new(a.clone()), Box::new(b.clone())),
                        false,
                    )),
                    (true, false) => {
                        let k = poly_to_const_rat(b)?;
                        vals.push((ca * &k, Poly::Mul(Box::new(ra), Box::new(b.clone())), true));
                    }
                    (false, true) => {
                        let k = poly_to_const_rat(a)?;
                        vals.push((cb * &k, Poly::Mul(Box::new(a.clone()), Box::new(rb)), true));
                    }
                    (true, true) => return None,
                }
            }
        }
    }
    let (coeff, rest, _) = vals.pop()?;
    Some((coeff, rest))
}

fn is_zero_poly(p: &Poly) -> bool {
    matches!(p, Poly::Const(q) if q.is_zero())
}

fn is_zero_int_poly(p: &IntPoly) -> bool {
    matches!(p, IntPoly::Const(c) if c.is_zero())
}

fn int_poly_to_const(p: &IntPoly) -> Option<BigInt> {
    enum Op<'a> {
        Enter(&'a IntPoly),
        ExitAdd,
        ExitSub,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<BigInt> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(n) => match n {
                IntPoly::Const(c) => vals.push(c.to_bigint()),
                IntPoly::Var(_) => return None,
                IntPoly::Add(a, b) => {
                    ops.push(Op::ExitAdd);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Sub(a, b) => {
                    ops.push(Op::ExitSub);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Mul(a, b) => {
                    ops.push(Op::ExitMul);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitAdd => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a + b);
            }
            Op::ExitSub => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a - b);
            }
            Op::ExitMul => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a * b);
            }
        }
    }
    vals.pop()
}

/// Decompose integer `p` as `coeff * Var(target) + rest`.
fn split_linear_int_poly(p: &IntPoly, target: usize) -> Option<(BigInt, IntPoly)> {
    enum Op<'a> {
        Enter(&'a IntPoly),
        ExitAdd,
        ExitSub,
        ExitMul(&'a IntPoly, &'a IntPoly),
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<(BigInt, IntPoly, bool)> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntPoly::Const(c) => vals.push((BigInt::zero(), IntPoly::Const(c.clone()), false)),
                IntPoly::Var(v) if *v == target => {
                    vals.push((BigInt::one(), IntPoly::Const(ExactInt::zero()), true));
                }
                IntPoly::Var(v) => vals.push((BigInt::zero(), IntPoly::Var(*v), false)),
                IntPoly::Add(a, b) => {
                    ops.push(Op::ExitAdd);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Sub(a, b) => {
                    ops.push(Op::ExitSub);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Mul(a, b) => {
                    ops.push(Op::ExitMul(a, b));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitAdd => {
                let (cb, rb, mb) = vals.pop()?;
                let (ca, ra, ma) = vals.pop()?;
                let rest = match (is_zero_int_poly(&ra), is_zero_int_poly(&rb)) {
                    (true, _) => rb,
                    (_, true) => ra,
                    _ => IntPoly::Add(Box::new(ra), Box::new(rb)),
                };
                vals.push((ca + cb, rest, ma || mb));
            }
            Op::ExitSub => {
                let (cb, rb, mb) = vals.pop()?;
                let (ca, ra, ma) = vals.pop()?;
                let rest = if is_zero_int_poly(&rb) {
                    ra
                } else {
                    IntPoly::Sub(Box::new(ra), Box::new(rb))
                };
                vals.push((ca - cb, rest, ma || mb));
            }
            Op::ExitMul(a, b) => {
                let (cb, rb, mb) = vals.pop()?;
                let (ca, ra, ma) = vals.pop()?;
                match (ma, mb) {
                    (false, false) => vals.push((
                        BigInt::zero(),
                        IntPoly::Mul(Box::new(a.clone()), Box::new(b.clone())),
                        false,
                    )),
                    (true, false) => {
                        let k = int_poly_to_const(b)?;
                        vals.push((ca * &k, IntPoly::Mul(Box::new(ra), Box::new(b.clone())), true));
                    }
                    (false, true) => {
                        let k = int_poly_to_const(a)?;
                        vals.push((cb * &k, IntPoly::Mul(Box::new(a.clone()), Box::new(rb)), true));
                    }
                    (true, true) => return None,
                }
            }
        }
    }
    let (coeff, rest, _) = vals.pop()?;
    Some((coeff, rest))
}

/// Normalized bound on `z`: `coeff * z <op> rhs_poly`, with `coeff > 0`, where `rhs_poly` has no `target`.
#[derive(Debug, Clone)]
struct RealLinBound {
    /// Positive rational coefficient on `z`.
    coeff: BigRational,
    /// `Ge`, `Gt`, `Le`, `Lt`, or `Eq` (point exclusion uses `Eq`).
    op: CmpOp,
    /// `rhs` expression independent of `z` (note: `lhs - rhs` rearranged as `coeff * z op rhs`).
    rhs: Poly,
}

fn flip_cmp(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::Eq,
        CmpOp::Ne => CmpOp::Ne,
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
    }
}

/// Rearrange `atom` into `coeff * z <op> rhs_poly` with `coeff > 0`.
fn parse_real_lin_bound(atom: &ArithAtom, target: usize) -> Option<RealLinBound> {
    let (cl, rl) = split_linear_poly(&atom.lhs, target)?;
    let (cr, rr) = split_linear_poly(&atom.rhs, target)?;
    let coeff = cl - cr;
    if coeff.is_zero() {
        return None;
    }
    if coeff.is_positive() {
        // coeff * z <op> rr - rl
        let rhs = sub_poly_clean(rr, rl);
        Some(RealLinBound {
            coeff,
            op: atom.op,
            rhs,
        })
    } else {
        // (-coeff) * z flip(op) rl - rr
        let rhs = sub_poly_clean(rl, rr);
        Some(RealLinBound {
            coeff: -coeff,
            op: flip_cmp(atom.op),
            rhs,
        })
    }
}

fn sub_poly_clean(a: Poly, b: Poly) -> Poly {
    if is_zero_poly(&b) {
        a
    } else if is_zero_poly(&a) {
        Poly::Sub(Box::new(Poly::Const(ExactRat::zero())), Box::new(b))
    } else {
        Poly::Sub(Box::new(a), Box::new(b))
    }
}

fn sub_int_poly_clean(a: IntPoly, b: IntPoly) -> IntPoly {
    if is_zero_int_poly(&b) {
        a
    } else if is_zero_int_poly(&a) {
        IntPoly::Sub(Box::new(IntPoly::Const(ExactInt::zero())), Box::new(b))
    } else {
        IntPoly::Sub(Box::new(a), Box::new(b))
    }
}

/// Check if `f` can be rewritten by the exact even-square bijection `w = r^2` (for `r >= 0` or `r > 0`),
/// replacing every `r * r` with `w` and static bounds `r >= c` / `r > c` / `r <= d` / `r < d` (`c, d >= 0`).
fn try_rewrite_even_square(body: &CoreFormula) -> Option<CoreFormula> {
    let mut conjs = Vec::new();
    flatten_core_conj(body, &mut conjs);

    // Check whether at least one conjunct uses `Var(0) * Var(0)`.
    let mut saw_square = false;
    let mut has_nonneg_guard = false;
    let mut static_bounds_ok = true;
    let mut transformed_conjs = Vec::with_capacity(conjs.len());

    for &c in &conjs {
        if let CoreFormula::Atom(a) = c {
            if let Some(b) = parse_real_lin_bound(a, 0) {
                if let Some(rhs_val) = poly_to_const_rat(&b.rhs) {
                    let bound = rhs_val / &b.coeff;
                    match b.op {
                        CmpOp::Ge if !bound.is_negative() => {
                            has_nonneg_guard = true;
                            let sq = &bound * &bound;
                            transformed_conjs.push(CoreFormula::Atom(ArithAtom::new(
                                CmpOp::Ge,
                                Poly::Var(0),
                                Poly::Const(crate::arith::bigrat_to_exact_rat(sq)),
                            )));
                            continue;
                        }
                        CmpOp::Gt if !bound.is_negative() => {
                            has_nonneg_guard = true;
                            let sq = &bound * &bound;
                            transformed_conjs.push(CoreFormula::Atom(ArithAtom::new(
                                CmpOp::Gt,
                                Poly::Var(0),
                                Poly::Const(crate::arith::bigrat_to_exact_rat(sq)),
                            )));
                            continue;
                        }
                        CmpOp::Le if !bound.is_negative() => {
                            let sq = &bound * &bound;
                            transformed_conjs.push(CoreFormula::Atom(ArithAtom::new(
                                CmpOp::Le,
                                Poly::Var(0),
                                Poly::Const(crate::arith::bigrat_to_exact_rat(sq)),
                            )));
                            continue;
                        }
                        CmpOp::Lt if bound.is_positive() => {
                            let sq = &bound * &bound;
                            transformed_conjs.push(CoreFormula::Atom(ArithAtom::new(
                                CmpOp::Lt,
                                Poly::Var(0),
                                Poly::Const(crate::arith::bigrat_to_exact_rat(sq)),
                            )));
                            continue;
                        }
                        CmpOp::Eq if !bound.is_negative() => {
                            has_nonneg_guard = true;
                            let sq = &bound * &bound;
                            transformed_conjs.push(CoreFormula::Atom(ArithAtom::new(
                                CmpOp::Eq,
                                Poly::Var(0),
                                Poly::Const(crate::arith::bigrat_to_exact_rat(sq)),
                            )));
                            continue;
                        }
                        _ => {
                            static_bounds_ok = false;
                            break;
                        }
                    }
                }
            }
        }
        let rewritten = replace_var_square_in_formula(c, 0, &mut saw_square)?;
        transformed_conjs.push(rewritten);
    }

    if !saw_square || !has_nonneg_guard || !static_bounds_ok {
        return None;
    }

    let mut it = transformed_conjs.into_iter();
    let mut acc = it.next()?;
    for next in it {
        acc = CoreFormula::Conj(Box::new(acc), Box::new(next));
    }
    Some(acc)
}

fn replace_var_square_in_poly(p: &Poly, target: usize, saw_sq: &mut bool) -> Option<Poly> {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd,
        ExitSub,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<Poly> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(q) => vals.push(Poly::Const(q.clone())),
                Poly::Var(v) if *v == target => return None, // bare `r` disallowed
                Poly::Var(v) => vals.push(Poly::Var(*v)),
                Poly::Mul(a, b) => {
                    if matches!((a.as_ref(), b.as_ref()), (Poly::Var(va), Poly::Var(vb)) if *va == target && *vb == target)
                    {
                        *saw_sq = true;
                        vals.push(Poly::Var(target));
                    } else {
                        ops.push(Op::ExitMul);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                }
                Poly::Add(a, b) => {
                    ops.push(Op::ExitAdd);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Sub(a, b) => {
                    ops.push(Op::ExitSub);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitAdd => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(Poly::Add(Box::new(a), Box::new(b)));
            }
            Op::ExitSub => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(Poly::Sub(Box::new(a), Box::new(b)));
            }
            Op::ExitMul => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(Poly::Mul(Box::new(a), Box::new(b)));
            }
        }
    }
    vals.pop()
}

fn replace_var_square_in_formula(
    f: &CoreFormula,
    target: usize,
    saw_sq: &mut bool,
) -> Option<CoreFormula> {
    enum Op<'a> {
        Enter(&'a CoreFormula, usize),
        ExitNeg,
        ExitConj,
        ExitDisj,
        ExitPrev(&'a Interval),
        ExitNext(&'a Interval),
        ExitOnce(&'a Interval),
        ExitEventually(&'a Interval),
        ExitSince(&'a Interval),
        ExitUntil(&'a Interval),
        ExitExAdom,
    }
    let mut ops = vec![Op::Enter(f, target)];
    let mut vals: Vec<CoreFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, t) => match node {
                CoreFormula::Atom(a) => vals.push(CoreFormula::Atom(ArithAtom::new(
                    a.op,
                    replace_var_square_in_poly(&a.lhs, t, saw_sq)?,
                    replace_var_square_in_poly(&a.rhs, t, saw_sq)?,
                ))),
                CoreFormula::Rel { rel, args } => {
                    if args.contains(&t) {
                        return None;
                    }
                    vals.push(CoreFormula::Rel {
                        rel: rel.clone(),
                        args: args.clone(),
                    });
                }
                CoreFormula::Tp(v) => {
                    if *v == t {
                        return None;
                    }
                    vals.push(CoreFormula::Tp(*v));
                }
                CoreFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p, t));
                }
                CoreFormula::Conj(a, b) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(b, t));
                    ops.push(Op::Enter(a, t));
                }
                CoreFormula::Disj(a, b) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(b, t));
                    ops.push(Op::Enter(a, t));
                }
                CoreFormula::Prev(iv, p) => {
                    ops.push(Op::ExitPrev(iv));
                    ops.push(Op::Enter(p, t));
                }
                CoreFormula::Next(iv, p) => {
                    ops.push(Op::ExitNext(iv));
                    ops.push(Op::Enter(p, t));
                }
                CoreFormula::Once(iv, p) => {
                    ops.push(Op::ExitOnce(iv));
                    ops.push(Op::Enter(p, t));
                }
                CoreFormula::Eventually(iv, p) => {
                    ops.push(Op::ExitEventually(iv));
                    ops.push(Op::Enter(p, t));
                }
                CoreFormula::Since(iv, p, q) => {
                    ops.push(Op::ExitSince(iv));
                    ops.push(Op::Enter(q, t));
                    ops.push(Op::Enter(p, t));
                }
                CoreFormula::Until(iv, p, q) => {
                    ops.push(Op::ExitUntil(iv));
                    ops.push(Op::Enter(q, t));
                    ops.push(Op::Enter(p, t));
                }
                CoreFormula::ExAdom(p) => {
                    ops.push(Op::ExitExAdom);
                    ops.push(Op::Enter(p, t + 1));
                }
                CoreFormula::ExR(_) => return None,
            },
            Op::ExitNeg => {
                let p = vals.pop()?;
                vals.push(CoreFormula::Neg(Box::new(p)));
            }
            Op::ExitConj => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(CoreFormula::Conj(Box::new(a), Box::new(b)));
            }
            Op::ExitDisj => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(CoreFormula::Disj(Box::new(a), Box::new(b)));
            }
            Op::ExitPrev(iv) => {
                let p = vals.pop()?;
                vals.push(CoreFormula::Prev(iv.clone(), Box::new(p)));
            }
            Op::ExitNext(iv) => {
                let p = vals.pop()?;
                vals.push(CoreFormula::Next(iv.clone(), Box::new(p)));
            }
            Op::ExitOnce(iv) => {
                let p = vals.pop()?;
                vals.push(CoreFormula::Once(iv.clone(), Box::new(p)));
            }
            Op::ExitEventually(iv) => {
                let p = vals.pop()?;
                vals.push(CoreFormula::Eventually(iv.clone(), Box::new(p)));
            }
            Op::ExitSince(iv) => {
                let q = vals.pop()?;
                let p = vals.pop()?;
                vals.push(CoreFormula::Since(iv.clone(), Box::new(p), Box::new(q)));
            }
            Op::ExitUntil(iv) => {
                let q = vals.pop()?;
                let p = vals.pop()?;
                vals.push(CoreFormula::Until(iv.clone(), Box::new(p), Box::new(q)));
            }
            Op::ExitExAdom => {
                let p = vals.pop()?;
                vals.push(CoreFormula::ExAdom(Box::new(p)));
            }
        }
    }
    vals.pop()
}

/// Bind variables `0..m` from a single `Rel(r, args)` atom covering all `0..m`.
fn rel_var_map(args: &[usize], m: usize) -> Option<(Vec<String>, Vec<String>)> {
    let mut first_col: HashMap<usize, usize> = HashMap::new();
    let mut self_eqs = Vec::new();
    for (col, &v) in args.iter().enumerate() {
        if v >= m {
            return None; // outer free variable reference not supported in Layer 2/3
        }
        if let Some(&prev_col) = first_col.get(&v) {
            self_eqs.push(format!("f.a_{col} = f.a_{prev_col}"));
        } else {
            first_col.insert(v, col);
        }
    }
    let mut var_cols = Vec::with_capacity(m);
    for v in 0..m {
        let &col = first_col.get(&v)?;
        var_cols.push(format!("f.a_{col}"));
    }
    Some((var_cols, self_eqs))
}

/// Check exact `BigInt` degree & magnitude bounds for a polynomial over `ExAdom`-bound variables `0..m`.
fn check_bound_poly_degree(
    poly: &Poly,
    s_data: &BigInt,
    max_abs_data_scaled: &BigInt,
    limit: &BigInt,
) -> Option<(usize, BigInt)> {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(poly)];
    let mut vals: Vec<(usize, BigInt)> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(n) => match n {
                Poly::Const(q) => {
                    let br = q.to_big_rational();
                    if br.denom().is_one() {
                        let b = br.numer().abs();
                        if b > *limit {
                            return None;
                        }
                        vals.push((0, b));
                    } else {
                        let sv = scale_rat_exact(q, s_data)?;
                        let b = sv.abs();
                        if b > *limit {
                            return None;
                        }
                        vals.push((1, b));
                    }
                }
                Poly::Var(_) => {
                    if max_abs_data_scaled > limit {
                        return None;
                    }
                    vals.push((1, max_abs_data_scaled.clone()));
                }
                Poly::Add(a, b) | Poly::Sub(a, b) => {
                    ops.push(Op::ExitAdd);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Mul(a, b) => {
                    ops.push(Op::ExitMul);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitAdd => {
                let (db, bb) = vals.pop()?;
                let (da, ba) = vals.pop()?;
                let d = da.max(db);
                let fa = bigint_pow_bounded(s_data, d - da, limit)?;
                let fb = bigint_pow_bounded(s_data, d - db, limit)?;
                let sum = ba * fa + bb * fb;
                if sum > *limit {
                    return None;
                }
                vals.push((d, sum));
            }
            Op::ExitMul => {
                let (db, bb) = vals.pop()?;
                let (da, ba) = vals.pop()?;
                let prod = ba * bb;
                if prod > *limit {
                    return None;
                }
                vals.push((da + db, prod));
            }
        }
    }
    vals.pop()
}

/// Compute `L` (positive integer scaling factor) so every `L / coeff` is an exact integer.
fn coeff_common_scale(coeffs: &[BigRational]) -> BigInt {
    // For coeff = n/d (n > 0, d > 0), multiplying `coeff * z op rhs` by `d / n` requires `L` divisible by `n`.
    let mut l = BigInt::one();
    for c in coeffs {
        let r = c.abs();
        let g = gcd_bigint(r.numer().clone(), r.denom().clone());
        let n = r.numer() / g;
        l = lcm_bigint(&l, &n);
    }
    l
}

/// Integer multiplier `mul = (L * d) / n` for `coeff = n/d` (so `mul * coeff = L`).
fn coeff_multiplier(coeff: &BigRational, l: &BigInt) -> Option<BigInt> {
    let r = BigRational::from_integer(l.clone()) / coeff;
    if r.denom().is_one() && r.numer().is_positive() {
        Some(r.numer().clone())
    } else {
        None
    }
}

fn render_scaled_real_bound_expr(
    rhs: &Poly,
    coeff: &BigRational,
    l_scale: &BigInt,
    target_deg: usize,
    s_data: i128,
    var_cols: &[String],
    limit: &BigInt,
    max_abs_data_scaled: &BigInt,
) -> Option<String> {
    let s_big = BigInt::from(s_data);
    let (deg, bnd) = check_bound_poly_degree(rhs, &s_big, max_abs_data_scaled, limit)?;
    let mult_c = coeff_multiplier(coeff, l_scale)?;
    let pow_f = bigint_pow_bounded(&s_big, target_deg - deg, limit)?;
    let total_f = mult_c * pow_f;
    if total_f > *limit || &bnd * &total_f > *limit {
        return None;
    }
    let (expr, edeg) = render_real_poly_scaled_with(rhs, s_data, &|v| var_cols[v].clone());
    debug_assert_eq!(edeg, deg);
    if total_f.is_one() {
        Some(expr)
    } else {
        Some(format!("({expr} * {})", hugeint_lit_big(&total_f)))
    }
}

/// Convert any well-formed interval `I` on integer-scaled `HUGEINT` timestamps into exact
/// tie-safe window bounds: `(earlier_range_clause_opt, include_same_ts_prefix)`.
/// On integer-scaled timestamps, `ts[j] < ts[i] <=> ts[j] <= ts[i] - 1`, so `earlier` never
/// includes peers with `ts[j] == ts[i]` (and therefore never violates `j <= i`!).
fn tie_safe_past_window(
    interval: &Interval,
    s_ts: i128,
    limit: &BigInt,
    max_abs_ts_scaled: &BigInt,
) -> Option<(Option<String>, bool)> {
    let s_big = BigInt::from(s_ts);
    let l_raw = scale_rat_exact(&interval.left, &s_big)?;
    if l_raw.is_negative() {
        return None;
    }
    let l_eff = if interval.left_open {
        &l_raw + 1
    } else {
        l_raw.clone()
    };
    if max_abs_ts_scaled + &l_eff > *limit {
        return None;
    }
    let include_same_prefix = l_eff.is_zero();
    let earlier_lo = if include_same_prefix {
        BigInt::one()
    } else {
        l_eff.clone()
    };
    if max_abs_ts_scaled + &earlier_lo > *limit {
        return None;
    }
    let end_sql = format!("{} PRECEDING", hugeint_lit_big(&earlier_lo));
    let earlier_range = match &interval.right {
        RightBound::Infinite => Some(format!("RANGE BETWEEN UNBOUNDED PRECEDING AND {end_sql}")),
        RightBound::Finite(u) => {
            let u_raw = scale_rat_exact(u, &s_big)?;
            let u_eff = if interval.right_open {
                u_raw - 1
            } else {
                u_raw
            };
            if u_eff < earlier_lo {
                None
            } else {
                if max_abs_ts_scaled + &u_eff > *limit {
                    return None;
                }
                Some(format!(
                    "RANGE BETWEEN {} PRECEDING AND {end_sql}",
                    hugeint_lit_big(&u_eff)
                ))
            }
        }
    };
    Some((earlier_range, include_same_prefix))
}

fn interval_range_clause(interval: &Interval, s_ts: i128, limit: &BigInt, max_abs_ts_scaled: &BigInt) -> Option<(String, Option<i128>, i128)> {
    if interval.left_open || interval.right_open {
        return None;
    }
    let s_big = BigInt::from(s_ts);
    let l_big = scale_rat_exact(&interval.left, &s_big)?;
    if l_big.is_negative() || max_abs_ts_scaled + &l_big > *limit {
        return None;
    }
    let l_i128: i128 = l_big.clone().try_into().ok()?;
    let end_sql = if l_i128 == 0 {
        "CURRENT ROW".to_owned()
    } else {
        format!("{} PRECEDING", hugeint_lit_big(&l_big))
    };
    match &interval.right {
        RightBound::Infinite => Some((format!("RANGE BETWEEN UNBOUNDED PRECEDING AND {end_sql}"), None, l_i128)),
        RightBound::Finite(u) => {
            let u_big = scale_rat_exact(u, &s_big)?;
            if u_big < l_big || max_abs_ts_scaled + &u_big > *limit {
                return None;
            }
            let u_i128: i128 = u_big.clone().try_into().ok()?;
            Some((
                format!("RANGE BETWEEN {} PRECEDING AND {end_sql}", hugeint_lit_big(&u_big)),
                Some(u_i128),
                l_i128,
            ))
        }
    }
}

fn tick_bounds_sql(
    interval: &Interval,
    iid: usize,
    s_ts: i128,
    limit: &BigInt,
    max_abs_ts_scaled: &BigInt,
) -> Option<(String, Vec<(String, String)>)> {
    let s_big = BigInt::from(s_ts);
    let l_big = scale_rat_exact(&interval.left, &s_big)?;
    if max_abs_ts_scaled + l_big.abs() > *limit {
        return None;
    }
    let mut ctes = vec![
        (
            format!("opt_tlo_{iid}"),
            "SELECT ts, MIN(pos) AS min_pos FROM ticks GROUP BY ts".to_owned(),
        ),
        (
            format!("opt_thi_{iid}"),
            "SELECT ts, MAX(pos) AS max_pos FROM ticks GROUP BY ts".to_owned(),
        ),
    ];
    let left_zero_closed = interval.left.is_zero() && !interval.left_open;
    let mut joins = String::new();
    let u_hi_expr = if left_zero_closed {
        "tj.pos".to_owned()
    } else {
        let op = if interval.left_open { ">" } else { ">=" };
        joins.push_str(&format!(
            " ASOF LEFT JOIN opt_thi_{iid} uhi ON (tj.ts - {}) {op} uhi.ts",
            hugeint_lit_big(&l_big)
        ));
        "COALESCE(uhi.max_pos, -1)".to_owned()
    };
    let u_lo_expr = match &interval.right {
        RightBound::Infinite => "(SELECT MIN(pos) FROM ticks)".to_owned(),
        RightBound::Finite(u) => {
            let u_big = scale_rat_exact(u, &s_big)?;
            if max_abs_ts_scaled + u_big.abs() > *limit {
                return None;
            }
            let op = if interval.right_open { "<" } else { "<=" };
            joins.push_str(&format!(
                " ASOF LEFT JOIN opt_tlo_{iid} ulo ON (tj.ts - {}) {op} ulo.ts",
                hugeint_lit_big(&u_big)
            ));
            "COALESCE(ulo.min_pos, -1)".to_owned()
        }
    };
    let name = format!("opt_tb_{iid}");
    ctes.push((
        name.clone(),
        format!("SELECT tj.pos AS pos, tj.ts AS ts, {u_lo_expr} AS u_lo, {u_hi_expr} AS u_hi FROM ticks tj{joins}"),
    ));
    Some((name, ctes))
}

// ============================================================================
// Layer 2: Real 1D Helly + Point Exclusion (`ExR`)
// ============================================================================

struct RealWindowBoundClause {
    interval: Interval,
    rel_id: usize,
    var_cols: Vec<String>,
    self_eqs: Vec<String>,
    bounds: Vec<RealLinBound>,
}

struct RealWindowExclClause {
    interval: Interval,
    rel_id: usize,
    var_cols: Vec<String>,
    self_eqs: Vec<String>,
    bound: RealLinBound,
}

pub(crate) fn try_emit_real_opt_plan(
    orig: &CoreFormula,
    arith_plan: &RealArithPlan,
    rel_table: &RelSymbolTable,
    intervals: &[Interval],
    trace_stats: Option<&OptTraceStats>,
) -> Option<(Vec<(String, String)>, String)> {
    let RealArithPlan::ScaledHugeInt { s_data, s_ts, .. } = arith_plan else {
        return None;
    };
    let stats = trace_stats?;
    let limit = i128_max_bigint();
    if &stats.max_abs_ts_scaled * BigInt::from(2) > limit {
        return None;
    }

    // Try Layer 2 (direct and even-square bijection `w = r^2`).
    if let CoreFormula::ExR(body) = orig {
        if let Some(res) = try_emit_real_helly(
            body,
            *s_data,
            *s_ts,
            rel_table,
            intervals,
            stats,
            &limit,
        ) {
            return Some(res);
        }
        if let Some(rewritten) = try_rewrite_even_square(body) {
            if let Some(res) = try_emit_real_helly(
                &rewritten,
                *s_data,
                *s_ts,
                rel_table,
                intervals,
                stats,
                &limit,
            ) {
                return Some(res);
            }
        }
        // Try Layer 3: `ExR(Since(I, p, q))`.
        if let CoreFormula::Since(iv, p, q) = body.as_ref() {
            if let Some(res) = try_emit_real_since_halfline(
                iv,
                p,
                q,
                *s_data,
                *s_ts,
                rel_table,
                intervals,
                stats,
                &limit,
            ) {
                return Some(res);
            }
        }
    }
    None
}

fn try_emit_real_helly(
    body: &CoreFormula,
    s_data: i128,
    s_ts: i128,
    rel_table: &RelSymbolTable,
    intervals: &[Interval],
    stats: &OptTraceStats,
    limit: &BigInt,
) -> Option<(Vec<(String, String)>, String)> {
    let s_big = BigInt::from(s_data);
    let mut conjs = Vec::new();
    flatten_core_conj(body, &mut conjs);

    let mut static_bounds: Vec<(BigRational, CmpOp)> = Vec::new();
    let mut static_excl: Vec<BigRational> = Vec::new();
    let mut win_bounds: Vec<RealWindowBoundClause> = Vec::new();
    let mut win_excl: Vec<RealWindowExclClause> = Vec::new();
    let mut all_coeffs: Vec<BigRational> = Vec::new();
    let mut max_deg = 0usize;

    for c in conjs {
        match c {
            CoreFormula::Atom(a) => {
                let b = parse_real_lin_bound(a, 0)?;
                let rhs_val = poly_to_const_rat(&b.rhs)?;
                let val = rhs_val / &b.coeff;
                match b.op {
                    CmpOp::Ne => static_excl.push(val),
                    CmpOp::Eq => {
                        static_bounds.push((val.clone(), CmpOp::Ge));
                        static_bounds.push((val, CmpOp::Le));
                    }
                    op => static_bounds.push((val, op)),
                }
            }
            CoreFormula::Neg(inner) => {
                let CoreFormula::Once(iv, once_body) = inner.as_ref() else {
                    return None;
                };
                let (m, stripped) = strip_core_ex_adom(once_body);
                let mut sub = Vec::new();
                flatten_core_conj(stripped, &mut sub);
                if sub.len() != 2 {
                    return None;
                }
                let (rel_f, pred_f) = match (sub[0], sub[1]) {
                    (CoreFormula::Rel { .. }, o) => (sub[0], o),
                    (o, CoreFormula::Rel { .. }) => (sub[1], o),
                    _ => return None,
                };
                let CoreFormula::Rel { rel, args } = rel_f else {
                    return None;
                };
                let rel_id = rel_table.id_of(rel, args.len())?;
                let (var_cols, self_eqs) = rel_var_map(args, m)?;

                match pred_f {
                    CoreFormula::Neg(neg_inner) => {
                        let mut ineqs = Vec::new();
                        flatten_core_conj(neg_inner, &mut ineqs);
                        let mut bounds = Vec::with_capacity(ineqs.len());
                        for ineq in ineqs {
                            let CoreFormula::Atom(a) = ineq else {
                                return None;
                            };
                            let b = parse_real_lin_bound(a, m)?;
                            if matches!(b.op, CmpOp::Eq | CmpOp::Ne) {
                                return None;
                            }
                            let (deg, _) =
                                check_bound_poly_degree(&b.rhs, &s_big, &stats.max_abs_data_scaled, limit)?;
                            max_deg = max_deg.max(deg);
                            all_coeffs.push(b.coeff.clone());
                            bounds.push(b);
                        }
                        if bounds.is_empty() {
                            return None;
                        }
                        win_bounds.push(RealWindowBoundClause {
                            interval: iv.clone(),
                            rel_id,
                            var_cols,
                            self_eqs,
                            bounds,
                        });
                    }
                    CoreFormula::Atom(a) if a.op == CmpOp::Eq => {
                        let b = parse_real_lin_bound(a, m)?;
                        let (deg, _) =
                            check_bound_poly_degree(&b.rhs, &s_big, &stats.max_abs_data_scaled, limit)?;
                        max_deg = max_deg.max(deg);
                        all_coeffs.push(b.coeff.clone());
                        win_excl.push(RealWindowExclClause {
                            interval: iv.clone(),
                            rel_id,
                            var_cols,
                            self_eqs,
                            bound: b,
                        });
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }

    if win_bounds.is_empty() && win_excl.is_empty() {
        return None;
    }

    // Scale static constants into `L * s_data^target_deg` integers.
    let mut l_scale = coeff_common_scale(&all_coeffs);
    for (v, _) in &static_bounds {
        l_scale = lcm_bigint(&l_scale, v.denom());
    }
    for v in &static_excl {
        l_scale = lcm_bigint(&l_scale, v.denom());
    }
    if l_scale > *limit {
        return None;
    }
    let scale_total = &l_scale * bigint_pow_bounded(&s_big, max_deg, limit)?;
    if scale_total > *limit {
        return None;
    }

    // Combine static lower and upper bounds.
    let mut st_lo: Option<(BigInt, i8)> = None;
    let mut st_hi: Option<(BigInt, i8)> = None;
    for (val, op) in &static_bounds {
        let scaled = val * BigRational::from_integer(scale_total.clone());
        if !scaled.denom().is_one() {
            return None;
        }
        let sv = scaled.numer().clone();
        if sv.abs() > *limit {
            return None;
        }
        match op {
            CmpOp::Ge | CmpOp::Gt => {
                let open = if *op == CmpOp::Gt { 1i8 } else { 0i8 };
                let cand = (sv, open);
                if st_lo.as_ref().is_none_or(|cur| cand > *cur) {
                    st_lo = Some(cand);
                }
            }
            CmpOp::Le | CmpOp::Lt => {
                let closed = if *op == CmpOp::Le { 1i8 } else { 0i8 };
                let cand = (sv, closed);
                if st_hi.as_ref().is_none_or(|cur| cand < *cur) {
                    st_hi = Some(cand);
                }
            }
            _ => return None,
        }
    }

    let mut st_excl_vals: Vec<BigInt> = Vec::new();
    for val in &static_excl {
        let scaled = val * BigRational::from_integer(scale_total.clone());
        if !scaled.denom().is_one() {
            return None;
        }
        let sv = scaled.numer().clone();
        if sv.abs() > *limit {
            return None;
        }
        st_excl_vals.push(sv);
    }

    // Static contradiction fast-path.
    if let (Some((lv, lo)), Some((hv, hc))) = (&st_lo, &st_hi) {
        if lv > hv || (lv == hv && (*lo == 1 || *hc == 0 || st_excl_vals.contains(lv))) {
            let ctes = vec![(
                "opt_empty".to_owned(),
                "SELECT pos FROM ticks WHERE false".to_owned(),
            )];
            return Some((ctes, "opt_empty".to_owned()));
        }
    }

    let mut ctes: Vec<(String, String)> = Vec::new();
    let mut lo_exprs: Vec<String> = Vec::new();
    let mut hi_exprs: Vec<String> = Vec::new();
    let mut joins = String::new();
    let mut excl_checks: Vec<(usize, String, Interval, i128, Option<i128>)> = Vec::new();

    if let Some((lv, lo)) = &st_lo {
        lo_exprs.push(format!("{{'v': {}, 'o': CAST({lo} AS TINYINT)}}", hugeint_lit_big(lv)));
    }
    if let Some((hv, hc)) = &st_hi {
        hi_exprs.push(format!("{{'v': {}, 'c': CAST({hc} AS TINYINT)}}", hugeint_lit_big(hv)));
    }

    let mut emitted_tb: HashMap<usize, String> = HashMap::new();
    let mut get_tb = |ctes: &mut Vec<(String, String)>, iv: &Interval| -> Option<(String, usize)> {
        let iid = intervals.iter().position(|x| x == iv)?;
        if let Some(name) = emitted_tb.get(&iid) {
            return Some((name.clone(), iid));
        }
        let (name, tb_ctes) = tick_bounds_sql(iv, iid, s_ts, limit, &stats.max_abs_ts_scaled)?;
        ctes.extend(tb_ctes);
        emitted_tb.insert(iid, name.clone());
        Some((name, iid))
    };

    for (ci, cl) in win_bounds.iter().enumerate() {
        let mut lo_parts = Vec::new();
        let mut hi_parts = Vec::new();
        for b in &cl.bounds {
            let expr = render_scaled_real_bound_expr(
                &b.rhs,
                &b.coeff,
                &l_scale,
                max_deg,
                s_data,
                &cl.var_cols,
                limit,
                &stats.max_abs_data_scaled,
            )?;
            match b.op {
                CmpOp::Ge => lo_parts.push(format!("{{'v': {expr}, 'o': CAST(0 AS TINYINT)}}")),
                CmpOp::Gt => lo_parts.push(format!("{{'v': {expr}, 'o': CAST(1 AS TINYINT)}}")),
                CmpOp::Le => hi_parts.push(format!("{{'v': {expr}, 'c': CAST(1 AS TINYINT)}}")),
                CmpOp::Lt => hi_parts.push(format!("{{'v': {expr}, 'c': CAST(0 AS TINYINT)}}")),
                _ => return None,
            }
        }
        let where_clause = if cl.self_eqs.is_empty() {
            String::new()
        } else {
            format!(" WHERE {}", cl.self_eqs.join(" AND "))
        };
        let lo_agg = if lo_parts.is_empty() {
            "NULL".to_owned()
        } else {
            lo_parts
                .into_iter()
                .map(|p| format!("MAX({p})"))
                .reduce(|a, b| format!("GREATEST({a}, {b})"))
                .unwrap()
        };
        let hi_agg = if hi_parts.is_empty() {
            "NULL".to_owned()
        } else {
            hi_parts
                .into_iter()
                .map(|p| format!("MIN({p})"))
                .reduce(|a, b| format!("LEAST({a}, {b})"))
                .unwrap()
        };
        let tbl = RelSymbolTable::table_name(cl.rel_id);
        let tick_cte = format!("opt_tick_b_{ci}");
        ctes.push((
            tick_cte.clone(),
            format!("SELECT f.pos AS pos, {lo_agg} AS lo_st, {hi_agg} AS hi_st FROM {tbl} f{where_clause} GROUP BY f.pos"),
        ));

        let win_cte = format!("opt_win_b_{ci}");
        if let Some((earlier_range, include_same_prefix)) =
            tie_safe_past_window(&cl.interval, s_ts, limit, &stats.max_abs_ts_scaled)
        {
            let e_lo = match &earlier_range {
                Some(r) => format!("MAX(a.lo_st) OVER (ORDER BY t.ts {r})"),
                None => "NULL".to_owned(),
            };
            let e_hi = match &earlier_range {
                Some(r) => format!("MIN(a.hi_st) OVER (ORDER BY t.ts {r})"),
                None => "NULL".to_owned(),
            };
            let (lo_expr, hi_expr) = if include_same_prefix {
                let s_lo = "MAX(a.lo_st) OVER (PARTITION BY t.ts ORDER BY t.pos ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)".to_owned();
                let s_hi = "MIN(a.hi_st) OVER (PARTITION BY t.ts ORDER BY t.pos ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)".to_owned();
                (
                    fold_nullable_ext(&[e_lo, s_lo], ">"),
                    fold_nullable_ext(&[e_hi, s_hi], "<"),
                )
            } else {
                (e_lo, e_hi)
            };
            ctes.push((
                win_cte.clone(),
                format!(
                    "SELECT t.pos AS pos, {lo_expr} AS w_lo, {hi_expr} AS w_hi \
                     FROM ticks t LEFT JOIN {tick_cte} a ON a.pos = t.pos"
                ),
            ));
        } else {
            let (tb, _) = get_tb(&mut ctes, &cl.interval)?;
            ctes.push((
                win_cte.clone(),
                format!(
                    "SELECT w.pos AS pos, MAX(a.lo_st) AS w_lo, MIN(a.hi_st) AS w_hi \
                     FROM {tb} w LEFT JOIN {tick_cte} a ON a.pos BETWEEN w.u_lo AND w.u_hi \
                     GROUP BY w.pos"
                ),
            ));
        }
        joins.push_str(&format!(" JOIN {win_cte} wb{ci} ON wb{ci}.pos = t.pos"));
        lo_exprs.push(format!("wb{ci}.w_lo"));
        hi_exprs.push(format!("wb{ci}.w_hi"));
    }

    for (ei, cl) in win_excl.iter().enumerate() {
        let expr = render_scaled_real_bound_expr(
            &cl.bound.rhs,
            &cl.bound.coeff,
            &l_scale,
            max_deg,
            s_data,
            &cl.var_cols,
            limit,
            &stats.max_abs_data_scaled,
        )?;
        let tbl = RelSymbolTable::table_name(cl.rel_id);
        let where_clause = if cl.self_eqs.is_empty() {
            String::new()
        } else {
            format!(" WHERE {}", cl.self_eqs.join(" AND "))
        };
        let excl_cte = format!("opt_excl_{ei}");
        ctes.push((
            excl_cte.clone(),
            format!("SELECT DISTINCT f.pos AS pos, tk.ts AS ts, {expr} AS val FROM {tbl} f JOIN ticks tk ON tk.pos = f.pos{where_clause}"),
        ));
        if stats.strictly_mono_ts && !cl.interval.left_open && !cl.interval.right_open {
            let (_, u_opt, l_i) = interval_range_clause(&cl.interval, s_ts, limit, &stats.max_abs_ts_scaled)?;
            excl_checks.push((ei, excl_cte, cl.interval.clone(), l_i, u_opt));
        } else {
            let (_, iid) = get_tb(&mut ctes, &cl.interval)?;
            excl_checks.push((ei, excl_cte, cl.interval.clone(), -(iid as i128) - 1, None));
        }
    }

    // Fold all lower bounds with NULL-ignoring GREATEST, and upper bounds with NULL-ignoring LEAST.
    let eff_lo = fold_nullable_ext(&lo_exprs, ">");
    let eff_hi = fold_nullable_ext(&hi_exprs, "<");

    let comb = "opt_comb".to_owned();
    ctes.push((
        comb.clone(),
        format!("SELECT t.pos AS pos, t.ts AS ts, {eff_lo} AS eff_lo, {eff_hi} AS eff_hi FROM ticks t{joins}"),
    ));

    let mut eq_conds = vec!["c.eff_lo.o = 0".to_owned(), "c.eff_hi.c = 1".to_owned()];
    for sv in &st_excl_vals {
        eq_conds.push(format!("c.eff_lo.v <> {}", hugeint_lit_big(sv)));
    }
    let mut final_joins = String::new();
    for (ei, excl_cte, _iv, l_or_neg_iid, u_opt) in excl_checks {
        if l_or_neg_iid >= 0 {
            let l_i = l_or_neg_iid;
            let ts_cond = match u_opt {
                Some(u_i) => format!(
                    "ex{ei}.ts BETWEEN (c.ts - CAST({u_i} AS HUGEINT)) AND (c.ts - CAST({l_i} AS HUGEINT))"
                ),
                None => format!("ex{ei}.ts <= (c.ts - CAST({l_i} AS HUGEINT))"),
            };
            eq_conds.push(format!(
                "NOT EXISTS (SELECT 1 FROM {excl_cte} ex{ei} WHERE ex{ei}.val = c.eff_lo.v AND {ts_cond})"
            ));
        } else {
            let iid = (-l_or_neg_iid - 1) as usize;
            let tb = format!("opt_tb_{iid}");
            final_joins.push_str(&format!(" JOIN {tb} ws{ei} ON ws{ei}.pos = c.pos"));
            eq_conds.push(format!(
                "NOT EXISTS (SELECT 1 FROM {excl_cte} ex{ei} WHERE ex{ei}.val = c.eff_lo.v AND ex{ei}.pos BETWEEN ws{ei}.u_lo AND ws{ei}.u_hi)"
            ));
        }
    }

    let root = "opt_helly_real".to_owned();
    ctes.push((
        root.clone(),
        format!(
            "SELECT c.pos AS pos FROM {comb} c{final_joins} \
             WHERE c.eff_lo IS NULL OR c.eff_hi IS NULL OR c.eff_lo.v < c.eff_hi.v \
             OR (c.eff_lo.v = c.eff_hi.v AND {})",
            eq_conds.join(" AND ")
        ),
    ));
    Some((ctes, root))
}

fn fold_nullable_ext(exprs: &[String], cmp_sym: &str) -> String {
    if exprs.is_empty() {
        return "NULL".to_owned();
    }
    let mut it = exprs.iter();
    let mut acc = it.next().unwrap().clone();
    for e in it {
        acc = format!(
            "CASE WHEN ({acc}) IS NULL THEN ({e}) WHEN ({e}) IS NULL THEN ({acc}) \
             WHEN ({e}) {cmp_sym} ({acc}) THEN ({e}) ELSE ({acc}) END"
        );
    }
    acc
}

// ============================================================================
// Layer 2: Int 1D Helly + Congruence (`ExZ`)
// ============================================================================

struct IntWindowBoundClause {
    interval: Interval,
    rel_id: usize,
    var_cols: Vec<String>,
    self_eqs: Vec<String>,
    bounds: Vec<(bool, bool, IntPoly)>, // (is_lower, is_strict, rhs_poly) for unit coeff `z op rhs`
}

pub(crate) fn try_emit_int_opt_plan(
    orig: &IntFormula,
    arith_plan: &IntArithPlan,
    rel_table: &RelSymbolTable,
    intervals: &[Interval],
    trace_stats: Option<&OptTraceStats>,
) -> Option<(Vec<(String, String)>, String)> {
    let IntArithPlan::ScaledHugeInt { s_ts, .. } = arith_plan else {
        return None;
    };
    let stats = trace_stats?;
    let limit = i128_max_bigint();
    if &stats.max_abs_ts_scaled * BigInt::from(2) > limit {
        return None;
    }
    let IntFormula::ExZ(body) = orig else {
        return None;
    };

    let mut conjs = Vec::new();
    flatten_int_conj(body, &mut conjs);

    let mut st_lo: Option<BigInt> = None;
    let mut st_hi: Option<BigInt> = None;
    let mut congr: Option<(usize, BigInt)> = None;
    let mut win_bounds: Vec<IntWindowBoundClause> = Vec::new();
    let mut max_win_lo_bound = BigInt::zero();

    for c in conjs {
        match c {
            IntFormula::Atom(IntArithAtom::Congr { expr, modulus, rem }) => {
                if congr.is_some() || *modulus == 0 {
                    return None;
                }
                let (coeff, rest) = split_linear_int_poly(expr, 0)?;
                if !coeff.is_one() || !is_zero_int_poly(&rest) {
                    return None;
                }
                let m = BigInt::from(*modulus);
                if &m * BigInt::from(2) > limit {
                    return None;
                }
                let mut r_norm = rem.to_bigint() % &m;
                if r_norm.is_negative() {
                    r_norm += &m;
                }
                congr = Some((*modulus, r_norm));
            }
            IntFormula::Atom(IntArithAtom::Cmp { op, lhs, rhs }) => {
                let (cl, rl) = split_linear_int_poly(lhs, 0)?;
                let (cr, rr) = split_linear_int_poly(rhs, 0)?;
                let coeff = cl - cr;
                let (is_lower, is_strict, val) = if coeff.is_one() {
                    let rv = int_poly_to_const(&sub_int_poly_clean(rr, rl))?;
                    match op {
                        CmpOp::Ge => (true, false, rv),
                        CmpOp::Gt => (true, true, rv),
                        CmpOp::Le => (false, false, rv),
                        CmpOp::Lt => (false, true, rv),
                        CmpOp::Eq => {
                            if rv.abs() > limit {
                                return None;
                            }
                            st_lo = Some(st_lo.map_or(rv.clone(), |x| x.max(rv.clone())));
                            st_hi = Some(st_hi.map_or(rv.clone(), |x| x.min(rv.clone())));
                            continue;
                        }
                        CmpOp::Ne => return None,
                    }
                } else if coeff == BigInt::from(-1) {
                    let rv = int_poly_to_const(&sub_int_poly_clean(rl, rr))?;
                    match flip_cmp(*op) {
                        CmpOp::Ge => (true, false, rv),
                        CmpOp::Gt => (true, true, rv),
                        CmpOp::Le => (false, false, rv),
                        CmpOp::Lt => (false, true, rv),
                        CmpOp::Eq => {
                            if rv.abs() > limit {
                                return None;
                            }
                            st_lo = Some(st_lo.map_or(rv.clone(), |x| x.max(rv.clone())));
                            st_hi = Some(st_hi.map_or(rv.clone(), |x| x.min(rv.clone())));
                            continue;
                        }
                        CmpOp::Ne => return None,
                    }
                } else {
                    return None;
                };
                let adj = if is_lower && is_strict {
                    val + 1
                } else if !is_lower && is_strict {
                    val - 1
                } else {
                    val
                };
                if adj.abs() > limit {
                    return None;
                }
                if is_lower {
                    st_lo = Some(st_lo.map_or(adj.clone(), |x| x.max(adj)));
                } else {
                    st_hi = Some(st_hi.map_or(adj.clone(), |x| x.min(adj)));
                }
            }
            IntFormula::Neg(inner) => {
                let IntFormula::Once(iv, once_body) = inner.as_ref() else {
                    return None;
                };
                let (m, stripped) = strip_int_ex_adom(once_body);
                let mut sub = Vec::new();
                flatten_int_conj(stripped, &mut sub);
                if sub.len() != 2 {
                    return None;
                }
                let (rel_f, pred_f) = match (sub[0], sub[1]) {
                    (IntFormula::Rel { .. }, o) => (sub[0], o),
                    (o, IntFormula::Rel { .. }) => (sub[1], o),
                    _ => return None,
                };
                let IntFormula::Rel { rel, args } = rel_f else {
                    return None;
                };
                let rel_id = rel_table.id_of(rel, args.len())?;
                let (var_cols, self_eqs) = rel_var_map(args, m)?;
                let IntFormula::Neg(neg_inner) = pred_f else {
                    return None;
                };
                let mut ineqs = Vec::new();
                flatten_int_conj(neg_inner, &mut ineqs);
                let mut bounds = Vec::with_capacity(ineqs.len());
                for ineq in ineqs {
                    let IntFormula::Atom(IntArithAtom::Cmp { op, lhs, rhs }) = ineq else {
                        return None;
                    };
                    let (cl, rl) = split_linear_int_poly(lhs, m)?;
                    let (cr, rr) = split_linear_int_poly(rhs, m)?;
                    let coeff = cl - cr;
                    let (eff_op, poly_rhs) = if coeff.is_one() {
                        (*op, sub_int_poly_clean(rr, rl))
                    } else if coeff == BigInt::from(-1) {
                        (flip_cmp(*op), sub_int_poly_clean(rl, rr))
                    } else {
                        return None;
                    };
                    let (is_lower, is_strict) = match eff_op {
                        CmpOp::Ge => (true, false),
                        CmpOp::Gt => (true, true),
                        CmpOp::Le => (false, false),
                        CmpOp::Lt => (false, true),
                        _ => return None,
                    };
                    let bnd = check_int_poly_bound(&poly_rhs, m, &stats.max_abs_data_scaled, &[], &limit)?;
                    let adj_b = if is_strict { &bnd + 1 } else { bnd };
                    if adj_b > limit {
                        return None;
                    }
                    if is_lower && adj_b > max_win_lo_bound {
                        max_win_lo_bound = adj_b;
                    }
                    bounds.push((is_lower, is_strict, poly_rhs));
                }
                if bounds.is_empty() {
                    return None;
                }
                win_bounds.push(IntWindowBoundClause {
                    interval: iv.clone(),
                    rel_id,
                    var_cols,
                    self_eqs,
                    bounds,
                });
            }
            _ => return None,
        }
    }

    if win_bounds.is_empty() {
        return None;
    }

    // Check congruence arithmetic bounds after all conjuncts (regardless of order):
    // `{r_lit} - eff_lo` and `eff_lo + rem` must stay within `[-i128::MAX, i128::MAX]`.
    if let Some((mod_u, _)) = &congr {
        let m_big = BigInt::from(*mod_u);
        if &max_win_lo_bound + &m_big > limit {
            return None;
        }
        if let Some(lv) = &st_lo {
            if lv.abs() + &m_big > limit {
                return None;
            }
        }
    }

    let mut ctes = Vec::new();
    let mut lo_exprs = Vec::new();
    let mut hi_exprs = Vec::new();
    let mut joins = String::new();
    if let Some(lv) = &st_lo {
        lo_exprs.push(hugeint_lit_big(lv));
    }
    if let Some(hv) = &st_hi {
        hi_exprs.push(hugeint_lit_big(hv));
    }

    for (ci, cl) in win_bounds.iter().enumerate() {
        let mut lo_parts = Vec::new();
        let mut hi_parts = Vec::new();
        for (is_lower, is_strict, poly_rhs) in &cl.bounds {
            let mut expr = render_int_poly_scaled_with(poly_rhs, &|v| cl.var_cols[v].clone());
            if *is_strict {
                expr = if *is_lower {
                    format!("({expr} + CAST(1 AS HUGEINT))")
                } else {
                    format!("({expr} - CAST(1 AS HUGEINT))")
                };
            }
            if *is_lower {
                lo_parts.push(format!("MAX({expr})"));
            } else {
                hi_parts.push(format!("MIN({expr})"));
            }
        }
        let lo_agg = lo_parts
            .into_iter()
            .reduce(|a, b| format!("GREATEST({a}, {b})"))
            .unwrap_or_else(|| "NULL".to_owned());
        let hi_agg = hi_parts
            .into_iter()
            .reduce(|a, b| format!("LEAST({a}, {b})"))
            .unwrap_or_else(|| "NULL".to_owned());
        let tbl = RelSymbolTable::table_name(cl.rel_id);
        let where_clause = if cl.self_eqs.is_empty() {
            String::new()
        } else {
            format!(" WHERE {}", cl.self_eqs.join(" AND "))
        };
        let tick_cte = format!("opt_itick_b_{ci}");
        ctes.push((
            tick_cte.clone(),
            format!("SELECT f.pos AS pos, {lo_agg} AS lo_v, {hi_agg} AS hi_v FROM {tbl} f{where_clause} GROUP BY f.pos"),
        ));
        let win_cte = format!("opt_iwin_b_{ci}");
        if let Some((earlier_range, include_same_prefix)) =
            tie_safe_past_window(&cl.interval, *s_ts, &limit, &stats.max_abs_ts_scaled)
        {
            let e_lo = match &earlier_range {
                Some(r) => format!("MAX(a.lo_v) OVER (ORDER BY t.ts {r})"),
                None => "NULL".to_owned(),
            };
            let e_hi = match &earlier_range {
                Some(r) => format!("MIN(a.hi_v) OVER (ORDER BY t.ts {r})"),
                None => "NULL".to_owned(),
            };
            let (lo_expr, hi_expr) = if include_same_prefix {
                let s_lo = "MAX(a.lo_v) OVER (PARTITION BY t.ts ORDER BY t.pos ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)".to_owned();
                let s_hi = "MIN(a.hi_v) OVER (PARTITION BY t.ts ORDER BY t.pos ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)".to_owned();
                (
                    fold_nullable_ext(&[e_lo, s_lo], ">"),
                    fold_nullable_ext(&[e_hi, s_hi], "<"),
                )
            } else {
                (e_lo, e_hi)
            };
            ctes.push((
                win_cte.clone(),
                format!(
                    "SELECT t.pos AS pos, {lo_expr} AS w_lo, {hi_expr} AS w_hi \
                     FROM ticks t LEFT JOIN {tick_cte} a ON a.pos = t.pos"
                ),
            ));
        } else {
            let iid = intervals.iter().position(|x| x == &cl.interval)?;
            let (tb, tb_ctes) = tick_bounds_sql(&cl.interval, iid, *s_ts, &limit, &stats.max_abs_ts_scaled)?;
            ctes.extend(tb_ctes);
            ctes.push((
                win_cte.clone(),
                format!(
                    "SELECT w.pos AS pos, MAX(a.lo_v) AS w_lo, MIN(a.hi_v) AS w_hi \
                     FROM {tb} w LEFT JOIN {tick_cte} a ON a.pos BETWEEN w.u_lo AND w.u_hi \
                     GROUP BY w.pos"
                ),
            ));
        }
        joins.push_str(&format!(" JOIN {win_cte} wb{ci} ON wb{ci}.pos = t.pos"));
        lo_exprs.push(format!("wb{ci}.w_lo"));
        hi_exprs.push(format!("wb{ci}.w_hi"));
    }

    let eff_lo = fold_nullable_ext(&lo_exprs, ">");
    let eff_hi = fold_nullable_ext(&hi_exprs, "<");
    let comb = "opt_icomb".to_owned();
    ctes.push((
        comb.clone(),
        format!("SELECT t.pos AS pos, {eff_lo} AS eff_lo, {eff_hi} AS eff_hi FROM ticks t{joins}"),
    ));

    let pred = match congr {
        None => "eff_lo IS NULL OR eff_hi IS NULL OR eff_lo <= eff_hi".to_owned(),
        Some((mod_u, r_norm)) => {
            let m_lit = hugeint_lit_big(&BigInt::from(mod_u));
            let r_lit = hugeint_lit_big(&r_norm);
            format!(
                "eff_lo IS NULL OR eff_hi IS NULL OR \
                 (eff_lo + (((({r_lit} - eff_lo) % {m_lit}) + {m_lit}) % {m_lit})) <= eff_hi"
            )
        }
    };
    let root = "opt_helly_int".to_owned();
    ctes.push((
        root.clone(),
        format!("SELECT pos FROM {comb} WHERE {pred}"),
    ));
    Some((ctes, root))
}

// ============================================================================
// Layer 3: Real 1D Half-Line `ExR(Since(I, p(z), q(z)))`
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn try_emit_real_since_halfline(
    iv: &Interval,
    p: &CoreFormula,
    q: &CoreFormula,
    s_data: i128,
    s_ts: i128,
    rel_table: &RelSymbolTable,
    intervals: &[Interval],
    stats: &OptTraceStats,
    limit: &BigInt,
) -> Option<(Vec<(String, String)>, String)> {
    let s_big = BigInt::from(s_data);

    // Parse p = ExAdom^mp(Rel_p ∧ single linear bound on z)
    let (mp, p_inner) = strip_core_ex_adom(p);
    let mut p_conjs = Vec::new();
    flatten_core_conj(p_inner, &mut p_conjs);
    if p_conjs.len() != 2 {
        return None;
    }
    let (p_rel, p_atom_f) = match (p_conjs[0], p_conjs[1]) {
        (CoreFormula::Rel { .. }, o) => (p_conjs[0], o),
        (o, CoreFormula::Rel { .. }) => (p_conjs[1], o),
        _ => return None,
    };
    let CoreFormula::Rel { rel: pr, args: pargs } = p_rel else {
        return None;
    };
    let CoreFormula::Atom(p_atom) = p_atom_f else {
        return None;
    };
    let p_rel_id = rel_table.id_of(pr, pargs.len())?;
    let (p_cols, p_eqs) = rel_var_map(pargs, mp)?;
    let p_bound = parse_real_lin_bound(p_atom, mp)?;
    let p_is_lower = match p_bound.op {
        CmpOp::Ge | CmpOp::Gt => true,
        CmpOp::Le | CmpOp::Lt => false,
        _ => return None,
    };
    let (p_deg, _) = check_bound_poly_degree(&p_bound.rhs, &s_big, &stats.max_abs_data_scaled, limit)?;

    // Parse q = ExAdom^mq(Rel_q ∧ Conj of linear bounds on z)
    let (mq, q_inner) = strip_core_ex_adom(q);
    let mut q_conjs = Vec::new();
    flatten_core_conj(q_inner, &mut q_conjs);
    let mut q_rel_opt = None;
    let mut q_bounds = Vec::new();
    let mut all_coeffs = vec![p_bound.coeff.clone()];
    let mut max_deg = p_deg;

    for qc in q_conjs {
        match qc {
            CoreFormula::Rel { rel, args } if q_rel_opt.is_none() => {
                q_rel_opt = Some((rel.as_str(), args.as_slice()));
            }
            CoreFormula::Atom(a) => {
                let b = parse_real_lin_bound(a, mq)?;
                if matches!(b.op, CmpOp::Ne) {
                    return None;
                }
                let (deg, _) = check_bound_poly_degree(&b.rhs, &s_big, &stats.max_abs_data_scaled, limit)?;
                max_deg = max_deg.max(deg);
                all_coeffs.push(b.coeff.clone());
                q_bounds.push(b);
            }
            _ => return None,
        }
    }
    let (qr, qargs) = q_rel_opt?;
    if q_bounds.is_empty() {
        return None;
    }
    let q_rel_id = rel_table.id_of(qr, qargs.len())?;
    let (q_cols, q_eqs) = rel_var_map(qargs, mq)?;

    let l_scale = coeff_common_scale(&all_coeffs);
    if l_scale > *limit {
        return None;
    }

    let p_expr = render_scaled_real_bound_expr(
        &p_bound.rhs,
        &p_bound.coeff,
        &l_scale,
        max_deg,
        s_data,
        &p_cols,
        limit,
        &stats.max_abs_data_scaled,
    )?;

    let mut q_lo_parts = Vec::new();
    let mut q_hi_parts = Vec::new();
    for qb in &q_bounds {
        let e = render_scaled_real_bound_expr(
            &qb.rhs,
            &qb.coeff,
            &l_scale,
            max_deg,
            s_data,
            &q_cols,
            limit,
            &stats.max_abs_data_scaled,
        )?;
        match qb.op {
            CmpOp::Ge => q_lo_parts.push(format!("{{'v': {e}, 'o': CAST(0 AS TINYINT)}}")),
            CmpOp::Gt => q_lo_parts.push(format!("{{'v': {e}, 'o': CAST(1 AS TINYINT)}}")),
            CmpOp::Le => q_hi_parts.push(format!("{{'v': {e}, 'c': CAST(1 AS TINYINT)}}")),
            CmpOp::Lt => q_hi_parts.push(format!("{{'v': {e}, 'c': CAST(0 AS TINYINT)}}")),
            CmpOp::Eq => {
                q_lo_parts.push(format!("{{'v': {e}, 'o': CAST(0 AS TINYINT)}}"));
                q_hi_parts.push(format!("{{'v': {e}, 'c': CAST(1 AS TINYINT)}}"));
            }
            CmpOp::Ne => return None,
        }
    }

    let iid = intervals.iter().position(|x| x == iv)?;
    let (tb, mut ctes) = tick_bounds_sql(iv, iid, s_ts, limit, &stats.max_abs_ts_scaled)?;

    let p_tbl = RelSymbolTable::table_name(p_rel_id);
    let p_where = if p_eqs.is_empty() {
        String::new()
    } else {
        format!(" WHERE {}", p_eqs.join(" AND "))
    };
    let p_open = matches!(p_bound.op, CmpOp::Gt | CmpOp::Lt);
    let p_struct = if p_is_lower {
        format!("{{'v': {p_expr}, 'o': CAST({} AS TINYINT)}}", if p_open { 1 } else { 0 })
    } else {
        format!("{{'v': {p_expr}, 'c': CAST({} AS TINYINT)}}", if p_open { 0 } else { 1 })
    };
    let p_agg = if p_is_lower {
        format!("MIN({p_struct})")
    } else {
        format!("MAX({p_struct})")
    };
    ctes.push((
        "opt_sp_tick".to_owned(),
        format!("SELECT f.pos AS pos, {p_agg} AS pb FROM {p_tbl} f{p_where} GROUP BY f.pos"),
    ));
    ctes.push((
        "opt_sp_full".to_owned(),
        "SELECT t.pos AS pos, pt.pb AS pb, \
         MAX(CASE WHEN pt.pos IS NULL THEN t.pos ELSE -1 END) OVER (ORDER BY t.pos ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) AS last_empty \
         FROM ticks t LEFT JOIN opt_sp_tick pt ON pt.pos = t.pos"
            .to_owned(),
    ));

    let q_tbl = RelSymbolTable::table_name(q_rel_id);
    let q_where = if q_eqs.is_empty() {
        String::new()
    } else {
        format!(" WHERE {}", q_eqs.join(" AND "))
    };
    let q_lo_expr = fold_nonnull_ext(&q_lo_parts, ">");
    let q_hi_expr = fold_nonnull_ext(&q_hi_parts, "<");
    let q_valid_filter = match (&q_lo_expr, &q_hi_expr) {
        (Some(l), Some(h)) => format!("({l}).v < ({h}).v OR (({l}).v = ({h}).v AND ({l}).o = 0 AND ({h}).c = 1)"),
        _ => "true".to_owned(),
    };
    let q_pick_expr = if p_is_lower {
        match &q_hi_expr {
            Some(h) => format!("MAX(CASE WHEN {q_valid_filter} THEN {h} END)"),
            None => "MAX(CASE WHEN true THEN {'v': CAST(0 AS HUGEINT), 'c': CAST(2 AS TINYINT)} END)".to_owned(),
        }
    } else {
        match &q_lo_expr {
            Some(l) => format!("MIN(CASE WHEN {q_valid_filter} THEN {l} END)"),
            None => "MIN(CASE WHEN true THEN {'v': CAST(0 AS HUGEINT), 'o': CAST(-1 AS TINYINT)} END)".to_owned(),
        }
    };
    let q_has_unbounded_side = (p_is_lower && q_hi_expr.is_none()) || (!p_is_lower && q_lo_expr.is_none());
    ctes.push((
        "opt_sq_tick".to_owned(),
        format!("SELECT f.pos AS pos, {q_pick_expr} AS qb FROM {q_tbl} f{q_where} GROUP BY f.pos"),
    ));

    let pair_cte = "opt_spq_pairs".to_owned();
    let req_agg = if p_is_lower { "MAX" } else { "MIN" };
    ctes.push((
        pair_cte.clone(),
        format!(
            "SELECT w.pos AS target, w.u_hi AS u_hi, j.pos AS jpos, q.qb AS qb, \
             {req_agg}(LAG(j.pb) OVER (PARTITION BY w.pos ORDER BY j.pos DESC)) OVER (PARTITION BY w.pos ORDER BY j.pos DESC ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) AS req_m \
             FROM {tb} w \
             JOIN opt_sp_full le ON le.pos = w.pos \
             JOIN opt_sp_full j ON j.pos BETWEEN GREATEST(w.u_lo, le.last_empty) AND w.pos \
             LEFT JOIN opt_sq_tick q ON q.pos = j.pos \
             WHERE w.u_lo >= 0 AND w.u_hi >= 0 AND w.u_lo <= w.u_hi"
        ),
    ));

    // Wait: DuckDB forbids nesting window functions in one SELECT expression; split into two clean steps.
    ctes.pop();
    ctes.push((
        "opt_spq_lag".to_owned(),
        format!(
            "SELECT w.pos AS target, w.u_hi AS u_hi, j.pos AS jpos, q.qb AS qb, \
             LAG(j.pb) OVER (PARTITION BY w.pos ORDER BY j.pos DESC) AS next_pb \
             FROM {tb} w \
             JOIN opt_sp_full le ON le.pos = w.pos \
             JOIN opt_sp_full j ON j.pos BETWEEN GREATEST(w.u_lo, le.last_empty) AND w.pos \
             LEFT JOIN opt_sq_tick q ON q.pos = j.pos \
             WHERE w.u_lo >= 0 AND w.u_hi >= 0 AND w.u_lo <= w.u_hi"
        ),
    ));
    ctes.push((
        pair_cte.clone(),
        format!(
            "SELECT target, u_hi, jpos, qb, \
             {req_agg}(next_pb) OVER (PARTITION BY target ORDER BY jpos DESC ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) AS req_m \
             FROM opt_spq_lag"
        ),
    ));

    let match_cond = if q_has_unbounded_side {
        "true".to_owned()
    } else if p_is_lower {
        "req_m IS NULL OR req_m.v < qb.v OR (req_m.v = qb.v AND req_m.o = 0 AND qb.c = 1)".to_owned()
    } else {
        "req_m IS NULL OR qb.v < req_m.v OR (qb.v = req_m.v AND qb.o = 0 AND req_m.c = 1)".to_owned()
    };

    let root = "opt_since_halfline".to_owned();
    ctes.push((
        root.clone(),
        format!(
            "SELECT DISTINCT target AS pos FROM {pair_cte} \
             WHERE jpos <= u_hi AND qb IS NOT NULL AND ({match_cond})"
        ),
    ));
    Some((ctes, root))
}

fn fold_nonnull_ext(exprs: &[String], cmp_sym: &str) -> Option<String> {
    let mut it = exprs.iter();
    let mut acc = it.next()?.clone();
    for e in it {
        acc = format!("CASE WHEN ({e}) {cmp_sym} ({acc}) THEN ({e}) ELSE ({acc}) END");
    }
    Some(acc)
}
