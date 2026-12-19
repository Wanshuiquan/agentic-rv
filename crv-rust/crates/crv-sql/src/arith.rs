//! Two-tier certified exact arithmetic for `crv-sql`:
//! - `ScaledHugeInt`: static LCM scaling + polynomial degree homogenization + `BigInt` bound check `<= i128::MAX`
//! - `ExactBigArith`: canonical `VARCHAR` representation + safe-Rust `VArrowScalar` exact evaluation.

use crv_core::num::BigRat;
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, Interval, Poly, RightBound,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::SqlArithTier;
use crate::ra::{resolve_var, sql_quote_str};

/// Canonical normalized rational string: `"0/1"` for zero, else `"num/den"` with `den > 0, gcd(|num|, den) == 1`.
pub fn canonical_rat_str(r: &ExactRat) -> String {
    let br = r.to_big_rational();
    canonical_bigrat_str(&br)
}

pub fn canonical_bigrat_str(br: &BigRational) -> String {
    if br.is_zero() {
        return "0/1".to_owned();
    }
    let n = br.numer();
    let d = br.denom();
    debug_assert!(d.is_positive());
    format!("{n}/{d}")
}

/// Parse canonical `"num/den"` (or integer `"num"`) into `BigRational`, guaranteeing `den > 0` and reduced form.
pub fn parse_canonical_rat(s: &str) -> Result<BigRational, String> {
    if let Some((ns, ds)) = s.split_once('/') {
        let n = ns
            .parse::<BigInt>()
            .map_err(|e| format!("invalid rational numerator '{ns}': {e}"))?;
        let d = ds
            .parse::<BigInt>()
            .map_err(|e| format!("invalid rational denominator '{ds}': {e}"))?;
        if !d.is_positive() {
            return Err(format!("non-positive rational denominator in '{s}'"));
        }
        Ok(BigRational::new(n, d))
    } else {
        let n = s
            .parse::<BigInt>()
            .map_err(|e| format!("invalid rational integer '{s}': {e}"))?;
        Ok(BigRational::from_integer(n))
    }
}

/// Canonical normalized integer string (base-10, no leading zeros, `"0"` for zero).
pub fn canonical_int_str(v: &ExactInt) -> String {
    v.to_bigint().to_string()
}

pub fn parse_canonical_int(s: &str) -> Result<BigInt, String> {
    s.parse::<BigInt>()
        .map_err(|e| format!("invalid integer '{s}': {e}"))
}

pub fn exact_rat_is_wf(r: &ExactRat) -> bool {
    match r {
        ExactRat::Small { den, .. } => *den > 0,
        ExactRat::Big(b) => b.den_bigint().is_positive(),
    }
}

pub fn gcd_bigint(mut a: BigInt, mut b: BigInt) -> BigInt {
    a = a.abs();
    b = b.abs();
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

pub fn lcm_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    if a.is_zero() || b.is_zero() {
        return BigInt::one();
    }
    let aa = a.abs();
    let bb = b.abs();
    let g = gcd_bigint(aa.clone(), bb.clone());
    (aa / g) * bb
}

pub fn i128_max_bigint() -> BigInt {
    BigInt::from(i128::MAX)
}

pub fn eval_cmp_op(op: CmpOp, lhs: &BigRational, rhs: &BigRational) -> bool {
    match op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::Ne => lhs != rhs,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Gt => lhs > rhs,
        CmpOp::Ge => lhs >= rhs,
    }
}

pub fn eval_cmp_op_int(op: CmpOp, lhs: &BigInt, rhs: &BigInt) -> bool {
    match op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::Ne => lhs != rhs,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Gt => lhs > rhs,
        CmpOp::Ge => lhs >= rhs,
    }
}

pub fn cmp_op_sql(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "=",
        CmpOp::Ne => "<>",
        CmpOp::Lt => "<",
        CmpOp::Le => "<=",
        CmpOp::Gt => ">",
        CmpOp::Ge => ">=",
    }
}

pub fn bigrat_to_exact_rat(br: BigRational) -> ExactRat {
    ExactRat::Big(BigRat(br)).clone_rat()
}

pub fn scale_rat_exact(r: &ExactRat, scale: &BigInt) -> Option<BigInt> {
    let br = r.to_big_rational();
    let scaled = br * BigRational::from_integer(scale.clone());
    if scaled.denom().is_one() {
        Some(scaled.numer().clone())
    } else {
        None
    }
}

pub fn bigint_pow(base: &BigInt, exp: usize) -> BigInt {
    let mut acc = BigInt::one();
    let mut b = base.clone();
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            acc *= &b;
        }
        e >>= 1;
        if e > 0 {
            b = &b * &b;
        }
    }
    acc
}

pub(crate) fn bigint_pow_bounded(base: &BigInt, exp: usize, limit: &BigInt) -> Option<BigInt> {
    if exp == 0 {
        return Some(BigInt::one());
    }
    if base.is_one() {
        return Some(BigInt::one());
    }
    let mut acc = BigInt::one();
    let mut b = base.clone();
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            acc *= &b;
            if acc.abs() > *limit {
                return None;
            }
        }
        e >>= 1;
        if e > 0 {
            b = &b * &b;
            if b.abs() > *limit {
                // Only reject if remaining exponent bits actually need `b` (e > 0 guaranteed).
                return None;
            }
        }
    }
    Some(acc)
}

/// Certified scaling plan for a single query execution (either Real or Int).
#[derive(Debug, Clone)]
pub enum RealArithPlan {
    ScaledHugeInt {
        s_data: i128,
        s_ts: i128,
        env_scaled: Vec<i128>,
    },
    ExactBigArith {
        env_canon: Vec<String>,
    },
}

impl RealArithPlan {
    pub fn tier(&self) -> SqlArithTier {
        match self {
            RealArithPlan::ScaledHugeInt { .. } => SqlArithTier::ScaledHugeInt,
            RealArithPlan::ExactBigArith { .. } => SqlArithTier::ExactBigArith,
        }
    }
}

#[derive(Debug, Clone)]
pub enum IntArithPlan {
    ScaledHugeInt {
        s_ts: i128,
        env_vals: Vec<i128>,
    },
    ExactBigArith {
        env_canon: Vec<String>,
    },
}

impl IntArithPlan {
    pub fn tier(&self) -> SqlArithTier {
        match self {
            IntArithPlan::ScaledHugeInt { .. } => SqlArithTier::ScaledHugeInt,
            IntArithPlan::ExactBigArith { .. } => SqlArithTier::ExactBigArith,
        }
    }
}

fn collect_real_formula_stats(
    f: &CoreFormula,
    s_data: &mut BigInt,
    s_ts: &mut BigInt,
    max_abs_bound: &mut BigInt,
) {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(atom) => {
                for poly in [&atom.lhs, &atom.rhs] {
                    let mut pstack = vec![poly];
                    while let Some(pn) = pstack.pop() {
                        match pn {
                            Poly::Const(q) => {
                                let br = q.to_big_rational();
                                *s_data = lcm_bigint(s_data, br.denom());
                            }
                            Poly::Var(_) => {}
                            Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                                pstack.push(b);
                                pstack.push(a);
                            }
                        }
                    }
                }
            }
            CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => stack.push(p),
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            CoreFormula::Prev(i, p)
            | CoreFormula::Once(i, p)
            | CoreFormula::Next(i, p)
            | CoreFormula::Eventually(i, p) => {
                collect_interval_stats(i, s_ts, max_abs_bound);
                stack.push(p);
            }
            CoreFormula::Since(i, p, q) | CoreFormula::Until(i, p, q) => {
                collect_interval_stats(i, s_ts, max_abs_bound);
                stack.push(q);
                stack.push(p);
            }
        }
    }
}

fn collect_int_formula_stats(
    f: &IntFormula,
    s_ts: &mut BigInt,
    max_abs_bound: &mut BigInt,
) {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
            IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => stack.push(p),
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            IntFormula::Prev(i, p)
            | IntFormula::Once(i, p)
            | IntFormula::Next(i, p)
            | IntFormula::Eventually(i, p) => {
                collect_interval_stats(i, s_ts, max_abs_bound);
                stack.push(p);
            }
            IntFormula::Since(i, p, q) | IntFormula::Until(i, p, q) => {
                collect_interval_stats(i, s_ts, max_abs_bound);
                stack.push(q);
                stack.push(p);
            }
        }
    }
}

fn collect_interval_stats(i: &Interval, s_ts: &mut BigInt, max_abs_bound_rat_num: &mut BigInt) {
    let bl = i.left.to_big_rational();
    *s_ts = lcm_bigint(s_ts, bl.denom());
    let _ = max_abs_bound_rat_num;
    if let RightBound::Finite(u) = &i.right {
        let bu = u.to_big_rational();
        *s_ts = lcm_bigint(s_ts, bu.denom());
    }
}

pub(crate) fn check_real_poly_bound(
    poly: &Poly,
    depth: usize,
    s_data: &BigInt,
    max_abs_data_scaled: &BigInt,
    env_scaled: &[BigInt],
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
            Op::Enter(node) => match node {
                Poly::Const(q) => {
                    let br = q.to_big_rational();
                    if br.denom().is_one() {
                        let b = br.numer().abs();
                        if b > *limit {
                            return None;
                        }
                        vals.push((0, b));
                    } else {
                        let scaled = scale_rat_exact(q, s_data)?;
                        let b = scaled.abs();
                        if b > *limit {
                            return None;
                        }
                        vals.push((1, b));
                    }
                }
                Poly::Var(v) => {
                    let b = match resolve_var(*v, depth) {
                        Ok(_) => max_abs_data_scaled.clone(),
                        Err(eidx) => env_scaled.get(eidx)?.abs(),
                    };
                    if b > *limit {
                        return None;
                    }
                    vals.push((1, b));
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
                let sa = ba * fa;
                if sa > *limit {
                    return None;
                }
                let sb = bb * fb;
                if sb > *limit {
                    return None;
                }
                let sum = sa + sb;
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

pub(crate) fn check_int_poly_bound(
    poly: &IntPoly,
    depth: usize,
    max_abs_data: &BigInt,
    env_vals: &[BigInt],
    limit: &BigInt,
) -> Option<BigInt> {
    enum Op<'a> {
        Enter(&'a IntPoly),
        ExitAdd,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(poly)];
    let mut vals: Vec<BigInt> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntPoly::Const(c) => {
                    let b = c.to_bigint().abs();
                    if b > *limit {
                        return None;
                    }
                    vals.push(b);
                }
                IntPoly::Var(v) => {
                    let b = match resolve_var(*v, depth) {
                        Ok(_) => max_abs_data.clone(),
                        Err(eidx) => env_vals.get(eidx)?.abs(),
                    };
                    if b > *limit {
                        return None;
                    }
                    vals.push(b);
                }
                IntPoly::Add(a, b) | IntPoly::Sub(a, b) => {
                    ops.push(Op::ExitAdd);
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
                let bb = vals.pop()?;
                let ba = vals.pop()?;
                let sum = ba + bb;
                if sum > *limit {
                    return None;
                }
                vals.push(sum);
            }
            Op::ExitMul => {
                let bb = vals.pop()?;
                let ba = vals.pop()?;
                let prod = ba * bb;
                if prod > *limit {
                    return None;
                }
                vals.push(prod);
            }
        }
    }
    vals.pop()
}

fn check_real_formula_bounds(
    f: &CoreFormula,
    s_data: &BigInt,
    s_ts: &BigInt,
    max_abs_data_scaled: &BigInt,
    max_abs_ts_scaled: &BigInt,
    max_global_pos: &BigInt,
    env_scaled: &[BigInt],
    limit: &BigInt,
) -> bool {
    // Timestamp difference and ASOF join shift bounds.
    if max_abs_ts_scaled * BigInt::from(2) > *limit {
        return false;
    }
    let mut stack = vec![(f, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        match node {
            CoreFormula::Atom(atom) => {
                let Some((dl, bl)) =
                    check_real_poly_bound(&atom.lhs, depth, s_data, max_abs_data_scaled, env_scaled, limit)
                else {
                    return false;
                };
                let Some((dr, br)) =
                    check_real_poly_bound(&atom.rhs, depth, s_data, max_abs_data_scaled, env_scaled, limit)
                else {
                    return false;
                };
                let d = dl.max(dr);
                let Some(fl) = bigint_pow_bounded(s_data, d - dl, limit) else {
                    return false;
                };
                let Some(fr) = bigint_pow_bounded(s_data, d - dr, limit) else {
                    return false;
                };
                if bl * fl > *limit || br * fr > *limit {
                    return false;
                }
            }
            CoreFormula::Rel { .. } => {}
            CoreFormula::Tp(_) => {
                if max_global_pos * s_data > *limit {
                    return false;
                }
            }
            CoreFormula::Neg(p) => stack.push((p, depth)),
            CoreFormula::ExAdom(p) => stack.push((p, depth + 1)),
            CoreFormula::ExR(_) => return false,
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push((q, depth));
                stack.push((p, depth));
            }
            CoreFormula::Prev(i, p)
            | CoreFormula::Once(i, p)
            | CoreFormula::Next(i, p)
            | CoreFormula::Eventually(i, p) => {
                if !check_interval_bounds(i, s_ts, max_abs_ts_scaled, limit) {
                    return false;
                }
                stack.push((p, depth));
            }
            CoreFormula::Since(i, p, q) | CoreFormula::Until(i, p, q) => {
                if !check_interval_bounds(i, s_ts, max_abs_ts_scaled, limit) {
                    return false;
                }
                stack.push((q, depth));
                stack.push((p, depth));
            }
        }
    }
    true
}

fn check_int_formula_bounds(
    f: &IntFormula,
    s_ts: &BigInt,
    max_abs_data: &BigInt,
    max_abs_ts_scaled: &BigInt,
    env_vals: &[BigInt],
    limit: &BigInt,
) -> bool {
    if max_abs_ts_scaled * BigInt::from(2) > *limit {
        return false;
    }
    let mut stack = vec![(f, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        match node {
            IntFormula::Atom(atom) => match atom {
                IntArithAtom::Cmp { lhs, rhs, .. } => {
                    if check_int_poly_bound(lhs, depth, max_abs_data, env_vals, limit).is_none()
                        || check_int_poly_bound(rhs, depth, max_abs_data, env_vals, limit).is_none()
                    {
                        return false;
                    }
                }
                IntArithAtom::Congr { expr, modulus, .. } => {
                    if *modulus == 0 {
                        return false;
                    }
                    let two_m = BigInt::from(*modulus) * BigInt::from(2);
                    if two_m > *limit {
                        return false;
                    }
                    if check_int_poly_bound(expr, depth, max_abs_data, env_vals, limit).is_none() {
                        return false;
                    }
                }
            },
            IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
            IntFormula::Neg(p) => stack.push((p, depth)),
            IntFormula::ExAdom(p) => stack.push((p, depth + 1)),
            IntFormula::ExZ(_) => return false,
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                stack.push((q, depth));
                stack.push((p, depth));
            }
            IntFormula::Prev(i, p)
            | IntFormula::Once(i, p)
            | IntFormula::Next(i, p)
            | IntFormula::Eventually(i, p) => {
                if !check_interval_bounds(i, s_ts, max_abs_ts_scaled, limit) {
                    return false;
                }
                stack.push((p, depth));
            }
            IntFormula::Since(i, p, q) | IntFormula::Until(i, p, q) => {
                if !check_interval_bounds(i, s_ts, max_abs_ts_scaled, limit) {
                    return false;
                }
                stack.push((q, depth));
                stack.push((p, depth));
            }
        }
    }
    true
}

fn check_interval_bounds(
    i: &Interval,
    s_ts: &BigInt,
    max_abs_ts_scaled: &BigInt,
    limit: &BigInt,
) -> bool {
    let Some(l_scaled) = scale_rat_exact(&i.left, s_ts) else {
        return false;
    };
    if l_scaled.abs() > *limit || max_abs_ts_scaled + l_scaled.abs() > *limit {
        return false;
    }
    if let RightBound::Finite(u) = &i.right {
        let Some(u_scaled) = scale_rat_exact(u, s_ts) else {
            return false;
        };
        if u_scaled.abs() > *limit || max_abs_ts_scaled + u_scaled.abs() > *limit {
            return false;
        }
    }
    true
}

/// Build a candidate `ScaledHugeInt` plan and `OptTraceStats` directly from `orig` + `trace` + `env`
/// (ignoring `ExR`/`ExZ` nodes; `opt_plan` performs its own full `BigInt <= i128::MAX` proof before accepting).
pub fn try_orig_real_scaled_plan(
    orig: &CoreFormula,
    env: &[ExactRat],
    trace: &IndexedTrace,
) -> Option<(RealArithPlan, OptTraceStats)> {
    let limit = i128_max_bigint();
    let mut s_data = BigInt::one();
    let mut s_ts = BigInt::one();
    let mut dummy = BigInt::zero();
    collect_real_formula_stats(orig, &mut s_data, &mut s_ts, &mut dummy);
    for e in env {
        s_data = lcm_bigint(&s_data, e.to_big_rational().denom());
        if s_data > limit {
            return None;
        }
    }
    for ts in trace.ts() {
        s_ts = lcm_bigint(&s_ts, ts.to_big_rational().denom());
        if s_ts > limit {
            return None;
        }
    }
    for snap in trace.snapshots() {
        for (_, tuples) in snap.relations() {
            for tuple in tuples {
                for val in tuple {
                    s_data = lcm_bigint(&s_data, val.to_big_rational().denom());
                    if s_data > limit {
                        return None;
                    }
                }
            }
        }
    }
    let mut env_scaled = Vec::with_capacity(env.len());
    for e in env {
        let sv = scale_rat_exact(e, &s_data)?;
        if sv.abs() > limit {
            return None;
        }
        env_scaled.push(sv.to_i128()?);
    }
    let s_data_i128 = s_data.to_i128()?;
    let s_ts_i128 = s_ts.to_i128()?;
    let plan = RealArithPlan::ScaledHugeInt {
        s_data: s_data_i128,
        s_ts: s_ts_i128,
        env_scaled,
    };
    let stats = OptTraceStats::from_real_trace(trace, &plan)?;
    Some((plan, stats))
}

/// Build a candidate `ScaledHugeInt` plan and `OptTraceStats` directly from integer `orig` + `trace` + `env`.
pub fn try_orig_int_scaled_plan(
    orig: &IntFormula,
    env: &[ExactInt],
    trace: &IntIndexedTrace,
) -> Option<(IntArithPlan, OptTraceStats)> {
    let limit = i128_max_bigint();
    let mut s_ts = BigInt::one();
    let mut dummy = BigInt::zero();
    collect_int_formula_stats(orig, &mut s_ts, &mut dummy);
    for ts in trace.ts() {
        s_ts = lcm_bigint(&s_ts, ts.to_big_rational().denom());
        if s_ts > limit {
            return None;
        }
    }
    let mut env_vals = Vec::with_capacity(env.len());
    for e in env {
        let bi = e.to_bigint();
        if bi.abs() > limit {
            return None;
        }
        env_vals.push(bi.to_i128()?);
    }
    let s_ts_i128 = s_ts.to_i128()?;
    let plan = IntArithPlan::ScaledHugeInt {
        s_ts: s_ts_i128,
        env_vals,
    };
    let stats = OptTraceStats::from_int_trace(trace, &plan)?;
    Some((plan, stats))
}

/// Select the certified arithmetic tier for a real query on a concrete trace (or preview with `trace = None`).
pub fn plan_real_arith(
    collapsed: &CoreFormula,
    env: &[ExactRat],
    trace: Option<&IndexedTrace>,
    forced: Option<SqlArithTier>,
) -> RealArithPlan {
    let exact = || RealArithPlan::ExactBigArith {
        env_canon: env.iter().map(canonical_rat_str).collect(),
    };
    if forced == Some(SqlArithTier::ExactBigArith) {
        return exact();
    }
    let limit = i128_max_bigint();
    let mut s_data = BigInt::one();
    let mut s_ts = BigInt::one();
    let mut dummy = BigInt::zero();
    collect_real_formula_stats(collapsed, &mut s_data, &mut s_ts, &mut dummy);

    for e in env {
        s_data = lcm_bigint(&s_data, e.to_big_rational().denom());
        if s_data > limit {
            return exact();
        }
    }

    if let Some(tr) = trace {
        for ts in tr.ts() {
            s_ts = lcm_bigint(&s_ts, ts.to_big_rational().denom());
            if s_ts > limit {
                return exact();
            }
        }
        for snap in tr.snapshots() {
            for (_, tuples) in snap.relations() {
                for tuple in tuples {
                    for val in tuple {
                        s_data = lcm_bigint(&s_data, val.to_big_rational().denom());
                        if s_data > limit {
                            return exact();
                        }
                    }
                }
            }
        }
    }

    if s_data > limit || s_ts > limit {
        return exact();
    }

    let mut env_scaled_big = Vec::with_capacity(env.len());
    for e in env {
        let Some(sv) = scale_rat_exact(e, &s_data) else {
            return exact();
        };
        if sv.abs() > limit {
            return exact();
        }
        env_scaled_big.push(sv);
    }

    let mut max_abs_data_scaled = BigInt::zero();
    let mut max_abs_ts_scaled = BigInt::zero();
    let mut max_global_pos = BigInt::zero();
    if let Some(tr) = trace {
        for ts in tr.ts() {
            let Some(st) = scale_rat_exact(ts, &s_ts) else {
                return exact();
            };
            let a = st.abs();
            if a > limit {
                return exact();
            }
            if a > max_abs_ts_scaled {
                max_abs_ts_scaled = a;
            }
        }
        for snap in tr.snapshots() {
            for (_, tuples) in snap.relations() {
                for tuple in tuples {
                    for val in tuple {
                        let Some(sv) = scale_rat_exact(val, &s_data) else {
                            return exact();
                        };
                        let a = sv.abs();
                        if a > limit {
                            return exact();
                        }
                        if a > max_abs_data_scaled {
                            max_abs_data_scaled = a;
                        }
                    }
                }
            }
        }
        if !tr.ts().is_empty() {
            let last_g = tr.base_idx().saturating_add(tr.ts().len() - 1);
            max_global_pos = BigInt::from(last_g);
        }
    }

    if !check_real_formula_bounds(
        collapsed,
        &s_data,
        &s_ts,
        &max_abs_data_scaled,
        &max_abs_ts_scaled,
        &max_global_pos,
        &env_scaled_big,
        &limit,
    ) {
        return exact();
    }

    let Some(s_data_i128) = s_data.to_i128() else {
        return exact();
    };
    let Some(s_ts_i128) = s_ts.to_i128() else {
        return exact();
    };
    let mut env_scaled = Vec::with_capacity(env_scaled_big.len());
    for v in &env_scaled_big {
        let Some(vi) = v.to_i128() else {
            return exact();
        };
        env_scaled.push(vi);
    }

    RealArithPlan::ScaledHugeInt {
        s_data: s_data_i128,
        s_ts: s_ts_i128,
        env_scaled,
    }
}

/// Select the certified arithmetic tier for an integer query on a concrete trace (or preview with `trace = None`).
pub fn plan_int_arith(
    collapsed: &IntFormula,
    env: &[ExactInt],
    trace: Option<&IntIndexedTrace>,
    forced: Option<SqlArithTier>,
) -> IntArithPlan {
    let exact = || IntArithPlan::ExactBigArith {
        env_canon: env.iter().map(canonical_int_str).collect(),
    };
    if forced == Some(SqlArithTier::ExactBigArith) {
        return exact();
    }
    let limit = i128_max_bigint();
    let mut s_ts = BigInt::one();
    let mut dummy = BigInt::zero();
    collect_int_formula_stats(collapsed, &mut s_ts, &mut dummy);

    if let Some(tr) = trace {
        for ts in tr.ts() {
            s_ts = lcm_bigint(&s_ts, ts.to_big_rational().denom());
            if s_ts > limit {
                return exact();
            }
        }
    }
    if s_ts > limit {
        return exact();
    }

    let mut env_big = Vec::with_capacity(env.len());
    for e in env {
        let bi = e.to_bigint();
        if bi.abs() > limit {
            return exact();
        }
        env_big.push(bi);
    }

    let mut max_abs_data = BigInt::zero();
    let mut max_abs_ts_scaled = BigInt::zero();
    if let Some(tr) = trace {
        for ts in tr.ts() {
            let Some(st) = scale_rat_exact(ts, &s_ts) else {
                return exact();
            };
            let a = st.abs();
            if a > limit {
                return exact();
            }
            if a > max_abs_ts_scaled {
                max_abs_ts_scaled = a;
            }
        }
        for snap in tr.snapshots() {
            for (_, tuples) in snap.relations() {
                for tuple in tuples {
                    for val in tuple {
                        let a = val.to_bigint().abs();
                        if a > limit {
                            return exact();
                        }
                        if a > max_abs_data {
                            max_abs_data = a;
                        }
                    }
                }
            }
        }
    }

    if !check_int_formula_bounds(
        collapsed,
        &s_ts,
        &max_abs_data,
        &max_abs_ts_scaled,
        &env_big,
        &limit,
    ) {
        return exact();
    }

    let Some(s_ts_i128) = s_ts.to_i128() else {
        return exact();
    };
    let mut env_vals = Vec::with_capacity(env_big.len());
    for v in &env_big {
        let Some(vi) = v.to_i128() else {
            return exact();
        };
        env_vals.push(vi);
    }

    IntArithPlan::ScaledHugeInt {
        s_ts: s_ts_i128,
        env_vals,
    }
}

/// Optional trace metadata passed to `SqlPlanMode::Optimized` so certified window
/// rewrites can verify exact `i128::MAX` bounds and distinguish strictly monotone clocks
/// from clocks with equal-timestamp ties.
#[derive(Debug, Clone)]
pub struct OptTraceStats {
    pub strictly_mono_ts: bool,
    pub max_abs_data_scaled: BigInt,
    pub max_abs_ts_scaled: BigInt,
}

impl OptTraceStats {
    pub fn from_real_trace(trace: &IndexedTrace, plan: &RealArithPlan) -> Option<Self> {
        let strictly_mono_ts = trace.ts().windows(2).all(|w| w[0].lt_rat(&w[1]));
        let RealArithPlan::ScaledHugeInt { s_data, s_ts, .. } = plan else {
            return None;
        };
        let s_d = BigInt::from(*s_data);
        let s_t = BigInt::from(*s_ts);
        let mut max_abs_ts_scaled = BigInt::zero();
        for ts in trace.ts() {
            let st = scale_rat_exact(ts, &s_t)?;
            max_abs_ts_scaled = max_abs_ts_scaled.max(st.abs());
        }
        let mut max_abs_data_scaled = BigInt::zero();
        for snap in trace.snapshots() {
            for (_, tuples) in snap.relations() {
                for tup in tuples {
                    for v in tup {
                        let sv = scale_rat_exact(v, &s_d)?;
                        max_abs_data_scaled = max_abs_data_scaled.max(sv.abs());
                    }
                }
            }
        }
        Some(Self {
            strictly_mono_ts,
            max_abs_data_scaled,
            max_abs_ts_scaled,
        })
    }

    pub fn from_int_trace(trace: &IntIndexedTrace, plan: &IntArithPlan) -> Option<Self> {
        let strictly_mono_ts = trace.ts().windows(2).all(|w| w[0].lt_rat(&w[1]));
        let IntArithPlan::ScaledHugeInt { s_ts, .. } = plan else {
            return None;
        };
        let s_t = BigInt::from(*s_ts);
        let mut max_abs_ts_scaled = BigInt::zero();
        for ts in trace.ts() {
            let st = scale_rat_exact(ts, &s_t)?;
            max_abs_ts_scaled = max_abs_ts_scaled.max(st.abs());
        }
        let mut max_abs_data_scaled = BigInt::zero();
        for snap in trace.snapshots() {
            for (_, tuples) in snap.relations() {
                for tup in tuples {
                    for v in tup {
                        max_abs_data_scaled = max_abs_data_scaled.max(v.to_bigint().abs());
                    }
                }
            }
        }
        Some(Self {
            strictly_mono_ts,
            max_abs_data_scaled,
            max_abs_ts_scaled,
        })
    }
}

/// Check whether a streaming real batch still fits inside an existing `RealArithPlan`.
pub fn real_batch_fits_plan(
    collapsed: &CoreFormula,
    env: &[ExactRat],
    plan: &RealArithPlan,
    batch_max_ts_abs: &BigInt,
    batch_max_data_abs: &BigInt,
    batch_max_global_pos: usize,
) -> bool {
    let RealArithPlan::ScaledHugeInt {
        s_data,
        s_ts,
        env_scaled,
    } = plan
    else {
        return true;
    };
    let _ = env;
    let limit = i128_max_bigint();
    let s_d = BigInt::from(*s_data);
    let s_t = BigInt::from(*s_ts);
    let env_big: Vec<BigInt> = env_scaled.iter().copied().map(BigInt::from).collect();
    check_real_formula_bounds(
        collapsed,
        &s_d,
        &s_t,
        batch_max_data_abs,
        batch_max_ts_abs,
        &BigInt::from(batch_max_global_pos),
        &env_big,
        &limit,
    )
}

/// Check whether a streaming int batch still fits inside an existing `IntArithPlan`.
pub fn int_batch_fits_plan(
    collapsed: &IntFormula,
    plan: &IntArithPlan,
    batch_max_ts_abs: &BigInt,
    batch_max_data_abs: &BigInt,
) -> bool {
    let IntArithPlan::ScaledHugeInt { s_ts, env_vals } = plan else {
        return true;
    };
    let limit = i128_max_bigint();
    let s_t = BigInt::from(*s_ts);
    let env_big: Vec<BigInt> = env_vals.iter().copied().map(BigInt::from).collect();
    check_int_formula_bounds(
        collapsed,
        &s_t,
        batch_max_data_abs,
        batch_max_ts_abs,
        &env_big,
        &limit,
    )
}

pub fn hugeint_lit(v: i128) -> String {
    format!("CAST({v} AS HUGEINT)")
}

pub fn hugeint_lit_big(v: &BigInt) -> String {
    format!("CAST({v} AS HUGEINT)")
}

/// Render a variable expression under `RealArithPlan` at context alias `ctx_alias` and `ExAdom` depth `depth`.
pub fn render_real_var(plan: &RealArithPlan, ctx_alias: &str, v: usize, depth: usize) -> String {
    match resolve_var(v, depth) {
        Ok(col_idx) => format!("{ctx_alias}.c_{col_idx}"),
        Err(env_idx) => match plan {
            RealArithPlan::ScaledHugeInt { env_scaled, .. } => hugeint_lit(env_scaled[env_idx]),
            RealArithPlan::ExactBigArith { env_canon } => sql_quote_str(&env_canon[env_idx]),
        },
    }
}

/// Render a variable expression under `IntArithPlan` at context alias `ctx_alias` and `ExAdom` depth `depth`.
pub fn render_int_var(plan: &IntArithPlan, ctx_alias: &str, v: usize, depth: usize) -> String {
    match resolve_var(v, depth) {
        Ok(col_idx) => format!("{ctx_alias}.c_{col_idx}"),
        Err(env_idx) => match plan {
            IntArithPlan::ScaledHugeInt { env_vals, .. } => hugeint_lit(env_vals[env_idx]),
            IntArithPlan::ExactBigArith { env_canon } => sql_quote_str(&env_canon[env_idx]),
        },
    }
}

/// Render a homogenized scaled real `Poly` expression with custom variable resolver: `(sql_expr, degree)`.
pub fn render_real_poly_scaled_with(
    poly: &Poly,
    s_data: i128,
    var_sql: &dyn Fn(usize) -> String,
) -> (String, usize) {
    let s_big = BigInt::from(s_data);
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd(&'static str),
        ExitMul,
    }
    let mut ops = vec![Op::Enter(poly)];
    let mut vals: Vec<(String, usize)> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(q) => {
                    let br = q.to_big_rational();
                    if br.denom().is_one() {
                        vals.push((hugeint_lit_big(br.numer()), 0));
                    } else {
                        let sv = scale_rat_exact(q, &s_big).expect("certified scale factor");
                        vals.push((hugeint_lit_big(&sv), 1));
                    }
                }
                Poly::Var(v) => vals.push((var_sql(*v), 1)),
                Poly::Add(a, b) => {
                    ops.push(Op::ExitAdd("+"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Sub(a, b) => {
                    ops.push(Op::ExitAdd("-"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Mul(a, b) => {
                    ops.push(Op::ExitMul);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitAdd(sym) => {
                let (eb, db) = vals.pop().unwrap();
                let (ea, da) = vals.pop().unwrap();
                let d = da.max(db);
                let sa = scale_sql_by_pow(ea, &s_big, d - da);
                let sb = scale_sql_by_pow(eb, &s_big, d - db);
                vals.push((format!("({sa} {sym} {sb})"), d));
            }
            Op::ExitMul => {
                let (eb, db) = vals.pop().unwrap();
                let (ea, da) = vals.pop().unwrap();
                vals.push((format!("({ea} * {eb})"), da + db));
            }
        }
    }
    vals.pop().unwrap()
}

pub fn scale_sql_by_pow(expr: String, s_big: &BigInt, exp: usize) -> String {
    if exp == 0 || s_big.is_one() {
        return expr;
    }
    let factor = bigint_pow(s_big, exp);
    if factor.is_one() {
        expr
    } else {
        format!("({expr} * {})", hugeint_lit_big(&factor))
    }
}

pub fn render_real_poly_exact_with(
    poly: &Poly,
    var_sql: &dyn Fn(usize) -> String,
) -> String {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitBin(&'static str),
    }
    let mut ops = vec![Op::Enter(poly)];
    let mut vals: Vec<String> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(q) => vals.push(sql_quote_str(&canonical_rat_str(q))),
                Poly::Var(v) => vals.push(var_sql(*v)),
                Poly::Add(a, b) => {
                    ops.push(Op::ExitBin("crv_rat_add"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Sub(a, b) => {
                    ops.push(Op::ExitBin("crv_rat_sub"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Mul(a, b) => {
                    ops.push(Op::ExitBin("crv_rat_mul"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitBin(fname) => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(format!("{fname}({a}, {b})"));
            }
        }
    }
    vals.pop().unwrap()
}

pub fn render_real_atom_with(
    atom: &ArithAtom,
    plan: &RealArithPlan,
    var_sql: &dyn Fn(usize) -> String,
) -> String {
    match plan {
        RealArithPlan::ScaledHugeInt { s_data, .. } => {
            let s_big = BigInt::from(*s_data);
            let (el, dl) = render_real_poly_scaled_with(&atom.lhs, *s_data, var_sql);
            let (er, dr) = render_real_poly_scaled_with(&atom.rhs, *s_data, var_sql);
            let d = dl.max(dr);
            let sl = scale_sql_by_pow(el, &s_big, d - dl);
            let sr = scale_sql_by_pow(er, &s_big, d - dr);
            format!("{sl} {} {sr}", cmp_op_sql(atom.op))
        }
        RealArithPlan::ExactBigArith { .. } => {
            let el = render_real_poly_exact_with(&atom.lhs, var_sql);
            let er = render_real_poly_exact_with(&atom.rhs, var_sql);
            format!("crv_rat_cmp({}, {el}, {er})", sql_quote_str(cmp_op_sql(atom.op)))
        }
    }
}

pub fn render_real_atom(
    atom: &ArithAtom,
    plan: &RealArithPlan,
    ctx_alias: &str,
    depth: usize,
) -> String {
    render_real_atom_with(atom, plan, &|v| render_real_var(plan, ctx_alias, v, depth))
}

pub fn render_int_poly_scaled_with(
    poly: &IntPoly,
    var_sql: &dyn Fn(usize) -> String,
) -> String {
    enum Op<'a> {
        Enter(&'a IntPoly),
        ExitBin(&'static str),
    }
    let mut ops = vec![Op::Enter(poly)];
    let mut vals: Vec<String> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntPoly::Const(c) => vals.push(hugeint_lit_big(&c.to_bigint())),
                IntPoly::Var(v) => vals.push(var_sql(*v)),
                IntPoly::Add(a, b) => {
                    ops.push(Op::ExitBin("+"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Sub(a, b) => {
                    ops.push(Op::ExitBin("-"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Mul(a, b) => {
                    ops.push(Op::ExitBin("*"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitBin(sym) => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(format!("({a} {sym} {b})"));
            }
        }
    }
    vals.pop().unwrap()
}

pub fn render_int_poly_exact_with(
    poly: &IntPoly,
    var_sql: &dyn Fn(usize) -> String,
) -> String {
    enum Op<'a> {
        Enter(&'a IntPoly),
        ExitBin(&'static str),
    }
    let mut ops = vec![Op::Enter(poly)];
    let mut vals: Vec<String> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntPoly::Const(c) => vals.push(sql_quote_str(&canonical_int_str(c))),
                IntPoly::Var(v) => vals.push(var_sql(*v)),
                IntPoly::Add(a, b) => {
                    ops.push(Op::ExitBin("crv_int_add"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Sub(a, b) => {
                    ops.push(Op::ExitBin("crv_int_sub"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Mul(a, b) => {
                    ops.push(Op::ExitBin("crv_int_mul"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitBin(fname) => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(format!("{fname}({a}, {b})"));
            }
        }
    }
    vals.pop().unwrap()
}

pub fn render_int_atom_with(
    atom: &IntArithAtom,
    plan: &IntArithPlan,
    var_sql: &dyn Fn(usize) -> String,
) -> String {
    match (atom, plan) {
        (IntArithAtom::Cmp { op, lhs, rhs }, IntArithPlan::ScaledHugeInt { .. }) => {
            let el = render_int_poly_scaled_with(lhs, var_sql);
            let er = render_int_poly_scaled_with(rhs, var_sql);
            format!("{el} {} {er}", cmp_op_sql(*op))
        }
        (IntArithAtom::Congr { expr, modulus, rem }, IntArithPlan::ScaledHugeInt { .. }) => {
            let m_int = ExactInt::from_usize(*modulus);
            let (_, r_norm) = rem.div_rem_euclid_pos(&m_int);
            let m_lit = hugeint_lit(*modulus as i128);
            let r_lit = hugeint_lit_big(&r_norm.to_bigint());
            let e_sql = render_int_poly_scaled_with(expr, var_sql);
            // Euclidean non-negative remainder for signed HUGEINT dividends.
            format!("(((({e_sql}) % {m_lit}) + {m_lit}) % {m_lit}) = {r_lit}")
        }
        (IntArithAtom::Cmp { op, lhs, rhs }, IntArithPlan::ExactBigArith { .. }) => {
            let el = render_int_poly_exact_with(lhs, var_sql);
            let er = render_int_poly_exact_with(rhs, var_sql);
            format!("crv_int_cmp({}, {el}, {er})", sql_quote_str(cmp_op_sql(*op)))
        }
        (IntArithAtom::Congr { expr, modulus, rem }, IntArithPlan::ExactBigArith { .. }) => {
            let m_int = ExactInt::from_usize(*modulus);
            let (_, r_norm) = rem.div_rem_euclid_pos(&m_int);
            let e_sql = render_int_poly_exact_with(expr, var_sql);
            format!(
                "crv_int_congr({e_sql}, {}, {})",
                sql_quote_str(&modulus.to_string()),
                sql_quote_str(&canonical_int_str(&r_norm))
            )
        }
    }
}

pub fn render_int_atom(
    atom: &IntArithAtom,
    plan: &IntArithPlan,
    ctx_alias: &str,
    depth: usize,
) -> String {
    render_int_atom_with(atom, plan, &|v| render_int_var(plan, ctx_alias, v, depth))
}

pub fn render_real_tp_with(
    plan: &RealArithPlan,
    tick_alias: &str,
    var_expr: String,
) -> String {
    match plan {
        RealArithPlan::ScaledHugeInt { s_data, .. } => {
            if *s_data == 1 {
                format!("{tick_alias}.global_pos = {var_expr}")
            } else {
                format!(
                    "({tick_alias}.global_pos * {}) = {var_expr}",
                    hugeint_lit(*s_data)
                )
            }
        }
        RealArithPlan::ExactBigArith { .. } => {
            format!("(CAST({tick_alias}.global_pos AS VARCHAR) || '/1') = {var_expr}")
        }
    }
}

pub fn render_real_tp(
    v: usize,
    plan: &RealArithPlan,
    ctx_alias: &str,
    tick_alias: &str,
    depth: usize,
) -> String {
    render_real_tp_with(plan, tick_alias, render_real_var(plan, ctx_alias, v, depth))
}

pub fn render_int_tp_with(
    plan: &IntArithPlan,
    tick_alias: &str,
    var_expr: String,
) -> String {
    match plan {
        IntArithPlan::ScaledHugeInt { .. } => {
            format!("{tick_alias}.global_pos = {var_expr}")
        }
        IntArithPlan::ExactBigArith { .. } => {
            format!("CAST({tick_alias}.global_pos AS VARCHAR) = {var_expr}")
        }
    }
}

pub fn render_int_tp(
    v: usize,
    plan: &IntArithPlan,
    ctx_alias: &str,
    tick_alias: &str,
    depth: usize,
) -> String {
    render_int_tp_with(plan, tick_alias, render_int_var(plan, ctx_alias, v, depth))
}

/// Render `within(I, ts_hi - ts_lo)` where `ts_hi >= ts_lo`.
pub fn render_within(
    i: &Interval,
    ts_hi_expr: &str,
    ts_lo_expr: &str,
    s_ts_opt: Option<i128>,
) -> String {
    match s_ts_opt {
        Some(s_ts) => {
            let s_big = BigInt::from(s_ts);
            let l_scaled = scale_rat_exact(&i.left, &s_big).expect("certified s_ts");
            let diff = format!("({ts_hi_expr} - {ts_lo_expr})");
            let lo_op = if i.left_open { ">" } else { ">=" };
            let mut cond = format!("{diff} {lo_op} {}", hugeint_lit_big(&l_scaled));
            if let RightBound::Finite(u) = &i.right {
                let u_scaled = scale_rat_exact(u, &s_big).expect("certified s_ts");
                let hi_op = if i.right_open { "<" } else { "<=" };
                cond.push_str(&format!(" AND {diff} {hi_op} {}", hugeint_lit_big(&u_scaled)));
            }
            cond
        }
        None => {
            let left_s = sql_quote_str(&canonical_rat_str(&i.left));
            let (right_s, right_open) = match &i.right {
                RightBound::Infinite => (sql_quote_str(""), true),
                RightBound::Finite(u) => (sql_quote_str(&canonical_rat_str(u)), i.right_open),
            };
            format!(
                "crv_rat_within({ts_hi_expr}, {ts_lo_expr}, {left_s}, {}, {right_s}, {})",
                if i.left_open { "true" } else { "false" },
                if right_open { "true" } else { "false" }
            )
        }
    }
}

/// O(n) exact rational two-pointer window bounds for a single interval `I` on monotone clock `ts`.
/// Returns `(s_lo, s_hi, u_lo, u_hi)` of length `n` with `-1` sentinel when empty/absent.
pub fn compute_clock_window_bounds(ts: &[ExactRat], interval: &Interval) -> Vec<(i64, i64, i64, i64)> {
    let n = ts.len();
    let mut out = vec![(-1i64, -1i64, -1i64, -1i64); n];
    if n == 0 {
        return out;
    }

    // s_lo[j] = min { i >= j | lower_ok(ts[i] - ts[j]) }
    let mut p_slo = 0usize;
    // s_hi[j] = max { i >= j | upper_ok(ts[i] - ts[j]) }
    let mut p_shi = 0usize;
    // u_lo[j] = min { i <= j | upper_ok(ts[j] - ts[i]) }
    let mut p_ulo = 0usize;
    // u_hi[j] = max { i <= j | lower_ok(ts[j] - ts[i]) }
    let mut p_uhi = 0usize;

    for j in 0..n {
        if p_slo < j {
            p_slo = j;
        }
        while p_slo < n && !interval.lower_ok(&ts[p_slo].sub(&ts[j])) {
            p_slo += 1;
        }

        if p_shi < j {
            p_shi = j;
        }
        while p_shi < n && interval.upper_ok(&ts[p_shi].sub(&ts[j])) {
            p_shi += 1;
        }
        let s_hi = if p_shi > j {
            (p_shi - 1) as i64
        } else if interval.upper_ok(&ts[j].sub(&ts[j])) {
            j as i64
        } else {
            -1
        };
        let s_lo = if p_slo < n { p_slo as i64 } else { -1 };

        while p_ulo < j && !interval.upper_ok(&ts[j].sub(&ts[p_ulo])) {
            p_ulo += 1;
        }
        let u_lo = if interval.upper_ok(&ts[j].sub(&ts[p_ulo])) {
            p_ulo as i64
        } else {
            -1
        };

        while p_uhi <= j && interval.lower_ok(&ts[j].sub(&ts[p_uhi])) {
            p_uhi += 1;
        }
        let u_hi = if p_uhi > 0 { (p_uhi - 1) as i64 } else { -1 };

        out[j] = (s_lo, s_hi, u_lo, u_hi);
    }

    out
}
