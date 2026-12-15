//! Computable real-algebraic univariate kernel (`Sign3`, `UniPolyRat`,
//! signed pseudo-remainder, Sturm ordered real-root isolation, Hörmander 1D sign
//! tables, and `nra_decide_1`) corresponding to `CrvBlock6/SignedPseudoRem.lean`
//! and `CrvBlock6/Hormander1D.lean`.

use std::cmp::Ordering;

use num_bigint::{BigInt, Sign};
use num_traits::ToPrimitive;
use vstd::prelude::*;

use crate::compiler::{CompileError, NraEvalError};
use crate::nra_interval_filter::{IntervalBool3, and3, not3, or3, tail_sign_at_inf};
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_eq, rat_lt, rat_mul, rat_neg, rat_zero};
use crate::rqc::{BoolLRA, CmpOp, LinearAtom1D, build_sample_points, tiered_decide_1};
use crate::trace::exact_rat_is_wf;

verus! {

/// Three-valued sign domain matching `CRV.Sign3` (`CrvBlock6/SignedPseudoRem.lean`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign3 {
    Neg,
    Zero,
    Pos,
}

pub open spec fn sign_of_rat_spec(r: (int, int)) -> Sign3 {
    if rat_lt(r, rat_zero()) {
        Sign3::Neg
    } else if rat_eq(r, rat_zero()) {
        Sign3::Zero
    } else {
        Sign3::Pos
    }
}

pub open spec fn neg_sign_spec(s: Sign3) -> Sign3 {
    match s {
        Sign3::Neg => Sign3::Pos,
        Sign3::Zero => Sign3::Zero,
        Sign3::Pos => Sign3::Neg,
    }
}

pub open spec fn mul_sign_spec(a: Sign3, b: Sign3) -> Sign3 {
    match (a, b) {
        (Sign3::Zero, _) => Sign3::Zero,
        (_, Sign3::Zero) => Sign3::Zero,
        (Sign3::Pos, s) => s,
        (s, Sign3::Pos) => s,
        (Sign3::Neg, Sign3::Neg) => Sign3::Pos,
    }
}

pub open spec fn pow_sign_spec(s: Sign3, n: nat) -> Sign3
    decreases n,
{
    if n == 0 {
        Sign3::Pos
    } else {
        mul_sign_spec(s, pow_sign_spec(s, (n - 1) as nat))
    }
}

pub open spec fn cmp_holds_sign_spec(op: CmpOp, s: Sign3) -> bool {
    match (op, s) {
        (CmpOp::Eq, Sign3::Zero) => true,
        (CmpOp::Eq, _) => false,
        (CmpOp::Ne, Sign3::Zero) => false,
        (CmpOp::Ne, _) => true,
        (CmpOp::Lt, Sign3::Neg) => true,
        (CmpOp::Lt, _) => false,
        (CmpOp::Le, Sign3::Pos) => false,
        (CmpOp::Le, _) => true,
        (CmpOp::Gt, Sign3::Pos) => true,
        (CmpOp::Gt, _) => false,
        (CmpOp::Ge, Sign3::Neg) => false,
        (CmpOp::Ge, _) => true,
    }
}

pub open spec fn hormander_interval_split_spec(left: Sign3, right: Sign3) -> (bool, Sign3) {
    match (left, right) {
        (Sign3::Neg, Sign3::Pos) => (true, Sign3::Neg),
        (Sign3::Pos, Sign3::Neg) => (true, Sign3::Pos),
        _ => (
            false,
            match left {
                Sign3::Zero => right,
                _ => left,
            },
        ),
    }
}

pub proof fn lemma_pow_sign_parity(s: Sign3, n: nat)
    ensures
        pow_sign_spec(s, n) == (if n == 0 {
            Sign3::Pos
        } else {
            match s {
                Sign3::Pos => Sign3::Pos,
                Sign3::Zero => Sign3::Zero,
                Sign3::Neg => if n % 2 == 0 { Sign3::Pos } else { Sign3::Neg },
            }
        }),
    decreases n,
{
    if n > 0 {
        lemma_pow_sign_parity(s, (n - 1) as nat);
    }
}

pub proof fn lemma_mul_sign_comm(a: Sign3, b: Sign3)
    ensures
        mul_sign_spec(a, b) == mul_sign_spec(b, a),
{
}

pub proof fn lemma_mul_sign_assoc(a: Sign3, b: Sign3, c: Sign3)
    ensures
        mul_sign_spec(mul_sign_spec(a, b), c) == mul_sign_spec(a, mul_sign_spec(b, c)),
{
}

pub proof fn lemma_mul_sign_self_nonzero(s: Sign3)
    requires
        s != Sign3::Zero,
    ensures
        mul_sign_spec(s, s) == Sign3::Pos,
{
}

pub proof fn lemma_pow_sign_nonzero(s: Sign3, n: nat)
    requires
        s != Sign3::Zero,
    ensures
        pow_sign_spec(s, n) != Sign3::Zero,
{
    lemma_pow_sign_parity(s, n);
}

pub proof fn lemma_sign_of_rat_neg(a: (int, int))
    requires
        a.1 > 0,
    ensures
        sign_of_rat_spec(rat_neg(a)) == neg_sign_spec(sign_of_rat_spec(a)),
{
}

pub proof fn lemma_sign_of_rat_mul(a: (int, int), b: (int, int))
    requires
        a.1 > 0,
        b.1 > 0,
    ensures
        sign_of_rat_spec(rat_mul(a, b)) == mul_sign_spec(sign_of_rat_spec(a), sign_of_rat_spec(b)),
{
    assert(rat_mul(a, b).1 == a.1 * b.1 && rat_mul(a, b).1 > 0) by (nonlinear_arith)
        requires
            a.1 > 0,
            b.1 > 0,
            rat_mul(a, b).1 == a.1 * b.1;
    if a.0 < 0 && b.0 < 0 {
        assert(a.0 * b.0 > 0) by (nonlinear_arith)
            requires a.0 < 0, b.0 < 0;
    } else if a.0 < 0 && b.0 > 0 {
        assert(a.0 * b.0 < 0) by (nonlinear_arith)
            requires a.0 < 0, b.0 > 0;
    } else if a.0 > 0 && b.0 < 0 {
        assert(a.0 * b.0 < 0) by (nonlinear_arith)
            requires a.0 > 0, b.0 < 0;
    } else if a.0 > 0 && b.0 > 0 {
        assert(a.0 * b.0 > 0) by (nonlinear_arith)
            requires a.0 > 0, b.0 > 0;
    } else {
        assert(a.0 * b.0 == 0) by (nonlinear_arith)
            requires a.0 == 0 || b.0 == 0;
    }
}

pub proof fn lemma_cmp_holds_sign_iff(op: CmpOp, a: (int, int))
    requires
        a.1 > 0,
    ensures
        cmp_holds_sign_spec(op, sign_of_rat_spec(a)) == op.eval_rat_spec(a, rat_zero()),
{
}

pub proof fn lemma_hormander_interval_split_sound(left: Sign3, right: Sign3)
    ensures
        hormander_interval_split_spec(left, right).0 <==> (
            (left == Sign3::Neg && right == Sign3::Pos)
                || (left == Sign3::Pos && right == Sign3::Neg)
        ),
        hormander_interval_split_spec(left, right).0 ==> hormander_interval_split_spec(left, right).1 == left,
        (!hormander_interval_split_spec(left, right).0 && left != Sign3::Zero && right != Sign3::Zero)
            ==> (left == right && hormander_interval_split_spec(left, right).1 == left),
{
}

impl Sign3 {
    pub fn neg_sign(self) -> (res: Sign3)
        ensures
            res == neg_sign_spec(self),
    {
        match self {
            Sign3::Neg => Sign3::Pos,
            Sign3::Zero => Sign3::Zero,
            Sign3::Pos => Sign3::Neg,
        }
    }

    pub fn mul_sign(self, rhs: Sign3) -> (res: Sign3)
        ensures
            res == mul_sign_spec(self, rhs),
    {
        match (self, rhs) {
            (Sign3::Zero, _) | (_, Sign3::Zero) => Sign3::Zero,
            (Sign3::Pos, s) | (s, Sign3::Pos) => s,
            (Sign3::Neg, Sign3::Neg) => Sign3::Pos,
        }
    }

    pub fn pow_sign(self, exp: usize) -> (res: Sign3)
        ensures
            res == pow_sign_spec(self, exp as nat),
    {
        proof {
            lemma_pow_sign_parity(self, exp as nat);
        }
        if exp == 0 {
            Sign3::Pos
        } else {
            match self {
                Sign3::Pos => Sign3::Pos,
                Sign3::Zero => Sign3::Zero,
                Sign3::Neg => {
                    if exp % 2 == 0 {
                        Sign3::Pos
                    } else {
                        Sign3::Neg
                    }
                }
            }
        }
    }

    pub fn from_rat(q: &ExactRat) -> (res: Sign3)
        requires
            q.wf(),
        ensures
            res == sign_of_rat_spec(q.view_rat()),
    {
        proof {
            ExactRat::lemma_rat_order_total(rat_zero(), q.view_rat());
        }
        if q.is_zero() {
            Sign3::Zero
        } else if q.is_positive() {
            Sign3::Pos
        } else {
            Sign3::Neg
        }
    }
}

pub fn cmp_holds_sign(op: CmpOp, s: Sign3) -> (b: bool)
    ensures
        b == cmp_holds_sign_spec(op, s),
{
    match (op, s) {
        (CmpOp::Eq, Sign3::Zero) => true,
        (CmpOp::Eq, _) => false,
        (CmpOp::Ne, Sign3::Zero) => false,
        (CmpOp::Ne, _) => true,
        (CmpOp::Lt, Sign3::Neg) => true,
        (CmpOp::Lt, _) => false,
        (CmpOp::Le, Sign3::Pos) => false,
        (CmpOp::Le, _) => true,
        (CmpOp::Gt, Sign3::Pos) => true,
        (CmpOp::Gt, _) => false,
        (CmpOp::Ge, Sign3::Neg) => false,
        (CmpOp::Ge, _) => true,
    }
}

pub fn hormander_interval_split(left: Sign3, right: Sign3) -> (res: (bool, Sign3))
    ensures
        res == hormander_interval_split_spec(left, right),
{
    match (left, right) {
        (Sign3::Neg, Sign3::Pos) => (true, Sign3::Neg),
        (Sign3::Pos, Sign3::Neg) => (true, Sign3::Pos),
        _ => (
            false,
            match left {
                Sign3::Zero => right,
                _ => left,
            },
        ),
    }
}

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUniPolyRat(UniPolyRat);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBoolNRA(BoolNRA);

pub uninterp spec fn nra_decide_1_spec(phi: BoolNRA) -> bool;

pub uninterp spec fn bool_nra_wf_spec(phi: BoolNRA) -> bool;

/// Runtime well-formedness check verifying every coefficient in `phi` satisfies `ExactRat::wf()`.
#[verifier::external_body]
pub fn bool_nra_is_wf(phi: &BoolNRA) -> (b: bool)
    ensures
        b == bool_nra_wf_spec(*phi),
{
    phi.is_wf()
}

/// Complete 1D real-algebraic decision procedure (`CRV.nraDecide1`, `CRV.nraDecide1_sound`).
#[verifier::external_body]
pub fn nra_decide_1(phi: &BoolNRA) -> (res: Result<bool, NraEvalError>)
    ensures
        bool_nra_wf_spec(*phi) ==> res == Ok(nra_decide_1_spec(*phi)),
{
    nra_decide_1_impl(phi)
}

} // verus!

impl Sign3 {
    /// Checked version of [`Sign3::from_rat`], returning `None` if `!exact_rat_is_wf(q)`.
    pub fn try_from_rat(q: &ExactRat) -> Option<Sign3> {
        if !exact_rat_is_wf(q) {
            return None;
        }
        Some(Self::from_rat(q))
    }
}

/// Trim trailing zero coefficients from a little-endian rational polynomial vector,
/// preserving any non-well-formed coefficients (`den <= 0`, such as `0/0`).
pub fn trim_trailing_zeros(coeffs: &mut Vec<ExactRat>) {
    while coeffs
        .last()
        .is_some_and(|c| exact_rat_is_wf(c) && c.is_zero())
    {
        coeffs.pop();
    }
}

/// Little-endian univariate rational polynomial `a_0 + a_1 z + ... + a_n z^n` (`CRV.UniPolyQ`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UniPolyRat {
    pub coeffs: Vec<ExactRat>,
}

impl UniPolyRat {
    pub fn from_coeffs(mut coeffs: Vec<ExactRat>) -> Self {
        trim_trailing_zeros(&mut coeffs);
        Self { coeffs }
    }

    pub fn try_from_coeffs(coeffs: Vec<ExactRat>) -> Result<Self, &'static str> {
        if !coeffs.iter().all(exact_rat_is_wf) {
            return Err("polynomial coefficients must be well-formed rationals");
        }
        Ok(Self::from_coeffs(coeffs))
    }

    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    pub fn constant(c: ExactRat) -> Self {
        if exact_rat_is_wf(&c) && c.is_zero() {
            Self::zero()
        } else {
            Self { coeffs: vec![c] }
        }
    }

    pub fn try_constant(c: ExactRat) -> Result<Self, &'static str> {
        if !exact_rat_is_wf(&c) {
            return Err("polynomial constant must be a well-formed rational");
        }
        Ok(Self::constant(c))
    }

    pub fn var_z() -> Self {
        Self {
            coeffs: vec![ExactRat::zero(), ExactRat::one()],
        }
    }

    pub fn linear(c0: ExactRat, c1: ExactRat) -> Self {
        Self::from_coeffs(vec![c0, c1])
    }

    pub fn trim(&self) -> Self {
        Self::from_coeffs(self.coeffs.clone())
    }

    pub fn is_wf(&self) -> bool {
        self.coeffs.iter().all(exact_rat_is_wf)
    }

    pub fn first_malformed_coeff(&self) -> Option<ExactRat> {
        self.coeffs.iter().find(|c| !exact_rat_is_wf(c)).cloned()
    }

    fn poison_from_slices(srcs: &[&[ExactRat]], extra: &[&ExactRat]) -> Self {
        let mut coeffs = Vec::new();
        for slice in srcs {
            for c in *slice {
                if !exact_rat_is_wf(c) {
                    coeffs.push(c.clone());
                }
            }
        }
        for &c in extra {
            if !exact_rat_is_wf(c) {
                coeffs.push(c.clone());
            }
        }
        Self { coeffs }
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs
            .iter()
            .all(|c| exact_rat_is_wf(c) && c.is_zero())
    }

    pub fn degree(&self) -> usize {
        let trimmed = self.trim();
        trimmed.coeffs.len().saturating_sub(1)
    }

    pub fn leading_coeff(&self) -> ExactRat {
        let trimmed = self.trim();
        trimmed.coeffs.last().cloned().unwrap_or_else(ExactRat::zero)
    }

    /// Normalize by dividing all coefficients by `max_i |c_i|` (> 0) when nonzero.
    /// Preserves all polynomial signs across ℝ while bounding coefficient magnitudes.
    pub fn normalize_positive_scale(&self) -> Self {
        if !self.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs], &[]);
        }
        let trimmed = self.trim();
        if trimmed.coeffs.is_empty() {
            return trimmed;
        }
        let mut max_abs = ExactRat::zero();
        for c in &trimmed.coeffs {
            let abs_c = if c.is_zero() {
                continue;
            } else if c.is_positive() {
                c.clone()
            } else {
                c.neg()
            };
            if max_abs.lt_rat(&abs_c) {
                max_abs = abs_c;
            }
        }
        if max_abs.is_zero() || max_abs.eq_rat(&ExactRat::one()) {
            return trimmed;
        }
        let scaled = trimmed
            .coeffs
            .into_iter()
            .map(|c| c.div_checked(&max_abs).expect("max_abs > 0"))
            .collect();
        Self::from_coeffs(scaled)
    }

    pub fn monic(&self) -> Self {
        if !self.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs], &[]);
        }
        let trimmed = self.trim();
        if trimmed.coeffs.is_empty() {
            return trimmed;
        }
        let lc = trimmed.leading_coeff();
        if lc.eq_rat(&ExactRat::one()) {
            return trimmed;
        }
        let coeffs = trimmed
            .coeffs
            .into_iter()
            .map(|c| c.div_checked(&lc).expect("leading coeff != 0"))
            .collect();
        Self::from_coeffs(coeffs)
    }

    pub fn eval_rat(&self, x: &ExactRat) -> ExactRat {
        if let Some(bad) = self.first_malformed_coeff() {
            return bad;
        }
        if !exact_rat_is_wf(x) {
            return x.clone();
        }
        let mut acc = ExactRat::zero();
        for c in self.coeffs.iter().rev() {
            acc = acc.mul(x).add(c);
        }
        acc
    }

    pub fn neg(&self) -> Self {
        if !self.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs], &[]);
        }
        Self::from_coeffs(self.coeffs.iter().map(ExactRat::neg).collect())
    }

    pub fn add(&self, rhs: &Self) -> Self {
        if !self.is_wf() || !rhs.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs, &rhs.coeffs], &[]);
        }
        let len = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.coeffs.get(i).cloned().unwrap_or_else(ExactRat::zero);
            let b = rhs.coeffs.get(i).cloned().unwrap_or_else(ExactRat::zero);
            out.push(a.add(&b));
        }
        Self::from_coeffs(out)
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        if !self.is_wf() || !rhs.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs, &rhs.coeffs], &[]);
        }
        let len = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.coeffs.get(i).cloned().unwrap_or_else(ExactRat::zero);
            let b = rhs.coeffs.get(i).cloned().unwrap_or_else(ExactRat::zero);
            out.push(a.sub(&b));
        }
        Self::from_coeffs(out)
    }

    pub fn smul(&self, c: &ExactRat) -> Self {
        if !self.is_wf() || !exact_rat_is_wf(c) {
            return Self::poison_from_slices(&[&self.coeffs], &[c]);
        }
        if c.is_zero() {
            return Self::zero();
        }
        Self::from_coeffs(self.coeffs.iter().map(|a| a.mul(c)).collect())
    }

    pub fn mul_monomial(&self, d: usize) -> Self {
        if !self.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs], &[]);
        }
        let trimmed = self.trim();
        if trimmed.coeffs.is_empty() || d == 0 {
            return trimmed;
        }
        let mut out = vec![ExactRat::zero(); d];
        out.extend(trimmed.coeffs);
        Self { coeffs: out }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if !self.is_wf() || !rhs.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs, &rhs.coeffs], &[]);
        }
        let a = self.trim();
        let b = rhs.trim();
        if a.coeffs.is_empty() || b.coeffs.is_empty() {
            return Self::zero();
        }
        let mut out = vec![ExactRat::zero(); a.coeffs.len() + b.coeffs.len() - 1];
        for (i, ca) in a.coeffs.iter().enumerate() {
            if ca.is_zero() {
                continue;
            }
            for (j, cb) in b.coeffs.iter().enumerate() {
                if !cb.is_zero() {
                    out[i + j] = out[i + j].add(&ca.mul(cb));
                }
            }
        }
        Self::from_coeffs(out)
    }

    pub fn deriv(&self) -> Self {
        if !self.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs], &[]);
        }
        let trimmed = self.trim();
        if trimmed.coeffs.len() <= 1 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(trimmed.coeffs.len() - 1);
        for (k, c) in trimmed.coeffs.iter().enumerate().skip(1) {
            out.push(c.mul(&ExactRat::from_i128(k as i128)));
        }
        Self::from_coeffs(out)
    }

    /// Evaluate `p(a * z + b)` as a `UniPolyRat`.
    pub fn compose_linear(&self, a: &ExactRat, b: &ExactRat) -> Self {
        if !self.is_wf() || !exact_rat_is_wf(a) || !exact_rat_is_wf(b) {
            return Self::poison_from_slices(&[&self.coeffs], &[a, b]);
        }
        let trimmed = self.trim();
        if trimmed.coeffs.is_empty() {
            return Self::zero();
        }
        let lin = Self::linear(b.clone(), a.clone());
        let mut acc = Self::zero();
        for c in trimmed.coeffs.iter().rev() {
            acc = acc.mul(&lin).add(&Self::constant(c.clone()));
        }
        acc
    }

    /// Exact polynomial Euclidean division `(q, r)` in `ℚ[z]` such that `self = q * divisor + r`.
    pub fn div_rem(&self, divisor: &Self) -> (Self, Self) {
        if !self.is_wf() || !divisor.is_wf() {
            let poisoned = Self::poison_from_slices(&[&self.coeffs, &divisor.coeffs], &[]);
            return (poisoned.clone(), poisoned);
        }
        let mut rem = self.trim();
        let d = divisor.trim();
        assert!(!d.coeffs.is_empty(), "polynomial division by zero");
        if rem.coeffs.len() < d.coeffs.len() {
            return (Self::zero(), rem);
        }
        let d_deg = d.coeffs.len() - 1;
        let lc_d = d.coeffs[d_deg].clone();
        let mut q_coeffs = vec![ExactRat::zero(); rem.coeffs.len() - d.coeffs.len() + 1];
        while !rem.coeffs.is_empty() && rem.coeffs.len() >= d.coeffs.len() {
            let shift = rem.coeffs.len() - d.coeffs.len();
            let lc_r = rem.coeffs.last().unwrap().clone();
            let factor = lc_r.div_checked(&lc_d).expect("divisor lc != 0");
            q_coeffs[shift] = q_coeffs[shift].add(&factor);
            let sub_term = d.smul(&factor).mul_monomial(shift);
            rem = rem.sub(&sub_term);
        }
        (Self::from_coeffs(q_coeffs), rem)
    }

    /// Synthetic division of `self` by `(z - r)` assuming `r` is a root.
    pub fn div_linear_factor(&self, r: &ExactRat) -> Self {
        if !self.is_wf() || !exact_rat_is_wf(r) {
            return Self::poison_from_slices(&[&self.coeffs], &[r]);
        }
        let trimmed = self.trim();
        if trimmed.coeffs.len() <= 1 {
            return Self::zero();
        }
        let n = trimmed.coeffs.len();
        let mut q = vec![ExactRat::zero(); n - 1];
        let mut acc = ExactRat::zero();
        for i in (1..n).rev() {
            acc = trimmed.coeffs[i].add(&acc.mul(r));
            q[i - 1] = acc.clone();
        }
        Self::from_coeffs(q)
    }

    /// Denominator-free iterated signed pseudo-remainder `(r, k)` of `self` modulo `divisor`
    /// (`CRV.signedPseudoRemQ`), normalizing intermediate steps by positive content scale
    /// so signs and root-sign identities are preserved without coefficient blowup.
    pub fn signed_pseudo_rem(&self, divisor: &Self) -> (Self, usize) {
        if !self.is_wf() || !divisor.is_wf() {
            return (Self::poison_from_slices(&[&self.coeffs, &divisor.coeffs], &[]), 0);
        }
        let mut pt = self.trim();
        let qt = divisor.trim();
        if qt.coeffs.len() < 2 {
            return (pt, 0);
        }
        let lc_q = qt.leading_coeff();
        let mut k = 0usize;
        while pt.coeffs.len() >= qt.coeffs.len() {
            let lc_p = pt.leading_coeff();
            let d = pt.coeffs.len() - qt.coeffs.len();
            let lhs = pt.smul(&lc_q);
            let rhs = qt.smul(&lc_p).mul_monomial(d);
            pt = lhs.sub(&rhs).normalize_positive_scale();
            k += 1;
        }
        (pt, k)
    }

    /// Positive-scaled negated Euclidean remainder `-(self mod divisor)` for Sturm chains.
    pub fn sturm_neg_rem(&self, divisor: &Self) -> Self {
        if !self.is_wf() || !divisor.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs, &divisor.coeffs], &[]);
        }
        let qt = divisor.trim();
        if qt.coeffs.len() < 2 {
            return Self::zero();
        }
        let (rem, k) = self.signed_pseudo_rem(&qt);
        if rem.is_zero() {
            return Self::zero();
        }
        let lc_q = qt.leading_coeff();
        if !lc_q.is_positive() && k % 2 == 1 {
            rem.normalize_positive_scale()
        } else {
            rem.neg().normalize_positive_scale()
        }
    }

    /// Canonical monic polynomial GCD over `ℚ[z]`.
    pub fn gcd(&self, other: &Self) -> Self {
        if !self.is_wf() || !other.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs, &other.coeffs], &[]);
        }
        let mut a = self.trim().normalize_positive_scale();
        let mut b = other.trim().normalize_positive_scale();
        if a.coeffs.is_empty() {
            return b.monic();
        }
        if b.coeffs.is_empty() {
            return a.monic();
        }
        while !b.coeffs.is_empty() {
            if b.coeffs.len() == 1 {
                return Self::constant(ExactRat::one());
            }
            let (r, _) = a.signed_pseudo_rem(&b);
            a = b;
            b = r;
        }
        a.monic()
    }

    /// Monic square-free part `p / gcd(p, p')` (constant `1` if `deg(p) == 0`, `0` if `p == 0`).
    pub fn square_free_part(&self) -> Self {
        if !self.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs], &[]);
        }
        let trimmed = self.trim();
        if trimmed.coeffs.is_empty() {
            return Self::zero();
        }
        if trimmed.coeffs.len() == 1 {
            return Self::constant(ExactRat::one());
        }
        let g = trimmed.gcd(&trimmed.deriv());
        let (q, rem) = trimmed.div_rem(&g);
        debug_assert!(rem.is_zero());
        q.monic()
    }

    /// Strict Cauchy root bound `B > max {|z| : p(z) = 0}` for non-zero `p`.
    /// Propagates the first malformed rational coefficient verbatim if `!self.is_wf()`.
    pub fn cauchy_bound(&self) -> ExactRat {
        if let Some(bad) = self.first_malformed_coeff() {
            return bad;
        }
        let trimmed = self.trim();
        if trimmed.coeffs.len() <= 1 {
            return ExactRat::one();
        }
        let lc = trimmed.leading_coeff();
        let abs_lc = if lc.is_positive() { lc } else { lc.neg() };
        let mut max_ratio = ExactRat::zero();
        for c in &trimmed.coeffs[..trimmed.coeffs.len() - 1] {
            if c.is_zero() {
                continue;
            }
            let abs_c = if c.is_positive() { c.clone() } else { c.neg() };
            let ratio = abs_c.div_checked(&abs_lc).expect("lc != 0");
            if max_ratio.lt_rat(&ratio) {
                max_ratio = ratio;
            }
        }
        // Strictly greater than `1 + max |c_i / lc|` so neither `+B` nor `-B` can be a root.
        max_ratio.add(&ExactRat::from_i64(2))
    }

    /// Checked variant of [`UniPolyRat::cauchy_bound`], returning `None` if `!self.is_wf()`.
    pub fn try_cauchy_bound(&self) -> Option<ExactRat> {
        if !self.is_wf() {
            return None;
        }
        Some(self.cauchy_bound())
    }

    /// Sturm sequence starting from `self` (`degree >= 1`, square-free recommended).
    pub fn sturm_chain(&self) -> Vec<UniPolyRat> {
        if !self.is_wf() {
            return vec![Self::poison_from_slices(&[&self.coeffs], &[])];
        }
        let s0 = self.trim().normalize_positive_scale();
        if s0.coeffs.len() <= 1 {
            return if s0.coeffs.is_empty() { vec![] } else { vec![s0] };
        }
        let s1 = s0.deriv().normalize_positive_scale();
        let mut chain = vec![s0, s1];
        loop {
            let len = chain.len();
            if chain[len - 1].coeffs.len() <= 1 {
                break;
            }
            let next = chain[len - 2].sturm_neg_rem(&chain[len - 1]);
            if next.is_zero() {
                break;
            }
            chain.push(next);
        }
        chain
    }
}

/// Number of sign variations in a Sturm sequence evaluated at `x` (dropping zeros).
/// Returns `None` if `!exact_rat_is_wf(x)` or any polynomial/evaluation is not well-formed.
pub fn sturm_variations(chain: &[UniPolyRat], x: &ExactRat) -> Option<usize> {
    if !exact_rat_is_wf(x) || !chain.iter().all(UniPolyRat::is_wf) {
        return None;
    }
    let mut prev: Option<Sign3> = None;
    let mut count = 0usize;
    for p in chain {
        let val = p.eval_rat(x);
        let s = Sign3::try_from_rat(&val)?;
        if s == Sign3::Zero {
            continue;
        }
        if let Some(ps) = prev {
            if ps != s {
                count += 1;
            }
        }
        prev = Some(s);
    }
    Some(count)
}

fn sturm_count_nonroot(chain: &[UniPolyRat], lo: &ExactRat, hi: &ExactRat) -> Option<usize> {
    let va = sturm_variations(chain, lo)?;
    let vb = sturm_variations(chain, hi)?;
    Some(va.saturating_sub(vb))
}

/// Validation error returned when constructing an [`IsolatedRoot`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IsolatedRootError {
    /// Defining polynomial coefficients or interval endpoints are not well-formed (`den <= 0`).
    InvalidRational,
    /// Interval bounds must satisfy `lo < hi`.
    NonPositiveWidth,
    /// Defining polynomial must have degree >= 1.
    NonPositiveDegree,
    /// Defining polynomial must be square-free (`gcd(p, p')` constant).
    NotSquareFree,
    /// Endpoints `lo` and `hi` must be non-roots with opposite signs (`p(lo) * p(hi) < 0`).
    SameOrZeroEndpointSigns,
    /// Interval `(lo, hi)` must contain strictly one distinct real root.
    NonUniqueRootInInterval,
}

/// Validated isolating interval `(lo, hi)` for a unique simple real root of square-free
/// `sqfree` with `lo < hi`, `sqfree(lo) * sqfree(hi) < 0`, and Sturm variation difference `1`.
///
/// Equality (`PartialEq`/`Eq`) and ordering (`PartialOrd`/`Ord`) compare the represented
/// mathematical real algebraic numbers rather than syntactic interval fields.
#[derive(Debug, Clone)]
pub struct IsolatedRoot {
    sqfree: UniPolyRat,
    lo: ExactRat,
    hi: ExactRat,
}

impl IsolatedRoot {
    /// Construct a validated [`IsolatedRoot`], checking rational well-formedness, `lo < hi`,
    /// degree >= 1, square-freeness, opposite nonzero endpoint signs, and Sturm root uniqueness.
    pub fn try_new(
        sqfree: UniPolyRat,
        lo: ExactRat,
        hi: ExactRat,
    ) -> Result<Self, IsolatedRootError> {
        if !crate::trace::exact_rat_is_wf(&lo)
            || !crate::trace::exact_rat_is_wf(&hi)
            || !sqfree.coeffs.iter().all(crate::trace::exact_rat_is_wf)
        {
            return Err(IsolatedRootError::InvalidRational);
        }
        if !lo.lt_rat(&hi) {
            return Err(IsolatedRootError::NonPositiveWidth);
        }
        let trimmed = sqfree.trim().normalize_positive_scale();
        if trimmed.degree() == 0 {
            return Err(IsolatedRootError::NonPositiveDegree);
        }
        let g = trimmed.gcd(&trimmed.deriv());
        if g.degree() != 0 {
            return Err(IsolatedRootError::NotSquareFree);
        }
        let Some(s_lo) = Sign3::try_from_rat(&trimmed.eval_rat(&lo)) else {
            return Err(IsolatedRootError::InvalidRational);
        };
        let Some(s_hi) = Sign3::try_from_rat(&trimmed.eval_rat(&hi)) else {
            return Err(IsolatedRootError::InvalidRational);
        };
        if s_lo == Sign3::Zero || s_hi == Sign3::Zero || s_lo == s_hi {
            return Err(IsolatedRootError::SameOrZeroEndpointSigns);
        }
        let chain = trimmed.sturm_chain();
        let Some(va) = sturm_variations(&chain, &lo) else {
            return Err(IsolatedRootError::InvalidRational);
        };
        let Some(vb) = sturm_variations(&chain, &hi) else {
            return Err(IsolatedRootError::InvalidRational);
        };
        if va <= vb || va - vb != 1 {
            return Err(IsolatedRootError::NonUniqueRootInInterval);
        }
        Ok(Self {
            sqfree: trimmed.monic(),
            lo,
            hi,
        })
    }

    fn from_validated(sqfree: UniPolyRat, lo: ExactRat, hi: ExactRat) -> Self {
        debug_assert!(lo.lt_rat(&hi));
        debug_assert!(sqfree.degree() >= 1);
        debug_assert!(!sqfree.eval_rat(&lo).is_zero() && !sqfree.eval_rat(&hi).is_zero());
        Self { sqfree, lo, hi }
    }

    pub fn sqfree(&self) -> &UniPolyRat {
        &self.sqfree
    }

    pub fn lo(&self) -> &ExactRat {
        &self.lo
    }

    pub fn hi(&self) -> &ExactRat {
        &self.hi
    }

    pub fn is_wf(&self) -> bool {
        self.sqfree.is_wf() && exact_rat_is_wf(&self.lo) && exact_rat_is_wf(&self.hi)
    }

    fn cmp_isolated(&self, other: &Self) -> Ordering {
        AlgebraicRoot::Isolated(self.clone()).cmp_roots(&AlgebraicRoot::Isolated(other.clone()))
    }
}

impl PartialEq for IsolatedRoot {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_isolated(other) == Ordering::Equal
    }
}

impl Eq for IsolatedRoot {}

impl PartialOrd for IsolatedRoot {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IsolatedRoot {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_isolated(other)
    }
}

/// Exact representation of a real algebraic number (`fmt.pdf` p. 262):
/// either an exact rational `Exact(x)`, or a validated [`IsolatedRoot`].
///
/// Equality (`PartialEq`/`Eq`) and ordering (`PartialOrd`/`Ord`) match [`AlgebraicRoot::cmp_roots`],
/// comparing the mathematical real numbers rather than syntactic representations.
#[derive(Debug, Clone)]
pub enum AlgebraicRoot {
    Exact(ExactRat),
    Isolated(IsolatedRoot),
}

impl PartialEq for AlgebraicRoot {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_roots(other) == Ordering::Equal
    }
}

impl Eq for AlgebraicRoot {}

impl PartialOrd for AlgebraicRoot {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AlgebraicRoot {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_roots(other)
    }
}

/// Compute `R(z) = Res_y(p1(y), p2(2z - y))` in `ℚ[z]` via Euclidean resultant + Newton interpolation.
fn resultant_rat(a: &UniPolyRat, b: &UniPolyRat) -> ExactRat {
    let mut pa = a.trim();
    let mut pb = b.trim();
    if pa.is_zero() || pb.is_zero() {
        return ExactRat::zero();
    }
    let mut sign_acc = ExactRat::one();
    loop {
        let deg_a = pa.degree();
        let deg_b = pb.degree();
        if deg_b == 0 {
            let c = pb.coeffs[0].clone();
            let mut p = ExactRat::one();
            for _ in 0..deg_a {
                p = p.mul(&c);
            }
            return sign_acc.mul(&p);
        }
        if deg_a == 0 {
            let c = pa.coeffs[0].clone();
            let mut p = ExactRat::one();
            for _ in 0..deg_b {
                p = p.mul(&c);
            }
            return sign_acc.mul(&p);
        }
        let (_, r) = pa.div_rem(&pb);
        if r.is_zero() {
            return ExactRat::zero();
        }
        let deg_r = r.degree();
        if deg_a % 2 == 1 && deg_b % 2 == 1 {
            sign_acc = sign_acc.neg();
        }
        let lc_b = pb.leading_coeff();
        let exp = deg_a - deg_r;
        for _ in 0..exp {
            sign_acc = sign_acc.mul(&lc_b);
        }
        pa = pb;
        pb = r;
    }
}

/// Polynomial `R(z) = Res_y(p1(y), p2(2z - y))` whose roots are all `(α + β)/2`.
/// Returns `None` if `p1.degree() * p2.degree() + 1` overflows `usize`.
pub fn composed_avg_poly(p1: &UniPolyRat, p2: &UniPolyRat) -> Option<UniPolyRat> {
    if !p1.is_wf() || !p2.is_wf() {
        return None;
    }
    let p1t = p1.trim();
    let p2t = p2.trim();
    if p1t.is_zero() || p2t.is_zero() {
        return Some(UniPolyRat::zero());
    }
    let d1 = p1t.degree();
    let d2 = p2t.degree();
    let deg = d1.checked_mul(d2)?;
    let cap = deg.checked_add(1)?;
    let byte_cap = cap.checked_mul(std::mem::size_of::<ExactRat>())?;
    if byte_cap > isize::MAX as usize {
        return None;
    }
    let two = ExactRat::from_i64(2);
    let neg_one = ExactRat::from_i64(-1);

    let mut xs = Vec::new();
    xs.try_reserve_exact(cap).ok()?;
    let mut ys = Vec::new();
    ys.try_reserve_exact(cap).ok()?;
    for k in 0..=deg {
        let z0 = ExactRat::from_i128(k as i128);
        // p2(2*z0 - y)
        let p2_y = p2t.compose_linear(&neg_one, &two.mul(&z0));
        ys.push(resultant_rat(&p1t, &p2_y));
        xs.push(z0);
    }

    // Newton divided differences
    let mut dd = ys;
    let mut coeffs_newton = Vec::new();
    coeffs_newton.try_reserve_exact(cap).ok()?;
    coeffs_newton.push(dd[0].clone());
    for step in 1..=deg {
        for i in 0..=(deg - step) {
            let num = dd[i + 1].sub(&dd[i]);
            let den = xs[i + step].sub(&xs[i]);
            dd[i] = num.div_checked(&den).expect("distinct grid points");
        }
        coeffs_newton.push(dd[0].clone());
    }

    // Reconstruct polynomial via Horner in Newton basis
    let mut poly = UniPolyRat::constant(coeffs_newton[deg].clone());
    for k in (0..deg).rev() {
        let factor = UniPolyRat::linear(xs[k].neg(), ExactRat::one());
        poly = poly.mul(&factor).add(&UniPolyRat::constant(coeffs_newton[k].clone()));
    }
    Some(poly.normalize_positive_scale())
}

impl AlgebraicRoot {
    /// Construct a validated isolating interval algebraic root.
    pub fn try_isolated(
        sqfree: UniPolyRat,
        lo: ExactRat,
        hi: ExactRat,
    ) -> Result<Self, IsolatedRootError> {
        IsolatedRoot::try_new(sqfree, lo, hi).map(AlgebraicRoot::Isolated)
    }

    pub fn is_wf(&self) -> bool {
        match self {
            AlgebraicRoot::Exact(x) => exact_rat_is_wf(x),
            AlgebraicRoot::Isolated(iso) => iso.is_wf(),
        }
    }

    pub fn lower_bound_rat(&self) -> &ExactRat {
        match self {
            AlgebraicRoot::Exact(x) => x,
            AlgebraicRoot::Isolated(iso) => iso.lo(),
        }
    }

    pub fn upper_bound_rat(&self) -> &ExactRat {
        match self {
            AlgebraicRoot::Exact(x) => x,
            AlgebraicRoot::Isolated(iso) => iso.hi(),
        }
    }

    /// Bisect an `Isolated` interval by one step (converging to `Exact` if midpoint is a root).
    pub fn refine_step(&mut self) {
        let next = match self {
            AlgebraicRoot::Exact(_) => return,
            AlgebraicRoot::Isolated(iso) => {
                if !iso.is_wf() {
                    return;
                }
                let mid = iso.lo.midpoint(&iso.hi);
                let val_mid = iso.sqfree.eval_rat(&mid);
                if !exact_rat_is_wf(&val_mid) {
                    return;
                }
                if val_mid.is_zero() {
                    Some(AlgebraicRoot::Exact(mid))
                } else {
                    let Some(s_lo) = Sign3::try_from_rat(&iso.sqfree.eval_rat(&iso.lo)) else {
                        return;
                    };
                    let Some(s_mid) = Sign3::try_from_rat(&val_mid) else {
                        return;
                    };
                    if s_lo != s_mid {
                        iso.hi = mid;
                    } else {
                        iso.lo = mid;
                    }
                    None
                }
            }
        };
        if let Some(exact) = next {
            *self = exact;
        }
    }

    /// Exact sign of `q(self)` (`Neg | Zero | Pos`), exact even on shared and multiple roots.
    /// Returns `None` if `!self.is_wf()` or `!q.is_wf()`.
    pub fn sign_at_root(&self, q: &UniPolyRat) -> Option<Sign3> {
        if !self.is_wf() || !q.is_wf() {
            return None;
        }
        let qt = q.trim();
        if qt.is_zero() {
            return Some(Sign3::Zero);
        }
        if qt.coeffs.len() == 1 {
            return Sign3::try_from_rat(&qt.coeffs[0]);
        }
        match self {
            AlgebraicRoot::Exact(x) => Sign3::try_from_rat(&qt.eval_rat(x)),
            AlgebraicRoot::Isolated(iso) => {
                // `sqfree` has a single simple root `r` in `(lo, hi)` and `sqfree(lo) != 0, sqfree(hi) != 0`.
                // Any `g = gcd(sqfree, qt)` is also square-free, vanishes at most at `r` in `[lo, hi]`,
                // and vanishes at `r` iff `g(lo)` and `g(hi)` have opposite signs.
                let g = iso.sqfree.gcd(&qt);
                if g.degree() >= 1 {
                    let s_lo = Sign3::try_from_rat(&g.eval_rat(&iso.lo))?;
                    let s_hi = Sign3::try_from_rat(&g.eval_rat(&iso.hi))?;
                    if s_lo != s_hi {
                        return Some(Sign3::Zero);
                    }
                }
                // Guaranteed `qt(r) != 0`. Shrink around `r` until `q_sf` has zero roots in `[lo, hi]`.
                let q_sf = qt.square_free_part();
                let q_chain = q_sf.sturm_chain();
                let mut cur = self.clone();
                loop {
                    match &cur {
                        AlgebraicRoot::Exact(x) => return Sign3::try_from_rat(&qt.eval_rat(x)),
                        AlgebraicRoot::Isolated(ciso) => {
                            let sl = Sign3::try_from_rat(&q_sf.eval_rat(&ciso.lo))?;
                            let sh = Sign3::try_from_rat(&q_sf.eval_rat(&ciso.hi))?;
                            if sl != Sign3::Zero
                                && sh != Sign3::Zero
                                && sturm_count_nonroot(&q_chain, &ciso.lo, &ciso.hi)? == 0
                            {
                                return Sign3::try_from_rat(&qt.eval_rat(&ciso.lo));
                            }
                        }
                    }
                    cur.refine_step();
                }
            }
        }
    }

    fn cmp_isolated_valid_rat(iso: &IsolatedRoot, x: &ExactRat) -> Ordering {
        debug_assert!(iso.is_wf() && exact_rat_is_wf(x));
        if x.le_rat(&iso.lo) {
            return Ordering::Greater;
        }
        if iso.hi.le_rat(x) {
            return Ordering::Less;
        }
        if iso.sqfree.eval_rat(x).is_zero() {
            return Ordering::Equal;
        }
        let mut cur = AlgebraicRoot::Isolated(iso.clone());
        loop {
            match &cur {
                AlgebraicRoot::Exact(a) => return a.cmp(x),
                AlgebraicRoot::Isolated(ciso) => {
                    if x.le_rat(&ciso.lo) {
                        return Ordering::Greater;
                    }
                    if ciso.hi.le_rat(x) {
                        return Ordering::Less;
                    }
                }
            }
            cur.refine_step();
        }
    }

    pub fn cmp_with_rat(&self, x: &ExactRat) -> Ordering {
        self.cmp_roots(&AlgebraicRoot::Exact(x.clone()))
    }

    /// Checked comparison against `x`, returning `None` if `!self.is_wf()` or `!exact_rat_is_wf(x)`.
    pub fn try_cmp_with_rat(&self, x: &ExactRat) -> Option<Ordering> {
        if !self.is_wf() || !exact_rat_is_wf(x) {
            return None;
        }
        Some(self.cmp_with_rat(x))
    }

    pub fn cmp_roots(&self, other: &AlgebraicRoot) -> Ordering {
        let wf1 = self.is_wf();
        let wf2 = other.is_wf();
        match (wf1, wf2) {
            (false, true) => return Ordering::Less,
            (true, false) => return Ordering::Greater,
            (false, false) => {
                return match (self, other) {
                    (AlgebraicRoot::Exact(a), AlgebraicRoot::Exact(b)) => a.cmp(b),
                    (AlgebraicRoot::Exact(_), AlgebraicRoot::Isolated(_)) => Ordering::Less,
                    (AlgebraicRoot::Isolated(_), AlgebraicRoot::Exact(_)) => Ordering::Greater,
                    (AlgebraicRoot::Isolated(iso1), AlgebraicRoot::Isolated(iso2)) => iso1
                        .sqfree
                        .coeffs
                        .cmp(&iso2.sqfree.coeffs)
                        .then_with(|| iso1.lo.cmp(&iso2.lo))
                        .then_with(|| iso1.hi.cmp(&iso2.hi)),
                };
            }
            (true, true) => {}
        }
        match (self, other) {
            (AlgebraicRoot::Exact(a), AlgebraicRoot::Exact(b)) => a.cmp(b),
            (AlgebraicRoot::Exact(a), AlgebraicRoot::Isolated(iso)) => {
                Self::cmp_isolated_valid_rat(iso, a).reverse()
            }
            (AlgebraicRoot::Isolated(iso), AlgebraicRoot::Exact(b)) => {
                Self::cmp_isolated_valid_rat(iso, b)
            }
            (AlgebraicRoot::Isolated(iso1), AlgebraicRoot::Isolated(iso2)) => {
                let p1 = &iso1.sqfree;
                let l1 = &iso1.lo;
                let h1 = &iso1.hi;
                let p2 = &iso2.sqfree;
                let l2 = &iso2.lo;
                let h2 = &iso2.hi;
                if h1.le_rat(l2) {
                    return Ordering::Less;
                }
                if h2.le_rat(l1) {
                    return Ordering::Greater;
                }
                // Check exact coincidence when intervals overlap.
                let g = p1.gcd(p2);
                if g.degree() >= 1 {
                    if let (Some(s1_lo), Some(s1_hi), Some(s2_lo), Some(s2_hi)) = (
                        Sign3::try_from_rat(&g.eval_rat(l1)),
                        Sign3::try_from_rat(&g.eval_rat(h1)),
                        Sign3::try_from_rat(&g.eval_rat(l2)),
                        Sign3::try_from_rat(&g.eval_rat(h2)),
                    ) {
                        if s1_lo != s1_hi && s2_lo != s2_hi {
                            let cap_lo = if l1.lt_rat(l2) { l2 } else { l1 };
                            let cap_hi = if h1.lt_rat(h2) { h1 } else { h2 };
                            if cap_lo.lt_rat(cap_hi) {
                                if let (Some(sc_lo), Some(sc_hi)) = (
                                    Sign3::try_from_rat(&g.eval_rat(cap_lo)),
                                    Sign3::try_from_rat(&g.eval_rat(cap_hi)),
                                ) {
                                    if sc_lo != sc_hi {
                                        return Ordering::Equal;
                                    }
                                }
                            }
                        }
                    }
                }
                // Guaranteed `self != other`. Refine until disjoint.
                let mut c1 = self.clone();
                let mut c2 = other.clone();
                loop {
                    match (&c1, &c2) {
                        (AlgebraicRoot::Exact(a), AlgebraicRoot::Exact(b)) => {
                            return a.cmp(b);
                        }
                        (AlgebraicRoot::Exact(a), AlgebraicRoot::Isolated(iso)) => {
                            return Self::cmp_isolated_valid_rat(iso, a).reverse();
                        }
                        (AlgebraicRoot::Isolated(iso), AlgebraicRoot::Exact(b)) => {
                            return Self::cmp_isolated_valid_rat(iso, b);
                        }
                        (AlgebraicRoot::Isolated(ci1), AlgebraicRoot::Isolated(ci2)) => {
                            if ci1.hi.le_rat(&ci2.lo) {
                                return Ordering::Less;
                            }
                            if ci2.hi.le_rat(&ci1.lo) {
                                return Ordering::Greater;
                            }
                        }
                    }
                    c1.refine_step();
                    c2.refine_step();
                }
            }
        }
    }

    pub fn add_rat(&self, delta: &ExactRat) -> AlgebraicRoot {
        if let AlgebraicRoot::Exact(x) = self {
            if !exact_rat_is_wf(x) {
                return AlgebraicRoot::Exact(x.clone());
            }
        }
        if !self.is_wf() {
            return self.clone();
        }
        if !exact_rat_is_wf(delta) {
            return AlgebraicRoot::Exact(delta.clone());
        }
        if delta.is_zero() {
            return self.clone();
        }
        match self {
            AlgebraicRoot::Exact(x) => AlgebraicRoot::Exact(x.add(delta)),
            AlgebraicRoot::Isolated(iso) => AlgebraicRoot::Isolated(IsolatedRoot::from_validated(
                iso.sqfree
                    .compose_linear(&ExactRat::one(), &delta.neg())
                    .normalize_positive_scale(),
                iso.lo.add(delta),
                iso.hi.add(delta),
            )),
        }
    }

    /// Exact algebraic representation of `(self + other) / 2`, returning `None` if
    /// resultant degree multiplication overflows `usize`.
    pub fn try_midpoint(&self, other: &AlgebraicRoot) -> Option<AlgebraicRoot> {
        if !self.is_wf() || !other.is_wf() {
            return None;
        }
        let (mut c1, mut c2, r_sf, chain) = match (self, other) {
            (AlgebraicRoot::Isolated(iso1), AlgebraicRoot::Isolated(iso2)) => {
                let r_sf = composed_avg_poly(&iso1.sqfree, &iso2.sqfree)?.square_free_part();
                let chain = r_sf.sturm_chain();
                (self.clone(), other.clone(), r_sf, chain)
            }
            _ => {
                return Some(match (self, other) {
                    (AlgebraicRoot::Exact(a), AlgebraicRoot::Exact(b)) => {
                        AlgebraicRoot::Exact(a.midpoint(b))
                    }
                    (AlgebraicRoot::Exact(a), AlgebraicRoot::Isolated(iso))
                    | (AlgebraicRoot::Isolated(iso), AlgebraicRoot::Exact(a)) => {
                        let two = ExactRat::from_i64(2);
                        let shifted = iso
                            .sqfree
                            .compose_linear(&two, &a.neg())
                            .normalize_positive_scale();
                        AlgebraicRoot::Isolated(IsolatedRoot::from_validated(
                            shifted,
                            a.midpoint(&iso.lo),
                            a.midpoint(&iso.hi),
                        ))
                    }
                    (AlgebraicRoot::Isolated(_), AlgebraicRoot::Isolated(_)) => unreachable!(),
                });
            }
        };
        loop {
            match (&c1, &c2) {
                (AlgebraicRoot::Isolated(ci1), AlgebraicRoot::Isolated(ci2)) => {
                    let mid_lo = ci1.lo.midpoint(&ci2.lo);
                    let mid_hi = ci1.hi.midpoint(&ci2.hi);
                    let sl = Sign3::try_from_rat(&r_sf.eval_rat(&mid_lo))?;
                    let sh = Sign3::try_from_rat(&r_sf.eval_rat(&mid_hi))?;
                    if sl != Sign3::Zero
                        && sh != Sign3::Zero
                        && sturm_count_nonroot(&chain, &mid_lo, &mid_hi)? == 1
                    {
                        return Some(AlgebraicRoot::Isolated(IsolatedRoot::from_validated(
                            r_sf, mid_lo, mid_hi,
                        )));
                    }
                    c1.refine_step();
                    c2.refine_step();
                }
                (AlgebraicRoot::Exact(a), AlgebraicRoot::Exact(b)) => {
                    return Some(AlgebraicRoot::Exact(a.midpoint(b)));
                }
                (AlgebraicRoot::Exact(a), AlgebraicRoot::Isolated(iso))
                | (AlgebraicRoot::Isolated(iso), AlgebraicRoot::Exact(a)) => {
                    let two = ExactRat::from_i64(2);
                    let shifted = iso
                        .sqfree
                        .compose_linear(&two, &a.neg())
                        .normalize_positive_scale();
                    return Some(AlgebraicRoot::Isolated(IsolatedRoot::from_validated(
                        shifted,
                        a.midpoint(&iso.lo),
                        a.midpoint(&iso.hi),
                    )));
                }
            }
        }
    }

    /// Exact algebraic representation of `(self + other) / 2`, returning `None` if
    /// inputs are not well-formed or resultant degree multiplication overflows `usize`.
    pub fn midpoint(&self, other: &AlgebraicRoot) -> Option<AlgebraicRoot> {
        self.try_midpoint(other)
    }

    /// Exact sign of `q((self + other) / 2)`, accelerating non-tie cases by bisection
    /// before falling back to exact resultant root evaluation on exact ties.
    /// Returns `None` if any operand is not well-formed or midpoint resultant overflows.
    pub fn sign_at_midpoint(&self, other: &AlgebraicRoot, q: &UniPolyRat) -> Option<Sign3> {
        if !self.is_wf() || !other.is_wf() || !q.is_wf() {
            return None;
        }
        let qt = q.trim();
        if qt.is_zero() {
            return Some(Sign3::Zero);
        }
        if qt.coeffs.len() == 1 {
            return Sign3::try_from_rat(&qt.coeffs[0]);
        }
        if matches!(self, AlgebraicRoot::Exact(_)) || matches!(other, AlgebraicRoot::Exact(_)) {
            return self.try_midpoint(other)?.sign_at_root(&qt);
        }
        let q_sf = qt.square_free_part();
        let q_chain = q_sf.sturm_chain();
        let mut c1 = self.clone();
        let mut c2 = other.clone();
        for _ in 0..12 {
            match (&c1, &c2) {
                (AlgebraicRoot::Exact(_), _) | (_, AlgebraicRoot::Exact(_)) => {
                    return c1.try_midpoint(&c2)?.sign_at_root(&qt);
                }
                (AlgebraicRoot::Isolated(ci1), AlgebraicRoot::Isolated(ci2)) => {
                    let mid_lo = ci1.lo.midpoint(&ci2.lo);
                    let mid_hi = ci1.hi.midpoint(&ci2.hi);
                    let sl = Sign3::try_from_rat(&q_sf.eval_rat(&mid_lo))?;
                    let sh = Sign3::try_from_rat(&q_sf.eval_rat(&mid_hi))?;
                    if sl != Sign3::Zero
                        && sh != Sign3::Zero
                        && sturm_count_nonroot(&q_chain, &mid_lo, &mid_hi)? == 0
                    {
                        return Sign3::try_from_rat(&qt.eval_rat(&mid_lo));
                    }
                }
            }
            c1.refine_step();
            c2.refine_step();
        }
        c1.try_midpoint(&c2)?.sign_at_root(&qt)
    }
}

/// Isolate all distinct real roots of `p` in strictly increasing order (`fmt.pdf` p. 262).
/// Returns empty if `p == 0` or constant; returns `[AlgebraicRoot::Exact(bad)]` if `!p.is_wf()`.
pub fn isolate_ordered_real_roots(p: &UniPolyRat) -> Vec<AlgebraicRoot> {
    if let Some(bad) = p.first_malformed_coeff() {
        return vec![AlgebraicRoot::Exact(bad)];
    }
    try_isolate_ordered_real_roots(p).unwrap_or_default()
}

/// Checked variant of [`isolate_ordered_real_roots`], returning `None` if `!p.is_wf()`.
pub fn try_isolate_ordered_real_roots(p: &UniPolyRat) -> Option<Vec<AlgebraicRoot>> {
    if !p.is_wf() {
        return None;
    }
    let trimmed = p.trim();
    if trimmed.coeffs.len() <= 1 {
        return Some(Vec::new());
    }
    let mut sq = trimmed.square_free_part();
    let mut exact_roots: Vec<ExactRat> = Vec::new();

    // Peel small exact roots (`0`, `±1`) immediately when present.
    for probe in [ExactRat::zero(), ExactRat::one(), ExactRat::from_i64(-1)] {
        if sq.degree() >= 1 && sq.eval_rat(&probe).is_zero() {
            exact_roots.push(probe.clone());
            sq = sq.div_linear_factor(&probe).monic();
        }
    }

    let mut isolated: Vec<AlgebraicRoot> = Vec::new();
    while sq.degree() >= 1 {
        if sq.degree() == 1 {
            let r = sq.coeffs[0]
                .neg()
                .div_checked(&sq.coeffs[1])
                .expect("linear leading coeff != 0");
            exact_roots.push(r);
            break;
        }
        let bound = sq.cauchy_bound();
        let lo = bound.neg();
        let hi = bound;
        let chain = sq.sturm_chain();
        let va = sturm_variations(&chain, &lo)?;
        let vb = sturm_variations(&chain, &hi)?;
        if va <= vb {
            break;
        }

        // DFS stack ordered right-first so leaves pop strictly left-to-right.
        let mut stack = vec![(lo, hi, va, vb)];
        let mut found_hit: Option<ExactRat> = None;
        let mut local_iso: Vec<AlgebraicRoot> = Vec::new();

        while let Some((a, b, v_a, v_b)) = stack.pop() {
            let count = v_a.saturating_sub(v_b);
            if count == 0 {
                continue;
            }
            if count == 1 {
                local_iso.push(AlgebraicRoot::Isolated(IsolatedRoot::from_validated(
                    sq.clone(),
                    a,
                    b,
                )));
                continue;
            }
            let mid = a.midpoint(&b);
            if sq.eval_rat(&mid).is_zero() {
                found_hit = Some(mid);
                break;
            }
            let v_m = sturm_variations(&chain, &mid)?;
            stack.push((mid.clone(), b, v_m, v_b));
            stack.push((a, mid, v_a, v_m));
        }

        if let Some(hit) = found_hit {
            exact_roots.push(hit.clone());
            sq = sq.div_linear_factor(&hit).monic();
        } else {
            isolated = local_iso;
            break;
        }
    }

    // Sort & deduplicate exact roots, refine isolated roots past exact roots, and merge in order.
    exact_roots.sort();
    exact_roots.dedup_by(|a, b| a.eq_rat(b));

    for ex in &exact_roots {
        for iso in &mut isolated {
            while iso.lower_bound_rat().le_rat(ex) && ex.le_rat(iso.upper_bound_rat()) {
                iso.refine_step();
            }
        }
    }

    let mut all: Vec<AlgebraicRoot> = Vec::with_capacity(exact_roots.len() + isolated.len());
    all.extend(exact_roots.into_iter().map(AlgebraicRoot::Exact));
    all.extend(isolated);
    all.sort_by(AlgebraicRoot::cmp_roots);

    // Ensure strict separation between consecutive isolated intervals (`hi_i < lo_{i+1}`).
    separate_sorted_roots(&mut all);
    Some(all)
}

fn separate_sorted_roots(roots: &mut [AlgebraicRoot]) {
    for i in 1..roots.len() {
        while !roots[i - 1]
            .upper_bound_rat()
            .lt_rat(roots[i].lower_bound_rat())
        {
            let prev_iso = !matches!(roots[i - 1], AlgebraicRoot::Exact(_));
            let cur_iso = !matches!(roots[i], AlgebraicRoot::Exact(_));
            if prev_iso {
                roots[i - 1].refine_step();
            }
            if cur_iso {
                roots[i].refine_step();
            }
            if !prev_iso && !cur_iso {
                break;
            }
        }
    }
}

/// Ordered `j`-th distinct real root (0-based), defaulting to `Exact(0)` when fewer than `j + 1`
/// distinct real roots exist (`isDefaultJthRoot`, `fmt.pdf` p. 262).
/// Returns `None` if `!p.is_wf()` or the resulting root is not well-formed.
pub fn default_jth_root(p: &UniPolyRat, j_zero_based: usize) -> Option<AlgebraicRoot> {
    let roots = try_isolate_ordered_real_roots(p)?;
    Some(
        roots
            .into_iter()
            .nth(j_zero_based)
            .unwrap_or_else(|| AlgebraicRoot::Exact(ExactRat::zero())),
    )
}

/// Checked variant of [`default_jth_root`], returning `None` if `!p.is_wf()`.
pub fn try_default_jth_root(p: &UniPolyRat, j_zero_based: usize) -> Option<AlgebraicRoot> {
    default_jth_root(p, j_zero_based)
}

/// Univariate NRA Boolean formula (`CRV.BoolNRA`).
pub enum BoolNRA {
    Guard(bool),
    Atom { poly: UniPolyRat, op: CmpOp },
    Neg(Box<BoolNRA>),
    Conj(Box<BoolNRA>, Box<BoolNRA>),
    Disj(Box<BoolNRA>, Box<BoolNRA>),
}

impl_iter_ast! {
    ty: BoolNRA,
    eq: true,
    dummy: BoolNRA::Guard(false),
    leaves_tuple: [Guard],
    leaves_struct: [Atom { poly, op }],
    unary: [Neg],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
}

impl BoolNRA {
    pub fn is_wf(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                BoolNRA::Guard(_) => {}
                BoolNRA::Atom { poly, .. } => {
                    if !poly.coeffs.iter().all(exact_rat_is_wf) {
                        return false;
                    }
                }
                BoolNRA::Neg(p) => stack.push(p),
                BoolNRA::Conj(p, q) | BoolNRA::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
    }

    fn eval_rat_wf(&self, z: &ExactRat) -> bool {
        enum Op<'a> {
            Enter(&'a BoolNRA),
            ExitNeg,
            AfterConjLeft(&'a BoolNRA),
            AfterDisjLeft(&'a BoolNRA),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    BoolNRA::Guard(b) => vals.push(*b),
                    BoolNRA::Atom { poly, op } => {
                        vals.push(op.eval_rat(&poly.eval_rat(z), &ExactRat::zero()));
                    }
                    BoolNRA::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    BoolNRA::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    BoolNRA::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q));
                        ops.push(Op::Enter(p));
                    }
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
            }
        }
        vals.pop().unwrap()
    }

    pub fn eval_rat(&self, z: &ExactRat) -> Option<bool> {
        if !self.is_wf() || !exact_rat_is_wf(z) {
            return None;
        }
        Some(self.eval_rat_wf(z))
    }

    pub fn eval_algebraic(&self, r: &AlgebraicRoot) -> Option<bool> {
        if !self.is_wf() || !r.is_wf() {
            return None;
        }
        enum Op<'a> {
            Enter(&'a BoolNRA),
            ExitNeg,
            AfterConjLeft(&'a BoolNRA),
            AfterDisjLeft(&'a BoolNRA),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    BoolNRA::Guard(b) => vals.push(*b),
                    BoolNRA::Atom { poly, op } => {
                        vals.push(cmp_holds_sign(*op, r.sign_at_root(poly)?));
                    }
                    BoolNRA::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    BoolNRA::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    BoolNRA::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q));
                        ops.push(Op::Enter(p));
                    }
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
            }
        }
        vals.pop()
    }

    pub fn polys_of(&self) -> Vec<UniPolyRat> {
        let mut out = Vec::new();
        self.collect_polys(&mut out);
        out
    }

    fn collect_polys(&self, out: &mut Vec<UniPolyRat>) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                BoolNRA::Guard(_) => {}
                BoolNRA::Atom { poly, .. } => out.push(poly.clone()),
                BoolNRA::Neg(p) => stack.push(p),
                BoolNRA::Conj(p, q) | BoolNRA::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
    }

    pub fn to_bool_lra(&self) -> Option<BoolLRA> {
        if !self.is_wf() {
            return None;
        }
        enum Op<'a> {
            Enter(&'a BoolNRA),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<BoolLRA> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    BoolNRA::Guard(b) => vals.push(BoolLRA::Guard(*b)),
                    BoolNRA::Atom { poly, op } => {
                        let t = poly.trim();
                        if t.coeffs.len() > 2 {
                            return None;
                        }
                        let c0 = t.coeffs.first().cloned().unwrap_or_else(ExactRat::zero);
                        let c1 = t.coeffs.get(1).cloned().unwrap_or_else(ExactRat::zero);
                        vals.push(BoolLRA::Atom(LinearAtom1D {
                            a: c1,
                            b: c0.neg(),
                            op: *op,
                        }));
                    }
                    BoolNRA::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    BoolNRA::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    BoolNRA::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop()
    }
}

fn dedup_nonconst_norm(polys: &[UniPolyRat]) -> Vec<UniPolyRat> {
    let mut out: Vec<UniPolyRat> = Vec::new();
    for p in polys {
        let norm = p.normalize_positive_scale();
        if norm.coeffs.len() >= 2 && !out.contains(&norm) {
            out.push(norm);
        }
    }
    out
}

fn lookup_sign(l: &[UniPolyRat], row: &[Sign3], p: &UniPolyRat) -> Option<Sign3> {
    if !p.is_wf() {
        return None;
    }
    let norm = p.normalize_positive_scale();
    if norm.coeffs.len() < 2 {
        return Sign3::try_from_rat(norm.coeffs.first().unwrap_or(&ExactRat::zero()));
    }
    Some(match l.iter().position(|q| q == &norm) {
        Some(idx) => row.get(idx).copied().unwrap_or(Sign3::Zero),
        None => Sign3::Zero,
    })
}

fn insert_at<T: Clone>(idx: usize, val: T, xs: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(xs.len() + 1);
    let pos = idx.min(xs.len());
    out.extend_from_slice(&xs[..pos]);
    out.push(val);
    out.extend_from_slice(&xs[pos..]);
    out
}

struct CompressedTable {
    intervals: Vec<(Vec<Sign3>, Sign3)>,
    points: Vec<(Vec<Sign3>, Sign3)>,
}

fn compress_table(
    tbl: &[Vec<Sign3>],
    proj_q: &dyn Fn(&[Sign3]) -> Vec<Sign3>,
    proj_dp: &dyn Fn(&[Sign3]) -> Sign3,
    proj_s: &dyn Fn(&[Sign3]) -> Vec<Sign3>,
    eval_p_at_root: &dyn Fn(usize, &[Sign3]) -> Sign3,
) -> CompressedTable {
    let mut intervals = Vec::new();
    let mut points = Vec::new();
    let mut idx = 0usize;
    while idx + 2 < tbl.len() {
        let r0 = &tbl[idx];
        let r_pt = &tbl[idx + 1];
        let s_signs = proj_s(r_pt);
        if let Some(j) = s_signs.iter().position(|&s| s == Sign3::Zero) {
            intervals.push((proj_q(r0), proj_dp(r0)));
            points.push((proj_q(r_pt), eval_p_at_root(j, r_pt)));
        }
        idx += 2;
    }
    if idx < tbl.len() {
        let r_last = &tbl[idx];
        intervals.push((proj_q(r_last), proj_dp(r_last)));
    }
    CompressedTable { intervals, points }
}

fn insert_poly_from_compressed(
    idx: usize,
    deg_p_even: bool,
    lc_pos_p: bool,
    comp: &CompressedTable,
) -> Vec<Vec<Sign3>> {
    let right_tail = if lc_pos_p { Sign3::Pos } else { Sign3::Neg };
    let left_tail = if deg_p_even {
        right_tail
    } else {
        right_tail.neg_sign()
    };

    let mut out = Vec::with_capacity(comp.intervals.len() + comp.points.len() + 2);
    let mut left_sign = left_tail;
    for k in 0..comp.points.len() {
        let (ref row_q_iv, _) = comp.intervals[k];
        let (ref row_q_pt, sp_pt) = comp.points[k];
        let right_sign = sp_pt;
        let (split, iv_sign) = hormander_interval_split(left_sign, right_sign);
        if split {
            out.push(insert_at(idx, iv_sign, row_q_iv));
            out.push(insert_at(idx, Sign3::Zero, row_q_iv));
            out.push(insert_at(idx, right_sign, row_q_iv));
            out.push(insert_at(idx, sp_pt, row_q_pt));
        } else {
            out.push(insert_at(idx, iv_sign, row_q_iv));
            out.push(insert_at(idx, sp_pt, row_q_pt));
        }
        left_sign = sp_pt;
    }
    if let Some((row_q_last, _)) = comp.intervals.last() {
        let right_sign = right_tail;
        let (split, iv_sign) = hormander_interval_split(left_sign, right_sign);
        if split {
            out.push(insert_at(idx, iv_sign, row_q_last));
            out.push(insert_at(idx, Sign3::Zero, row_q_last));
            out.push(insert_at(idx, right_sign, row_q_last));
        } else {
            out.push(insert_at(idx, iv_sign, row_q_last));
        }
    }
    out
}

/// Unified Cohen–Hörmander lifting step (`CRV.splitInsertTable`): compresses spurious
/// zero-free sample points from `tbl_next`, then inserts signs of `p` via derivative
/// monotonicity and `hormander_interval_split`.
pub fn split_insert_table(
    idx: usize,
    deg_p_even: bool,
    lc_pos_p: bool,
    tbl_next: &[Vec<Sign3>],
    proj_q: &dyn Fn(&[Sign3]) -> Vec<Sign3>,
    proj_dp: &dyn Fn(&[Sign3]) -> Sign3,
    proj_s: &dyn Fn(&[Sign3]) -> Vec<Sign3>,
    eval_p_at_root: &dyn Fn(usize, &[Sign3]) -> Sign3,
) -> Vec<Vec<Sign3>> {
    let comp = compress_table(tbl_next, proj_q, proj_dp, proj_s, eval_p_at_root);
    insert_poly_from_compressed(idx, deg_p_even, lc_pos_p, &comp)
}

fn linear_base_sign_table(l: &[UniPolyRat]) -> Option<Vec<Vec<Sign3>>> {
    let mut roots = Vec::with_capacity(l.len());
    for p in l {
        if p.coeffs.len() == 2 {
            let r = p.coeffs[0]
                .neg()
                .div_checked(&p.coeffs[1])
                .expect("linear lc != 0");
            roots.push(r);
        }
    }
    let samples = build_sample_points(&roots);
    let mut tbl = Vec::with_capacity(samples.len());
    for s in &samples {
        let mut row = Vec::with_capacity(l.len());
        for p in l {
            row.push(Sign3::try_from_rat(&p.eval_rat(s))?);
        }
        tbl.push(row);
    }
    Some(tbl)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SignLookupRule {
    Const(Sign3),
    RowIdx(usize),
}

impl SignLookupRule {
    #[inline]
    fn eval(self, row: &[Sign3]) -> Sign3 {
        match self {
            SignLookupRule::Const(s) => s,
            SignLookupRule::RowIdx(idx) => row.get(idx).copied().unwrap_or(Sign3::Zero),
        }
    }
}

fn compile_sign_rule(l_next: &[UniPolyRat], p: &UniPolyRat) -> Option<SignLookupRule> {
    if !p.is_wf() {
        return None;
    }
    let norm = p.normalize_positive_scale();
    if norm.coeffs.len() < 2 {
        let s = Sign3::try_from_rat(norm.coeffs.first().unwrap_or(&ExactRat::zero()))?;
        return Some(SignLookupRule::Const(s));
    }
    Some(match l_next.iter().position(|q| q == &norm) {
        Some(idx) => SignLookupRule::RowIdx(idx),
        None => SignLookupRule::Const(Sign3::Zero),
    })
}

struct HormanderFrame {
    idx: usize,
    deg_p_even: bool,
    lc_pos_p: bool,
    q_len: usize,
    dp_rule: SignLookupRule,
    s_rules: Vec<SignLookupRule>,
    eval_p_rules: Vec<(Sign3, SignLookupRule)>,
}

fn hormander_non_const(l: &[UniPolyRat]) -> Option<Vec<Vec<Sign3>>> {
    let mut frames: Vec<HormanderFrame> = Vec::new();
    let mut cur: Vec<UniPolyRat> = l.to_vec();

    let mut tbl_next = loop {
        if cur.is_empty() {
            break vec![Vec::new()];
        }
        let max_len = cur.iter().map(|p| p.coeffs.len()).max().unwrap_or(0);
        if max_len < 2 {
            break vec![vec![Sign3::Zero; cur.len()]];
        }
        // Exact linear-only base case: O(|L| log |L| + |L|^2) via `build_sample_points`.
        if max_len == 2 {
            break linear_base_sign_table(&cur)?;
        }

        let idx = cur
            .iter()
            .position(|p| p.coeffs.len() == max_len)
            .expect("max_len element exists");
        let mut p_opt: Option<UniPolyRat> = None;
        let mut s_polys = Vec::with_capacity(cur.len());
        for (i, item) in cur.into_iter().enumerate() {
            if i == idx {
                p_opt = Some(item);
            } else {
                s_polys.push(item);
            }
        }
        let p = p_opt.expect("idx element exists");
        let q_len = s_polys.len();
        let deg_p_even = (p.coeffs.len() - 1) % 2 == 0;
        let lc_pos_p = p.leading_coeff().is_positive();

        let dp = p.deriv().normalize_positive_scale();
        let dp_const_sign = if dp.coeffs.len() < 2 {
            Sign3::try_from_rat(dp.coeffs.first().unwrap_or(&ExactRat::zero()))?
        } else {
            Sign3::Zero
        };
        let dp_in_q_pos = if dp.coeffs.len() >= 2 {
            s_polys.iter().position(|q| q == &dp)
        } else {
            None
        };
        if dp.coeffs.len() >= 2 && dp_in_q_pos.is_none() {
            s_polys.push(dp.clone());
        }

        let mut l_next = s_polys.clone();
        let mut q_rems: Vec<Option<(Sign3, UniPolyRat)>> = Vec::with_capacity(q_len);
        let mut dp_rem: Option<(Sign3, UniPolyRat)> = None;
        if dp.coeffs.len() >= 2 {
            let (rem_dp, k_dp) = p.signed_pseudo_rem(&dp);
            let rem_dp_norm = rem_dp.normalize_positive_scale();
            if rem_dp_norm.coeffs.len() >= 2 && !l_next.contains(&rem_dp_norm) {
                l_next.push(rem_dp_norm.clone());
            }
            if let Some(lc_sign) = Sign3::try_from_rat(&dp.leading_coeff()) {
                dp_rem = Some((lc_sign.pow_sign(k_dp), rem_dp_norm));
            }
        }
        for q in &s_polys[..q_len] {
            if q.coeffs.len() >= 2 {
                let (rem_q, k_q) = p.signed_pseudo_rem(q);
                let rem_q_norm = rem_q.normalize_positive_scale();
                if rem_q_norm.coeffs.len() >= 2 && !l_next.contains(&rem_q_norm) {
                    l_next.push(rem_q_norm.clone());
                }
                if let Some(lc_sign) = Sign3::try_from_rat(&q.leading_coeff()) {
                    q_rems.push(Some((lc_sign.pow_sign(k_q), rem_q_norm)));
                } else {
                    q_rems.push(None);
                }
            } else {
                q_rems.push(None);
            }
        }

        let dp_rule = if dp.coeffs.len() >= 2 {
            compile_sign_rule(&l_next, &dp)?
        } else {
            SignLookupRule::Const(dp_const_sign)
        };
        let s_rules: Vec<SignLookupRule> = s_polys
            .iter()
            .map(|g| compile_sign_rule(&l_next, g).unwrap_or(SignLookupRule::Const(Sign3::Zero)))
            .collect();
        let mut eval_p_rules: Vec<(Sign3, SignLookupRule)> = Vec::with_capacity(s_polys.len());
        for j in 0..s_polys.len() {
            let pre = if j < q_len {
                q_rems[j].as_ref()
            } else {
                dp_rem.as_ref()
            };
            match pre {
                Some((prefix, rem_norm)) => {
                    let rule = compile_sign_rule(&l_next, rem_norm)
                        .unwrap_or(SignLookupRule::Const(Sign3::Zero));
                    eval_p_rules.push((*prefix, rule));
                }
                None => eval_p_rules.push((Sign3::Zero, SignLookupRule::Const(Sign3::Zero))),
            }
        }

        frames.push(HormanderFrame {
            idx,
            deg_p_even,
            lc_pos_p,
            q_len,
            dp_rule,
            s_rules,
            eval_p_rules,
        });
        cur = l_next;
    };

    while let Some(frame) = frames.pop() {
        let HormanderFrame {
            idx,
            deg_p_even,
            lc_pos_p,
            q_len,
            dp_rule,
            s_rules,
            eval_p_rules,
        } = frame;

        let proj_q = |row: &[Sign3]| -> Vec<Sign3> {
            s_rules[..q_len].iter().map(|r| r.eval(row)).collect()
        };
        let proj_dp = |row: &[Sign3]| -> Sign3 { dp_rule.eval(row) };
        let proj_s = |row: &[Sign3]| -> Vec<Sign3> {
            s_rules.iter().map(|r| r.eval(row)).collect()
        };
        let eval_p_at_root = |j: usize, row: &[Sign3]| -> Sign3 {
            match eval_p_rules.get(j) {
                Some(&(prefix, rem_rule)) => prefix.mul_sign(rem_rule.eval(row)),
                None => Sign3::Zero,
            }
        };

        tbl_next = split_insert_table(
            idx,
            deg_p_even,
            lc_pos_p,
            &tbl_next,
            &proj_q,
            &proj_dp,
            &proj_s,
            &eval_p_at_root,
        );
    }

    Some(tbl_next)
}

/// Complete Cohen–Hörmander 1D sign table over `polys` (`CRV.hormanderTable1D`).
/// Returns `None` if any polynomial in `polys` has a malformed rational coefficient.
pub fn hormander_table_1d(polys: &[UniPolyRat]) -> Option<Vec<Vec<Sign3>>> {
    if !polys.iter().all(UniPolyRat::is_wf) {
        return None;
    }
    let l = dedup_nonconst_norm(polys);
    let tbl = hormander_non_const(&l)?;
    let mut out = Vec::with_capacity(tbl.len());
    for row in &tbl {
        let mut mapped = Vec::with_capacity(polys.len());
        for p in polys {
            mapped.push(lookup_sign(&l, row, p)?);
        }
        out.push(mapped);
    }
    Some(out)
}

/// Checked alias of [`hormander_table_1d`], returning `None` if any polynomial in `polys` has
/// a malformed rational coefficient.
pub fn try_hormander_table_1d(polys: &[UniPolyRat]) -> Option<Vec<Vec<Sign3>>> {
    hormander_table_1d(polys)
}

fn compare_binary64_rat(value: f64, num: &BigInt, den: &BigInt) -> Ordering {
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

fn rational_outward_f64(q: &ExactRat) -> Option<(f64, f64)> {
    if !exact_rat_is_wf(q) {
        return None;
    }
    if let ExactRat::Small { num, den } = q {
        if *num == 0 {
            return Some((0.0, 0.0));
        }
        let abs_n = num.unsigned_abs();
        let abs_d = *den as u128;
        if abs_n <= (1u128 << 53) && abs_d == 1 {
            let f = *num as f64;
            return Some((f, f));
        }
        if abs_n <= (1u128 << 53) && abs_d <= (1u128 << 53) {
            let q_f = (*num as f64) / (*den as f64);
            let lo = q_f.next_down();
            let hi = q_f.next_up();
            if lo.is_finite() && hi.is_finite() {
                return Some((lo, hi));
            }
        }
    }

    let (mut num, den) = match q {
        ExactRat::Small { num, den } => (BigInt::from(*num), BigInt::from(*den)),
        ExactRat::Big(r) => (r.num_bigint().clone(), r.den_bigint().clone()),
    };
    let negative = num.sign() == Sign::Minus;
    if num.sign() == Sign::NoSign {
        return Some((0.0, 0.0));
    }
    if negative {
        num = -num;
    }
    let mut exponent = i128::from(num.bits()) - i128::from(den.bits());
    if exponent > 1024 {
        return None;
    }
    let lo = if exponent < -1074 {
        0.0
    } else {
        let below_power = if exponent >= 0 {
            num < (&den << exponent as usize)
        } else {
            (&num << (-exponent) as usize) < den
        };
        if below_power {
            exponent -= 1;
        }
        if exponent > 1023 {
            return None;
        }
        let shift = exponent.max(-1022) - 52;
        let significand = if shift < 0 {
            (&num << (-shift) as usize) / &den
        } else {
            &num / (&den << shift as usize)
        };
        let significand = significand.to_u64()?;
        let bits = if exponent < -1022 {
            significand
        } else {
            ((exponent + 1023) as u64) << 52 | (significand - (1 << 52))
        };
        f64::from_bits(bits)
    };
    let hi = match compare_binary64_rat(lo, &num, &den) {
        Ordering::Equal => lo,
        Ordering::Less => lo.next_up(),
        Ordering::Greater => return None,
    };
    if !hi.is_finite() || compare_binary64_rat(hi, &num, &den) == Ordering::Less {
        return None;
    }
    Some(if negative { (-hi, -lo) } else { (lo, hi) })
}

enum F64FilterOp {
    Guard(bool),
    Atom { poly_idx: usize, op: CmpOp },
    Neg,
    Conj,
    Disj,
}

fn lower_bool_nra_f64(phi: &BoolNRA) -> Option<(Vec<F64FilterOp>, Vec<Vec<(f64, f64)>>, f64)> {
    enum Step<'a> {
        Visit(&'a BoolNRA),
        Emit(F64FilterOp),
    }

    let mut work = vec![Step::Visit(phi)];
    let mut ops = Vec::new();
    let mut polys: Vec<Vec<(f64, f64)>> = Vec::new();
    let mut bound = 1.0f64;

    while let Some(step) = work.pop() {
        match step {
            Step::Visit(BoolNRA::Guard(b)) => ops.push(F64FilterOp::Guard(*b)),
            Step::Visit(BoolNRA::Atom { poly, op }) => {
                let trimmed_len = poly
                    .coeffs
                    .iter()
                    .rposition(|c| !c.is_zero())
                    .map_or(0, |i| i + 1);
                let mut coeffs_f64 = Vec::with_capacity(trimmed_len);
                for c in &poly.coeffs[..trimmed_len] {
                    coeffs_f64.push(rational_outward_f64(c)?);
                }
                if coeffs_f64.len() >= 2 {
                    let (lc_lo, lc_hi) = coeffs_f64[coeffs_f64.len() - 1];
                    let abs_lo_lc = if lc_lo > 0.0 {
                        lc_lo
                    } else if lc_hi < 0.0 {
                        -lc_hi
                    } else {
                        0.0
                    };
                    let b_p = if abs_lo_lc == 0.0 {
                        rational_outward_f64(&poly.cauchy_bound())?.1
                    } else {
                        let mut max_ratio = 0.0f64;
                        for &(c_lo, c_hi) in &coeffs_f64[..coeffs_f64.len() - 1] {
                            let abs_hi_c = c_lo.abs().max(c_hi.abs());
                            let ratio = abs_hi_c / abs_lo_lc;
                            if !ratio.is_finite() {
                                return None;
                            }
                            let ratio_up = ratio.next_up();
                            if !ratio_up.is_finite() {
                                return None;
                            }
                            if ratio_up > max_ratio {
                                max_ratio = ratio_up;
                            }
                        }
                        let cand = (max_ratio + 2.0).next_up();
                        if !cand.is_finite() {
                            return None;
                        }
                        cand
                    };
                    if b_p > bound {
                        bound = b_p;
                    }
                }
                let poly_idx = polys.len();
                polys.push(coeffs_f64);
                ops.push(F64FilterOp::Atom { poly_idx, op: *op });
            }
            Step::Visit(BoolNRA::Neg(child)) => {
                work.push(Step::Emit(F64FilterOp::Neg));
                work.push(Step::Visit(child));
            }
            Step::Visit(BoolNRA::Conj(left, right)) => {
                work.push(Step::Emit(F64FilterOp::Conj));
                work.push(Step::Visit(right));
                work.push(Step::Visit(left));
            }
            Step::Visit(BoolNRA::Disj(left, right)) => {
                work.push(Step::Emit(F64FilterOp::Disj));
                work.push(Step::Visit(right));
                work.push(Step::Visit(left));
            }
            Step::Emit(op) => ops.push(op),
        }
    }

    if !bound.is_finite() || bound < 1.0 {
        return None;
    }
    Some((ops, polys, bound))
}

#[inline]
fn eval_poly_f64(coeffs: &[(f64, f64)], x_lo: f64, x_hi: f64) -> Option<(f64, f64)> {
    let Some(&last) = coeffs.last() else {
        return Some((0.0, 0.0));
    };
    let mut acc = last;
    for &(c_lo, c_hi) in coeffs[..coeffs.len() - 1].iter().rev() {
        let products = [
            x_lo * acc.0,
            x_lo * acc.1,
            x_hi * acc.0,
            x_hi * acc.1,
        ];
        if !products[0].is_finite()
            || !products[1].is_finite()
            || !products[2].is_finite()
            || !products[3].is_finite()
        {
            return None;
        }
        let p_min = products[0].min(products[1]).min(products[2]).min(products[3]);
        let p_max = products[0].max(products[1]).max(products[2]).max(products[3]);
        let p_lo = p_min.next_down();
        let p_hi = p_max.next_up();
        if !p_lo.is_finite() || !p_hi.is_finite() {
            return None;
        }
        let s_lo = c_lo + p_lo;
        let s_hi = c_hi + p_hi;
        if !s_lo.is_finite() || !s_hi.is_finite() {
            return None;
        }
        let next_lo = s_lo.next_down();
        let next_hi = s_hi.next_up();
        if !next_lo.is_finite() || !next_hi.is_finite() {
            return None;
        }
        acc = (next_lo, next_hi);
    }
    Some(acc)
}

#[inline]
fn eval_atom3_f64(op: CmpOp, value: Option<(f64, f64)>) -> IntervalBool3 {
    let Some((lo, hi)) = value else {
        return IntervalBool3::Unknown;
    };
    let zero = lo == 0.0 && hi == 0.0;
    let excludes_zero = hi < 0.0 || lo > 0.0;
    let (certain, impossible) = match op {
        CmpOp::Eq => (zero, excludes_zero),
        CmpOp::Ne => (excludes_zero, zero),
        CmpOp::Lt => (hi < 0.0, lo >= 0.0),
        CmpOp::Le => (hi <= 0.0, lo > 0.0),
        CmpOp::Gt => (lo > 0.0, hi <= 0.0),
        CmpOp::Ge => (lo >= 0.0, hi < 0.0),
    };
    if certain {
        IntervalBool3::CertTrue
    } else if impossible {
        IntervalBool3::CertFalse
    } else {
        IntervalBool3::Unknown
    }
}

fn eval_rpn_f64(
    ops: &[F64FilterOp],
    polys: &[Vec<(f64, f64)>],
    x_lo: f64,
    x_hi: f64,
    val_stack: &mut Vec<IntervalBool3>,
) -> IntervalBool3 {
    val_stack.clear();
    for op in ops {
        match *op {
            F64FilterOp::Guard(b) => val_stack.push(if b {
                IntervalBool3::CertTrue
            } else {
                IntervalBool3::CertFalse
            }),
            F64FilterOp::Atom { poly_idx, op } => {
                let val = eval_poly_f64(&polys[poly_idx], x_lo, x_hi);
                val_stack.push(eval_atom3_f64(op, val));
            }
            F64FilterOp::Neg => {
                let v = val_stack.last_mut().expect("unary operand");
                *v = not3(*v);
            }
            F64FilterOp::Conj => {
                let right = val_stack.pop().expect("right operand");
                let left = val_stack.last_mut().expect("left operand");
                *left = and3(*left, right);
            }
            F64FilterOp::Disj => {
                let right = val_stack.pop().expect("right operand");
                let left = val_stack.last_mut().expect("left operand");
                *left = or3(*left, right);
            }
        }
    }
    val_stack.pop().expect("completed formula")
}

fn nra_prefilter_f64(phi: &BoolNRA) -> Option<bool> {
    let tail_pos = tail_sign_at_inf(phi, true);
    let tail_neg = tail_sign_at_inf(phi, false);
    if tail_pos == Ok(true) || tail_neg == Ok(true) {
        return Some(true);
    }

    let (ops, polys, b) = lower_bool_nra_f64(phi)?;
    const GRID_CELLS: usize = 16;
    const MAX_DEPTH: u8 = 3;

    let mut all_false = true;
    let mut cur_lo = -b;
    let mut work = [(0.0f64, 0.0f64, 0u8); 8];
    let mut val_stack = Vec::new();
    for k in 0..GRID_CELLS {
        let cur_hi = if k + 1 == GRID_CELLS {
            b
        } else {
            (((2.0 * ((k + 1) as f64) / (GRID_CELLS as f64)) - 1.0) * b).clamp(cur_lo, b)
        };
        work[0] = (cur_lo, cur_hi, 0);
        let mut len = 1usize;
        while len > 0 {
            len -= 1;
            let (lo, hi, depth) = work[len];
            match eval_rpn_f64(&ops, &polys, lo, hi, &mut val_stack) {
                IntervalBool3::CertTrue => return Some(true),
                IntervalBool3::CertFalse => {}
                IntervalBool3::Unknown => {
                    let mid = lo * 0.5 + hi * 0.5;
                    if depth < MAX_DEPTH && lo < mid && mid < hi && mid.is_finite() {
                        work[len] = (mid, hi, depth + 1);
                        work[len + 1] = (lo, mid, depth + 1);
                        len += 2;
                    } else {
                        all_false = false;
                    }
                }
            }
        }
        cur_lo = cur_hi;
    }

    if all_false && tail_pos == Ok(false) && tail_neg == Ok(false) {
        Some(false)
    } else {
        None
    }
}

fn nra_decide_1_sturm(phi: &BoolNRA) -> Option<bool> {
    if !phi.is_wf() {
        return None;
    }
    if let Some(verdict) = nra_prefilter_f64(phi) {
        return Some(verdict);
    }
    let polys = dedup_nonconst_norm(&phi.polys_of());
    if polys.is_empty() {
        return Some(phi.eval_rat_wf(&ExactRat::zero()));
    }
    let mut all_roots: Vec<AlgebraicRoot> = Vec::new();
    for p in &polys {
        all_roots.extend(try_isolate_ordered_real_roots(p)?);
    }
    if all_roots.is_empty() {
        return Some(phi.eval_rat_wf(&ExactRat::zero()));
    }
    all_roots.sort_by(AlgebraicRoot::cmp_roots);
    all_roots.dedup_by(|a, b| a.cmp_roots(b) == Ordering::Equal);
    separate_sorted_roots(&mut all_roots);

    if phi.eval_rat_wf(&all_roots[0].lower_bound_rat().sub(&ExactRat::one())) {
        return Some(true);
    }
    for win in all_roots.windows(2) {
        let mid = win[0].upper_bound_rat().midpoint(win[1].lower_bound_rat());
        if phi.eval_rat_wf(&mid) {
            return Some(true);
        }
    }
    if phi.eval_rat_wf(&all_roots.last()?.upper_bound_rat().add(&ExactRat::one())) {
        return Some(true);
    }
    for r in &all_roots {
        if phi.eval_algebraic(r)? {
            return Some(true);
        }
    }
    Some(false)
}

fn nra_decide_1_impl(phi: &BoolNRA) -> Result<bool, NraEvalError> {
    if !phi.is_wf() {
        return Err(NraEvalError::Compile(CompileError::MalformedInterval));
    }
    if let Some(lra) = phi.to_bool_lra() {
        return Ok(tiered_decide_1(&lra).0);
    }
    nra_decide_1_sturm(phi).ok_or(NraEvalError::Compile(CompileError::MalformedInterval))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_algebraic_roots_satisfy_strict_eq_and_ord_laws() {
        let bad00 = AlgebraicRoot::Exact(ExactRat::Small { num: 0, den: 0 });
        let bad10 = AlgebraicRoot::Exact(ExactRat::Small { num: 1, den: 0 });
        let iso_bad1 = AlgebraicRoot::Isolated(IsolatedRoot {
            sqfree: UniPolyRat::from_coeffs(vec![ExactRat::Small { num: 0, den: 0 }, ExactRat::one()]),
            lo: ExactRat::zero(),
            hi: ExactRat::one(),
        });
        let iso_bad2 = AlgebraicRoot::Isolated(IsolatedRoot {
            sqfree: UniPolyRat::from_coeffs(vec![ExactRat::Small { num: 1, den: 0 }, ExactRat::one()]),
            lo: ExactRat::zero(),
            hi: ExactRat::one(),
        });
        let valid0 = AlgebraicRoot::Exact(ExactRat::zero());
        let valid_sqrt2 = default_jth_root(
            &UniPolyRat::from_coeffs(vec![
                ExactRat::from_i64(-2),
                ExactRat::zero(),
                ExactRat::one(),
            ]),
            1,
        )
        .unwrap();

        let all = [&bad00, &bad10, &iso_bad1, &iso_bad2, &valid0, &valid_sqrt2];
        for (i, a) in all.iter().enumerate() {
            assert_eq!(a, a);
            assert_eq!(a.cmp(a), Ordering::Equal);
            for (j, b) in all.iter().enumerate() {
                assert_eq!(a == b, i == j);
                assert_eq!(a.cmp(b), b.cmp(a).reverse());
                for c in &all {
                    if a.cmp(b) == Ordering::Less && b.cmp(c) == Ordering::Less {
                        assert_eq!(a.cmp(c), Ordering::Less);
                    }
                }
            }
        }
        assert!(iso_bad1 != bad00);
        assert!(iso_bad1 != bad10);
        assert!(iso_bad1 != iso_bad2);
        assert!(bad00 < valid0);
        assert!(iso_bad2 < valid0);
        assert_eq!(iso_bad1.try_cmp_with_rat(&ExactRat::Small { num: 0, den: 0 }), None);
        assert_eq!(valid_sqrt2.try_cmp_with_rat(&ExactRat::Small { num: 0, den: 0 }), None);
        assert_eq!(valid_sqrt2.try_cmp_with_rat(&ExactRat::one()), Some(Ordering::Greater));
    }

    #[test]
    fn hormander_frame_retains_no_polys_and_4096_runs_in_low_rss_on_2mib_stack() {
        fn read_rss_kib() -> Option<usize> {
            let statm = std::fs::read_to_string("/proc/self/statm").ok()?;
            let pages: usize = statm.split_whitespace().nth(1)?.parse().ok()?;
            Some(pages * 4)
        }

        // Minor 10: `HormanderFrame` only stores precomputed `SignLookupRule`s, never `UniPolyRat`.
        assert!(
            std::mem::size_of::<HormanderFrame>() <= 128,
            "HormanderFrame grew unexpectedly: {} bytes",
            std::mem::size_of::<HormanderFrame>()
        );

        let handle = std::thread::Builder::new()
            .name("hormander_4096_2mib".to_string())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let rss_before_kib = read_rss_kib().unwrap_or(0);

                let mut c4096 = vec![ExactRat::zero(); 4097];
                c4096[4096] = ExactRat::one();
                let p4096 = UniPolyRat::from_coeffs(c4096);
                let t4096 = hormander_table_1d(&[p4096]).expect("degree 4096 hormander table");
                assert_eq!(
                    t4096,
                    vec![vec![Sign3::Pos], vec![Sign3::Zero], vec![Sign3::Pos]]
                );

                let mut c4097 = vec![ExactRat::zero(); 4098];
                c4097[4097] = ExactRat::one();
                let p4097 = UniPolyRat::from_coeffs(c4097);
                let t4097 = hormander_table_1d(&[p4097]).expect("degree 4097 hormander table");
                assert_eq!(
                    t4097,
                    vec![vec![Sign3::Neg], vec![Sign3::Zero], vec![Sign3::Pos]]
                );

                if let Some(rss_after_kib) = read_rss_kib() {
                    let delta_mib = rss_after_kib.saturating_sub(rss_before_kib) / 1024;
                    assert!(
                        delta_mib <= 256,
                        "RSS delta for z^4096 exceeded 256 MiB ({delta_mib} MiB; pre-fix baseline ~2100 MiB)"
                    );
                }

                // Multi-polynomial parity across degrees 1..=32 on overlapping roots & shared derivatives.
                for deg in 2usize..=32 {
                    let mut c1 = vec![ExactRat::zero(); deg + 1];
                    c1[0] = ExactRat::from_i64(-1);
                    c1[deg] = ExactRat::one();
                    let p1 = UniPolyRat::from_coeffs(c1);
                    let p2 = p1.deriv();
                    let p3 = UniPolyRat::from_coeffs(vec![
                        ExactRat::from_i64(-1),
                        ExactRat::from_i64(2),
                    ]);
                    let polys = vec![p1.clone(), p2.clone(), p3.clone()];
                    let tbl = hormander_table_1d(&polys).expect("multi-poly table");
                    assert!(!tbl.is_empty());
                    // First interval (-inf) and last interval (+inf) match asymptotic signs.
                    let exp_first = vec![
                        if deg % 2 == 0 { Sign3::Pos } else { Sign3::Neg },
                        if (deg - 1) % 2 == 0 { Sign3::Pos } else { Sign3::Neg },
                        Sign3::Neg,
                    ];
                    let exp_last = vec![Sign3::Pos, Sign3::Pos, Sign3::Pos];
                    assert_eq!(tbl[0], exp_first, "left tail mismatch at deg={deg}");
                    assert_eq!(*tbl.last().unwrap(), exp_last, "right tail mismatch at deg={deg}");
                }
            })
            .expect("spawn hormander_4096_2mib thread");
        handle.join().expect("hormander_4096_2mib thread panicked");
    }

    fn nra_decide_1_sturm_exact_no_prefilter(phi: &BoolNRA) -> Option<bool> {
        if !phi.is_wf() {
            return None;
        }
        let polys = dedup_nonconst_norm(&phi.polys_of());
        if polys.is_empty() {
            return Some(phi.eval_rat_wf(&ExactRat::zero()));
        }
        let mut all_roots: Vec<AlgebraicRoot> = Vec::new();
        for p in &polys {
            all_roots.extend(try_isolate_ordered_real_roots(p)?);
        }
        if all_roots.is_empty() {
            return Some(phi.eval_rat_wf(&ExactRat::zero()));
        }
        all_roots.sort_by(AlgebraicRoot::cmp_roots);
        all_roots.dedup_by(|a, b| a.cmp_roots(b) == Ordering::Equal);
        separate_sorted_roots(&mut all_roots);
        if phi.eval_rat_wf(&all_roots[0].lower_bound_rat().sub(&ExactRat::one())) {
            return Some(true);
        }
        for win in all_roots.windows(2) {
            let mid = win[0].upper_bound_rat().midpoint(win[1].lower_bound_rat());
            if phi.eval_rat_wf(&mid) {
                return Some(true);
            }
        }
        if phi.eval_rat_wf(&all_roots.last()?.upper_bound_rat().add(&ExactRat::one())) {
            return Some(true);
        }
        for r in &all_roots {
            if phi.eval_algebraic(r)? {
                return Some(true);
            }
        }
        Some(false)
    }

    #[test]
    fn nra_decide_1_prefilter_parity_on_tangency_clusters_tails_and_huge_rationals() {
        let rat = ExactRat::from_i64;
        let big_2_1100 = ExactRat::from_big_rational(num_rational::BigRational::from_integer(
            BigInt::from(1) << 1100usize,
        ));
        let tiny_2_neg1100 = ExactRat::from_big_rational(num_rational::BigRational::new(
            BigInt::from(1),
            BigInt::from(1) << 1100usize,
        ));
        let tiny_shift = ExactRat::from_big_rational(num_rational::BigRational::new(
            BigInt::from(1),
            BigInt::from(1) << 120usize,
        ));

        let atom = |coeffs: Vec<ExactRat>, op: CmpOp| BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(coeffs),
            op,
        };

        // 1. Tail CertTrue (+inf and -inf)
        let cubic_lt = atom(vec![rat(10), rat(0), rat(0), rat(1)], CmpOp::Lt);
        assert_eq!(nra_decide_1(&cubic_lt), Ok(true));
        let quartic_gt = atom(vec![rat(100), rat(0), rat(-5), rat(0), rat(1)], CmpOp::Gt);
        assert_eq!(nra_decide_1(&quartic_gt), Ok(true));

        // 2. Interior box CertFalse (no real roots: x^2 + 1 == 0, x^4 + x^2 + 1 < 0, x^2 - 2x + 5 <= 0)
        let no_root_eq = atom(vec![rat(1), rat(0), rat(1)], CmpOp::Eq);
        let no_root_quartic = atom(vec![rat(1), rat(0), rat(1), rat(0), rat(1)], CmpOp::Lt);
        let shifted_quad = atom(vec![rat(5), rat(-2), rat(1)], CmpOp::Le);
        for phi in [&no_root_eq, &no_root_quartic, &shifted_quad] {
            assert_eq!(nra_decide_1(phi), Ok(false));
            assert_eq!(nra_prefilter_f64(phi), Some(false));
        }

        // 3. Tangency cases (z - 1)^2 = z^2 - 2z + 1
        let tangency_eq = atom(vec![rat(1), rat(-2), rat(1)], CmpOp::Eq);
        let tangency_le = atom(vec![rat(1), rat(-2), rat(1)], CmpOp::Le);
        let tangency_lt = atom(vec![rat(1), rat(-2), rat(1)], CmpOp::Lt);
        let tangency_gt = atom(vec![rat(1), rat(-2), rat(1)], CmpOp::Gt);
        for phi in [&tangency_eq, &tangency_le, &tangency_lt, &tangency_gt] {
            let expected = nra_decide_1_sturm_exact_no_prefilter(phi).unwrap();
            assert_eq!(nra_decide_1(phi), Ok(expected));
        }
        assert_eq!(nra_decide_1(&tangency_eq), Ok(true));
        assert_eq!(nra_decide_1(&tangency_le), Ok(true));
        assert_eq!(nra_decide_1(&tangency_lt), Ok(false));

        // 4. Clustered roots below f64 resolution: (z - 1) * (z - (1 + 2^-120)) < 0 and == 0
        // (z - 1)(z - 1 - eps) = z^2 - (2 + eps)z + (1 + eps)
        let c0 = rat(1).add(&tiny_shift);
        let c1 = rat(2).add(&tiny_shift).neg();
        let clustered_lt = atom(vec![c0.clone(), c1.clone(), rat(1)], CmpOp::Lt);
        let clustered_eq = atom(vec![c0, c1, rat(1)], CmpOp::Eq);
        assert_eq!(nra_decide_1(&clustered_lt), Ok(true));
        assert_eq!(nra_decide_1(&clustered_eq), Ok(true));
        // Double clustered non-positive: ((z - 1)(z - 1 - eps))^2 < 0 is false!
        let p_clust = UniPolyRat::from_coeffs(vec![
            rat(1).add(&tiny_shift),
            rat(2).add(&tiny_shift).neg(),
            rat(1),
        ]);
        let p_sq = p_clust.mul(&p_clust);
        let clustered_sq_lt = BoolNRA::Atom {
            poly: p_sq.clone(),
            op: CmpOp::Lt,
        };
        let clustered_sq_eq = BoolNRA::Atom {
            poly: p_sq,
            op: CmpOp::Eq,
        };
        assert_eq!(nra_decide_1(&clustered_sq_lt), Ok(false));
        assert_eq!(nra_decide_1(&clustered_sq_eq), Ok(true));

        // 5. Huge 2^1100 coefficients (overflows f64 -> clean Sturm fallback) and tiny 2^-1100 coefficients
        // z^2 + 2^1100 = 0 -> false; z^2 - 2^1100 = 0 -> true
        let huge_pos = atom(vec![big_2_1100.clone(), rat(0), rat(1)], CmpOp::Eq);
        let huge_neg = atom(vec![big_2_1100.neg(), rat(0), rat(1)], CmpOp::Eq);
        assert_eq!(nra_prefilter_f64(&huge_pos), None);
        assert_eq!(nra_prefilter_f64(&huge_neg), None);
        assert_eq!(nra_decide_1(&huge_pos), Ok(false));
        assert_eq!(nra_decide_1(&huge_neg), Ok(true));

        // 2^-1100 * z^2 + 2^-1100 == 0 -> false; 2^-1100 * z^2 == 0 -> true
        let tiny_pos = atom(
            vec![tiny_2_neg1100.clone(), rat(0), tiny_2_neg1100.clone()],
            CmpOp::Eq,
        );
        let tiny_zero = atom(vec![rat(0), rat(0), tiny_2_neg1100], CmpOp::Eq);
        assert_eq!(nra_decide_1(&tiny_pos), Ok(false));
        assert_eq!(nra_decide_1(&tiny_zero), Ok(true));

        // 6. Boolean combination + deep 32,768 negation on 2 MiB stack
        let combo = BoolNRA::Conj(
            Box::new(BoolNRA::Disj(
                Box::new(no_root_eq.clone()),
                Box::new(atom(vec![rat(-4), rat(0), rat(1)], CmpOp::Lt)),
            )),
            Box::new(BoolNRA::Neg(Box::new(no_root_quartic))),
        );
        assert_eq!(
            nra_decide_1(&combo),
            Ok(nra_decide_1_sturm_exact_no_prefilter(&combo).unwrap())
        );

        let handle = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(move || {
                let mut deep = no_root_eq;
                for _ in 0..32_768 {
                    deep = BoolNRA::Neg(Box::new(deep));
                }
                assert_eq!(nra_decide_1(&deep), Ok(false));
            })
            .unwrap();
        handle.join().unwrap();
    }
}
