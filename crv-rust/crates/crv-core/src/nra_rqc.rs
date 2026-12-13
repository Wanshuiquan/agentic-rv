//! Computable real-algebraic univariate kernel (`Sign3`, `UniPolyRat`,
//! signed pseudo-remainder, Sturm ordered real-root isolation, Hörmander 1D sign
//! tables, and `nra_decide_1`) corresponding to `CrvBlock6/SignedPseudoRem.lean`
//! and `CrvBlock6/Hormander1D.lean`.

use std::cmp::Ordering;

use vstd::prelude::*;

use crate::compiler::{CompileError, NraEvalError};
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_eq, rat_lt, rat_mul, rat_neg, rat_zero, rat_le, rat_sub, rat_add};
#[cfg(verus_keep_ghost)]
use crate::lra_rqc_philly::lra_rat_value;
use crate::rqc::{BoolLRA, CmpOp, LinearAtom1D, LowerBound, UpperBound, build_sample_points};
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
        (Sign3::Neg, Sign3::Neg) => Sign3::Pos,
        (Sign3::Neg, Sign3::Zero) => Sign3::Zero,
        (Sign3::Neg, Sign3::Pos) => Sign3::Neg,
        (Sign3::Zero, Sign3::Neg) => Sign3::Zero,
        (Sign3::Zero, Sign3::Zero) => Sign3::Zero,
        (Sign3::Zero, Sign3::Pos) => Sign3::Zero,
        (Sign3::Pos, Sign3::Neg) => Sign3::Neg,
        (Sign3::Pos, Sign3::Zero) => Sign3::Zero,
        (Sign3::Pos, Sign3::Pos) => Sign3::Pos,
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
        (CmpOp::Eq, Sign3::Neg) => false,
        (CmpOp::Eq, Sign3::Zero) => true,
        (CmpOp::Eq, Sign3::Pos) => false,
        (CmpOp::Ne, Sign3::Neg) => true,
        (CmpOp::Ne, Sign3::Zero) => false,
        (CmpOp::Ne, Sign3::Pos) => true,
        (CmpOp::Lt, Sign3::Neg) => true,
        (CmpOp::Lt, Sign3::Zero) => false,
        (CmpOp::Lt, Sign3::Pos) => false,
        (CmpOp::Le, Sign3::Neg) => true,
        (CmpOp::Le, Sign3::Zero) => true,
        (CmpOp::Le, Sign3::Pos) => false,
        (CmpOp::Gt, Sign3::Neg) => false,
        (CmpOp::Gt, Sign3::Zero) => false,
        (CmpOp::Gt, Sign3::Pos) => true,
        (CmpOp::Ge, Sign3::Neg) => false,
        (CmpOp::Ge, Sign3::Zero) => true,
        (CmpOp::Ge, Sign3::Pos) => true,
    }
}

pub open spec fn hormander_interval_split_spec(left: Sign3, right: Sign3) -> (bool, Sign3) {
    match (left, right) {
        (Sign3::Neg, Sign3::Neg) => (false, Sign3::Neg),
        (Sign3::Neg, Sign3::Zero) => (false, Sign3::Neg),
        (Sign3::Neg, Sign3::Pos) => (true, Sign3::Neg),
        (Sign3::Zero, Sign3::Neg) => (false, Sign3::Neg),
        (Sign3::Zero, Sign3::Zero) => (false, Sign3::Zero),
        (Sign3::Zero, Sign3::Pos) => (false, Sign3::Pos),
        (Sign3::Pos, Sign3::Neg) => (true, Sign3::Pos),
        (Sign3::Pos, Sign3::Zero) => (false, Sign3::Pos),
        (Sign3::Pos, Sign3::Pos) => (false, Sign3::Pos),
    }
}

pub proof fn lemma_pow_sign_parity(s: Sign3, n: nat)
    ensures
        pow_sign_spec(s, n) == (if n == 0 {
            Sign3::Pos
        } else {
            match s {
                Sign3::Neg => if (n % 2) == 0 { Sign3::Pos } else { Sign3::Neg },
                Sign3::Zero => Sign3::Zero,
                Sign3::Pos => Sign3::Pos,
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
        hormander_interval_split_spec(left, right).0 == ((left == Sign3::Neg && right == Sign3::Pos) || (left == Sign3::Pos && right == Sign3::Neg)),
        (hormander_interval_split_spec(left, right).0 ==> hormander_interval_split_spec(left, right).1 == left),
        ((hormander_interval_split_spec(left, right).0 == false && (left != Sign3::Zero && right != Sign3::Zero)) ==> (left == right && hormander_interval_split_spec(left, right).1 == left)),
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

/// Little-endian univariate rational polynomial `a_0 + a_1 z + ... + a_n z^n` (`CRV.UniPolyQ`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct UniPolyRat {
    pub coeffs: Vec<ExactRat>,
}

/// Univariate NRA Boolean formula (`CRV.BoolNRA`).
pub enum BoolNRA {
    Guard(bool),
    Atom { poly: UniPolyRat, op: CmpOp },
    Neg(Box<BoolNRA>),
    Conj(Box<BoolNRA>, Box<BoolNRA>),
    Disj(Box<BoolNRA>, Box<BoolNRA>),
}

pub open spec fn nra_eval_poly_spec(coeffs: Seq<ExactRat>, z: real) -> real
    decreases coeffs.len(),
{
    if coeffs.len() == 0 {
        0 as real
    } else {
        crate::lra_rqc_philly::lra_rat_value(coeffs[0].view_rat())
            + z * nra_eval_poly_spec(coeffs.drop_first(), z)
    }
}

pub open spec fn bool_nra_eval_spec(phi: BoolNRA, z: real) -> bool
    decreases phi,
{
    match phi {
        BoolNRA::Guard(b) => b,
        BoolNRA::Atom { poly, op } => {
            let v = nra_eval_poly_spec(poly.coeffs@, z);
            cmp_holds_sign_spec(op, if v < 0 as real {
                Sign3::Neg
            } else if v == 0 as real {
                Sign3::Zero
            } else {
                Sign3::Pos
            })
        },
        BoolNRA::Neg(p) => !bool_nra_eval_spec(*p, z),
        BoolNRA::Conj(p, q) => bool_nra_eval_spec(*p, z) && bool_nra_eval_spec(*q, z),
        BoolNRA::Disj(p, q) => bool_nra_eval_spec(*p, z) || bool_nra_eval_spec(*q, z),
    }
}

pub open spec fn nra_decide_1_spec(phi: BoolNRA) -> bool {
    exists|z: real| bool_nra_eval_spec(phi, z)
}

pub open spec fn bool_nra_wf_spec(phi: BoolNRA) -> bool
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) => true,
        BoolNRA::Atom { poly, .. } =>
            forall|i: int| 0 <= i < poly.coeffs@.len() ==> (#[trigger] poly.coeffs@[i]).wf(),
        BoolNRA::Neg(p) => bool_nra_wf_spec(*p),
        BoolNRA::Conj(p, q) => bool_nra_wf_spec(*p) && bool_nra_wf_spec(*q),
        BoolNRA::Disj(p, q) => bool_nra_wf_spec(*p) && bool_nra_wf_spec(*q),
    }
}

spec fn pending_nra_wf(nodes: Seq<&BoolNRA>) -> bool
    decreases nodes.len(),
{
    nodes.len() == 0 || (bool_nra_wf_spec(*nodes.last()) && pending_nra_wf(nodes.drop_last()))
}

spec fn nra_ast_weight(phi: BoolNRA) -> nat
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) | BoolNRA::Atom { .. } => 1,
        BoolNRA::Neg(p) => 1 + nra_ast_weight(*p),
        BoolNRA::Conj(p, q) | BoolNRA::Disj(p, q) => 1 + nra_ast_weight(*p) + nra_ast_weight(*q),
    }
}

spec fn pending_nra_weight(nodes: Seq<&BoolNRA>) -> nat
    decreases nodes.len(),
{
    if nodes.len() == 0 { 0 }
    else { nra_ast_weight(*nodes.last()) + pending_nra_weight(nodes.drop_last()) }
}

proof fn pending_nra_wf_push(nodes: Seq<&BoolNRA>, node: &BoolNRA)
    ensures
        pending_nra_wf(nodes.push(node)) == (pending_nra_wf(nodes) && bool_nra_wf_spec(*node)),
        pending_nra_weight(nodes.push(node)) == pending_nra_weight(nodes) + nra_ast_weight(*node),
{
    assert(nodes.push(node).drop_last() =~= nodes);
}

fn nra_coefficients_are_wf(coeffs: &Vec<ExactRat>) -> (ok: bool)
    ensures
        ok == (forall|j: int| 0 <= j < coeffs@.len() ==> (#[trigger] coeffs@[j]).wf()),
{
    let mut i = 0usize;
    while i < coeffs.len()
        invariant
            i <= coeffs@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] coeffs@[j]).wf(),
        decreases (coeffs@.len() as int) - i,
    {
        if !exact_rat_is_wf(&coeffs[i]) {
            assert(!coeffs@[i as int].wf());
            return false;
        }
        i += 1;
    }
    true
}

impl UniPolyRat {
    pub fn is_wf(&self) -> (valid: bool)
        ensures
            valid == (forall|i: int| 0 <= i < self.coeffs@.len() ==> (#[trigger] self.coeffs@[i]).wf()),
    {
        nra_coefficients_are_wf(&self.coeffs)
    }

    pub fn first_malformed_coeff(&self) -> (bad: Option<ExactRat>)
        ensures
            match bad {
                None => forall|i: int| 0 <= i < self.coeffs@.len() ==> (#[trigger] self.coeffs@[i]).wf(),
                Some(c) => !c.wf() && exists|j: int| 0 <= j < self.coeffs@.len()
                    && (#[trigger] self.coeffs@[j]) == c
                    && forall|i: int| 0 <= i < j ==> (#[trigger] self.coeffs@[i]).wf(),
            },
    {
        let mut i = 0;
        while i < self.coeffs.len()
            invariant
                i <= self.coeffs@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.coeffs@[j]).wf(),
            decreases self.coeffs@.len() - i,
        {
            if !exact_rat_is_wf(&self.coeffs[i]) {
                let c = self.coeffs[i].clone_rat();
                assert(self.coeffs@[i as int] == c);
                return Some(c);
            }
            i += 1;
        }
        None
    }
}

impl BoolNRA {
    pub fn is_wf(&self) -> (b: bool)
        ensures
            b == bool_nra_wf_spec(*self),
    {
        let mut pending: Vec<&BoolNRA> = Vec::new();
        pending.push(self);
        proof { pending_nra_wf_push(Seq::empty(), self); }
        while pending.len() > 0
            invariant
                pending_nra_wf(pending@) == bool_nra_wf_spec(*self),
            decreases pending_nra_weight(pending@),
        {
            let ghost before = pending@;
            let node = pending.pop().unwrap();
            assert(pending_nra_wf(before) == (pending_nra_wf(pending@) && bool_nra_wf_spec(*node)));
            assert(pending_nra_weight(before) == pending_nra_weight(pending@) + nra_ast_weight(*node));
            match node {
                BoolNRA::Guard(_) => {}
                BoolNRA::Atom { poly, .. } => {
                    if !nra_coefficients_are_wf(&poly.coeffs) {
                        assert(!bool_nra_wf_spec(*node));
                        return false;
                    }
                    assert(bool_nra_wf_spec(*node));
                }
                BoolNRA::Neg(p) => {
                    let ghost rest = pending@;
                    pending.push(p);
                    proof { pending_nra_wf_push(rest, p); }
                }
                BoolNRA::Conj(p, q) | BoolNRA::Disj(p, q) => {
                    let ghost rest = pending@;
                    pending.push(q);
                    proof { pending_nra_wf_push(rest, q); }
                    let ghost with_right = pending@;
                    pending.push(p);
                    proof { pending_nra_wf_push(with_right, p); }
                }
            }
        }
        true
    }
}

spec fn real_value(q: ExactRat) -> real {
    lra_rat_value(q.view_rat())
}

proof fn lemma_cast_product(x: int, y: int)
    ensures (x*y) as real == (x as real)*(y as real),
{
    assert((x*y) as real == (x as real)*(y as real)) by (nonlinear_arith);
}

proof fn lemma_affine_rat_eq(a: (int, int), b: (int, int))
    requires a.1 > 0, b.1 > 0,
    ensures rat_eq(a,b) == (lra_rat_value(a) == lra_rat_value(b)),
        rat_lt(a,b) == (lra_rat_value(a) < lra_rat_value(b)),
        rat_le(a,b) == (lra_rat_value(a) <= lra_rat_value(b)),
{
    let x = a.0 as real;
    let u = a.1 as real;
    let y = b.0 as real;
    let v = b.1 as real;
    lemma_cast_product(a.0,b.1);
    lemma_cast_product(b.0,a.1);
    assert((x / u <= y / v) == (x * v <= y * u)) by (nonlinear_arith)
        requires u > 0real, v > 0real;
    assert((x / u < y / v) == (x * v < y * u)) by (nonlinear_arith)
        requires u > 0real, v > 0real;
}

proof fn lemma_affine_rat_zero(a: ExactRat)
    requires a.wf(),
    ensures rat_eq(a.view_rat(),rat_zero()) == (real_value(a) == 0real),
{
    assert(lra_rat_value(rat_zero()) == 0real) by (nonlinear_arith);
    lemma_affine_rat_eq(a.view_rat(),rat_zero());
}

proof fn lemma_affine_rat_root(c: (int,int), a: (int,int), r: (int,int))
    requires c.1 > 0, a.1 > 0, r.1 > 0,
        r.0*a.0*c.1 == -c.0*a.1*r.1,
    ensures lra_rat_value(c) + lra_rat_value(a) * lra_rat_value(r) == 0real,
{
    let x = c.0 as real;
    let u = c.1 as real;
    let y = a.0 as real;
    let v = a.1 as real;
    let z = r.0 as real;
    let w = r.1 as real;
    lemma_cast_product(r.0,a.0);
    lemma_cast_product(r.0*a.0,c.1);
    lemma_cast_product(-c.0,a.1);
    lemma_cast_product(-c.0*a.1,r.1);
    assert(x/u+(y/v)*(z/w) == 0real) by (nonlinear_arith)
        requires u > 0real, v > 0real, w > 0real, z*y*u == -x*v*w;
}

spec fn affine_intercept(s: Seq<ExactRat>) -> real {
    if s.len() > 0 { real_value(s[0]) } else { 0real }
}

spec fn affine_slope(s: Seq<ExactRat>) -> real {
    if s.len() > 1 { real_value(s[1]) } else { 0real }
}

spec fn affine_poly(s: Seq<ExactRat>) -> bool {
    forall|i: int| 2 <= i < s.len() ==> #[trigger] real_value(s[i]) == 0real
}

spec fn affine_root(s: Seq<ExactRat>) -> real {
    -affine_intercept(s) / affine_slope(s)
}

proof fn lemma_zero_tail(s: Seq<ExactRat>)
    requires forall|i: int| 0 <= i < s.len() ==> #[trigger] real_value(s[i]) == 0real,
    ensures forall|z: real| #[trigger] nra_eval_poly_spec(s,z) == 0real,
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|i: int| 0 <= i < s.drop_first().len() implies
            #[trigger] real_value(s.drop_first()[i]) == 0real by {
            assert(s.drop_first()[i] == s[i+1]);
        }
        lemma_zero_tail(s.drop_first());
        assert forall|z: real| #[trigger] nra_eval_poly_spec(s,z) == 0real by {
            assert(nra_eval_poly_spec(s.drop_first(),z) == 0real);
            assert(real_value(s[0]) == 0real);
        }
    }
}

proof fn lemma_affine_poly_eval(s: Seq<ExactRat>, z: real)
    requires affine_poly(s),
    ensures nra_eval_poly_spec(s,z) == affine_intercept(s) + z * affine_slope(s),
{
    reveal_with_fuel(nra_eval_poly_spec, 3);
    if s.len() > 1 {
        let t = s.drop_first().drop_first();
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] real_value(t[i]) == 0real by {
            assert(t[i] == s[i+2]);
        }
        lemma_zero_tail(t);
        assert(nra_eval_poly_spec(t,z) == 0real);
        assert(s.drop_first()[0] == s[1]);
    }
}

fn real_sign_of_rat(q: &ExactRat) -> (s: Sign3)
    requires q.wf(),
    ensures s == real_sign(real_value(*q)),
{
    proof {
        lemma_affine_rat_eq(q.view_rat(),rat_zero());
        assert(lra_rat_value(rat_zero()) == 0real) by (nonlinear_arith);
    }
    Sign3::from_rat(q)
}

enum AffineRoot {
    Nonlinear,
    Constant(Sign3),
    Root { point: ExactRat, negative: bool },
}

#[verifier::spinoff_prover]
fn affine_poly_root(poly: &UniPolyRat) -> (result: AffineRoot)
    requires forall|i: int| 0 <= i < poly.coeffs@.len() ==> (#[trigger] poly.coeffs@[i]).wf(),
    ensures
        match result {
            AffineRoot::Nonlinear => !affine_poly(poly.coeffs@),
            AffineRoot::Constant(sign) => affine_poly(poly.coeffs@)
                && affine_slope(poly.coeffs@) == 0real
                && sign == real_sign(affine_intercept(poly.coeffs@)),
            AffineRoot::Root { point, negative } => affine_poly(poly.coeffs@) && point.wf()
                && affine_slope(poly.coeffs@) != 0real
                && negative == (affine_slope(poly.coeffs@) < 0real)
                && real_value(point) == affine_root(poly.coeffs@),
        },
{
    let mut i = 2;
    while i < poly.coeffs.len()
        invariant
            i >= 2,
            forall|k: int| 0 <= k < poly.coeffs@.len() ==> (#[trigger] poly.coeffs@[k]).wf(),
            forall|k: int| 2 <= k < i && k < poly.coeffs@.len() ==>
                #[trigger] real_value(poly.coeffs@[k]) == 0real,
        decreases poly.coeffs.len() as int - i,
    {
        let q = &poly.coeffs[i];
        proof { lemma_affine_rat_zero(*q); }
        if !q.is_zero() {
            assert(real_value(poly.coeffs@[i as int]) != 0real);
            return AffineRoot::Nonlinear;
        }
        i += 1;
    }
    if poly.coeffs.len() == 0 { return AffineRoot::Constant(Sign3::Zero); }
    let c = &poly.coeffs[0];
    if poly.coeffs.len() < 2 { return AffineRoot::Constant(real_sign_of_rat(c)); }
    let a = &poly.coeffs[1];
    proof { lemma_affine_rat_zero(*a); }
    if a.is_zero() { return AffineRoot::Constant(real_sign_of_rat(c)); }
    let neg_c = c.neg();
    proof {
        lemma_affine_rat_eq(neg_c.view_rat(),rat_neg(c.view_rat()));
        assert(lra_rat_value(rat_neg(c.view_rat())) == -real_value(*c)) by (nonlinear_arith)
            requires c.wf();
    }
    let root = neg_c.div_checked(a).unwrap();
    proof {
        lemma_affine_rat_root(
            rat_neg(neg_c.view_rat()), a.view_rat(), root.view_rat(),
        );
        assert(lra_rat_value(rat_neg(neg_c.view_rat())) == -real_value(neg_c)) by (nonlinear_arith)
            requires neg_c.wf();
        assert(real_value(root) == -real_value(*c)/real_value(*a)) by (nonlinear_arith)
            requires real_value(*a) != 0real,
                real_value(*c) + real_value(*a) * real_value(root) == 0real;
    }
    AffineRoot::Root { point: root, negative: matches!(real_sign_of_rat(a), Sign3::Neg) }
}

spec fn all_affine(phi: BoolNRA) -> bool
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) => true,
        BoolNRA::Atom { poly, .. } => affine_poly(poly.coeffs@),
        BoolNRA::Neg(p) => all_affine(*p),
        BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => all_affine(*p) && all_affine(*q),
    }
}

spec fn affine_roots(phi: BoolNRA) -> ISet<real>
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) => ISet::empty(),
        BoolNRA::Atom { poly, .. } =>
            if affine_slope(poly.coeffs@) == 0real { ISet::empty() }
            else { iset![affine_root(poly.coeffs@)] },
        BoolNRA::Neg(p) => affine_roots(*p),
        BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => affine_roots(*p).union(affine_roots(*q)),
    }
}

spec fn pending_affine(phi: Seq<&BoolNRA>) -> bool
    decreases phi.len(),
{
    phi.len() == 0 || (all_affine(*phi.last()) && pending_affine(phi.drop_last()))
}

spec fn pending_roots(phi: Seq<&BoolNRA>) -> ISet<real>
    decreases phi.len(),
{
    if phi.len() == 0 { ISet::empty() }
    else { affine_roots(*phi.last()).union(pending_roots(phi.drop_last())) }
}

spec fn root_set(roots: Seq<ExactRat>) -> ISet<real> {
    ISet::new(|r: real| exists|i: int| 0 <= i < roots.len() && #[trigger] real_value(roots[i]) == r)
}

proof fn lemma_root_push(roots: Seq<ExactRat>, r: ExactRat)
    ensures root_set(roots.push(r)) =~= root_set(roots).insert(real_value(r)),
{
    assert forall|x: real| #[trigger] root_set(roots.push(r)).contains(x) implies
        root_set(roots).insert(real_value(r)).contains(x) by {
        let i = choose|i: int| 0 <= i < roots.push(r).len() && #[trigger] real_value(roots.push(r)[i]) == x;
        if i < roots.len() {
            assert(roots[i] == roots.push(r)[i]);
        }
    }
    assert forall|x: real| #[trigger] root_set(roots).contains(x) implies root_set(roots.push(r)).contains(x) by {
        let i = choose|i: int| 0 <= i < roots.len() && #[trigger] real_value(roots[i]) == x;
        assert(roots.push(r)[i] == roots[i]);
    }
    assert(roots.push(r)[roots.len() as int] == r);
    assert(root_set(roots.push(r)).contains(real_value(r)));
}

proof fn lemma_affine_push(s: Seq<&BoolNRA>, p: &BoolNRA)
    ensures
        pending_affine(s.push(p)) == (pending_affine(s) && all_affine(*p)),
        pending_roots(s.push(p)) =~= pending_roots(s).union(affine_roots(*p)),
{
    assert(s.push(p).drop_last() =~= s);
    assert(s.push(p).last() == p);
}

#[verifier::spinoff_prover]
fn collect_affine_roots(phi: &BoolNRA) -> (roots: Option<Vec<ExactRat>>)
    requires bool_nra_wf_spec(*phi),
    ensures
        roots.is_some() == all_affine(*phi),
        roots.is_some() ==> {
            let r = roots.unwrap()@;
            &&& forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).wf()
            &&& root_set(r) =~= affine_roots(*phi)
        },
{
    let mut work: Vec<&BoolNRA> = Vec::new();
    let mut roots: Vec<ExactRat> = Vec::new();
    proof { lemma_affine_push(work@,phi); pending_nra_wf_push(work@,phi); }
    work.push(phi);
    while work.len() > 0
        invariant
            pending_nra_wf(work@),
            pending_affine(work@) == all_affine(*phi),
            pending_roots(work@).union(root_set(roots@)) =~= affine_roots(*phi),
            forall|i: int| 0 <= i < roots@.len() ==> (#[trigger] roots@[i]).wf(),
        decreases pending_nra_weight(work@),
    {
        let ghost prior = work@;
        let ghost old_roots = roots@;
        let node = work.pop().unwrap();
        assert(pending_affine(prior) == (all_affine(*node) && pending_affine(work@)));
        assert(pending_roots(prior) =~= affine_roots(*node).union(pending_roots(work@)));
        assert(pending_nra_weight(prior) == pending_nra_weight(work@) + nra_ast_weight(*node));
        match node {
            BoolNRA::Guard(_) => {},
            BoolNRA::Atom { poly, .. } => {
                match affine_poly_root(poly) {
                    AffineRoot::Nonlinear => {
                        assert(!all_affine(*phi));
                        return None;
                    },
                    AffineRoot::Constant(_) => {},
                    AffineRoot::Root { point: q, .. } => {
                        proof { lemma_root_push(roots@,q); }
                        roots.push(q);
                    },
                }
            },
            BoolNRA::Neg(p) => {
                proof { lemma_affine_push(work@,p); pending_nra_wf_push(work@,p); }
                work.push(p);
            },
            BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => {
                proof { lemma_affine_push(work@,q); pending_nra_wf_push(work@,q); }
                work.push(q);
                proof { lemma_affine_push(work@,p); pending_nra_wf_push(work@,p); }
                work.push(p);
            },
        }
        assert(pending_roots(work@).union(root_set(roots@)) =~= pending_roots(prior).union(root_set(old_roots)));
    }
    Some(roots)
}

spec fn same_root_cell(roots: ISet<real>, x: real, y: real) -> bool {
    forall|r: real| #[trigger] roots.contains(r) ==>
        ((x < r) == (y < r)) && ((x > r) == (y > r))
}

spec fn real_sign(value: real) -> Sign3 {
    if value < 0real { Sign3::Neg }
    else if value == 0real { Sign3::Zero }
    else { Sign3::Pos }
}

proof fn lemma_affine_cell(phi: BoolNRA, x: real, y: real)
    requires all_affine(phi), same_root_cell(affine_roots(phi),x,y),
    ensures bool_nra_eval_spec(phi,x) == bool_nra_eval_spec(phi,y),
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) => {},
        BoolNRA::Atom{ poly, .. } => {
            let c = poly.coeffs@;
            let a = affine_slope(c);
            let b = affine_intercept(c);
            lemma_affine_poly_eval(c,x);
            lemma_affine_poly_eval(c,y);
            if a != 0real {
                let r = affine_root(c);
                assert(affine_roots(phi).contains(r));
                assert((x < r) == (y < r) && (x > r) == (y > r));
                assert(real_sign(b+x*a) == real_sign(b+y*a)) by (nonlinear_arith)
                    requires a != 0real, r == -b/a,
                        (x < r) == (y < r), (x > r) == (y > r);
            }
        },
        BoolNRA::Neg(p) => lemma_affine_cell(*p,x,y),
        BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => {
            assert forall|r: real| #[trigger] affine_roots(*p).contains(r) implies
                ((x < r) == (y < r)) && ((x > r) == (y > r)) by {
                assert(affine_roots(phi).contains(r));
            }
            assert forall|r: real| #[trigger] affine_roots(*q).contains(r) implies
                ((x < r) == (y < r)) && ((x > r) == (y > r)) by {
                assert(affine_roots(phi).contains(r));
            }
            lemma_affine_cell(*p,x,y);
            lemma_affine_cell(*q,x,y);
        },
    }
}

spec fn nondecreasing_real(roots: Seq<ExactRat>) -> bool {
    forall|a: int,b: int| 0 <= a < b < roots.len() ==>
        #[trigger] real_value(roots[a]) <= #[trigger] real_value(roots[b])
}

#[verifier::spinoff_prover]
fn order_affine_roots(roots: &[ExactRat]) -> (out: Vec<ExactRat>)
    requires forall|i: int| 0 <= i < roots@.len() ==> (#[trigger] roots@[i]).wf(),
    ensures
        forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i]).wf(),
        root_set(out@) =~= root_set(roots@),
        nondecreasing_real(out@),
{
    let ids = crate::rqc::sorted_root_indices(roots);
    let mut out: Vec<ExactRat> = Vec::new();
    let mut i = 0;
    while i < ids.len()
        invariant
            i <= ids@.len(), out@.len() == i,
            forall|p: int| 0 <= p < ids@.len() ==> (#[trigger] ids@[p]) < roots@.len(),
            forall|p: int| 0 <= p < roots@.len() ==> (#[trigger] roots@[p]).wf(),
            forall|p: int| 0 <= p < i ==> (#[trigger] out@[p]) == roots@[ids@[p] as int],
        decreases ids@.len() - i,
    {
        out.push(roots[ids[i]].clone_rat());
        i += 1;
    }
    proof {
        assert forall|a: int,b: int| 0 <= a < b < out@.len() implies
            #[trigger] real_value(out@[a]) <= #[trigger] real_value(out@[b]) by {
            let x = roots@[ids@[a] as int];
            let y = roots@[ids@[b] as int];
            assert(rat_le(x.view_rat(),y.view_rat()));
            lemma_affine_rat_eq(x.view_rat(),y.view_rat());
        }
        assert forall|z: real| #[trigger] root_set(out@).contains(z) implies root_set(roots@).contains(z) by {
            let j = choose|j: int| 0 <= j < out@.len() && #[trigger] real_value(out@[j]) == z;
            assert(real_value(roots@[ids@[j] as int]) == z);
        }
        assert forall|z: real| #[trigger] root_set(roots@).contains(z) implies root_set(out@).contains(z) by {
            let j = choose|j: int| 0 <= j < roots@.len() && #[trigger] real_value(roots@[j]) == z;
            assert(ids@.contains(j as usize));
            let k = choose|k: int| 0 <= k < ids@.len() && ids@[k] == j as usize;
            assert(real_value(out@[k]) == z);
        }
    }
    out
}

proof fn lemma_cell_split(s: Seq<ExactRat>, x: real, i: int) -> (k: int)
    requires 0 <= i <= s.len(),
        forall|j: int| 0 <= j < i ==> #[trigger] real_value(s[j]) < x,
    ensures 0 <= k <= s.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] real_value(s[j]) < x,
        k < s.len() ==> real_value(s[k]) >= x,
    decreases s.len() - i,
{
    if i == s.len() || real_value(s[i]) >= x { i }
    else { lemma_cell_split(s,x,i+1) }
}

spec fn root_values_wf(s: Seq<ExactRat>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).wf()
}

spec fn samples_cover(s: Seq<ExactRat>, pts: Seq<ExactRat>) -> bool {
    &&& pts.len() == 2*s.len()+1
    &&& root_values_wf(pts)
    &&& (s.len() > 0 ==> real_value(pts[0]) < real_value(s[0])
        && real_value(s.last()) < real_value(pts.last()))
    &&& forall|i: int| 0 <= i < s.len() ==>
        #[trigger] real_value(pts[2*i+1]) == real_value(s[i])
    &&& forall|i: int| 0 <= i && i+1 < s.len() && real_value(s[i]) < real_value(s[i+1]) ==>
        real_value(s[i]) < #[trigger] real_value(pts[2*i+2]) < real_value(s[i+1])
}

#[verifier::spinoff_prover]
proof fn lemma_affine_samples(s: Seq<ExactRat>, pts: Seq<ExactRat>, x: real) -> (j: int)
    requires nondecreasing_real(s), samples_cover(s,pts),
    ensures 0 <= j < pts.len(), same_root_cell(root_set(s),x,real_value(pts[j])),
{
    if s.len() == 0 { return 0; }
    let i = lemma_cell_split(s,x,0);
    if i < s.len() && real_value(s[i]) == x {
        assert(real_value(pts[2*i+1]) == x);
        return 2*i+1;
    }
    let j = 2*i;
    let y = real_value(pts[j]);
    if i == 0 {
        assert(y < real_value(s[i]));
    } else if i == s.len() {
        assert(pts[j] == pts.last());
        assert(real_value(s[i-1]) < y);
    } else {
        assert(real_value(s[i-1]) < x < real_value(s[i]));
        let k = i - 1;
        assert(k+1 == i);
        assert(real_value(s[k]) < real_value(pts[2*k+2]) < real_value(s[k+1]));
        assert(real_value(s[i-1]) < y < real_value(s[i]));
    }
    assert forall|z: real| #[trigger] root_set(s).contains(z) implies
        ((x < z) == (y < z)) && ((x > z) == (y > z)) by {
        let k = choose|k: int| 0 <= k < s.len() && #[trigger] real_value(s[k]) == z;
        if k < i {
            assert(real_value(s[k]) <= real_value(s[i-1]));
        } else {
            assert(real_value(s[k]) >= real_value(s[i]));
        }
    }
    j
}

#[verifier::spinoff_prover]
fn make_affine_samples(roots: &[ExactRat]) -> (points: Vec<ExactRat>)
    requires root_values_wf(roots@),
    ensures samples_cover(roots@,points@),
{
    let mut points = Vec::new();
    if roots.len() == 0 {
        points.push(ExactRat::zero());
        return points;
    }
    let one = ExactRat::one();
    let first = roots[0].sub(&one);
    proof {
        ExactRat::lemma_rat_sub_one_lt(roots@[0].view_rat(),first.view_rat());
        lemma_affine_rat_eq(first.view_rat(),roots@[0].view_rat());
    }
    points.push(first);
    let mut i = 0;
    while i < roots.len()
        invariant
            i <= roots@.len(), roots@.len() > 0, root_values_wf(roots@),
            one.wf(), one.view_rat() == (1int,1int),
            points@.len() == 2*i+1,
            root_values_wf(points@),
            real_value(points@[0]) < real_value(roots@[0]),
            i == roots@.len() ==> real_value(roots@.last()) < real_value(points@.last()),
            forall|k: int| 0 <= k < i ==> #[trigger] real_value(points@[2*k+1]) == real_value(roots@[k]),
            forall|k: int| 0 <= k < i && k+1 < roots@.len() && real_value(roots@[k]) < real_value(roots@[k+1]) ==>
                real_value(roots@[k]) < #[trigger] real_value(points@[2*k+2]) < real_value(roots@[k+1]),
        decreases roots@.len() - i,
    {
        let cur = &roots[i];
        let ghost prior = points@;
        points.push(cur.clone_rat());
        let next = if i+1 < roots.len() {
            let neighbor = &roots[i+1];
            let mid = cur.midpoint(neighbor);
            proof {
                lemma_affine_rat_eq(cur.view_rat(),neighbor.view_rat());
                if real_value(*cur) < real_value(*neighbor) {
                    ExactRat::lemma_rat_mid_between(cur.view_rat(),neighbor.view_rat(),mid.view_rat());
                    lemma_affine_rat_eq(cur.view_rat(),mid.view_rat());
                    lemma_affine_rat_eq(mid.view_rat(),neighbor.view_rat());
                }
            }
            mid
        } else {
            let end = cur.add(&one);
            proof {
                ExactRat::lemma_rat_lt_add_one(cur.view_rat(),end.view_rat());
                lemma_affine_rat_eq(cur.view_rat(),end.view_rat());
            }
            end
        };
        points.push(next);
        proof {
            assert(points@[2*(i as int)+1] == *cur);
            assert(points@[2*(i as int)+2] == next);
            assert(points@.take(prior.len() as int) =~= prior);
        }
        i += 1;
    }
    points
}

// Repeated cuts do not introduce new cells. Keep one representative so
// that repeated atoms do not trigger repeated scans of the entire formula.
#[verifier::spinoff_prover]
fn compact_affine_roots(roots: &[ExactRat]) -> (out: Vec<ExactRat>)
    requires root_values_wf(roots@), nondecreasing_real(roots@),
    ensures root_values_wf(out@), nondecreasing_real(out@),
        root_set(out@) =~= root_set(roots@),
        forall|a: int, b: int| 0 <= a < b < out@.len() ==>
            #[trigger] real_value(out@[a]) < #[trigger] real_value(out@[b]),
{
    let mut out: Vec<ExactRat> = Vec::new();
    let mut i = 0;
    while i < roots.len()
        invariant
            i <= roots.len(), out.len() <= i,
            root_values_wf(roots@), nondecreasing_real(roots@), root_values_wf(out@),
            root_set(out@) =~= root_set(roots@.take(i as int)),
            i > 0 ==> out.len() > 0 && real_value(out@.last()) == real_value(roots@[i as int - 1]),
            forall|a: int, b: int| 0 <= a < b < out@.len() ==>
                #[trigger] real_value(out@[a]) < #[trigger] real_value(out@[b]),
        decreases roots.len() - i,
    {
        let cur = &roots[i];
        let ghost prior = out@;
        proof {
            let prefix = roots@.take(i as int);
            assert(roots@.take(i+1) =~= prefix.push(*cur));
            lemma_root_push(prefix,*cur);
            if i > 0 {
                lemma_affine_rat_eq(prior.last().view_rat(),cur.view_rat());
                assert(real_value(roots@[i as int - 1]) <= real_value(*cur));
                assert(root_set(prior).contains(real_value(prior.last())));
            }
        }
        if out.len() == 0 || !out[out.len()-1].eq_rat(cur) {
            out.push(cur.clone_rat());
            proof {
                lemma_root_push(prior,*cur);
                assert forall|a: int, b: int| 0 <= a < b < out@.len() implies
                    #[trigger] real_value(out@[a]) < #[trigger] real_value(out@[b]) by {
                    if b == prior.len() && a < prior.len() - 1 {
                        assert(real_value(prior[a]) < real_value(prior[prior.len()-1]));
                    }
                }
            }
        }
        i += 1;
    }
    assert(roots@.take(i as int) =~= roots@);
    out
}

/// A complete decision for affine formulas. Nonconstant nonlinear atoms use
/// the algebraic backend, while padded zero coefficients remain affine.
#[verifier::spinoff_prover]
fn try_decide_affine_cells(phi: &BoolNRA) -> (answer: Option<bool>)
    requires bool_nra_wf_spec(*phi),
    ensures
        answer.is_some() == all_affine(*phi),
        answer.is_some() ==> answer.unwrap() == nra_decide_1_spec(*phi),
{
    let roots = collect_affine_roots(phi)?;
    let ordered = order_affine_roots(roots.as_slice());
    let sorted = compact_affine_roots(ordered.as_slice());
    let points = make_affine_samples(sorted.as_slice());
    let mut i = 0;
    while i < points.len()
        invariant
            i <= points@.len(),
            bool_nra_wf_spec(*phi), all_affine(*phi),
            samples_cover(sorted@,points@),
            forall|j: int| 0 <= j < i ==> !#[trigger] bool_nra_eval_spec(*phi,real_value(points@[j])),
        decreases points@.len() - i,
    {
        let z = &points[i];
        if phi.eval_rat_wf(z) {
            assert(nra_decide_1_spec(*phi));
            return Some(true);
        }
        i += 1;
    }
    proof {
        if nra_decide_1_spec(*phi) {
            let z = choose|z: real| bool_nra_eval_spec(*phi,z);
            let j = lemma_affine_samples(sorted@,points@,z);
            lemma_affine_cell(*phi,z,real_value(points@[j]));
            assert(false);
        }
    }
    Some(false)
}

spec fn real_lower(bound: LowerBound, z: real) -> bool {
    match bound {
        LowerBound::NegInf => true,
        LowerBound::Finite { val, strict } =>
            if strict { real_value(val) < z } else { real_value(val) <= z },
    }
}

spec fn real_upper(bound: UpperBound, z: real) -> bool {
    match bound {
        UpperBound::PosInf => true,
        UpperBound::Finite { val, strict } =>
            if strict { z < real_value(val) } else { z <= real_value(val) },
    }
}

proof fn lemma_lower_intersection(a: LowerBound, b: LowerBound, c: LowerBound)
    requires a.wf(), b.wf(), c == (if a.le_spec(&b) { b } else { a }),
    ensures forall|z: real| #[trigger] real_lower(c,z) == (real_lower(a,z) && real_lower(b,z)),
{
    if let (LowerBound::Finite { val: av, .. }, LowerBound::Finite { val: bv, .. }) = (a,b) {
        lemma_affine_rat_eq(av.view_rat(),bv.view_rat());
    }
}

proof fn lemma_upper_intersection(a: UpperBound, b: UpperBound, c: UpperBound)
    requires a.wf(), b.wf(), c == (if a.le_spec(&b) { a } else { b }),
    ensures forall|z: real| #[trigger] real_upper(c,z) == (real_upper(a,z) && real_upper(b,z)),
{
    if let (UpperBound::Finite { val: av, .. }, UpperBound::Finite { val: bv, .. }) = (a,b) {
        lemma_affine_rat_eq(av.view_rat(),bv.view_rat());
    }
}

proof fn lemma_real_avoids_finite(excluded: Seq<ExactRat>, lo: real, hi: real) -> (z: real)
    requires lo < hi,
    ensures lo < z < hi, !root_set(excluded).contains(z),
    decreases excluded.len(),
{
    if excluded.len() == 0 { return (lo+hi)/2real; }
    let r = real_value(excluded.last());
    let bound = if lo < r < hi { r } else { hi };
    let z = lemma_real_avoids_finite(excluded.drop_last(),lo,bound);
    assert(excluded.drop_last().push(excluded.last()) =~= excluded);
    lemma_root_push(excluded.drop_last(),excluded.last());
    z
}

proof fn lemma_excluded_real(excluded: Seq<ExactRat>, q: ExactRat)
    requires root_values_wf(excluded), q.wf(),
    ensures root_set(excluded).contains(real_value(q)) ==
        crate::rqc::contains_rat_elem(excluded,q.view_rat()),
{
    if root_set(excluded).contains(real_value(q)) {
        let j = choose|j: int| 0 <= j < excluded.len() && #[trigger] real_value(excluded[j]) == real_value(q);
        lemma_affine_rat_eq(excluded[j].view_rat(),q.view_rat());
    }
    if crate::rqc::contains_rat_elem(excluded,q.view_rat()) {
        let j = choose|j: int| 0 <= j < excluded.len() && rat_eq((#[trigger] excluded[j]).view_rat(),q.view_rat());
        lemma_affine_rat_eq(excluded[j].view_rat(),q.view_rat());
        assert(real_value(excluded[j]) == real_value(q));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_affine_interval(lo: LowerBound, hi: UpperBound, excluded: Seq<ExactRat>)
    requires lo.wf(), hi.wf(), root_values_wf(excluded),
    ensures crate::rqc::helly_decide_bounds_spec(lo,hi,excluded) ==
        (exists|z: real| #[trigger] real_lower(lo,z) && #[trigger] real_upper(hi,z)
            && !root_set(excluded).contains(z)),
{
    match (lo,hi) {
        (LowerBound::NegInf,UpperBound::PosInf) => {
            let z = lemma_real_avoids_finite(excluded,0real,1real);
            assert(real_lower(lo,z) && real_upper(hi,z));
        },
        (LowerBound::NegInf,UpperBound::Finite { val, .. }) => {
            let v = real_value(val);
            let z = lemma_real_avoids_finite(excluded,v-1real,v);
            assert(real_lower(lo,z) && real_upper(hi,z));
        },
        (LowerBound::Finite { val, .. },UpperBound::PosInf) => {
            let v = real_value(val);
            let z = lemma_real_avoids_finite(excluded,v,v+1real);
            assert(real_lower(lo,z) && real_upper(hi,z));
        },
        (LowerBound::Finite { val: l, strict: ls }, UpperBound::Finite { val: h, strict: hs }) => {
            lemma_affine_rat_eq(l.view_rat(),h.view_rat());
            lemma_affine_rat_eq(h.view_rat(),l.view_rat());
            let rl = real_value(l);
            let rh = real_value(h);
            if rl < rh {
                let z = lemma_real_avoids_finite(excluded,rl,rh);
                assert(real_lower(lo,z) && real_upper(hi,z));
            } else {
                lemma_excluded_real(excluded,l);
                if rl == rh && !ls && !hs && !root_set(excluded).contains(rl) {
                    assert(real_lower(lo,rl) && real_upper(hi,rl));
                } else {
                    assert forall|z: real| #[trigger] real_lower(lo,z) && #[trigger] real_upper(hi,z)
                        implies root_set(excluded).contains(z) by {
                        assert(z == rl);
                    }
                }
            }
        },
    }
}

spec fn affine_conjunction(phi: BoolNRA) -> bool
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) => true,
        BoolNRA::Atom { poly, .. } => affine_poly(poly.coeffs@),
        BoolNRA::Conj(p,q) => affine_conjunction(*p) && affine_conjunction(*q),
        _ => false,
    }
}

spec fn pending_conjunction(work: Seq<&BoolNRA>) -> bool
    decreases work.len(),
{
    work.len() == 0 || (affine_conjunction(*work.last()) && pending_conjunction(work.drop_last()))
}

spec fn pending_truth(work: Seq<&BoolNRA>, z: real) -> bool
    decreases work.len(),
{
    work.len() == 0 || (bool_nra_eval_spec(*work.last(),z) && pending_truth(work.drop_last(),z))
}

proof fn lemma_conjunction_push(work: Seq<&BoolNRA>, node: &BoolNRA)
    ensures
        pending_conjunction(work.push(node)) == (pending_conjunction(work) && affine_conjunction(*node)),
        forall|z: real| #[trigger] pending_truth(work.push(node),z) ==
            (pending_truth(work,z) && bool_nra_eval_spec(*node,z)),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

spec fn normalized_truth(b: crate::rqc::SignSplitBound, z: real) -> bool {
    match b {
        crate::rqc::SignSplitBound::Guard(ok) => ok,
        crate::rqc::SignSplitBound::Bound { op, threshold } =>
            cmp_holds_sign_spec(op, real_sign(z-real_value(threshold))),
    }
}

#[verifier::spinoff_prover]
fn normalize_affine_atom(poly: &UniPolyRat, op: CmpOp) -> (b: Option<crate::rqc::SignSplitBound>)
    requires root_values_wf(poly.coeffs@),
    ensures b.is_some() == affine_poly(poly.coeffs@),
        b.is_some() ==> b.unwrap().wf(),
        b.is_some() ==> forall|z: real| #[trigger] normalized_truth(b.unwrap(),z) ==
            cmp_holds_sign_spec(op,real_sign(nra_eval_poly_spec(poly.coeffs@,z))),
{
    use crate::rqc::SignSplitBound;
    match affine_poly_root(poly) {
        AffineRoot::Nonlinear => None,
        AffineRoot::Constant(sign) => {
            let bound = SignSplitBound::Guard(cmp_holds_sign(op,sign));
            assert forall|z: real| #[trigger] normalized_truth(bound,z) ==
                cmp_holds_sign_spec(op,real_sign(nra_eval_poly_spec(poly.coeffs@,z))) by {
                lemma_affine_poly_eval(poly.coeffs@,z);
            }
            Some(bound)
        },
        AffineRoot::Root { point, negative } => {
            let norm_op = if negative { op.rev() } else { op };
            let ghost r = real_value(point);
            let bound = SignSplitBound::Bound { op: norm_op, threshold: point };
            assert forall|z: real| #[trigger] normalized_truth(bound,z) ==
                cmp_holds_sign_spec(op,real_sign(nra_eval_poly_spec(poly.coeffs@,z))) by {
                let a = affine_slope(poly.coeffs@);
                let b = affine_intercept(poly.coeffs@);
                lemma_affine_poly_eval(poly.coeffs@,z);
                assert(if negative { real_sign(b+z*a) == neg_sign_spec(real_sign(z-r)) }
                    else { real_sign(b+z*a) == real_sign(z-r) }) by (nonlinear_arith)
                    requires a != 0real, r == -b/a, negative == (a < 0real);
                if negative {
                    match op { CmpOp::Eq | CmpOp::Ne | CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {} }
                }
            }
            Some(bound)
        },
    }
}

struct AffineIntersection {
    guards: bool,
    lo: LowerBound,
    hi: UpperBound,
    excluded: Vec<ExactRat>,
}

impl AffineIntersection {
    spec fn wf(self) -> bool {
        self.lo.wf() && self.hi.wf() && root_values_wf(self.excluded@)
    }

    spec fn holds(self, z: real) -> bool {
        self.guards && real_lower(self.lo,z) && real_upper(self.hi,z)
            && !root_set(self.excluded@).contains(z)
    }

    #[verifier::spinoff_prover]
    fn refine(&mut self, bound: crate::rqc::SignSplitBound)
        requires old(self).wf(), bound.wf(),
        ensures
            final(self).wf(),
            forall|z: real| #[trigger] final(self).holds(z) ==
                (old(self).holds(z) && normalized_truth(bound,z)),
    {
        use crate::rqc::SignSplitBound;
        let ghost prior = *self;
        match bound {
            SignSplitBound::Guard(ok) => self.guards = self.guards && ok,
            SignSplitBound::Bound { op, threshold } => {
                match op {
                    CmpOp::Ge | CmpOp::Gt | CmpOp::Eq => {
                        let lo = LowerBound::Finite { val: threshold.clone_rat(), strict: matches!(op, CmpOp::Gt) };
                        self.lo = self.lo.max_bound(&lo);
                        proof { lemma_lower_intersection(prior.lo,lo,self.lo); }
                        if matches!(op, CmpOp::Eq) {
                            let hi = UpperBound::Finite { val: threshold, strict: false };
                            self.hi = self.hi.min_bound(&hi);
                            proof { lemma_upper_intersection(prior.hi,hi,self.hi); }
                        }
                    },
                    CmpOp::Le | CmpOp::Lt => {
                        let hi = UpperBound::Finite { val: threshold, strict: matches!(op, CmpOp::Lt) };
                        self.hi = self.hi.min_bound(&hi);
                        proof { lemma_upper_intersection(prior.hi,hi,self.hi); }
                    },
                    CmpOp::Ne => {
                        proof { lemma_root_push(self.excluded@,threshold); }
                        self.excluded.push(threshold);
                    },
                }
                assert forall|z: real| #[trigger] self.holds(z) ==
                    (prior.holds(z) && normalized_truth(bound,z)) by {
                    assert(true);
                }
            },
        }
    }

    fn decide(&self) -> (b: bool)
        requires self.wf(),
        ensures b == (exists|z: real| #[trigger] self.holds(z)),
    {
        if !self.guards { return false; }
        let (yes,_) = crate::rqc::helly_decide_bounds(&self.lo,&self.hi,self.excluded.as_slice());
        proof {
            lemma_affine_interval(self.lo,self.hi,self.excluded@);
            if yes {
                let z = choose|z: real| #[trigger] real_lower(self.lo,z) && #[trigger] real_upper(self.hi,z)
                    && !root_set(self.excluded@).contains(z);
                assert(self.holds(z));
            } else if (exists|z: real| #[trigger] self.holds(z)) {
                let z = choose|z: real| #[trigger] self.holds(z);
                assert(real_lower(self.lo,z) && real_upper(self.hi,z)
                    && !root_set(self.excluded@).contains(z));
                assert(false);
            }
        }
        yes
    }
}

#[verifier::spinoff_prover]
fn try_decide_affine_conjunction(phi: &BoolNRA) -> (answer: Option<bool>)
    requires bool_nra_wf_spec(*phi),
    ensures
        answer.is_some() == affine_conjunction(*phi),
        answer.is_some() ==> answer.unwrap() == nra_decide_1_spec(*phi),
{
    let mut bounds = AffineIntersection {
        guards: true, lo: LowerBound::NegInf, hi: UpperBound::PosInf, excluded: Vec::new(),
    };
    let mut work: Vec<&BoolNRA> = Vec::new();
    proof { lemma_conjunction_push(work@,phi); pending_nra_wf_push(work@,phi); }
    work.push(phi);
    while work.len() > 0
        invariant
            bounds.wf(),
            pending_nra_wf(work@),
            pending_conjunction(work@) == affine_conjunction(*phi),
            forall|z: real| #[trigger] bool_nra_eval_spec(*phi,z) ==
                (bounds.holds(z) && pending_truth(work@,z)),
        decreases pending_nra_weight(work@),
    {
        let ghost before = work@;
        let ghost old_bounds = bounds;
        let node = work.pop().unwrap();
        assert(pending_conjunction(before) == (affine_conjunction(*node) && pending_conjunction(work@)));
        assert(pending_nra_weight(before) == pending_nra_weight(work@) + nra_ast_weight(*node));
        match node {
            BoolNRA::Guard(ok) => {
                bounds.refine(crate::rqc::SignSplitBound::Guard(*ok));
            },
            BoolNRA::Atom { poly, op } => {
                let b = normalize_affine_atom(poly,*op)?;
                bounds.refine(b);
            },
            BoolNRA::Conj(p,q) => {
                proof { lemma_conjunction_push(work@,q); pending_nra_wf_push(work@,q); }
                work.push(q);
                proof { lemma_conjunction_push(work@,p); pending_nra_wf_push(work@,p); }
                work.push(p);
            },
            _ => return None,
        }
        assert forall|z: real| #[trigger] bool_nra_eval_spec(*phi,z) ==
            (bounds.holds(z) && pending_truth(work@,z)) by {
                assert(pending_truth(before,z) ==
                    (bool_nra_eval_spec(*node,z) && pending_truth(before.drop_last(),z)));
                assert(old_bounds.holds(z) == old_bounds.holds(z));
        }
    }
    let yes = bounds.decide();
    proof {
        if nra_decide_1_spec(*phi) {
            let z = choose|z: real| bool_nra_eval_spec(*phi,z);
            assert(bounds.holds(z));
        }
        if yes {
            let z = choose|z: real| #[trigger] bounds.holds(z);
            assert(bool_nra_eval_spec(*phi,z));
        }
    }
    Some(yes)
}

/// The affine decision uses interval intersection for conjunctions and
/// ordered real-line cells for formulas with negation or disjunction.
fn try_decide_affine_nra(phi: &BoolNRA) -> (answer: Option<bool>)
    requires bool_nra_wf_spec(*phi),
    ensures
        answer.is_some() == all_affine(*phi),
        answer.is_some() ==> answer.unwrap() == nra_decide_1_spec(*phi),
{
    if let Some(value) = try_decide_affine_conjunction(phi) {
        // Establish that all leaves are affine without taking a second pass.
        proof { lemma_conjunction_is_affine(*phi); }
        return Some(value);
    }
    try_decide_affine_cells(phi)
}

/// Each atom stores the constant and at most one linear coefficient.
pub(crate) open spec fn bool_nra_linear_spec(phi: BoolNRA) -> bool
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) => true,
        BoolNRA::Atom { poly, .. } => poly.coeffs@.len() <= 2,
        BoolNRA::Neg(p) => bool_nra_linear_spec(*p),
        BoolNRA::Conj(p, q) => bool_nra_linear_spec(*p) && bool_nra_linear_spec(*q),
        BoolNRA::Disj(p, q) => bool_nra_linear_spec(*p) && bool_nra_linear_spec(*q),
    }
}

proof fn lemma_linear_is_affine(phi: BoolNRA)
    requires bool_nra_linear_spec(phi),
    ensures all_affine(phi),
    decreases phi,
{
    match phi {
        BoolNRA::Neg(p) => lemma_linear_is_affine(*p),
        BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => {
            lemma_linear_is_affine(*p);
            lemma_linear_is_affine(*q);
        },
        _ => {},
    }
}

/// A verified entry point for the linear fragment. No Sturm fallback.
pub(crate) fn decide_linear_1(phi: &BoolNRA) -> (res: bool)
    requires
        bool_nra_wf_spec(*phi),
        bool_nra_linear_spec(*phi),
    ensures
        res == nra_decide_1_spec(*phi),
{
    proof { lemma_linear_is_affine(*phi); }
    try_decide_affine_nra(phi).unwrap()
}

proof fn lemma_conjunction_is_affine(phi: BoolNRA)
    requires affine_conjunction(phi),
    ensures all_affine(phi),
    decreases phi,
{
    if let BoolNRA::Conj(p,q) = phi {
        lemma_conjunction_is_affine(*p);
        lemma_conjunction_is_affine(*q);
    }
}

spec fn sturm_chain_wf(chain: Seq<UniPolyRat>) -> bool {
    forall|j: int| 0 <= j < chain.len() ==> #[trigger] root_values_wf(chain[j].coeffs@)
}

// (number of variations, most recent nonzero sign). A zero leaves both
// components unchanged, even between two opposite signs.
spec fn sturm_variations_state(chain: Seq<UniPolyRat>, x: real) -> (nat, Sign3)
    decreases chain.len(),
{
    if chain.len() == 0 {
        (0, Sign3::Zero)
    } else {
        let (n, prev) = sturm_variations_state(chain.drop_last(),x);
        let sign = real_sign(nra_eval_poly_spec(chain.last().coeffs@,x));
        if sign == Sign3::Zero {
            (n, prev)
        } else {
            (n + (if prev != Sign3::Zero && prev != sign { 1nat } else { 0nat }), sign)
        }
    }
}

#[verifier::spinoff_prover]
fn checked_sturm_variations(chain: &[UniPolyRat], x: &ExactRat) -> (v: Option<usize>)
    ensures
        v.is_some() == (x.wf() && sturm_chain_wf(chain@)),
        v.is_some() ==> v.unwrap() == sturm_variations_state(chain@,real_value(*x)).0,
{
    if !exact_rat_is_wf(x) { return None; }
    let mut i = 0;
    while i < chain.len()
        invariant
            i <= chain@.len(),
            sturm_chain_wf(chain@.take(i as int)),
        decreases chain@.len() - i,
    {
        if !chain[i].is_wf() {
            assert(!root_values_wf(chain@[i as int].coeffs@));
            return None;
        }
        i += 1;
    }
    assert(chain@.take(chain@.len() as int) =~= chain@);
    let mut prev = Sign3::Zero;
    let mut count = 0usize;
    i = 0;
    while i < chain.len()
        invariant
            i <= chain@.len(), count <= i, x.wf(), sturm_chain_wf(chain@),
            sturm_variations_state(chain@.take(i as int),real_value(*x)) == (count as nat,prev),
        decreases chain@.len() - i,
    {
        let p = &chain[i];
        assert(root_values_wf(chain@[i as int].coeffs@));
        let value = p.eval_rat(x);
        let sign = real_sign_of_rat(&value);
        let ghost prior = sturm_variations_state(chain@.take(i as int),real_value(*x));
        proof {
            let extended = chain@.take(i as int + 1);
            assert(extended.drop_last() =~= chain@.take(i as int));
            assert(extended.last() == *p);
            assert(sign == real_sign(nra_eval_poly_spec(p.coeffs@,real_value(*x))));
            assert(sturm_variations_state(extended,real_value(*x))
                == if sign == Sign3::Zero { prior }
                else { (prior.0 + (if prior.1 != Sign3::Zero && prior.1 != sign { 1nat } else { 0nat }),sign) });
        }
        if !matches!(sign, Sign3::Zero) {
            if !matches!(prev, Sign3::Zero) {
                let differs = match prev {
                    Sign3::Neg => matches!(sign, Sign3::Pos),
                    Sign3::Pos => matches!(sign, Sign3::Neg),
                    Sign3::Zero => false,
                };
                if differs { count += 1; }
            }
            prev = sign;
        }
        i += 1;
    }
    Some(count)
}

fn sturm_count_nonroot(chain: &[UniPolyRat], lo: &ExactRat, hi: &ExactRat) -> (n: Option<usize>)
    ensures
        n.is_some() == (lo.wf() && hi.wf() && sturm_chain_wf(chain@)),
        n.is_some() ==> n.unwrap() == if sturm_variations_state(chain@,real_value(*lo)).0 >= sturm_variations_state(chain@,real_value(*hi)).0 {
            sturm_variations_state(chain@,real_value(*lo)).0 - sturm_variations_state(chain@,real_value(*hi)).0
        } else { 0 },
{
    let va = checked_sturm_variations(chain,lo)?;
    let vb = checked_sturm_variations(chain,hi)?;
    Some(va.saturating_sub(vb))
}

proof fn lemma_drop_zero_coefficient(s: Seq<ExactRat>, z: real)
    requires s.len() > 0, real_value(s.last()) == 0real,
    ensures nra_eval_poly_spec(s,z) == nra_eval_poly_spec(s.drop_last(),z),
    decreases s.len(),
{
    if s.len() > 1 {
        let t = s.drop_first();
        assert(t.last() == s.last());
        lemma_drop_zero_coefficient(t,z);
        assert(s.drop_last().drop_first() =~= t.drop_last());
        assert(s.drop_last()[0] == s[0]);
    } else {
        assert(s[0] == s.last());
        assert(s.drop_first().len() == 0);
        assert(nra_eval_poly_spec(s.drop_first(),z) == 0real);
        assert(nra_eval_poly_spec(s.drop_last(),z) == 0real);
    }
}

#[verifier::spinoff_prover]
fn checked_trim_coefficients(coeffs: &mut Vec<ExactRat>)
    ensures
        final(coeffs)@ == old(coeffs)@.take(final(coeffs)@.len() as int),
        final(coeffs)@.len() <= old(coeffs)@.len(),
        forall|i: int| final(coeffs)@.len() <= i < old(coeffs)@.len() ==>
            (#[trigger] old(coeffs)@[i]).wf() && real_value(old(coeffs)@[i]) == 0real,
        final(coeffs)@.len() > 0 ==>
            !final(coeffs)@.last().wf() || real_value(final(coeffs)@.last()) != 0real,
        forall|z: real| #[trigger] nra_eval_poly_spec(final(coeffs)@,z) == nra_eval_poly_spec(old(coeffs)@,z),
{
    let ghost src = coeffs@;
    assert(src.take(src.len() as int) =~= src);
    while coeffs.len() > 0
        invariant
            src == old(coeffs)@,
            coeffs@ == src.take(coeffs@.len() as int),
            coeffs@.len() <= src.len(),
            forall|i: int| coeffs@.len() <= i < src.len() ==>
                (#[trigger] src[i]).wf() && real_value(src[i]) == 0real,
            forall|z: real| #[trigger] nra_eval_poly_spec(coeffs@,z) == nra_eval_poly_spec(src,z),
        decreases coeffs@.len(),
    {
        let tail = &coeffs[coeffs.len()-1];
        assert(*tail == coeffs@.last());
        if !exact_rat_is_wf(tail) { return; }
        proof { lemma_affine_rat_zero(*tail); }
        if !tail.is_zero() { return; }
        let ghost prior = coeffs@;
        assert(real_value(prior.last()) == 0real);
        let _ = coeffs.pop();
        assert(coeffs@ =~= src.take(coeffs@.len() as int));
        assert forall|z: real| #[trigger] nra_eval_poly_spec(coeffs@,z) == nra_eval_poly_spec(src,z) by {
            lemma_drop_zero_coefficient(prior,z);
            assert(nra_eval_poly_spec(prior,z) == nra_eval_poly_spec(src,z));
        }
    }
}

fn copy_coefficients(coeffs: &[ExactRat]) -> (out: Vec<ExactRat>)
    ensures out@ == coeffs@,
{
    let mut out = Vec::with_capacity(coeffs.len());
    let mut i = 0;
    while i < coeffs.len()
        invariant i <= coeffs@.len(), out@ == coeffs@.take(i as int),
        decreases coeffs@.len() - i,
    {
        out.push(coeffs[i].clone_rat());
        i += 1;
        assert(out@ =~= coeffs@.take(i as int));
    }
    out
}

spec fn trimmed_wf(coeffs: Seq<ExactRat>) -> bool {
    root_values_wf(coeffs) && (coeffs.len() > 0 ==> real_value(coeffs.last()) != 0real)
}

#[verifier::spinoff_prover]
fn checked_trim_poly(poly: &UniPolyRat) -> (out: UniPolyRat)
    ensures
        out.coeffs@ == poly.coeffs@.take(out.coeffs@.len() as int),
        out.coeffs@.len() <= poly.coeffs@.len(),
        root_values_wf(poly.coeffs@) ==> trimmed_wf(out.coeffs@),
        forall|i: int| out.coeffs@.len() <= i < poly.coeffs@.len() ==>
            #[trigger] real_value(poly.coeffs@[i]) == 0real,
        forall|z: real| #[trigger] nra_eval_poly_spec(out.coeffs@,z) == nra_eval_poly_spec(poly.coeffs@,z),
{
    let mut coeffs = copy_coefficients(poly.coeffs.as_slice());
    checked_trim_coefficients(&mut coeffs);
    UniPolyRat { coeffs }
}

proof fn lemma_real_product(a: ExactRat, b: ExactRat, c: ExactRat)
    requires a.wf(), b.wf(), c.wf(),
        rat_eq(c.view_rat(),rat_mul(a.view_rat(),b.view_rat())),
    ensures real_value(c) == real_value(a)*real_value(b),
{
    let p = a.view_rat();
    let q = b.view_rat();
    let x = p.0 as real;
    let u = p.1 as real;
    let y = q.0 as real;
    let v = q.1 as real;
    lemma_cast_product(p.0,q.0);
    lemma_cast_product(p.1,q.1);
    assert(rat_mul(p,q).1 > 0) by (nonlinear_arith) requires p.1 > 0, q.1 > 0;
    lemma_affine_rat_eq(c.view_rat(),rat_mul(p,q));
    assert((x*y)/(u*v) == x/u*(y/v)) by (nonlinear_arith)
        requires u > 0real, v > 0real;
}

#[verifier::spinoff_prover]
fn checked_derivative(poly: &UniPolyRat) -> (out: UniPolyRat)
    requires root_values_wf(poly.coeffs@),
    ensures
        trimmed_wf(out.coeffs@),
        out.coeffs@.len() <= poly.coeffs@.len(),
        trimmed_wf(poly.coeffs@) && poly.coeffs@.len() > 0 ==>
            out.coeffs@.len() + 1 == poly.coeffs@.len(),
        forall|i: int| 0 <= i < out.coeffs@.len() ==>
            #[trigger] real_value(out.coeffs@[i]) == ((i+1) as real)*real_value(poly.coeffs@[i+1]),
        forall|i: int| out.coeffs@.len() + 1 <= i < poly.coeffs@.len() ==>
            #[trigger] real_value(poly.coeffs@[i]) == 0real,
{
    let trimmed = checked_trim_poly(poly);
    proof {
        if trimmed_wf(poly.coeffs@) && trimmed.coeffs@.len() < poly.coeffs@.len() {
            let k = poly.coeffs@.len() as int - 1;
            assert(poly.coeffs@[k] == poly.coeffs@.last());
            assert(real_value(poly.coeffs@[k]) == 0real);
            assert(false);
        }
    }
    if trimmed.coeffs.len() <= 1 { return UniPolyRat { coeffs: Vec::new() }; }
    let mut coeffs = Vec::with_capacity(trimmed.coeffs.len()-1);
    let mut i = 1;
    while i < trimmed.coeffs.len()
        invariant
            root_values_wf(coeffs@), root_values_wf(trimmed.coeffs@),
            1 <= i <= trimmed.coeffs@.len(), coeffs@.len() == i - 1,
            forall|k: int| 0 <= k < coeffs@.len() ==>
                #[trigger] real_value(coeffs@[k]) == ((k+1) as real)*real_value(trimmed.coeffs@[k+1]),
        decreases trimmed.coeffs@.len() - i,
    {
        let k = ExactRat::from_i128(i as i128);
        let c = &trimmed.coeffs[i];
        let val = c.mul(&k);
        proof {
            assert(real_value(k) == (i as int) as real) by (nonlinear_arith)
                requires k.view_rat() == (i as int,1int);
            lemma_real_product(*c,k,val);
            assert(*c == trimmed.coeffs@[i as int]);
            assert(real_value(val) == ((i as int) as real)*real_value(*c)) by (nonlinear_arith)
                requires real_value(k) == ((i as int) as real), real_value(val) == real_value(*c)*real_value(k);
        }
        let ghost prior = coeffs@;
        coeffs.push(val);
        assert forall|j: int| 0 <= j < coeffs@.len() implies
            #[trigger] real_value(coeffs@[j]) == ((j+1) as real)*real_value(trimmed.coeffs@[j+1]) by {
            if j < prior.len() {
                assert(coeffs@[j] == prior[j]);
                assert(real_value(prior[j]) == ((j+1) as real)*real_value(trimmed.coeffs@[j+1]));
            } else {
                assert(j+1 == i);
                assert(coeffs@[j] == val);
                assert(*c == trimmed.coeffs@[j+1]);
                assert(real_value(val) == ((i as int) as real)*real_value(trimmed.coeffs@[i as int]));
            }
        }
        i += 1;
    }
    proof {
        let last = trimmed.coeffs@.len() as int - 1;
        assert(coeffs@.last() == coeffs@[last-1]);
        assert(trimmed.coeffs@.last() == trimmed.coeffs@[last]);
        assert(real_value(coeffs@.last()) != 0real) by (nonlinear_arith)
            requires last >= 1, real_value(trimmed.coeffs@.last()) != 0real,
                real_value(coeffs@.last()) == (last as real)*real_value(trimmed.coeffs@.last());
        assert forall|i: int| 0 <= i < coeffs@.len() implies
            #[trigger] real_value(coeffs@[i]) == ((i+1) as real)*real_value(poly.coeffs@[i+1]) by {
            assert(trimmed.coeffs@[i+1] == poly.coeffs@[i+1]);
        }
    }
    UniPolyRat { coeffs }
}

proof fn lemma_coefficients_scale(a: Seq<ExactRat>, b: Seq<ExactRat>, factor: real, z: real)
    requires a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] real_value(a[i]) == factor * real_value(b[i]),
    ensures nra_eval_poly_spec(a,z) == factor * nra_eval_poly_spec(b,z),
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.drop_first().len() implies
            #[trigger] real_value(a.drop_first()[i]) == factor * real_value(b.drop_first()[i]) by {
            assert(a.drop_first()[i] == a[i+1]);
            assert(b.drop_first()[i] == b[i+1]);
        }
        lemma_coefficients_scale(a.drop_first(),b.drop_first(),factor,z);
        assert(real_value(a[0]) == factor * real_value(b[0]));
        let a_tail = nra_eval_poly_spec(a.drop_first(),z);
        let b_tail = nra_eval_poly_spec(b.drop_first(),z);
        let ah = real_value(a[0]);
        let bh = real_value(b[0]);
        assert(nra_eval_poly_spec(a,z) == ah + z*a_tail);
        assert(nra_eval_poly_spec(b,z) == bh + z*b_tail);
        assert(ah+z*a_tail == factor*(bh+z*b_tail)) by (nonlinear_arith)
            requires ah == factor*bh, a_tail == factor*b_tail;
    }
}

fn positive_absolute(q: &ExactRat) -> (r: ExactRat)
    requires q.wf(),
    ensures r.wf(), real_value(r) == if real_value(*q) < 0real { -real_value(*q) } else { real_value(*q) },
{
    proof {
        lemma_affine_rat_eq(rat_zero(),q.view_rat());
        assert(lra_rat_value(rat_zero()) == 0real) by (nonlinear_arith);
    }
    if q.is_positive() || q.is_zero() {
        q.clone_rat()
    } else {
        let n = q.neg();
        proof {
            lemma_affine_rat_eq(n.view_rat(),rat_neg(q.view_rat()));
            assert(lra_rat_value(rat_neg(q.view_rat())) == -real_value(*q)) by (nonlinear_arith)
                requires q.wf();
        }
        n
    }
}

fn normalize_scale_factor(trimmed: &UniPolyRat) -> (scale: ExactRat)
    requires trimmed_wf(trimmed.coeffs@), trimmed.coeffs@.len() > 0,
    ensures scale.wf(), 0real < real_value(scale),
{
    let mut max_abs = ExactRat::zero();
    let mut i = 0;
    proof { lemma_affine_rat_zero(max_abs); }
    while i < trimmed.coeffs.len()
        invariant
            i <= trimmed.coeffs@.len(),
            trimmed_wf(trimmed.coeffs@), trimmed.coeffs@.len() > 0,
            max_abs.wf(), real_value(max_abs) >= 0real,
            i == trimmed.coeffs@.len() ==> 0real < real_value(max_abs),
        decreases trimmed.coeffs@.len() - i,
    {
        let c = &trimmed.coeffs[i];
        let abs = positive_absolute(c);
        proof {
            lemma_affine_rat_eq(max_abs.view_rat(),abs.view_rat());
            if i+1 == trimmed.coeffs@.len() {
                assert(*c == trimmed.coeffs@.last());
                assert(real_value(*c) != 0real);
            }
        }
        if max_abs.lt_rat(&abs) {
            max_abs = abs;
        }
        i += 1;
    }
    max_abs
}

/// The scale is positive and can be kept in the proof without retaining
/// an extra rational value in each Sturm chain entry.
#[verifier::spinoff_prover]
fn checked_normalize(poly: &UniPolyRat) -> (out: (UniPolyRat, Ghost<real>))
    requires root_values_wf(poly.coeffs@),
    ensures
        trimmed_wf(out.0.coeffs@),
        0real < out.1@,
        forall|i: int| 0 <= i < out.0.coeffs@.len() ==> #[trigger] real_value(out.0.coeffs@[i])
            * out.1@ == real_value(poly.coeffs@[i]),
        out.0.coeffs@.len() <= poly.coeffs@.len(),
        trimmed_wf(poly.coeffs@) ==> out.0.coeffs@.len() == poly.coeffs@.len(),
        poly.coeffs@.len() > 0 && real_value(poly.coeffs@.last()) == 0real ==>
            out.0.coeffs@.len() < poly.coeffs@.len(),
        forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
            out.1@ * nra_eval_poly_spec(out.0.coeffs@,z),
{
    let trimmed = checked_trim_poly(poly);
    proof {
        if trimmed_wf(poly.coeffs@) && trimmed.coeffs@.len() < poly.coeffs@.len() {
            let k = poly.coeffs@.len() as int - 1;
            assert(poly.coeffs@[k] == poly.coeffs@.last());
            assert(real_value(poly.coeffs@[k]) == 0real);
            assert(false);
        }
    }
    if trimmed.coeffs.len() == 0 {
        return (trimmed,Ghost(1real));
    }
    let factor = normalize_scale_factor(&trimmed);
    let ghost f = real_value(factor);
    let one = ExactRat::one();
    proof {
        lemma_affine_rat_eq(factor.view_rat(),one.view_rat());
        assert(real_value(one) == 1real) by (nonlinear_arith)
            requires one.view_rat() == (1int,1int);
    }
    if factor.eq_rat(&one) { return (trimmed,Ghost(1real)); }
    let out = checked_div_poly_by_scalar(&trimmed,&factor);
    proof {
        assert forall|k: int| 0 <= k < out.coeffs@.len() implies
            #[trigger] real_value(out.coeffs@[k]) * f == real_value(poly.coeffs@[k]) by {
            assert(trimmed.coeffs@[k] == poly.coeffs@[k]);
        }
        assert forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
            f * nra_eval_poly_spec(out.coeffs@,z) by {
                assert(nra_eval_poly_spec(trimmed.coeffs@,z) == nra_eval_poly_spec(poly.coeffs@,z));
            }
    }
    (out,Ghost(f))
}

#[verifier::spinoff_prover]
fn checked_div_poly_by_scalar(poly: &UniPolyRat, factor: &ExactRat) -> (out: UniPolyRat)
    requires trimmed_wf(poly.coeffs@), factor.wf(), real_value(*factor) != 0real,
    ensures
        trimmed_wf(out.coeffs@), out.coeffs@.len() == poly.coeffs@.len(),
        forall|i: int| 0 <= i < out.coeffs@.len() ==> #[trigger] real_value(out.coeffs@[i])
            * real_value(*factor) == real_value(poly.coeffs@[i]),
        forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
            real_value(*factor) * nra_eval_poly_spec(out.coeffs@,z),
{
    let ghost f = real_value(*factor);
    if poly.coeffs.len() == 0 { return UniPolyRat { coeffs: Vec::new() }; }
    let mut out = Vec::with_capacity(poly.coeffs.len());
    let mut i = 0;
    while i < poly.coeffs.len()
        invariant
            factor.wf(), f == real_value(*factor), f != 0real,
            0 <= i <= poly.coeffs@.len(), out@.len() == i,
            trimmed_wf(poly.coeffs@), poly.coeffs@.len() > 0, root_values_wf(out@),
            forall|j: int| 0 <= j < i ==> real_value(poly.coeffs@[j]) == f * #[trigger] real_value(out@[j]),
        decreases poly.coeffs@.len() - i,
    {
        let c = &poly.coeffs[i];
        proof { lemma_affine_rat_zero(*factor); }
        let q = c.div_checked(factor).unwrap();
        proof {
            let n = c.view_rat();
            assert(lra_rat_value(rat_neg(c.view_rat())) == -real_value(*c)) by (nonlinear_arith)
                requires c.wf();
            assert(q.view_rat().0*factor.view_rat().0*n.1 == -rat_neg(n).0*factor.view_rat().1*q.view_rat().1);
            lemma_affine_rat_root(rat_neg(n),factor.view_rat(),q.view_rat());
            assert(f * real_value(q) == real_value(*c)) by (nonlinear_arith)
                requires f * real_value(q) + lra_rat_value(rat_neg(n)) == 0real,
                    lra_rat_value(rat_neg(n)) == -real_value(*c);

        }
        out.push(q);
        i += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < out@.len() implies
            #[trigger] real_value(out@[k]) * f == real_value(poly.coeffs@[k]) by {
            let o = real_value(out@[k]);
            let v = real_value(poly.coeffs@[k]);
            assert(o*f == v) by (nonlinear_arith) requires v == f*o;
        }
        assert(out@.last() == out@[i as int-1]);
        assert(poly.coeffs@.last() == poly.coeffs@[i as int-1]);
        assert(real_value(poly.coeffs@.last()) == f * real_value(out@.last()));
        assert forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
            f * nra_eval_poly_spec(out@,z) by {
                lemma_coefficients_scale(poly.coeffs@,out@,f,z);
            }
    }
    UniPolyRat { coeffs: out }
}

#[verifier::spinoff_prover]
fn checked_monic(poly: &UniPolyRat) -> (out: UniPolyRat)
    requires root_values_wf(poly.coeffs@),
    ensures
        trimmed_wf(out.coeffs@), out.coeffs@.len() <= poly.coeffs@.len(),
        out.coeffs@.len() > 0 ==> real_value(out.coeffs@.last()) == 1real,
        forall|z: real| #[trigger] nra_eval_poly_spec(out.coeffs@,z) == 0real
            <==> nra_eval_poly_spec(poly.coeffs@,z) == 0real,
{
    let p = checked_trim_poly(poly);
    if p.coeffs.len() == 0 { return p; }
    let lc = &p.coeffs[p.coeffs.len()-1];
    let one = ExactRat::one();
    assert(*lc == p.coeffs@.last());
    proof {
        lemma_affine_rat_eq(lc.view_rat(),one.view_rat());
        assert(real_value(one) == 1real) by (nonlinear_arith)
            requires one.view_rat() == (1int,1int);
    }
    if lc.eq_rat(&one) { return p; }
    let out = checked_div_poly_by_scalar(&p,lc);
    proof {
        let n = out.coeffs@.len() as int - 1;
        let f = real_value(*lc);
        assert(out.coeffs@.last() == out.coeffs@[n]);
        assert(p.coeffs@[n] == *lc);
        let x = real_value(out.coeffs@.last());
        assert(x*f == f);
        assert(x == 1real) by (nonlinear_arith) requires x*f == f, f != 0real;
        assert forall|z: real| #[trigger] nra_eval_poly_spec(out.coeffs@,z) == 0real
            <==> nra_eval_poly_spec(poly.coeffs@,z) == 0real by {
                let x = nra_eval_poly_spec(out.coeffs@,z);
                let y = nra_eval_poly_spec(poly.coeffs@,z);
                assert(nra_eval_poly_spec(p.coeffs@,z) == y);
                assert(y == f*x);
                assert((x == 0real) == (y == 0real)) by (nonlinear_arith) requires y == f*x, f != 0real;
            }
    }
    out
}

proof fn lemma_real_subtraction(a: ExactRat, b: ExactRat, c: ExactRat)
    requires a.wf(), b.wf(), c.wf(),
        rat_eq(c.view_rat(),rat_sub(a.view_rat(),b.view_rat())),
    ensures real_value(c) == real_value(a)-real_value(b),
{
    let p = a.view_rat();
    let q = b.view_rat();
    let x = p.0 as real;
    let u = p.1 as real;
    let y = q.0 as real;
    let v = q.1 as real;
    lemma_cast_product(p.0,q.1);
    lemma_cast_product(q.0,p.1);
    lemma_cast_product(p.1,q.1);
    assert(rat_sub(p,q).1 > 0) by (nonlinear_arith) requires p.1 > 0, q.1 > 0;
    lemma_affine_rat_eq(c.view_rat(),rat_sub(p,q));
    assert((x*v-y*u)/(u*v) == x/u-y/v) by (nonlinear_arith)
        requires u > 0real, v > 0real;
}

proof fn lemma_real_distributive(c: real, a: real, b: real)
    ensures c*(a+b) == c*a+c*b, c*(a-b) == c*a-c*b,
{
    assert(c*(a+b) == c*a+c*b) by (nonlinear_arith);
    assert(c*(a-b) == c*a-c*b) by (nonlinear_arith);
}

proof fn lemma_real_exchange(a: real, z: real, t: real)
    ensures a*(z*t) == z*(a*t),
{
    assert(a*(z*t) == z*(a*t)) by (nonlinear_arith);
}

proof fn lemma_real_exchange_add(a: real, b: real, c: real, d: real)
    ensures (a-b)+(c-d) == (a+c)-(b+d),
{
    assert((a-b)+(c-d) == (a+c)-(b+d)) by (nonlinear_arith);
}

proof fn lemma_linear_horner(a: real, b: real, z: real, l: real, r: real, lt: real, rt: real)
    ensures (a*l-b*r)+z*(a*lt-b*rt) == a*(l+z*lt)-b*(r+z*rt),
{
    lemma_real_distributive(a,l,z*lt);
    lemma_real_distributive(b,r,z*rt);
    lemma_real_distributive(z,a*lt,b*rt);
    lemma_real_exchange(a,z,lt);
    lemma_real_exchange(b,z,rt);
    lemma_real_exchange_add(a*l,b*r,z*(a*lt),z*(b*rt));
}

#[verifier::spinoff_prover]
proof fn lemma_eval_linear_combination(out: Seq<ExactRat>, p: Seq<ExactRat>, q: Seq<ExactRat>,
    a: real, b: real, z: real)
    requires out.len() == p.len(), out.len() == q.len(),
        forall|i: int| 0 <= i < out.len() ==> #[trigger] real_value(out[i]) ==
            a*real_value(p[i])-b*real_value(q[i]),
    ensures nra_eval_poly_spec(out,z) == a*nra_eval_poly_spec(p,z)-b*nra_eval_poly_spec(q,z),
    decreases out.len(),
{
    if out.len() > 0 {
        assert forall|i: int| 0 <= i < out.drop_first().len() implies
            #[trigger] real_value(out.drop_first()[i]) ==
            a*real_value(p.drop_first()[i])-b*real_value(q.drop_first()[i]) by {
            assert(out.drop_first()[i] == out[i+1]);
            assert(p.drop_first()[i] == p[i+1]);
            assert(q.drop_first()[i] == q[i+1]);
        }
        lemma_eval_linear_combination(out.drop_first(),p.drop_first(),q.drop_first(),a,b,z);
        let o = real_value(out[0]);
        let l = real_value(p[0]);
        let r = real_value(q[0]);
        let ot = nra_eval_poly_spec(out.drop_first(),z);
        let lt = nra_eval_poly_spec(p.drop_first(),z);
        let rt = nra_eval_poly_spec(q.drop_first(),z);
        assert(o == a*l-b*r);
        assert(nra_eval_poly_spec(out,z) == o+z*ot);
        assert(nra_eval_poly_spec(p,z) == l+z*lt);
        assert(nra_eval_poly_spec(q,z) == r+z*rt);
        lemma_linear_horner(a,b,z,l,r,lt,rt);
        assert(o+z*ot == a*(l+z*lt)-b*(r+z*rt));
    }
}

spec fn shifted_coeffs(q: Seq<ExactRat>, zero: ExactRat, n: nat) -> Seq<ExactRat> {
    Seq::new(q.len()+n, |i: int| if i < n { zero } else { q[i-n] })
}

proof fn lemma_shifted_zero(q: Seq<ExactRat>, zero: ExactRat, n: nat, z: real)
    requires nra_eval_poly_spec(q,z) == 0real, real_value(zero) == 0real,
    ensures nra_eval_poly_spec(shifted_coeffs(q,zero,n),z) == 0real,
    decreases n,
{
    let shifted = shifted_coeffs(q,zero,n);
    if n == 0 {
        assert(shifted =~= q);
    } else {
        lemma_shifted_zero(q,zero,(n-1) as nat,z);
        assert(shifted[0] == zero);
        assert(shifted.drop_first() =~= shifted_coeffs(q,zero,(n-1) as nat));
        assert(nra_eval_poly_spec(shifted,z) == 0real);
    }
}

spec fn pseudo_terms_wf(p: Seq<ExactRat>, q: Seq<ExactRat>) -> bool {
    trimmed_wf(p) && trimmed_wf(q) && 2 <= q.len() <= p.len()
}

spec fn pseudo_coef(p: Seq<ExactRat>, q: Seq<ExactRat>, i: int) -> real {
    let n = p.len()-q.len();
    let left = real_value(q.last())*real_value(p[i]);
    if i < n { left }
    else { left - real_value(p.last())*real_value(q[i-n]) }
}

#[verifier::spinoff_prover]
fn pseudo_raw_coefficient(p: &UniPolyRat, q: &UniPolyRat, i: usize) -> (c: ExactRat)
    requires pseudo_terms_wf(p.coeffs@,q.coeffs@), i < p.coeffs@.len(),
    ensures c.wf(), real_value(c) == pseudo_coef(p.coeffs@,q.coeffs@,i as int),
{
    let a = &q.coeffs[q.coeffs.len()-1];
    let b = &p.coeffs[p.coeffs.len()-1];
    assert(*a == q.coeffs@.last() && *b == p.coeffs@.last());
    let delta = p.coeffs.len()-q.coeffs.len();
    let x = &p.coeffs[i];
    let left = a.mul(x);
    proof { lemma_real_product(*a,*x,left); }
    if i < delta { return left; }
    let y = &q.coeffs[i-delta];
    let right = b.mul(y);
    let combined = left.sub(&right);
    proof { lemma_real_product(*b,*y,right); lemma_real_subtraction(left,right,combined); }
    combined
}

#[verifier::spinoff_prover]
fn checked_pseudo_raw(p: &UniPolyRat, q: &UniPolyRat) -> (raw: UniPolyRat)
    requires pseudo_terms_wf(p.coeffs@,q.coeffs@),
    ensures
        root_values_wf(raw.coeffs@),
        raw.coeffs@.len() == p.coeffs@.len(),
        real_value(raw.coeffs@.last()) == 0real,
        forall|i: int| 0 <= i < raw.coeffs@.len() ==> #[trigger] real_value(raw.coeffs@[i])
            == pseudo_coef(p.coeffs@,q.coeffs@,i),
{
    let mut coeffs = Vec::with_capacity(p.coeffs.len());
    let mut i = 0;
    while i < p.coeffs.len()
        invariant
            i <= p.coeffs@.len(), coeffs@.len() == i,
            pseudo_terms_wf(p.coeffs@,q.coeffs@), root_values_wf(coeffs@),
            forall|j: int| 0 <= j < i ==> #[trigger] real_value(coeffs@[j]) ==
                pseudo_coef(p.coeffs@,q.coeffs@,j),
        decreases p.coeffs@.len() - i,
    {
        let c = pseudo_raw_coefficient(p,q,i);
        coeffs.push(c);
        i += 1;
    }
    proof {
        let k = p.coeffs@.len() as int - 1;
        assert(coeffs@.last() == coeffs@[k]);
        assert(p.coeffs@[k] == p.coeffs@.last());
        assert(q.coeffs@[k-(p.coeffs@.len()-q.coeffs@.len())] == q.coeffs@.last());
        let a = real_value(q.coeffs@.last());
        let b = real_value(p.coeffs@.last());
        assert(real_value(coeffs@.last()) == a*b-b*a);
        assert(a*b-b*a == 0real) by (nonlinear_arith);
    }
    UniPolyRat { coeffs }
}

#[verifier::spinoff_prover]
proof fn lemma_pseudo_step_at_root(raw: Seq<ExactRat>, p: Seq<ExactRat>, q: Seq<ExactRat>,
    zero: ExactRat, z: real)
    requires
        raw.len() == p.len(), 2 <= q.len() <= p.len(), real_value(zero) == 0real,
        nra_eval_poly_spec(q,z) == 0real,
        forall|i: int| 0 <= i < raw.len() ==> #[trigger] real_value(raw[i]) == pseudo_coef(p,q,i),
    ensures nra_eval_poly_spec(raw,z) == real_value(q.last())*nra_eval_poly_spec(p,z),
{
    let delta = (p.len()-q.len()) as nat;
    let padded = shifted_coeffs(q,zero,delta);
    let a = real_value(q.last());
    let b = real_value(p.last());
    assert forall|i: int| 0 <= i < raw.len() implies #[trigger] real_value(raw[i]) ==
        a*real_value(p[i])-b*real_value(padded[i]) by {
            assert(real_value(raw[i]) == pseudo_coef(p,q,i));
            if i < delta {
                assert(padded[i] == zero);
                assert(b*real_value(zero) == 0real) by (nonlinear_arith) requires real_value(zero) == 0real;
            } else {
                assert(padded[i] == q[i-delta]);
            }
        }
    lemma_shifted_zero(q,zero,delta,z);
    lemma_eval_linear_combination(raw,p,padded,a,b,z);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(3)]
fn checked_pseudo_step(p: &UniPolyRat, q: &UniPolyRat) -> (out: (UniPolyRat, Ghost<real>))
    requires trimmed_wf(p.coeffs@), trimmed_wf(q.coeffs@), 2 <= q.coeffs@.len() <= p.coeffs@.len(),
    ensures
        trimmed_wf(out.0.coeffs@), out.0.coeffs@.len() < p.coeffs@.len(),
        0real < out.1@,
        forall|z: real| #[trigger] nra_eval_poly_spec(q.coeffs@,z) == 0real ==>
            nra_eval_poly_spec(out.0.coeffs@,z) * out.1@ ==
                real_value(q.coeffs@.last()) * nra_eval_poly_spec(p.coeffs@,z),
{
    let raw = checked_pseudo_raw(p,q);
    let (normalized,factor) = checked_normalize(&raw);
    proof {
        let zero = ExactRat::Small { num: 0, den: 1 };
        let a = real_value(q.coeffs@.last());
        lemma_affine_rat_zero(zero);
        assert forall|z: real| (#[trigger] nra_eval_poly_spec(q.coeffs@,z)) == 0real implies
            nra_eval_poly_spec(normalized.coeffs@,z) * factor@ ==
            a*nra_eval_poly_spec(p.coeffs@,z) by {
                lemma_pseudo_step_at_root(raw.coeffs@,p.coeffs@,q.coeffs@,zero,z);
                let result = nra_eval_poly_spec(normalized.coeffs@,z);
                let pre = nra_eval_poly_spec(p.coeffs@,z);
                assert(factor@*result == a*pre);
                assert(result*factor@ == a*pre) by (nonlinear_arith)
                    requires factor@*result == a*pre;
            }
    }
    (normalized,factor)
}

proof fn lemma_sign_real_product(a: real, b: real)
    ensures real_sign(a*b) == mul_sign_spec(real_sign(a),real_sign(b)),
{
    if a < 0real {
        assert((a*b < 0real) == (b > 0real) && (a*b == 0real) == (b == 0real)) by (nonlinear_arith)
            requires a < 0real;
    } else if a > 0real {
        assert((a*b < 0real) == (b < 0real) && (a*b == 0real) == (b == 0real)) by (nonlinear_arith)
            requires a > 0real;
    } else {
        assert(a*b == 0real) by (nonlinear_arith) requires a == 0real;
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(3)]
fn checked_signed_pseudo_rem(p: &UniPolyRat, q: &UniPolyRat) -> (result: (UniPolyRat,usize))
    requires root_values_wf(p.coeffs@), trimmed_wf(q.coeffs@), 2 <= q.coeffs@.len(),
    ensures
        trimmed_wf(result.0.coeffs@), result.0.coeffs@.len() < q.coeffs@.len(),
        result.1 <= p.coeffs@.len(),
        forall|z: real| #[trigger] nra_eval_poly_spec(q.coeffs@,z) == 0real ==>
            real_sign(nra_eval_poly_spec(result.0.coeffs@,z)) == mul_sign_spec(
                pow_sign_spec(real_sign(real_value(q.coeffs@.last())),result.1 as nat),
                real_sign(nra_eval_poly_spec(p.coeffs@,z)),
            ),
{
    let mut rem = checked_trim_poly(p);
    let _original_len = p.coeffs.len();
    let mut count = 0usize;
    assert forall|z: real| #[trigger] nra_eval_poly_spec(q.coeffs@,z) == 0real implies
        real_sign(nra_eval_poly_spec(rem.coeffs@,z)) == mul_sign_spec(
            pow_sign_spec(real_sign(real_value(q.coeffs@.last())),0),
            real_sign(nra_eval_poly_spec(p.coeffs@,z)),
        ) by {
            assert(nra_eval_poly_spec(rem.coeffs@,z) == nra_eval_poly_spec(p.coeffs@,z));
        }
    while rem.coeffs.len() >= q.coeffs.len()
        invariant
            trimmed_wf(rem.coeffs@), trimmed_wf(q.coeffs@), 2 <= q.coeffs@.len(),
            count + rem.coeffs@.len() <= p.coeffs@.len(),
            _original_len == p.coeffs@.len(),
            forall|z: real| #[trigger] nra_eval_poly_spec(q.coeffs@,z) == 0real ==>
                real_sign(nra_eval_poly_spec(rem.coeffs@,z)) == mul_sign_spec(
                    pow_sign_spec(real_sign(real_value(q.coeffs@.last())),count as nat),
                    real_sign(nra_eval_poly_spec(p.coeffs@,z)),
                ),
        decreases rem.coeffs@.len(),
    {
        let ghost prior = rem.coeffs@;
        assert(count < _original_len);
        let (next,_factor) = checked_pseudo_step(&rem,q);
        rem = next;
        count += 1;
        assert forall|z: real| #[trigger] nra_eval_poly_spec(q.coeffs@,z) == 0real implies
            real_sign(nra_eval_poly_spec(rem.coeffs@,z)) == mul_sign_spec(
                pow_sign_spec(real_sign(real_value(q.coeffs@.last())),count as nat),
                real_sign(nra_eval_poly_spec(p.coeffs@,z)),
            ) by {
                let old = nra_eval_poly_spec(prior,z);
                let r = nra_eval_poly_spec(rem.coeffs@,z);
                let lc = real_value(q.coeffs@.last());
                lemma_sign_real_product(r,_factor@);
                lemma_sign_real_product(lc,old);
                assert(r * _factor@ == lc * old);
                assert(real_sign(r) == mul_sign_spec(real_sign(lc),real_sign(old)));
                lemma_mul_sign_assoc(real_sign(lc),pow_sign_spec(real_sign(lc),(count-1) as nat),
                    real_sign(nra_eval_poly_spec(p.coeffs@,z)));
            }
    }
    (rem,count)
}

#[verifier::spinoff_prover]
fn checked_neg_poly(poly: &UniPolyRat) -> (out: UniPolyRat)
    requires trimmed_wf(poly.coeffs@),
    ensures
        trimmed_wf(out.coeffs@), out.coeffs@.len() == poly.coeffs@.len(),
        forall|z: real| #[trigger] nra_eval_poly_spec(out.coeffs@,z) == -nra_eval_poly_spec(poly.coeffs@,z),
{
    let mut coeffs = Vec::with_capacity(poly.coeffs.len());
    let mut i = 0;
    while i < poly.coeffs.len()
        invariant
            trimmed_wf(poly.coeffs@), root_values_wf(coeffs@),
            i <= poly.coeffs@.len(), coeffs@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] real_value(coeffs@[j]) == -real_value(poly.coeffs@[j]),
        decreases poly.coeffs@.len() - i,
    {
        let c = &poly.coeffs[i];
        let val = c.neg();
        proof {
            lemma_affine_rat_eq(val.view_rat(),rat_neg(c.view_rat()));
            assert(lra_rat_value(rat_neg(c.view_rat())) == -real_value(*c)) by (nonlinear_arith)
                requires c.wf();
        }
        coeffs.push(val);
        i += 1;
    }
    proof {
        if i > 0 {
            assert(coeffs@.last() == coeffs@[i as int-1]);
            assert(poly.coeffs@.last() == poly.coeffs@[i as int-1]);
            assert(real_value(coeffs@.last()) == -real_value(poly.coeffs@.last()));
        }
        assert forall|z: real| #[trigger] nra_eval_poly_spec(coeffs@,z) == -nra_eval_poly_spec(poly.coeffs@,z) by {
            lemma_coefficients_scale(coeffs@,poly.coeffs@,-1real,z);
        }
    }
    UniPolyRat { coeffs }
}

proof fn lemma_sign_real_neg(x: real)
    ensures real_sign(-x) == neg_sign_spec(real_sign(x)),
{
}

#[verifier::spinoff_prover]
fn checked_sturm_neg_remainder(p: &UniPolyRat, q: &UniPolyRat) -> (r: UniPolyRat)
    requires root_values_wf(p.coeffs@), trimmed_wf(q.coeffs@), 2 <= q.coeffs@.len(),
    ensures
        trimmed_wf(r.coeffs@), r.coeffs@.len() < q.coeffs@.len(),
        forall|z: real| #[trigger] nra_eval_poly_spec(q.coeffs@,z) == 0real ==>
            real_sign(nra_eval_poly_spec(r.coeffs@,z)) == neg_sign_spec(real_sign(nra_eval_poly_spec(p.coeffs@,z))),
{
    let (rem,k) = checked_signed_pseudo_rem(p,q);
    let lc = &q.coeffs[q.coeffs.len()-1];
    let sign = real_sign_of_rat(lc);
    assert(*lc == q.coeffs@.last());
    let even = !(matches!(sign, Sign3::Neg) && k % 2 == 1);
    let signed = if even { checked_neg_poly(&rem) } else { rem };
    let (normalized,_factor) = checked_normalize(&signed);
    assert forall|z: real| #[trigger] nra_eval_poly_spec(q.coeffs@,z) == 0real implies
        real_sign(nra_eval_poly_spec(normalized.coeffs@,z)) == neg_sign_spec(real_sign(nra_eval_poly_spec(p.coeffs@,z))) by {
            let r = nra_eval_poly_spec(normalized.coeffs@,z);
            let x = nra_eval_poly_spec(p.coeffs@,z);
            lemma_sign_real_product(_factor@,r);
            lemma_pow_sign_parity(sign,k as nat);
            assert(nra_eval_poly_spec(signed.coeffs@,z) == _factor@*r);
            if even { lemma_sign_real_neg(x); }
        }
    normalized
}

spec fn sturm_neighbor_sign(a: UniPolyRat, b: UniPolyRat, c: UniPolyRat, z: real) -> bool {
    nra_eval_poly_spec(b.coeffs@,z) == 0real ==>
        real_sign(nra_eval_poly_spec(c.coeffs@,z)) == neg_sign_spec(real_sign(nra_eval_poly_spec(a.coeffs@,z)))
}

spec fn sturm_prefix(chain: Seq<UniPolyRat>) -> bool {
    &&& forall|j: int| 0 <= j < chain.len() ==>
        #[trigger] trimmed_wf(chain[j].coeffs@) && chain[j].coeffs@.len() > 0
    &&& forall|j: int| 0 < j < chain.len() ==>
        #[trigger] chain[j].coeffs@.len() < chain[j-1].coeffs@.len()
    &&& forall|j: int,z: real| 0 < j && j+1 < chain.len() ==>
        #[trigger] sturm_neighbor_sign(chain[j-1],chain[j],chain[j+1],z)
}

spec fn sturm_terminal(chain: Seq<UniPolyRat>, z: real) -> bool {
    chain.len() >= 2 && nra_eval_poly_spec(chain.last().coeffs@,z) == 0real
        ==> nra_eval_poly_spec(chain[chain.len() as int-2].coeffs@,z) == 0real
}

#[verifier::spinoff_prover]
fn checked_sturm_chain(poly: &UniPolyRat) -> (result: (Vec<UniPolyRat>, Ghost<(real, real)>))
    requires root_values_wf(poly.coeffs@),
    ensures
        sturm_prefix(result.0@),
        forall|z: real| #[trigger] sturm_terminal(result.0@,z),
        result.0@.len() > 0 ==> result.1@.0 > 0real
            && (forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z)
                == result.1@.0 * nra_eval_poly_spec(result.0@[0].coeffs@,z)),
        result.0@.len() >= 2 ==> result.1@.1 > 0real
            && (forall|i: int| 0 <= i < result.0@[1].coeffs@.len() ==>
                #[trigger] real_value(result.0@[1].coeffs@[i]) * result.1@.1
                    == ((i+1) as real) * real_value(result.0@[0].coeffs@[i+1])),
        result.0@.len() >= 2 ==> result.0@[1].coeffs@.len()+1 == result.0@[0].coeffs@.len(),

{
    let (p0, _first_scale) = checked_normalize(poly);
    let mut chain = Vec::new();
    if p0.coeffs.len() == 0 { return (chain,Ghost((_first_scale@,1real))); }
    proof {
        assert forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z)
            == _first_scale@ * nra_eval_poly_spec(p0.coeffs@,z) by {
            assert(nra_eval_poly_spec(poly.coeffs@,z) == _first_scale@ * nra_eval_poly_spec(p0.coeffs@,z));
        }
    }
    if p0.coeffs.len() == 1 {
        chain.push(p0);
        return (chain,Ghost((_first_scale@,1real)));
    }
    let derivative = checked_derivative(&p0);
    let (p1, _slope_scale) = checked_normalize(&derivative);
    proof {
        assert(derivative.coeffs@.len()+1 == p0.coeffs@.len());
        assert(p1.coeffs@.len() == derivative.coeffs@.len());
        assert forall|k: int| 0 <= k < p1.coeffs@.len() implies
            #[trigger] real_value(p1.coeffs@[k]) * _slope_scale@
                == ((k+1) as real) * real_value(p0.coeffs@[k+1]) by {}
    }
    let ghost a = p0;
    let ghost b = p1;
    chain.push(p0);
    chain.push(p1);
    loop
        invariant
            chain@.len() >= 2,
            chain@[0] == a, chain@[1] == b,
            sturm_prefix(chain@),
            a.coeffs@.len() == b.coeffs@.len()+1,
            _first_scale@ > 0real, _slope_scale@ > 0real,
            forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z)
                == _first_scale@ * nra_eval_poly_spec(a.coeffs@,z),
            forall|k: int| 0 <= k < b.coeffs@.len() ==>
                #[trigger] real_value(b.coeffs@[k]) * _slope_scale@
                    == ((k+1) as real) * real_value(a.coeffs@[k+1]),
        decreases chain@.last().coeffs@.len(),
    {
        let k = chain.len()-1;
        let x = &chain[k-1];
        let y = &chain[k];
        assert(trimmed_wf(x.coeffs@) && trimmed_wf(y.coeffs@));
        if y.coeffs.len() <= 1 {
            assert forall|z: real| #[trigger] sturm_terminal(chain@,z) by {
                assert(chain@.last() == *y);
                assert(y.coeffs@.len() == 1);
                assert(y.coeffs@[0] == y.coeffs@.last());
                assert(nra_eval_poly_spec(y.coeffs@.drop_first(),z) == 0real);
                assert(nra_eval_poly_spec(y.coeffs@,z) != 0real);
            }
            return (chain,Ghost((_first_scale@,_slope_scale@)));
        }
        let next = checked_sturm_neg_remainder(x,y);
        if next.coeffs.len() == 0 {
            assert forall|z: real| #[trigger] sturm_terminal(chain@,z) by {
                if nra_eval_poly_spec(y.coeffs@,z) == 0real {
                    assert(nra_eval_poly_spec(next.coeffs@,z) == 0real);
                    assert(neg_sign_spec(real_sign(nra_eval_poly_spec(x.coeffs@,z))) == Sign3::Zero);
                }
            }
            return (chain,Ghost((_first_scale@,_slope_scale@)));
        }
        let ghost prior = chain@;
        chain.push(next);
        assert forall|j: int,z: real| 0 < j && j+1 < chain@.len() implies
            #[trigger] sturm_neighbor_sign(chain@[j-1],chain@[j],chain@[j+1],z) by {
                if j+1 < prior.len() {
                    assert(chain@[j-1] == prior[j-1] && chain@[j] == prior[j] && chain@[j+1] == prior[j+1]);
                } else {
                    assert(chain@[j-1] == prior[k-1] && chain@[j] == prior[k as int] && chain@[j+1] == next);
                }
            }
    }
}

proof fn lemma_real_sum(a: ExactRat, b: ExactRat, c: ExactRat)
    requires a.wf(), b.wf(), c.wf(),
        rat_eq(c.view_rat(),rat_add(a.view_rat(),b.view_rat())),
    ensures real_value(c) == real_value(a)+real_value(b),
{
    let p = a.view_rat();
    let q = b.view_rat();
    let x = p.0 as real;
    let u = p.1 as real;
    let y = q.0 as real;
    let v = q.1 as real;
    lemma_cast_product(p.0,q.1);
    lemma_cast_product(q.0,p.1);
    lemma_cast_product(p.1,q.1);
    assert(rat_add(p,q).1 > 0) by (nonlinear_arith) requires p.1 > 0, q.1 > 0;
    lemma_affine_rat_eq(c.view_rat(),rat_add(p,q));
    assert((x*v+y*u)/(u*v) == x/u+y/v) by (nonlinear_arith)
        requires u > 0real, v > 0real;
}

proof fn lemma_synthetic_algebra(z: real, r: real, a: real, b: real)
    ensures z*(a+(z-r)*b)-r*a == (z-r)*(a+z*b),
{
    assert(z*(a+(z-r)*b)-r*a == (z-r)*(a+z*b)) by (nonlinear_arith);
}

proof fn lemma_synthetic_prepend(p: Seq<ExactRat>, q: Seq<ExactRat>, z: real, r: real)
    requires p.len() > 0, q.len() > 0,
        real_value(q[0]) == nra_eval_poly_spec(p.drop_first(),r),
        nra_eval_poly_spec(p.drop_first(),z) - nra_eval_poly_spec(p.drop_first(),r)
            == (z-r)*nra_eval_poly_spec(q.drop_first(),z),
    ensures nra_eval_poly_spec(p,z)-nra_eval_poly_spec(p,r) == (z-r)*nra_eval_poly_spec(q,z),
{
    lemma_synthetic_algebra(z,r,real_value(q[0]),nra_eval_poly_spec(q.drop_first(),z));
}

#[verifier::spinoff_prover]
fn checked_div_linear(poly: &UniPolyRat, root: &ExactRat) -> (quotient: UniPolyRat)
    requires root_values_wf(poly.coeffs@), root.wf(),
    ensures
        trimmed_wf(quotient.coeffs@),
        poly.coeffs@.len() > 0 ==> quotient.coeffs@.len() < poly.coeffs@.len(),
        forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z)
            - nra_eval_poly_spec(poly.coeffs@,real_value(*root))
            == (z-real_value(*root))*nra_eval_poly_spec(quotient.coeffs@,z),
{
    let p = checked_trim_poly(poly);
    let ghost ps = p.coeffs@;
    let ghost r = real_value(*root);
    let n = p.coeffs.len();
    let mut q = Vec::new();
    if n <= 1 {
        assert forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z)
            - nra_eval_poly_spec(poly.coeffs@,r) == (z-r)*nra_eval_poly_spec(q@,z) by {
                reveal_with_fuel(nra_eval_poly_spec, 2);
                if n == 1 {
                    assert(ps.drop_first().len() == 0);
                    assert(nra_eval_poly_spec(ps.drop_first(),z) == 0real);
                    assert(nra_eval_poly_spec(ps.drop_first(),r) == 0real);
                }
                assert(nra_eval_poly_spec(q@,z) == 0real);
                assert(nra_eval_poly_spec(ps,z) == nra_eval_poly_spec(ps,r));
                assert(nra_eval_poly_spec(ps,z) == nra_eval_poly_spec(poly.coeffs@,z));
                assert(nra_eval_poly_spec(ps,r) == nra_eval_poly_spec(poly.coeffs@,r));
            }
        return UniPolyRat { coeffs: q };
    }
    let mut k = 0;
    q = Vec::with_capacity(n-1);
    while k < n-1
        invariant k <= n-1, n >= 2, q@.len() == k, root_values_wf(q@),
        decreases n-1-k,
    {
        q.push(ExactRat::zero());
        k += 1;
    }
    let lead = p.coeffs[n-1].clone_rat();
    let mut acc = lead.clone_rat();
    let mut i = n-1;
    q[i-1] = acc.clone_rat();
    proof {
        assert(q@[i as int-1] == acc);
        assert(q@.last() == lead);
        assert(ps.skip(i as int)[0] == lead);
        assert(ps.skip(i as int).drop_first().len() == 0);
        assert(q@.skip(i as int).len() == 0);
        let suffix = ps.skip(i as int);
        assert(suffix =~= seq![lead]);
        reveal_with_fuel(nra_eval_poly_spec, 2);
        assert(nra_eval_poly_spec(suffix.drop_first(),r) == 0real);
        assert(nra_eval_poly_spec(suffix,r) == real_value(acc));
        assert forall|z: real| #[trigger] nra_eval_poly_spec(ps.skip(i as int),z)
            - nra_eval_poly_spec(ps.skip(i as int),r)
                == (z-r)*nra_eval_poly_spec(q@.skip(i as int),z) by {
                assert(nra_eval_poly_spec(suffix.drop_first(),z) == 0real);
                assert(nra_eval_poly_spec(q@.skip(i as int),z) == 0real);
                assert(nra_eval_poly_spec(suffix,z) == real_value(acc));
            }
    }
    while i > 1
        invariant
            ps == p.coeffs@, n == ps.len(), 1 <= i < n, r == real_value(*root), root.wf(),
            trimmed_wf(ps), root_values_wf(q@),
            q@.len() == n-1, lead == ps.last(), q@.last() == lead,
            acc.wf(), q@[i as int-1] == acc,
            real_value(acc) == nra_eval_poly_spec(ps.skip(i as int),r),
            forall|z: real| #[trigger] nra_eval_poly_spec(ps.skip(i as int),z)
                - nra_eval_poly_spec(ps.skip(i as int),r)
                == (z-r)*nra_eval_poly_spec(q@.skip(i as int),z),
        decreases i,
    {
        let ghost prior_q = q@;
        let ghost prior_acc = acc;
        let ghost prior_i = i as int;
        i -= 1;
        let v = &p.coeffs[i];
        let mul = acc.mul(root);
        let y = v.add(&mul);
        proof {
            lemma_real_product(acc,*root,mul);
            lemma_real_sum(*v,mul,y);
            assert(ps.skip(i as int).drop_first() =~= ps.skip(prior_i));
            assert(ps.skip(i as int)[0] == *v);
            assert(nra_eval_poly_spec(ps.skip(i as int),r) == real_value(*v) + r * nra_eval_poly_spec(ps.skip(prior_i),r));
            let x = real_value(*v);
            let a = real_value(prior_acc);
            assert(x+a*r == x+r*a) by (nonlinear_arith);
            assert(real_value(y) == nra_eval_poly_spec(ps.skip(i as int),r));
        }
        acc = y;
        q[i-1] = acc.clone_rat();
        proof {
            let ss = ps.skip(i as int);
            let qq = q@.skip(i as int);
            assert(qq.drop_first() =~= prior_q.skip(prior_i));
            assert(qq[0] == prior_acc);
            assert forall|z: real| #[trigger] nra_eval_poly_spec(ss,z) - nra_eval_poly_spec(ss,r)
                == (z-r)*nra_eval_poly_spec(qq,z) by {
                assert(nra_eval_poly_spec(ps.skip(prior_i),z) - nra_eval_poly_spec(ps.skip(prior_i),r)
                    == (z-r)*nra_eval_poly_spec(prior_q.skip(prior_i),z));
                lemma_synthetic_prepend(ss,qq,z,r);
            }
        }
    }
    proof {
        assert(q@[0] == acc);
        assert(ps.drop_first() =~= ps.skip(1));
        assert(q@.drop_first() =~= q@.skip(1));
        assert forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z)
            - nra_eval_poly_spec(poly.coeffs@,r) == (z-r)*nra_eval_poly_spec(q@,z) by {
            assert(nra_eval_poly_spec(ps.skip(1),z) - nra_eval_poly_spec(ps.skip(1),r)
                == (z-r)*nra_eval_poly_spec(q@.skip(1),z));
            lemma_synthetic_prepend(ps,q@,z,r);
        }
    }
    UniPolyRat { coeffs: q }
}

spec fn real_polynomial_root(p: UniPolyRat, z: real) -> bool {
    nra_eval_poly_spec(p.coeffs@,z) == 0real
}

proof fn lemma_nonzero_scale_preserves_roots(a: real, b: real, factor: real)
    requires factor != 0real, a == factor*b,
    ensures (a == 0real) == (b == 0real),
{
    assert((a == 0real) == (b == 0real)) by (nonlinear_arith)
        requires factor != 0real, a == factor*b;
}

proof fn lemma_nonzero_sign_factor(a: Sign3, b: Sign3)
    requires a != Sign3::Zero,
    ensures (mul_sign_spec(a,b) == Sign3::Zero) == (b == Sign3::Zero),
{
    match a {
        Sign3::Neg | Sign3::Pos | Sign3::Zero => {},
    }
}

spec fn common_real_root(a: UniPolyRat, b: UniPolyRat, z: real) -> bool {
    real_polynomial_root(a,z) && real_polynomial_root(b,z)
}

proof fn lemma_root_search_trimmed(coeffs:Seq<ExactRat>)
    requires trimmed_wf(coeffs),coeffs.len()>0,
    ensures crate::nra_interval_filter::nra_trim_coeffs_spec(coeffs) =~= coeffs,
    decreases coeffs.len(),
{
    use crate::nra_interval_filter::nra_trim_coeffs_spec;
    reveal_with_fuel(nra_trim_coeffs_spec,2);
    let tail=coeffs.drop_first();
    let last=coeffs.last();
    assert(last==coeffs[coeffs.len() as int-1] && last.wf());
    lemma_affine_rat_zero(last);
    if tail.len()>0 {
        assert(tail.last()==last);
        assert forall|i:int| 0<=i<tail.len() implies (#[trigger] tail[i]).wf() by {
            assert(tail[i]==coeffs[i+1]);
        }
        lemma_root_search_trimmed(tail);
    } else {
        assert(coeffs[0]==last);
    }
    assert(Seq::empty().push(coeffs[0])+tail =~= coeffs);
}

/// Exact Cauchy bounds for a trimmed nonconstant polynomial.
#[verifier::spinoff_prover]
fn checked_root_search_bounds(p:&UniPolyRat) -> (bounds:(ExactRat,ExactRat))
    requires trimmed_wf(p.coeffs@),p.coeffs@.len()>=2,
    ensures bounds.0.wf(),bounds.1.wf(),real_value(bounds.0)<0real,0real<real_value(bounds.1),
        forall|z:real| #[trigger] real_polynomial_root(*p,z) ==>
            real_value(bounds.0)<z<real_value(bounds.1),
{
    let hi=p.cauchy_bound();
    let lo=hi.neg();
    proof {
        lemma_affine_rat_eq(lo.view_rat(),rat_neg(hi.view_rat()));
        assert(lra_rat_value(rat_neg(hi.view_rat()))==-real_value(hi)) by (nonlinear_arith)
            requires hi.wf();
        let cs=p.coeffs@;
        lemma_root_search_trimmed(cs);
        assert(cs.last()==cs[cs.len() as int-1] && cs.last().wf());
        lemma_affine_rat_zero(cs.last());
        let leading=sign_of_rat_spec(cs.last().view_rat());
        assert(leading!=Sign3::Zero);
        assert forall|z:real| #[trigger] real_polynomial_root(*p,z) implies
            real_value(lo)<z<real_value(hi) by {
            if z<=real_value(lo) || z>=real_value(hi) {
                let v=nra_eval_poly_spec(cs,z);
                let tail=crate::nra_interval_filter::nra_tail_sign_poly_spec(cs,z>0real);
                assert(v==0real && tail==Sign3::Zero);
                if z>0real || (cs.len()-1)%2==0 {
                    assert(tail==leading);
                } else {
                    assert(tail==neg_sign_spec(leading) && neg_sign_spec(leading)!=Sign3::Zero);
                }
            }
        }
    }
    (lo,hi)
}


/// Remove a known rational root and make the quotient monic.
#[verifier::spinoff_prover]
fn checked_peel_root(poly: &UniPolyRat, root: &ExactRat) -> (quotient: UniPolyRat)
    requires
        root_values_wf(poly.coeffs@), poly.coeffs@.len() >= 2, root.wf(),
        real_polynomial_root(*poly, real_value(*root)),
    ensures
        trimmed_wf(quotient.coeffs@),
        quotient.coeffs@.len() < poly.coeffs@.len(),
        forall|z: real| #[trigger] real_polynomial_root(*poly, z) ==
            (z == real_value(*root) || real_polynomial_root(quotient, z)),
{
    let reduced = checked_div_linear(poly, root);
    let quotient = checked_monic(&reduced);
    proof {
        assert forall|z: real| #[trigger] real_polynomial_root(*poly, z) ==
            (z == real_value(*root) || real_polynomial_root(quotient, z)) by {
            let input = nra_eval_poly_spec(poly.coeffs@, z);
            let coeff = nra_eval_poly_spec(reduced.coeffs@, z);
            let x = real_value(*root);
            assert(nra_eval_poly_spec(poly.coeffs@, x) == 0real);
            assert(input == (z-x) * coeff);
            assert((input == 0real) == (z == x || coeff == 0real)) by (nonlinear_arith)
                requires input == (z-x) * coeff;
            assert((nra_eval_poly_spec(quotient.coeffs@, z) == 0real) == (coeff == 0real));
        }
    }
    quotient
}

spec fn retained_real_roots(before: UniPolyRat, after: UniPolyRat, peeled: Seq<ExactRat>) -> bool {
    forall|z: real| #[trigger] real_polynomial_root(before, z) ==
        (real_polynomial_root(after, z) || root_set(peeled).contains(z))
}

/// Try the cheap rational probes first, retaining every removed root.
#[verifier::spinoff_prover]
fn peel_small_exact_roots(poly: UniPolyRat) -> (out: (UniPolyRat, Vec<ExactRat>))
    requires root_values_wf(poly.coeffs@),
    ensures
        trimmed_wf(out.0.coeffs@), root_values_wf(out.1@),
        retained_real_roots(poly, out.0, out.1@),
{
    let ghost input = poly;
    let mut sq = poly;
    checked_trim_coefficients(&mut sq.coeffs);
    let mut found = Vec::new();
    let mut probes = Vec::new();
    probes.push(ExactRat::zero());
    probes.push(ExactRat::one());
    probes.push(ExactRat::from_i64(-1));
    let mut k=0;
    while k < probes.len()
        invariant
            k <= probes@.len(), root_values_wf(probes@),
            trimmed_wf(sq.coeffs@), root_values_wf(found@),
            retained_real_roots(input, sq, found@),
        decreases probes@.len() - k,
    {
        let probe = &probes[k];
        if sq.coeffs.len() >= 2 {
            let v = sq.eval_rat(probe);
            proof { lemma_affine_rat_zero(v); }
            if v.is_zero() {
                let ghost old_poly = sq;
                let ghost old_roots = found@;
                assert(real_polynomial_root(sq, real_value(*probe)));
                sq = checked_peel_root(&sq, probe);
                found.push(probe.clone_rat());
                proof {
                    lemma_root_push(old_roots, *probe);
                    assert forall|z: real| #[trigger] real_polynomial_root(input, z) ==
                        (real_polynomial_root(sq, z) || root_set(found@).contains(z)) by {
                        assert(real_polynomial_root(old_poly, z) ==
                            (z == real_value(*probe) || real_polynomial_root(sq, z)));
                        assert(real_polynomial_root(input, z) ==
                            (real_polynomial_root(old_poly, z) || root_set(old_roots).contains(z)));
                    }
                }
            }
        }
        k += 1;
    }
    (sq, found)
}

#[verifier::spinoff_prover]
fn checked_linear_exact_root(poly: &UniPolyRat) -> (root: ExactRat)
    requires trimmed_wf(poly.coeffs@), poly.coeffs@.len() == 2,
    ensures
        root.wf(),
        forall|z: real| #[trigger] real_polynomial_root(*poly, z) == (z == real_value(root)),
{
    let result = affine_poly_root(poly);
    let root = match result {
        AffineRoot::Root { point, .. } => point,
        _ => unreachable!(),
    };
    proof {
        assert forall|z: real| #[trigger] real_polynomial_root(*poly, z) == (z == real_value(root)) by {
            lemma_affine_poly_eval(poly.coeffs@, z);
            let a = affine_slope(poly.coeffs@);
            let c = affine_intercept(poly.coeffs@);
            let r = real_value(root);
            let v = nra_eval_poly_spec(poly.coeffs@, z);
            assert((v == 0real) == (z == r)) by (nonlinear_arith)
                requires v == c + z * a, a != 0real, r == -c/a;
        }
    }
    root
}

fn sort_dedup_exact_roots(roots: Vec<ExactRat>) -> (out: Vec<ExactRat>)
    requires root_values_wf(roots@),
    ensures
        root_values_wf(out@), root_set(out@) =~= root_set(roots@), nondecreasing_real(out@),
        forall|a: int, b: int| 0 <= a < b < out@.len() ==>
            #[trigger] real_value(out@[a]) < #[trigger] real_value(out@[b]),
{
    let sorted = order_affine_roots(roots.as_slice());
    compact_affine_roots(sorted.as_slice())
}


#[verifier::spinoff_prover]
fn checked_gcd(p: &UniPolyRat, q: &UniPolyRat) -> (gcd: UniPolyRat)
    requires root_values_wf(p.coeffs@), root_values_wf(q.coeffs@),
    ensures
        trimmed_wf(gcd.coeffs@),
        forall|z: real| #[trigger] real_polynomial_root(gcd,z) ==
            (real_polynomial_root(*p,z) && real_polynomial_root(*q,z)),
{
    let (mut a, _fa) = checked_normalize(p);
    let (mut b, _fb) = checked_normalize(q);
    assert forall|z: real| #[trigger] real_polynomial_root(a,z) ==
        real_polynomial_root(*p,z) by {
            lemma_nonzero_scale_preserves_roots(nra_eval_poly_spec(p.coeffs@,z),
                nra_eval_poly_spec(a.coeffs@,z),_fa@);
        }
    assert forall|z: real| #[trigger] real_polynomial_root(b,z) ==
        real_polynomial_root(*q,z) by {
            lemma_nonzero_scale_preserves_roots(nra_eval_poly_spec(q.coeffs@,z),
                nra_eval_poly_spec(b.coeffs@,z),_fb@);
        }
    if a.coeffs.len() == 0 {
        let g = checked_monic(&b);
        assert forall|z: real| #[trigger] real_polynomial_root(g,z) ==
            (real_polynomial_root(*p,z) && real_polynomial_root(*q,z)) by {
                assert(real_polynomial_root(a,z));
                assert(real_polynomial_root(a,z) == real_polynomial_root(*p,z));
                assert(real_polynomial_root(b,z) == real_polynomial_root(*q,z));
                assert((nra_eval_poly_spec(g.coeffs@,z) == 0real) ==
                    (nra_eval_poly_spec(b.coeffs@,z) == 0real));
            }
        return g;
    }
    assert forall|z: real| #[trigger] common_real_root(a,b,z) == common_real_root(*p,*q,z) by {
        assert(real_polynomial_root(a,z) == real_polynomial_root(*p,z));
        assert(real_polynomial_root(b,z) == real_polynomial_root(*q,z));
    }
    while b.coeffs.len() > 0
        invariant
            trimmed_wf(a.coeffs@), trimmed_wf(b.coeffs@),
            forall|z: real| #[trigger] common_real_root(a,b,z) == common_real_root(*p,*q,z),
        decreases b.coeffs@.len(),
    {
        if b.coeffs.len() == 1 {
            let one = ExactRat::one();
            let g = UniPolyRat { coeffs: vec![one] };
            assert(real_value(one) == 1real) by (nonlinear_arith)
                requires one.view_rat() == (1int,1int);
            assert forall|z: real| #[trigger] real_polynomial_root(g,z) ==
                (real_polynomial_root(*p,z) && real_polynomial_root(*q,z)) by {
                    assert(b.coeffs@[0] == b.coeffs@.last());
                    assert(nra_eval_poly_spec(b.coeffs@.drop_first(),z) == 0real);
                    assert(!real_polynomial_root(b,z));
                    assert(nra_eval_poly_spec(g.coeffs@.drop_first(),z) == 0real);
                    assert(g.coeffs@[0] == one);
                    assert(!real_polynomial_root(g,z));
                    assert(common_real_root(a,b,z) == common_real_root(*p,*q,z));
                }
            return g;
        }
        let (r,_k) = checked_signed_pseudo_rem(&a,&b);
        proof {
            let sign = real_sign(real_value(b.coeffs@.last()));
            lemma_pow_sign_nonzero(sign,_k as nat);
            let pow = pow_sign_spec(sign,_k as nat);
            assert forall|z: real| #[trigger] common_real_root(b,r,z) ==
                common_real_root(*p,*q,z) by {
                    assert(common_real_root(a,b,z) == common_real_root(*p,*q,z));
                    if real_polynomial_root(b,z) {
                        let lhs = real_sign(nra_eval_poly_spec(r.coeffs@,z));
                        let rhs = real_sign(nra_eval_poly_spec(a.coeffs@,z));
                        assert(lhs == mul_sign_spec(pow,rhs));
                        lemma_nonzero_sign_factor(pow,rhs);
                        assert(real_polynomial_root(a,z) == real_polynomial_root(r,z));
                    }
                }
        }
        a = b;
        b = r;
    }
    let g = checked_monic(&a);
    assert forall|z: real| #[trigger] real_polynomial_root(g,z) ==
        (real_polynomial_root(*p,z) && real_polynomial_root(*q,z)) by {
            assert(real_polynomial_root(b,z));
            assert((nra_eval_poly_spec(g.coeffs@,z) == 0real) ==
                (nra_eval_poly_spec(a.coeffs@,z) == 0real));
            assert(common_real_root(a,b,z) == common_real_root(*p,*q,z));
        }
    g
}

spec fn polynomial_sign(p: UniPolyRat, x: ExactRat) -> Sign3 {
    real_sign(nra_eval_poly_spec(p.coeffs@,real_value(x)))
}

spec fn brackets_root(p: UniPolyRat, lo: ExactRat, hi: ExactRat) -> bool {
    real_value(lo) < real_value(hi)
        && polynomial_sign(p,lo) != Sign3::Zero
        && polynomial_sign(p,hi) != Sign3::Zero
        && polynomial_sign(p,lo) != polynomial_sign(p,hi)
}

enum BracketRefinement {
    Exact(ExactRat),
    KeepLeft(ExactRat),
    KeepRight(ExactRat),
}

#[verifier::spinoff_prover]
fn checked_refine_bracket(p: &UniPolyRat, lo: &ExactRat, hi: &ExactRat) -> (r: BracketRefinement)
    requires root_values_wf(p.coeffs@), lo.wf(), hi.wf(),
    ensures
        match r {
            BracketRefinement::Exact(m) => m.wf() && real_polynomial_root(*p,real_value(m))
                && (real_value(*lo) < real_value(*hi) ==> real_value(*lo) < real_value(m) < real_value(*hi)),
            BracketRefinement::KeepLeft(m) => m.wf()
                && (brackets_root(*p,*lo,*hi) ==> brackets_root(*p,*lo,m) && real_value(m) < real_value(*hi)),
            BracketRefinement::KeepRight(m) => m.wf()
                && (brackets_root(*p,*lo,*hi) ==> brackets_root(*p,m,*hi) && real_value(*lo) < real_value(m)),
        },
{
    let mid = lo.midpoint(hi);
    proof {
        lemma_affine_rat_eq(lo.view_rat(),hi.view_rat());
        if real_value(*lo) < real_value(*hi) {
            ExactRat::lemma_rat_mid_between(lo.view_rat(),hi.view_rat(),mid.view_rat());
            lemma_affine_rat_eq(lo.view_rat(),mid.view_rat());
            lemma_affine_rat_eq(mid.view_rat(),hi.view_rat());
        }
    }
    let val_mid = p.eval_rat(&mid);
    let mid_sign = real_sign_of_rat(&val_mid);
    if matches!(mid_sign, Sign3::Zero) { return BracketRefinement::Exact(mid); }
    let val_lo = p.eval_rat(lo);
    let lo_sign = real_sign_of_rat(&val_lo);
    assert(polynomial_sign(*p,*lo) == lo_sign && polynomial_sign(*p,mid) == mid_sign);
    if match lo_sign {
        Sign3::Neg => !matches!(mid_sign, Sign3::Neg),
        Sign3::Pos => !matches!(mid_sign, Sign3::Pos),
        Sign3::Zero => true,
    } {
        BracketRefinement::KeepLeft(mid)
    } else {
        BracketRefinement::KeepRight(mid)
    }
}

enum SturmStep {
    MidpointRoot(ExactRat),
    Bisect(ExactRat, usize),
}

/// The count at the midpoint and the exact-root check use the same rational
/// point. The search driver can preserve the outer endpoint counts on both
/// child brackets.
#[verifier::spinoff_prover]
fn checked_sturm_bisect(p: &UniPolyRat, chain: &[UniPolyRat], a: &ExactRat, b: &ExactRat)
    -> (result: Option<SturmStep>)
    requires root_values_wf(p.coeffs@), sturm_chain_wf(chain@), a.wf(), b.wf(),
        real_value(*a) < real_value(*b),
    ensures
        result.is_some(),
        match result.unwrap() {
            SturmStep::MidpointRoot(r) =>
                r.wf() && real_value(*a) < real_value(r) < real_value(*b)
                    && real_polynomial_root(*p,real_value(r)),
            SturmStep::Bisect(m, n) =>
                m.wf() && real_value(*a) < real_value(m) < real_value(*b)
                    && !real_polynomial_root(*p,real_value(m))
                    && n == sturm_variations_state(chain@,real_value(m)).0,
        },
{
    let m = a.midpoint(b);
    proof {
        lemma_affine_rat_eq(a.view_rat(),b.view_rat());
        ExactRat::lemma_rat_mid_between(a.view_rat(),b.view_rat(),m.view_rat());
        lemma_affine_rat_eq(a.view_rat(),m.view_rat());
        lemma_affine_rat_eq(m.view_rat(),b.view_rat());
    }
    let v = p.eval_rat(&m);
    proof { lemma_affine_rat_zero(v); }
    if v.is_zero() {
        Some(SturmStep::MidpointRoot(m))
    } else {
        let n = checked_sturm_variations(chain,&m)?;
        Some(SturmStep::Bisect(m,n))
    }
}

spec fn real_power(z: real, n: nat) -> real
    decreases n,
{
    if n == 0 { 1real } else { z * real_power(z,(n-1) as nat) }
}

proof fn lemma_real_associate(a: real, b: real, c: real)
    ensures a*(b*c) == (a*b)*c,
{
    assert(a*(b*c) == (a*b)*c) by (nonlinear_arith);
}

proof fn lemma_shifted_eval(q: Seq<ExactRat>, zero: ExactRat, n: nat, z: real)
    requires real_value(zero) == 0real,
    ensures nra_eval_poly_spec(shifted_coeffs(q,zero,n),z) == real_power(z,n) * nra_eval_poly_spec(q,z),
    decreases n,
{
    let shifted = shifted_coeffs(q,zero,n);
    if n == 0 {
        assert(shifted =~= q);
    } else {
        let k = (n-1) as nat;
        lemma_shifted_eval(q,zero,k,z);
        assert(shifted[0] == zero);
        assert(shifted.drop_first() =~= shifted_coeffs(q,zero,k));
        lemma_real_associate(z,real_power(z,k),nra_eval_poly_spec(q,z));
    }
}

proof fn lemma_update_eval(q: Seq<ExactRat>, i: int, val: ExactRat, z: real, change: real)
    requires 0 <= i < q.len(), real_value(val) == real_value(q[i]) + change,
    ensures nra_eval_poly_spec(q.update(i,val),z) == nra_eval_poly_spec(q,z) + real_power(z,i as nat)*change,
    decreases i,
{
    let next = q.update(i,val);
    if i == 0 {
        assert(next.drop_first() =~= q.drop_first());
    } else {
        let j = i-1;
        assert(q.drop_first()[j] == q[i]);
        assert(q.drop_first().update(j,val) =~= next.drop_first());
        lemma_update_eval(q.drop_first(),j,val,z,change);
        assert(next[0] == q[0]);
        lemma_real_distributive(z,nra_eval_poly_spec(q.drop_first(),z),real_power(z,j as nat)*change);
        lemma_real_associate(z,real_power(z,j as nat),change);
    }
}

spec fn polynomial_coeff_or_zero(coeffs: Seq<ExactRat>, i: int) -> real {
    if 0 <= i < coeffs.len() { real_value(coeffs[i]) } else { 0real }
}

spec fn polynomial_tail(coeffs: Seq<ExactRat>) -> Seq<ExactRat> {
    if coeffs.len() == 0 { coeffs } else { coeffs.drop_first() }
}

spec fn combine_coefficient(a: real, b: real, subtract: bool) -> real {
    if subtract { a - b } else { a + b }
}

#[verifier::spinoff_prover]
proof fn lemma_eval_combined_coefficients(
    out: Seq<ExactRat>, a: Seq<ExactRat>, b: Seq<ExactRat>, z: real, subtract: bool,
)
    requires
        a.len() <= out.len(), b.len() <= out.len(),
        forall|i: int| 0 <= i < out.len() ==> #[trigger] real_value(out[i])
            == combine_coefficient(polynomial_coeff_or_zero(a, i), polynomial_coeff_or_zero(b, i), subtract),
    ensures
        nra_eval_poly_spec(out, z) ==
            combine_coefficient(nra_eval_poly_spec(a, z), nra_eval_poly_spec(b, z), subtract),
    decreases out.len(),
{
    if out.len() == 0 { return; }
    let rest = out.drop_first();
    let next_a = polynomial_tail(a);
    let next_b = polynomial_tail(b);
    assert forall|i: int| 0 <= i < rest.len() implies #[trigger] real_value(rest[i])
        == combine_coefficient(polynomial_coeff_or_zero(next_a, i), polynomial_coeff_or_zero(next_b, i), subtract) by {
        assert(rest[i] == out[i + 1]);
        if a.len() > 0 && i < next_a.len() { assert(next_a[i] == a[i + 1]); }
        if b.len() > 0 && i < next_b.len() { assert(next_b[i] == b[i + 1]); }
    }
    lemma_eval_combined_coefficients(rest, next_a, next_b, z, subtract);
    let x = polynomial_coeff_or_zero(a, 0);
    let y = polynomial_coeff_or_zero(b, 0);
    let rx = nra_eval_poly_spec(next_a, z);
    let ry = nra_eval_poly_spec(next_b, z);
    assert(nra_eval_poly_spec(a, z) == x + z * rx);
    assert(nra_eval_poly_spec(b, z) == y + z * ry);
    lemma_real_distributive(z, rx, ry);
    assert(real_value(out[0]) == combine_coefficient(x, y, subtract));
}

#[verifier::spinoff_prover]
fn checked_combine_polynomials(a: &UniPolyRat, b: &UniPolyRat, subtract: bool) -> (poly: UniPolyRat)
    requires root_values_wf(a.coeffs@), root_values_wf(b.coeffs@),
    ensures
        trimmed_wf(poly.coeffs@),
        forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@, z) ==
            combine_coefficient(nra_eval_poly_spec(a.coeffs@, z), nra_eval_poly_spec(b.coeffs@, z), subtract),
{
    let len = a.coeffs.len().max(b.coeffs.len());
    let zero = ExactRat::zero();
    proof { lemma_affine_rat_zero(zero); }
    let mut out = Vec::with_capacity(len);
    let mut i = 0;
    while i < len
        invariant
            len == crate::compiler::lra_need_max(a.coeffs@.len(), b.coeffs@.len()), i <= len, out@.len() == i,
            root_values_wf(out@), root_values_wf(a.coeffs@), root_values_wf(b.coeffs@),
            zero.wf(), real_value(zero) == 0real,
            forall|k: int| 0 <= k < i ==> #[trigger] real_value(out@[k]) ==
                combine_coefficient(polynomial_coeff_or_zero(a.coeffs@, k), polynomial_coeff_or_zero(b.coeffs@, k), subtract),
        decreases len - i,
    {
        let x = if i < a.coeffs.len() { &a.coeffs[i] } else { &zero };
        let y = if i < b.coeffs.len() { &b.coeffs[i] } else { &zero };
        let value = if subtract { x.sub(y) } else { x.add(y) };
        proof {
            if subtract { lemma_real_subtraction(*x, *y, value); }
            else { lemma_real_sum(*x, *y, value); }
            assert(real_value(*x) == polynomial_coeff_or_zero(a.coeffs@, i as int));
            assert(real_value(*y) == polynomial_coeff_or_zero(b.coeffs@, i as int));
        }
        let ghost prior = out@;
        out.push(value);
        proof {
            assert forall|k: int| 0 <= k <= i implies #[trigger] real_value(out@[k]) ==
                combine_coefficient(polynomial_coeff_or_zero(a.coeffs@, k), polynomial_coeff_or_zero(b.coeffs@, k), subtract) by {
                if k < i { assert(out@[k] == prior[k]); }
            }
        }
        i += 1;
    }
    let ghost untrimmed = out@;
    assert forall|z: real| #[trigger] nra_eval_poly_spec(untrimmed, z) ==
        combine_coefficient(nra_eval_poly_spec(a.coeffs@, z), nra_eval_poly_spec(b.coeffs@, z), subtract) by {
        lemma_eval_combined_coefficients(untrimmed, a.coeffs@, b.coeffs@, z, subtract);
    }
    checked_trim_coefficients(&mut out);
    UniPolyRat { coeffs: out }
}

#[verifier::spinoff_prover]
proof fn lemma_eval_push_coefficient(coeffs: Seq<ExactRat>, x: ExactRat, z: real)
    ensures
        nra_eval_poly_spec(coeffs.push(x), z)
            == nra_eval_poly_spec(coeffs, z) + real_power(z, coeffs.len()) * real_value(x),
    decreases coeffs.len(),
{
    let extended = coeffs.push(x);
    if coeffs.len() == 0 {
        assert(extended.len() == 1 && extended[0] == x);
        assert(extended.drop_first().len() == 0);
        assert(nra_eval_poly_spec(extended.drop_first(), z) == 0real);
        assert(z * 0real == 0real) by (nonlinear_arith);
        assert(nra_eval_poly_spec(extended, z) == real_value(x));
    } else {
        let tail = coeffs.drop_first();
        assert(extended.drop_first() =~= tail.push(x));
        assert(extended[0] == coeffs[0]);
        lemma_eval_push_coefficient(tail, x, z);
        assert(nra_eval_poly_spec(extended.drop_first(), z) ==
            nra_eval_poly_spec(tail, z) + real_power(z, tail.len()) * real_value(x));
        lemma_real_distributive(z, nra_eval_poly_spec(tail, z), real_power(z, tail.len()) * real_value(x));
        lemma_real_associate(z, real_power(z, tail.len()), real_value(x));
        assert(real_power(z, coeffs.len()) == z * real_power(z, tail.len()));
        assert(nra_eval_poly_spec(extended, z) == real_value(x) * real_power(z, coeffs.len())
            + nra_eval_poly_spec(coeffs, z)) by (nonlinear_arith)
            requires
                nra_eval_poly_spec(coeffs,z) == real_value(coeffs[0])+z*nra_eval_poly_spec(tail,z),
                nra_eval_poly_spec(extended,z) == real_value(coeffs[0])+z*nra_eval_poly_spec(extended.drop_first(),z),
                nra_eval_poly_spec(extended.drop_first(),z) == nra_eval_poly_spec(tail,z)+real_power(z,tail.len())*real_value(x),
                real_power(z,coeffs.len())==z*real_power(z,tail.len());
    }
}

proof fn lemma_eval_prefix_advance(coeffs: Seq<ExactRat>, i: int, z: real)
    requires 0 <= i < coeffs.len(),
    ensures
        nra_eval_poly_spec(coeffs.take(i + 1), z) ==
            nra_eval_poly_spec(coeffs.take(i), z) + real_power(z, i as nat) * real_value(coeffs[i]),
{
    assert(coeffs.take(i + 1) =~= coeffs.take(i).push(coeffs[i]));
    lemma_eval_push_coefficient(coeffs.take(i), coeffs[i], z);
}

proof fn lemma_eval_zero_coefficients(q: Seq<ExactRat>, z: real)
    requires forall|k: int| 0 <= k < q.len() ==> #[trigger] real_value(q[k]) == 0real,
    ensures nra_eval_poly_spec(q, z) == 0real,
    decreases q.len(),
{
    if q.len() > 0 {
        let tail = q.drop_first();
        assert forall|k: int| 0 <= k < tail.len() implies #[trigger] real_value(tail[k]) == 0real by {
            assert(tail[k] == q[k + 1]);
        }
        lemma_eval_zero_coefficients(tail, z);
        assert(real_value(q[0]) == 0real);
        assert(z * 0real == 0real) by (nonlinear_arith);
        assert(nra_eval_poly_spec(q, z) == 0real);
    }
}

proof fn lemma_real_power_sum(z: real, i: nat, j: nat)
    ensures real_power(z, i + j) == real_power(z, i) * real_power(z, j),
    decreases i,
{
    if i > 0 {
        let k = (i - 1) as nat;
        lemma_real_power_sum(z, k, j);
        lemma_real_associate(z, real_power(z, k), real_power(z, j));
    }
}

proof fn lemma_product_column(
    a: Seq<ExactRat>, b: Seq<ExactRat>, i: int, j: int, z: real, delta: real,
)
    requires 0 <= i < a.len(), 0 <= j < b.len(), delta == real_value(a[i]) * real_value(b[j]),
    ensures
        real_power(z, i as nat) * real_value(a[i]) * nra_eval_poly_spec(b.take(j), z)
            + real_power(z, (i + j) as nat) * delta
            == real_power(z, i as nat) * real_value(a[i]) * nra_eval_poly_spec(b.take(j + 1), z),
{
    lemma_eval_prefix_advance(b, j, z);
    lemma_real_power_sum(z, i as nat, j as nat);
    let ai = real_value(a[i]);
    let bj = real_value(b[j]);
    let pi = real_power(z, i as nat);
    let pj = real_power(z, j as nat);
    assert((pi * pj) * (ai * bj) == (pi * ai) * (pj * bj)) by (nonlinear_arith);
    lemma_real_distributive(pi * ai, nra_eval_poly_spec(b.take(j), z), pj * bj);
}

#[verifier::spinoff_prover]
fn checked_product_polynomials(
    lhs: &UniPolyRat, rhs: &UniPolyRat,
) -> (poly: Option<UniPolyRat>)
    requires root_values_wf(lhs.coeffs@), root_values_wf(rhs.coeffs@),
    ensures
        poly.is_some() ==> trimmed_wf(poly.unwrap().coeffs@),
        poly.is_some() ==> forall|z: real| #[trigger] nra_eval_poly_spec(poly.unwrap().coeffs@, z) ==
            nra_eval_poly_spec(lhs.coeffs@, z) * nra_eval_poly_spec(rhs.coeffs@, z),
{
    let left = checked_trim_poly(lhs);
    let right = checked_trim_poly(rhs);
    let a = left.coeffs.as_slice();
    let b = right.coeffs.as_slice();
    if a.len() == 0 || b.len() == 0 {
        let zero = UniPolyRat { coeffs: Vec::new() };
        proof {
            assert forall|z: real| #[trigger] nra_eval_poly_spec(zero.coeffs@, z) ==
                nra_eval_poly_spec(lhs.coeffs@, z) * nra_eval_poly_spec(rhs.coeffs@, z) by {
                assert(nra_eval_poly_spec(a@, z) == nra_eval_poly_spec(lhs.coeffs@, z));
                assert(nra_eval_poly_spec(b@, z) == nra_eval_poly_spec(rhs.coeffs@, z));
                assert(nra_eval_poly_spec(a@, z) == 0real || nra_eval_poly_spec(b@, z) == 0real);
                let x = nra_eval_poly_spec(a@, z);
                let y = nra_eval_poly_spec(b@, z);
                assert(x * y == 0real) by (nonlinear_arith) requires x == 0real || y == 0real;
            }
        }
        return Some(zero);
    }

    let len = a.len().checked_add(b.len())? - 1;
    let zero = ExactRat::zero();
    proof { lemma_affine_rat_zero(zero); }
    let mut out = Vec::with_capacity(len);
    while out.len() < len
        invariant
            out@.len() <= len,
            root_values_wf(out@), zero.wf(), real_value(zero) == 0real,
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] real_value(out@[k]) == 0real,
        decreases len - out@.len(),
    {
        let ghost prior = out@;
        out.push(zero.clone_rat());
        proof {
            assert forall|k: int| 0 <= k < out@.len() implies #[trigger] real_value(out@[k]) == 0real by {
                if k < prior.len() { assert(out@[k] == prior[k]); }
            }
        }
    }

    proof {
        assert forall|z: real| #[trigger] nra_eval_poly_spec(out@, z) ==
            nra_eval_poly_spec(a@.take(0), z) * nra_eval_poly_spec(b@, z) by {
            lemma_eval_zero_coefficients(out@, z);
        }
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a@.len(), out@.len() == len, len + 1 == a@.len() + b@.len(),
            a@.len() > 0, b@.len() > 0,
            root_values_wf(out@), root_values_wf(a@), root_values_wf(b@),
            forall|z: real| #[trigger] nra_eval_poly_spec(out@, z) ==
                nra_eval_poly_spec(a@.take(i as int), z) * nra_eval_poly_spec(b@, z),
        decreases a@.len() - i,
    {
        let ghost partial = out@;
        let x = &a[i];
        let skip = x.is_zero();
        proof { lemma_affine_rat_zero(*x); }
        let mut j = 0;
        while j < b.len() && !skip
            invariant
                i < a@.len(), j <= b@.len(), out@.len() == len, len + 1 == a@.len() + b@.len(),
                root_values_wf(out@), root_values_wf(a@), root_values_wf(b@), x.wf(), *x == a@[i as int],
                skip == (real_value(*x) == 0real),
                forall|z: real| #[trigger] nra_eval_poly_spec(partial, z) ==
                    nra_eval_poly_spec(a@.take(i as int), z) * nra_eval_poly_spec(b@, z),
                forall|z: real| #[trigger] nra_eval_poly_spec(out@, z) ==
                    nra_eval_poly_spec(partial, z) + real_power(z, i as nat) * real_value(*x) * nra_eval_poly_spec(b@.take(j as int), z),
            decreases b@.len() - j,
        {
            let y = &b[j];
            proof { lemma_affine_rat_zero(*y); }
            let ghost prior = out@;
            let ghost delta = real_value(*x) * real_value(*y);
            if !y.is_zero() {
                let idx = i + j;
                let coefficient = &out[idx];
                let product = x.mul(y);
                let value = coefficient.add(&product);
                proof {
                    lemma_real_product(*x, *y, product);
                    lemma_real_sum(*coefficient, product, value);
                }
                out[idx] = value;
                assert(out@ =~= prior.update(idx as int, value));
                proof {
                    assert forall|z: real| #[trigger] nra_eval_poly_spec(out@, z) ==
                        nra_eval_poly_spec(prior, z) + real_power(z, i as nat + j as nat) * delta by {
                        lemma_update_eval(prior, idx as int, value, z, delta);
                    }
                }
            } else {
                assert(delta == 0real);
                assert forall|z: real| #[trigger] nra_eval_poly_spec(out@, z) ==
                    nra_eval_poly_spec(prior, z) + real_power(z, i as nat + j as nat) * delta by {
                    let pow=real_power(z, i as nat + j as nat);
                    assert(pow * 0real == 0real) by (nonlinear_arith);
                }
            }
            proof {
                assert forall|z: real| #[trigger] nra_eval_poly_spec(out@, z) ==
                    nra_eval_poly_spec(partial, z) + real_power(z, i as nat) * real_value(*x)
                        * nra_eval_poly_spec(b@.take(j as int + 1), z) by {
                    lemma_product_column(a@, b@, i as int, j as int, z, delta);
                    assert(nra_eval_poly_spec(prior, z) ==
                        nra_eval_poly_spec(partial, z) + real_power(z, i as nat) * real_value(*x)
                            * nra_eval_poly_spec(b@.take(j as int), z));
                    assert(nra_eval_poly_spec(out@, z) ==
                        nra_eval_poly_spec(prior, z) + real_power(z, (i as nat + j as nat)) * delta);
                }
            }
            j += 1;
        }
        proof {
            assert forall|z: real| #[trigger] nra_eval_poly_spec(out@, z) ==
                nra_eval_poly_spec(a@.take(i as int + 1), z) * nra_eval_poly_spec(b@, z) by {
                if j == b@.len() { assert(b@.take(j as int) =~= b@); }
                else { assert(real_value(*x) == 0real); }
                lemma_eval_prefix_advance(a@, i as int, z);
                lemma_real_distributive(nra_eval_poly_spec(b@, z),
                    nra_eval_poly_spec(a@.take(i as int), z), real_power(z, i as nat) * real_value(*x));
                let ux = nra_eval_poly_spec(a@.take(i as int), z);
                let uy = nra_eval_poly_spec(b@, z);
                let ucoef = real_power(z, i as nat) * real_value(*x);
                assert((ux + ucoef) * uy == ux * uy + ucoef * uy) by (nonlinear_arith);
            }
        }
        i += 1;
    }
    assert(a@.take(i as int) =~= a@);
    checked_trim_coefficients(&mut out);
    Some(UniPolyRat { coeffs: out })
}

#[derive(Clone, Copy)]
enum UnivariateBinary {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy)]
enum UnivariateWork<'a> {
    Visit(&'a crate::formula::Poly),
    Combine(UnivariateBinary),
}

spec fn univariate_join(op: UnivariateBinary, p: crate::formula::Poly, q: crate::formula::Poly) -> crate::formula::Poly {
    use crate::formula::Poly;
    match op {
        UnivariateBinary::Add => Poly::Add(Box::new(p), Box::new(q)),
        UnivariateBinary::Sub => Poly::Sub(Box::new(p), Box::new(q)),
        UnivariateBinary::Mul => Poly::Mul(Box::new(p), Box::new(q)),
    }
}

spec fn univariate_pending(
    work: Seq<UnivariateWork>, done: Seq<crate::formula::Poly>,
) -> Option<Seq<crate::formula::Poly>>
    decreases work.len(),
{
    if work.len() == 0 { Some(done) }
    else {
        let rest = work.drop_last();
        match work.last() {
            UnivariateWork::Visit(q) => univariate_pending(rest, done.push(*q)),
            UnivariateWork::Combine(op) => {
                if done.len() < 2 { None }
                else {
                    let before = done.drop_last().drop_last();
                    let joined = univariate_join(op, done[done.len() as int - 2], done.last());
                    univariate_pending(rest, before.push(joined))
                }
            },
        }
    }
}

spec fn univariate_input_size(p: crate::formula::Poly) -> nat
    decreases p,
{
    use crate::formula::Poly;
    match p {
        Poly::Add(p, q) | Poly::Sub(p, q) | Poly::Mul(p, q) =>
            1 + univariate_input_size(*p) + univariate_input_size(*q),
        _ => 1,
    }
}

spec fn univariate_work_size(work: Seq<UnivariateWork>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        univariate_work_size(work.drop_last()) + match work.last() {
            UnivariateWork::Visit(q) => 2 * univariate_input_size(*q),
            UnivariateWork::Combine(_) => 1,
        }
    }
}

spec fn univariate_work_wf(work: Seq<UnivariateWork>) -> bool
    decreases work.len(),
{
    work.len() == 0 || (match work.last() {
        UnivariateWork::Visit(q) => crate::lra_rqc_philly::lra_poly_wf(crate::lra_rqc_philly::lra_poly_view(*q)),
        UnivariateWork::Combine(_) => true,
    } && univariate_work_wf(work.drop_last()))
}

spec fn univariate_expression(q: crate::formula::Poly, z: real) -> Option<real> {
    crate::compiler::lra_real_poly_eval(crate::lra_rqc_philly::lra_poly_view(q), Seq::empty().push(z))
}

spec fn univariate_refines(poly: UniPolyRat, syntax: crate::formula::Poly) -> bool {
    &&& root_values_wf(poly.coeffs@)
    &&& forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@, z) ==
        univariate_expression(syntax, z).unwrap()
    &&& forall|z: real| #[trigger] univariate_expression(syntax, z).is_some()
}

spec fn univariate_values_refine(vals: Seq<UniPolyRat>, ast: Seq<crate::formula::Poly>) -> bool {
    &&& vals.len() == ast.len()
    &&& forall|k: int| 0 <= k < vals.len() ==> #[trigger] univariate_refines(vals[k], ast[k])
}

proof fn lemma_univariate_enqueue(
    work: Seq<UnivariateWork>, op: UnivariateWork, done: Seq<crate::formula::Poly>,
)
    ensures
        univariate_work_wf(work.push(op)) == (univariate_work_wf(work) && match op {
            UnivariateWork::Visit(q) => crate::lra_rqc_philly::lra_poly_wf(crate::lra_rqc_philly::lra_poly_view(*q)),
            _ => true,
        }),
        univariate_work_size(work.push(op)) == univariate_work_size(work) + match op {
            UnivariateWork::Visit(q) => 2 * univariate_input_size(*q),
            UnivariateWork::Combine(_) => 1,
        },
        univariate_pending(work.push(op), done) == match op {
            UnivariateWork::Visit(q) => univariate_pending(work, done.push(*q)),
            UnivariateWork::Combine(op) => {
                if done.len() < 2 { None }
                else {
                    let before = done.drop_last().drop_last();
                    let joined = univariate_join(op, done[done.len() as int - 2], done.last());
                    univariate_pending(work, before.push(joined))
                }
            },
        },
{
    assert(work.push(op).drop_last() =~= work);
    assert(work.push(op).last() == op);
}

proof fn lemma_univariate_result_push(
    vals: Seq<UniPolyRat>, ast: Seq<crate::formula::Poly>, val: UniPolyRat, q: crate::formula::Poly,
)
    requires univariate_values_refine(vals,ast), univariate_refines(val,q),
    ensures univariate_values_refine(vals.push(val),ast.push(q)),
{
    assert forall|k:int| 0<=k<vals.len()+1 implies
        #[trigger] univariate_refines(vals.push(val)[k],ast.push(q)[k]) by {
        if k<vals.len() {
            assert(univariate_refines(vals[k],ast[k]));
        }
    }
}

proof fn lemma_univariate_result_pop(
    vals: Seq<UniPolyRat>, ast: Seq<crate::formula::Poly>,
)
    requires univariate_values_refine(vals, ast), vals.len()>0,
    ensures
        univariate_refines(vals.last(),ast.last()),
        univariate_values_refine(vals.drop_last(),ast.drop_last()),
{
    assert(univariate_refines(vals[vals.len() as int-1],ast[ast.len() as int-1]));
    assert forall|k:int| 0<=k<vals.drop_last().len()
        implies #[trigger] univariate_refines(vals.drop_last()[k],ast.drop_last()[k]) by {
        assert(univariate_refines(vals[k],ast[k]));
    }
}

#[verifier::spinoff_prover]
fn univariate_constant(x:&ExactRat) -> (p:UniPolyRat)
    requires x.wf(),
    ensures univariate_refines(p,crate::formula::Poly::Const(*x)),
{
    proof { lemma_affine_rat_zero(*x); }
    let mut coeffs=Vec::new();
    if !x.is_zero() { coeffs.push(x.clone_rat()); }
    let out=UniPolyRat{coeffs};
    proof {
        assert forall|z:real| #[trigger] nra_eval_poly_spec(out.coeffs@,z)==real_value(*x) by {
            if out.coeffs@.len()>0 {
                assert(nra_eval_poly_spec(out.coeffs@.drop_first(),z)==0real);
                assert(z*0real==0real) by (nonlinear_arith);
            }
        }
    }
    out
}

fn univariate_variable() -> (p:UniPolyRat)
    ensures univariate_refines(p,crate::formula::Poly::Var(0)),
{
    let zero=ExactRat::zero();
    let one=ExactRat::one();
    proof {
        lemma_affine_rat_zero(zero);
        assert(real_value(one)==1real) by (nonlinear_arith) requires one.view_rat()==(1int,1int);
    }
    let mut coeffs=Vec::new();
    coeffs.push(zero);
    coeffs.push(one);
    let p=UniPolyRat{coeffs};
    proof {
        assert forall|z:real| #[trigger] nra_eval_poly_spec(p.coeffs@,z)==z by {
            reveal_with_fuel(nra_eval_poly_spec, 3);
            assert(p.coeffs@.drop_first()[0]==one);
            assert(p.coeffs@.drop_first().drop_first().len()==0);
            assert(z*0real==0real && z*1real==z) by (nonlinear_arith);
        }
        assert forall|z:real| #[trigger] univariate_expression(crate::formula::Poly::Var(0),z).is_some() by {
            assert(Seq::<real>::empty().push(z)[0]==z);
        }
    }
    p
}

#[verifier::spinoff_prover]
fn univariate_combine(
    op:UnivariateBinary,p:UniPolyRat,q:UniPolyRat,Ghost(ast):Ghost<(crate::formula::Poly,crate::formula::Poly)>,
) -> (out:Option<UniPolyRat>)
    requires univariate_refines(p,ast.0),univariate_refines(q,ast.1),
    ensures out.is_some() ==> univariate_refines(out.unwrap(),univariate_join(op,ast.0,ast.1)),
{
    let new=match op {
        UnivariateBinary::Add=>checked_combine_polynomials(&p,&q,false),
        UnivariateBinary::Sub=>checked_combine_polynomials(&p,&q,true),
        UnivariateBinary::Mul=>checked_product_polynomials(&p,&q)?,
    };
    proof {
        let syntax=univariate_join(op,ast.0,ast.1);
        assert forall|z:real| #[trigger] univariate_expression(syntax,z).is_some() by {
            assert(univariate_expression(ast.0,z).is_some() && univariate_expression(ast.1,z).is_some());
            match op {UnivariateBinary::Add=>{},UnivariateBinary::Sub=>{},UnivariateBinary::Mul=>{}}
        }
        assert forall|z:real| #[trigger] nra_eval_poly_spec(new.coeffs@,z)==univariate_expression(syntax,z).unwrap() by {
            assert(nra_eval_poly_spec(p.coeffs@,z)==univariate_expression(ast.0,z).unwrap());
            assert(nra_eval_poly_spec(q.coeffs@,z)==univariate_expression(ast.1,z).unwrap());
            match op {UnivariateBinary::Add=>{},UnivariateBinary::Sub=>{},UnivariateBinary::Mul=>{}}
        }
    }
    Some(new)
}

/// Evaluate additions, subtractions and products over coefficient vectors.
/// Variable zero is the independent variable of the output polynomial.
#[verifier::spinoff_prover]
pub(crate) fn checked_univariate(p: &crate::formula::Poly) -> (out: Option<UniPolyRat>)
    requires crate::lra_rqc_philly::lra_poly_wf(crate::lra_rqc_philly::lra_poly_view(*p)),
    ensures
        out.is_some() ==> crate::compiler::env_rat_wf(out.unwrap().coeffs@),
        out.is_some() ==> forall|z: real| #[trigger]
            crate::compiler::lra_real_poly_eval(crate::lra_rqc_philly::lra_poly_view(*p), Seq::empty().push(z))
                == Some(nra_eval_poly_spec(out.unwrap().coeffs@, z)),
{
    use crate::formula::Poly;
    let mut work:Vec<UnivariateWork> =Vec::new();
    let mut vals:Vec<UniPolyRat> =Vec::new();
    let ghost mut ast:Seq<Poly> =Seq::empty();
    let first=UnivariateWork::Visit(p);
    let ghost source=Seq::empty().push(*p);
    proof { lemma_univariate_enqueue(work@,first,ast); }
    work.push(first);
    while work.len()>0
        invariant
            univariate_values_refine(vals@,ast),
            univariate_work_wf(work@),
            univariate_pending(work@,ast)==Some(source),
            source==Seq::empty().push(*p),
        decreases univariate_work_size(work@),
    {
        let ghost prior_work=work@;
        let item=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior_work =~= rest.push(item));
            lemma_univariate_enqueue(rest,item,ast);
        }
        let (val,Ghost(syntax))=match item {
            UnivariateWork::Visit(q)=>match q {
                Poly::Const(x)=>(univariate_constant(x),Ghost(*q)),
                Poly::Var(0)=>(univariate_variable(),Ghost(*q)),
                Poly::Var(_)=>return None,
                Poly::Add(a,b) | Poly::Sub(a,b) | Poly::Mul(a,b)=>{
                    let op=match q {
                        Poly::Add(_,_)=>UnivariateBinary::Add,
                        Poly::Sub(_,_)=>UnivariateBinary::Sub,
                        _=>UnivariateBinary::Mul,
                    };
                    let combine=UnivariateWork::Combine(op);
                    let left=UnivariateWork::Visit(&**a);
                    let right=UnivariateWork::Visit(&**b);
                    proof {
                        let after_join=rest.push(combine);
                        let after_right=after_join.push(right);
                        lemma_univariate_enqueue(rest,combine,ast.push(**a).push(**b));
                        lemma_univariate_enqueue(after_join,right,ast.push(**a));
                        lemma_univariate_enqueue(after_right,left,ast);
                        assert(ast.push(**a).push(**b).drop_last().drop_last() =~= ast);
                        assert(ast.push(**a).push(**b)[ast.len() as int]==**a);
                        assert(univariate_join(op,**a,**b)==*q);
                    }
                    work.push(combine);
                    work.push(right);
                    work.push(left);
                    continue;
                },
            },
            UnivariateWork::Combine(op)=>{
                let ghost old_vals=vals@;
                let ghost right_source=ast.last();
                let ghost left_source=ast[ast.len() as int-2];
                let right=vals.pop().unwrap();
                let left=vals.pop().unwrap();
                proof {
                    lemma_univariate_result_pop(old_vals,ast);
                    lemma_univariate_result_pop(old_vals.drop_last(),ast.drop_last());
                    assert(ast.drop_last().last()==left_source);
                    ast=ast.drop_last().drop_last();
                }
                (univariate_combine(op,left,right,Ghost((left_source,right_source)))?,
                    Ghost(univariate_join(op,left_source,right_source)))
            },
        };
        proof {
            lemma_univariate_result_push(vals@,ast,val,syntax);
            ast=ast.push(syntax);
        }
        vals.push(val);
    }
    assert(ast==source && vals@.len()==1);
    let out=vals.pop().unwrap();
    proof {
        assert(univariate_refines(out,*p));
        assert forall|z:real| #[trigger] univariate_expression(*p,z)==Some(nra_eval_poly_spec(out.coeffs@,z)) by {
            assert(univariate_expression(*p,z).is_some());
            assert(nra_eval_poly_spec(out.coeffs@,z)==univariate_expression(*p,z).unwrap());
        }
    }
    Some(out)
}

fn checked_rat_div(p: &ExactRat, q: &ExactRat) -> (out: ExactRat)
    requires p.wf(), q.wf(), real_value(*q) != 0real,
    ensures out.wf(), real_value(*p) == real_value(*q) * real_value(out),
{
    proof { lemma_affine_rat_zero(*q); }
    let out = p.div_checked(q).unwrap();
    proof {
        let n = p.view_rat();
        assert(lra_rat_value(rat_neg(n)) == -real_value(*p)) by (nonlinear_arith)
            requires p.wf(), n == p.view_rat();
        assert(out.view_rat().0*q.view_rat().0*n.1 == -rat_neg(n).0*q.view_rat().1*out.view_rat().1);
        lemma_affine_rat_root(rat_neg(n),q.view_rat(),out.view_rat());
    }
    out
}

spec fn division_coefficient(p: Seq<ExactRat>, q: Seq<ExactRat>, factor: ExactRat, i: int) -> real {
    let d = p.len()-q.len();
    if i < d { real_value(p[i]) }
    else { real_value(p[i]) - real_value(factor) * real_value(q[i-d]) }
}

#[verifier::spinoff_prover]
fn checked_division_coefficient(p: &UniPolyRat, q: &UniPolyRat, factor: &ExactRat, i: usize)
    -> (out: ExactRat)
    requires
        trimmed_wf(p.coeffs@), trimmed_wf(q.coeffs@), 1 <= q.coeffs@.len() <= p.coeffs@.len(),
        i < p.coeffs@.len(), factor.wf(),
    ensures out.wf(), real_value(out) == division_coefficient(p.coeffs@,q.coeffs@,*factor,i as int),
{
    let delta = p.coeffs.len()-q.coeffs.len();
    let x = &p.coeffs[i];
    if i < delta {
        x.clone_rat()
    } else {
        let y = &q.coeffs[i-delta];
        let mul = factor.mul(y);
        let c = x.sub(&mul);
        proof { lemma_real_product(*factor,*y,mul); lemma_real_subtraction(*x,mul,c); }
        c
    }
}

#[verifier::spinoff_prover]
proof fn lemma_division_step_eval(raw: Seq<ExactRat>, p: Seq<ExactRat>, q: Seq<ExactRat>,
    zero: ExactRat, factor: ExactRat, z: real)
    requires raw.len() == p.len(), 1 <= q.len() <= p.len(), real_value(zero) == 0real,
        forall|i: int| 0 <= i < raw.len() ==> #[trigger] real_value(raw[i]) == division_coefficient(p,q,factor,i),
    ensures nra_eval_poly_spec(raw,z) + (real_power(z,(p.len()-q.len()) as nat)*real_value(factor))
        * nra_eval_poly_spec(q,z) == nra_eval_poly_spec(p,z),
{
    let delta = (p.len()-q.len()) as nat;
    let padded = shifted_coeffs(q,zero,delta);
    let b = real_value(factor);
    assert forall|i: int| 0 <= i < raw.len() implies #[trigger] real_value(raw[i]) ==
        1real*real_value(p[i])-b*real_value(padded[i]) by {
            assert(real_value(raw[i]) == division_coefficient(p,q,factor,i));
            if i < delta {
                assert(padded[i] == zero);
                assert(b*real_value(zero) == 0real) by (nonlinear_arith) requires real_value(zero) == 0real;
            } else {
                assert(padded[i] == q[i-delta]);
            }
        }
    lemma_shifted_eval(q,zero,delta,z);
    lemma_eval_linear_combination(raw,p,padded,1real,b,z);
    lemma_real_exchange(b,real_power(z,delta),nra_eval_poly_spec(q,z));
    lemma_real_associate(real_power(z,delta),b,nra_eval_poly_spec(q,z));
}

#[verifier::spinoff_prover]
fn checked_polynomial_division_step(p: &UniPolyRat, q: &UniPolyRat) -> (out: (UniPolyRat, ExactRat))
    requires trimmed_wf(p.coeffs@), trimmed_wf(q.coeffs@), 1 <= q.coeffs@.len() <= p.coeffs@.len(),
    ensures
        trimmed_wf(out.0.coeffs@), out.0.coeffs@.len() < p.coeffs@.len(), out.1.wf(),
        forall|z: real| #[trigger] nra_eval_poly_spec(out.0.coeffs@,z) +
            (real_power(z,(p.coeffs@.len()-q.coeffs@.len()) as nat)*real_value(out.1))
            * nra_eval_poly_spec(q.coeffs@,z) == nra_eval_poly_spec(p.coeffs@,z),
{
    let a = &p.coeffs[p.coeffs.len()-1];
    let b = &q.coeffs[q.coeffs.len()-1];
    assert(*a == p.coeffs@.last() && *b == q.coeffs@.last());
    let f = checked_rat_div(a,b);
    let mut coeffs = Vec::with_capacity(p.coeffs.len());
    let mut i = 0;
    while i < p.coeffs.len()
        invariant
            trimmed_wf(p.coeffs@), trimmed_wf(q.coeffs@), 1 <= q.coeffs@.len() <= p.coeffs@.len(),
            0 <= i <= p.coeffs@.len(), coeffs@.len() == i,
            root_values_wf(coeffs@), f.wf(),
            forall|j: int| 0 <= j < i ==> #[trigger] real_value(coeffs@[j]) == division_coefficient(p.coeffs@,q.coeffs@,f,j),
        decreases p.coeffs@.len() - i,
    {
        coeffs.push(checked_division_coefficient(p,q,&f,i));
        i += 1;
    }
    proof {
        let k = coeffs@.len() as int - 1;
        assert(coeffs@.last() == coeffs@[k]);
        assert(p.coeffs@[k] == *a);
        assert(q.coeffs@[k-(p.coeffs@.len()-q.coeffs@.len())] == *b);
        let x = real_value(*a);
        let y = real_value(*b);
        let v = real_value(f);
        assert(real_value(coeffs@.last()) == x-v*y);
        assert(x-v*y == 0real) by (nonlinear_arith) requires x == y*v;
    }
    let ghost raw = coeffs@;
    checked_trim_coefficients(&mut coeffs);
    assert(coeffs@.len() < raw.len()) by {
        if coeffs@.len() == raw.len() {
            assert(coeffs@ =~= raw);
            assert(false);
        }
    }
    proof {
        let zero = ExactRat::Small { num: 0, den: 1 };
        lemma_affine_rat_zero(zero);
        assert forall|z: real| #[trigger] nra_eval_poly_spec(coeffs@,z) +
            (real_power(z,(p.coeffs@.len()-q.coeffs@.len()) as nat)*real_value(f))
            * nra_eval_poly_spec(q.coeffs@,z) == nra_eval_poly_spec(p.coeffs@,z) by {
                lemma_division_step_eval(raw,p.coeffs@,q.coeffs@,zero,f,z);
                assert(nra_eval_poly_spec(coeffs@,z) == nra_eval_poly_spec(raw,z));
            }
    }
    (UniPolyRat { coeffs },f)
}

proof fn lemma_division_update(orig: real, r: real, q: real, d: real, rr: real, qq: real, step: real)
    requires orig == r+q*d, rr+step*d == r, qq == q+step,
    ensures rr+qq*d == orig,
{
    lemma_real_distributive(d,q,step);
    assert(d*q == q*d && d*step == step*d) by (nonlinear_arith);
    assert(rr+qq*d == orig);
}

#[verifier::spinoff_prover]
fn checked_euclidean_division(poly: &UniPolyRat, divisor: &UniPolyRat) -> (out: (UniPolyRat,UniPolyRat))
    requires root_values_wf(poly.coeffs@), trimmed_wf(divisor.coeffs@), divisor.coeffs@.len() > 0,
    ensures
        trimmed_wf(out.0.coeffs@), trimmed_wf(out.1.coeffs@),
        out.1.coeffs@.len() < divisor.coeffs@.len(),
        forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
            nra_eval_poly_spec(out.1.coeffs@,z) +
            nra_eval_poly_spec(out.0.coeffs@,z)*nra_eval_poly_spec(divisor.coeffs@,z),
{
    let mut rem = checked_trim_poly(poly);
    let mut coeffs = Vec::new();
    if rem.coeffs.len() < divisor.coeffs.len() {
        let q = UniPolyRat { coeffs };
        proof {
            assert forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
                nra_eval_poly_spec(rem.coeffs@,z) +
                nra_eval_poly_spec(q.coeffs@,z)*nra_eval_poly_spec(divisor.coeffs@,z) by {
                    assert(nra_eval_poly_spec(q.coeffs@,z) == 0real);
                }
        }
        return (q,rem);
    }
    let size = rem.coeffs.len() - divisor.coeffs.len() + 1;
    coeffs = Vec::with_capacity(size);
    let mut i = 0;
    while i < size
        invariant
            i <= size, coeffs@.len() == i, root_values_wf(coeffs@),
            forall|k: int| 0 <= k < i ==> #[trigger] real_value(coeffs@[k]) == 0real,
        decreases size-i,
    {
        let zero = ExactRat::zero();
        proof { lemma_affine_rat_zero(zero); }
        coeffs.push(zero);
        i += 1;
    }
    proof {
        lemma_zero_tail(coeffs@);
        assert forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
            nra_eval_poly_spec(rem.coeffs@,z) +
            nra_eval_poly_spec(coeffs@,z)*nra_eval_poly_spec(divisor.coeffs@,z) by {
                assert(nra_eval_poly_spec(coeffs@,z) == 0real);
            }
    }
    while rem.coeffs.len() >= divisor.coeffs.len()
        invariant
            trimmed_wf(rem.coeffs@), trimmed_wf(divisor.coeffs@), divisor.coeffs@.len() > 0,
            root_values_wf(coeffs@), coeffs@.len() == size,
            rem.coeffs@.len() + 1 <= size + divisor.coeffs@.len(),
            forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
                nra_eval_poly_spec(rem.coeffs@,z) +
                nra_eval_poly_spec(coeffs@,z)*nra_eval_poly_spec(divisor.coeffs@,z),
        decreases rem.coeffs@.len(),
    {
        let shift = rem.coeffs.len() - divisor.coeffs.len();
        let ghost prior_rem = rem;
        let ghost prior_q = coeffs@;
        let (next,f) = checked_polynomial_division_step(&rem,divisor);
        let old = &coeffs[shift];
        let val = old.add(&f);
        proof { lemma_real_sum(*old,f,val); }
        coeffs[shift] = val;
        rem=next;
        proof {
            assert(coeffs@ =~= prior_q.update(shift as int,val));
            assert forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
                nra_eval_poly_spec(rem.coeffs@,z) +
                nra_eval_poly_spec(coeffs@,z)*nra_eval_poly_spec(divisor.coeffs@,z) by {
                    lemma_update_eval(prior_q,shift as int,val,z,real_value(f));
                    let p = nra_eval_poly_spec(poly.coeffs@,z);
                    let a = nra_eval_poly_spec(prior_rem.coeffs@,z);
                    let b = nra_eval_poly_spec(prior_q,z);
                    let d = nra_eval_poly_spec(divisor.coeffs@,z);
                    let a1 = nra_eval_poly_spec(rem.coeffs@,z);
                    let b1 = nra_eval_poly_spec(coeffs@,z);
                    let s = real_power(z,shift as nat)*real_value(f);
                    assert(a1+s*d == a);
                    lemma_division_update(p,a,b,d,a1,b1,s);
                }
        }
    }
    let ghost before = coeffs@;
    checked_trim_coefficients(&mut coeffs);
    assert forall|z: real| #[trigger] nra_eval_poly_spec(poly.coeffs@,z) ==
        nra_eval_poly_spec(rem.coeffs@,z) +
        nra_eval_poly_spec(coeffs@,z)*nra_eval_poly_spec(divisor.coeffs@,z) by {
            assert(nra_eval_poly_spec(coeffs@,z) == nra_eval_poly_spec(before,z));
        }
    (UniPolyRat { coeffs },rem)
}

/// Runtime well-formedness check verifying every coefficient in the formula.
pub fn bool_nra_is_wf(phi: &BoolNRA) -> (b: bool)
    ensures
        b == bool_nra_wf_spec(*phi),
{
    phi.is_wf()
}

// If all nonzero terms have the same coefficient sign and degree parity,
// their values have the same sign at every nonzero point.
spec fn coefficient_sign_profile(coeffs: Seq<ExactRat>, sign: Sign3, parity: int) -> bool {
    forall|i: int| 0 <= i < coeffs.len() && #[trigger] real_value(coeffs[i]) != 0real ==>
        real_sign(real_value(coeffs[i])) == sign && i % 2 == parity
}

spec fn profiled_poly(coeffs: Seq<ExactRat>) -> bool {
    exists|sign: Sign3, parity: int| #[trigger] coefficient_sign_profile(coeffs, sign, parity)
        && sign != Sign3::Zero && 0 <= parity < 2
}

fn has_coefficient_sign_profile(coeffs: &[ExactRat]) -> (ok: bool)
    requires root_values_wf(coeffs@),
    ensures ok ==> profiled_poly(coeffs@),
{
    let mut sign = Sign3::Zero;
    let mut parity = 0usize;
    let mut i = 0;
    while i < coeffs.len()
        invariant i <= coeffs@.len(), root_values_wf(coeffs@), parity < 2,
            coefficient_sign_profile(coeffs@.take(i as int), sign, parity as int),
        decreases coeffs@.len() - i,
    {
        let ghost prior_sign = sign;
        let ghost prior_parity = parity;
        let c = real_sign_of_rat(&coeffs[i]);
        if !matches!(c, Sign3::Zero) {
            match (sign, c) {
                (Sign3::Zero, _) => {
                    sign = c;
                    parity = i % 2;
                },
                (Sign3::Pos, Sign3::Pos) | (Sign3::Neg, Sign3::Neg) => {
                    if i % 2 != parity { return false; }
                },
                _ => return false,
            }
        }
        proof {
            let old = coeffs@.take(i as int);
            let new = coeffs@.take(i as int+1);
            assert forall|j: int| 0 <= j < new.len() && #[trigger] real_value(new[j]) != 0real
                implies real_sign(real_value(new[j])) == sign && j % 2 == parity by {
                if j < i {
                    assert(new[j] == old[j]);
                    assert(real_sign(real_value(new[j])) == prior_sign && j % 2 == prior_parity);
                    assert(prior_sign != Sign3::Zero);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(coeffs@.take(i as int) =~= coeffs@);
        if sign == Sign3::Zero {
            assert(coefficients_all_real_zero(coeffs@)) by {
                assert forall|j: int| 0 <= j < coeffs@.len()
                    implies #[trigger] real_value(coeffs@[j]) == 0real by {
                    if real_value(coeffs@[j]) != 0real {
                        assert(real_sign(real_value(coeffs@[j])) == Sign3::Zero);
                    }
                }
            };
            assert(coefficient_sign_profile(coeffs@, Sign3::Pos, 0));
        } else {
            assert(coefficient_sign_profile(coeffs@, sign, parity as int));
        }
    }
    true
}

spec fn coefficients_all_real_zero(coeffs: Seq<ExactRat>) -> bool {
    forall|i: int| 0 <= i < coeffs.len() ==> #[trigger] real_value(coeffs[i]) == 0real
}

spec fn expected_profile_sign(sign: Sign3, parity: int, negative: bool) -> Sign3 {
    if negative && parity == 1 { neg_sign_spec(sign) } else { sign }
}

#[verifier::spinoff_prover]
proof fn lemma_profile_sign(coeffs: Seq<ExactRat>, sign: Sign3, parity: int, z: real)
    requires
        sign != Sign3::Zero, 0 <= parity < 2, z != 0real,
        coefficient_sign_profile(coeffs, sign, parity),
    ensures
        real_sign(nra_eval_poly_spec(coeffs, z)) ==
            if coefficients_all_real_zero(coeffs) { Sign3::Zero }
            else { expected_profile_sign(sign, parity, z < 0real) },
    decreases coeffs.len(),
{
    if coeffs.len() > 0 {
        let tail = coeffs.drop_first();
        let k = 1 - parity;
        assert forall|i: int| 0 <= i < tail.len() && #[trigger] real_value(tail[i]) != 0real
            implies real_sign(real_value(tail[i])) == sign && i % 2 == k by {
            assert(tail[i] == coeffs[i+1]);
            assert((i+1) % 2 == parity);
            assert(i % 2 == 1 - parity) by (nonlinear_arith)
                requires i >= 0, (i+1) % 2 == parity, 0 <= parity < 2;
        }
        lemma_profile_sign(tail,sign,k,z);
        let x = real_value(coeffs[0]);
        let y = z * nra_eval_poly_spec(tail,z);
        let target = expected_profile_sign(sign,parity,z < 0real);
        lemma_sign_real_product(z,nra_eval_poly_spec(tail,z));
        assert(real_sign(y) == if coefficients_all_real_zero(tail) { Sign3::Zero } else { target });
        assert(real_sign(x) == Sign3::Zero || real_sign(x) == target);
        assert(coefficients_all_real_zero(coeffs) == (x == 0real && coefficients_all_real_zero(tail))) by {
            if coefficients_all_real_zero(coeffs) {
                assert forall|i: int| 0 <= i < tail.len() implies #[trigger] real_value(tail[i]) == 0real by {
                    assert(tail[i] == coeffs[i+1]);
                }
            }
            if x == 0real && coefficients_all_real_zero(tail) {
                assert forall|i: int| 0 <= i < coeffs.len() implies #[trigger] real_value(coeffs[i]) == 0real by {
                    if i > 0 { assert(coeffs[i] == tail[i-1]); }
                }
            }
        };
        if target == Sign3::Pos {
            assert(x + y > 0real <==> (x != 0real || y != 0real));
        } else {
            assert(x + y < 0real <==> (x != 0real || y != 0real));
        }
        assert(nra_eval_poly_spec(coeffs,z) == x + y);
    }
}

spec fn profiled_formula(phi: BoolNRA) -> bool
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) => true,
        BoolNRA::Atom { poly, .. } => profiled_poly(poly.coeffs@),
        BoolNRA::Neg(p) => profiled_formula(*p),
        BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => profiled_formula(*p) && profiled_formula(*q),
    }
}

spec fn pending_profiles(nodes: Seq<&BoolNRA>) -> bool
    decreases nodes.len(),
{
    nodes.len() == 0 || (profiled_formula(*nodes.last()) && pending_profiles(nodes.drop_last()))
}

proof fn lemma_push_pending_profile(nodes: Seq<&BoolNRA>, node: &BoolNRA)
    ensures pending_profiles(nodes.push(node)) == (pending_profiles(nodes) && profiled_formula(*node)),
{
    assert(nodes.push(node).drop_last() =~= nodes && nodes.push(node).last() == node);
}

#[verifier::spinoff_prover]
fn has_coefficient_profiles(phi: &BoolNRA) -> (ok: bool)
    requires bool_nra_wf_spec(*phi),
    ensures ok ==> profiled_formula(*phi),
{
    let mut pending = Vec::new();
    pending.push(phi);
    proof {
        pending_nra_wf_push(Seq::empty(),phi);
        lemma_push_pending_profile(Seq::empty(),phi);
    }
    while pending.len() > 0
        invariant pending_nra_wf(pending@), pending_profiles(pending@) == profiled_formula(*phi),
        decreases pending_nra_weight(pending@),
    {
        let ghost before = pending@;
        let node = pending.pop().unwrap();
        assert(pending_profiles(before) == (pending_profiles(pending@) && profiled_formula(*node)));
        match node {
            BoolNRA::Guard(_) => {},
            BoolNRA::Atom { poly, .. } => {
                if !has_coefficient_sign_profile(poly.coeffs.as_slice()) { return false; }
            },
            BoolNRA::Neg(p) => {
                proof { pending_nra_wf_push(pending@,p); lemma_push_pending_profile(pending@,p); }
                pending.push(p);
            },
            BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => {
                proof { pending_nra_wf_push(pending@,q); lemma_push_pending_profile(pending@,q); }
                pending.push(q);
                proof { pending_nra_wf_push(pending@,p); lemma_push_pending_profile(pending@,p); }
                pending.push(p);
            },
        }
    }
    true
}

#[verifier::spinoff_prover]
proof fn lemma_profiled_formula_sign(phi: BoolNRA, z: real, w: real)
    requires profiled_formula(phi), real_sign(z) == real_sign(w),
    ensures bool_nra_eval_spec(phi,z) == bool_nra_eval_spec(phi,w),
    decreases phi,
{
    if z == 0real {
        assert(w == z);
        return;
    }
    match phi {
        BoolNRA::Guard(_) => {},
        BoolNRA::Atom { poly, op: _ } => {
            let (sign, parity) = choose|sign: Sign3, parity: int|
                #[trigger] coefficient_sign_profile(poly.coeffs@,sign,parity)
                && sign != Sign3::Zero && 0 <= parity < 2;
            lemma_profile_sign(poly.coeffs@,sign,parity,z);
            lemma_profile_sign(poly.coeffs@,sign,parity,w);
            assert((z < 0real) == (w < 0real));
        },
        BoolNRA::Neg(p) => lemma_profiled_formula_sign(*p,z,w),
        BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => {
            lemma_profiled_formula_sign(*p,z,w);
            lemma_profiled_formula_sign(*q,z,w);
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_quadratic_value(coeffs: Seq<ExactRat>, z: real)
    requires coeffs.len() == 3,
    ensures nra_eval_poly_spec(coeffs,z) ==
        real_value(coeffs[0]) + real_value(coeffs[1])*z + real_value(coeffs[2])*z*z,
{
    let t = coeffs.drop_first();
    let u = t.drop_first();
    assert(t.len() == 2 && u.len() == 1 && u.drop_first().len() == 0);
    assert(t[0] == coeffs[1] && u[0] == coeffs[2]);
    assert(nra_eval_poly_spec(u.drop_first(),z) == 0real);
    assert(nra_eval_poly_spec(u,z) == real_value(coeffs[2]));
    assert(nra_eval_poly_spec(t,z) == real_value(coeffs[1]) + z*real_value(coeffs[2]));
    let a = real_value(coeffs[2]);
    let b = real_value(coeffs[1]);
    let c = real_value(coeffs[0]);
    assert(c+z*(b+z*a) == c+b*z+a*z*z) by (nonlinear_arith);
}

#[verifier::spinoff_prover]
proof fn lemma_quadratic_completed_square(coeffs: Seq<ExactRat>, z: real, d: real)
    requires coeffs.len() == 3,
        d == real_value(coeffs[1])*real_value(coeffs[1])
            - 4real*real_value(coeffs[2])*real_value(coeffs[0]),
    ensures
        4real * real_value(coeffs[2]) * nra_eval_poly_spec(coeffs,z) ==
        (2real*real_value(coeffs[2])*z + real_value(coeffs[1]))
            *(2real*real_value(coeffs[2])*z + real_value(coeffs[1])) - d,
{
    lemma_quadratic_value(coeffs,z);
    let a = real_value(coeffs[2]);
    let b = real_value(coeffs[1]);
    let c = real_value(coeffs[0]);
    assert(4real*a*(c+b*z+a*z*z) == (2real*a*z+b)*(2real*a*z+b) - d)
        by (nonlinear_arith) requires d == b*b-4real*a*c;
}

// Completing the square decides a single quadratic comparison except for
// equality with a positive discriminant that has no rational square root.
#[verifier::spinoff_prover]
#[allow(non_shorthand_field_patterns)] // Verus expands the shorthand in the let-else pattern.
fn try_decide_quadratic_by_discriminant(phi: &BoolNRA) -> (answer: Option<bool>)
    requires bool_nra_wf_spec(*phi),
    ensures answer.is_some() ==> answer.unwrap() == nra_decide_1_spec(*phi),
{
    let BoolNRA::Atom { poly, op } = phi else { return None; };
    if poly.coeffs.len() != 3 { return None; }
    let a = &poly.coeffs[2];
    let b = &poly.coeffs[1];
    let c = &poly.coeffs[0];
    let leading = real_sign_of_rat(a);
    if matches!(leading, Sign3::Zero) { return None; }
    let four = ExactRat::from_i64(4);
    let bb = b.mul(b);
    let fa = four.mul(a);
    let fac = fa.mul(c);
    let d = bb.sub(&fac);
    let sign_d = real_sign_of_rat(&d);
    proof {
        lemma_real_product(*b,*b,bb);
        lemma_real_product(four,*a,fa);
        lemma_real_product(fa,*c,fac);
        lemma_real_subtraction(bb,fac,d);
        let va = real_value(*a);
        let vb = real_value(*b);
        let vc = real_value(*c);
        let vf = real_value(four);
        assert(vf == lra_rat_value((4int,1int)));
        assert(lra_rat_value((4int,1int)) == 4real) by (nonlinear_arith);
        assert(real_value(d) == vb*vb-4real*va*vc) by (nonlinear_arith)
            requires vf == 4real, real_value(bb) == vb*vb, real_value(fa) == vf*va,
                real_value(fac) == real_value(fa)*vc, real_value(d) == real_value(bb)-real_value(fac);
    }
    if matches!(sign_d, Sign3::Pos) {
        if matches!(op, CmpOp::Eq) {
            let _root = d.exact_sqrt()?;
            proof {
                assert(rat_eq(d.view_rat(),rat_mul(_root.view_rat(),_root.view_rat())));
                lemma_real_product(_root,_root,d);
                let av = real_value(*a);
                let bv = real_value(*b);
                let sv = real_value(_root);
                let dv = real_value(d);
                let witness = (sv-bv)/(2real*av);
                lemma_quadratic_completed_square(poly.coeffs@,witness,dv);
                let f = nra_eval_poly_spec(poly.coeffs@,witness);
                let t = 2real*av*witness+bv;
                assert(f == 0real) by (nonlinear_arith)
                    requires av != 0real, sv*sv == dv, witness == (sv-bv)/(2real*av),
                        t == 2real*av*witness+bv, 4real*av*f == t*t-dv;
                assert(bool_nra_eval_spec(*phi,witness));
            }
            return Some(true);
        }
        proof {
            let cs = poly.coeffs@;
            let av = real_value(*a);
            let bv = real_value(*b);
            let dv = real_value(d);
            let vertex = -bv / (2real*av);
            let outside = (dv + 1real - bv) / (2real*av);
            lemma_quadratic_completed_square(cs,vertex,dv);
            lemma_quadratic_completed_square(cs,outside,dv);
            let fv = nra_eval_poly_spec(cs,vertex);
            let fo = nra_eval_poly_spec(cs,outside);
            assert(4real*av*fv == -dv && 4real*av*fo == (dv+1real)*(dv+1real)-dv)
                by (nonlinear_arith) requires av != 0real, vertex == -bv/(2real*av),
                    outside == (dv+1real-bv)/(2real*av),
                    4real*av*fv == (2real*av*vertex+bv)*(2real*av*vertex+bv)-dv,
                    4real*av*fo == (2real*av*outside+bv)*(2real*av*outside+bv)-dv;
            assert(real_sign(fv) == neg_sign_spec(leading) && real_sign(fo) == leading)
                by (nonlinear_arith) requires av != 0real, dv > 0real, leading == real_sign(av),
                    4real*av*fv == -dv, 4real*av*fo == (dv+1real)*(dv+1real)-dv;
            assert(bool_nra_eval_spec(*phi,vertex) || bool_nra_eval_spec(*phi,outside));
        }
        return Some(true);
    }
    let leading_satisfies = cmp_holds_sign(*op,leading);
    let has_double_root = matches!(sign_d, Sign3::Zero);
    let zero_satisfies = has_double_root && cmp_holds_sign(*op,Sign3::Zero);
    proof {
        let cs = poly.coeffs@;
        let av = real_value(*a);
        let bv = real_value(*b);
        let dv = real_value(d);
        assert(av != 0real && dv <= 0real && has_double_root == (dv == 0real));
        assert forall|z: real| #[trigger] bool_nra_eval_spec(*phi,z) implies
            leading_satisfies || zero_satisfies by {
            lemma_quadratic_completed_square(cs,z,dv);
            let f = nra_eval_poly_spec(cs,z);
            let t = 2real*av*z+bv;
            assert(4real*av*f >= 0real && (f == 0real ==> dv == 0real))
                by (nonlinear_arith) requires 4real*av*f == t*t-dv, dv <= 0real;
            assert(real_sign(f) == Sign3::Zero || real_sign(f) == leading)
                by (nonlinear_arith) requires av != 0real, 4real*av*f >= 0real, leading == real_sign(av);
        }
        let vertex = -bv / (2real*av);
        let sample = vertex + 1real;
        if zero_satisfies {
            lemma_quadratic_completed_square(cs,vertex,dv);
            let f = nra_eval_poly_spec(cs,vertex);
            assert(f == 0real) by (nonlinear_arith)
                requires av != 0real, vertex == -bv/(2real*av), dv == 0real,
                    4real*av*f == (2real*av*vertex+bv)*(2real*av*vertex+bv)-dv;
            assert(bool_nra_eval_spec(*phi,vertex));
        }
        if leading_satisfies {
            lemma_quadratic_completed_square(cs,sample,dv);
            let f = nra_eval_poly_spec(cs,sample);
            assert(real_sign(f) == leading)
                by (nonlinear_arith) requires av != 0real, sample == vertex+1real,
                vertex == -bv/(2real*av), dv <= 0real, leading == real_sign(av),
                4real*av*f == (2real*av*sample+bv)*(2real*av*sample+bv)-dv;
            assert(bool_nra_eval_spec(*phi,sample));
        }
        if nra_decide_1_spec(*phi) {
            let z = choose|z: real| bool_nra_eval_spec(*phi,z);
            assert(leading_satisfies || zero_satisfies);
        }
    }
    Some(leading_satisfies || zero_satisfies)
}

/// Complete 1D real-algebraic decision procedure (`CRV.nraDecide1`, `CRV.nraDecide1_sound`).
#[verifier::spinoff_prover]
pub fn nra_decide_1(phi: &BoolNRA) -> (res: Result<bool, NraEvalError>)
    ensures
        bool_nra_wf_spec(*phi) ==> res == Ok(nra_decide_1_spec(*phi)),
{
    if !bool_nra_is_wf(phi) {
        return Err(NraEvalError::Compile(CompileError::MalformedInterval));
    }
    if let Some(decided) = try_decide_affine_nra(phi) {
        return Ok(decided);
    }
    if crate::nra_interval_filter::has_tail_witness(phi) {
        return Ok(true);
    }
    let mut trial = 0usize;
    while trial < 3
        invariant
            trial <= 3, bool_nra_wf_spec(*phi),
            trial > 0 ==> !bool_nra_eval_spec(*phi, 0real),
            trial > 1 ==> !bool_nra_eval_spec(*phi, 1real),
            trial > 2 ==> !bool_nra_eval_spec(*phi, -1real),
        decreases 3 - trial,
    {
        let witness = match trial {
            0 => ExactRat::zero(),
            1 => ExactRat::one(),
            _ => ExactRat::from_i64(-1),
        };
        proof {
            let n = if trial == 0 { 0int } else if trial == 1 { 1int } else { -1int };
            assert(real_value(witness) == n as real) by (nonlinear_arith)
                requires witness.view_rat() == (n,1int);
        }
        if phi.eval_rat_wf(&witness) {
            assert(nra_decide_1_spec(*phi));
            return Ok(true);
        }
        trial += 1;
    }
    if let Some(decided) = try_decide_quadratic_by_discriminant(phi) {
        return Ok(decided);
    }
    if has_coefficient_profiles(phi) {
        proof {
            if nra_decide_1_spec(*phi) {
                let z = choose|z: real| bool_nra_eval_spec(*phi,z);
                let witness = if z == 0real { 0real } else if z > 0real { 1real } else { -1real };
                lemma_profiled_formula_sign(*phi,z,witness);
                assert(!bool_nra_eval_spec(*phi,witness));
                assert(false);
            }
        }
        return Ok(false);
    }
    proof {
        if bool_nra_linear_spec(*phi) { lemma_linear_is_affine(*phi); }
    }
    decide_sturm_residual(phi)
}

#[verifier::external_body]
pub(crate) fn decide_sturm_residual(phi: &BoolNRA) -> (res: Result<bool, NraEvalError>)
    requires
        bool_nra_wf_spec(*phi),
        !bool_nra_linear_spec(*phi),
        !bool_nra_eval_spec(*phi, 0real),
        !bool_nra_eval_spec(*phi, 1real),
        !bool_nra_eval_spec(*phi, -1real),
        !crate::nra_interval_filter::tail_sign_spec(*phi, true),
        !crate::nra_interval_filter::tail_sign_spec(*phi, false),
    ensures res == Ok(nra_decide_1_spec(*phi)),
{
    nra_decide_1_sturm(phi).ok_or(NraEvalError::Compile(CompileError::MalformedInterval))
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
    checked_trim_coefficients(coeffs)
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
        checked_trim_poly(self)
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
        checked_normalize(self).0
    }

    pub fn monic(&self) -> Self {
        if !self.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs], &[]);
        }
        checked_monic(self)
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
        checked_combine_polynomials(self, rhs, false)
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        if !self.is_wf() || !rhs.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs, &rhs.coeffs], &[]);
        }
        checked_combine_polynomials(self, rhs, true)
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
        checked_product_polynomials(self, rhs).expect("polynomial degree overflow")
    }

    pub fn deriv(&self) -> Self {
        if !self.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs], &[]);
        }
        checked_derivative(self)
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
        let d = checked_trim_poly(divisor);
        assert!(!d.coeffs.is_empty(), "polynomial division by zero");
        checked_euclidean_division(self,&d)
    }

    /// Synthetic division of `self` by `(z - r)` assuming `r` is a root.
    pub fn div_linear_factor(&self, r: &ExactRat) -> Self {
        if !self.is_wf() || !exact_rat_is_wf(r) {
            return Self::poison_from_slices(&[&self.coeffs], &[r]);
        }
        checked_div_linear(self,r)
    }

    /// Denominator-free iterated signed pseudo-remainder `(r, k)` of `self` modulo `divisor`
    /// (`CRV.signedPseudoRemQ`), normalizing intermediate steps by positive content scale
    /// so signs and root-sign identities are preserved without coefficient blowup.
    pub fn signed_pseudo_rem(&self, divisor: &Self) -> (Self, usize) {
        if !self.is_wf() || !divisor.is_wf() {
            return (Self::poison_from_slices(&[&self.coeffs, &divisor.coeffs], &[]), 0);
        }
        let qt = checked_trim_poly(divisor);
        if qt.coeffs.len() < 2 {
            return (self.trim(), 0);
        }
        checked_signed_pseudo_rem(self, &qt)
    }

    /// Positive-scaled negated Euclidean remainder `-(self mod divisor)` for Sturm chains.
    pub fn sturm_neg_rem(&self, divisor: &Self) -> Self {
        if !self.is_wf() || !divisor.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs, &divisor.coeffs], &[]);
        }
        let qt = checked_trim_poly(divisor);
        if qt.coeffs.len() < 2 {
            return Self::zero();
        }
        checked_sturm_neg_remainder(self,&qt)
    }

    /// Canonical monic polynomial GCD over `ℚ[z]`.
    pub fn gcd(&self, other: &Self) -> Self {
        if !self.is_wf() || !other.is_wf() {
            return Self::poison_from_slices(&[&self.coeffs, &other.coeffs], &[]);
        }
        checked_gcd(self,other)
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
        checked_sturm_chain(self).0
    }
}

/// Number of sign variations in a Sturm sequence evaluated at `x` (dropping zeros).
/// Returns `None` if `!exact_rat_is_wf(x)` or any polynomial/evaluation is not well-formed.
pub fn sturm_variations(chain: &[UniPolyRat], x: &ExactRat) -> Option<usize> {
    checked_sturm_variations(chain, x)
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
                match checked_refine_bracket(&iso.sqfree,&iso.lo,&iso.hi) {
                    BracketRefinement::Exact(root) => Some(AlgebraicRoot::Exact(root)),
                    BracketRefinement::KeepLeft(mid) => {
                        iso.hi = mid;
                        None
                    },
                    BracketRefinement::KeepRight(mid) => {
                        iso.lo = mid;
                        None
                    },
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
    let (mut sq, mut exact_roots) = peel_small_exact_roots(trimmed.square_free_part());

    let mut isolated: Vec<AlgebraicRoot> = Vec::new();
    while sq.degree() >= 1 {
        if sq.degree() == 1 {
            let r = checked_linear_exact_root(&sq);
            exact_roots.push(r);
            break;
        }
        let (lo, hi) = checked_root_search_bounds(&sq);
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
            match checked_sturm_bisect(&sq,&chain,&a,&b)? {
                SturmStep::MidpointRoot(mid) => {
                    found_hit = Some(mid);
                    break;
                },
                SturmStep::Bisect(mid,v_m) => {
                    stack.push((mid.clone(), b, v_m, v_b));
                    stack.push((a, mid, v_a, v_m));
                },
            }
        }

        if let Some(hit) = found_hit {
            exact_roots.push(hit.clone());
            sq = checked_peel_root(&sq, &hit);
        } else {
            isolated = local_iso;
            break;
        }
    }

    // Sort & deduplicate exact roots, refine isolated roots past exact roots, and merge in order.
    let exact_roots = sort_dedup_exact_roots(exact_roots);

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

fn nra_decide_1_sturm(phi: &BoolNRA) -> Option<bool> {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tail_witness_uses_one_direction_for_the_entire_formula() {
        let c = ExactRat::from_i64;
        let atom = |coeffs: [i64; 4]| BoolNRA::Atom {
            poly: UniPolyRat { coeffs: coeffs.into_iter().map(c).collect() },
            op: CmpOp::Gt,
        };
        let positive_tail = BoolNRA::Conj(
            Box::new(atom([-100, 0, 0, 1])),
            Box::new(atom([-1000, -5, 0, 3])),
        );
        let negative_tail = BoolNRA::Conj(
            Box::new(atom([-100, 0, 0, -1])),
            Box::new(BoolNRA::Disj(
                Box::new(atom([-1000, 5, 0, -3])),
                Box::new(BoolNRA::Guard(false)),
            )),
        );
        let incompatible_tails = BoolNRA::Conj(
            Box::new(atom([-100, 0, 0, 1])),
            Box::new(atom([-100, 0, 0, -1])),
        );
        for formula in [&positive_tail, &negative_tail] {
            for z in [c(-1), c(0), c(1)] {
                assert!(!formula.eval_rat_wf(&z));
            }
            assert!(crate::nra_interval_filter::has_tail_witness(formula));
            assert_eq!(nra_decide_1(formula), Ok(true));
        }
        assert!(!crate::nra_interval_filter::has_tail_witness(&incompatible_tails));
        assert_eq!(nra_decide_1(&incompatible_tails), Ok(false));
    }

    #[test]
    fn quadratic_decision_exercises_discriminant_and_rational_roots() {
        let quadratic = |coeffs: [i64; 3], op| BoolNRA::Atom {
            poly: UniPolyRat { coeffs: coeffs.into_iter().map(ExactRat::from_i64).collect() },
            op,
        };
        for (coeffs, op, expected) in [
            ([1, -2, 2], CmpOp::Eq, false),
            ([-1, 2, -2], CmpOp::Lt, true),
            ([9, -6, 1], CmpOp::Eq, true),
            ([9, -6, 1], CmpOp::Lt, false),
            ([-9, 6, -1], CmpOp::Lt, true),
            ([-9, 6, -1], CmpOp::Gt, false),
            ([-2, 0, 1], CmpOp::Gt, true),
            ([2, 0, -1], CmpOp::Gt, true),
        ] {
            let formula = quadratic(coeffs, op);
            assert_eq!(try_decide_quadratic_by_discriminant(&formula), Some(expected));
            assert_eq!(nra_decide_1(&formula), Ok(expected));
        }
        // A noninteger rational root and a root requiring arbitrary precision both
        // use the checked path. Neither formula is true at 0, 1, or -1.
        let rational_roots = quadratic([2, -11, 12], CmpOp::Eq);
        assert_eq!(try_decide_quadratic_by_discriminant(&rational_roots), Some(true));
        let big = ExactRat::from_i128(i128::MAX);
        let big_square = big.mul(&big);
        let big_roots = BoolNRA::Atom {
            poly: UniPolyRat { coeffs: vec![big_square.neg(), ExactRat::zero(), ExactRat::one()] },
            op: CmpOp::Eq,
        };
        assert_eq!(try_decide_quadratic_by_discriminant(&big_roots), Some(true));
        assert_eq!(nra_decide_1(&big_roots), Ok(true));
        let unreduced = ExactRat::Small { num: 18, den: 8 };
        let sqrt = unreduced.exact_sqrt().unwrap();
        assert!(sqrt.eq_rat(&ExactRat::new(3, 2)));
        let two_roots = quadratic([-2, 0, 1], CmpOp::Eq);
        assert_eq!(try_decide_quadratic_by_discriminant(&two_roots), None);
        assert_eq!(nra_decide_1(&two_roots), Ok(true));
    }

    #[test]
    fn affine_boolean_cells_include_roots_open_intervals_and_tails() {
        let c = ExactRat::from_i64;
        let atom = |constant, slope, relation| BoolNRA::Atom {
            poly: UniPolyRat { coeffs: vec![c(constant), c(slope), c(0)] },
            op: relation,
        };
        let eq = atom(-2, 1, CmpOp::Eq);
        let same_eq = atom(4, -2, CmpOp::Eq);
        let strict_gap = BoolNRA::Conj(
            Box::new(atom(-2, 1, CmpOp::Gt)),
            Box::new(atom(3, -1, CmpOp::Gt)),
        );
        let neither_tail = BoolNRA::Neg(Box::new(BoolNRA::Disj(
            Box::new(atom(-2, 1, CmpOp::Lt)),
            Box::new(atom(-2, 1, CmpOp::Gt)),
        )));
        for (formula, expected) in [
            (BoolNRA::Disj(Box::new(eq), Box::new(same_eq)), true),
            (BoolNRA::Disj(Box::new(strict_gap), Box::new(BoolNRA::Guard(false))), true),
            (BoolNRA::Conj(
                Box::new(atom(-2, 1, CmpOp::Eq)),
                Box::new(atom(4, -2, CmpOp::Ne)),
            ), false),
            (neither_tail, true),
            (BoolNRA::Disj(
                Box::new(atom(1, 0, CmpOp::Le)),
                Box::new(BoolNRA::Neg(Box::new(atom(0, 0, CmpOp::Eq)))),
            ), false),
        ] {
            assert_eq!(try_decide_affine_nra(&formula), Some(expected));
            assert_eq!(nra_decide_1(&formula), Ok(expected));
        }
        let nonlinear = BoolNRA::Atom {
            poly: UniPolyRat { coeffs: vec![c(-2), c(0), c(1)] },
            op: CmpOp::Eq,
        };
        assert_eq!(try_decide_affine_nra(&nonlinear), None);
        assert_eq!(nra_decide_1(&nonlinear), Ok(true));
    }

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
}
