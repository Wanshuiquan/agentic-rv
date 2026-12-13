//! Declarative macros for iterative heap-stack `Drop`, `Debug`, `Clone`, and
//! `PartialEq`/`Eq` on deep AST enums/nodes (preserving 32,768-depth safety on
//! 2 MiB stacks without recursion), plus shared binary-search window bounds.

use crate::interval::{Interval, RightBound};
use crate::num::ExactRat;
use crate::trace::exact_rat_is_wf;

use vstd::prelude::*;

verus! {

spec fn time_partition_pred(q: ExactRat, limit: ExactRat, inclusive: bool) -> bool {
    if inclusive { crate::num::rat_le(q.view_rat(), limit.view_rat()) }
    else { crate::num::rat_lt(q.view_rat(), limit.view_rat()) }
}

proof fn lemma_time_partition_order(
    ts: Seq<ExactRat>, a: int, b: int, limit: ExactRat, inclusive: bool,
)
    requires crate::trace::monotone_times_spec(ts), 0 <= a <= b < ts.len(), limit.wf(),
        time_partition_pred(ts[b], limit, inclusive),
    ensures time_partition_pred(ts[a], limit, inclusive),
{
    let x = ts[a].view_rat();
    let y = ts[b].view_rat();
    let z = limit.view_rat();
    if inclusive {
        ExactRat::lemma_rat_le_trans(x, y, z);
    } else {
        ExactRat::lemma_rat_le_lt_trans(x, y, z);
    }
}

fn time_partition(
    ts: &[ExactRat], start: usize, end: usize, limit: &ExactRat, inclusive: bool,
) -> (cut: usize)
    requires crate::trace::monotone_times_spec(ts@), start <= end <= ts@.len(), limit.wf(),
    ensures start <= cut <= end,
        forall|j: int| start <= j < end ==> (j < cut) == time_partition_pred(#[trigger] ts@[j], *limit, inclusive),
{
    let mut lo = start;
    let mut hi = end;
    while lo < hi
        invariant
            crate::trace::monotone_times_spec(ts@), limit.wf(),
            start <= lo <= hi <= end <= ts@.len(),
            forall|j: int| start <= j < lo ==> time_partition_pred(#[trigger] ts@[j], *limit, inclusive),
            forall|j: int| hi <= j < end ==> !time_partition_pred(#[trigger] ts@[j], *limit, inclusive),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let x = &ts[mid];
        let before = if inclusive { x.le_rat(limit) } else { x.lt_rat(limit) };
        if before {
            assert forall|j: int| start <= j <= mid implies time_partition_pred(#[trigger] ts@[j], *limit, inclusive) by {
                lemma_time_partition_order(ts@, j, mid as int, *limit, inclusive);
            }
            lo = mid + 1;
        } else {
            assert forall|j: int| mid <= j < end implies !time_partition_pred(#[trigger] ts@[j], *limit, inclusive) by {
                if time_partition_pred(ts@[j], *limit, inclusive) {
                    lemma_time_partition_order(ts@, mid as int, j, *limit, inclusive);
                }
            }
            hi = mid;
        }
    }
    lo
}

spec fn time_real(q: ExactRat) -> real {
    crate::lra_rqc_philly::lra_rat_value(q.view_rat())
}

proof fn lemma_time_partition_pred(q: ExactRat, limit: ExactRat, inclusive: bool)
    requires q.wf(), limit.wf(),
    ensures time_partition_pred(q, limit, inclusive) ==
        (if inclusive { time_real(q) <= time_real(limit) } else { time_real(q) < time_real(limit) }),
{
    crate::locality::lemma_real_fraction_order(q.view_rat(), limit.view_rat());
}

proof fn lemma_time_offset(t: ExactRat, d: ExactRat, r: ExactRat, past: bool)
    requires t.wf(), d.wf(), r.wf(),
        crate::num::rat_eq(r.view_rat(),
            if past { crate::num::rat_sub(t.view_rat(), d.view_rat()) }
                else { crate::num::rat_add(t.view_rat(), d.view_rat()) }),
    ensures time_real(r) == if past { time_real(t) - time_real(d) }
        else { time_real(t) + time_real(d) },
{
    let a = t.view_rat();
    let b = d.view_rat();
    crate::locality::lemma_time_shift(a, b);
    crate::locality::lemma_real_fraction_order(r.view_rat(),
        if past { crate::num::rat_sub(a, b) } else { crate::num::rat_add(a, b) });
}

pub(crate) open spec fn time_window_member(ts: Seq<ExactRat>, iv: Interval, i: int, j: int, past: bool) -> bool {
    if past {
        j <= i && crate::compiler::lra_real_interval(iv, crate::lra_rqc_philly::lra_rat_value(ts[i].view_rat()) - crate::lra_rqc_philly::lra_rat_value(ts[j].view_rat()))
    } else {
        i <= j && crate::compiler::lra_real_interval(iv, crate::lra_rqc_philly::lra_rat_value(ts[j].view_rat()) - crate::lra_rqc_philly::lra_rat_value(ts[i].view_rat()))
    }
}

/// Rational interval membership agrees with the real timestamp specification.
pub(crate) proof fn lemma_time_window_member_rat(ts: Seq<ExactRat>, iv: Interval, i: int, j: int, past: bool)
    requires
        0 <= i < ts.len(), 0 <= j < ts.len(), ts[i].wf(), ts[j].wf(), iv.wf(),
    ensures
        time_window_member(ts, iv, i, j, past) == if past {
            j <= i && iv.contains_rat_spec(crate::num::rat_sub(ts[i].view_rat(), ts[j].view_rat()))
        } else {
            i <= j && iv.contains_rat_spec(crate::num::rat_sub(ts[j].view_rat(), ts[i].view_rat()))
        },
{
    let a = if past { ts[i].view_rat() } else { ts[j].view_rat() };
    let b = if past { ts[j].view_rat() } else { ts[i].view_rat() };
    let d = crate::num::rat_sub(a, b);
    crate::locality::lemma_time_shift(a, b);
    crate::locality::lemma_real_fraction_order(iv.left.view_rat(), d);
    if let RightBound::Finite(q) = iv.right {
        crate::locality::lemma_real_fraction_order(d, q.view_rat());
    }
}

#[verifier::spinoff_prover]
pub(crate) fn verified_past_window_range(ts: &[ExactRat], iv: &Interval, anchor: usize) -> (r: std::ops::Range<usize>)
    requires crate::trace::monotone_times_spec(ts@), anchor < ts@.len(), iv.wf(),
    ensures
        r.start <= r.end <= anchor + 1,
        forall|j: int| 0 <= j < ts@.len() ==> (r.start <= j < r.end) ==
            #[trigger] time_window_member(ts@, *iv, anchor as int, j, true),
{
    let t = &ts[anchor];
    let (lo, _min) = match &iv.right {
        RightBound::Infinite => (0, None),
        RightBound::Finite(u) => {
            let b = t.sub(u);
            let cut = time_partition(ts, 0, anchor + 1, &b, iv.right_open);
            proof { lemma_time_offset(*t, *u, b, true); }
            (cut, Some(b))
        },
    };
    let _max = t.sub(&iv.left);
    let hi = time_partition(ts, lo, anchor + 1, &_max, !iv.left_open);
    proof {
        lemma_time_offset(*t, iv.left, _max, true);
        assert forall|j: int| 0 <= j < ts@.len() implies (lo <= j < hi) ==
            #[trigger] time_window_member(ts@, *iv, anchor as int, j, true) by {
            if j <= anchor {
                if let Some(b) = _min {
                    lemma_time_partition_pred(ts@[j], b, iv.right_open);
                    assert((j < lo) == time_partition_pred(ts@[j], b, iv.right_open));
                }
                if lo <= j {
                    lemma_time_partition_pred(ts@[j], _max, !iv.left_open);
                    assert((j < hi) == time_partition_pred(ts@[j], _max, !iv.left_open));
                }
            }
        }
    }
    lo..hi
}

#[verifier::spinoff_prover]
pub(crate) fn verified_future_window_range(ts: &[ExactRat], iv: &Interval, anchor: usize) -> (r: std::ops::Range<usize>)
    requires crate::trace::monotone_times_spec(ts@), anchor < ts@.len(), iv.wf(),
    ensures
        anchor <= r.start <= r.end <= ts@.len(),
        forall|j: int| 0 <= j < ts@.len() ==> (r.start <= j < r.end) ==
            #[trigger] time_window_member(ts@, *iv, anchor as int, j, false),
{
    let t = &ts[anchor];
    let _min = t.add(&iv.left);
    let lo = time_partition(ts, anchor, ts.len(), &_min, iv.left_open);
    let (hi, _max) = match &iv.right {
        RightBound::Infinite => (ts.len(), None),
        RightBound::Finite(u) => {
            let b = t.add(u);
            let cut = time_partition(ts, lo, ts.len(), &b, !iv.right_open);
            proof { lemma_time_offset(*t, *u, b, false); }
            (cut, Some(b))
        },
    };
    proof {
        lemma_time_offset(*t, iv.left, _min, false);
        assert forall|j: int| 0 <= j < ts@.len() implies (lo <= j < hi) ==
            #[trigger] time_window_member(ts@, *iv, anchor as int, j, false) by {
            if anchor <= j {
                lemma_time_partition_pred(ts@[j], _min, iv.left_open);
                assert((j < lo) == time_partition_pred(ts@[j], _min, iv.left_open));
                if lo <= j {
                    if let Some(b) = _max {
                        lemma_time_partition_pred(ts@[j], b, !iv.right_open);
                        assert((j < hi) == time_partition_pred(ts@[j], b, !iv.right_open));
                    }
                }
            }
        }
    }
    lo..hi
}

} // verus!

pub(crate) fn past_window_range(
    ts: &[ExactRat],
    iv: &Interval,
    anchor_i: usize,
) -> std::ops::Range<usize> {
    if anchor_i >= ts.len() || !exact_rat_is_wf(&iv.left) {
        return 0..0;
    }
    let t_i = &ts[anchor_i];
    let lo = match &iv.right {
        RightBound::Infinite => 0,
        RightBound::Finite(u) => {
            if !exact_rat_is_wf(u) {
                return 0..0;
            }
            let min_t = t_i.sub(u);
            ts[..=anchor_i].partition_point(|t| {
                if iv.right_open {
                    t.le_rat(&min_t)
                } else {
                    t.lt_rat(&min_t)
                }
            })
        }
    };
    let max_t = t_i.sub(&iv.left);
    let hi_rel = ts[lo..anchor_i + 1].partition_point(|t| {
        if iv.left_open {
            t.lt_rat(&max_t)
        } else {
            t.le_rat(&max_t)
        }
    });
    lo..(lo + hi_rel)
}

pub(crate) fn future_window_range(
    ts: &[ExactRat],
    iv: &Interval,
    anchor_i: usize,
) -> std::ops::Range<usize> {
    if anchor_i >= ts.len() || !exact_rat_is_wf(&iv.left) {
        return 0..0;
    }
    let t_i = &ts[anchor_i];
    let min_t = t_i.add(&iv.left);
    let lo_rel = ts[anchor_i..].partition_point(|t| {
        if iv.left_open {
            t.le_rat(&min_t)
        } else {
            t.lt_rat(&min_t)
        }
    });
    let lo = anchor_i + lo_rel;
    let hi = match &iv.right {
        RightBound::Infinite => ts.len(),
        RightBound::Finite(u) => {
            if !exact_rat_is_wf(u) {
                return 0..0;
            }
            let max_t = t_i.add(u);
            let hi_rel = ts[lo..].partition_point(|t| {
                if iv.right_open {
                    t.lt_rat(&max_t)
                } else {
                    t.le_rat(&max_t)
                }
            });
            lo + hi_rel
        }
    };
    lo..hi
}

macro_rules! impl_iter_ast_eq {
    (
        ty: $ty:ident,
        eq: false,
        leaves_tuple: [ $($lt:ident),* ],
        leaves_struct: [ $($ls:ident { $lf1:ident, $lf2:ident }),* ],
        unary: [ $($u:ident),* ],
        unary_scalar: [ $($us:ident),* ],
        binary: [ $($b:ident),* ],
        binary_scalar: [ $($bs:ident),* ],
        binary_struct_bool: [ $($bsb:ident { $bsb_l:ident, $bsb_r:ident, $bsb_flag:ident }),* ]
    ) => {};
    (
        ty: $ty:ident,
        eq: true,
        leaves_tuple: [ $($lt:ident),* ],
        leaves_struct: [ $($ls:ident { $lf1:ident, $lf2:ident }),* ],
        unary: [ $($u:ident),* ],
        unary_scalar: [ $($us:ident),* ],
        binary: [ $($b:ident),* ],
        binary_scalar: [ $($bs:ident),* ],
        binary_struct_bool: [ $($bsb:ident { $bsb_l:ident, $bsb_r:ident, $bsb_flag:ident }),* ]
    ) => {
        impl PartialEq for $ty {
            fn eq(&self, other: &Self) -> bool {
                let mut stack = vec![(self, other)];
                while let Some((lhs, rhs)) = stack.pop() {
                    match (lhs, rhs) {
                        $(
                            (Self::$lt(a), Self::$lt(b)) => {
                                if a != b {
                                    return false;
                                }
                            }
                        )*
                        $(
                            (
                                Self::$ls { $lf1: a1, $lf2: b1 },
                                Self::$ls { $lf1: a2, $lf2: b2 },
                            ) => {
                                if a1 != a2 || b1 != b2 {
                                    return false;
                                }
                            }
                        )*
                        $(
                            (Self::$u(p1), Self::$u(p2)) => {
                                stack.push((p1, p2));
                            }
                        )*
                        $(
                            (Self::$us(s1, p1), Self::$us(s2, p2)) => {
                                if s1 != s2 {
                                    return false;
                                }
                                stack.push((p1, p2));
                            }
                        )*
                        $(
                            (Self::$b(p1, q1), Self::$b(p2, q2)) => {
                                stack.push((q1, q2));
                                stack.push((p1, p2));
                            }
                        )*
                        $(
                            (Self::$bs(s1, p1, q1), Self::$bs(s2, p2, q2)) => {
                                if s1 != s2 {
                                    return false;
                                }
                                stack.push((q1, q2));
                                stack.push((p1, p2));
                            }
                        )*
                        $(
                            (
                                Self::$bsb {
                                    $bsb_l: p1,
                                    $bsb_r: q1,
                                    $bsb_flag: f1,
                                },
                                Self::$bsb {
                                    $bsb_l: p2,
                                    $bsb_r: q2,
                                    $bsb_flag: f2,
                                },
                            ) => {
                                if f1 != f2 {
                                    return false;
                                }
                                stack.push((q1, q2));
                                stack.push((p1, p2));
                            }
                        )*
                        _ => return false,
                    }
                }
                true
            }
        }

        impl Eq for $ty {}
    };
}

macro_rules! impl_iter_ast {
    (
        ty: $ty:ident,
        eq: $eq:tt,
        dummy: $dummy:expr,
        leaves_tuple: [ $($lt:ident),* $(,)? ],
        leaves_struct: [ $($ls:ident { $lf1:ident, $lf2:ident }),* $(,)? ],
        unary: [ $($u:ident),* $(,)? ],
        unary_scalar: [ $($us:ident),* $(,)? ],
        binary: [ $($b:ident),* $(,)? ],
        binary_scalar: [ $($bs:ident),* $(,)? ]
        $(, binary_struct_bool: [ $($bsb:ident { $bsb_l:ident, $bsb_r:ident, $bsb_flag:ident }),* $(,)? ] )?
        $(,)?
    ) => {
        impl_iter_ast! {
            @inner
            ty: $ty,
            eq: $eq,
            dummy: $dummy,
            leaves_tuple: [ $($lt),* ],
            leaves_struct: [ $($ls { $lf1, $lf2 }),* ],
            unary: [ $($u),* ],
            unary_scalar: [ $($us),* ],
            binary: [ $($b),* ],
            binary_scalar: [ $($bs),* ],
            binary_struct_bool: [ $($($bsb { $bsb_l, $bsb_r, $bsb_flag }),*)? ]
        }
    };
    (
        @inner
        ty: $ty:ident,
        eq: $eq:tt,
        dummy: $dummy:expr,
        leaves_tuple: [ $($lt:ident),* ],
        leaves_struct: [ $($ls:ident { $lf1:ident, $lf2:ident }),* ],
        unary: [ $($u:ident),* ],
        unary_scalar: [ $($us:ident),* ],
        binary: [ $($b:ident),* ],
        binary_scalar: [ $($bs:ident),* ],
        binary_struct_bool: [ $($bsb:ident { $bsb_l:ident, $bsb_r:ident, $bsb_flag:ident }),* ]
    ) => {
        impl Drop for $ty {
            fn drop(&mut self) {
                #[inline]
                fn is_leaf(n: &$ty) -> bool {
                    match n {
                        $($ty::$lt(..) => true,)*
                        $($ty::$ls { .. } => true,)*
                        _ => false,
                    }
                }
                #[inline]
                fn all_children_leaves(n: &$ty) -> bool {
                    match n {
                        $($ty::$lt(..) => true,)*
                        $($ty::$ls { .. } => true,)*
                        $($ty::$u(p) => is_leaf(p),)*
                        $($ty::$us(_, p) => is_leaf(p),)*
                        $($ty::$b(p, q) => is_leaf(p) && is_leaf(q),)*
                        $($ty::$bs(_, p, q) => is_leaf(p) && is_leaf(q),)*
                        $($ty::$bsb { $bsb_l: p, $bsb_r: q, .. } => is_leaf(p) && is_leaf(q),)*
                    }
                }
                #[inline]
                fn drain(n: &mut $ty, stack: &mut Vec<$ty>) {
                    match n {
                        $($ty::$lt(..) => {})*
                        $($ty::$ls { .. } => {})*
                        $(
                            $ty::$u(p) => {
                                if !is_leaf(p) {
                                    stack.push(std::mem::replace(p.as_mut(), $dummy));
                                }
                            }
                        )*
                        $(
                            $ty::$us(_, p) => {
                                if !is_leaf(p) {
                                    stack.push(std::mem::replace(p.as_mut(), $dummy));
                                }
                            }
                        )*
                        $(
                            $ty::$b(p, q) => {
                                if !is_leaf(q) {
                                    stack.push(std::mem::replace(q.as_mut(), $dummy));
                                }
                                if !is_leaf(p) {
                                    stack.push(std::mem::replace(p.as_mut(), $dummy));
                                }
                            }
                        )*
                        $(
                            $ty::$bs(_, p, q) => {
                                if !is_leaf(q) {
                                    stack.push(std::mem::replace(q.as_mut(), $dummy));
                                }
                                if !is_leaf(p) {
                                    stack.push(std::mem::replace(p.as_mut(), $dummy));
                                }
                            }
                        )*
                        $(
                            $ty::$bsb { $bsb_l: p, $bsb_r: q, .. } => {
                                if !is_leaf(q) {
                                    stack.push(std::mem::replace(q.as_mut(), $dummy));
                                }
                                if !is_leaf(p) {
                                    stack.push(std::mem::replace(p.as_mut(), $dummy));
                                }
                            }
                        )*
                    }
                }
                if all_children_leaves(self) {
                    return;
                }
                let mut stack: Vec<$ty> = Vec::new();
                drain(self, &mut stack);
                while let Some(mut node) = stack.pop() {
                    drain(&mut node, &mut stack);
                }
            }
        }

        impl core::fmt::Debug for $ty {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                enum Tok<'a> {
                    Enter(&'a $ty),
                    Str(&'static str),
                }
                let mut stack = vec![Tok::Enter(self)];
                while let Some(tok) = stack.pop() {
                    match tok {
                        Tok::Str(s) => f.write_str(s)?,
                        Tok::Enter(node) => match node {
                            $(
                                Self::$lt(x) => f.debug_tuple(stringify!($lt)).field(x).finish()?,
                            )*
                            $(
                                Self::$ls { $lf1, $lf2 } => f
                                    .debug_struct(stringify!($ls))
                                    .field(stringify!($lf1), $lf1)
                                    .field(stringify!($lf2), $lf2)
                                    .finish()?,
                            )*
                            $(
                                Self::$u(p) => {
                                    f.write_str(concat!(stringify!($u), "("))?;
                                    stack.push(Tok::Str(")"));
                                    stack.push(Tok::Enter(p));
                                }
                            )*
                            $(
                                Self::$us(s, p) => {
                                    write!(f, concat!(stringify!($us), "({:?}, "), s)?;
                                    stack.push(Tok::Str(")"));
                                    stack.push(Tok::Enter(p));
                                }
                            )*
                            $(
                                Self::$b(p, q) => {
                                    f.write_str(concat!(stringify!($b), "("))?;
                                    stack.push(Tok::Str(")"));
                                    stack.push(Tok::Enter(q));
                                    stack.push(Tok::Str(", "));
                                    stack.push(Tok::Enter(p));
                                }
                            )*
                            $(
                                Self::$bs(s, p, q) => {
                                    write!(f, concat!(stringify!($bs), "({:?}, "), s)?;
                                    stack.push(Tok::Str(")"));
                                    stack.push(Tok::Enter(q));
                                    stack.push(Tok::Str(", "));
                                    stack.push(Tok::Enter(p));
                                }
                            )*
                            $(
                                Self::$bsb {
                                    $bsb_l: lhs,
                                    $bsb_r: rhs,
                                    $bsb_flag: flag,
                                } => {
                                    f.write_str(concat!(
                                        stringify!($bsb),
                                        " { ",
                                        stringify!($bsb_l),
                                        ": "
                                    ))?;
                                    stack.push(Tok::Str(" }"));
                                    stack.push(Tok::Str(if *flag {
                                        concat!(", ", stringify!($bsb_flag), ": true")
                                    } else {
                                        concat!(", ", stringify!($bsb_flag), ": false")
                                    }));
                                    stack.push(Tok::Enter(rhs));
                                    stack.push(Tok::Str(concat!(", ", stringify!($bsb_r), ": ")));
                                    stack.push(Tok::Enter(lhs));
                                }
                            )*
                        },
                    }
                }
                Ok(())
            }
        }

        impl Clone for $ty {
            fn clone(&self) -> Self {
                #[allow(dead_code)]
                enum Op<'a> {
                    Enter(&'a $ty),
                    ExitUnary(fn(Box<$ty>) -> $ty),
                    ExitUnaryNode(fn(&'a $ty, Box<$ty>) -> $ty, &'a $ty),
                    ExitBinary(fn(Box<$ty>, Box<$ty>) -> $ty),
                    ExitBinaryNode(fn(&'a $ty, Box<$ty>, Box<$ty>) -> $ty, &'a $ty),
                }
                let mut ops = vec![Op::Enter(self)];
                let mut vals: Vec<$ty> = Vec::new();
                while let Some(op) = ops.pop() {
                    match op {
                        Op::Enter(node) => match node {
                            $(
                                Self::$lt(x) => vals.push(Self::$lt(Clone::clone(x))),
                            )*
                            $(
                                Self::$ls { $lf1, $lf2 } => vals.push(Self::$ls {
                                    $lf1: Clone::clone($lf1),
                                    $lf2: Clone::clone($lf2),
                                }),
                            )*
                            $(
                                Self::$u(p) => {
                                    ops.push(Op::ExitUnary(Self::$u));
                                    ops.push(Op::Enter(p));
                                }
                            )*
                            $(
                                Self::$us(_, p) => {
                                    ops.push(Op::ExitUnaryNode(
                                        |orig, child| match orig {
                                            Self::$us(s, _) => Self::$us(Clone::clone(s), child),
                                            _ => unreachable!(),
                                        },
                                        node,
                                    ));
                                    ops.push(Op::Enter(p));
                                }
                            )*
                            $(
                                Self::$b(p, q) => {
                                    ops.push(Op::ExitBinary(Self::$b));
                                    ops.push(Op::Enter(q));
                                    ops.push(Op::Enter(p));
                                }
                            )*
                            $(
                                Self::$bs(_, p, q) => {
                                    ops.push(Op::ExitBinaryNode(
                                        |orig, lhs, rhs| match orig {
                                            Self::$bs(s, _, _) => {
                                                Self::$bs(Clone::clone(s), lhs, rhs)
                                            }
                                            _ => unreachable!(),
                                        },
                                        node,
                                    ));
                                    ops.push(Op::Enter(q));
                                    ops.push(Op::Enter(p));
                                }
                            )*
                            $(
                                Self::$bsb {
                                    $bsb_l: lhs,
                                    $bsb_r: rhs,
                                    ..
                                } => {
                                    ops.push(Op::ExitBinaryNode(
                                        |orig, lhs, rhs| match orig {
                                            Self::$bsb {
                                                $bsb_flag: flag, ..
                                            } => Self::$bsb {
                                                $bsb_l: lhs,
                                                $bsb_r: rhs,
                                                $bsb_flag: *flag,
                                            },
                                            _ => unreachable!(),
                                        },
                                        node,
                                    ));
                                    ops.push(Op::Enter(rhs));
                                    ops.push(Op::Enter(lhs));
                                }
                            )*
                        },
                        Op::ExitUnary(ctor) => {
                            let p = vals.pop().unwrap();
                            vals.push(ctor(Box::new(p)));
                        }
                        Op::ExitUnaryNode(ctor, orig) => {
                            let p = vals.pop().unwrap();
                            vals.push(ctor(orig, Box::new(p)));
                        }
                        Op::ExitBinary(ctor) => {
                            let q = vals.pop().unwrap();
                            let p = vals.pop().unwrap();
                            vals.push(ctor(Box::new(p), Box::new(q)));
                        }
                        Op::ExitBinaryNode(ctor, orig) => {
                            let q = vals.pop().unwrap();
                            let p = vals.pop().unwrap();
                            vals.push(ctor(orig, Box::new(p), Box::new(q)));
                        }
                    }
                }
                vals.pop().unwrap()
            }
        }

        impl_iter_ast_eq! {
            ty: $ty,
            eq: $eq,
            leaves_tuple: [ $($lt),* ],
            leaves_struct: [ $($ls { $lf1, $lf2 }),* ],
            unary: [ $($u),* ],
            unary_scalar: [ $($us),* ],
            binary: [ $($b),* ],
            binary_scalar: [ $($bs),* ],
            binary_struct_bool: [ $($bsb { $bsb_l, $bsb_r, $bsb_flag }),* ]
        }
    };
}

macro_rules! impl_iter_elim_node {
    (
        node: $node:ident,
        kind: $kind:ident,
        leaf_ty: $leaf_ty:ty,
        dummy: $dummy:expr,
        fields: [ $($f:ident),+ $(,)? ] $(,)?
    ) => {
        impl Drop for $node {
            fn drop(&mut self) {
                #[inline]
                fn is_leaf(n: &$node) -> bool {
                    matches!(n.kind, $kind::Other(_))
                }
                #[inline]
                fn all_children_leaves(n: &$node) -> bool {
                    match &n.kind {
                        $kind::Other(_) => true,
                        $kind::Conj(a, b) | $kind::Disj(a, b) => is_leaf(a) && is_leaf(b),
                    }
                }
                #[inline]
                fn drain(n: &mut $node, stack: &mut Vec<$node>) {
                    match &mut n.kind {
                        $kind::Other(_) => {}
                        $kind::Conj(a, b) | $kind::Disj(a, b) => {
                            if !is_leaf(b) {
                                stack.push(std::mem::replace(b.as_mut(), $dummy));
                            }
                            if !is_leaf(a) {
                                stack.push(std::mem::replace(a.as_mut(), $dummy));
                            }
                        }
                    }
                }
                if all_children_leaves(self) {
                    return;
                }
                let mut stack = Vec::new();
                drain(self, &mut stack);
                while let Some(mut node) = stack.pop() {
                    drain(&mut node, &mut stack);
                }
            }
        }

        impl Drop for $kind {
            fn drop(&mut self) {
                let mut stack: Vec<$node> = Vec::new();
                match self {
                    $kind::Other(_) => return,
                    $kind::Conj(a, b) | $kind::Disj(a, b) => {
                        stack.push(std::mem::replace(b.as_mut(), $dummy));
                        stack.push(std::mem::replace(a.as_mut(), $dummy));
                    }
                }
                while let Some(mut node) = stack.pop() {
                    match &mut node.kind {
                        $kind::Other(_) => {}
                        $kind::Conj(a, b) | $kind::Disj(a, b) => {
                            stack.push(std::mem::replace(b.as_mut(), $dummy));
                            stack.push(std::mem::replace(a.as_mut(), $dummy));
                        }
                    }
                }
            }
        }

        impl Clone for $node {
            fn clone(&self) -> Self {
                enum Op<'a> {
                    Enter(&'a $node),
                    Exit(fn(Box<$node>, Box<$node>) -> $kind, &'a $node),
                }
                let mut ops = vec![Op::Enter(self)];
                let mut vals: Vec<$node> = Vec::new();
                while let Some(op) = ops.pop() {
                    match op {
                        Op::Enter(node) => match &node.kind {
                            $kind::Other(qf) => vals.push($node {
                                $($f: node.$f,)+
                                kind: $kind::Other(qf.clone()),
                            }),
                            $kind::Conj(a, b) => {
                                ops.push(Op::Exit($kind::Conj, node));
                                ops.push(Op::Enter(b));
                                ops.push(Op::Enter(a));
                            }
                            $kind::Disj(a, b) => {
                                ops.push(Op::Exit($kind::Disj, node));
                                ops.push(Op::Enter(b));
                                ops.push(Op::Enter(a));
                            }
                        },
                        Op::Exit(ctor, meta) => {
                            let b = vals.pop().unwrap();
                            let a = vals.pop().unwrap();
                            vals.push($node {
                                $($f: meta.$f,)+
                                kind: ctor(Box::new(a), Box::new(b)),
                            });
                        }
                    }
                }
                vals.pop().unwrap()
            }
        }

        impl Clone for $kind {
            fn clone(&self) -> Self {
                match self {
                    $kind::Other(qf) => $kind::Other(qf.clone()),
                    $kind::Conj(a, b) => {
                        $kind::Conj(Box::new((**a).clone()), Box::new((**b).clone()))
                    }
                    $kind::Disj(a, b) => {
                        $kind::Disj(Box::new((**a).clone()), Box::new((**b).clone()))
                    }
                }
            }
        }

        const _: () = {
            enum DbgTok<'a> {
                EnterNode(&'a $node),
                EnterKind(&'a $kind),
                Str(&'static str),
                WriteLeaf(&'a $leaf_ty),
            }

            fn fmt_loop(f: &mut core::fmt::Formatter<'_>, init: DbgTok<'_>) -> core::fmt::Result {
                let mut stack = vec![init];
                while let Some(tok) = stack.pop() {
                    match tok {
                        DbgTok::Str(s) => f.write_str(s)?,
                        DbgTok::WriteLeaf(qf) => write!(f, "Other({qf:?})")?,
                        DbgTok::EnterNode(node) => {
                            write!(
                                f,
                                concat!(stringify!($node), " {{ ", $(stringify!($f), ": {:?}, ",)+ "kind: "),
                                $(node.$f,)+
                            )?;
                            stack.push(DbgTok::Str(" }"));
                            stack.push(DbgTok::EnterKind(&node.kind));
                        }
                        DbgTok::EnterKind(kind) => match kind {
                            $kind::Other(qf) => stack.push(DbgTok::WriteLeaf(qf)),
                            $kind::Conj(a, b) => {
                                f.write_str("Conj(")?;
                                stack.push(DbgTok::Str(")"));
                                stack.push(DbgTok::EnterNode(b));
                                stack.push(DbgTok::Str(", "));
                                stack.push(DbgTok::EnterNode(a));
                            }
                            $kind::Disj(a, b) => {
                                f.write_str("Disj(")?;
                                stack.push(DbgTok::Str(")"));
                                stack.push(DbgTok::EnterNode(b));
                                stack.push(DbgTok::Str(", "));
                                stack.push(DbgTok::EnterNode(a));
                            }
                        },
                    }
                }
                Ok(())
            }

            impl core::fmt::Debug for $node {
                fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                    fmt_loop(f, DbgTok::EnterNode(self))
                }
            }

            impl core::fmt::Debug for $kind {
                fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                    fmt_loop(f, DbgTok::EnterKind(self))
                }
            }
        };
    };
}
