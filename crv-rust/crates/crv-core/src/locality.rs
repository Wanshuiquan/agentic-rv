//! Locality of bounded real and integer formulas in original trace coordinates.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::{
    compiler::{core_lra_real_env,eval_lra_formula_bounds,eval_lra_spec,lra_formula_eval_tree},
    lra_rqc_philly::{core_formula_all_wf_spec,lra_formula_view,LraPoly},
    formula::CoreFormula, num::ExactRat, trace::{IndexedTrace,window_bounds}, interval::Interval,
    int_num::ExactInt,
    lia_compiler::{
        IntFormula, IntIndexedTrace, IntSnapshot, eval_lia_spec, presburger_eval_formula,
        presburger_rows_for, presburger_formula_rel_holds, presburger_value_in_window,
        presburger_int_range,
    },
    lia_rqc_philly::{
        int_snapshot_contains_spec, int_formula_intervals_wf_spec, int_formula_guarded_adom_spec,
        presburger_int_binds_at, presburger_horizon, presburger_horizon_max,
        presburger_horizon_add, presburger_upper_span,
    },
};

// The compiler uses a structural program. Locality is proved on its reified
// source, in original trace coordinates, including equal-timestamp runs.
#[cfg(verus_keep_ghost)]
use crate::compiler::{lra_eval_in_range, lra_eval_tree, lra_eval_active_domain, lra_real_interval, lra_real_poly_eval};
#[cfg(verus_keep_ghost)]
use crate::lra_rqc_philly::{
    LraFormula, LraUnary, LraBinary, lra_formula_guarded_adom, lra_binds_where,
    lra_formula_horizon, lra_rat_value, lra_formula_wf, lra_upper_span,
};
#[cfg(verus_keep_ghost)]
use crate::trace::{
    monotone_times_spec, lemma_rat_sub_window_bounds, lemma_rat_add_window_bounds,
    snapshot_holds_spec, snapshot_contains_real, snapshot_contains_rat, Snapshot,
};
#[cfg(verus_keep_ghost)]
use crate::num::{rat_add, rat_sub, rat_le, rat_lt, rat_eq, rat_zero};

verus! {

pub(crate) proof fn lemma_real_fraction_order(a: (int, int), b: (int, int))
    requires a.1 > 0, b.1 > 0,
    ensures
        rat_le(a,b) == (lra_rat_value(a) <= lra_rat_value(b)),
        rat_lt(a,b) == (lra_rat_value(a) < lra_rat_value(b)),
        rat_eq(a,b) == (lra_rat_value(a) == lra_rat_value(b)),
{
    let x = a.0 as real;
    let u = a.1 as real;
    let y = b.0 as real;
    let v = b.1 as real;
    assert((a.0 * b.1) as real == x * v) by (nonlinear_arith)
        requires x == a.0 as real, v == b.1 as real;
    assert((b.0 * a.1) as real == y * u) by (nonlinear_arith)
        requires y == b.0 as real, u == a.1 as real;
    assert((x / u <= y / v) == (x * v <= y * u)) by (nonlinear_arith)
        requires u > 0real, v > 0real;
    assert((x / u < y / v) == (x * v < y * u)) by (nonlinear_arith)
        requires u > 0real, v > 0real;
}

pub(crate) proof fn lemma_time_shift(a: (int,int), d: (int,int))
    requires a.1 > 0, d.1 > 0,
    ensures
        rat_add(a,d).1 > 0, rat_sub(a,d).1 > 0,
        lra_rat_value(rat_add(a,d)) == lra_rat_value(a) + lra_rat_value(d),
        lra_rat_value(rat_sub(a,d)) == lra_rat_value(a) - lra_rat_value(d),
{
    let x = a.0 as real;
    let u = a.1 as real;
    let y = d.0 as real;
    let v = d.1 as real;
    assert((a.0*d.1) as real == x*v) by (nonlinear_arith)
        requires x == a.0 as real, v == d.1 as real;
    assert((d.0*a.1) as real == y*u) by (nonlinear_arith)
        requires y == d.0 as real, u == a.1 as real;
    assert((a.1*d.1) as real == u*v) by (nonlinear_arith)
        requires u == a.1 as real, v == d.1 as real;
    assert(u*v > 0real) by (nonlinear_arith) requires u > 0real, v > 0real;
    assert((x*v+y*u)/(u*v) == x/u+y/v) by (nonlinear_arith)
        requires u > 0real, v > 0real;
    assert((x*v-y*u)/(u*v) == x/u-y/v) by (nonlinear_arith)
        requires u > 0real, v > 0real;
}

spec fn stamp(ts: Seq<ExactRat>, i: int) -> real {
    lra_rat_value(ts[i].view_rat())
}

proof fn lemma_stamp_order(ts: Seq<ExactRat>, i: int, j: int)
    requires monotone_times_spec(ts), 0 <= i <= j < ts.len(),
    ensures stamp(ts, i) <= stamp(ts, j),
{
    lemma_real_fraction_order(ts[i].view_rat(), ts[j].view_rat());
}

// The two cuts use different tie policies. All timestamps equal to either
// endpoint must be retained, even for a horizon of zero.
proof fn lemma_time_cut(ts: Seq<ExactRat>, end: int, x: real, inclusive: bool) -> (cut: int)
    requires monotone_times_spec(ts), 0 <= end <= ts.len(),
    ensures
        0 <= cut <= end,
        forall|j: int| 0 <= j < end ==> ((j < cut) ==
            (if inclusive { #[trigger] stamp(ts,j) <= x } else { stamp(ts,j) < x })),
    decreases end,
{
    if end == 0 { 0 }
    else if stamp(ts,end-1) < x || (inclusive && stamp(ts,end-1) == x) {
        assert forall|j: int| 0 <= j < end implies
            (if inclusive { #[trigger] stamp(ts,j) <= x } else { stamp(ts,j) < x }) by {
            lemma_stamp_order(ts,j,end-1);
        }
        end
    } else {
        lemma_time_cut(ts,end-1,x,inclusive)
    }
}

pub(crate) proof fn lemma_window_exists(ts: Seq<ExactRat>, i: int, dm: ExactRat, dp: ExactRat)
    requires
        monotone_times_spec(ts), 0 <= i < ts.len(),
        dm.wf(), dp.wf(), rat_le(rat_zero(), dm.view_rat()), rat_le(rat_zero(), dp.view_rat()),
    ensures exists|lo: int, hi: int| #[trigger] window_bounds(ts,i,dm,dp,lo,hi),
{
    let a = ts[i].view_rat();
    let m = dm.view_rat();
    let p = dp.view_rat();
    let l = rat_sub(a,m);
    let r = rat_add(a,p);
    lemma_time_shift(a,m);
    lemma_time_shift(a,p);
    lemma_real_fraction_order(rat_zero(),m);
    lemma_real_fraction_order(rat_zero(),p);
    let lo = lemma_time_cut(ts,ts.len() as int,lra_rat_value(l),false);
    let hi = lemma_time_cut(ts,ts.len() as int,lra_rat_value(r),true);
    assert(lra_rat_value(rat_zero()) == 0real) by {
        assert(0real / 1real == 0real) by (nonlinear_arith);
    }
    assert(lra_rat_value(l) <= stamp(ts,i) <= lra_rat_value(r));
    assert(lo <= i < hi);
    assert forall|k: int| 0 <= k < ts.len() implies {
        let v = (#[trigger] ts[k]).view_rat();
        &&& (lo <= k ==> rat_le(l,v) && rat_le(rat_sub(a,v),m))
        &&& (k < lo ==> rat_lt(v,l) && rat_lt(m,rat_sub(a,v)))
        &&& (k < hi ==> rat_le(v,r) && rat_le(rat_sub(v,a),p))
        &&& (hi <= k ==> rat_lt(r,v) && rat_lt(p,rat_sub(v,a)))
    } by {
        let v = ts[k].view_rat();
        lemma_real_fraction_order(l,v);
        lemma_real_fraction_order(v,r);
        lemma_rat_sub_window_bounds(a,m,l,v);
        lemma_rat_add_window_bounds(a,p,r,v);
        assert((k < lo) == (stamp(ts,k) < lra_rat_value(l)));
        assert((k < hi) == (stamp(ts,k) <= lra_rat_value(r)));
    }
    assert(window_bounds(ts,i,dm,dp,lo,hi));
}

proof fn lemma_relation_member(s: Snapshot, rel: Seq<char>, args: Seq<real>, k: int)
    requires snapshot_holds_spec(s,rel,args), 0 <= k < args.len(),
    ensures snapshot_contains_real(s,args[k]),
{
    let (a,b) = choose|i: int, j: int|
        0 <= i < s.relations_spec().len()
        && 0 <= j < s.relations_spec()[i].1@.len()
        && s.relations_spec()[i].0@ == rel
        && (forall|h: int| 0 <= h < i ==> (#[trigger] s.relations_spec()[h].0@) != rel)
        && (#[trigger] s.relations_spec()[i].1@[j]@).len() == args.len()
        && (forall|m: int| 0 <= m < args.len() ==> {
            let v = #[trigger] s.relations_spec()[i].1@[j]@[m];
            v.wf() && (v.view_rat().0 as real) / (v.view_rat().1 as real) == args[m]
        });
    let x = s.relations_spec()[a].1@[b]@[k];
    assert(snapshot_contains_rat(s,x.view_rat()));
}

// A satisfied positive relation guard witnesses membership in precisely the
// range in which its formula was evaluated. This also handles nested binders.
#[verifier::spinoff_prover]
proof fn lemma_guard_member(
    f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int, v: int,
)
    requires
        0 <= lo <= i < hi <= t.snapshots_spec().len(), 0 <= v < env.len(), lra_binds_where(f,v),
        lra_eval_tree(lra_formula_eval_tree(f),t,i,env,lo,hi),
    ensures lra_eval_active_domain(t,env[v],lo,hi),
    decreases f,
{
    reveal_with_fuel(lra_eval_tree,2);
    if lra_eval_active_domain(t,env[v],lo,hi) { return; }
    match f {
        LraFormula::Atom(_,_,_) | LraFormula::Tp(_) => {},
        LraFormula::Rel(rel,args) => {
            let k = choose|k: int| 0 <= k < args.len() && args[k] == v;
            let pol = Seq::new(args.len(), |j: int| LraPoly::Var(args[j]));
            let vals = Seq::new(pol.len(), |j: int| lra_real_poly_eval(pol[j],env).unwrap());
            assert(pol[k] == LraPoly::Var(v));
            assert(vals[k] == env[v]);
            lemma_relation_member(t.snapshots_spec()[i],rel,vals,k);
        },
        LraFormula::Unary(op,p) => {
            let child = lra_formula_eval_tree(*p);
            match op {
                LraUnary::Neg => {},
                LraUnary::Prev(_) => lemma_guard_member(*p,t,i-1,env,lo,hi,v),
                LraUnary::Next(_) => lemma_guard_member(*p,t,i+1,env,lo,hi,v),
                LraUnary::ExR | LraUnary::ExAdom => {
                    assert forall|a: real| !lra_eval_tree(child,t,i,(#[trigger] Seq::<real>::empty().push(a))+env,lo,hi) by {
                        if lra_eval_tree(child,t,i,seq![a]+env,lo,hi) {
                            assert((seq![a]+env)[v+1] == env[v]);
                            lemma_guard_member(*p,t,i,seq![a]+env,lo,hi,v+1);
                        }
                    }
                    assert(false);
                },
                LraUnary::Once(_) | LraUnary::Eventually(_) => {
                    assert forall|j: int| #![trigger t.ts_spec()[j]] lo <= j < hi implies !lra_eval_tree(child,t,j,env,lo,hi) by {
                        if lra_eval_tree(child,t,j,env,lo,hi) {
                            lemma_guard_member(*p,t,j,env,lo,hi,v);
                        }
                    }
                    assert(false);
                },
            }
        },
        LraFormula::Binary(op,p,q) => match op {
            LraBinary::Conj | LraBinary::Disj => {
                if lra_binds_where(*p,v) && lra_eval_tree(lra_formula_eval_tree(*p),t,i,env,lo,hi) {
                    lemma_guard_member(*p,t,i,env,lo,hi,v);
                } else {
                    lemma_guard_member(*q,t,i,env,lo,hi,v);
                }
            },
            LraBinary::Since(_) | LraBinary::Until(_) => {
                assert forall|j: int| #![trigger t.ts_spec()[j]] lo <= j < hi implies !lra_eval_tree(lra_formula_eval_tree(*q),t,j,env,lo,hi) by {
                    if lra_eval_tree(lra_formula_eval_tree(*q),t,j,env,lo,hi) {
                        lemma_guard_member(*q,t,j,env,lo,hi,v);
                    }
                }
                assert(false);
            },
        },
    }
}

proof fn lemma_span(iv: Interval)
    requires iv.well_formed_spec(), lra_upper_span(iv).is_some(),
    ensures
        0real <= lra_upper_span(iv).unwrap(),
        forall|x: real| #[trigger] lra_real_interval(iv,x) ==> 0real <= x <= lra_upper_span(iv).unwrap(),
{
    if let crate::interval::RightBound::Finite(r) = iv.right {
        lemma_real_fraction_order(rat_zero(),iv.left.view_rat());
        lemma_real_fraction_order(iv.left.view_rat(),r.view_rat());
        assert(0real / 1real == 0real) by (nonlinear_arith);
    }
}

proof fn lemma_horizon_positive(f: LraFormula)
    requires lra_formula_wf(f), lra_formula_horizon(f).0.is_some(), lra_formula_horizon(f).1.is_some(),
    ensures 0real <= lra_formula_horizon(f).0.unwrap(), 0real <= lra_formula_horizon(f).1.unwrap(),
    decreases f,
{
    match f {
        LraFormula::Unary(op,p) => {
            match op {
                LraUnary::Prev(iv) | LraUnary::Next(iv)
                | LraUnary::Once(iv) | LraUnary::Eventually(iv) => lemma_span(iv),
                _ => {},
            }
            lemma_horizon_positive(*p);
        },
        LraFormula::Binary(op,p,q) => {
            match op {
                LraBinary::Since(iv) | LraBinary::Until(iv) => lemma_span(iv),
                _ => {},
            }
            lemma_horizon_positive(*p);
            lemma_horizon_positive(*q);
        },
        _ => {},
    }
}

spec fn within_horizon(f: LraFormula, time: real, left: real, right: real) -> bool {
    let h = lra_formula_horizon(f);
    h.0.is_some() && h.1.is_some() && left <= time - h.0.unwrap() && time + h.1.unwrap() <= right
}

spec fn covers(ts: Seq<ExactRat>, lo: int, hi: int, left: real, right: real) -> bool {
    0 <= lo < hi <= ts.len() && forall|k: int| 0 <= k < ts.len()
        && left <= #[trigger] stamp(ts,k) <= right ==> lo <= k < hi
}

proof fn lemma_window_covers(ts: Seq<ExactRat>, i: int, dm: ExactRat, dp: ExactRat, lo: int, hi: int)
    requires monotone_times_spec(ts), dm.wf(), dp.wf(), window_bounds(ts,i,dm,dp,lo,hi),
    ensures covers(ts,lo,hi,stamp(ts,i)-lra_rat_value(dm.view_rat()),stamp(ts,i)+lra_rat_value(dp.view_rat())),
{
    let a = ts[i].view_rat();
    let m = dm.view_rat();
    let p = dp.view_rat();
    lemma_time_shift(a,m);
    lemma_time_shift(a,p);
    assert forall|k: int| 0 <= k < ts.len()
        && stamp(ts,i)-lra_rat_value(m) <= #[trigger] stamp(ts,k) <= stamp(ts,i)+lra_rat_value(p)
        implies lo <= k < hi by {
        lemma_real_fraction_order(ts[k].view_rat(),rat_sub(a,m));
        lemma_real_fraction_order(rat_add(a,p),ts[k].view_rat());
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_formula_local(
    f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int, left: real, right: real,
)
    requires
        t.wf_spec(), 0 <= i < t.ts_spec().len(), covers(t.ts_spec(),lo,hi,left,right),
        lra_formula_wf(f), lra_formula_guarded_adom(f),
        within_horizon(f,stamp(t.ts_spec(),i),left,right),
    ensures
        lo <= i < hi,
        lra_eval_tree(lra_formula_eval_tree(f),t,i,env,lo,hi) ==
            lra_eval_tree(lra_formula_eval_tree(f),t,i,env,0,t.ts_spec().len() as int),
    decreases f,
{
    reveal_with_fuel(lra_eval_tree,3);
    let ts = t.ts_spec();
    let n = ts.len() as int;
    lemma_horizon_positive(f);
    assert(lo <= i < hi);
    match f {
        LraFormula::Unary(op,p) => {
            let child = lra_formula_eval_tree(*p);
            match op {
                LraUnary::Neg => lemma_formula_local(*p,t,i,env,lo,hi,left,right),
                LraUnary::ExR | LraUnary::ExAdom => {
                    assert forall|a: real| #![trigger Seq::<real>::empty().push(a)]
                        lra_eval_tree(child,t,i,seq![a]+env,lo,hi) ==
                            lra_eval_tree(child,t,i,seq![a]+env,0,n)
                        && (op == LraUnary::ExAdom && lra_eval_tree(child,t,i,seq![a]+env,lo,hi)
                            ==> lra_eval_active_domain(t,a,lo,hi) && lra_eval_active_domain(t,a,0,n)) by {
                        let e = seq![a]+env;
                        lemma_formula_local(*p,t,i,e,lo,hi,left,right);
                        if op == LraUnary::ExAdom && lra_eval_tree(child,t,i,e,lo,hi) {
                            assert(e[0] == a);
                            lemma_guard_member(*p,t,i,e,lo,hi,0);
                            lemma_guard_member(*p,t,i,e,0,n,0);
                        }
                    }
                    assert(lra_eval_tree(lra_formula_eval_tree(f),t,i,env,lo,hi) == lra_eval_tree(lra_formula_eval_tree(f),t,i,env,0,n));
                },
                LraUnary::Prev(iv) | LraUnary::Once(iv)
                | LraUnary::Next(iv) | LraUnary::Eventually(iv) => {
                    lemma_span(iv);
                    let back = op is Prev || op is Once;
                    assert forall|j: int| #![trigger ts[j]] 0 <= j < n
                        && (if back { j <= i && lra_real_interval(iv,stamp(ts,i)-stamp(ts,j)) }
                            else { i <= j && lra_real_interval(iv,stamp(ts,j)-stamp(ts,i)) })
                        implies lo <= j < hi &&
                            lra_eval_tree(child,t,j,env,lo,hi) == lra_eval_tree(child,t,j,env,0,n) by {
                        lemma_formula_local(*p,t,j,env,lo,hi,left,right);
                    }
                    assert(lra_eval_tree(lra_formula_eval_tree(f),t,i,env,lo,hi) == lra_eval_tree(lra_formula_eval_tree(f),t,i,env,0,n));
                },
            }
        },
        LraFormula::Binary(op,p,q) => match op {
            LraBinary::Conj | LraBinary::Disj => {
                lemma_formula_local(*p,t,i,env,lo,hi,left,right);
                lemma_formula_local(*q,t,i,env,lo,hi,left,right);
            },
            LraBinary::Since(iv) | LraBinary::Until(iv) => {
                lemma_span(iv);
                let back = op is Since;
                let lhs = lra_formula_eval_tree(*p);
                let rhs = lra_formula_eval_tree(*q);
                assert forall|j: int| #![trigger ts[j]] 0 <= j < n
                    && (if back { j <= i && lra_real_interval(iv,stamp(ts,i)-stamp(ts,j)) }
                        else { i <= j && lra_real_interval(iv,stamp(ts,j)-stamp(ts,i)) })
                    implies {
                        &&& lo <= j < hi
                        &&& lra_eval_tree(rhs,t,j,env,lo,hi) == lra_eval_tree(rhs,t,j,env,0,n)
                        &&& (forall|k: int| #![trigger lra_eval_in_range(k,lo,hi)] #![trigger lra_eval_in_range(k,0,n)] (if back { j < k <= i } else { i <= k < j }) ==>
                            lra_eval_in_range(k,lo,hi) && lra_eval_in_range(k,0,n) && lra_eval_tree(lhs,t,k,env,lo,hi) == lra_eval_tree(lhs,t,k,env,0,n))
                    } by {
                    lemma_formula_local(*q,t,j,env,lo,hi,left,right);
                    assert forall|k: int| #![trigger lra_eval_in_range(k,lo,hi)] #![trigger lra_eval_in_range(k,0,n)] (if back { j < k <= i } else { i <= k < j }) implies
                        lra_eval_in_range(k,lo,hi) && lra_eval_in_range(k,0,n) && lra_eval_tree(lhs,t,k,env,lo,hi) == lra_eval_tree(lhs,t,k,env,0,n) by {
                        if back {
                            lemma_stamp_order(ts,j,k);
                            lemma_stamp_order(ts,k,i);
                        } else {
                            lemma_stamp_order(ts,i,k);
                            lemma_stamp_order(ts,k,j);
                        }
                        lemma_formula_local(*p,t,k,env,lo,hi,left,right);
                    }
                }
                assert(lra_eval_tree(lra_formula_eval_tree(f),t,i,env,lo,hi) == lra_eval_tree(lra_formula_eval_tree(f),t,i,env,0,n));
            },
        },
        _ => {},
    }
}


pub(crate) proof fn lemma_core_formula_window_local(
    f: CoreFormula, t: IndexedTrace, i: usize, env: Seq<ExactRat>,
    past: ExactRat, future: ExactRat, lo: int, hi: int,
)
    requires
        core_formula_all_wf_spec(f),
        crate::lra_rqc_philly::core_formula_guarded_adom_spec(f),
        t.wf_spec(), i < t.ts_spec().len(), past.wf(), future.wf(),
        lra_formula_horizon(lra_formula_view(f)) ==
            (Some(lra_rat_value(past.view_rat())), Some(lra_rat_value(future.view_rat()))),
        window_bounds(t.ts_spec(), i as int, past, future, lo, hi),
    ensures
        eval_lra_formula_bounds(lra_formula_view(f), t, i as int, core_lra_real_env(env), lo, hi)
            == eval_lra_spec(f, t, i, env),
{
    let ts = t.ts_spec();
    let a = i as int;
    lemma_window_covers(ts,a,past,future,lo,hi);
    lemma_formula_local(lra_formula_view(f),t,a,core_lra_real_env(env),lo,hi,
        stamp(ts,a)-lra_rat_value(past.view_rat()),stamp(ts,a)+lra_rat_value(future.view_rat()));
}

pub(crate) proof fn lemma_core_horizon(f: CoreFormula, dm: ExactRat, dp: ExactRat)
    requires
        core_formula_all_wf_spec(f), dm.wf(), dp.wf(),
        lra_formula_horizon(lra_formula_view(f)) ==
            (Some(lra_rat_value(dm.view_rat())), Some(lra_rat_value(dp.view_rat()))),
    ensures rat_le(rat_zero(),dm.view_rat()), rat_le(rat_zero(),dp.view_rat()),
{
    lemma_horizon_positive(lra_formula_view(f));
    lemma_real_fraction_order(rat_zero(),dm.view_rat());
    lemma_real_fraction_order(rat_zero(),dp.view_rat());
    assert(0real / 1real == 0real) by (nonlinear_arith);
}

proof fn lemma_rows_index(rels: Seq<(String, Vec<Vec<ExactInt>>)>, name: String)
    requires presburger_rows_for(rels,name).len() > 0,
    ensures exists|i: int| 0 <= i < rels.len() && (#[trigger] rels[i]).1@ == presburger_rows_for(rels,name),
    decreases rels.len(),
{
    if rels[0].0@ == name@ {
        assert(rels[0].1@ == presburger_rows_for(rels,name));
    } else {
        let rest = rels.drop_first();
        lemma_rows_index(rest,name);
        let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).1@ == presburger_rows_for(rest,name);
        assert(rels[i+1] == rest[i]);
    }
}

proof fn lemma_int_relation(s: IntSnapshot, name: String, args: Seq<usize>, e: Seq<int>, v: nat)
    requires
        presburger_formula_rel_holds(s,name,args,e), v < e.len(),
        exists|k: int| 0 <= k < args.len() && (#[trigger] args[k]) as nat == v,
    ensures int_snapshot_contains_spec(s,e[v as int]),
{
    let rows = presburger_rows_for(s.relations_spec(),name);
    let r = choose|r: int| 0 <= r < rows.len() && (#[trigger] rows[r])@.len() == args.len()
        && (forall|k: int| 0 <= k < args.len() ==> (#[trigger] rows[r]@[k]).view_int()
            == crate::lia_compiler::presburger_env_at(e,args[k]));
    let k = choose|k: int| 0 <= k < args.len() && (#[trigger] args[k]) as nat == v;
    lemma_rows_index(s.relations_spec(),name);
    let i = choose|i: int| 0 <= i < s.relations_spec().len() && (#[trigger] s.relations_spec()[i]).1@ == rows;
    assert(s.relations_spec()[i].1@[r]@[k].view_int() == e[v as int]);
}

#[verifier::spinoff_prover]
proof fn lemma_int_guard(
    f: IntFormula, t: IntIndexedTrace, i: int, lo: int, hi: int, e: Seq<int>, v: nat,
)
    requires
        0 <= lo <= i < hi <= t.snapshots_spec().len(), v < e.len(), presburger_int_binds_at(v,f),
        presburger_eval_formula(f,t,i,lo,hi,e),
    ensures presburger_value_in_window(t,lo,hi,e[v as int]),
    decreases f,
{
    reveal_with_fuel(presburger_eval_formula,2);
    if presburger_value_in_window(t,lo,hi,e[v as int]) { return; }
    match f {
        IntFormula::Atom(_) | IntFormula::Tp(_) | IntFormula::Neg(_) => {},
        IntFormula::Rel { rel,args } => lemma_int_relation(t.snapshots_spec()[i],rel,args@,e,v),
        IntFormula::Prev(_,p) => lemma_int_guard(*p,t,i-1,lo,hi,e,v),
        IntFormula::Next(_,p) => lemma_int_guard(*p,t,i+1,lo,hi,e,v),
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) => {
            if presburger_int_binds_at(v,*p) && presburger_eval_formula(*p,t,i,lo,hi,e) {
                lemma_int_guard(*p,t,i,lo,hi,e,v);
            } else {
                lemma_int_guard(*q,t,i,lo,hi,e,v);
            }
        },
        IntFormula::Once(_,q) | IntFormula::Eventually(_,q)
        | IntFormula::Since(_,_,q) | IntFormula::Until(_,_,q) => {
            assert forall|j: int| #[trigger] presburger_int_range(j,lo,hi)
                implies !presburger_eval_formula(*q,t,j,lo,hi,e) by {
                if presburger_eval_formula(*q,t,j,lo,hi,e) {
                    lemma_int_guard(*q,t,j,lo,hi,e,v);
                }
            }
        },
        IntFormula::ExZ(p) | IntFormula::ExAdom(p) => {
            assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
                !presburger_eval_formula(*p,t,i,lo,hi,seq![a]+e) by {
                if presburger_eval_formula(*p,t,i,lo,hi,seq![a]+e) {
                    assert((seq![a]+e)[v as int+1] == e[v as int]);
                    lemma_int_guard(*p,t,i,lo,hi,seq![a]+e,v+1);
                }
            }
        },
    }
}

// Integer formulas have integer data, but the metric clock is still rational.
spec fn valid_span(x: Option<(int,int)>) -> bool {
    x.is_some() && x.unwrap().1 > 0 && 0real <= lra_rat_value(x.unwrap())
}

spec fn width(x: Option<(int,int)>) -> real {
    lra_rat_value(x.unwrap())
}

proof fn lemma_int_max(x: Option<(int,int)>, y: Option<(int,int)>)
    requires valid_span(x), valid_span(y),
    ensures
        valid_span(presburger_horizon_max(x,y)),
        width(x) <= width(presburger_horizon_max(x,y)),
        width(y) <= width(presburger_horizon_max(x,y)),
{
    lemma_real_fraction_order(x.unwrap(),y.unwrap());
}

proof fn lemma_int_add(iv: Interval, x: Option<(int,int)>)
    requires iv.well_formed_spec(), presburger_upper_span(iv).is_some(), valid_span(x),
    ensures
        valid_span(presburger_horizon_add(presburger_upper_span(iv),x)),
        width(presburger_horizon_add(presburger_upper_span(iv),x)) ==
            width(presburger_upper_span(iv)) + width(x),
{
    lemma_span(iv);
    lemma_time_shift(presburger_upper_span(iv).unwrap(),x.unwrap());
}

spec fn int_contains(f: IntFormula, x: real, l: real, r: real) -> bool {
    let h = presburger_horizon(f);
    h.0.is_some() && h.1.is_some() && l <= x-width(h.0) && x+width(h.1) <= r
}

proof fn lemma_int_span(f: IntFormula)
    requires int_formula_intervals_wf_spec(f),
        presburger_horizon(f).0.is_some(), presburger_horizon(f).1.is_some(),
    ensures valid_span(presburger_horizon(f).0), valid_span(presburger_horizon(f).1),
    decreases f,
{
    match f {
        IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => lemma_int_span(*p),
        IntFormula::Once(iv,p) | IntFormula::Prev(iv,p)
        | IntFormula::Next(iv,p) | IntFormula::Eventually(iv,p) => {
            lemma_int_span(*p);
            let h = presburger_horizon(*p);
            lemma_int_add(iv,h.0);
            lemma_int_add(iv,h.1);
        },
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
        | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
            lemma_int_span(*p);
            lemma_int_span(*q);
            let a = presburger_horizon(*p);
            let b = presburger_horizon(*q);
            lemma_int_max(a.0,b.0);
            lemma_int_max(a.1,b.1);
            match f {
                IntFormula::Since(iv,_,_) => lemma_int_add(iv,presburger_horizon_max(a.0,b.0)),
                IntFormula::Until(iv,_,_) => lemma_int_add(iv,presburger_horizon_max(a.1,b.1)),
                _ => {},
            }
        },
        _ => { assert(0real / 1real == 0real) by (nonlinear_arith); },
    }
}

proof fn lemma_int_step(iv: Interval, x: ExactRat, y: ExactRat)
    requires iv.well_formed_spec(), presburger_upper_span(iv).is_some(),
        x.wf(), y.wf(), iv.contains_rat_spec(rat_sub(x.view_rat(),y.view_rat())),
    ensures 0real <= lra_rat_value(x.view_rat())-lra_rat_value(y.view_rat()) <= width(presburger_upper_span(iv)),
{
    lemma_span(iv);
    let d = rat_sub(x.view_rat(),y.view_rat());
    lemma_time_shift(x.view_rat(),y.view_rat());
    lemma_real_fraction_order(iv.left.view_rat(),d);
    lemma_real_fraction_order(d,presburger_upper_span(iv).unwrap());
    assert(lra_real_interval(iv,lra_rat_value(d)));
}

spec fn step(ts: Seq<ExactRat>, i: int, j: int, back: bool, iv: Interval) -> bool {
    if back {
        j <= i && iv.contains_rat_spec(rat_sub(ts[i].view_rat(),ts[j].view_rat()))
    } else {
        i <= j && iv.contains_rat_spec(rat_sub(ts[j].view_rat(),ts[i].view_rat()))
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_int_local(
    f: IntFormula, t: IntIndexedTrace, i: int, e: Seq<int>, lo: int, hi: int, left: real, right: real,
)
    requires
        t.wf_spec(), 0 <= i < t.ts_spec().len(), covers(t.ts_spec(),lo,hi,left,right),
        int_formula_intervals_wf_spec(f), int_formula_guarded_adom_spec(f),
        int_contains(f,stamp(t.ts_spec(),i),left,right),
    ensures
        lo <= i < hi,
        presburger_eval_formula(f,t,i,lo,hi,e) ==
            presburger_eval_formula(f,t,i,0,t.ts_spec().len() as int,e),
    decreases f,
{
    reveal_with_fuel(presburger_eval_formula,2);
    let ts = t.ts_spec();
    let n = ts.len() as int;
    lemma_int_span(f);
    assert(lo <= i < hi);
    match f {
        IntFormula::Neg(p) => lemma_int_local(*p,t,i,e,lo,hi,left,right),
        IntFormula::ExZ(p) | IntFormula::ExAdom(p) => {
            assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
                presburger_eval_formula(*p,t,i,lo,hi,seq![a]+e) ==
                    presburger_eval_formula(*p,t,i,0,n,seq![a]+e)
                && (f is ExAdom && presburger_eval_formula(*p,t,i,lo,hi,seq![a]+e)
                    ==> presburger_value_in_window(t,lo,hi,a) && presburger_value_in_window(t,0,n,a)) by {
                let env = seq![a]+e;
                lemma_int_local(*p,t,i,env,lo,hi,left,right);
                if f is ExAdom && presburger_eval_formula(*p,t,i,lo,hi,env) {
                    assert(env[0] == a);
                    lemma_int_guard(*p,t,i,lo,hi,env,0);
                    lemma_int_guard(*p,t,i,0,n,env,0);
                }
            }
        },
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) => {
            lemma_int_span(*p);
            lemma_int_span(*q);
            let a = presburger_horizon(*p);
            let b = presburger_horizon(*q);
            lemma_int_max(a.0,b.0);
            lemma_int_max(a.1,b.1);
            lemma_int_local(*p,t,i,e,lo,hi,left,right);
            lemma_int_local(*q,t,i,e,lo,hi,left,right);
        },
        IntFormula::Prev(iv,p) | IntFormula::Once(iv,p)
        | IntFormula::Next(iv,p) | IntFormula::Eventually(iv,p) => {
            let back = f is Prev || f is Once;
            lemma_int_span(*p);
            let h = presburger_horizon(*p);
            lemma_int_add(iv,h.0);
            lemma_int_add(iv,h.1);
            assert forall|j: int| #![trigger presburger_int_range(j,0,n)]
                #![trigger presburger_int_range(j,lo,hi)]
                0 <= j < n && step(ts,i,j,back,iv) implies
                    presburger_int_range(j,lo,hi) && presburger_int_range(j,0,n)
                    && presburger_eval_formula(*p,t,j,lo,hi,e) == presburger_eval_formula(*p,t,j,0,n,e) by {
                if back { lemma_int_step(iv,ts[i],ts[j]); }
                else { lemma_int_step(iv,ts[j],ts[i]); }
                lemma_int_local(*p,t,j,e,lo,hi,left,right);
            }
            assert(presburger_int_range(i-1,0,n) == (0 < i));
            assert(presburger_int_range(i+1,0,n) == (i+1 < n));
        },
        IntFormula::Since(iv,p,q) | IntFormula::Until(iv,p,q) => {
            let back = f is Since;
            lemma_int_span(*p);
            lemma_int_span(*q);
            let a = presburger_horizon(*p);
            let b = presburger_horizon(*q);
            lemma_int_max(a.0,b.0);
            lemma_int_max(a.1,b.1);
            lemma_int_add(iv,presburger_horizon_max(a.0,b.0));
            lemma_int_add(iv,presburger_horizon_max(a.1,b.1));
            assert forall|j: int| #![trigger presburger_int_range(j,0,n)]
                #![trigger presburger_int_range(j,lo,hi)]
                0 <= j < n && step(ts,i,j,back,iv) implies {
                    &&& presburger_int_range(j,lo,hi) && presburger_int_range(j,0,n)
                    &&& presburger_eval_formula(*q,t,j,lo,hi,e) == presburger_eval_formula(*q,t,j,0,n,e)
                    &&& (forall|k: int| #![trigger presburger_int_range(k,lo,hi)]
                        #![trigger presburger_int_range(k,0,n)] (if back { j < k <= i } else { i <= k < j }) ==>
                        presburger_int_range(k,lo,hi) && presburger_int_range(k,0,n)
                        && presburger_eval_formula(*p,t,k,lo,hi,e) == presburger_eval_formula(*p,t,k,0,n,e))
                } by {
                if back { lemma_int_step(iv,ts[i],ts[j]); }
                else { lemma_int_step(iv,ts[j],ts[i]); }
                lemma_int_local(*q,t,j,e,lo,hi,left,right);
                assert(presburger_int_range(j,lo,hi) && presburger_int_range(j,0,n));
                assert(presburger_eval_formula(*q,t,j,lo,hi,e) == presburger_eval_formula(*q,t,j,0,n,e));
                assert forall|k: int| #![trigger presburger_int_range(k,lo,hi)]
                    #![trigger presburger_int_range(k,0,n)] (if back { j < k <= i } else { i <= k < j }) implies
                    (presburger_int_range(k,lo,hi) && presburger_int_range(k,0,n)
                    && presburger_eval_formula(*p,t,k,lo,hi,e) == presburger_eval_formula(*p,t,k,0,n,e)) by {
                    if back {
                        lemma_stamp_order(ts,j,k);
                        lemma_stamp_order(ts,k,i);
                    } else {
                        lemma_stamp_order(ts,i,k);
                        lemma_stamp_order(ts,k,j);
                    }
                    lemma_int_local(*p,t,k,e,lo,hi,left,right);
                }
            }
        },
        _ => {},
    }
}

pub(crate) proof fn lemma_int_formula_window_local(
    f: IntFormula, t: IntIndexedTrace, i: usize, env: Seq<ExactInt>,
    past: ExactRat, future: ExactRat, lo: int, hi: int,
)
    requires
        int_formula_intervals_wf_spec(f), int_formula_guarded_adom_spec(f),
        t.wf_spec(), i < t.ts_spec().len(), past.wf(), future.wf(),
        presburger_horizon(f).0.is_some(), presburger_horizon(f).1.is_some(),
        rat_eq(presburger_horizon(f).0.unwrap(),past.view_rat()),
        rat_eq(presburger_horizon(f).1.unwrap(),future.view_rat()),
        window_bounds(t.ts_spec(),i as int,past,future,lo,hi),
    ensures
        presburger_eval_formula(f,t,i as int,lo,hi,env.map_values(|v: ExactInt| v.view_int()))
            == eval_lia_spec(f,t,i,env),
{
    let ts = t.ts_spec();
    let a = i as int;
    let h = presburger_horizon(f);
    lemma_int_span(f);
    lemma_real_fraction_order(h.0.unwrap(),past.view_rat());
    lemma_real_fraction_order(h.1.unwrap(),future.view_rat());
    lemma_window_covers(ts,a,past,future,lo,hi);
    lemma_int_local(f,t,a,env.map_values(|v: ExactInt| v.view_int()),lo,hi,
        stamp(ts,a)-width(h.0),stamp(ts,a)+width(h.1));
}
} // verus!
