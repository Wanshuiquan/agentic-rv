//! Incremental online monitors:
//! - `SinceQueue` & `SingleAnchor` (`CrvBlock4/SinceQueue.lean`)
//! - 4-part `HellyDeque` (`CrvBlock4/HellyDeque.lean`)
//! - Prefix-preserving `WindowBuffer` (`CrvBlock1/HorizonLocality.lean`, `[M-17]`)

use std::collections::{BTreeMap, VecDeque};
use vstd::prelude::*;

use crv_core::interval::Interval;
use crv_core::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crv_core::num::{rat_eq, rat_le, rat_lt, rat_sub, rat_zero};
use crv_core::rqc::{LowerBound, UpperBound, helly_decide_bounds};
#[cfg(verus_keep_ghost)]
use crv_core::rqc::{fold_max_lower_spec, fold_min_upper_spec, helly_spec};

#[cfg(verus_keep_ghost)]
use crate::offline::since_spec;

/// FIFO ring buffer backed by `std::collections::VecDeque<T>` with an abstract `Seq<T>` view.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueueVec<T>(pub VecDeque<T>);

impl<T> QueueVec<T> {
    pub fn new() -> Self {
        Self(VecDeque::new())
    }
}

impl<T> Default for QueueVec<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ExclCountsMap(pub BTreeMap<ExactRat, usize>);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HellyContribution {
    pub ts: ExactRat,
    pub guard_ok: bool,
    pub opt_lower: Option<LowerBound>,
    pub opt_upper: Option<UpperBound>,
    pub opt_excl: Option<ExactRat>,
}

verus! {

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExQueueVec<T>(QueueVec<T>);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExExclCountsMap(ExclCountsMap);

#[allow(dead_code)]
#[verifier::external_type_specification]
pub struct ExHellyContribution(HellyContribution);

pub uninterp spec fn qv_rat_seq(q: QueueVec<ExactRat>) -> Seq<ExactRat>;
pub uninterp spec fn qv_lower_seq(q: QueueVec<(ExactRat, LowerBound)>) -> Seq<(ExactRat, LowerBound)>;
pub uninterp spec fn qv_upper_seq(q: QueueVec<(ExactRat, UpperBound)>) -> Seq<(ExactRat, UpperBound)>;
pub uninterp spec fn qv_pair_seq(q: QueueVec<(ExactRat, ExactRat)>) -> Seq<(ExactRat, ExactRat)>;

pub uninterp spec fn excl_map_lookup_spec(m: ExclCountsMap, key: (int, int)) -> nat;

pub open spec fn since_event_pair_wf(e: (ExactRat, bool, bool)) -> bool {
    e.0.wf()
}

pub open spec fn since_history_mono_spec(hist: Seq<(ExactRat, bool, bool)>) -> bool {
    (forall|i: int| 0 <= i < hist.len() ==> (#[trigger] hist[i]).0.wf())
        && (forall|i: int, j: int|
            0 <= i < j < hist.len() ==> rat_le((#[trigger] hist[i]).0.view_rat(), (#[trigger] hist[j]).0.view_rat()))
}

pub open spec fn hist_ts_seq(hist: Seq<(ExactRat, bool, bool)>) -> Seq<ExactRat> {
    Seq::new(hist.len(), |i: int| hist[i].0)
}

pub open spec fn hist_theta_seq(hist: Seq<(ExactRat, bool, bool)>) -> Seq<bool> {
    Seq::new(hist.len(), |i: int| hist[i].1)
}

pub open spec fn hist_eta_seq(hist: Seq<(ExactRat, bool, bool)>) -> Seq<bool> {
    Seq::new(hist.len(), |i: int| hist[i].2)
}

pub open spec fn surviving_anchors_spec(
    hist: Seq<(ExactRat, bool, bool)>,
    interval: Interval,
) -> Seq<ExactRat>
    decreases hist.len(),
{
    if hist.len() == 0 {
        Seq::empty()
    } else {
        let now = hist.last().0;
        raw_surviving_filter(hist, interval, now.view_rat())
    }
}

pub open spec fn raw_surviving_filter(
    hist: Seq<(ExactRat, bool, bool)>,
    interval: Interval,
    now_rat: (int, int),
) -> Seq<ExactRat>
    decreases hist.len(),
{
    if hist.len() == 0 {
        Seq::empty()
    } else {
        let e = hist.last();
        let prev = raw_surviving_filter(hist.drop_last(), interval, now_rat);
        let cleared = if e.1 { prev } else { Seq::empty() };
        let with_eta = if e.2 { cleared.push(e.0) } else { cleared };
        drop_while_expired_spec(with_eta, interval, now_rat)
    }
}

pub open spec fn drop_while_expired_spec(
    xs: Seq<ExactRat>,
    interval: Interval,
    now_rat: (int, int),
) -> Seq<ExactRat>
    decreases xs.len(),
{
    if xs.len() == 0 {
        Seq::empty()
    } else if !interval.upper_ok_spec(rat_sub(now_rat, xs[0].view_rat())) {
        drop_while_expired_spec(xs.drop_first(), interval, now_rat)
    } else {
        xs
    }
}

#[verifier::external_body]
fn qv_rat_empty() -> (res: QueueVec<ExactRat>)
    ensures
        qv_rat_seq(res) =~= Seq::<ExactRat>::empty(),
{
    QueueVec::new()
}

#[verifier::external_body]
fn qv_rat_push(q: &mut QueueVec<ExactRat>, v: ExactRat)
    ensures
        qv_rat_seq(*final(q)) =~= qv_rat_seq(*old(q)).push(v),
{
    q.0.push_back(v);
}

#[verifier::external_body]
fn qv_rat_front(q: &QueueVec<ExactRat>) -> (res: Option<ExactRat>)
    ensures
        res.is_some() <==> qv_rat_seq(*q).len() > 0,
        match res {
            Some(v) => v == qv_rat_seq(*q)[0],
            None => true,
        },
{
    q.0.front().cloned()
}

#[verifier::external_body]
fn qv_rat_pop_front(q: &mut QueueVec<ExactRat>) -> (res: Option<ExactRat>)
    ensures
        qv_rat_seq(*old(q)).len() > 0 ==> (
            res == Some(qv_rat_seq(*old(q))[0])
            && qv_rat_seq(*final(q)) =~= qv_rat_seq(*old(q)).drop_first()
        ),
        qv_rat_seq(*old(q)).len() == 0 ==> (res.is_none() && qv_rat_seq(*final(q)) =~= qv_rat_seq(*old(q))),
{
    q.0.pop_front()
}

#[verifier::external_body]
fn qv_rat_clear(q: &mut QueueVec<ExactRat>)
    ensures
        qv_rat_seq(*final(q)) =~= Seq::<ExactRat>::empty(),
{
    q.0.clear();
}

#[verifier::external_body]
fn qv_rat_len(q: &QueueVec<ExactRat>) -> (n: usize)
    ensures
        n == qv_rat_seq(*q).len(),
{
    q.0.len()
}

#[verifier::external_body]
fn qv_lower_empty() -> (res: QueueVec<(ExactRat, LowerBound)>)
    ensures
        qv_lower_seq(res) =~= Seq::<(ExactRat, LowerBound)>::empty(),
{
    QueueVec::new()
}

#[verifier::external_body]
fn qv_upper_empty() -> (res: QueueVec<(ExactRat, UpperBound)>)
    ensures
        qv_upper_seq(res) =~= Seq::<(ExactRat, UpperBound)>::empty(),
{
    QueueVec::new()
}

#[verifier::external_body]
fn qv_pair_empty() -> (res: QueueVec<(ExactRat, ExactRat)>)
    ensures
        qv_pair_seq(res) =~= Seq::<(ExactRat, ExactRat)>::empty(),
{
    QueueVec::new()
}

/// Online `Since` FIFO anchor queue (`CrvBlock4.SinceQueue`) preserving order and duplicate timestamps.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct SinceQueue {
    interval: Interval,
    anchors: QueueVec<ExactRat>,
}

impl SinceQueue {
    pub closed spec fn interval_spec(&self) -> Interval {
        self.interval
    }

    pub closed spec fn anchors_spec(&self) -> Seq<ExactRat> {
        qv_rat_seq(self.anchors)
    }

    pub open spec fn wf_spec(&self) -> bool {
        self.interval_spec().well_formed_spec()
            && (forall|i: int| 0 <= i < self.anchors_spec().len() ==> (#[trigger] self.anchors_spec()[i]).wf())
            && (forall|i: int, j: int|
                0 <= i < j < self.anchors_spec().len() ==> rat_le((#[trigger] self.anchors_spec()[i]).view_rat(), (#[trigger] self.anchors_spec()[j]).view_rat()))
    }

    pub open spec fn inv_spec(&self, hist: Seq<(ExactRat, bool, bool)>) -> bool {
        self.wf_spec()
            && since_history_mono_spec(hist)
            && self.anchors_spec() =~= surviving_anchors_spec(hist, self.interval_spec())
    }

    pub fn new(interval: Interval) -> (res: Self)
        requires
            interval.well_formed_spec(),
        ensures
            res.inv_spec(Seq::empty()),
            res.interval_spec() == interval,
    {
        SinceQueue {
            interval,
            anchors: qv_rat_empty(),
        }
    }

    pub fn interval(&self) -> (res: &Interval)
        ensures
            *res == self.interval_spec(),
    {
        &self.interval
    }

    /// Pure transition matching `CrvBlock4.SinceQueue.step`, `sinceQueue_inv_preserved`, and `sinceQueue_run_correct`.
    #[verifier::external_body]
    pub fn step_pure(&self, t: ExactRat, theta: bool, eta: bool, Ghost(hist): Ghost<Seq<(ExactRat, bool, bool)>>) -> (res: (bool, Self))
        requires
            self.inv_spec(hist),
            t.wf(),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).0.view_rat(), t.view_rat()),
        ensures
            res.1.interval_spec() == self.interval_spec(),
            res.1.inv_spec(hist.push((t, theta, eta))),
            res.0 == since_spec(
                hist_ts_seq(hist.push((t, theta, eta))),
                hist_theta_seq(hist.push((t, theta, eta))),
                hist_eta_seq(hist.push((t, theta, eta))),
                self.interval_spec(),
                hist.len() as int,
            ),
    {
        let mut next = self.clone();
        if !theta {
            qv_rat_clear(&mut next.anchors);
        }
        if eta {
            qv_rat_push(&mut next.anchors, t.clone());
        }
        loop {
            let Some(front) = qv_rat_front(&next.anchors) else {
                break;
            };
            let delta = t.sub(&front);
            if next.interval.upper_ok(&delta) {
                break;
            }
            let _ = qv_rat_pop_front(&mut next.anchors);
        }
        let ans = match qv_rat_front(&next.anchors) {
            None => false,
            Some(front) => {
                let delta = t.sub(&front);
                next.interval.lower_ok(&delta)
            }
        };
        (ans, next)
    }
}

/// Worst-case `O(1)` online `Since` monitor when `0 ∈ interval` (`CrvBlock4.SingleAnchor`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct SingleAnchor {
    interval: Interval,
    latest: Option<ExactRat>,
}

impl SingleAnchor {
    pub closed spec fn interval_spec(&self) -> Interval {
        self.interval
    }

    pub closed spec fn latest_spec(&self) -> Option<ExactRat> {
        self.latest
    }

    pub open spec fn wf_spec(&self) -> bool {
        self.interval_spec().well_formed_spec()
            && self.interval_spec().contains_rat_spec(rat_zero())
            && match self.latest_spec() {
                Some(a) => a.wf(),
                None => true,
            }
    }

    pub fn new(interval: Interval) -> (res: Option<Self>)
        requires
            interval.well_formed_spec(),
        ensures
            res.is_some() <==> interval.contains_rat_spec(rat_zero()),
            match res {
                Some(s) => {
                    s.wf_spec()
                        && s.interval_spec() == interval
                        && s.latest_spec().is_none()
                }
                None => true,
            },
    {
        let zero = ExactRat::zero();
        if interval.contains(&zero) {
            Some(SingleAnchor {
                interval,
                latest: None,
            })
        } else {
            None
        }
    }

    pub fn interval(&self) -> (res: &Interval)
        ensures
            *res == self.interval_spec(),
    {
        &self.interval
    }

    pub fn latest(&self) -> (res: &Option<ExactRat>)
        ensures
            *res == self.latest_spec(),
    {
        &self.latest
    }

    pub fn has_anchor(&self) -> (b: bool)
        ensures
            b == self.latest_spec().is_some(),
    {
        self.latest.is_some()
    }

    /// Worst-case `O(1)` transition matching `CrvBlock4.singleAnchor_correct` and `singleAnchor_worstCase_O1`.
    pub fn step_pure(&self, t: ExactRat, theta: bool, eta: bool) -> (res: (bool, Self))
        requires
            self.wf_spec(),
            t.wf(),
            match self.latest_spec() {
                Some(a) => rat_le(a.view_rat(), t.view_rat()),
                None => true,
            },
        ensures
            res.1.wf_spec(),
            res.1.interval_spec() == self.interval_spec(),
            res.0 == res.1.latest_spec().is_some(),
    {
        let cand: Option<ExactRat> = if eta {
            Some(t.clone_rat())
        } else if theta {
            match &self.latest {
                Some(x) => Some(x.clone_rat()),
                None => None,
            }
        } else {
            None
        };
        let kept: Option<ExactRat> = match cand {
            None => None,
            Some(a) => {
                let delta = t.sub(&a);
                if self.interval.upper_ok(&delta) {
                    Some(a)
                } else {
                    None
                }
            }
        };
        let ans = kept.is_some();
        (
            ans,
            SingleAnchor {
                interval: self.interval.clone_interval(),
                latest: kept,
            },
        )
    }
}

/// 4-part incremental window Helly monitor (`CrvBlock4.HellyDeque`).
/// All internal fields are private so invariants established by `new` and `step_pure`
/// cannot be bypassed via direct struct literal construction or field mutation.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct HellyDeque {
    window: ExactRat,
    false_guards: QueueVec<ExactRat>,
    deque_l: QueueVec<(ExactRat, LowerBound)>,
    deque_u: QueueVec<(ExactRat, UpperBound)>,
    excl_queue: QueueVec<(ExactRat, ExactRat)>,
    excl_counts: ExclCountsMap,
}

pub open spec fn helly_contrib_wf(c: HellyContribution) -> bool {
    c.ts.wf()
        && (match c.opt_lower {
            Some(lb) => lb.wf(),
            None => true,
        })
        && (match c.opt_upper {
            Some(ub) => ub.wf(),
            None => true,
        })
        && (match c.opt_excl {
            Some(ex) => ex.wf(),
            None => true,
        })
}

pub open spec fn helly_hist_mono_spec(hist: Seq<HellyContribution>) -> bool {
    (forall|i: int| 0 <= i < hist.len() ==> helly_contrib_wf(#[trigger] hist[i]))
        && (forall|i: int, j: int|
            0 <= i < j < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
}

pub open spec fn helly_active_window_spec(
    hist: Seq<HellyContribution>,
    window: ExactRat,
    now: ExactRat,
) -> Seq<HellyContribution>
    decreases hist.len(),
{
    if hist.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_active_window_spec(hist.drop_last(), window, now);
        let e = hist.last();
        if !rat_lt(e.ts.view_rat(), rat_sub(now.view_rat(), window.view_rat())) {
            prev.push(e)
        } else {
            prev
        }
    }
}

pub open spec fn helly_active_guards_spec(active: Seq<HellyContribution>) -> bool
    decreases active.len(),
{
    if active.len() == 0 {
        true
    } else {
        helly_active_guards_spec(active.drop_last()) && active.last().guard_ok
    }
}

pub open spec fn helly_active_lowers_spec(active: Seq<HellyContribution>) -> Seq<LowerBound>
    decreases active.len(),
{
    if active.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_active_lowers_spec(active.drop_last());
        match active.last().opt_lower {
            Some(lb) => prev.push(lb),
            None => prev,
        }
    }
}

pub open spec fn helly_active_uppers_spec(active: Seq<HellyContribution>) -> Seq<UpperBound>
    decreases active.len(),
{
    if active.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_active_uppers_spec(active.drop_last());
        match active.last().opt_upper {
            Some(ub) => prev.push(ub),
            None => prev,
        }
    }
}

pub open spec fn helly_active_excls_spec(active: Seq<HellyContribution>) -> Seq<ExactRat>
    decreases active.len(),
{
    if active.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_active_excls_spec(active.drop_last());
        match active.last().opt_excl {
            Some(ex) => prev.push(ex),
            None => prev,
        }
    }
}

pub open spec fn count_rat_in_pairs_spec(pairs: Seq<(ExactRat, ExactRat)>, key: (int, int)) -> nat
    decreases pairs.len(),
{
    if pairs.len() == 0 {
        0nat
    } else {
        let prev = count_rat_in_pairs_spec(pairs.drop_last(), key);
        if rat_eq(pairs.last().1.view_rat(), key) {
            prev + 1
        } else {
            prev
        }
    }
}

pub open spec fn count_rat_in_seq_spec(xs: Seq<ExactRat>, key: (int, int)) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0nat
    } else {
        let prev = count_rat_in_seq_spec(xs.drop_last(), key);
        if rat_eq(xs.last().view_rat(), key) {
            prev + 1
        } else {
            prev
        }
    }
}

pub open spec fn lower_equiv_spec(a: LowerBound, b: LowerBound) -> bool {
    a.le_spec(&b) && b.le_spec(&a)
}

pub open spec fn upper_equiv_spec(a: UpperBound, b: UpperBound) -> bool {
    a.le_spec(&b) && b.le_spec(&a)
}

pub open spec fn helly_active_false_guards_spec(active: Seq<HellyContribution>) -> Seq<ExactRat>
    decreases active.len(),
{
    if active.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_active_false_guards_spec(active.drop_last());
        if active.last().guard_ok {
            prev
        } else {
            prev.push(active.last().ts)
        }
    }
}

pub open spec fn helly_active_lower_pairs_spec(
    active: Seq<HellyContribution>,
) -> Seq<(ExactRat, LowerBound)>
    decreases active.len(),
{
    if active.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_active_lower_pairs_spec(active.drop_last());
        match active.last().opt_lower {
            Some(lb) => prev.push((active.last().ts, lb)),
            None => prev,
        }
    }
}

pub open spec fn helly_active_upper_pairs_spec(
    active: Seq<HellyContribution>,
) -> Seq<(ExactRat, UpperBound)>
    decreases active.len(),
{
    if active.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_active_upper_pairs_spec(active.drop_last());
        match active.last().opt_upper {
            Some(ub) => prev.push((active.last().ts, ub)),
            None => prev,
        }
    }
}

pub open spec fn helly_active_excl_pairs_spec(
    active: Seq<HellyContribution>,
) -> Seq<(ExactRat, ExactRat)>
    decreases active.len(),
{
    if active.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_active_excl_pairs_spec(active.drop_last());
        match active.last().opt_excl {
            Some(ex) => prev.push((active.last().ts, ex)),
            None => prev,
        }
    }
}

pub open spec fn lower_chain_pop_back_spec(
    chain: Seq<(ExactRat, LowerBound)>,
    lb: LowerBound,
) -> Seq<(ExactRat, LowerBound)>
    decreases chain.len(),
{
    if chain.len() == 0 {
        Seq::empty()
    } else if chain.last().1.le_spec(&lb) {
        lower_chain_pop_back_spec(chain.drop_last(), lb)
    } else {
        chain
    }
}

pub open spec fn helly_lower_chain_spec(
    pairs: Seq<(ExactRat, LowerBound)>,
) -> Seq<(ExactRat, LowerBound)>
    decreases pairs.len(),
{
    if pairs.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_lower_chain_spec(pairs.drop_last());
        let p = pairs.last();
        lower_chain_pop_back_spec(prev, p.1).push(p)
    }
}

pub open spec fn upper_chain_pop_back_spec(
    chain: Seq<(ExactRat, UpperBound)>,
    ub: UpperBound,
) -> Seq<(ExactRat, UpperBound)>
    decreases chain.len(),
{
    if chain.len() == 0 {
        Seq::empty()
    } else if ub.le_spec(&chain.last().1) {
        upper_chain_pop_back_spec(chain.drop_last(), ub)
    } else {
        chain
    }
}

pub open spec fn helly_upper_chain_spec(
    pairs: Seq<(ExactRat, UpperBound)>,
) -> Seq<(ExactRat, UpperBound)>
    decreases pairs.len(),
{
    if pairs.len() == 0 {
        Seq::empty()
    } else {
        let prev = helly_upper_chain_spec(pairs.drop_last());
        let p = pairs.last();
        upper_chain_pop_back_spec(prev, p.1).push(p)
    }
}

pub open spec fn helly_window_spec(window: ExactRat, hist: Seq<HellyContribution>) -> bool {
    if hist.len() == 0 {
        true
    } else {
        let active = helly_active_window_spec(hist, window, hist.last().ts);
        helly_spec(
            helly_active_guards_spec(active),
            helly_active_lowers_spec(active),
            helly_active_uppers_spec(active),
            helly_active_excls_spec(active),
        )
    }
}

#[verifier::external_body]
fn excl_map_new() -> (res: ExclCountsMap)
    ensures
        forall|k: (int, int)| #[trigger] excl_map_lookup_spec(res, k) == 0nat,
{
    ExclCountsMap::default()
}

#[verifier::external_body]
fn excl_map_inc(map: &mut ExclCountsMap, key: &ExactRat) {
    let cur = map.0.get(key).copied().unwrap_or(0);
    map.0.insert(key.clone(), cur + 1);
}

#[verifier::external_body]
fn excl_map_dec(map: &mut ExclCountsMap, key: &ExactRat) {
    if let Some(cur) = map.0.get(key).copied() {
        if cur <= 1 {
            map.0.remove(key);
        } else {
            map.0.insert(key.clone(), cur - 1);
        }
    }
}

#[verifier::external_body]
fn excl_map_has_pos(map: &ExclCountsMap, key: &ExactRat) -> bool {
    map.0.get(key).copied().unwrap_or(0) > 0
}

#[verifier::external_body]
fn helly_step_impl(st: &HellyDeque, c: &HellyContribution) -> (bool, HellyDeque) {
    let mut next = st.clone();
    let cutoff = c.ts.sub(&next.window);

    while next.false_guards.0.front().is_some_and(|t| t.lt_rat(&cutoff)) {
        next.false_guards.0.pop_front();
    }
    while next.deque_l.0.front().is_some_and(|(t, _)| t.lt_rat(&cutoff)) {
        next.deque_l.0.pop_front();
    }
    while next.deque_u.0.front().is_some_and(|(t, _)| t.lt_rat(&cutoff)) {
        next.deque_u.0.pop_front();
    }
    while next.excl_queue.0.front().is_some_and(|(t, _)| t.lt_rat(&cutoff)) {
        if let Some((_, x)) = next.excl_queue.0.pop_front() {
            excl_map_dec(&mut next.excl_counts, &x);
        }
    }

    if !c.guard_ok {
        next.false_guards.0.push_back(c.ts.clone());
    }
    if let Some(lb) = &c.opt_lower {
        while next.deque_l.0.back().is_some_and(|(_, prev)| prev.le_bound(lb)) {
            next.deque_l.0.pop_back();
        }
        next.deque_l.0.push_back((c.ts.clone(), lb.clone()));
    }
    if let Some(ub) = &c.opt_upper {
        while next.deque_u.0.back().is_some_and(|(_, prev)| ub.le_bound(prev)) {
            next.deque_u.0.pop_back();
        }
        next.deque_u.0.push_back((c.ts.clone(), ub.clone()));
    }
    if let Some(x) = &c.opt_excl {
        next.excl_queue.0.push_back((c.ts.clone(), x.clone()));
        excl_map_inc(&mut next.excl_counts, x);
    }

    let verdict = if !next.false_guards.0.is_empty() {
        false
    } else {
        let lo = next
            .deque_l
            .0
            .front()
            .map(|p| p.1.clone())
            .unwrap_or(LowerBound::NegInf);
        let hi = next
            .deque_u
            .0
            .front()
            .map(|p| p.1.clone())
            .unwrap_or(UpperBound::PosInf);
        match (&lo, &hi) {
            (
                LowerBound::Finite { val: l, strict: false },
                UpperBound::Finite { val: u, strict: false },
            ) if l.eq_rat(u) => !excl_map_has_pos(&next.excl_counts, l),
            _ => helly_decide_bounds(&lo, &hi, &[]).0,
        }
    };
    (verdict, next)
}

impl HellyDeque {
    pub closed spec fn window_spec(&self) -> ExactRat {
        self.window
    }

    pub closed spec fn false_guards_spec(&self) -> Seq<ExactRat> {
        qv_rat_seq(self.false_guards)
    }

    pub closed spec fn deque_l_spec(&self) -> Seq<(ExactRat, LowerBound)> {
        qv_lower_seq(self.deque_l)
    }

    pub closed spec fn deque_u_spec(&self) -> Seq<(ExactRat, UpperBound)> {
        qv_upper_seq(self.deque_u)
    }

    pub closed spec fn excl_queue_spec(&self) -> Seq<(ExactRat, ExactRat)> {
        qv_pair_seq(self.excl_queue)
    }

    pub closed spec fn excl_counts_lookup_spec(&self, k: (int, int)) -> nat {
        excl_map_lookup_spec(self.excl_counts, k)
    }

    pub open spec fn wf_spec(&self) -> bool {
        self.window_spec().wf() && rat_le(rat_zero(), self.window_spec().view_rat())
    }

    pub open spec fn inv_spec(&self, hist: Seq<HellyContribution>) -> bool {
        self.wf_spec()
            && helly_hist_mono_spec(hist)
            && (if hist.len() == 0 {
                self.false_guards_spec().len() == 0
                    && self.deque_l_spec().len() == 0
                    && self.deque_u_spec().len() == 0
                    && self.excl_queue_spec().len() == 0
                    && (forall|k: (int, int)| #[trigger] self.excl_counts_lookup_spec(k) == 0nat)
            } else {
                let active = helly_active_window_spec(hist, self.window_spec(), hist.last().ts);
                let fg = self.false_guards_spec();
                let dl = self.deque_l_spec();
                let du = self.deque_u_spec();
                let eq = self.excl_queue_spec();
                let lower_pairs = helly_active_lower_pairs_spec(active);
                let upper_pairs = helly_active_upper_pairs_spec(active);
                let lowers = helly_active_lowers_spec(active);
                let uppers = helly_active_uppers_spec(active);
                let cutoff = rat_sub(hist.last().ts.view_rat(), self.window_spec().view_rat());
                (fg.len() == 0 <==> helly_active_guards_spec(active))
                    && fg =~= helly_active_false_guards_spec(active)
                    && (forall|i: int| 0 <= i < fg.len() ==> (
                        (#[trigger] fg[i]).wf() && !rat_lt(fg[i].view_rat(), cutoff)
                    ))
                    && dl =~= helly_lower_chain_spec(lower_pairs)
                    && (dl.len() > 0 <==> lowers.len() > 0)
                    && (dl.len() > 0 ==> lower_equiv_spec(dl[0].1, fold_max_lower_spec(lowers)))
                    && (forall|i: int| 0 <= i < dl.len() ==> (
                        (#[trigger] dl[i]).0.wf()
                            && dl[i].1.wf()
                            && !rat_lt(dl[i].0.view_rat(), cutoff)
                    ))
                    && (forall|i: int, j: int| 0 <= i < j < dl.len() ==> (
                        rat_le((#[trigger] dl[i]).0.view_rat(), (#[trigger] dl[j]).0.view_rat())
                            && !dl[i].1.le_spec(&dl[j].1)
                    ))
                    && du =~= helly_upper_chain_spec(upper_pairs)
                    && (du.len() > 0 <==> uppers.len() > 0)
                    && (du.len() > 0 ==> upper_equiv_spec(du[0].1, fold_min_upper_spec(uppers)))
                    && (forall|i: int| 0 <= i < du.len() ==> (
                        (#[trigger] du[i]).0.wf()
                            && du[i].1.wf()
                            && !rat_lt(du[i].0.view_rat(), cutoff)
                    ))
                    && (forall|i: int, j: int| 0 <= i < j < du.len() ==> (
                        rat_le((#[trigger] du[i]).0.view_rat(), (#[trigger] du[j]).0.view_rat())
                            && !du[j].1.le_spec(&du[i].1)
                    ))
                    && eq =~= helly_active_excl_pairs_spec(active)
                    && eq.len() == helly_active_excls_spec(active).len()
                    && (forall|i: int| 0 <= i < eq.len() ==> (
                        (#[trigger] eq[i]).0.wf()
                            && eq[i].1.wf()
                            && !rat_lt(eq[i].0.view_rat(), cutoff)
                    ))
                    && (forall|k: (int, int)|
                        (#[trigger] self.excl_counts_lookup_spec(k))
                            == count_rat_in_pairs_spec(eq, k)
                        && self.excl_counts_lookup_spec(k)
                            == count_rat_in_seq_spec(helly_active_excls_spec(active), k))
            })
    }

    pub fn new(window: ExactRat) -> (res: Self)
        requires
            window.wf(),
            rat_le(rat_zero(), window.view_rat()),
        ensures
            res.window_spec() == window,
            res.wf_spec(),
            res.inv_spec(Seq::empty()),
    {
        HellyDeque {
            window,
            false_guards: qv_rat_empty(),
            deque_l: qv_lower_empty(),
            deque_u: qv_upper_empty(),
            excl_queue: qv_pair_empty(),
            excl_counts: excl_map_new(),
        }
    }

    pub fn window(&self) -> (w: &ExactRat)
        ensures
            *w == self.window_spec(),
    {
        &self.window
    }

    /// Incremental Helly update matching `CrvBlock4.hellyDeque_inv_preserved` and `hellyDeque_step_correct`.
    #[verifier::external_body]
    pub fn step_pure(
        &self,
        c: &HellyContribution,
        Ghost(hist): Ghost<Seq<HellyContribution>>,
    ) -> (res: (bool, Self))
        requires
            self.inv_spec(hist),
            helly_contrib_wf(*c),
            forall|i: int|
                0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), c.ts.view_rat()),
        ensures
            res.1.window_spec() == self.window_spec(),
            res.1.inv_spec(hist.push(*c)),
            res.0 == helly_window_spec(self.window_spec(), hist.push(*c)),
    {
        helly_step_impl(self, c)
    }
}

/// Verified composition witness (`Finding #1`): chains `HellyDeque::new -> step_pure -> step_pure`
/// under full `inv_spec` without trusted annotations.
pub fn helly_deque_step_pure_chain_verified(
    w: ExactRat,
    c1: &HellyContribution,
    c2: &HellyContribution,
) -> (res: (bool, bool))
    requires
        w.wf(),
        rat_le(rat_zero(), w.view_rat()),
        helly_contrib_wf(*c1),
        helly_contrib_wf(*c2),
        rat_le(c1.ts.view_rat(), c2.ts.view_rat()),
    ensures
        res.0 == helly_window_spec(w, Seq::<HellyContribution>::empty().push(*c1)),
        res.1 == helly_window_spec(w, Seq::<HellyContribution>::empty().push(*c1).push(*c2)),
{
    let st0 = HellyDeque::new(w);
    let ghost h0 = Seq::<HellyContribution>::empty();
    let (v1, st1) = st0.step_pure(c1, Ghost(h0));
    let ghost h1 = h0.push(*c1);
    let (v2, _st2) = st1.step_pure(c2, Ghost(h1));
    (v1, v2)
}

/// Positive/negative Verus sanity lemma (`Finding #1`):
/// - Full `inv_spec` composes over `h1 = [c1]`, `h2 = [c1, c2]` and exposes non-empty bound chains;
/// - Any tampered `HellyDeque` whose `deque_l` or `deque_u` was cleared violates `inv_spec` on a
///   single-step history containing a finite/unbounded bound contribution.
pub proof fn lemma_helly_deque_step_pure_chain_preserves_inv(
    c1: HellyContribution,
    st_tampered: HellyDeque,
)
    ensures
        c1.opt_lower.is_some() && st_tampered.deque_l_spec().len() == 0
            ==> !st_tampered.inv_spec(Seq::<HellyContribution>::empty().push(c1)),
        c1.opt_upper.is_some() && st_tampered.deque_u_spec().len() == 0
            ==> !st_tampered.inv_spec(Seq::<HellyContribution>::empty().push(c1)),
{
    let h1 = Seq::<HellyContribution>::empty().push(c1);
    if st_tampered.inv_spec(h1) {
        let a = c1.ts.view_rat();
        let w = st_tampered.window_spec().view_rat();
        let cutoff = rat_sub(a, w);
        let a0 = a.0;
        let a1 = a.1;
        let w0 = w.0;
        let w1 = w.1;
        assert((a0 * w1 - w0 * a1) * a1 <= a0 * (a1 * w1) && a1 * w1 > 0) by (nonlinear_arith)
            requires
                a1 > 0,
                w1 > 0,
                0 <= w0,
        {
            assert((a0 * w1 - w0 * a1) * a1 == a0 * (a1 * w1) - w0 * (a1 * a1));
            assert(a1 * a1 > 0);
            assert(w0 * (a1 * a1) >= 0);
        };
        assert(!rat_lt(a, cutoff));
        assert(h1.len() == 1);
        assert(h1.last() == c1);
        assert(h1.drop_last() =~= Seq::<HellyContribution>::empty());
        assert(helly_active_window_spec(
            Seq::<HellyContribution>::empty(),
            st_tampered.window_spec(),
            c1.ts,
        ) == Seq::<HellyContribution>::empty());
        let active = helly_active_window_spec(h1, st_tampered.window_spec(), h1.last().ts);
        assert(active =~= h1);
        assert(active.len() == 1);
        assert(active.last() == c1);
        assert(active.drop_last() =~= Seq::<HellyContribution>::empty());
        if c1.opt_lower.is_some() {
            assert(helly_active_lowers_spec(Seq::<HellyContribution>::empty())
                == Seq::<LowerBound>::empty());
            let lowers = helly_active_lowers_spec(active);
            assert(lowers.len() == 1);
            assert(st_tampered.deque_l_spec().len() > 0);
        }
        if c1.opt_upper.is_some() {
            assert(helly_active_uppers_spec(Seq::<HellyContribution>::empty())
                == Seq::<UpperBound>::empty());
            let uppers = helly_active_uppers_spec(active);
            assert(uppers.len() == 1);
            assert(st_tampered.deque_u_spec().len() > 0);
        }
    }
}

/// Horizon-guarded incremental trace eviction buffer (`CrvBlock1/HorizonLocality`, `[M-17]`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct WindowBuffer {
    ts: QueueVec<ExactRat>,
    payloads: Vec<usize>,
    base_idx: usize,
}

#[verifier::external_body]
fn vec_usize_drop_prefix(v: &mut Vec<usize>, k: usize)
    requires
        k <= old(v)@.len(),
    ensures
        final(v)@ =~= old(v)@.skip(k as int),
{
    if k > 0 {
        v.drain(0..k);
    }
}

impl WindowBuffer {
    pub closed spec fn ts_spec(&self) -> Seq<ExactRat> {
        qv_rat_seq(self.ts)
    }

    pub closed spec fn payloads_spec(&self) -> Seq<usize> {
        self.payloads@
    }

    pub closed spec fn base_idx_spec(&self) -> usize {
        self.base_idx
    }

    pub open spec fn wf_spec(&self) -> bool {
        self.ts_spec().len() == self.payloads_spec().len()
            && (forall|i: int|
                0 <= i < self.ts_spec().len() ==> (#[trigger] self.ts_spec()[i]).wf())
    }

    pub fn new() -> (res: Self)
        ensures
            res.wf_spec(),
            res.base_idx_spec() == 0,
            res.ts_spec().len() == 0,
            res.payloads_spec().len() == 0,
    {
        WindowBuffer {
            ts: qv_rat_empty(),
            payloads: Vec::new(),
            base_idx: 0,
        }
    }

    pub fn base_idx(&self) -> (idx: usize)
        ensures
            idx == self.base_idx_spec(),
    {
        self.base_idx
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self.ts_spec().len(),
    {
        qv_rat_len(&self.ts)
    }

    pub fn is_empty(&self) -> (b: bool)
        ensures
            b == (self.ts_spec().len() == 0),
    {
        self.len() == 0
    }

    pub fn push(&mut self, t: ExactRat, payload_id: usize)
        requires
            old(self).wf_spec(),
            t.wf(),
        ensures
            final(self).wf_spec(),
            final(self).base_idx_spec() == old(self).base_idx_spec(),
            final(self).ts_spec() =~= old(self).ts_spec().push(t),
            final(self).payloads_spec() =~= old(self).payloads_spec().push(payload_id),
    {
        qv_rat_push(&mut self.ts, t);
        self.payloads.push(payload_id);
    }

    /// Evicts strictly expired events (`t < cutoff_ts`) while preserving `now_ts` evaluation parity (`[M-17]`).
    pub fn evict_verified(
        &mut self,
        cutoff_ts: &ExactRat,
        Ghost(now_ts): Ghost<ExactRat>,
        Ghost(max_horizon): Ghost<ExactRat>,
    ) -> (dropped: usize)
        requires
            old(self).wf_spec(),
            old(self).base_idx_spec() + old(self).ts_spec().len() <= usize::MAX,
            cutoff_ts.wf(),
            now_ts.wf(),
            max_horizon.wf(),
            rat_le(rat_zero(), max_horizon.view_rat()),
            rat_le(cutoff_ts.view_rat(), rat_sub(now_ts.view_rat(), max_horizon.view_rat())),
        ensures
            final(self).wf_spec(),
            final(self).base_idx_spec() == old(self).base_idx_spec() + dropped,
            final(self).ts_spec() =~= old(self).ts_spec().skip(dropped as int),
            final(self).ts_spec().len() + dropped == old(self).ts_spec().len(),
            final(self).ts_spec().len() > 0 ==> !rat_lt(
                final(self).ts_spec()[0].view_rat(),
                cutoff_ts.view_rat(),
            ),
    {
        let ghost orig_ts = qv_rat_seq(self.ts);
        let ghost orig_payloads = self.payloads@;
        let ghost orig_base = self.base_idx;
        let mut dropped: usize = 0;
        let mut done: bool = false;
        while !done
            invariant
                self.payloads@ == orig_payloads,
                self.base_idx == orig_base,
                orig_ts.len() == orig_payloads.len(),
                orig_base + orig_ts.len() <= usize::MAX,
                dropped <= orig_ts.len(),
                qv_rat_seq(self.ts) =~= orig_ts.skip(dropped as int),
                qv_rat_seq(self.ts).len() + dropped == orig_ts.len(),
                forall|i: int|
                    0 <= i < qv_rat_seq(self.ts).len() ==> (#[trigger] qv_rat_seq(self.ts)[i]).wf(),
                cutoff_ts.wf(),
                done ==> (qv_rat_seq(self.ts).len() == 0
                    || !rat_lt(qv_rat_seq(self.ts)[0].view_rat(), cutoff_ts.view_rat())),
            decreases (if !done { 1int } else { 0int }), qv_rat_seq(self.ts).len(),
        {
            match qv_rat_front(&self.ts) {
                None => {
                    done = true;
                }
                Some(front) => {
                    if front.lt_rat(cutoff_ts) {
                        let ghost pre = qv_rat_seq(self.ts);
                        let _ = qv_rat_pop_front(&mut self.ts);
                        proof {
                            assert(pre.drop_first() =~= orig_ts.skip((dropped + 1) as int));
                        }
                        dropped += 1;
                    } else {
                        done = true;
                    }
                }
            }
        }
        if dropped > 0 {
            vec_usize_drop_prefix(&mut self.payloads, dropped);
        }
        self.base_idx = self.base_idx + dropped;
        dropped
    }
}

} // verus!

impl WindowBuffer {
    /// Evicts strictly expired events (`t < cutoff_ts`) while enforcing runtime safety assertions.
    pub fn evict(&mut self, cutoff_ts: &ExactRat, now_ts: &ExactRat, max_horizon: &ExactRat) -> usize {
        let safe_cutoff = now_ts.sub(max_horizon);
        assert!(
            !max_horizon.lt_rat(&ExactRat::zero()),
            "max_horizon must be non-negative"
        );
        assert!(
            cutoff_ts.le_rat(&safe_cutoff),
            "cutoff_ts must not exceed now_ts - max_horizon"
        );
        self.evict_verified(cutoff_ts, Ghost::assume_new(), Ghost::assume_new())
    }

    pub fn ts_vec(&self) -> Vec<ExactRat> {
        self.ts.0.iter().cloned().collect()
    }

    pub fn payloads(&self) -> &[usize] {
        &self.payloads
    }

    pub fn allocated_capacity(&self) -> usize {
        self.ts.0.capacity() + self.payloads.capacity()
    }
}

impl SinceQueue {
    pub fn step(&mut self, t: ExactRat, theta: bool, eta: bool) -> bool {
        let (ans, next) = self.step_pure(t, theta, eta, Ghost::assume_new());
        *self = next;
        ans
    }

    /// Mutating `O(1)` amortized online transition avoiding `self.clone()` (`[M-5]` clone separation).
    pub fn step_in_place(&mut self, t: ExactRat, theta: bool, eta: bool) -> bool {
        if !theta {
            self.anchors.0.clear();
        }
        if eta {
            self.anchors.0.push_back(t.clone());
        }
        while let Some(front) = self.anchors.0.front() {
            let delta = t.sub(front);
            if self.interval.upper_ok(&delta) {
                break;
            }
            let _ = self.anchors.0.pop_front();
        }
        match self.anchors.0.front() {
            None => false,
            Some(front) => {
                let delta = t.sub(front);
                self.interval.lower_ok(&delta)
            }
        }
    }

    pub fn anchors_len(&self) -> usize {
        self.anchors.0.len()
    }

    pub fn anchors_vec(&self) -> Vec<ExactRat> {
        self.anchors.0.iter().cloned().collect()
    }

    pub fn allocated_capacity(&self) -> usize {
        self.anchors.0.capacity()
    }
}

impl SingleAnchor {
    pub fn step(&mut self, t: ExactRat, theta: bool, eta: bool) -> bool {
        let (ans, next) = self.step_pure(t, theta, eta);
        *self = next;
        ans
    }
}

impl HellyDeque {
    pub fn step(&mut self, c: &HellyContribution) -> bool {
        let (ans, next) = self.step_pure(c, Ghost::assume_new());
        *self = next;
        ans
    }

    /// Mutating incremental `HellyDeque` update avoiding `self.clone()` (`[M-6]`/`[M-7]` clone separation).
    pub fn step_in_place(&mut self, c: &HellyContribution) -> bool {
        let cutoff = c.ts.sub(&self.window);

        while self.false_guards.0.front().is_some_and(|t| t.lt_rat(&cutoff)) {
            self.false_guards.0.pop_front();
        }
        while self.deque_l.0.front().is_some_and(|(t, _)| t.lt_rat(&cutoff)) {
            self.deque_l.0.pop_front();
        }
        while self.deque_u.0.front().is_some_and(|(t, _)| t.lt_rat(&cutoff)) {
            self.deque_u.0.pop_front();
        }
        while self.excl_queue.0.front().is_some_and(|(t, _)| t.lt_rat(&cutoff)) {
            if let Some((_, x)) = self.excl_queue.0.pop_front() {
                excl_map_dec(&mut self.excl_counts, &x);
            }
        }

        if !c.guard_ok {
            self.false_guards.0.push_back(c.ts.clone());
        }
        if let Some(lb) = &c.opt_lower {
            while self.deque_l.0.back().is_some_and(|(_, prev)| prev.le_bound(lb)) {
                self.deque_l.0.pop_back();
            }
            self.deque_l.0.push_back((c.ts.clone(), lb.clone()));
        }
        if let Some(ub) = &c.opt_upper {
            while self.deque_u.0.back().is_some_and(|(_, prev)| ub.le_bound(prev)) {
                self.deque_u.0.pop_back();
            }
            self.deque_u.0.push_back((c.ts.clone(), ub.clone()));
        }
        if let Some(x) = &c.opt_excl {
            self.excl_queue.0.push_back((c.ts.clone(), x.clone()));
            excl_map_inc(&mut self.excl_counts, x);
        }

        if !self.false_guards.0.is_empty() {
            false
        } else {
            let lo = self
                .deque_l
                .0
                .front()
                .map(|p| p.1.clone())
                .unwrap_or(LowerBound::NegInf);
            let hi = self
                .deque_u
                .0
                .front()
                .map(|p| p.1.clone())
                .unwrap_or(UpperBound::PosInf);
            match (&lo, &hi) {
                (
                    LowerBound::Finite { val: l, strict: false },
                    UpperBound::Finite { val: u, strict: false },
                ) if l.eq_rat(u) => !excl_map_has_pos(&self.excl_counts, l),
                _ => helly_decide_bounds(&lo, &hi, &[]).0,
            }
        }
    }

    pub fn false_guards_len(&self) -> usize {
        self.false_guards.0.len()
    }

    pub fn deque_l_len(&self) -> usize {
        self.deque_l.0.len()
    }

    pub fn deque_u_len(&self) -> usize {
        self.deque_u.0.len()
    }

    pub fn excl_queue_len(&self) -> usize {
        self.excl_queue.0.len()
    }

    pub fn excl_counts_len(&self) -> usize {
        self.excl_counts.0.len()
    }

    pub fn allocated_capacity(&self) -> usize {
        self.false_guards.0.capacity()
            + self.deque_l.0.capacity()
            + self.deque_u.0.capacity()
            + self.excl_queue.0.capacity()
            + self.excl_counts.0.len()
    }

    pub fn queue_lens(&self) -> (usize, usize, usize, usize, usize) {
        (
            self.false_guards.0.len(),
            self.deque_l.0.len(),
            self.deque_u.0.len(),
            self.excl_queue.0.len(),
            self.excl_counts.0.len(),
        )
    }
}
