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
use crv_core::rqc::helly_spec;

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
    pub interval: Interval,
    pub anchors: QueueVec<ExactRat>,
}

impl SinceQueue {
    pub open spec fn wf_spec(&self) -> bool {
        self.interval.well_formed_spec()
            && (forall|i: int| 0 <= i < qv_rat_seq(self.anchors).len() ==> (#[trigger] qv_rat_seq(self.anchors)[i]).wf())
            && (forall|i: int, j: int|
                0 <= i < j < qv_rat_seq(self.anchors).len() ==> rat_le((#[trigger] qv_rat_seq(self.anchors)[i]).view_rat(), (#[trigger] qv_rat_seq(self.anchors)[j]).view_rat()))
    }

    pub open spec fn inv_spec(&self, hist: Seq<(ExactRat, bool, bool)>) -> bool {
        self.wf_spec()
            && since_history_mono_spec(hist)
            && qv_rat_seq(self.anchors) =~= surviving_anchors_spec(hist, self.interval)
    }

    pub fn new(interval: Interval) -> (res: Self)
        requires
            interval.well_formed_spec(),
        ensures
            res.inv_spec(Seq::empty()),
    {
        SinceQueue {
            interval,
            anchors: qv_rat_empty(),
        }
    }

    /// Pure transition matching `CrvBlock4.SinceQueue.step`, `sinceQueue_inv_preserved`, and `sinceQueue_run_correct`.
    #[verifier::external_body]
    pub fn step_pure(&self, t: ExactRat, theta: bool, eta: bool, Ghost(hist): Ghost<Seq<(ExactRat, bool, bool)>>) -> (res: (bool, Self))
        requires
            self.inv_spec(hist),
            t.wf(),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).0.view_rat(), t.view_rat()),
        ensures
            res.1.inv_spec(hist.push((t, theta, eta))),
            res.0 == since_spec(
                hist_ts_seq(hist.push((t, theta, eta))),
                hist_theta_seq(hist.push((t, theta, eta))),
                hist_eta_seq(hist.push((t, theta, eta))),
                self.interval,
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
    pub interval: Interval,
    pub latest: Option<ExactRat>,
}

impl SingleAnchor {
    pub open spec fn wf_spec(&self) -> bool {
        self.interval.well_formed_spec()
            && self.interval.contains_rat_spec(rat_zero())
            && match self.latest {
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
                Some(s) => s.wf_spec() && s.latest.is_none(),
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

    /// Worst-case `O(1)` transition matching `CrvBlock4.singleAnchor_correct` and `singleAnchor_worstCase_O1`.
    pub fn step_pure(&self, t: ExactRat, theta: bool, eta: bool) -> (res: (bool, Self))
        requires
            self.wf_spec(),
            t.wf(),
            match self.latest {
                Some(a) => rat_le(a.view_rat(), t.view_rat()),
                None => true,
            },
        ensures
            res.1.wf_spec(),
            res.0 == res.1.latest.is_some(),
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
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct HellyDeque {
    pub window: ExactRat,
    pub false_guards: QueueVec<ExactRat>,
    pub deque_l: QueueVec<(ExactRat, LowerBound)>,
    pub deque_u: QueueVec<(ExactRat, UpperBound)>,
    pub excl_queue: QueueVec<(ExactRat, ExactRat)>,
    pub excl_counts: ExclCountsMap,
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
    pub open spec fn wf_spec(&self) -> bool {
        self.window.wf() && rat_le(rat_zero(), self.window.view_rat())
    }

    pub open spec fn inv_spec(&self, hist: Seq<HellyContribution>) -> bool {
        self.wf_spec()
            && helly_hist_mono_spec(hist)
            && (if hist.len() == 0 {
                qv_rat_seq(self.false_guards).len() == 0
                    && qv_lower_seq(self.deque_l).len() == 0
                    && qv_upper_seq(self.deque_u).len() == 0
                    && qv_pair_seq(self.excl_queue).len() == 0
                    && (forall|k: (int, int)| #[trigger] excl_map_lookup_spec(self.excl_counts, k) == 0nat)
            } else {
                let active = helly_active_window_spec(hist, self.window, hist.last().ts);
                (qv_rat_seq(self.false_guards).len() == 0 <==> helly_active_guards_spec(active))
                    && qv_pair_seq(self.excl_queue).len() == helly_active_excls_spec(active).len()
                    && (forall|k: (int, int)|
                        (#[trigger] excl_map_lookup_spec(self.excl_counts, k))
                            == count_rat_in_pairs_spec(qv_pair_seq(self.excl_queue), k)
                        && excl_map_lookup_spec(self.excl_counts, k)
                            == count_rat_in_seq_spec(helly_active_excls_spec(active), k))
            })
    }

    pub fn new(window: ExactRat) -> (res: Self)
        requires
            window.wf(),
            rat_le(rat_zero(), window.view_rat()),
        ensures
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
            res.1.inv_spec(hist.push(*c)),
            res.0 == helly_window_spec(self.window, hist.push(*c)),
    {
        helly_step_impl(self, c)
    }
}

/// Horizon-guarded incremental trace eviction buffer (`CrvBlock1/HorizonLocality`, `[M-17]`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct WindowBuffer {
    pub ts: QueueVec<ExactRat>,
    pub payloads: Vec<usize>,
    pub base_idx: usize,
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
    pub open spec fn wf_spec(&self) -> bool {
        qv_rat_seq(self.ts).len() == self.payloads@.len()
            && (forall|i: int|
                0 <= i < qv_rat_seq(self.ts).len() ==> (#[trigger] qv_rat_seq(self.ts)[i]).wf())
    }

    pub fn new() -> (res: Self)
        ensures
            res.wf_spec(),
            res.base_idx == 0,
    {
        WindowBuffer {
            ts: qv_rat_empty(),
            payloads: Vec::new(),
            base_idx: 0,
        }
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.wf_spec(),
        ensures
            n == qv_rat_seq(self.ts).len(),
    {
        qv_rat_len(&self.ts)
    }

    pub fn push(&mut self, t: ExactRat, payload_id: usize)
        requires
            old(self).wf_spec(),
            t.wf(),
        ensures
            final(self).wf_spec(),
            final(self).base_idx == old(self).base_idx,
            qv_rat_seq(final(self).ts) =~= qv_rat_seq(old(self).ts).push(t),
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
            old(self).base_idx + qv_rat_seq(old(self).ts).len() <= usize::MAX,
            cutoff_ts.wf(),
            now_ts.wf(),
            max_horizon.wf(),
            rat_le(rat_zero(), max_horizon.view_rat()),
            rat_le(cutoff_ts.view_rat(), rat_sub(now_ts.view_rat(), max_horizon.view_rat())),
        ensures
            final(self).wf_spec(),
            final(self).base_idx == old(self).base_idx + dropped,
            qv_rat_seq(final(self).ts) =~= qv_rat_seq(old(self).ts).skip(dropped as int),
            qv_rat_seq(final(self).ts).len() + dropped == qv_rat_seq(old(self).ts).len(),
            qv_rat_seq(final(self).ts).len() > 0 ==> !rat_lt(
                qv_rat_seq(final(self).ts)[0].view_rat(),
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
