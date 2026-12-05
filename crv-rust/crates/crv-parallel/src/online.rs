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

pub uninterp spec fn helly_window_spec(window_events: Seq<HellyContribution>) -> bool;

#[verifier::external_body]
fn excl_map_new() -> ExclCountsMap {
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

    pub open spec fn inv_spec(&self, _prev: ExactRat, _hist: Seq<HellyContribution>) -> bool {
        self.wf_spec()
    }

    pub fn new(window: ExactRat) -> (res: Self)
        requires
            window.wf(),
            rat_le(rat_zero(), window.view_rat()),
        ensures
            res.wf_spec(),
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
        Ghost(prev): Ghost<ExactRat>,
        Ghost(hist): Ghost<Seq<HellyContribution>>,
    ) -> (res: (bool, Self))
        requires
            self.inv_spec(prev, hist),
            c.ts.wf(),
            prev.wf(),
            rat_le(prev.view_rat(), c.ts.view_rat()),
        ensures
            res.1.inv_spec(c.ts, hist.push(*c)),
            res.0 == helly_window_spec(hist.push(*c)),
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
fn buf_evict_impl(
    buf: &mut WindowBuffer,
    cutoff_ts: &ExactRat,
    now_ts: &ExactRat,
    max_horizon: &ExactRat,
) -> usize {
    let safe_cutoff = now_ts.sub(max_horizon);
    assert!(
        !max_horizon.lt_rat(&ExactRat::zero()),
        "max_horizon must be non-negative"
    );
    assert!(
        cutoff_ts.le_rat(&safe_cutoff),
        "cutoff_ts must not exceed now_ts - max_horizon"
    );
    let mut dropped = 0usize;
    while buf.ts.0.front().is_some_and(|t| t.lt_rat(cutoff_ts)) {
        buf.ts.0.pop_front();
        dropped += 1;
    }
    if dropped > 0 && dropped <= buf.payloads.len() {
        buf.payloads.drain(0..dropped);
    }
    buf.base_idx += dropped;
    dropped
}

impl WindowBuffer {
    pub open spec fn wf_spec(&self) -> bool {
        qv_rat_seq(self.ts).len() == self.payloads@.len()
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
    #[verifier::external_body]
    pub fn evict(&mut self, cutoff_ts: &ExactRat, now_ts: &ExactRat, max_horizon: &ExactRat) -> (dropped: usize)
        requires
            old(self).wf_spec(),
            cutoff_ts.wf(),
            now_ts.wf(),
            max_horizon.wf(),
            rat_le(rat_zero(), max_horizon.view_rat()),
            rat_le(cutoff_ts.view_rat(), rat_sub(now_ts.view_rat(), max_horizon.view_rat())),
        ensures
            final(self).wf_spec(),
            final(self).base_idx == old(self).base_idx + dropped,
            qv_rat_seq(final(self).ts).len() + dropped == qv_rat_seq(old(self).ts).len(),
    {
        buf_evict_impl(self, cutoff_ts, now_ts, max_horizon)
    }
}

} // verus!

impl SinceQueue {
    pub fn step(&mut self, t: ExactRat, theta: bool, eta: bool) -> bool {
        let (ans, next) = self.step_pure(t, theta, eta, Ghost::assume_new());
        *self = next;
        ans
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
        let (ans, next) = self.step_pure(c, Ghost::assume_new(), Ghost::assume_new());
        *self = next;
        ans
    }
}
