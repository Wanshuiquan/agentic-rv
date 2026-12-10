//! Compiled online routing runtime (`Finding #4` & future-horizon delayed verdict support):
//! - Propositional dispatch: `SingleAnchor` (`O(1)` worst-case when `0 in I`) vs `SinceQueue` (`O(1)` amortized when `0 not in I`)
//! - Shared-witness `Since`: `OneSidedSharedSinceDeque` (`OneSidedLower`), `OneSidedUpperSharedSinceDeque` (`OneSidedUpper`),
//!   `TwoSidedSharedSince` (`TwoSidedShared` / `DynamicSharedSince`) using non-panicking `try_step_in_place`
//! - Helly window monitors: `HellyDeque` (`LraHelly` via `LraHellyMonitorSpec`) and `LiaHellyDeque` (`LiaHelly` via `LiaHellyMonitorSpec`)
//! - Synchronized bounded-horizon `LraFallbackWindow` (`CTRAPlan`) and `LiaFallbackWindow` (`LiaCTRAPlan`)
//!   with drop-on-fallback reclamation, unified timestamp/index validation, and `step_delayed` / `flush_delayed`
//!   delayed settlement (`ts > anchor_ts + future_horizon`) with bounded prefix eviction.

#![forbid(unsafe_code)]

use std::collections::{HashSet, VecDeque};

use crv_core::compiler::{
    CTRAPlan, CompileError, ExecutableQuery, QueryPlan, compile_lra, try_eval_plan,
};
use crv_core::formula::{CoreFormula, Poly};
use crv_core::interval::{Interval, RightBound};
use crv_core::lia_compiler::{
    IntArithAtom, IntFormula, IntIndexedTrace, IntPoly, IntSnapshot, LiaCTRAPlan, LiaCompileError,
    LiaExecutableQuery, LiaQueryPlan, compile_lia, try_eval_lia_plan,
};
use crv_core::num::ExactRat;
use crv_core::online_classifier::{
    LiaHellyMonitorSpec, LraEventWitnessTemplate, LraHellyMonitorSpec, OnlineLiaClass,
    OnlineLraClass, RuntimeConvexWitness, SharedSinceTemplate, TupleAtomConstraint,
    classify_lia_online, classify_lra_online, extract_shared_since_template,
};
use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::trace::{IndexedTrace, Snapshot, exact_rat_is_wf, snapshot_is_wf};

use crate::lia_online::{CrtState, LiaHellyContribution, LiaHellyDeque};
use crate::online::{HellyContribution, HellyDeque, SinceQueue, SingleAnchor};
use crate::shared_since::{
    OneSidedLowerInput, OneSidedSharedSinceDeque, OneSidedUpperInput,
    OneSidedUpperSharedSinceDeque, OnlineStepMonitor, SharedSinceInput, TwoSidedSharedSince,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OnlineStepError {
    TimestampRegression,
    FutureHorizonRequiresDelayedMonitor,
    InvalidTraceState(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OnlineLraRoute {
    PropSinceZeroIn,
    PropSinceGeneral,
    LraHellyWindow,
    OneSidedLower,
    OneSidedUpper,
    TwoSidedShared,
    DynamicSharedSince,
    GeneralFallback,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OnlineLiaRoute {
    PropSinceZeroIn,
    PropSinceGeneral,
    LiaHellyWindow,
    GeneralFallback,
}

const FALLBACK_HYSTERESIS_MIN_CAP: usize = 64;

fn shrink_deque_hysteresis<T>(dq: &mut VecDeque<T>) {
    let target = dq.len().max(FALLBACK_HYSTERESIS_MIN_CAP);
    if dq.capacity() > 4 * target {
        dq.shrink_to(target);
    }
}

fn validate_lra_event(ts: &ExactRat, snap: &Snapshot) -> Result<(), OnlineStepError> {
    if !exact_rat_is_wf(ts) {
        return Err(OnlineStepError::InvalidTraceState(
            "non-positive denominator in ExactRat timestamp".to_string(),
        ));
    }
    if !snapshot_is_wf(snap) {
        return Err(OnlineStepError::InvalidTraceState(
            "non-positive denominator in Snapshot rational".to_string(),
        ));
    }
    Ok(())
}

fn eval_plan_checked(
    plan: &CTRAPlan,
    trace: &IndexedTrace,
    anchor: usize,
) -> Result<bool, OnlineStepError> {
    try_eval_plan(plan, trace, anchor, &[]).map_err(|e| {
        OnlineStepError::InvalidTraceState(format!("LRA plan evaluation error: {e}"))
    })
}

fn eval_lia_plan_checked(
    plan: &LiaCTRAPlan,
    trace: &IntIndexedTrace,
    anchor: usize,
) -> Result<bool, OnlineStepError> {
    try_eval_lia_plan(plan, trace, anchor, &[]).map_err(|e| {
        OnlineStepError::InvalidTraceState(format!("LIA plan evaluation error: {e}"))
    })
}

fn validate_lia_event(ts: &ExactRat) -> Result<(), OnlineStepError> {
    if !exact_rat_is_wf(ts) {
        return Err(OnlineStepError::InvalidTraceState(
            "non-positive denominator in ExactRat timestamp".to_string(),
        ));
    }
    Ok(())
}

fn query_plan_has_future_ops(q: &QueryPlan) -> bool {
    let mut stack = vec![q];
    while let Some(node) = stack.pop() {
        match node {
            QueryPlan::Atom(_) | QueryPlan::Rel { .. } | QueryPlan::Tp(_) => {}
            QueryPlan::Neg(p)
            | QueryPlan::Adom(p)
            | QueryPlan::Project(p)
            | QueryPlan::Prev(_, p)
            | QueryPlan::Once(_, p) => stack.push(p),
            QueryPlan::Conj(p, q) | QueryPlan::Disj(p, q) | QueryPlan::Since(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
            QueryPlan::Next(_, _) | QueryPlan::Eventually(_, _) | QueryPlan::Until(_, _, _) => {
                return true;
            }
        }
    }
    false
}

fn query_has_future_ops(q: &ExecutableQuery) -> bool {
    let mut stack = vec![q];
    while let Some(node) = stack.pop() {
        match node {
            ExecutableQuery::Affine(plan) => {
                if query_plan_has_future_ops(plan) {
                    return true;
                }
            }
            ExecutableQuery::Parametric(_) => {}
            ExecutableQuery::Neg(p)
            | ExecutableQuery::Adom(p)
            | ExecutableQuery::Prev(_, p)
            | ExecutableQuery::Once(_, p) => stack.push(p),
            ExecutableQuery::Conj(p, q)
            | ExecutableQuery::Disj(p, q)
            | ExecutableQuery::Since(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
            ExecutableQuery::Next(_, _)
            | ExecutableQuery::Eventually(_, _)
            | ExecutableQuery::Until(_, _, _) => return true,
        }
    }
    false
}

fn lia_query_plan_has_future_ops(q: &LiaQueryPlan) -> bool {
    let mut stack = vec![q];
    while let Some(node) = stack.pop() {
        match node {
            LiaQueryPlan::Atom(_) | LiaQueryPlan::Rel { .. } | LiaQueryPlan::Tp(_) => {}
            LiaQueryPlan::Neg(p)
            | LiaQueryPlan::Adom(p)
            | LiaQueryPlan::Project(p)
            | LiaQueryPlan::Prev(_, p)
            | LiaQueryPlan::Once(_, p) => stack.push(p),
            LiaQueryPlan::Conj(p, q) | LiaQueryPlan::Disj(p, q) | LiaQueryPlan::Since(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
            LiaQueryPlan::Next(_, _)
            | LiaQueryPlan::Eventually(_, _)
            | LiaQueryPlan::Until(_, _, _) => return true,
        }
    }
    false
}

fn lia_query_has_future_ops(q: &LiaExecutableQuery) -> bool {
    let mut stack = vec![q];
    while let Some(node) = stack.pop() {
        match node {
            LiaExecutableQuery::Affine(plan) => {
                if lia_query_plan_has_future_ops(plan) {
                    return true;
                }
            }
            LiaExecutableQuery::Parametric(_) => {}
            LiaExecutableQuery::Neg(p)
            | LiaExecutableQuery::Adom(p)
            | LiaExecutableQuery::Prev(_, p)
            | LiaExecutableQuery::Once(_, p) => stack.push(p),
            LiaExecutableQuery::Conj(p, q)
            | LiaExecutableQuery::Disj(p, q)
            | LiaExecutableQuery::Since(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
            LiaExecutableQuery::Next(_, _)
            | LiaExecutableQuery::Eventually(_, _)
            | LiaExecutableQuery::Until(_, _, _) => return true,
        }
    }
    false
}

fn collect_temporal_nodes_with<Node>(
    root: &Node,
    classify: impl Fn(&Node) -> (bool, Option<&Node>, Option<&Node>),
) -> HashSet<usize> {
    enum Pass<'a, N> {
        Enter(&'a N),
        Exit {
            node: &'a N,
            self_temporal: bool,
            arity: u8,
        },
    }
    let mut temporal = HashSet::new();
    let mut stack = vec![Pass::Enter(root)];
    let mut vals: Vec<bool> = Vec::new();
    while let Some(op) = stack.pop() {
        match op {
            Pass::Enter(node) => {
                let (self_temporal, child0, child1) = classify(node);
                match (child0, child1) {
                    (None, None) => {
                        if self_temporal {
                            temporal.insert(std::ptr::from_ref(node) as usize);
                        }
                        vals.push(self_temporal);
                    }
                    (Some(c0), None) => {
                        stack.push(Pass::Exit {
                            node,
                            self_temporal,
                            arity: 1,
                        });
                        stack.push(Pass::Enter(c0));
                    }
                    (Some(c0), Some(c1)) => {
                        stack.push(Pass::Exit {
                            node,
                            self_temporal,
                            arity: 2,
                        });
                        stack.push(Pass::Enter(c1));
                        stack.push(Pass::Enter(c0));
                    }
                    (None, Some(_)) => unreachable!(),
                }
            }
            Pass::Exit {
                node,
                self_temporal,
                arity,
            } => {
                let is_temp = if arity == 2 {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    self_temporal || l || r
                } else {
                    let c = vals.pop().unwrap();
                    self_temporal || c
                };
                if is_temp {
                    temporal.insert(std::ptr::from_ref(node) as usize);
                }
                vals.push(is_temp);
            }
        }
    }
    temporal
}

fn collect_core_temporal_nodes(root: &CoreFormula) -> HashSet<usize> {
    collect_temporal_nodes_with(root, |node| match node {
        CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => (false, None, None),
        CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
            (false, Some(p), None)
        }
        CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => (false, Some(p), Some(q)),
        CoreFormula::Prev(_, p)
        | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p)
        | CoreFormula::Eventually(_, p) => (true, Some(p), None),
        CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) => (true, Some(p), Some(q)),
    })
}

fn core_has_future(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p)
            | CoreFormula::ExAdom(p)
            | CoreFormula::ExR(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p) => stack.push(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
            CoreFormula::Next(_, _)
            | CoreFormula::Eventually(_, _)
            | CoreFormula::Until(_, _, _) => return true,
        }
    }
    false
}

fn collect_int_temporal_nodes(root: &IntFormula) -> HashSet<usize> {
    collect_temporal_nodes_with(root, |node| match node {
        IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => (false, None, None),
        IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => (false, Some(p), None),
        IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => (false, Some(p), Some(q)),
        IntFormula::Prev(_, p)
        | IntFormula::Once(_, p)
        | IntFormula::Next(_, p)
        | IntFormula::Eventually(_, p) => (true, Some(p), None),
        IntFormula::Since(_, p, q) | IntFormula::Until(_, p, q) => (true, Some(p), Some(q)),
    })
}

fn int_has_future(f: &IntFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
            IntFormula::Neg(p)
            | IntFormula::ExAdom(p)
            | IntFormula::ExZ(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p) => stack.push(p),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
            IntFormula::Next(_, _)
            | IntFormula::Eventually(_, _)
            | IntFormula::Until(_, _, _) => return true,
        }
    }
    false
}

/// Bounded sliding-window `CTRAPlan` fallback engine preserving global `base_idx`
/// and ordered pending anchors for future-horizon delayed verdicts.
#[derive(Debug, Clone)]
pub struct LraFallbackWindow {
    plan: CTRAPlan,
    has_future: bool,
    ts: VecDeque<ExactRat>,
    snaps: VecDeque<Snapshot>,
    pending_anchors: VecDeque<(usize, ExactRat)>,
    base_idx: usize,
}

impl LraFallbackWindow {
    pub fn new(plan: CTRAPlan) -> Self {
        let has_future = !plan.future().is_zero() || query_has_future_ops(plan.body());
        Self::with_future_flag(plan, has_future)
    }

    pub fn with_future_flag(plan: CTRAPlan, has_future: bool) -> Self {
        let query_future = query_has_future_ops(plan.body());
        Self {
            has_future: has_future || query_future || !plan.future().is_zero(),
            plan,
            ts: VecDeque::new(),
            snaps: VecDeque::new(),
            pending_anchors: VecDeque::new(),
            base_idx: 0,
        }
    }

    pub fn requires_delayed(&self) -> bool {
        self.has_future || !self.plan.future().is_zero() || query_has_future_ops(self.plan.body())
    }

    pub fn future_horizon(&self) -> ExactRat {
        self.plan.future().clone()
    }

    pub fn past_horizon(&self) -> ExactRat {
        self.plan.past().clone()
    }

    fn evict_expired_before(&mut self, cutoff: &ExactRat, guard_end_global_idx: usize) {
        while self.base_idx < guard_end_global_idx
            && self.ts.front().is_some_and(|t| t.lt_rat(cutoff))
        {
            let _ = self.ts.pop_front();
            let _ = self.snaps.pop_front();
            self.base_idx += 1;
        }
        shrink_deque_hysteresis(&mut self.ts);
        shrink_deque_hysteresis(&mut self.snaps);
        shrink_deque_hysteresis(&mut self.pending_anchors);
    }

    fn check_push_event(&self, ts: &ExactRat, snap: &Snapshot) -> Result<(), OnlineStepError> {
        validate_lra_event(ts, snap)?;
        if let Some(last) = self.ts.back() {
            if ts.lt_rat(last) {
                return Err(OnlineStepError::TimestampRegression);
            }
        }
        let next_gidx = self
            .base_idx
            .checked_add(self.ts.len())
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback index overflow".to_string()))?;
        if next_gidx.checked_add(1).is_none() {
            return Err(OnlineStepError::InvalidTraceState(
                "fallback index overflow".to_string(),
            ));
        }
        Ok(())
    }

    pub fn push_event(&mut self, ts: ExactRat, snap: Snapshot) -> Result<(), OnlineStepError> {
        self.check_push_event(&ts, &snap)?;

        let cutoff = ts.sub(self.plan.past());
        self.ts.push_back(ts);
        self.snaps.push_back(snap);
        if !self.requires_delayed() && self.pending_anchors.is_empty() {
            let guard = self.base_idx + self.ts.len().saturating_sub(1);
            self.evict_expired_before(&cutoff, guard);
        } else if let Some(&(idx, ref oldest_ts)) = self.pending_anchors.front() {
            let pending_cutoff = oldest_ts.sub(self.plan.past());
            self.evict_expired_before(&pending_cutoff, idx);
        }
        Ok(())
    }

    pub fn current_global_idx(&self) -> Option<usize> {
        if self.ts.is_empty() {
            return None;
        }
        self.base_idx.checked_add(self.ts.len())?.checked_sub(1)
    }

    pub fn eval_current(&self) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        if self.ts.is_empty() {
            return Err(OnlineStepError::InvalidTraceState(
                "cannot evaluate empty LraFallbackWindow".to_string(),
            ));
        }
        let ts_vec: Vec<ExactRat> = self.ts.iter().cloned().collect();
        let snaps_vec: Vec<Snapshot> = self.snaps.iter().cloned().collect();
        let trace = IndexedTrace::try_new(ts_vec, snaps_vec, self.base_idx).ok_or_else(|| {
            OnlineStepError::InvalidTraceState("fallback IndexedTrace invalid".to_string())
        })?;
        eval_plan_checked(&self.plan, &trace, trace.ts().len() - 1)
    }

    /// Atomically evaluates a past-only event via a read-only trial slice covering the active
    /// horizon window and commits `ts`/`snaps`/eviction/`base_idx` only after evaluation succeeds.
    pub fn step_past_only_atomic(
        &mut self,
        ts: ExactRat,
        snap: Snapshot,
    ) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() || !self.pending_anchors.is_empty() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        validate_lra_event(&ts, &snap)?;
        if let Some(last) = self.ts.back() {
            if ts.lt_rat(last) {
                return Err(OnlineStepError::TimestampRegression);
            }
        }
        let next_gidx = self
            .base_idx
            .checked_add(self.ts.len())
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback index overflow".to_string()))?;
        if next_gidx.checked_add(1).is_none() {
            return Err(OnlineStepError::InvalidTraceState(
                "fallback index overflow".to_string(),
            ));
        }

        let cutoff = ts.sub(self.plan.past());
        let mut trial_drop = 0usize;
        let max_drop = self.ts.len();
        while trial_drop < max_drop && self.ts[trial_drop].lt_rat(&cutoff) {
            trial_drop += 1;
        }
        let trial_base_idx = self
            .base_idx
            .checked_add(trial_drop)
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback index overflow".to_string()))?;
        let trial_len = (self.ts.len() - trial_drop) + 1;
        let mut ts_vec = Vec::with_capacity(trial_len);
        ts_vec.extend(self.ts.iter().skip(trial_drop).cloned());
        ts_vec.push(ts.clone());
        let mut snaps_vec = Vec::with_capacity(trial_len);
        snaps_vec.extend(self.snaps.iter().skip(trial_drop).cloned());
        snaps_vec.push(snap.clone());
        let trace = IndexedTrace::try_new(ts_vec, snaps_vec, trial_base_idx).ok_or_else(|| {
            OnlineStepError::InvalidTraceState("fallback IndexedTrace invalid".to_string())
        })?;
        let ans = eval_plan_checked(&self.plan, &trace, trace.ts().len() - 1)?;

        for _ in 0..trial_drop {
            let _ = self.ts.pop_front();
            let _ = self.snaps.pop_front();
        }
        self.base_idx = trial_base_idx;
        self.ts.push_back(ts);
        self.snaps.push_back(snap);
        shrink_deque_hysteresis(&mut self.ts);
        shrink_deque_hysteresis(&mut self.snaps);
        shrink_deque_hysteresis(&mut self.pending_anchors);
        Ok(ans)
    }

    pub fn step_delayed(
        &mut self,
        ts: ExactRat,
        snap: Snapshot,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        validate_lra_event(&ts, &snap)?;
        if let Some(last) = self.ts.back() {
            if ts.lt_rat(last) {
                return Err(OnlineStepError::TimestampRegression);
            }
        }
        let gidx = self
            .base_idx
            .checked_add(self.ts.len())
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback index overflow".to_string()))?;
        if gidx.checked_add(1).is_none() {
            return Err(OnlineStepError::InvalidTraceState(
                "fallback index overflow".to_string(),
            ));
        }

        if !self.requires_delayed() && self.pending_anchors.is_empty() {
            let mut ts_vec: Vec<ExactRat> = Vec::with_capacity(self.ts.len() + 1);
            ts_vec.extend(self.ts.iter().cloned());
            ts_vec.push(ts.clone());
            let mut snaps_vec: Vec<Snapshot> = Vec::with_capacity(self.snaps.len() + 1);
            snaps_vec.extend(self.snaps.iter().cloned());
            snaps_vec.push(snap.clone());
            let trace = IndexedTrace::try_new(ts_vec, snaps_vec, self.base_idx).ok_or_else(|| {
                OnlineStepError::InvalidTraceState("fallback IndexedTrace invalid".to_string())
            })?;
            let verdict = eval_plan_checked(&self.plan, &trace, trace.ts().len() - 1)?;

            self.ts.push_back(ts.clone());
            self.snaps.push_back(snap);
            let cutoff = ts.sub(self.plan.past());
            let guard = self.base_idx + self.ts.len().saturating_sub(1);
            self.evict_expired_before(&cutoff, guard);
            return Ok(vec![(gidx, verdict)]);
        }

        let mut ready_count = 0usize;
        for &(_, ref anchor_ts) in &self.pending_anchors {
            let settle_bound = anchor_ts.add(self.plan.future());
            if settle_bound.lt_rat(&ts) {
                ready_count += 1;
            } else {
                break;
            }
        }

        let mut verdicts = Vec::with_capacity(ready_count);
        if ready_count > 0 {
            let mut ts_vec: Vec<ExactRat> = Vec::with_capacity(self.ts.len() + 1);
            ts_vec.extend(self.ts.iter().cloned());
            ts_vec.push(ts.clone());
            let mut snaps_vec: Vec<Snapshot> = Vec::with_capacity(self.snaps.len() + 1);
            snaps_vec.extend(self.snaps.iter().cloned());
            snaps_vec.push(snap.clone());
            let trace = IndexedTrace::try_new(ts_vec, snaps_vec, self.base_idx).ok_or_else(|| {
                OnlineStepError::InvalidTraceState("fallback IndexedTrace invalid".to_string())
            })?;
            for &(anchor_idx, _) in self.pending_anchors.iter().take(ready_count) {
                let local_idx = anchor_idx.checked_sub(self.base_idx).ok_or_else(|| {
                    OnlineStepError::InvalidTraceState(
                        "settled anchor index evicted prematurely".to_string(),
                    )
                })?;
                if local_idx >= trace.ts().len() {
                    return Err(OnlineStepError::InvalidTraceState(
                        "settled anchor local index out of bounds".to_string(),
                    ));
                }
                let v = eval_plan_checked(&self.plan, &trace, local_idx)?;
                verdicts.push((anchor_idx, v));
            }
        }

        // All validation & evaluations succeeded: atomically commit state updates.
        self.ts.push_back(ts.clone());
        self.snaps.push_back(snap);
        self.pending_anchors.push_back((gidx, ts.clone()));
        for _ in 0..ready_count {
            let _ = self.pending_anchors.pop_front();
        }

        if let Some(&(oldest_idx, ref oldest_ts)) = self.pending_anchors.front() {
            let cutoff = oldest_ts.sub(self.plan.past());
            self.evict_expired_before(&cutoff, oldest_idx);
        } else {
            let cutoff = ts.sub(self.plan.past());
            let guard = self.base_idx + self.ts.len();
            self.evict_expired_before(&cutoff, guard);
        }
        Ok(verdicts)
    }

    pub fn flush_delayed(&mut self) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        let mut verdicts = Vec::with_capacity(self.pending_anchors.len());
        if !self.pending_anchors.is_empty() {
            let ts_vec: Vec<ExactRat> = self.ts.iter().cloned().collect();
            let snaps_vec: Vec<Snapshot> = self.snaps.iter().cloned().collect();
            let trace = IndexedTrace::try_new(ts_vec, snaps_vec, self.base_idx).ok_or_else(|| {
                OnlineStepError::InvalidTraceState("fallback IndexedTrace invalid".to_string())
            })?;
            for &(anchor_idx, _) in &self.pending_anchors {
                let local_idx = anchor_idx.checked_sub(self.base_idx).ok_or_else(|| {
                    OnlineStepError::InvalidTraceState(
                        "flushed anchor index evicted prematurely".to_string(),
                    )
                })?;
                if local_idx >= trace.ts().len() {
                    return Err(OnlineStepError::InvalidTraceState(
                        "flushed anchor local index out of bounds".to_string(),
                    ));
                }
                let v = eval_plan_checked(&self.plan, &trace, local_idx)?;
                verdicts.push((anchor_idx, v));
            }
            self.pending_anchors.clear();
        }
        self.base_idx = self
            .base_idx
            .checked_add(self.ts.len())
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback base_idx overflow".to_string()))?;
        self.ts.clear();
        self.snaps.clear();
        shrink_deque_hysteresis(&mut self.ts);
        shrink_deque_hysteresis(&mut self.snaps);
        shrink_deque_hysteresis(&mut self.pending_anchors);
        Ok(verdicts)
    }

    pub fn active_len(&self) -> usize {
        self.ts.len().max(self.pending_anchors.len())
    }

    pub fn pending_len(&self) -> usize {
        self.pending_anchors.len()
    }

    pub fn allocated_capacity(&self) -> usize {
        self.ts.capacity() + self.snaps.capacity() + self.pending_anchors.capacity()
    }
}

/// Bounded sliding-window `LiaCTRAPlan` fallback engine preserving global `base_idx`
/// and ordered pending anchors for future-horizon delayed verdicts.
#[derive(Debug, Clone)]
pub struct LiaFallbackWindow {
    plan: LiaCTRAPlan,
    has_future: bool,
    ts: VecDeque<ExactRat>,
    snaps: VecDeque<IntSnapshot>,
    pending_anchors: VecDeque<(usize, ExactRat)>,
    base_idx: usize,
}

impl LiaFallbackWindow {
    pub fn new(plan: LiaCTRAPlan) -> Self {
        let has_future = !plan.future().is_zero() || lia_query_has_future_ops(plan.body());
        Self::with_future_flag(plan, has_future)
    }

    pub fn with_future_flag(plan: LiaCTRAPlan, has_future: bool) -> Self {
        let query_future = lia_query_has_future_ops(plan.body());
        Self {
            has_future: has_future || query_future || !plan.future().is_zero(),
            plan,
            ts: VecDeque::new(),
            snaps: VecDeque::new(),
            pending_anchors: VecDeque::new(),
            base_idx: 0,
        }
    }

    pub fn requires_delayed(&self) -> bool {
        self.has_future
            || !self.plan.future().is_zero()
            || lia_query_has_future_ops(self.plan.body())
    }

    pub fn future_horizon(&self) -> ExactRat {
        self.plan.future().clone()
    }

    pub fn past_horizon(&self) -> ExactRat {
        self.plan.past().clone()
    }

    fn evict_expired_before(&mut self, cutoff: &ExactRat, guard_end_global_idx: usize) {
        while self.base_idx < guard_end_global_idx
            && self.ts.front().is_some_and(|t| t.lt_rat(cutoff))
        {
            let _ = self.ts.pop_front();
            let _ = self.snaps.pop_front();
            self.base_idx += 1;
        }
        shrink_deque_hysteresis(&mut self.ts);
        shrink_deque_hysteresis(&mut self.snaps);
        shrink_deque_hysteresis(&mut self.pending_anchors);
    }

    pub fn push_event(&mut self, ts: ExactRat, snap: IntSnapshot) -> Result<(), OnlineStepError> {
        validate_lia_event(&ts)?;
        if let Some(last) = self.ts.back() {
            if ts.lt_rat(last) {
                return Err(OnlineStepError::TimestampRegression);
            }
        }
        let next_gidx = self
            .base_idx
            .checked_add(self.ts.len())
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback index overflow".to_string()))?;
        if next_gidx.checked_add(1).is_none() {
            return Err(OnlineStepError::InvalidTraceState(
                "fallback index overflow".to_string(),
            ));
        }

        let cutoff = ts.sub(self.plan.past());
        self.ts.push_back(ts);
        self.snaps.push_back(snap);
        if !self.requires_delayed() && self.pending_anchors.is_empty() {
            let guard = self.base_idx + self.ts.len().saturating_sub(1);
            self.evict_expired_before(&cutoff, guard);
        } else if let Some(&(idx, ref oldest_ts)) = self.pending_anchors.front() {
            let pending_cutoff = oldest_ts.sub(self.plan.past());
            self.evict_expired_before(&pending_cutoff, idx);
        }
        Ok(())
    }

    pub fn current_global_idx(&self) -> Option<usize> {
        if self.ts.is_empty() {
            return None;
        }
        self.base_idx.checked_add(self.ts.len())?.checked_sub(1)
    }

    pub fn eval_current(&self) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        if self.ts.is_empty() {
            return Err(OnlineStepError::InvalidTraceState(
                "cannot evaluate empty LiaFallbackWindow".to_string(),
            ));
        }
        let ts_vec: Vec<ExactRat> = self.ts.iter().cloned().collect();
        let snaps_vec: Vec<IntSnapshot> = self.snaps.iter().cloned().collect();
        let trace =
            IntIndexedTrace::try_new(ts_vec, snaps_vec, self.base_idx).ok_or_else(|| {
                OnlineStepError::InvalidTraceState("fallback IntIndexedTrace invalid".to_string())
            })?;
        eval_lia_plan_checked(&self.plan, &trace, trace.ts().len() - 1)
    }

    /// Atomically evaluates a past-only event via a read-only trial slice covering the active
    /// horizon window and commits `ts`/`snaps`/eviction/`base_idx` only after evaluation succeeds.
    pub fn step_past_only_atomic(
        &mut self,
        ts: ExactRat,
        snap: IntSnapshot,
    ) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() || !self.pending_anchors.is_empty() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        validate_lia_event(&ts)?;
        if let Some(last) = self.ts.back() {
            if ts.lt_rat(last) {
                return Err(OnlineStepError::TimestampRegression);
            }
        }
        let next_gidx = self
            .base_idx
            .checked_add(self.ts.len())
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback index overflow".to_string()))?;
        if next_gidx.checked_add(1).is_none() {
            return Err(OnlineStepError::InvalidTraceState(
                "fallback index overflow".to_string(),
            ));
        }

        let cutoff = ts.sub(self.plan.past());
        let mut trial_drop = 0usize;
        let max_drop = self.ts.len();
        while trial_drop < max_drop && self.ts[trial_drop].lt_rat(&cutoff) {
            trial_drop += 1;
        }
        let trial_base_idx = self
            .base_idx
            .checked_add(trial_drop)
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback index overflow".to_string()))?;
        let trial_len = (self.ts.len() - trial_drop) + 1;
        let mut ts_vec = Vec::with_capacity(trial_len);
        ts_vec.extend(self.ts.iter().skip(trial_drop).cloned());
        ts_vec.push(ts.clone());
        let mut snaps_vec = Vec::with_capacity(trial_len);
        snaps_vec.extend(self.snaps.iter().skip(trial_drop).cloned());
        snaps_vec.push(snap.clone());
        let trace =
            IntIndexedTrace::try_new(ts_vec, snaps_vec, trial_base_idx).ok_or_else(|| {
                OnlineStepError::InvalidTraceState("fallback IntIndexedTrace invalid".to_string())
            })?;
        let ans = eval_lia_plan_checked(&self.plan, &trace, trace.ts().len() - 1)?;

        for _ in 0..trial_drop {
            let _ = self.ts.pop_front();
            let _ = self.snaps.pop_front();
        }
        self.base_idx = trial_base_idx;
        self.ts.push_back(ts);
        self.snaps.push_back(snap);
        shrink_deque_hysteresis(&mut self.ts);
        shrink_deque_hysteresis(&mut self.snaps);
        shrink_deque_hysteresis(&mut self.pending_anchors);
        Ok(ans)
    }

    pub fn step_delayed(
        &mut self,
        ts: ExactRat,
        snap: IntSnapshot,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        validate_lia_event(&ts)?;
        if let Some(last) = self.ts.back() {
            if ts.lt_rat(last) {
                return Err(OnlineStepError::TimestampRegression);
            }
        }
        let gidx = self
            .base_idx
            .checked_add(self.ts.len())
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback index overflow".to_string()))?;
        if gidx.checked_add(1).is_none() {
            return Err(OnlineStepError::InvalidTraceState(
                "fallback index overflow".to_string(),
            ));
        }

        if !self.requires_delayed() && self.pending_anchors.is_empty() {
            let mut ts_vec: Vec<ExactRat> = Vec::with_capacity(self.ts.len() + 1);
            ts_vec.extend(self.ts.iter().cloned());
            ts_vec.push(ts.clone());
            let mut snaps_vec: Vec<IntSnapshot> = Vec::with_capacity(self.snaps.len() + 1);
            snaps_vec.extend(self.snaps.iter().cloned());
            snaps_vec.push(snap.clone());
            let trace = IntIndexedTrace::try_new(ts_vec, snaps_vec, self.base_idx).ok_or_else(
                || {
                    OnlineStepError::InvalidTraceState(
                        "fallback IntIndexedTrace invalid".to_string(),
                    )
                },
            )?;
            let verdict = eval_lia_plan_checked(&self.plan, &trace, trace.ts().len() - 1)?;

            self.ts.push_back(ts.clone());
            self.snaps.push_back(snap);
            let cutoff = ts.sub(self.plan.past());
            let guard = self.base_idx + self.ts.len().saturating_sub(1);
            self.evict_expired_before(&cutoff, guard);
            return Ok(vec![(gidx, verdict)]);
        }

        let mut ready_count = 0usize;
        for &(_, ref anchor_ts) in &self.pending_anchors {
            let settle_bound = anchor_ts.add(self.plan.future());
            if settle_bound.lt_rat(&ts) {
                ready_count += 1;
            } else {
                break;
            }
        }

        let mut verdicts = Vec::with_capacity(ready_count);
        if ready_count > 0 {
            let mut ts_vec: Vec<ExactRat> = Vec::with_capacity(self.ts.len() + 1);
            ts_vec.extend(self.ts.iter().cloned());
            ts_vec.push(ts.clone());
            let mut snaps_vec: Vec<IntSnapshot> = Vec::with_capacity(self.snaps.len() + 1);
            snaps_vec.extend(self.snaps.iter().cloned());
            snaps_vec.push(snap.clone());
            let trace = IntIndexedTrace::try_new(ts_vec, snaps_vec, self.base_idx).ok_or_else(
                || {
                    OnlineStepError::InvalidTraceState(
                        "fallback IntIndexedTrace invalid".to_string(),
                    )
                },
            )?;
            for &(anchor_idx, _) in self.pending_anchors.iter().take(ready_count) {
                let local_idx = anchor_idx.checked_sub(self.base_idx).ok_or_else(|| {
                    OnlineStepError::InvalidTraceState(
                        "settled anchor index evicted prematurely".to_string(),
                    )
                })?;
                if local_idx >= trace.ts().len() {
                    return Err(OnlineStepError::InvalidTraceState(
                        "settled anchor local index out of bounds".to_string(),
                    ));
                }
                let v = eval_lia_plan_checked(&self.plan, &trace, local_idx)?;
                verdicts.push((anchor_idx, v));
            }
        }

        self.ts.push_back(ts.clone());
        self.snaps.push_back(snap);
        self.pending_anchors.push_back((gidx, ts.clone()));
        for _ in 0..ready_count {
            let _ = self.pending_anchors.pop_front();
        }

        if let Some(&(oldest_idx, ref oldest_ts)) = self.pending_anchors.front() {
            let cutoff = oldest_ts.sub(self.plan.past());
            self.evict_expired_before(&cutoff, oldest_idx);
        } else {
            let cutoff = ts.sub(self.plan.past());
            let guard = self.base_idx + self.ts.len();
            self.evict_expired_before(&cutoff, guard);
        }
        Ok(verdicts)
    }

    pub fn flush_delayed(&mut self) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        let mut verdicts = Vec::with_capacity(self.pending_anchors.len());
        if !self.pending_anchors.is_empty() {
            let ts_vec: Vec<ExactRat> = self.ts.iter().cloned().collect();
            let snaps_vec: Vec<IntSnapshot> = self.snaps.iter().cloned().collect();
            let trace = IntIndexedTrace::try_new(ts_vec, snaps_vec, self.base_idx).ok_or_else(
                || {
                    OnlineStepError::InvalidTraceState(
                        "fallback IntIndexedTrace invalid".to_string(),
                    )
                },
            )?;
            for &(anchor_idx, _) in &self.pending_anchors {
                let local_idx = anchor_idx.checked_sub(self.base_idx).ok_or_else(|| {
                    OnlineStepError::InvalidTraceState(
                        "flushed anchor index evicted prematurely".to_string(),
                    )
                })?;
                if local_idx >= trace.ts().len() {
                    return Err(OnlineStepError::InvalidTraceState(
                        "flushed anchor local index out of bounds".to_string(),
                    ));
                }
                let v = eval_lia_plan_checked(&self.plan, &trace, local_idx)?;
                verdicts.push((anchor_idx, v));
            }
            self.pending_anchors.clear();
        }
        self.base_idx = self
            .base_idx
            .checked_add(self.ts.len())
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback base_idx overflow".to_string()))?;
        self.ts.clear();
        self.snaps.clear();
        shrink_deque_hysteresis(&mut self.ts);
        shrink_deque_hysteresis(&mut self.snaps);
        shrink_deque_hysteresis(&mut self.pending_anchors);
        Ok(verdicts)
    }

    pub fn active_len(&self) -> usize {
        self.ts.len().max(self.pending_anchors.len())
    }

    pub fn pending_len(&self) -> usize {
        self.pending_anchors.len()
    }

    pub fn allocated_capacity(&self) -> usize {
        self.ts.capacity() + self.snaps.capacity() + self.pending_anchors.capacity()
    }
}

/// Propositional past-only LRA online monitor tree (`Finding #4`):
/// binds `0 in I` directly to `SingleAnchor` (worst-case `O(1)`) and
/// `0 not in I` to `SinceQueue` (amortized `O(1)`).
enum PropLraNode {
    Drained,
    Leaf(CTRAPlan),
    Neg(Box<PropLraNode>),
    Conj(Box<PropLraNode>, Box<PropLraNode>),
    Disj(Box<PropLraNode>, Box<PropLraNode>),
    Prev {
        interval: Interval,
        child: Box<PropLraNode>,
        prev_ts: Option<ExactRat>,
        prev_val: bool,
    },
    SinceZeroIn {
        anchor: SingleAnchor,
        lhs: Option<Box<PropLraNode>>,
        rhs: Box<PropLraNode>,
    },
    SinceGeneral {
        queue: SinceQueue,
        lhs: Option<Box<PropLraNode>>,
        rhs: Box<PropLraNode>,
    },
}

impl Drop for PropLraNode {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &PropLraNode) -> bool {
            matches!(n, PropLraNode::Leaf(_) | PropLraNode::Drained)
        }
        #[inline]
        fn all_children_leaves(n: &PropLraNode) -> bool {
            match n {
                PropLraNode::Leaf(_) | PropLraNode::Drained => true,
                PropLraNode::Neg(p) | PropLraNode::Prev { child: p, .. } => is_leaf(p),
                PropLraNode::Conj(p, q) | PropLraNode::Disj(p, q) => is_leaf(p) && is_leaf(q),
                PropLraNode::SinceZeroIn { lhs, rhs, .. }
                | PropLraNode::SinceGeneral { lhs, rhs, .. } => {
                    lhs.as_ref().is_none_or(|l| is_leaf(l)) && is_leaf(rhs)
                }
            }
        }
        #[inline]
        fn drain(n: &mut PropLraNode, stack: &mut Vec<PropLraNode>) {
            match n {
                PropLraNode::Leaf(_) | PropLraNode::Drained => {}
                PropLraNode::Neg(p) | PropLraNode::Prev { child: p, .. } => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), PropLraNode::Drained));
                    }
                }
                PropLraNode::Conj(p, q) | PropLraNode::Disj(p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), PropLraNode::Drained));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), PropLraNode::Drained));
                    }
                }
                PropLraNode::SinceZeroIn { lhs, rhs, .. }
                | PropLraNode::SinceGeneral { lhs, rhs, .. } => {
                    if !is_leaf(rhs) {
                        stack.push(std::mem::replace(rhs.as_mut(), PropLraNode::Drained));
                    }
                    if let Some(l) = lhs
                        && !is_leaf(l)
                    {
                        stack.push(std::mem::replace(l.as_mut(), PropLraNode::Drained));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<PropLraNode> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl Clone for PropLraNode {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a PropLraNode),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev {
                interval: Interval,
                prev_ts: Option<ExactRat>,
                prev_val: bool,
            },
            ExitSinceZeroIn {
                anchor: SingleAnchor,
                has_lhs: bool,
            },
            ExitSinceGeneral {
                queue: SinceQueue,
                has_lhs: bool,
            },
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<PropLraNode> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    PropLraNode::Drained => vals.push(PropLraNode::Drained),
                    PropLraNode::Leaf(plan) => vals.push(PropLraNode::Leaf(plan.clone())),
                    PropLraNode::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    PropLraNode::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    PropLraNode::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    PropLraNode::Prev {
                        interval,
                        child,
                        prev_ts,
                        prev_val,
                    } => {
                        ops.push(Op::ExitPrev {
                            interval: interval.clone(),
                            prev_ts: prev_ts.clone(),
                            prev_val: *prev_val,
                        });
                        ops.push(Op::Enter(child));
                    }
                    PropLraNode::SinceZeroIn { anchor, lhs, rhs } => {
                        ops.push(Op::ExitSinceZeroIn {
                            anchor: anchor.clone(),
                            has_lhs: lhs.is_some(),
                        });
                        ops.push(Op::Enter(rhs));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l));
                        }
                    }
                    PropLraNode::SinceGeneral { queue, lhs, rhs } => {
                        ops.push(Op::ExitSinceGeneral {
                            queue: queue.clone(),
                            has_lhs: lhs.is_some(),
                        });
                        ops.push(Op::Enter(rhs));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l));
                        }
                    }
                },
                Op::ExitNeg => {
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLraNode::Neg(p));
                }
                Op::ExitConj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLraNode::Conj(p, q));
                }
                Op::ExitDisj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLraNode::Disj(p, q));
                }
                Op::ExitPrev {
                    interval,
                    prev_ts,
                    prev_val,
                } => {
                    let child = Box::new(vals.pop().unwrap());
                    vals.push(PropLraNode::Prev {
                        interval,
                        child,
                        prev_ts,
                        prev_val,
                    });
                }
                Op::ExitSinceZeroIn { anchor, has_lhs } => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = if has_lhs {
                        Some(Box::new(vals.pop().unwrap()))
                    } else {
                        None
                    };
                    vals.push(PropLraNode::SinceZeroIn { anchor, lhs, rhs });
                }
                Op::ExitSinceGeneral { queue, has_lhs } => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = if has_lhs {
                        Some(Box::new(vals.pop().unwrap()))
                    } else {
                        None
                    };
                    vals.push(PropLraNode::SinceGeneral { queue, lhs, rhs });
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl core::fmt::Debug for PropLraNode {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Node(&'a PropLraNode),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Node(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Node(node) => match node {
                    PropLraNode::Drained => f.write_str("Drained")?,
                    PropLraNode::Leaf(plan) => write!(f, "Leaf({plan:?})")?,
                    PropLraNode::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Node(p));
                    }
                    PropLraNode::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Node(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Node(p));
                    }
                    PropLraNode::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Node(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Node(p));
                    }
                    PropLraNode::Prev {
                        interval,
                        child,
                        prev_ts,
                        prev_val,
                    } => {
                        write!(
                            f,
                            "Prev {{ interval: {interval:?}, prev_ts: {prev_ts:?}, prev_val: {prev_val:?}, child: "
                        )?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Node(child));
                    }
                    PropLraNode::SinceZeroIn { anchor, lhs, rhs } => {
                        write!(f, "SinceZeroIn {{ anchor: {anchor:?}, lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Node(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        if let Some(l) = lhs {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Node(l));
                            stack.push(Tok::Str("Some("));
                        } else {
                            stack.push(Tok::Str("None"));
                        }
                    }
                    PropLraNode::SinceGeneral { queue, lhs, rhs } => {
                        write!(f, "SinceGeneral {{ queue: {queue:?}, lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Node(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        if let Some(l) = lhs {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Node(l));
                            stack.push(Tok::Str("Some("));
                        } else {
                            stack.push(Tok::Str("None"));
                        }
                    }
                },
            }
        }
        Ok(())
    }
}

impl PropLraNode {
    fn compile(f: &CoreFormula) -> Result<Self, CompileError> {
        if core_has_future(f) || core_has_free_vars(f) {
            return Err(CompileError::UnguardedAdom);
        }
        let temporal_nodes = collect_core_temporal_nodes(f);
        enum Op<'a> {
            Enter(&'a CoreFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev(Interval),
            ExitOnce(Interval),
            ExitSince(Interval),
        }
        let mut ops = vec![Op::Enter(f)];
        let mut vals: Vec<PropLraNode> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => {
                    if !temporal_nodes.contains(&(std::ptr::from_ref(node) as usize)) {
                        vals.push(PropLraNode::Leaf(compile_lra(node)?));
                        continue;
                    }
                    match node {
                        CoreFormula::Neg(p) => {
                            ops.push(Op::ExitNeg);
                            ops.push(Op::Enter(p));
                        }
                        CoreFormula::Conj(p, q) => {
                            ops.push(Op::ExitConj);
                            ops.push(Op::Enter(q));
                            ops.push(Op::Enter(p));
                        }
                        CoreFormula::Disj(p, q) => {
                            ops.push(Op::ExitDisj);
                            ops.push(Op::Enter(q));
                            ops.push(Op::Enter(p));
                        }
                        CoreFormula::Prev(iv, p) => {
                            if !iv.is_well_formed() {
                                return Err(CompileError::MalformedInterval);
                            }
                            ops.push(Op::ExitPrev(iv.clone()));
                            ops.push(Op::Enter(p));
                        }
                        CoreFormula::Once(iv, p) => {
                            if !iv.is_well_formed() {
                                return Err(CompileError::MalformedInterval);
                            }
                            ops.push(Op::ExitOnce(iv.clone()));
                            ops.push(Op::Enter(p));
                        }
                        CoreFormula::Since(iv, p, q) => {
                            if !iv.is_well_formed() {
                                return Err(CompileError::MalformedInterval);
                            }
                            ops.push(Op::ExitSince(iv.clone()));
                            ops.push(Op::Enter(q));
                            ops.push(Op::Enter(p));
                        }
                        _ => return Err(CompileError::UnguardedAdom),
                    }
                }
                Op::ExitNeg => {
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLraNode::Neg(p));
                }
                Op::ExitConj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLraNode::Conj(p, q));
                }
                Op::ExitDisj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLraNode::Disj(p, q));
                }
                Op::ExitPrev(interval) => {
                    let child = Box::new(vals.pop().unwrap());
                    vals.push(PropLraNode::Prev {
                        interval,
                        child,
                        prev_ts: None,
                        prev_val: false,
                    });
                }
                Op::ExitOnce(iv) => {
                    let child = Box::new(vals.pop().unwrap());
                    if let Some(anchor) = SingleAnchor::new(iv.clone()) {
                        vals.push(PropLraNode::SinceZeroIn {
                            anchor,
                            lhs: None,
                            rhs: child,
                        });
                    } else {
                        vals.push(PropLraNode::SinceGeneral {
                            queue: SinceQueue::new(iv),
                            lhs: None,
                            rhs: child,
                        });
                    }
                }
                Op::ExitSince(iv) => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Some(Box::new(vals.pop().unwrap()));
                    if let Some(anchor) = SingleAnchor::new(iv.clone()) {
                        vals.push(PropLraNode::SinceZeroIn { anchor, lhs, rhs });
                    } else {
                        vals.push(PropLraNode::SinceGeneral {
                            queue: SinceQueue::new(iv),
                            lhs,
                            rhs,
                        });
                    }
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    fn collect_leaf_verdicts(
        &self,
        single: &IndexedTrace,
        out: &mut Vec<bool>,
    ) -> Result<(), OnlineStepError> {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                PropLraNode::Drained => {
                    unreachable!("PropLraNode::Drained is only created inside Drop")
                }
                PropLraNode::Leaf(plan) => {
                    out.push(eval_plan_checked(plan, single, 0)?);
                }
                PropLraNode::Neg(p) | PropLraNode::Prev { child: p, .. } => {
                    stack.push(p);
                }
                PropLraNode::Conj(p, q) | PropLraNode::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                PropLraNode::SinceZeroIn { lhs, rhs, .. }
                | PropLraNode::SinceGeneral { lhs, rhs, .. } => {
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
            }
        }
        Ok(())
    }

    fn apply_with_verdicts(&mut self, ts: &ExactRat, verdicts: &[bool]) -> bool {
        enum Op<'a> {
            Enter(&'a mut PropLraNode),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev {
                interval: &'a Interval,
                prev_ts: &'a mut Option<ExactRat>,
                prev_val: &'a mut bool,
            },
            ExitSinceZeroIn {
                anchor: &'a mut SingleAnchor,
                has_lhs: bool,
            },
            ExitSinceGeneral {
                queue: &'a mut SinceQueue,
                has_lhs: bool,
            },
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        let mut cursor = 0usize;
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    PropLraNode::Drained => {
                        unreachable!("PropLraNode::Drained is only created inside Drop")
                    }
                    PropLraNode::Leaf(_) => {
                        vals.push(verdicts[cursor]);
                        cursor += 1;
                    }
                    PropLraNode::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p.as_mut()));
                    }
                    PropLraNode::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q.as_mut()));
                        ops.push(Op::Enter(p.as_mut()));
                    }
                    PropLraNode::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q.as_mut()));
                        ops.push(Op::Enter(p.as_mut()));
                    }
                    PropLraNode::Prev {
                        interval,
                        child,
                        prev_ts,
                        prev_val,
                    } => {
                        ops.push(Op::ExitPrev {
                            interval,
                            prev_ts,
                            prev_val,
                        });
                        ops.push(Op::Enter(child.as_mut()));
                    }
                    PropLraNode::SinceZeroIn { anchor, lhs, rhs } => {
                        let has_lhs = lhs.is_some();
                        ops.push(Op::ExitSinceZeroIn { anchor, has_lhs });
                        ops.push(Op::Enter(rhs.as_mut()));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l.as_mut()));
                        }
                    }
                    PropLraNode::SinceGeneral { queue, lhs, rhs } => {
                        let has_lhs = lhs.is_some();
                        ops.push(Op::ExitSinceGeneral { queue, has_lhs });
                        ops.push(Op::Enter(rhs.as_mut()));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l.as_mut()));
                        }
                    }
                },
                Op::ExitNeg => {
                    let v = vals.pop().unwrap();
                    vals.push(!v);
                }
                Op::ExitConj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a && b);
                }
                Op::ExitDisj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a || b);
                }
                Op::ExitPrev {
                    interval,
                    prev_ts,
                    prev_val,
                } => {
                    let cur_val = vals.pop().unwrap();
                    let ans = match prev_ts {
                        None => false,
                        Some(pt) => {
                            let delta = ts.sub(pt);
                            *prev_val && interval.contains(&delta)
                        }
                    };
                    *prev_ts = Some(ts.clone());
                    *prev_val = cur_val;
                    vals.push(ans);
                }
                Op::ExitSinceZeroIn { anchor, has_lhs } => {
                    let beta_ok = vals.pop().unwrap();
                    let alpha_ok = if has_lhs { vals.pop().unwrap() } else { true };
                    vals.push(anchor.step(ts.clone(), alpha_ok, beta_ok));
                }
                Op::ExitSinceGeneral { queue, has_lhs } => {
                    let beta_ok = vals.pop().unwrap();
                    let alpha_ok = if has_lhs { vals.pop().unwrap() } else { true };
                    vals.push(queue.step_in_place(ts.clone(), alpha_ok, beta_ok));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn step(&mut self, ts: &ExactRat, single: &IndexedTrace) -> Result<bool, OnlineStepError> {
        if let PropLraNode::Leaf(plan) = self {
            return eval_plan_checked(plan, single, 0);
        }
        let mut verdicts = Vec::new();
        self.collect_leaf_verdicts(single, &mut verdicts)?;
        Ok(self.apply_with_verdicts(ts, &verdicts))
    }

    fn active_len(&self) -> usize {
        let mut stack = vec![self];
        let mut best = 0usize;
        while let Some(node) = stack.pop() {
            match node {
                PropLraNode::Drained | PropLraNode::Leaf(_) => {}
                PropLraNode::Neg(p) => stack.push(p),
                PropLraNode::Conj(p, q) | PropLraNode::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                PropLraNode::Prev { child, prev_ts, .. } => {
                    best = best.max(usize::from(prev_ts.is_some()));
                    stack.push(child);
                }
                PropLraNode::SinceZeroIn { anchor, lhs, rhs } => {
                    best = best.max(usize::from(anchor.has_anchor()));
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
                PropLraNode::SinceGeneral { queue, lhs, rhs } => {
                    best = best.max(queue.anchors_len());
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
            }
        }
        best
    }

    fn allocated_capacity(&self) -> usize {
        let mut stack = vec![self];
        let mut total = 0usize;
        while let Some(node) = stack.pop() {
            match node {
                PropLraNode::Drained | PropLraNode::Leaf(_) => {}
                PropLraNode::Neg(p) => stack.push(p),
                PropLraNode::Conj(p, q) | PropLraNode::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                PropLraNode::Prev { child, prev_ts, .. } => {
                    total += usize::from(prev_ts.is_some());
                    stack.push(child);
                }
                PropLraNode::SinceZeroIn { anchor, lhs, rhs } => {
                    total += usize::from(anchor.has_anchor());
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
                PropLraNode::SinceGeneral { queue, lhs, rhs } => {
                    total += queue.allocated_capacity();
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
            }
        }
        total
    }
}

/// Propositional past-only LIA online monitor tree (`Finding #4`):
/// binds `0 in I` directly to `SingleAnchor` (worst-case `O(1)`) and
/// `0 not in I` to `SinceQueue` (amortized `O(1)`).
enum PropLiaNode {
    Drained,
    Leaf(LiaCTRAPlan),
    Neg(Box<PropLiaNode>),
    Conj(Box<PropLiaNode>, Box<PropLiaNode>),
    Disj(Box<PropLiaNode>, Box<PropLiaNode>),
    Prev {
        interval: Interval,
        child: Box<PropLiaNode>,
        prev_ts: Option<ExactRat>,
        prev_val: bool,
    },
    SinceZeroIn {
        anchor: SingleAnchor,
        lhs: Option<Box<PropLiaNode>>,
        rhs: Box<PropLiaNode>,
    },
    SinceGeneral {
        queue: SinceQueue,
        lhs: Option<Box<PropLiaNode>>,
        rhs: Box<PropLiaNode>,
    },
}

impl Drop for PropLiaNode {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &PropLiaNode) -> bool {
            matches!(n, PropLiaNode::Leaf(_) | PropLiaNode::Drained)
        }
        #[inline]
        fn all_children_leaves(n: &PropLiaNode) -> bool {
            match n {
                PropLiaNode::Leaf(_) | PropLiaNode::Drained => true,
                PropLiaNode::Neg(p) | PropLiaNode::Prev { child: p, .. } => is_leaf(p),
                PropLiaNode::Conj(p, q) | PropLiaNode::Disj(p, q) => is_leaf(p) && is_leaf(q),
                PropLiaNode::SinceZeroIn { lhs, rhs, .. }
                | PropLiaNode::SinceGeneral { lhs, rhs, .. } => {
                    lhs.as_ref().is_none_or(|l| is_leaf(l)) && is_leaf(rhs)
                }
            }
        }
        #[inline]
        fn drain(n: &mut PropLiaNode, stack: &mut Vec<PropLiaNode>) {
            match n {
                PropLiaNode::Leaf(_) | PropLiaNode::Drained => {}
                PropLiaNode::Neg(p) | PropLiaNode::Prev { child: p, .. } => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), PropLiaNode::Drained));
                    }
                }
                PropLiaNode::Conj(p, q) | PropLiaNode::Disj(p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), PropLiaNode::Drained));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), PropLiaNode::Drained));
                    }
                }
                PropLiaNode::SinceZeroIn { lhs, rhs, .. }
                | PropLiaNode::SinceGeneral { lhs, rhs, .. } => {
                    if !is_leaf(rhs) {
                        stack.push(std::mem::replace(rhs.as_mut(), PropLiaNode::Drained));
                    }
                    if let Some(l) = lhs
                        && !is_leaf(l)
                    {
                        stack.push(std::mem::replace(l.as_mut(), PropLiaNode::Drained));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<PropLiaNode> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl Clone for PropLiaNode {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a PropLiaNode),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev {
                interval: Interval,
                prev_ts: Option<ExactRat>,
                prev_val: bool,
            },
            ExitSinceZeroIn {
                anchor: SingleAnchor,
                has_lhs: bool,
            },
            ExitSinceGeneral {
                queue: SinceQueue,
                has_lhs: bool,
            },
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<PropLiaNode> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    PropLiaNode::Drained => vals.push(PropLiaNode::Drained),
                    PropLiaNode::Leaf(plan) => vals.push(PropLiaNode::Leaf(plan.clone())),
                    PropLiaNode::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    PropLiaNode::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    PropLiaNode::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    PropLiaNode::Prev {
                        interval,
                        child,
                        prev_ts,
                        prev_val,
                    } => {
                        ops.push(Op::ExitPrev {
                            interval: interval.clone(),
                            prev_ts: prev_ts.clone(),
                            prev_val: *prev_val,
                        });
                        ops.push(Op::Enter(child));
                    }
                    PropLiaNode::SinceZeroIn { anchor, lhs, rhs } => {
                        ops.push(Op::ExitSinceZeroIn {
                            anchor: anchor.clone(),
                            has_lhs: lhs.is_some(),
                        });
                        ops.push(Op::Enter(rhs));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l));
                        }
                    }
                    PropLiaNode::SinceGeneral { queue, lhs, rhs } => {
                        ops.push(Op::ExitSinceGeneral {
                            queue: queue.clone(),
                            has_lhs: lhs.is_some(),
                        });
                        ops.push(Op::Enter(rhs));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l));
                        }
                    }
                },
                Op::ExitNeg => {
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLiaNode::Neg(p));
                }
                Op::ExitConj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLiaNode::Conj(p, q));
                }
                Op::ExitDisj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLiaNode::Disj(p, q));
                }
                Op::ExitPrev {
                    interval,
                    prev_ts,
                    prev_val,
                } => {
                    let child = Box::new(vals.pop().unwrap());
                    vals.push(PropLiaNode::Prev {
                        interval,
                        child,
                        prev_ts,
                        prev_val,
                    });
                }
                Op::ExitSinceZeroIn { anchor, has_lhs } => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = if has_lhs {
                        Some(Box::new(vals.pop().unwrap()))
                    } else {
                        None
                    };
                    vals.push(PropLiaNode::SinceZeroIn { anchor, lhs, rhs });
                }
                Op::ExitSinceGeneral { queue, has_lhs } => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = if has_lhs {
                        Some(Box::new(vals.pop().unwrap()))
                    } else {
                        None
                    };
                    vals.push(PropLiaNode::SinceGeneral { queue, lhs, rhs });
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl core::fmt::Debug for PropLiaNode {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Node(&'a PropLiaNode),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Node(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Node(node) => match node {
                    PropLiaNode::Drained => f.write_str("Drained")?,
                    PropLiaNode::Leaf(plan) => write!(f, "Leaf({plan:?})")?,
                    PropLiaNode::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Node(p));
                    }
                    PropLiaNode::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Node(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Node(p));
                    }
                    PropLiaNode::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Node(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Node(p));
                    }
                    PropLiaNode::Prev {
                        interval,
                        child,
                        prev_ts,
                        prev_val,
                    } => {
                        write!(
                            f,
                            "Prev {{ interval: {interval:?}, prev_ts: {prev_ts:?}, prev_val: {prev_val:?}, child: "
                        )?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Node(child));
                    }
                    PropLiaNode::SinceZeroIn { anchor, lhs, rhs } => {
                        write!(f, "SinceZeroIn {{ anchor: {anchor:?}, lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Node(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        if let Some(l) = lhs {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Node(l));
                            stack.push(Tok::Str("Some("));
                        } else {
                            stack.push(Tok::Str("None"));
                        }
                    }
                    PropLiaNode::SinceGeneral { queue, lhs, rhs } => {
                        write!(f, "SinceGeneral {{ queue: {queue:?}, lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Node(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        if let Some(l) = lhs {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Node(l));
                            stack.push(Tok::Str("Some("));
                        } else {
                            stack.push(Tok::Str("None"));
                        }
                    }
                },
            }
        }
        Ok(())
    }
}

impl PropLiaNode {
    fn compile(f: &IntFormula) -> Result<Self, LiaCompileError> {
        if int_has_future(f) || int_has_free_vars(f) {
            return Err(LiaCompileError::UnguardedAdom);
        }
        let temporal_nodes = collect_int_temporal_nodes(f);
        enum Op<'a> {
            Enter(&'a IntFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev(Interval),
            ExitOnce(Interval),
            ExitSince(Interval),
        }
        let mut ops = vec![Op::Enter(f)];
        let mut vals: Vec<PropLiaNode> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => {
                    if !temporal_nodes.contains(&(std::ptr::from_ref(node) as usize)) {
                        vals.push(PropLiaNode::Leaf(compile_lia(node)?));
                        continue;
                    }
                    match node {
                        IntFormula::Neg(p) => {
                            ops.push(Op::ExitNeg);
                            ops.push(Op::Enter(p));
                        }
                        IntFormula::Conj(p, q) => {
                            ops.push(Op::ExitConj);
                            ops.push(Op::Enter(q));
                            ops.push(Op::Enter(p));
                        }
                        IntFormula::Disj(p, q) => {
                            ops.push(Op::ExitDisj);
                            ops.push(Op::Enter(q));
                            ops.push(Op::Enter(p));
                        }
                        IntFormula::Prev(iv, p) => {
                            if !iv.is_well_formed() {
                                return Err(LiaCompileError::MalformedInterval);
                            }
                            ops.push(Op::ExitPrev(iv.clone()));
                            ops.push(Op::Enter(p));
                        }
                        IntFormula::Once(iv, p) => {
                            if !iv.is_well_formed() {
                                return Err(LiaCompileError::MalformedInterval);
                            }
                            ops.push(Op::ExitOnce(iv.clone()));
                            ops.push(Op::Enter(p));
                        }
                        IntFormula::Since(iv, p, q) => {
                            if !iv.is_well_formed() {
                                return Err(LiaCompileError::MalformedInterval);
                            }
                            ops.push(Op::ExitSince(iv.clone()));
                            ops.push(Op::Enter(q));
                            ops.push(Op::Enter(p));
                        }
                        _ => return Err(LiaCompileError::UnguardedAdom),
                    }
                }
                Op::ExitNeg => {
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLiaNode::Neg(p));
                }
                Op::ExitConj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLiaNode::Conj(p, q));
                }
                Op::ExitDisj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropLiaNode::Disj(p, q));
                }
                Op::ExitPrev(interval) => {
                    let child = Box::new(vals.pop().unwrap());
                    vals.push(PropLiaNode::Prev {
                        interval,
                        child,
                        prev_ts: None,
                        prev_val: false,
                    });
                }
                Op::ExitOnce(iv) => {
                    let child = Box::new(vals.pop().unwrap());
                    if let Some(anchor) = SingleAnchor::new(iv.clone()) {
                        vals.push(PropLiaNode::SinceZeroIn {
                            anchor,
                            lhs: None,
                            rhs: child,
                        });
                    } else {
                        vals.push(PropLiaNode::SinceGeneral {
                            queue: SinceQueue::new(iv),
                            lhs: None,
                            rhs: child,
                        });
                    }
                }
                Op::ExitSince(iv) => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Some(Box::new(vals.pop().unwrap()));
                    if let Some(anchor) = SingleAnchor::new(iv.clone()) {
                        vals.push(PropLiaNode::SinceZeroIn { anchor, lhs, rhs });
                    } else {
                        vals.push(PropLiaNode::SinceGeneral {
                            queue: SinceQueue::new(iv),
                            lhs,
                            rhs,
                        });
                    }
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    fn collect_leaf_verdicts(
        &self,
        single: &IntIndexedTrace,
        out: &mut Vec<bool>,
    ) -> Result<(), OnlineStepError> {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                PropLiaNode::Drained => {
                    unreachable!("PropLiaNode::Drained is only created inside Drop")
                }
                PropLiaNode::Leaf(plan) => {
                    out.push(eval_lia_plan_checked(plan, single, 0)?);
                }
                PropLiaNode::Neg(p) | PropLiaNode::Prev { child: p, .. } => {
                    stack.push(p);
                }
                PropLiaNode::Conj(p, q) | PropLiaNode::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                PropLiaNode::SinceZeroIn { lhs, rhs, .. }
                | PropLiaNode::SinceGeneral { lhs, rhs, .. } => {
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
            }
        }
        Ok(())
    }

    fn apply_with_verdicts(&mut self, ts: &ExactRat, verdicts: &[bool]) -> bool {
        enum Op<'a> {
            Enter(&'a mut PropLiaNode),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev {
                interval: &'a Interval,
                prev_ts: &'a mut Option<ExactRat>,
                prev_val: &'a mut bool,
            },
            ExitSinceZeroIn {
                anchor: &'a mut SingleAnchor,
                has_lhs: bool,
            },
            ExitSinceGeneral {
                queue: &'a mut SinceQueue,
                has_lhs: bool,
            },
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        let mut cursor = 0usize;
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    PropLiaNode::Drained => {
                        unreachable!("PropLiaNode::Drained is only created inside Drop")
                    }
                    PropLiaNode::Leaf(_) => {
                        vals.push(verdicts[cursor]);
                        cursor += 1;
                    }
                    PropLiaNode::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p.as_mut()));
                    }
                    PropLiaNode::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q.as_mut()));
                        ops.push(Op::Enter(p.as_mut()));
                    }
                    PropLiaNode::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q.as_mut()));
                        ops.push(Op::Enter(p.as_mut()));
                    }
                    PropLiaNode::Prev {
                        interval,
                        child,
                        prev_ts,
                        prev_val,
                    } => {
                        ops.push(Op::ExitPrev {
                            interval,
                            prev_ts,
                            prev_val,
                        });
                        ops.push(Op::Enter(child.as_mut()));
                    }
                    PropLiaNode::SinceZeroIn { anchor, lhs, rhs } => {
                        let has_lhs = lhs.is_some();
                        ops.push(Op::ExitSinceZeroIn { anchor, has_lhs });
                        ops.push(Op::Enter(rhs.as_mut()));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l.as_mut()));
                        }
                    }
                    PropLiaNode::SinceGeneral { queue, lhs, rhs } => {
                        let has_lhs = lhs.is_some();
                        ops.push(Op::ExitSinceGeneral { queue, has_lhs });
                        ops.push(Op::Enter(rhs.as_mut()));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l.as_mut()));
                        }
                    }
                },
                Op::ExitNeg => {
                    let v = vals.pop().unwrap();
                    vals.push(!v);
                }
                Op::ExitConj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a && b);
                }
                Op::ExitDisj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a || b);
                }
                Op::ExitPrev {
                    interval,
                    prev_ts,
                    prev_val,
                } => {
                    let cur_val = vals.pop().unwrap();
                    let ans = match prev_ts {
                        None => false,
                        Some(pt) => {
                            let delta = ts.sub(pt);
                            *prev_val && interval.contains(&delta)
                        }
                    };
                    *prev_ts = Some(ts.clone());
                    *prev_val = cur_val;
                    vals.push(ans);
                }
                Op::ExitSinceZeroIn { anchor, has_lhs } => {
                    let beta_ok = vals.pop().unwrap();
                    let alpha_ok = if has_lhs { vals.pop().unwrap() } else { true };
                    vals.push(anchor.step(ts.clone(), alpha_ok, beta_ok));
                }
                Op::ExitSinceGeneral { queue, has_lhs } => {
                    let beta_ok = vals.pop().unwrap();
                    let alpha_ok = if has_lhs { vals.pop().unwrap() } else { true };
                    vals.push(queue.step_in_place(ts.clone(), alpha_ok, beta_ok));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn step(&mut self, ts: &ExactRat, single: &IntIndexedTrace) -> Result<bool, OnlineStepError> {
        if let PropLiaNode::Leaf(plan) = self {
            return eval_lia_plan_checked(plan, single, 0);
        }
        let mut verdicts = Vec::new();
        self.collect_leaf_verdicts(single, &mut verdicts)?;
        Ok(self.apply_with_verdicts(ts, &verdicts))
    }

    fn active_len(&self) -> usize {
        let mut stack = vec![self];
        let mut best = 0usize;
        while let Some(node) = stack.pop() {
            match node {
                PropLiaNode::Drained | PropLiaNode::Leaf(_) => {}
                PropLiaNode::Neg(p) => stack.push(p),
                PropLiaNode::Conj(p, q) | PropLiaNode::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                PropLiaNode::Prev { child, prev_ts, .. } => {
                    best = best.max(usize::from(prev_ts.is_some()));
                    stack.push(child);
                }
                PropLiaNode::SinceZeroIn { anchor, lhs, rhs } => {
                    best = best.max(usize::from(anchor.has_anchor()));
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
                PropLiaNode::SinceGeneral { queue, lhs, rhs } => {
                    best = best.max(queue.anchors_len());
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
            }
        }
        best
    }

    fn allocated_capacity(&self) -> usize {
        let mut stack = vec![self];
        let mut total = 0usize;
        while let Some(node) = stack.pop() {
            match node {
                PropLiaNode::Drained | PropLiaNode::Leaf(_) => {}
                PropLiaNode::Neg(p) => stack.push(p),
                PropLiaNode::Conj(p, q) | PropLiaNode::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                PropLiaNode::Prev { child, prev_ts, .. } => {
                    total += usize::from(prev_ts.is_some());
                    stack.push(child);
                }
                PropLiaNode::SinceZeroIn { anchor, lhs, rhs } => {
                    total += usize::from(anchor.has_anchor());
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
                PropLiaNode::SinceGeneral { queue, lhs, rhs } => {
                    total += queue.allocated_capacity();
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
            }
        }
        total
    }
}

fn template_side_has_bounds(tpl: &LraEventWitnessTemplate) -> (bool, bool) {
    let mut has_lower = false;
    let mut has_upper = false;
    for branch in tpl.branches() {
        for c in branch.constraints() {
            match c {
                TupleAtomConstraint::Lower { .. } => has_lower = true,
                TupleAtomConstraint::Upper { .. } => has_upper = true,
                TupleAtomConstraint::Eq { .. } => {
                    has_lower = true;
                    has_upper = true;
                }
                TupleAtomConstraint::Guard { .. }
                | TupleAtomConstraint::Rel { .. }
                | TupleAtomConstraint::Tp { .. } => {}
            }
        }
    }
    (has_lower, has_upper)
}

fn runtime_witness_to_bounds(
    w: RuntimeConvexWitness,
) -> (bool, Option<LowerBound>, Option<UpperBound>) {
    match w {
        RuntimeConvexWitness::Empty => (false, None, None),
        RuntimeConvexWitness::Interval(iv) => {
            let lo = iv.lower.map(|b| LowerBound::Finite {
                val: b.value,
                strict: b.strict,
            });
            let hi = iv.upper.map(|b| UpperBound::Finite {
                val: b.value,
                strict: b.strict,
            });
            (true, lo, hi)
        }
    }
}

fn witness_pair_to_shared_input(
    ts: ExactRat,
    lw: RuntimeConvexWitness,
    rw: RuntimeConvexWitness,
) -> SharedSinceInput {
    let (alpha_guard, alpha_lo, alpha_hi) = runtime_witness_to_bounds(lw);
    let (beta_guard, beta_lo, beta_hi) = runtime_witness_to_bounds(rw);
    SharedSinceInput {
        ts,
        alpha_guard,
        alpha_lo,
        alpha_hi,
        beta_guard,
        beta_lo,
        beta_hi,
    }
}

fn poly_rats_wf(p: &Poly) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            Poly::Const(q) => {
                if !exact_rat_is_wf(q) {
                    return false;
                }
            }
            Poly::Var(_) => {}
            Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    true
}

fn core_rats_wf(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(a) => {
                if !poly_rats_wf(&a.lhs) || !poly_rats_wf(&a.rhs) {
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

fn poly_has_free_var(p: &Poly, depth: usize) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            Poly::Const(_) => {}
            Poly::Var(v) => {
                if *v >= depth {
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

fn core_has_free_vars(f: &CoreFormula) -> bool {
    let mut stack = vec![(f, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        match node {
            CoreFormula::Atom(a) => {
                if poly_has_free_var(&a.lhs, depth) || poly_has_free_var(&a.rhs, depth) {
                    return true;
                }
            }
            CoreFormula::Rel { args, .. } => {
                if args.iter().any(|&v| v >= depth) {
                    return true;
                }
            }
            CoreFormula::Tp(v) => {
                if *v >= depth {
                    return true;
                }
            }
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                let Some(next_depth) = depth.checked_add(1) else {
                    return true;
                };
                stack.push((p, next_depth));
            }
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p) => stack.push((p, depth)),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push((q, depth));
                stack.push((p, depth));
            }
        }
    }
    false
}

fn int_poly_has_free_var(p: &IntPoly, depth: usize) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            IntPoly::Const(_) => {}
            IntPoly::Var(v) => {
                if *v >= depth {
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

fn int_has_free_vars(f: &IntFormula) -> bool {
    let mut stack = vec![(f, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        match node {
            IntFormula::Atom(IntArithAtom::Cmp { lhs, rhs, .. }) => {
                if int_poly_has_free_var(lhs, depth) || int_poly_has_free_var(rhs, depth) {
                    return true;
                }
            }
            IntFormula::Atom(IntArithAtom::Congr { expr, .. }) => {
                if int_poly_has_free_var(expr, depth) {
                    return true;
                }
            }
            IntFormula::Rel { args, .. } => {
                if args.iter().any(|&v| v >= depth) {
                    return true;
                }
            }
            IntFormula::Tp(v) => {
                if *v >= depth {
                    return true;
                }
            }
            IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                let Some(next_depth) = depth.checked_add(1) else {
                    return true;
                };
                stack.push((p, next_depth));
            }
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p) => stack.push((p, depth)),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => {
                stack.push((q, depth));
                stack.push((p, depth));
            }
        }
    }
    false
}

fn max_rat_opt(a: Option<ExactRat>, b: Option<ExactRat>) -> Option<ExactRat> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x.lt_rat(&y) { y } else { x }),
        _ => None,
    }
}

fn checked_interval_horizon(
    iv: &Interval,
    child: Option<ExactRat>,
) -> Option<ExactRat> {
    match (&iv.right, child) {
        (RightBound::Finite(r), Some(c)) => {
            let h = c.add(r);
            Some(if h.is_positive() { h } else { ExactRat::zero() })
        }
        _ => None,
    }
}

fn core_past_horizon_checked(f: &CoreFormula) -> Result<Option<ExactRat>, CompileError> {
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitMax,
        ExitHorizon(&'a Interval),
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<Option<ExactRat>> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                CoreFormula::Atom(a) => {
                    if !poly_rats_wf(&a.lhs) || !poly_rats_wf(&a.rhs) {
                        return Err(CompileError::MalformedInterval);
                    }
                    vals.push(Some(ExactRat::zero()));
                }
                CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {
                    vals.push(Some(ExactRat::zero()));
                }
                CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Next(iv, p) | CoreFormula::Eventually(iv, p) => {
                    if !iv.is_well_formed() {
                        return Err(CompileError::MalformedInterval);
                    }
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                    ops.push(Op::ExitMax);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Until(iv, p, q) => {
                    if !iv.is_well_formed() {
                        return Err(CompileError::MalformedInterval);
                    }
                    ops.push(Op::ExitMax);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Prev(iv, p) | CoreFormula::Once(iv, p) => {
                    if !iv.is_well_formed() {
                        return Err(CompileError::MalformedInterval);
                    }
                    if let RightBound::Finite(r) = &iv.right
                        && !exact_rat_is_wf(r)
                    {
                        return Err(CompileError::MalformedInterval);
                    }
                    ops.push(Op::ExitHorizon(iv));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Since(iv, p, q) => {
                    if !iv.is_well_formed() {
                        return Err(CompileError::MalformedInterval);
                    }
                    if let RightBound::Finite(r) = &iv.right
                        && !exact_rat_is_wf(r)
                    {
                        return Err(CompileError::MalformedInterval);
                    }
                    ops.push(Op::ExitHorizon(iv));
                    ops.push(Op::ExitMax);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitMax => {
                let hq = vals.pop().unwrap();
                let hp = vals.pop().unwrap();
                vals.push(max_rat_opt(hp, hq));
            }
            Op::ExitHorizon(iv) => {
                let child = vals.pop().unwrap();
                vals.push(checked_interval_horizon(iv, child));
            }
        }
    }
    Ok(vals.pop().unwrap())
}

fn int_past_horizon_checked(f: &IntFormula) -> Result<Option<ExactRat>, LiaCompileError> {
    enum Op<'a> {
        Enter(&'a IntFormula),
        ExitMax,
        ExitHorizon(&'a Interval),
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<Option<ExactRat>> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                    vals.push(Some(ExactRat::zero()));
                }
                IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                    ops.push(Op::Enter(p));
                }
                IntFormula::Next(iv, p) | IntFormula::Eventually(iv, p) => {
                    if !iv.is_well_formed() {
                        return Err(LiaCompileError::MalformedInterval);
                    }
                    ops.push(Op::Enter(p));
                }
                IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                    ops.push(Op::ExitMax);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Until(iv, p, q) => {
                    if !iv.is_well_formed() {
                        return Err(LiaCompileError::MalformedInterval);
                    }
                    ops.push(Op::ExitMax);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Prev(iv, p) | IntFormula::Once(iv, p) => {
                    if !iv.is_well_formed() {
                        return Err(LiaCompileError::MalformedInterval);
                    }
                    if let RightBound::Finite(r) = &iv.right
                        && !exact_rat_is_wf(r)
                    {
                        return Err(LiaCompileError::MalformedInterval);
                    }
                    ops.push(Op::ExitHorizon(iv));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Since(iv, p, q) => {
                    if !iv.is_well_formed() {
                        return Err(LiaCompileError::MalformedInterval);
                    }
                    if let RightBound::Finite(r) = &iv.right
                        && !exact_rat_is_wf(r)
                    {
                        return Err(LiaCompileError::MalformedInterval);
                    }
                    ops.push(Op::ExitHorizon(iv));
                    ops.push(Op::ExitMax);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitMax => {
                let hq = vals.pop().unwrap();
                let hp = vals.pop().unwrap();
                vals.push(max_rat_opt(hp, hq));
            }
            Op::ExitHorizon(iv) => {
                let child = vals.pop().unwrap();
                vals.push(checked_interval_horizon(iv, child));
            }
        }
    }
    Ok(vals.pop().unwrap())
}

fn compute_lra_horizons(
    f: &CoreFormula,
) -> Result<(bool, Option<ExactRat>, ExactRat, Option<CTRAPlan>), CompileError> {
    if !f.all_intervals_well_formed() || !core_rats_wf(f) {
        return Err(CompileError::MalformedInterval);
    }
    if !f.event_guarded_adom() || core_has_free_vars(f) {
        return Err(CompileError::UnguardedAdom);
    }
    let has_future = core_has_future(f);
    match compile_lra(f) {
        Ok(plan) => {
            let delayed =
                has_future || !plan.future().is_zero() || query_has_future_ops(plan.body());
            let past = Some(plan.past().clone());
            let future = plan.future().clone();
            Ok((delayed, past, future, Some(plan)))
        }
        Err(CompileError::UnboundedHorizon) => {
            let past = core_past_horizon_checked(f)?;
            Ok((has_future, past, ExactRat::zero(), None))
        }
        Err(e) => Err(e),
    }
}

fn compute_lia_horizons(
    f: &IntFormula,
) -> Result<(bool, Option<ExactRat>, ExactRat, Option<LiaCTRAPlan>), LiaCompileError> {
    if !f.all_intervals_well_formed() {
        return Err(LiaCompileError::MalformedInterval);
    }
    if !f.all_moduli_valid() {
        return Err(LiaCompileError::InvalidModulus);
    }
    if !f.event_guarded_adom() || int_has_free_vars(f) {
        return Err(LiaCompileError::UnguardedAdom);
    }
    let has_future = int_has_future(f);
    match compile_lia(f) {
        Ok(plan) => {
            let delayed =
                has_future || !plan.future().is_zero() || lia_query_has_future_ops(plan.body());
            let past = Some(plan.past().clone());
            let future = plan.future().clone();
            Ok((delayed, past, future, Some(plan)))
        }
        Err(LiaCompileError::UnboundedHorizon) => {
            let past = int_past_horizon_checked(f)?;
            Ok((has_future, past, ExactRat::zero(), None))
        }
        Err(e) => Err(e),
    }
}

/// Runtime state machine for compiled online LRA monitoring.
/// Note: `OneSided*`, `TwoSidedShared`, and `LraHelly` transition destructively into `Fallback(fb)`
/// on dynamic fallback so the abandoned fast-path deque/spec is immediately dropped (`Drop`).
#[derive(Debug, Clone)]
enum CompiledOnlineLraMode {
    PropSince(PropLraNode),
    LraHelly {
        spec: LraHellyMonitorSpec,
        deque: HellyDeque,
        fallback: Option<LraFallbackWindow>,
    },
    OneSidedLower {
        template: SharedSinceTemplate,
        deque: OneSidedSharedSinceDeque,
        fallback: Option<LraFallbackWindow>,
    },
    OneSidedUpper {
        template: SharedSinceTemplate,
        deque: OneSidedUpperSharedSinceDeque,
        fallback: Option<LraFallbackWindow>,
    },
    TwoSidedShared {
        template: SharedSinceTemplate,
        deque: TwoSidedSharedSince,
        fallback: Option<LraFallbackWindow>,
    },
    Fallback(LraFallbackWindow),
}

#[derive(Debug, Clone)]
pub struct CompiledOnlineLraMonitor {
    pub initial_route: OnlineLraRoute,
    last_ts: Option<ExactRat>,
    next_global_idx: usize,
    has_future: bool,
    past_horizon: Option<ExactRat>,
    future_horizon: ExactRat,
    mode: CompiledOnlineLraMode,
}

impl CompiledOnlineLraMonitor {
    pub fn initial_route(&self) -> OnlineLraRoute {
        self.initial_route
    }

    pub fn future_horizon(&self) -> ExactRat {
        self.future_horizon.clone()
    }

    /// Past horizon bound if finite (`Some(h)`), or `None` when unbounded (`+∞`).
    pub fn past_horizon(&self) -> Option<ExactRat> {
        self.past_horizon.clone()
    }

    pub fn requires_delayed(&self) -> bool {
        self.has_future || !self.future_horizon.is_zero()
    }

    pub fn in_fallback(&self) -> bool {
        matches!(self.mode, CompiledOnlineLraMode::Fallback(_))
    }

    pub fn active_len(&self) -> usize {
        match &self.mode {
            CompiledOnlineLraMode::PropSince(root) => root.active_len(),
            CompiledOnlineLraMode::LraHelly { deque, .. } => {
                let (a, b, c, d, e) = deque.queue_lens();
                a.max(b).max(c).max(d).max(e)
            }
            CompiledOnlineLraMode::OneSidedLower { deque, .. } => deque.active_len(),
            CompiledOnlineLraMode::OneSidedUpper { deque, .. } => deque.active_len(),
            CompiledOnlineLraMode::TwoSidedShared { deque, .. } => deque.active_len(),
            CompiledOnlineLraMode::Fallback(fb) => fb.active_len(),
        }
    }

    pub fn allocated_capacity(&self) -> usize {
        match &self.mode {
            CompiledOnlineLraMode::PropSince(root) => root.allocated_capacity(),
            CompiledOnlineLraMode::LraHelly { deque, fallback, .. } => {
                deque.allocated_capacity()
                    + fallback.as_ref().map_or(0, |fb| fb.allocated_capacity())
            }
            CompiledOnlineLraMode::OneSidedLower { deque, fallback, .. } => {
                deque.allocated_capacity() + fallback.as_ref().map_or(0, |fb| fb.allocated_capacity())
            }
            CompiledOnlineLraMode::OneSidedUpper { deque, fallback, .. } => {
                deque.allocated_capacity() + fallback.as_ref().map_or(0, |fb| fb.allocated_capacity())
            }
            CompiledOnlineLraMode::TwoSidedShared { deque, fallback, .. } => {
                deque.allocated_capacity() + fallback.as_ref().map_or(0, |fb| fb.allocated_capacity())
            }
            CompiledOnlineLraMode::Fallback(fb) => fb.allocated_capacity(),
        }
    }

    fn validate_step_prefix(
        &self,
        ts: &ExactRat,
        snap: &Snapshot,
    ) -> Result<(usize, usize), OnlineStepError> {
        validate_lra_event(ts, snap)?;
        if let Some(prev) = &self.last_ts {
            if ts.lt_rat(prev) {
                return Err(OnlineStepError::TimestampRegression);
            }
        }
        let gidx = self.next_global_idx;
        let next_idx = gidx.checked_add(1).ok_or_else(|| {
            OnlineStepError::InvalidTraceState("global event index overflow".to_string())
        })?;
        Ok((gidx, next_idx))
    }

    fn step_past_only(&mut self, ts: ExactRat, snap: Snapshot) -> Result<(usize, bool), OnlineStepError> {
        let (gidx, next_idx) = self.validate_step_prefix(&ts, &snap)?;

        let ans = match &mut self.mode {
            CompiledOnlineLraMode::PropSince(root) => {
                let single = IndexedTrace::try_new(vec![ts.clone()], vec![snap], gidx).ok_or_else(
                    || {
                        OnlineStepError::InvalidTraceState(
                            "prop-since IndexedTrace construction failed".to_string(),
                        )
                    },
                )?;
                root.step(&ts, &single)?
            }
            CompiledOnlineLraMode::LraHelly {
                spec,
                deque,
                fallback,
            } => {
                if let Some(ev) = spec.eval_event(&snap, &[]) {
                    if let Some(fb) = fallback.as_mut() {
                        fb.push_event(ts.clone(), snap)?;
                    }
                    let contrib = HellyContribution {
                        ts: ts.clone(),
                        guard_ok: ev.guard_ok,
                        opt_lower: ev.lower.map(|(val, strict)| LowerBound::Finite { val, strict }),
                        opt_upper: ev.upper.map(|(val, strict)| UpperBound::Finite { val, strict }),
                        opt_excl: ev.excl,
                    };
                    let ans = deque.step_in_place(&contrib);
                    self.last_ts = Some(ts);
                    self.next_global_idx = next_idx;
                    return Ok((gidx, ans));
                }
                let ans = {
                    let fb = fallback.as_mut().ok_or_else(|| {
                        OnlineStepError::InvalidTraceState(
                            "LRA Helly event triggered fallback without bounded window".to_string(),
                        )
                    })?;
                    fb.step_past_only_atomic(ts.clone(), snap)?
                };
                if let Some(fb) = fallback.take() {
                    self.mode = CompiledOnlineLraMode::Fallback(fb);
                }
                ans
            }
            CompiledOnlineLraMode::Fallback(fb) => fb.step_past_only_atomic(ts.clone(), snap)?,
            CompiledOnlineLraMode::OneSidedLower {
                template,
                deque,
                fallback,
            } => {
                let maybe_convex = template.eval_convex_at_event(&snap, gidx, &[]);
                if let Some((lw, rw)) = maybe_convex {
                    let shared = witness_pair_to_shared_input(ts.clone(), lw, rw);
                    if let Ok(low) = OneSidedLowerInput::try_from(&shared) {
                        if let Some(fb) = fallback.as_mut() {
                            fb.push_event(ts.clone(), snap)?;
                        }
                        let ans = deque.step(&low);
                        self.last_ts = Some(ts);
                        self.next_global_idx = next_idx;
                        return Ok((gidx, ans));
                    }
                }
                let ans = {
                    let fb = fallback.as_mut().ok_or_else(|| {
                        OnlineStepError::InvalidTraceState(
                            "non-convex event encountered on unbounded one-sided monitor".to_string(),
                        )
                    })?;
                    fb.step_past_only_atomic(ts.clone(), snap)?
                };
                if let Some(fb) = fallback.take() {
                    self.mode = CompiledOnlineLraMode::Fallback(fb);
                }
                ans
            }
            CompiledOnlineLraMode::OneSidedUpper {
                template,
                deque,
                fallback,
            } => {
                let maybe_convex = template.eval_convex_at_event(&snap, gidx, &[]);
                if let Some((lw, rw)) = maybe_convex {
                    let shared = witness_pair_to_shared_input(ts.clone(), lw, rw);
                    if let Ok(up) = OneSidedUpperInput::try_from(&shared) {
                        if let Some(fb) = fallback.as_mut() {
                            fb.push_event(ts.clone(), snap)?;
                        }
                        let ans = deque.step(&up);
                        self.last_ts = Some(ts);
                        self.next_global_idx = next_idx;
                        return Ok((gidx, ans));
                    }
                }
                let ans = {
                    let fb = fallback.as_mut().ok_or_else(|| {
                        OnlineStepError::InvalidTraceState(
                            "non-convex event encountered on unbounded upper monitor".to_string(),
                        )
                    })?;
                    fb.step_past_only_atomic(ts.clone(), snap)?
                };
                if let Some(fb) = fallback.take() {
                    self.mode = CompiledOnlineLraMode::Fallback(fb);
                }
                ans
            }
            CompiledOnlineLraMode::TwoSidedShared {
                template,
                deque,
                fallback,
            } => {
                if let Some((lw, rw)) = template.eval_convex_at_event(&snap, gidx, &[]) {
                    if let Some(fb) = fallback.as_ref() {
                        fb.check_push_event(&ts, &snap)?;
                    }
                    let shared = witness_pair_to_shared_input(ts.clone(), lw, rw);
                    match deque.try_step_in_place(&shared) {
                        Ok(ans) => {
                            if let Some(fb) = fallback.as_mut() {
                                fb.push_event(ts.clone(), snap)?;
                            }
                            self.last_ts = Some(ts);
                            self.next_global_idx = next_idx;
                            return Ok((gidx, ans));
                        }
                        Err(e) => {
                            let ans = {
                                let fb = fallback.as_mut().ok_or_else(|| {
                                    OnlineStepError::InvalidTraceState(format!(
                                        "two-sided shared-since step error: {e:?}"
                                    ))
                                })?;
                                fb.step_past_only_atomic(ts.clone(), snap)?
                            };
                            if let Some(fb) = fallback.take() {
                                self.mode = CompiledOnlineLraMode::Fallback(fb);
                            }
                            self.last_ts = Some(ts);
                            self.next_global_idx = next_idx;
                            return Ok((gidx, ans));
                        }
                    }
                }
                let ans = {
                    let fb = fallback.as_mut().ok_or_else(|| {
                        OnlineStepError::InvalidTraceState(
                            "disconnected witness set encountered on unbounded shared monitor"
                                .to_string(),
                        )
                    })?;
                    fb.step_past_only_atomic(ts.clone(), snap)?
                };
                if let Some(fb) = fallback.take() {
                    self.mode = CompiledOnlineLraMode::Fallback(fb);
                }
                ans
            }
        };

        self.last_ts = Some(ts);
        self.next_global_idx = next_idx;
        Ok((gidx, ans))
    }

    pub fn step(&mut self, ts: ExactRat, snap: Snapshot) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        self.step_past_only(ts, snap).map(|(_, ans)| ans)
    }

    pub fn step_delayed(
        &mut self,
        ts: ExactRat,
        snap: Snapshot,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        if !self.requires_delayed() {
            let (gidx, ans) = self.step_past_only(ts, snap)?;
            return Ok(vec![(gidx, ans)]);
        }
        let (_, next_idx) = self.validate_step_prefix(&ts, &snap)?;
        match &mut self.mode {
            CompiledOnlineLraMode::Fallback(fb) => {
                let verdicts = fb.step_delayed(ts.clone(), snap)?;
                self.last_ts = Some(ts);
                self.next_global_idx = next_idx;
                Ok(verdicts)
            }
            _ => Err(OnlineStepError::InvalidTraceState(
                "future-horizon monitor routed outside fallback".to_string(),
            )),
        }
    }

    pub fn flush_delayed(&mut self) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        match &mut self.mode {
            CompiledOnlineLraMode::Fallback(fb) => fb.flush_delayed(),
            _ => Ok(Vec::new()),
        }
    }
}

/// Compile a `CoreFormula` into an online runtime monitor combining static classification,
/// `SingleAnchor`/`SinceQueue`/`HellyDeque`/`SharedSince` fast paths, and bounded-horizon `CTRAPlan` fallback.
pub fn compile_online_lra(f: &CoreFormula) -> Result<CompiledOnlineLraMonitor, CompileError> {
    let (has_future, past_horizon, future_horizon, cached_plan) = compute_lra_horizons(f)?;
    if has_future {
        let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
        return Ok(CompiledOnlineLraMonitor {
            initial_route: OnlineLraRoute::GeneralFallback,
            last_ts: None,
            next_global_idx: 0,
            has_future: true,
            past_horizon: Some(plan.past().clone()),
            future_horizon: plan.future().clone(),
            mode: CompiledOnlineLraMode::Fallback(LraFallbackWindow::with_future_flag(plan, true)),
        });
    }

    match classify_lra_online(f) {
        OnlineLraClass::PropSinceZeroIn => {
            let root = PropLraNode::compile(f)?;
            Ok(CompiledOnlineLraMonitor {
                initial_route: OnlineLraRoute::PropSinceZeroIn,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon,
                future_horizon,
                mode: CompiledOnlineLraMode::PropSince(root),
            })
        }
        OnlineLraClass::PropSinceGeneral => {
            let root = PropLraNode::compile(f)?;
            Ok(CompiledOnlineLraMonitor {
                initial_route: OnlineLraRoute::PropSinceGeneral,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon,
                future_horizon,
                mode: CompiledOnlineLraMode::PropSince(root),
            })
        }
        OnlineLraClass::LraHellyWindow => {
            if let Some(spec) = LraHellyMonitorSpec::extract(f) {
                let window = spec.window().clone();
                let fallback =
                    cached_plan.map(|plan| LraFallbackWindow::with_future_flag(plan, false));
                let deque = HellyDeque::new(window);
                return Ok(CompiledOnlineLraMonitor {
                    initial_route: OnlineLraRoute::LraHellyWindow,
                    last_ts: None,
                    next_global_idx: 0,
                    has_future: false,
                    past_horizon,
                    future_horizon,
                    mode: CompiledOnlineLraMode::LraHelly {
                        spec,
                        deque,
                        fallback,
                    },
                });
            }
            let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLraMonitor {
                initial_route: OnlineLraRoute::GeneralFallback,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon: Some(plan.past().clone()),
                future_horizon: plan.future().clone(),
                mode: CompiledOnlineLraMode::Fallback(LraFallbackWindow::new(plan)),
            })
        }
        OnlineLraClass::OneSidedSharedSince => {
            if let Some(tpl) = extract_shared_since_template(f) {
                let (ll, lu) = template_side_has_bounds(tpl.lhs());
                let (rl, ru) = template_side_has_bounds(tpl.rhs());
                let has_lower = ll || rl;
                let has_upper = lu || ru;
                if !has_upper {
                    if let Some(deque) =
                        OneSidedSharedSinceDeque::try_new(tpl.interval().clone(), None)
                    {
                        let fallback =
                            cached_plan.map(|plan| LraFallbackWindow::with_future_flag(plan, false));
                        return Ok(CompiledOnlineLraMonitor {
                            initial_route: OnlineLraRoute::OneSidedLower,
                            last_ts: None,
                            next_global_idx: 0,
                            has_future: false,
                            past_horizon,
                            future_horizon,
                            mode: CompiledOnlineLraMode::OneSidedLower {
                                template: tpl,
                                deque,
                                fallback,
                            },
                        });
                    }
                } else if !has_lower {
                    if let Some(deque) =
                        OneSidedUpperSharedSinceDeque::try_new(tpl.interval().clone(), None)
                    {
                        let fallback =
                            cached_plan.map(|plan| LraFallbackWindow::with_future_flag(plan, false));
                        return Ok(CompiledOnlineLraMonitor {
                            initial_route: OnlineLraRoute::OneSidedUpper,
                            last_ts: None,
                            next_global_idx: 0,
                            has_future: false,
                            past_horizon,
                            future_horizon,
                            mode: CompiledOnlineLraMode::OneSidedUpper {
                                template: tpl,
                                deque,
                                fallback,
                            },
                        });
                    }
                }
                if let Some(deque) = TwoSidedSharedSince::try_new(tpl.interval().clone()) {
                    let fallback =
                        cached_plan.map(|plan| LraFallbackWindow::with_future_flag(plan, false));
                    return Ok(CompiledOnlineLraMonitor {
                        initial_route: OnlineLraRoute::TwoSidedShared,
                        last_ts: None,
                        next_global_idx: 0,
                        has_future: false,
                        past_horizon,
                        future_horizon,
                        mode: CompiledOnlineLraMode::TwoSidedShared {
                            template: tpl,
                            deque,
                            fallback,
                        },
                    });
                }
            }
            let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLraMonitor {
                initial_route: OnlineLraRoute::GeneralFallback,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon: Some(plan.past().clone()),
                future_horizon: plan.future().clone(),
                mode: CompiledOnlineLraMode::Fallback(LraFallbackWindow::new(plan)),
            })
        }
        OnlineLraClass::TwoSidedSharedSince => {
            if let Some(tpl) = extract_shared_since_template(f) {
                if let Some(deque) = TwoSidedSharedSince::try_new(tpl.interval().clone()) {
                    let fallback =
                        cached_plan.map(|plan| LraFallbackWindow::with_future_flag(plan, false));
                    return Ok(CompiledOnlineLraMonitor {
                        initial_route: OnlineLraRoute::TwoSidedShared,
                        last_ts: None,
                        next_global_idx: 0,
                        has_future: false,
                        past_horizon,
                        future_horizon,
                        mode: CompiledOnlineLraMode::TwoSidedShared {
                            template: tpl,
                            deque,
                            fallback,
                        },
                    });
                }
            }
            let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLraMonitor {
                initial_route: OnlineLraRoute::GeneralFallback,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon: Some(plan.past().clone()),
                future_horizon: plan.future().clone(),
                mode: CompiledOnlineLraMode::Fallback(LraFallbackWindow::new(plan)),
            })
        }
        OnlineLraClass::GeneralFallback => {
            let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
            let fallback = LraFallbackWindow::new(plan);
            if let Some(tpl) = extract_shared_since_template(f) {
                if let Some(deque) = TwoSidedSharedSince::try_new(tpl.interval().clone()) {
                    return Ok(CompiledOnlineLraMonitor {
                        initial_route: OnlineLraRoute::DynamicSharedSince,
                        last_ts: None,
                        next_global_idx: 0,
                        has_future: false,
                        past_horizon,
                        future_horizon,
                        mode: CompiledOnlineLraMode::TwoSidedShared {
                            template: tpl,
                            deque,
                            fallback: Some(fallback),
                        },
                    });
                }
            }
            Ok(CompiledOnlineLraMonitor {
                initial_route: OnlineLraRoute::GeneralFallback,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon,
                future_horizon,
                mode: CompiledOnlineLraMode::Fallback(fallback),
            })
        }
    }
}

/// Runtime state machine for compiled online LIA monitoring.
#[derive(Debug, Clone)]
enum CompiledOnlineLiaMode {
    PropSince(PropLiaNode),
    LiaHelly {
        spec: LiaHellyMonitorSpec,
        deque: LiaHellyDeque,
        fallback: Option<LiaFallbackWindow>,
    },
    Fallback(LiaFallbackWindow),
}

#[derive(Debug, Clone)]
pub struct CompiledOnlineLiaMonitor {
    pub initial_route: OnlineLiaRoute,
    last_ts: Option<ExactRat>,
    next_global_idx: usize,
    has_future: bool,
    past_horizon: Option<ExactRat>,
    future_horizon: ExactRat,
    mode: CompiledOnlineLiaMode,
}

impl CompiledOnlineLiaMonitor {
    pub fn initial_route(&self) -> OnlineLiaRoute {
        self.initial_route
    }

    pub fn future_horizon(&self) -> ExactRat {
        self.future_horizon.clone()
    }

    /// Past horizon bound if finite (`Some(h)`), or `None` when unbounded (`+∞`).
    pub fn past_horizon(&self) -> Option<ExactRat> {
        self.past_horizon.clone()
    }

    pub fn requires_delayed(&self) -> bool {
        self.has_future || !self.future_horizon.is_zero()
    }

    pub fn in_fallback(&self) -> bool {
        matches!(self.mode, CompiledOnlineLiaMode::Fallback(_))
    }

    pub fn active_len(&self) -> usize {
        match &self.mode {
            CompiledOnlineLiaMode::PropSince(root) => root.active_len(),
            CompiledOnlineLiaMode::LiaHelly { deque, .. } => deque.active_len(),
            CompiledOnlineLiaMode::Fallback(fb) => fb.active_len(),
        }
    }

    pub fn allocated_capacity(&self) -> usize {
        match &self.mode {
            CompiledOnlineLiaMode::PropSince(root) => root.allocated_capacity(),
            CompiledOnlineLiaMode::LiaHelly { deque, fallback, .. } => {
                deque.allocated_capacity()
                    + fallback.as_ref().map_or(0, |fb| fb.allocated_capacity())
            }
            CompiledOnlineLiaMode::Fallback(fb) => fb.allocated_capacity(),
        }
    }

    fn validate_step_prefix(&self, ts: &ExactRat) -> Result<(usize, usize), OnlineStepError> {
        validate_lia_event(ts)?;
        if let Some(prev) = &self.last_ts {
            if ts.lt_rat(prev) {
                return Err(OnlineStepError::TimestampRegression);
            }
        }
        let gidx = self.next_global_idx;
        let next_idx = gidx.checked_add(1).ok_or_else(|| {
            OnlineStepError::InvalidTraceState("global event index overflow".to_string())
        })?;
        Ok((gidx, next_idx))
    }

    fn step_past_only(
        &mut self,
        ts: ExactRat,
        snap: IntSnapshot,
    ) -> Result<(usize, bool), OnlineStepError> {
        let (gidx, next_idx) = self.validate_step_prefix(&ts)?;
        let ans = match &mut self.mode {
            CompiledOnlineLiaMode::PropSince(root) => {
                let single = IntIndexedTrace::try_new(vec![ts.clone()], vec![snap], gidx)
                    .ok_or_else(|| {
                        OnlineStepError::InvalidTraceState(
                            "prop-since LIA IntIndexedTrace construction failed".to_string(),
                        )
                    })?;
                root.step(&ts, &single)?
            }
            CompiledOnlineLiaMode::LiaHelly {
                spec,
                deque,
                fallback,
            } => {
                if let Some(ev) = spec.eval_event(&snap, &[]) {
                    let (opt_lower, lo_strict) = match ev.lower {
                        Some((v, s)) => (Some(v), s),
                        None => (None, false),
                    };
                    let (opt_upper, hi_strict) = match ev.upper {
                        Some((v, s)) => (Some(v), s),
                        None => (None, false),
                    };
                    if !lo_strict && !hi_strict {
                        if let Some(fb) = fallback.as_mut() {
                            fb.push_event(ts.clone(), snap)?;
                        }
                        let contrib = LiaHellyContribution {
                            ts: ts.clone(),
                            guard_ok: ev.guard_ok,
                            opt_lower,
                            opt_upper,
                            opt_congr: None,
                            opt_excl: ev.excl,
                        };
                        let extra_congr = ev.congr.map(|(m, r)| CrtState::from_mod(&m, &r));
                        let ans = deque.step_with_crt(&contrib, extra_congr);
                        self.last_ts = Some(ts);
                        self.next_global_idx = next_idx;
                        return Ok((gidx, ans));
                    }
                }
                let ans = {
                    let fb = fallback.as_mut().ok_or_else(|| {
                        OnlineStepError::InvalidTraceState(
                            "LIA Helly event triggered fallback without bounded window".to_string(),
                        )
                    })?;
                    fb.step_past_only_atomic(ts.clone(), snap)?
                };
                if let Some(fb) = fallback.take() {
                    self.mode = CompiledOnlineLiaMode::Fallback(fb);
                }
                ans
            }
            CompiledOnlineLiaMode::Fallback(fb) => fb.step_past_only_atomic(ts.clone(), snap)?,
        };
        self.last_ts = Some(ts);
        self.next_global_idx = next_idx;
        Ok((gidx, ans))
    }

    pub fn step(&mut self, ts: ExactRat, snap: IntSnapshot) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        self.step_past_only(ts, snap).map(|(_, ans)| ans)
    }

    pub fn step_delayed(
        &mut self,
        ts: ExactRat,
        snap: IntSnapshot,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        if !self.requires_delayed() {
            let (gidx, ans) = self.step_past_only(ts, snap)?;
            return Ok(vec![(gidx, ans)]);
        }
        let (_, next_idx) = self.validate_step_prefix(&ts)?;
        match &mut self.mode {
            CompiledOnlineLiaMode::Fallback(fb) => {
                let verdicts = fb.step_delayed(ts.clone(), snap)?;
                self.last_ts = Some(ts);
                self.next_global_idx = next_idx;
                Ok(verdicts)
            }
            _ => Err(OnlineStepError::InvalidTraceState(
                "future-horizon LIA monitor routed outside fallback".to_string(),
            )),
        }
    }

    pub fn flush_delayed(&mut self) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        match &mut self.mode {
            CompiledOnlineLiaMode::Fallback(fb) => fb.flush_delayed(),
            _ => Ok(Vec::new()),
        }
    }
}

/// Compile an `IntFormula` into an online runtime monitor routing propositional (`SingleAnchor`/`SinceQueue`),
/// LIA Helly (`LiaHellyDeque`), and negated-congruence / future-horizon (`LiaFallbackWindow`).
pub fn compile_online_lia(f: &IntFormula) -> Result<CompiledOnlineLiaMonitor, LiaCompileError> {
    let (has_future, past_horizon, future_horizon, cached_plan) = compute_lia_horizons(f)?;
    if has_future {
        let plan = cached_plan.ok_or(LiaCompileError::UnboundedHorizon)?;
        return Ok(CompiledOnlineLiaMonitor {
            initial_route: OnlineLiaRoute::GeneralFallback,
            last_ts: None,
            next_global_idx: 0,
            has_future: true,
            past_horizon: Some(plan.past().clone()),
            future_horizon: plan.future().clone(),
            mode: CompiledOnlineLiaMode::Fallback(LiaFallbackWindow::with_future_flag(plan, true)),
        });
    }

    match classify_lia_online(f) {
        OnlineLiaClass::PropSinceZeroIn => {
            let root = PropLiaNode::compile(f)?;
            Ok(CompiledOnlineLiaMonitor {
                initial_route: OnlineLiaRoute::PropSinceZeroIn,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon,
                future_horizon,
                mode: CompiledOnlineLiaMode::PropSince(root),
            })
        }
        OnlineLiaClass::PropSinceGeneral => {
            let root = PropLiaNode::compile(f)?;
            Ok(CompiledOnlineLiaMonitor {
                initial_route: OnlineLiaRoute::PropSinceGeneral,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon,
                future_horizon,
                mode: CompiledOnlineLiaMode::PropSince(root),
            })
        }
        OnlineLiaClass::LiaHellyWindow => {
            if let Some(spec) = LiaHellyMonitorSpec::extract(f) {
                let window = spec.window().clone();
                let static_crt = match spec.static_congr() {
                    Some((m, r)) => CrtState::from_mod(&m, &r),
                    None => CrtState::Any,
                };
                let deque = LiaHellyDeque::try_new(window, static_crt)
                    .ok_or(LiaCompileError::MalformedInterval)?;
                let (past_out, future_out, fallback) = match cached_plan {
                    Some(plan) => {
                        let past = plan.past().clone();
                        let future = plan.future().clone();
                        (Some(past), future, Some(LiaFallbackWindow::new(plan)))
                    }
                    None => (past_horizon, future_horizon, None),
                };
                return Ok(CompiledOnlineLiaMonitor {
                    initial_route: OnlineLiaRoute::LiaHellyWindow,
                    last_ts: None,
                    next_global_idx: 0,
                    has_future: false,
                    past_horizon: past_out,
                    future_horizon: future_out,
                    mode: CompiledOnlineLiaMode::LiaHelly {
                        spec,
                        deque,
                        fallback,
                    },
                });
            }
            let plan = cached_plan.ok_or(LiaCompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLiaMonitor {
                initial_route: OnlineLiaRoute::GeneralFallback,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon: Some(plan.past().clone()),
                future_horizon: plan.future().clone(),
                mode: CompiledOnlineLiaMode::Fallback(LiaFallbackWindow::new(plan)),
            })
        }
        OnlineLiaClass::GeneralFallback => {
            let plan = cached_plan.ok_or(LiaCompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLiaMonitor {
                initial_route: OnlineLiaRoute::GeneralFallback,
                last_ts: None,
                next_global_idx: 0,
                has_future: false,
                past_horizon: Some(plan.past().clone()),
                future_horizon: plan.future().clone(),
                mode: CompiledOnlineLiaMode::Fallback(LiaFallbackWindow::new(plan)),
            })
        }
    }
}
