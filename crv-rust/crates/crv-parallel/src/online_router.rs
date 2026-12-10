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
    validate_lia_event(ts)?;
    if !snapshot_is_wf(snap) {
        return Err(OnlineStepError::InvalidTraceState(
            "non-positive denominator in Snapshot rational".to_string(),
        ));
    }
    Ok(())
}

fn validate_lia_event(ts: &ExactRat) -> Result<(), OnlineStepError> {
    if !exact_rat_is_wf(ts) {
        return Err(OnlineStepError::InvalidTraceState(
            "non-positive denominator in ExactRat timestamp".to_string(),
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

enum WalkStep<'a, N> {
    Done(bool),
    One(&'a N),
    Two(&'a N, &'a N),
}

fn any_node<N>(root: &N, mut step: impl FnMut(&N) -> WalkStep<'_, N>) -> bool {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match step(node) {
            WalkStep::Done(true) => return true,
            WalkStep::Done(false) => {}
            WalkStep::One(p) => stack.push(p),
            WalkStep::Two(p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    false
}

enum DepthStep<'a, N> {
    Done(bool),
    Same1(&'a N),
    Same2(&'a N, &'a N),
    Binder(&'a N),
}

fn any_node_with_depth<N>(
    root: &N,
    mut step: impl FnMut(&N, usize) -> DepthStep<'_, N>,
) -> bool {
    let mut stack = vec![(root, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        match step(node, depth) {
            DepthStep::Done(true) => return true,
            DepthStep::Done(false) => {}
            DepthStep::Same1(p) => stack.push((p, depth)),
            DepthStep::Same2(p, q) => {
                stack.push((q, depth));
                stack.push((p, depth));
            }
            DepthStep::Binder(p) => {
                let Some(next_depth) = depth.checked_add(1) else {
                    return true;
                };
                stack.push((p, next_depth));
            }
        }
    }
    false
}

fn query_plan_has_future_ops(q: &QueryPlan) -> bool {
    any_node(q, |node| match node {
        QueryPlan::Atom(_) | QueryPlan::Rel { .. } | QueryPlan::Tp(_) => WalkStep::Done(false),
        QueryPlan::Neg(p)
        | QueryPlan::Adom(p)
        | QueryPlan::Project(p)
        | QueryPlan::Prev(_, p)
        | QueryPlan::Once(_, p) => WalkStep::One(p),
        QueryPlan::Conj(p, q) | QueryPlan::Disj(p, q) | QueryPlan::Since(_, p, q) => {
            WalkStep::Two(p, q)
        }
        QueryPlan::Next(_, _) | QueryPlan::Eventually(_, _) | QueryPlan::Until(_, _, _) => {
            WalkStep::Done(true)
        }
    })
}

fn query_has_future_ops(q: &ExecutableQuery) -> bool {
    any_node(q, |node| match node {
        ExecutableQuery::Affine(plan) => WalkStep::Done(query_plan_has_future_ops(plan)),
        ExecutableQuery::Parametric(_) => WalkStep::Done(false),
        ExecutableQuery::Neg(p)
        | ExecutableQuery::Adom(p)
        | ExecutableQuery::Prev(_, p)
        | ExecutableQuery::Once(_, p) => WalkStep::One(p),
        ExecutableQuery::Conj(p, q)
        | ExecutableQuery::Disj(p, q)
        | ExecutableQuery::Since(_, p, q) => WalkStep::Two(p, q),
        ExecutableQuery::Next(_, _)
        | ExecutableQuery::Eventually(_, _)
        | ExecutableQuery::Until(_, _, _) => WalkStep::Done(true),
    })
}

fn lia_query_plan_has_future_ops(q: &LiaQueryPlan) -> bool {
    any_node(q, |node| match node {
        LiaQueryPlan::Atom(_) | LiaQueryPlan::Rel { .. } | LiaQueryPlan::Tp(_) => {
            WalkStep::Done(false)
        }
        LiaQueryPlan::Neg(p)
        | LiaQueryPlan::Adom(p)
        | LiaQueryPlan::Project(p)
        | LiaQueryPlan::Prev(_, p)
        | LiaQueryPlan::Once(_, p) => WalkStep::One(p),
        LiaQueryPlan::Conj(p, q) | LiaQueryPlan::Disj(p, q) | LiaQueryPlan::Since(_, p, q) => {
            WalkStep::Two(p, q)
        }
        LiaQueryPlan::Next(_, _)
        | LiaQueryPlan::Eventually(_, _)
        | LiaQueryPlan::Until(_, _, _) => WalkStep::Done(true),
    })
}

fn lia_query_has_future_ops(q: &LiaExecutableQuery) -> bool {
    any_node(q, |node| match node {
        LiaExecutableQuery::Affine(plan) => WalkStep::Done(lia_query_plan_has_future_ops(plan)),
        LiaExecutableQuery::Parametric(_) => WalkStep::Done(false),
        LiaExecutableQuery::Neg(p)
        | LiaExecutableQuery::Adom(p)
        | LiaExecutableQuery::Prev(_, p)
        | LiaExecutableQuery::Once(_, p) => WalkStep::One(p),
        LiaExecutableQuery::Conj(p, q)
        | LiaExecutableQuery::Disj(p, q)
        | LiaExecutableQuery::Since(_, p, q) => WalkStep::Two(p, q),
        LiaExecutableQuery::Next(_, _)
        | LiaExecutableQuery::Eventually(_, _)
        | LiaExecutableQuery::Until(_, _, _) => WalkStep::Done(true),
    })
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
    any_node(f, |node| match node {
        CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => WalkStep::Done(false),
        CoreFormula::Neg(p)
        | CoreFormula::ExAdom(p)
        | CoreFormula::ExR(p)
        | CoreFormula::Prev(_, p)
        | CoreFormula::Once(_, p) => WalkStep::One(p),
        CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) | CoreFormula::Since(_, p, q) => {
            WalkStep::Two(p, q)
        }
        CoreFormula::Next(_, _) | CoreFormula::Eventually(_, _) | CoreFormula::Until(_, _, _) => {
            WalkStep::Done(true)
        }
    })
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
    any_node(f, |node| match node {
        IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => WalkStep::Done(false),
        IntFormula::Neg(p)
        | IntFormula::ExAdom(p)
        | IntFormula::ExZ(p)
        | IntFormula::Prev(_, p)
        | IntFormula::Once(_, p) => WalkStep::One(p),
        IntFormula::Conj(p, q) | IntFormula::Disj(p, q) | IntFormula::Since(_, p, q) => {
            WalkStep::Two(p, q)
        }
        IntFormula::Next(_, _) | IntFormula::Eventually(_, _) | IntFormula::Until(_, _, _) => {
            WalkStep::Done(true)
        }
    })
}

enum PropFormulaKind<'a, F> {
    Leaf,
    Neg(&'a F),
    Conj(&'a F, &'a F),
    Disj(&'a F, &'a F),
    Prev(&'a Interval, &'a F),
    Once(&'a Interval, &'a F),
    Since(&'a Interval, &'a F, &'a F),
    Unsupported,
}

trait OnlineBackend {
    type Formula;
    type Plan: Clone + core::fmt::Debug;
    type Snap: Clone + core::fmt::Debug;
    type Trace;
    type CompileErr;

    fn validate_event(ts: &ExactRat, snap: &Self::Snap) -> Result<(), OnlineStepError>;
    fn plan_past(plan: &Self::Plan) -> &ExactRat;
    fn plan_future(plan: &Self::Plan) -> &ExactRat;
    fn plan_has_future_ops(plan: &Self::Plan) -> bool;
    fn build_trace(
        ts: Vec<ExactRat>,
        snaps: Vec<Self::Snap>,
        base_idx: usize,
    ) -> Result<Self::Trace, OnlineStepError>;
    fn eval_plan(
        plan: &Self::Plan,
        trace: &Self::Trace,
        anchor: usize,
    ) -> Result<bool, OnlineStepError>;
    fn empty_window_msg() -> &'static str;

    fn formula_has_future(f: &Self::Formula) -> bool;
    fn formula_has_free_vars(f: &Self::Formula) -> bool;
    fn collect_temporal_nodes(f: &Self::Formula) -> HashSet<usize>;
    fn classify_prop_node(f: &Self::Formula) -> PropFormulaKind<'_, Self::Formula>;
    fn compile_leaf(f: &Self::Formula) -> Result<Self::Plan, Self::CompileErr>;
    fn unguarded_err() -> Self::CompileErr;
    fn malformed_err() -> Self::CompileErr;
}

#[derive(Debug, Clone, Copy)]
struct LraBackend;

#[derive(Debug, Clone, Copy)]
struct LiaBackend;

impl OnlineBackend for LraBackend {
    type Formula = CoreFormula;
    type Plan = CTRAPlan;
    type Snap = Snapshot;
    type Trace = IndexedTrace;
    type CompileErr = CompileError;

    fn validate_event(ts: &ExactRat, snap: &Snapshot) -> Result<(), OnlineStepError> {
        validate_lra_event(ts, snap)
    }

    fn plan_past(plan: &CTRAPlan) -> &ExactRat {
        plan.past()
    }

    fn plan_future(plan: &CTRAPlan) -> &ExactRat {
        plan.future()
    }

    fn plan_has_future_ops(plan: &CTRAPlan) -> bool {
        query_has_future_ops(plan.body())
    }

    fn build_trace(
        ts: Vec<ExactRat>,
        snaps: Vec<Snapshot>,
        base_idx: usize,
    ) -> Result<IndexedTrace, OnlineStepError> {
        IndexedTrace::try_new(ts, snaps, base_idx).ok_or_else(|| {
            OnlineStepError::InvalidTraceState("fallback IndexedTrace invalid".to_string())
        })
    }

    fn eval_plan(
        plan: &CTRAPlan,
        trace: &IndexedTrace,
        anchor: usize,
    ) -> Result<bool, OnlineStepError> {
        eval_plan_checked(plan, trace, anchor)
    }

    fn empty_window_msg() -> &'static str {
        "cannot evaluate empty LraFallbackWindow"
    }

    fn formula_has_future(f: &CoreFormula) -> bool {
        core_has_future(f)
    }

    fn formula_has_free_vars(f: &CoreFormula) -> bool {
        core_has_free_vars(f)
    }

    fn collect_temporal_nodes(f: &CoreFormula) -> HashSet<usize> {
        collect_core_temporal_nodes(f)
    }

    fn classify_prop_node(f: &CoreFormula) -> PropFormulaKind<'_, CoreFormula> {
        match f {
            CoreFormula::Neg(p) => PropFormulaKind::Neg(p),
            CoreFormula::Conj(p, q) => PropFormulaKind::Conj(p, q),
            CoreFormula::Disj(p, q) => PropFormulaKind::Disj(p, q),
            CoreFormula::Prev(iv, p) => PropFormulaKind::Prev(iv, p),
            CoreFormula::Once(iv, p) => PropFormulaKind::Once(iv, p),
            CoreFormula::Since(iv, p, q) => PropFormulaKind::Since(iv, p, q),
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {
                PropFormulaKind::Leaf
            }
            _ => PropFormulaKind::Unsupported,
        }
    }

    fn compile_leaf(f: &CoreFormula) -> Result<CTRAPlan, CompileError> {
        compile_lra(f)
    }

    fn unguarded_err() -> CompileError {
        CompileError::UnguardedAdom
    }

    fn malformed_err() -> CompileError {
        CompileError::MalformedInterval
    }
}

impl OnlineBackend for LiaBackend {
    type Formula = IntFormula;
    type Plan = LiaCTRAPlan;
    type Snap = IntSnapshot;
    type Trace = IntIndexedTrace;
    type CompileErr = LiaCompileError;

    fn validate_event(ts: &ExactRat, _snap: &IntSnapshot) -> Result<(), OnlineStepError> {
        validate_lia_event(ts)
    }

    fn plan_past(plan: &LiaCTRAPlan) -> &ExactRat {
        plan.past()
    }

    fn plan_future(plan: &LiaCTRAPlan) -> &ExactRat {
        plan.future()
    }

    fn plan_has_future_ops(plan: &LiaCTRAPlan) -> bool {
        lia_query_has_future_ops(plan.body())
    }

    fn build_trace(
        ts: Vec<ExactRat>,
        snaps: Vec<IntSnapshot>,
        base_idx: usize,
    ) -> Result<IntIndexedTrace, OnlineStepError> {
        IntIndexedTrace::try_new(ts, snaps, base_idx).ok_or_else(|| {
            OnlineStepError::InvalidTraceState("fallback IntIndexedTrace invalid".to_string())
        })
    }

    fn eval_plan(
        plan: &LiaCTRAPlan,
        trace: &IntIndexedTrace,
        anchor: usize,
    ) -> Result<bool, OnlineStepError> {
        eval_lia_plan_checked(plan, trace, anchor)
    }

    fn empty_window_msg() -> &'static str {
        "cannot evaluate empty LiaFallbackWindow"
    }

    fn formula_has_future(f: &IntFormula) -> bool {
        int_has_future(f)
    }

    fn formula_has_free_vars(f: &IntFormula) -> bool {
        int_has_free_vars(f)
    }

    fn collect_temporal_nodes(f: &IntFormula) -> HashSet<usize> {
        collect_int_temporal_nodes(f)
    }

    fn classify_prop_node(f: &IntFormula) -> PropFormulaKind<'_, IntFormula> {
        match f {
            IntFormula::Neg(p) => PropFormulaKind::Neg(p),
            IntFormula::Conj(p, q) => PropFormulaKind::Conj(p, q),
            IntFormula::Disj(p, q) => PropFormulaKind::Disj(p, q),
            IntFormula::Prev(iv, p) => PropFormulaKind::Prev(iv, p),
            IntFormula::Once(iv, p) => PropFormulaKind::Once(iv, p),
            IntFormula::Since(iv, p, q) => PropFormulaKind::Since(iv, p, q),
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                PropFormulaKind::Leaf
            }
            _ => PropFormulaKind::Unsupported,
        }
    }

    fn compile_leaf(f: &IntFormula) -> Result<LiaCTRAPlan, LiaCompileError> {
        compile_lia(f)
    }

    fn unguarded_err() -> LiaCompileError {
        LiaCompileError::UnguardedAdom
    }

    fn malformed_err() -> LiaCompileError {
        LiaCompileError::MalformedInterval
    }
}

#[derive(Debug, Clone)]
struct FallbackWindowCore<B: OnlineBackend> {
    plan: B::Plan,
    has_future: bool,
    ts: VecDeque<ExactRat>,
    snaps: VecDeque<B::Snap>,
    pending_anchors: VecDeque<(usize, ExactRat)>,
    base_idx: usize,
}

impl<B: OnlineBackend> FallbackWindowCore<B> {
    fn new(plan: B::Plan) -> Self {
        let has_future = !B::plan_future(&plan).is_zero() || B::plan_has_future_ops(&plan);
        Self::with_future_flag(plan, has_future)
    }

    fn with_future_flag(plan: B::Plan, has_future: bool) -> Self {
        let cached_future =
            has_future || !B::plan_future(&plan).is_zero() || B::plan_has_future_ops(&plan);
        Self {
            plan,
            has_future: cached_future,
            ts: VecDeque::new(),
            snaps: VecDeque::new(),
            pending_anchors: VecDeque::new(),
            base_idx: 0,
        }
    }

    fn requires_delayed(&self) -> bool {
        self.has_future
    }

    fn future_horizon(&self) -> ExactRat {
        B::plan_future(&self.plan).clone()
    }

    fn past_horizon(&self) -> ExactRat {
        B::plan_past(&self.plan).clone()
    }

    fn shrink_deques(&mut self) {
        shrink_deque_hysteresis(&mut self.ts);
        shrink_deque_hysteresis(&mut self.snaps);
        shrink_deque_hysteresis(&mut self.pending_anchors);
    }

    fn evict_expired_before(&mut self, cutoff: &ExactRat, guard_end_global_idx: usize) {
        while self.base_idx < guard_end_global_idx
            && self.ts.front().is_some_and(|t| t.lt_rat(cutoff))
        {
            let _ = self.ts.pop_front();
            let _ = self.snaps.pop_front();
            self.base_idx += 1;
        }
        self.shrink_deques();
    }

    fn validate_push(&self, ts: &ExactRat, snap: &B::Snap) -> Result<usize, OnlineStepError> {
        B::validate_event(ts, snap)?;
        if let Some(last) = self.ts.back()
            && ts.lt_rat(last)
        {
            return Err(OnlineStepError::TimestampRegression);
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
        Ok(gidx)
    }

    fn build_trace_with_tail(
        &self,
        skip: usize,
        extra: Option<(&ExactRat, &B::Snap)>,
        base_idx: usize,
    ) -> Result<(B::Trace, usize), OnlineStepError> {
        let len = (self.ts.len() - skip) + usize::from(extra.is_some());
        let mut ts_vec = Vec::with_capacity(len);
        ts_vec.extend(self.ts.iter().skip(skip).cloned());
        let mut snaps_vec = Vec::with_capacity(len);
        snaps_vec.extend(self.snaps.iter().skip(skip).cloned());
        if let Some((ts, snap)) = extra {
            ts_vec.push(ts.clone());
            snaps_vec.push(snap.clone());
        }
        let trace = B::build_trace(ts_vec, snaps_vec, base_idx)?;
        Ok((trace, len))
    }

    fn eval_pending_range(
        &self,
        trace: &B::Trace,
        trace_len: usize,
        count: usize,
        ctx: &str,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        let mut verdicts = Vec::with_capacity(count);
        for &(anchor_idx, _) in self.pending_anchors.iter().take(count) {
            let local_idx = anchor_idx.checked_sub(self.base_idx).ok_or_else(|| {
                OnlineStepError::InvalidTraceState(format!(
                    "{ctx} anchor index evicted prematurely"
                ))
            })?;
            if local_idx >= trace_len {
                return Err(OnlineStepError::InvalidTraceState(format!(
                    "{ctx} anchor local index out of bounds"
                )));
            }
            verdicts.push((anchor_idx, B::eval_plan(&self.plan, trace, local_idx)?));
        }
        Ok(verdicts)
    }

    fn push_event(&mut self, ts: ExactRat, snap: B::Snap) -> Result<(), OnlineStepError> {
        self.validate_push(&ts, &snap)?;

        let cutoff = ts.sub(B::plan_past(&self.plan));
        self.ts.push_back(ts);
        self.snaps.push_back(snap);
        if !self.requires_delayed() && self.pending_anchors.is_empty() {
            let guard = self.base_idx + self.ts.len().saturating_sub(1);
            self.evict_expired_before(&cutoff, guard);
        } else if let Some(&(idx, ref oldest_ts)) = self.pending_anchors.front() {
            let pending_cutoff = oldest_ts.sub(B::plan_past(&self.plan));
            self.evict_expired_before(&pending_cutoff, idx);
        }
        Ok(())
    }

    fn current_global_idx(&self) -> Option<usize> {
        if self.ts.is_empty() {
            return None;
        }
        self.base_idx.checked_add(self.ts.len())?.checked_sub(1)
    }

    fn eval_current(&self) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        if self.ts.is_empty() {
            return Err(OnlineStepError::InvalidTraceState(
                B::empty_window_msg().to_string(),
            ));
        }
        let (trace, len) = self.build_trace_with_tail(0, None, self.base_idx)?;
        B::eval_plan(&self.plan, &trace, len - 1)
    }

    fn step_past_only_atomic(
        &mut self,
        ts: ExactRat,
        snap: B::Snap,
    ) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() || !self.pending_anchors.is_empty() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        self.validate_push(&ts, &snap)?;

        let cutoff = ts.sub(B::plan_past(&self.plan));
        let mut trial_drop = 0usize;
        let max_drop = self.ts.len();
        while trial_drop < max_drop && self.ts[trial_drop].lt_rat(&cutoff) {
            trial_drop += 1;
        }
        let trial_base_idx = self
            .base_idx
            .checked_add(trial_drop)
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback index overflow".to_string()))?;
        let (trace, len) = self.build_trace_with_tail(trial_drop, Some((&ts, &snap)), trial_base_idx)?;
        let ans = B::eval_plan(&self.plan, &trace, len - 1)?;

        for _ in 0..trial_drop {
            let _ = self.ts.pop_front();
            let _ = self.snaps.pop_front();
        }
        self.base_idx = trial_base_idx;
        self.ts.push_back(ts);
        self.snaps.push_back(snap);
        self.shrink_deques();
        Ok(ans)
    }

    fn step_delayed(
        &mut self,
        ts: ExactRat,
        snap: B::Snap,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        let gidx = self.validate_push(&ts, &snap)?;

        if !self.requires_delayed() && self.pending_anchors.is_empty() {
            let (trace, len) = self.build_trace_with_tail(0, Some((&ts, &snap)), self.base_idx)?;
            let verdict = B::eval_plan(&self.plan, &trace, len - 1)?;

            self.ts.push_back(ts.clone());
            self.snaps.push_back(snap);
            let cutoff = ts.sub(B::plan_past(&self.plan));
            let guard = self.base_idx + self.ts.len().saturating_sub(1);
            self.evict_expired_before(&cutoff, guard);
            return Ok(vec![(gidx, verdict)]);
        }

        let mut ready_count = 0usize;
        for &(_, ref anchor_ts) in &self.pending_anchors {
            if anchor_ts.add(B::plan_future(&self.plan)).lt_rat(&ts) {
                ready_count += 1;
            } else {
                break;
            }
        }

        let verdicts = if ready_count > 0 {
            let (trace, len) = self.build_trace_with_tail(0, Some((&ts, &snap)), self.base_idx)?;
            self.eval_pending_range(&trace, len, ready_count, "settled")?
        } else {
            Vec::new()
        };

        // All validation & evaluations succeeded: atomically commit state updates.
        self.ts.push_back(ts.clone());
        self.snaps.push_back(snap);
        self.pending_anchors.push_back((gidx, ts.clone()));
        for _ in 0..ready_count {
            let _ = self.pending_anchors.pop_front();
        }

        if let Some(&(oldest_idx, ref oldest_ts)) = self.pending_anchors.front() {
            let cutoff = oldest_ts.sub(B::plan_past(&self.plan));
            self.evict_expired_before(&cutoff, oldest_idx);
        } else {
            let cutoff = ts.sub(B::plan_past(&self.plan));
            let guard = self.base_idx + self.ts.len();
            self.evict_expired_before(&cutoff, guard);
        }
        Ok(verdicts)
    }

    fn flush_delayed(&mut self) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        let verdicts = if !self.pending_anchors.is_empty() {
            let (trace, len) = self.build_trace_with_tail(0, None, self.base_idx)?;
            let res =
                self.eval_pending_range(&trace, len, self.pending_anchors.len(), "flushed")?;
            self.pending_anchors.clear();
            res
        } else {
            Vec::new()
        };
        self.base_idx = self
            .base_idx
            .checked_add(self.ts.len())
            .ok_or_else(|| OnlineStepError::InvalidTraceState("fallback base_idx overflow".to_string()))?;
        self.ts.clear();
        self.snaps.clear();
        self.shrink_deques();
        Ok(verdicts)
    }

    fn active_len(&self) -> usize {
        self.ts.len().max(self.pending_anchors.len())
    }

    fn pending_len(&self) -> usize {
        self.pending_anchors.len()
    }

    fn allocated_capacity(&self) -> usize {
        self.ts.capacity() + self.snaps.capacity() + self.pending_anchors.capacity()
    }
}

macro_rules! define_fallback_window {
    ($name:ident, $backend:ty, $plan:ty, $snap:ty, $doc:literal) => {
        #[doc = $doc]
        #[derive(Debug, Clone)]
        pub struct $name(FallbackWindowCore<$backend>);

        impl $name {
            pub fn new(plan: $plan) -> Self {
                Self(FallbackWindowCore::new(plan))
            }

            pub fn with_future_flag(plan: $plan, has_future: bool) -> Self {
                Self(FallbackWindowCore::with_future_flag(plan, has_future))
            }

            pub fn requires_delayed(&self) -> bool {
                self.0.requires_delayed()
            }

            pub fn future_horizon(&self) -> ExactRat {
                self.0.future_horizon()
            }

            pub fn past_horizon(&self) -> ExactRat {
                self.0.past_horizon()
            }

            pub fn push_event(&mut self, ts: ExactRat, snap: $snap) -> Result<(), OnlineStepError> {
                self.0.push_event(ts, snap)
            }

            pub fn current_global_idx(&self) -> Option<usize> {
                self.0.current_global_idx()
            }

            pub fn eval_current(&self) -> Result<bool, OnlineStepError> {
                self.0.eval_current()
            }

            /// Atomically evaluates a past-only event via a read-only trial slice covering the active
            /// horizon window and commits `ts`/`snaps`/eviction/`base_idx` only after evaluation succeeds.
            pub fn step_past_only_atomic(
                &mut self,
                ts: ExactRat,
                snap: $snap,
            ) -> Result<bool, OnlineStepError> {
                self.0.step_past_only_atomic(ts, snap)
            }

            pub fn step_delayed(
                &mut self,
                ts: ExactRat,
                snap: $snap,
            ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
                self.0.step_delayed(ts, snap)
            }

            pub fn flush_delayed(&mut self) -> Result<Vec<(usize, bool)>, OnlineStepError> {
                self.0.flush_delayed()
            }

            pub fn active_len(&self) -> usize {
                self.0.active_len()
            }

            pub fn pending_len(&self) -> usize {
                self.0.pending_len()
            }

            pub fn allocated_capacity(&self) -> usize {
                self.0.allocated_capacity()
            }
        }
    };
}

define_fallback_window!(
    LraFallbackWindow,
    LraBackend,
    CTRAPlan,
    Snapshot,
    "Bounded sliding-window `CTRAPlan` fallback engine preserving global `base_idx`\nand ordered pending anchors for future-horizon delayed verdicts."
);

define_fallback_window!(
    LiaFallbackWindow,
    LiaBackend,
    LiaCTRAPlan,
    IntSnapshot,
    "Bounded sliding-window `LiaCTRAPlan` fallback engine preserving global `base_idx`\nand ordered pending anchors for future-horizon delayed verdicts."
);

/// Propositional past-only online monitor tree (`Finding #4`):
/// binds `0 in I` directly to `SingleAnchor` (worst-case `O(1)`) and
/// `0 not in I` to `SinceQueue` (amortized `O(1)`).
enum PropNode<B: OnlineBackend> {
    Drained,
    Leaf(B::Plan),
    Neg(Box<PropNode<B>>),
    Conj(Box<PropNode<B>>, Box<PropNode<B>>),
    Disj(Box<PropNode<B>>, Box<PropNode<B>>),
    Prev {
        interval: Interval,
        child: Box<PropNode<B>>,
        prev_ts: Option<ExactRat>,
        prev_val: bool,
    },
    SinceZeroIn {
        anchor: SingleAnchor,
        lhs: Option<Box<PropNode<B>>>,
        rhs: Box<PropNode<B>>,
    },
    SinceGeneral {
        queue: SinceQueue,
        lhs: Option<Box<PropNode<B>>>,
        rhs: Box<PropNode<B>>,
    },
}

impl<B: OnlineBackend> Drop for PropNode<B> {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf<B: OnlineBackend>(n: &PropNode<B>) -> bool {
            matches!(n, PropNode::Leaf(_) | PropNode::Drained)
        }
        #[inline]
        fn all_children_leaves<B: OnlineBackend>(n: &PropNode<B>) -> bool {
            match n {
                PropNode::Leaf(_) | PropNode::Drained => true,
                PropNode::Neg(p) | PropNode::Prev { child: p, .. } => is_leaf(p),
                PropNode::Conj(p, q) | PropNode::Disj(p, q) => is_leaf(p) && is_leaf(q),
                PropNode::SinceZeroIn { lhs, rhs, .. }
                | PropNode::SinceGeneral { lhs, rhs, .. } => {
                    lhs.as_ref().is_none_or(|l| is_leaf(l)) && is_leaf(rhs)
                }
            }
        }
        #[inline]
        fn drain<B: OnlineBackend>(n: &mut PropNode<B>, stack: &mut Vec<PropNode<B>>) {
            match n {
                PropNode::Leaf(_) | PropNode::Drained => {}
                PropNode::Neg(p) | PropNode::Prev { child: p, .. } => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), PropNode::Drained));
                    }
                }
                PropNode::Conj(p, q) | PropNode::Disj(p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), PropNode::Drained));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), PropNode::Drained));
                    }
                }
                PropNode::SinceZeroIn { lhs, rhs, .. }
                | PropNode::SinceGeneral { lhs, rhs, .. } => {
                    if !is_leaf(rhs) {
                        stack.push(std::mem::replace(rhs.as_mut(), PropNode::Drained));
                    }
                    if let Some(l) = lhs
                        && !is_leaf(l)
                    {
                        stack.push(std::mem::replace(l.as_mut(), PropNode::Drained));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<PropNode<B>> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl<B: OnlineBackend> Clone for PropNode<B> {
    fn clone(&self) -> Self {
        enum Op<'a, B: OnlineBackend> {
            Enter(&'a PropNode<B>),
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
        let mut vals: Vec<PropNode<B>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    PropNode::Drained => vals.push(PropNode::Drained),
                    PropNode::Leaf(plan) => vals.push(PropNode::Leaf(plan.clone())),
                    PropNode::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    PropNode::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    PropNode::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    PropNode::Prev {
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
                    PropNode::SinceZeroIn { anchor, lhs, rhs } => {
                        ops.push(Op::ExitSinceZeroIn {
                            anchor: anchor.clone(),
                            has_lhs: lhs.is_some(),
                        });
                        ops.push(Op::Enter(rhs));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l));
                        }
                    }
                    PropNode::SinceGeneral { queue, lhs, rhs } => {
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
                    vals.push(PropNode::Neg(p));
                }
                Op::ExitConj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropNode::Conj(p, q));
                }
                Op::ExitDisj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropNode::Disj(p, q));
                }
                Op::ExitPrev {
                    interval,
                    prev_ts,
                    prev_val,
                } => {
                    let child = Box::new(vals.pop().unwrap());
                    vals.push(PropNode::Prev {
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
                    vals.push(PropNode::SinceZeroIn { anchor, lhs, rhs });
                }
                Op::ExitSinceGeneral { queue, has_lhs } => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = if has_lhs {
                        Some(Box::new(vals.pop().unwrap()))
                    } else {
                        None
                    };
                    vals.push(PropNode::SinceGeneral { queue, lhs, rhs });
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl<B: OnlineBackend> core::fmt::Debug for PropNode<B> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a, B: OnlineBackend> {
            Node(&'a PropNode<B>),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Node(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Node(node) => match node {
                    PropNode::Drained => f.write_str("Drained")?,
                    PropNode::Leaf(plan) => write!(f, "Leaf({plan:?})")?,
                    PropNode::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Node(p));
                    }
                    PropNode::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Node(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Node(p));
                    }
                    PropNode::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Node(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Node(p));
                    }
                    PropNode::Prev {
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
                    PropNode::SinceZeroIn { anchor, lhs, rhs } => {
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
                    PropNode::SinceGeneral { queue, lhs, rhs } => {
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

impl<B: OnlineBackend> PropNode<B> {
    fn make_since(iv: Interval, lhs: Option<Box<Self>>, rhs: Box<Self>) -> Self {
        if let Some(anchor) = SingleAnchor::new(iv.clone()) {
            PropNode::SinceZeroIn { anchor, lhs, rhs }
        } else {
            PropNode::SinceGeneral {
                queue: SinceQueue::new(iv),
                lhs,
                rhs,
            }
        }
    }

    fn compile(f: &B::Formula) -> Result<Self, B::CompileErr> {
        if B::formula_has_future(f) || B::formula_has_free_vars(f) {
            return Err(B::unguarded_err());
        }
        let temporal_nodes = B::collect_temporal_nodes(f);
        enum Op<'a, F> {
            Enter(&'a F),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev(Interval),
            ExitOnce(Interval),
            ExitSince(Interval),
        }
        let mut ops = vec![Op::Enter(f)];
        let mut vals: Vec<PropNode<B>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => {
                    if !temporal_nodes.contains(&(std::ptr::from_ref(node) as usize)) {
                        vals.push(PropNode::Leaf(B::compile_leaf(node)?));
                        continue;
                    }
                    match B::classify_prop_node(node) {
                        PropFormulaKind::Neg(p) => {
                            ops.push(Op::ExitNeg);
                            ops.push(Op::Enter(p));
                        }
                        PropFormulaKind::Conj(p, q) => {
                            ops.push(Op::ExitConj);
                            ops.push(Op::Enter(q));
                            ops.push(Op::Enter(p));
                        }
                        PropFormulaKind::Disj(p, q) => {
                            ops.push(Op::ExitDisj);
                            ops.push(Op::Enter(q));
                            ops.push(Op::Enter(p));
                        }
                        PropFormulaKind::Prev(iv, p) => {
                            if !iv.is_well_formed() {
                                return Err(B::malformed_err());
                            }
                            ops.push(Op::ExitPrev(iv.clone()));
                            ops.push(Op::Enter(p));
                        }
                        PropFormulaKind::Once(iv, p) => {
                            if !iv.is_well_formed() {
                                return Err(B::malformed_err());
                            }
                            ops.push(Op::ExitOnce(iv.clone()));
                            ops.push(Op::Enter(p));
                        }
                        PropFormulaKind::Since(iv, p, q) => {
                            if !iv.is_well_formed() {
                                return Err(B::malformed_err());
                            }
                            ops.push(Op::ExitSince(iv.clone()));
                            ops.push(Op::Enter(q));
                            ops.push(Op::Enter(p));
                        }
                        PropFormulaKind::Leaf | PropFormulaKind::Unsupported => {
                            return Err(B::unguarded_err());
                        }
                    }
                }
                Op::ExitNeg => {
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropNode::Neg(p));
                }
                Op::ExitConj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropNode::Conj(p, q));
                }
                Op::ExitDisj => {
                    let q = Box::new(vals.pop().unwrap());
                    let p = Box::new(vals.pop().unwrap());
                    vals.push(PropNode::Disj(p, q));
                }
                Op::ExitPrev(interval) => {
                    let child = Box::new(vals.pop().unwrap());
                    vals.push(PropNode::Prev {
                        interval,
                        child,
                        prev_ts: None,
                        prev_val: false,
                    });
                }
                Op::ExitOnce(iv) => {
                    let child = Box::new(vals.pop().unwrap());
                    vals.push(Self::make_since(iv, None, child));
                }
                Op::ExitSince(iv) => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Some(Box::new(vals.pop().unwrap()));
                    vals.push(Self::make_since(iv, lhs, rhs));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    fn collect_leaf_verdicts(
        &self,
        single: &B::Trace,
        out: &mut Vec<bool>,
    ) -> Result<(), OnlineStepError> {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                PropNode::Drained => unreachable!("PropNode::Drained is only created inside Drop"),
                PropNode::Leaf(plan) => out.push(B::eval_plan(plan, single, 0)?),
                PropNode::Neg(p) | PropNode::Prev { child: p, .. } => stack.push(p),
                PropNode::Conj(p, q) | PropNode::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                PropNode::SinceZeroIn { lhs, rhs, .. }
                | PropNode::SinceGeneral { lhs, rhs, .. } => {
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
        enum Op<'a, B: OnlineBackend> {
            Enter(&'a mut PropNode<B>),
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
                    PropNode::Drained => {
                        unreachable!("PropNode::Drained is only created inside Drop")
                    }
                    PropNode::Leaf(_) => {
                        vals.push(verdicts[cursor]);
                        cursor += 1;
                    }
                    PropNode::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p.as_mut()));
                    }
                    PropNode::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q.as_mut()));
                        ops.push(Op::Enter(p.as_mut()));
                    }
                    PropNode::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q.as_mut()));
                        ops.push(Op::Enter(p.as_mut()));
                    }
                    PropNode::Prev {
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
                    PropNode::SinceZeroIn { anchor, lhs, rhs } => {
                        let has_lhs = lhs.is_some();
                        ops.push(Op::ExitSinceZeroIn { anchor, has_lhs });
                        ops.push(Op::Enter(rhs.as_mut()));
                        if let Some(l) = lhs {
                            ops.push(Op::Enter(l.as_mut()));
                        }
                    }
                    PropNode::SinceGeneral { queue, lhs, rhs } => {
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

    fn step(&mut self, ts: &ExactRat, single: &B::Trace) -> Result<bool, OnlineStepError> {
        if let PropNode::Leaf(plan) = self {
            return B::eval_plan(plan, single, 0);
        }
        let mut verdicts = Vec::new();
        self.collect_leaf_verdicts(single, &mut verdicts)?;
        Ok(self.apply_with_verdicts(ts, &verdicts))
    }

    fn metric(&self, total: bool) -> usize {
        let mut stack = vec![self];
        let mut acc = 0usize;
        let mut combine = |v: usize| {
            if total {
                acc += v;
            } else {
                acc = acc.max(v);
            }
        };
        while let Some(node) = stack.pop() {
            match node {
                PropNode::Drained | PropNode::Leaf(_) => {}
                PropNode::Neg(p) => stack.push(p),
                PropNode::Conj(p, q) | PropNode::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                PropNode::Prev { child, prev_ts, .. } => {
                    combine(usize::from(prev_ts.is_some()));
                    stack.push(child);
                }
                PropNode::SinceZeroIn { anchor, lhs, rhs } => {
                    combine(usize::from(anchor.has_anchor()));
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
                PropNode::SinceGeneral { queue, lhs, rhs } => {
                    combine(if total {
                        queue.allocated_capacity()
                    } else {
                        queue.anchors_len()
                    });
                    stack.push(rhs);
                    if let Some(l) = lhs {
                        stack.push(l);
                    }
                }
            }
        }
        acc
    }

    fn active_len(&self) -> usize {
        self.metric(false)
    }

    fn allocated_capacity(&self) -> usize {
        self.metric(true)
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
    !any_node(p, |node| match node {
        Poly::Const(q) => WalkStep::Done(!exact_rat_is_wf(q)),
        Poly::Var(_) => WalkStep::Done(false),
        Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => WalkStep::Two(a, b),
    })
}

fn core_rats_wf(f: &CoreFormula) -> bool {
    !any_node(f, |node| match node {
        CoreFormula::Atom(a) => {
            WalkStep::Done(!poly_rats_wf(&a.lhs) || !poly_rats_wf(&a.rhs))
        }
        CoreFormula::Rel { .. } | CoreFormula::Tp(_) => WalkStep::Done(false),
        CoreFormula::Neg(p)
        | CoreFormula::Prev(_, p)
        | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p)
        | CoreFormula::Eventually(_, p)
        | CoreFormula::ExAdom(p)
        | CoreFormula::ExR(p) => WalkStep::One(p),
        CoreFormula::Conj(p, q)
        | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q)
        | CoreFormula::Until(_, p, q) => WalkStep::Two(p, q),
    })
}

fn poly_has_free_var(p: &Poly, depth: usize) -> bool {
    any_node(p, |node| match node {
        Poly::Const(_) => WalkStep::Done(false),
        Poly::Var(v) => WalkStep::Done(*v >= depth),
        Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => WalkStep::Two(a, b),
    })
}

fn core_has_free_vars(f: &CoreFormula) -> bool {
    any_node_with_depth(f, |node, depth| match node {
        CoreFormula::Atom(a) => {
            DepthStep::Done(poly_has_free_var(&a.lhs, depth) || poly_has_free_var(&a.rhs, depth))
        }
        CoreFormula::Rel { args, .. } => DepthStep::Done(args.iter().any(|&v| v >= depth)),
        CoreFormula::Tp(v) => DepthStep::Done(*v >= depth),
        CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => DepthStep::Binder(p),
        CoreFormula::Neg(p)
        | CoreFormula::Prev(_, p)
        | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p)
        | CoreFormula::Eventually(_, p) => DepthStep::Same1(p),
        CoreFormula::Conj(p, q)
        | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q)
        | CoreFormula::Until(_, p, q) => DepthStep::Same2(p, q),
    })
}

fn int_poly_has_free_var(p: &IntPoly, depth: usize) -> bool {
    any_node(p, |node| match node {
        IntPoly::Const(_) => WalkStep::Done(false),
        IntPoly::Var(v) => WalkStep::Done(*v >= depth),
        IntPoly::Add(a, b) | IntPoly::Sub(a, b) | IntPoly::Mul(a, b) => WalkStep::Two(a, b),
    })
}

fn int_has_free_vars(f: &IntFormula) -> bool {
    any_node_with_depth(f, |node, depth| match node {
        IntFormula::Atom(IntArithAtom::Cmp { lhs, rhs, .. }) => DepthStep::Done(
            int_poly_has_free_var(lhs, depth) || int_poly_has_free_var(rhs, depth),
        ),
        IntFormula::Atom(IntArithAtom::Congr { expr, .. }) => {
            DepthStep::Done(int_poly_has_free_var(expr, depth))
        }
        IntFormula::Rel { args, .. } => DepthStep::Done(args.iter().any(|&v| v >= depth)),
        IntFormula::Tp(v) => DepthStep::Done(*v >= depth),
        IntFormula::ExAdom(p) | IntFormula::ExZ(p) => DepthStep::Binder(p),
        IntFormula::Neg(p)
        | IntFormula::Prev(_, p)
        | IntFormula::Once(_, p)
        | IntFormula::Next(_, p)
        | IntFormula::Eventually(_, p) => DepthStep::Same1(p),
        IntFormula::Conj(p, q)
        | IntFormula::Disj(p, q)
        | IntFormula::Since(_, p, q)
        | IntFormula::Until(_, p, q) => DepthStep::Same2(p, q),
    })
}

fn max_rat_opt(a: Option<ExactRat>, b: Option<ExactRat>) -> Option<ExactRat> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x.lt_rat(&y) { y } else { x }),
        _ => None,
    }
}

fn checked_interval_horizon(iv: &Interval, child: Option<ExactRat>) -> Option<ExactRat> {
    match (&iv.right, child) {
        (RightBound::Finite(r), Some(c)) => {
            let h = c.add(r);
            Some(if h.is_positive() { h } else { ExactRat::zero() })
        }
        _ => None,
    }
}

enum HorizonStep<'a, N> {
    Zero,
    CheckZero(bool),
    Pass(&'a N),
    CheckPass(&'a Interval, &'a N),
    Max(&'a N, &'a N),
    CheckMax(&'a Interval, &'a N, &'a N),
    PastUnary(&'a Interval, &'a N),
    PastSince(&'a Interval, &'a N, &'a N),
}

fn past_horizon_checked<N, E>(
    root: &N,
    malformed_err: fn() -> E,
    classify: impl Fn(&N) -> HorizonStep<'_, N>,
) -> Result<Option<ExactRat>, E> {
    enum Op<'a, N> {
        Enter(&'a N),
        ExitMax,
        ExitHorizon(&'a Interval),
    }
    let check_iv = |iv: &Interval, check_right: bool| -> Result<(), E> {
        if !iv.is_well_formed() {
            return Err(malformed_err());
        }
        if check_right
            && let RightBound::Finite(r) = &iv.right
            && !exact_rat_is_wf(r)
        {
            return Err(malformed_err());
        }
        Ok(())
    };
    let mut ops = vec![Op::Enter(root)];
    let mut vals: Vec<Option<ExactRat>> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match classify(node) {
                HorizonStep::Zero => vals.push(Some(ExactRat::zero())),
                HorizonStep::CheckZero(ok) => {
                    if !ok {
                        return Err(malformed_err());
                    }
                    vals.push(Some(ExactRat::zero()));
                }
                HorizonStep::Pass(p) => ops.push(Op::Enter(p)),
                HorizonStep::CheckPass(iv, p) => {
                    check_iv(iv, false)?;
                    ops.push(Op::Enter(p));
                }
                HorizonStep::Max(p, q) => {
                    ops.push(Op::ExitMax);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                HorizonStep::CheckMax(iv, p, q) => {
                    check_iv(iv, false)?;
                    ops.push(Op::ExitMax);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                HorizonStep::PastUnary(iv, p) => {
                    check_iv(iv, true)?;
                    ops.push(Op::ExitHorizon(iv));
                    ops.push(Op::Enter(p));
                }
                HorizonStep::PastSince(iv, p, q) => {
                    check_iv(iv, true)?;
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

fn core_past_horizon_checked(f: &CoreFormula) -> Result<Option<ExactRat>, CompileError> {
    past_horizon_checked(f, || CompileError::MalformedInterval, |node| match node {
        CoreFormula::Atom(a) => {
            HorizonStep::CheckZero(poly_rats_wf(&a.lhs) && poly_rats_wf(&a.rhs))
        }
        CoreFormula::Rel { .. } | CoreFormula::Tp(_) => HorizonStep::Zero,
        CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => HorizonStep::Pass(p),
        CoreFormula::Next(iv, p) | CoreFormula::Eventually(iv, p) => HorizonStep::CheckPass(iv, p),
        CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => HorizonStep::Max(p, q),
        CoreFormula::Until(iv, p, q) => HorizonStep::CheckMax(iv, p, q),
        CoreFormula::Prev(iv, p) | CoreFormula::Once(iv, p) => HorizonStep::PastUnary(iv, p),
        CoreFormula::Since(iv, p, q) => HorizonStep::PastSince(iv, p, q),
    })
}

fn int_past_horizon_checked(f: &IntFormula) -> Result<Option<ExactRat>, LiaCompileError> {
    past_horizon_checked(f, || LiaCompileError::MalformedInterval, |node| match node {
        IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => HorizonStep::Zero,
        IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => HorizonStep::Pass(p),
        IntFormula::Next(iv, p) | IntFormula::Eventually(iv, p) => HorizonStep::CheckPass(iv, p),
        IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => HorizonStep::Max(p, q),
        IntFormula::Until(iv, p, q) => HorizonStep::CheckMax(iv, p, q),
        IntFormula::Prev(iv, p) | IntFormula::Once(iv, p) => HorizonStep::PastUnary(iv, p),
        IntFormula::Since(iv, p, q) => HorizonStep::PastSince(iv, p, q),
    })
}

fn compute_horizons<B: OnlineBackend>(
    f: &B::Formula,
    compile: impl FnOnce(&B::Formula) -> Result<B::Plan, B::CompileErr>,
    past_unbounded: impl FnOnce(&B::Formula) -> Result<Option<ExactRat>, B::CompileErr>,
    is_unbounded: impl Fn(&B::CompileErr) -> bool,
) -> Result<(bool, Option<ExactRat>, ExactRat, Option<B::Plan>), B::CompileErr> {
    let has_future = B::formula_has_future(f);
    match compile(f) {
        Ok(plan) => {
            let delayed =
                has_future || !B::plan_future(&plan).is_zero() || B::plan_has_future_ops(&plan);
            let past = Some(B::plan_past(&plan).clone());
            let future = B::plan_future(&plan).clone();
            Ok((delayed, past, future, Some(plan)))
        }
        Err(e) if is_unbounded(&e) => {
            let past = past_unbounded(f)?;
            Ok((has_future, past, ExactRat::zero(), None))
        }
        Err(e) => Err(e),
    }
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
    compute_horizons::<LraBackend>(
        f,
        compile_lra,
        core_past_horizon_checked,
        |e| matches!(e, CompileError::UnboundedHorizon),
    )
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
    compute_horizons::<LiaBackend>(
        f,
        compile_lia,
        int_past_horizon_checked,
        |e| matches!(e, LiaCompileError::UnboundedHorizon),
    )
}

#[derive(Debug, Clone)]
struct MonitorCore<M> {
    last_ts: Option<ExactRat>,
    next_global_idx: usize,
    has_future: bool,
    past_horizon: Option<ExactRat>,
    future_horizon: ExactRat,
    mode: M,
}

impl<M> MonitorCore<M> {
    fn new(
        has_future: bool,
        past_horizon: Option<ExactRat>,
        future_horizon: ExactRat,
        mode: M,
    ) -> Self {
        Self {
            last_ts: None,
            next_global_idx: 0,
            has_future,
            past_horizon,
            future_horizon,
            mode,
        }
    }

    fn requires_delayed(&self) -> bool {
        self.has_future || !self.future_horizon.is_zero()
    }

    fn validate_step_prefix<B: OnlineBackend>(
        &self,
        ts: &ExactRat,
        snap: &B::Snap,
    ) -> Result<(usize, usize), OnlineStepError> {
        B::validate_event(ts, snap)?;
        if let Some(prev) = &self.last_ts
            && ts.lt_rat(prev)
        {
            return Err(OnlineStepError::TimestampRegression);
        }
        let gidx = self.next_global_idx;
        let next_idx = gidx.checked_add(1).ok_or_else(|| {
            OnlineStepError::InvalidTraceState("global event index overflow".to_string())
        })?;
        Ok((gidx, next_idx))
    }

    fn advance_cursor(&mut self, ts: ExactRat, next_idx: usize) {
        self.last_ts = Some(ts);
        self.next_global_idx = next_idx;
    }
}

fn transition_to_fallback<B: OnlineBackend>(
    fallback: &mut Option<FallbackWindowCore<B>>,
    fallback_target: &mut Option<FallbackWindowCore<B>>,
    ts: ExactRat,
    snap: B::Snap,
    missing_msg: impl FnOnce() -> String,
) -> Result<bool, OnlineStepError> {
    let mut fb = fallback
        .take()
        .ok_or_else(|| OnlineStepError::InvalidTraceState(missing_msg()))?;
    match fb.step_past_only_atomic(ts, snap) {
        Ok(ans) => {
            *fallback_target = Some(fb);
            Ok(ans)
        }
        Err(err) => {
            *fallback = Some(fb);
            Err(err)
        }
    }
}

impl<M> MonitorCore<M> {
    fn step_delayed_with<B: OnlineBackend>(
        &mut self,
        ts: ExactRat,
        snap: B::Snap,
        step_past: impl FnOnce(&mut Self, ExactRat, B::Snap) -> Result<(usize, bool), OnlineStepError>,
        as_fallback: impl FnOnce(&mut M) -> Option<&mut FallbackWindowCore<B>>,
        non_fallback_msg: &'static str,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        if !self.requires_delayed() {
            let (gidx, ans) = step_past(self, ts, snap)?;
            return Ok(vec![(gidx, ans)]);
        }
        let (_, next_idx) = self.validate_step_prefix::<B>(&ts, &snap)?;
        let Some(fb) = as_fallback(&mut self.mode) else {
            return Err(OnlineStepError::InvalidTraceState(
                non_fallback_msg.to_string(),
            ));
        };
        let verdicts = fb.step_delayed(ts.clone(), snap)?;
        self.advance_cursor(ts, next_idx);
        Ok(verdicts)
    }

    fn flush_delayed_with<B: OnlineBackend>(
        &mut self,
        as_fallback: impl FnOnce(&mut M) -> Option<&mut FallbackWindowCore<B>>,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        match as_fallback(&mut self.mode) {
            Some(fb) => fb.flush_delayed(),
            None => Ok(Vec::new()),
        }
    }
}

/// Runtime state machine for compiled online LRA monitoring.
/// Note: `OneSided*`, `TwoSidedShared`, and `LraHelly` transition destructively into `Fallback(fb)`
/// on dynamic fallback so the abandoned fast-path deque/spec is immediately dropped (`Drop`).
#[derive(Debug, Clone)]
enum CompiledOnlineLraMode {
    PropSince(PropNode<LraBackend>),
    LraHelly {
        spec: LraHellyMonitorSpec,
        deque: HellyDeque,
        fallback: Option<FallbackWindowCore<LraBackend>>,
    },
    OneSidedLower {
        template: SharedSinceTemplate,
        deque: OneSidedSharedSinceDeque,
        fallback: Option<FallbackWindowCore<LraBackend>>,
    },
    OneSidedUpper {
        template: SharedSinceTemplate,
        deque: OneSidedUpperSharedSinceDeque,
        fallback: Option<FallbackWindowCore<LraBackend>>,
    },
    TwoSidedShared {
        template: SharedSinceTemplate,
        deque: TwoSidedSharedSince,
        fallback: Option<FallbackWindowCore<LraBackend>>,
    },
    Fallback(FallbackWindowCore<LraBackend>),
}

#[derive(Debug, Clone)]
pub struct CompiledOnlineLraMonitor {
    pub initial_route: OnlineLraRoute,
    core: MonitorCore<CompiledOnlineLraMode>,
}

impl CompiledOnlineLraMonitor {
    fn from_mode(
        initial_route: OnlineLraRoute,
        has_future: bool,
        past_horizon: Option<ExactRat>,
        future_horizon: ExactRat,
        mode: CompiledOnlineLraMode,
    ) -> Self {
        Self {
            initial_route,
            core: MonitorCore::new(has_future, past_horizon, future_horizon, mode),
        }
    }

    fn from_fallback(plan: CTRAPlan, has_future: bool) -> Self {
        let past_horizon = Some(plan.past().clone());
        let future_horizon = plan.future().clone();
        Self::from_mode(
            OnlineLraRoute::GeneralFallback,
            has_future,
            past_horizon,
            future_horizon,
            CompiledOnlineLraMode::Fallback(FallbackWindowCore::with_future_flag(plan, has_future)),
        )
    }

    pub fn initial_route(&self) -> OnlineLraRoute {
        self.initial_route
    }

    pub fn future_horizon(&self) -> ExactRat {
        self.core.future_horizon.clone()
    }

    /// Past horizon bound if finite (`Some(h)`), or `None` when unbounded (`+∞`).
    pub fn past_horizon(&self) -> Option<ExactRat> {
        self.core.past_horizon.clone()
    }

    pub fn requires_delayed(&self) -> bool {
        self.core.requires_delayed()
    }

    pub fn in_fallback(&self) -> bool {
        matches!(self.core.mode, CompiledOnlineLraMode::Fallback(_))
    }

    pub fn active_len(&self) -> usize {
        match &self.core.mode {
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
        let fb_cap = |fb: &Option<FallbackWindowCore<LraBackend>>| {
            fb.as_ref().map_or(0, |w| w.allocated_capacity())
        };
        match &self.core.mode {
            CompiledOnlineLraMode::PropSince(root) => root.allocated_capacity(),
            CompiledOnlineLraMode::LraHelly { deque, fallback, .. } => {
                deque.allocated_capacity() + fb_cap(fallback)
            }
            CompiledOnlineLraMode::OneSidedLower { deque, fallback, .. } => {
                deque.allocated_capacity() + fb_cap(fallback)
            }
            CompiledOnlineLraMode::OneSidedUpper { deque, fallback, .. } => {
                deque.allocated_capacity() + fb_cap(fallback)
            }
            CompiledOnlineLraMode::TwoSidedShared { deque, fallback, .. } => {
                deque.allocated_capacity() + fb_cap(fallback)
            }
            CompiledOnlineLraMode::Fallback(fb) => fb.allocated_capacity(),
        }
    }

    fn step_core_past_only(
        core: &mut MonitorCore<CompiledOnlineLraMode>,
        ts: ExactRat,
        snap: Snapshot,
    ) -> Result<(usize, bool), OnlineStepError> {
        let (gidx, next_idx) = core.validate_step_prefix::<LraBackend>(&ts, &snap)?;
        let mut fallback_target = None;

        let ans = match &mut core.mode {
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
                    deque.step_in_place(&contrib)
                } else {
                    transition_to_fallback(fallback, &mut fallback_target, ts.clone(), snap, || {
                        "LRA Helly event triggered fallback without bounded window".to_string()
                    })?
                }
            }
            CompiledOnlineLraMode::Fallback(fb) => fb.step_past_only_atomic(ts.clone(), snap)?,
            CompiledOnlineLraMode::OneSidedLower {
                template,
                deque,
                fallback,
            } => {
                if let Some((lw, rw)) = template.eval_convex_at_event(&snap, gidx, &[])
                    && let Ok(low) =
                        OneSidedLowerInput::try_from(&witness_pair_to_shared_input(ts.clone(), lw, rw))
                {
                    if let Some(fb) = fallback.as_mut() {
                        fb.push_event(ts.clone(), snap)?;
                    }
                    deque.step(&low)
                } else {
                    transition_to_fallback(fallback, &mut fallback_target, ts.clone(), snap, || {
                        "non-convex event encountered on unbounded one-sided monitor".to_string()
                    })?
                }
            }
            CompiledOnlineLraMode::OneSidedUpper {
                template,
                deque,
                fallback,
            } => {
                if let Some((lw, rw)) = template.eval_convex_at_event(&snap, gidx, &[])
                    && let Ok(up) =
                        OneSidedUpperInput::try_from(&witness_pair_to_shared_input(ts.clone(), lw, rw))
                {
                    if let Some(fb) = fallback.as_mut() {
                        fb.push_event(ts.clone(), snap)?;
                    }
                    deque.step(&up)
                } else {
                    transition_to_fallback(fallback, &mut fallback_target, ts.clone(), snap, || {
                        "non-convex event encountered on unbounded upper monitor".to_string()
                    })?
                }
            }
            CompiledOnlineLraMode::TwoSidedShared {
                template,
                deque,
                fallback,
            } => {
                let mut err_msg: Option<String> = None;
                let fast_ans = if let Some((lw, rw)) = template.eval_convex_at_event(&snap, gidx, &[]) {
                    if let Some(fb) = fallback.as_ref() {
                        fb.validate_push(&ts, &snap)?;
                    }
                    let shared = witness_pair_to_shared_input(ts.clone(), lw, rw);
                    match deque.try_step_in_place(&shared) {
                        Ok(ans) => {
                            if let Some(fb) = fallback.as_mut() {
                                fb.push_event(ts.clone(), snap.clone())?;
                            }
                            Some(ans)
                        }
                        Err(e) => {
                            err_msg = Some(format!("two-sided shared-since step error: {e:?}"));
                            None
                        }
                    }
                } else {
                    err_msg = Some(
                        "disconnected witness set encountered on unbounded shared monitor"
                            .to_string(),
                    );
                    None
                };
                if let Some(ans) = fast_ans {
                    ans
                } else {
                    transition_to_fallback(fallback, &mut fallback_target, ts.clone(), snap, || {
                        err_msg.unwrap()
                    })?
                }
            }
        };

        if let Some(fb) = fallback_target {
            core.mode = CompiledOnlineLraMode::Fallback(fb);
        }
        core.advance_cursor(ts, next_idx);
        Ok((gidx, ans))
    }

    pub fn step(&mut self, ts: ExactRat, snap: Snapshot) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        Self::step_core_past_only(&mut self.core, ts, snap).map(|(_, ans)| ans)
    }

    pub fn step_delayed(
        &mut self,
        ts: ExactRat,
        snap: Snapshot,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        self.core.step_delayed_with::<LraBackend>(
            ts,
            snap,
            Self::step_core_past_only,
            |m| match m {
                CompiledOnlineLraMode::Fallback(fb) => Some(fb),
                _ => None,
            },
            "future-horizon monitor routed outside fallback",
        )
    }

    pub fn flush_delayed(&mut self) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        self.core.flush_delayed_with(|m| match m {
            CompiledOnlineLraMode::Fallback(fb) => Some(fb),
            _ => None,
        })
    }
}

/// Compile a `CoreFormula` into an online runtime monitor combining static classification,
/// `SingleAnchor`/`SinceQueue`/`HellyDeque`/`SharedSince` fast paths, and bounded-horizon `CTRAPlan` fallback.
pub fn compile_online_lra(f: &CoreFormula) -> Result<CompiledOnlineLraMonitor, CompileError> {
    let (has_future, past_horizon, future_horizon, cached_plan) = compute_lra_horizons(f)?;
    if has_future {
        let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
        return Ok(CompiledOnlineLraMonitor::from_fallback(plan, true));
    }

    let make_fb = |plan_opt: Option<CTRAPlan>| {
        plan_opt.map(|plan| FallbackWindowCore::with_future_flag(plan, false))
    };

    match classify_lra_online(f) {
        OnlineLraClass::PropSinceZeroIn => Ok(CompiledOnlineLraMonitor::from_mode(
            OnlineLraRoute::PropSinceZeroIn,
            false,
            past_horizon,
            future_horizon,
            CompiledOnlineLraMode::PropSince(PropNode::<LraBackend>::compile(f)?),
        )),
        OnlineLraClass::PropSinceGeneral => Ok(CompiledOnlineLraMonitor::from_mode(
            OnlineLraRoute::PropSinceGeneral,
            false,
            past_horizon,
            future_horizon,
            CompiledOnlineLraMode::PropSince(PropNode::<LraBackend>::compile(f)?),
        )),
        OnlineLraClass::LraHellyWindow => {
            if let Some(spec) = LraHellyMonitorSpec::extract(f) {
                let deque = HellyDeque::new(spec.window().clone());
                return Ok(CompiledOnlineLraMonitor::from_mode(
                    OnlineLraRoute::LraHellyWindow,
                    false,
                    past_horizon,
                    future_horizon,
                    CompiledOnlineLraMode::LraHelly {
                        spec,
                        deque,
                        fallback: make_fb(cached_plan),
                    },
                ));
            }
            let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLraMonitor::from_fallback(plan, false))
        }
        OnlineLraClass::OneSidedSharedSince => {
            if let Some(tpl) = extract_shared_since_template(f) {
                let (ll, lu) = template_side_has_bounds(tpl.lhs());
                let (rl, ru) = template_side_has_bounds(tpl.rhs());
                let has_lower = ll || rl;
                let has_upper = lu || ru;
                if !has_upper
                    && let Some(deque) =
                        OneSidedSharedSinceDeque::try_new(tpl.interval().clone(), None)
                {
                    return Ok(CompiledOnlineLraMonitor::from_mode(
                        OnlineLraRoute::OneSidedLower,
                        false,
                        past_horizon,
                        future_horizon,
                        CompiledOnlineLraMode::OneSidedLower {
                            template: tpl,
                            deque,
                            fallback: make_fb(cached_plan),
                        },
                    ));
                } else if has_upper
                    && !has_lower
                    && let Some(deque) =
                        OneSidedUpperSharedSinceDeque::try_new(tpl.interval().clone(), None)
                {
                    return Ok(CompiledOnlineLraMonitor::from_mode(
                        OnlineLraRoute::OneSidedUpper,
                        false,
                        past_horizon,
                        future_horizon,
                        CompiledOnlineLraMode::OneSidedUpper {
                            template: tpl,
                            deque,
                            fallback: make_fb(cached_plan),
                        },
                    ));
                }
                if let Some(deque) = TwoSidedSharedSince::try_new(tpl.interval().clone()) {
                    return Ok(CompiledOnlineLraMonitor::from_mode(
                        OnlineLraRoute::TwoSidedShared,
                        false,
                        past_horizon,
                        future_horizon,
                        CompiledOnlineLraMode::TwoSidedShared {
                            template: tpl,
                            deque,
                            fallback: make_fb(cached_plan),
                        },
                    ));
                }
            }
            let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLraMonitor::from_fallback(plan, false))
        }
        OnlineLraClass::TwoSidedSharedSince => {
            if let Some(tpl) = extract_shared_since_template(f)
                && let Some(deque) = TwoSidedSharedSince::try_new(tpl.interval().clone())
            {
                return Ok(CompiledOnlineLraMonitor::from_mode(
                    OnlineLraRoute::TwoSidedShared,
                    false,
                    past_horizon,
                    future_horizon,
                    CompiledOnlineLraMode::TwoSidedShared {
                        template: tpl,
                        deque,
                        fallback: make_fb(cached_plan),
                    },
                ));
            }
            let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLraMonitor::from_fallback(plan, false))
        }
        OnlineLraClass::GeneralFallback => {
            let plan = cached_plan.ok_or(CompileError::UnboundedHorizon)?;
            let fallback = FallbackWindowCore::new(plan);
            if let Some(tpl) = extract_shared_since_template(f)
                && let Some(deque) = TwoSidedSharedSince::try_new(tpl.interval().clone())
            {
                return Ok(CompiledOnlineLraMonitor::from_mode(
                    OnlineLraRoute::DynamicSharedSince,
                    false,
                    past_horizon,
                    future_horizon,
                    CompiledOnlineLraMode::TwoSidedShared {
                        template: tpl,
                        deque,
                        fallback: Some(fallback),
                    },
                ));
            }
            Ok(CompiledOnlineLraMonitor::from_mode(
                OnlineLraRoute::GeneralFallback,
                false,
                past_horizon,
                future_horizon,
                CompiledOnlineLraMode::Fallback(fallback),
            ))
        }
    }
}

/// Runtime state machine for compiled online LIA monitoring.
#[derive(Debug, Clone)]
enum CompiledOnlineLiaMode {
    PropSince(PropNode<LiaBackend>),
    LiaHelly {
        spec: LiaHellyMonitorSpec,
        deque: LiaHellyDeque,
        fallback: Option<FallbackWindowCore<LiaBackend>>,
    },
    Fallback(FallbackWindowCore<LiaBackend>),
}

#[derive(Debug, Clone)]
pub struct CompiledOnlineLiaMonitor {
    pub initial_route: OnlineLiaRoute,
    core: MonitorCore<CompiledOnlineLiaMode>,
}

impl CompiledOnlineLiaMonitor {
    fn from_mode(
        initial_route: OnlineLiaRoute,
        has_future: bool,
        past_horizon: Option<ExactRat>,
        future_horizon: ExactRat,
        mode: CompiledOnlineLiaMode,
    ) -> Self {
        Self {
            initial_route,
            core: MonitorCore::new(has_future, past_horizon, future_horizon, mode),
        }
    }

    fn from_fallback(plan: LiaCTRAPlan, has_future: bool) -> Self {
        let past_horizon = Some(plan.past().clone());
        let future_horizon = plan.future().clone();
        Self::from_mode(
            OnlineLiaRoute::GeneralFallback,
            has_future,
            past_horizon,
            future_horizon,
            CompiledOnlineLiaMode::Fallback(FallbackWindowCore::with_future_flag(plan, has_future)),
        )
    }

    pub fn initial_route(&self) -> OnlineLiaRoute {
        self.initial_route
    }

    pub fn future_horizon(&self) -> ExactRat {
        self.core.future_horizon.clone()
    }

    /// Past horizon bound if finite (`Some(h)`), or `None` when unbounded (`+∞`).
    pub fn past_horizon(&self) -> Option<ExactRat> {
        self.core.past_horizon.clone()
    }

    pub fn requires_delayed(&self) -> bool {
        self.core.requires_delayed()
    }

    pub fn in_fallback(&self) -> bool {
        matches!(self.core.mode, CompiledOnlineLiaMode::Fallback(_))
    }

    pub fn active_len(&self) -> usize {
        match &self.core.mode {
            CompiledOnlineLiaMode::PropSince(root) => root.active_len(),
            CompiledOnlineLiaMode::LiaHelly { deque, .. } => deque.active_len(),
            CompiledOnlineLiaMode::Fallback(fb) => fb.active_len(),
        }
    }

    pub fn allocated_capacity(&self) -> usize {
        match &self.core.mode {
            CompiledOnlineLiaMode::PropSince(root) => root.allocated_capacity(),
            CompiledOnlineLiaMode::LiaHelly { deque, fallback, .. } => {
                deque.allocated_capacity()
                    + fallback.as_ref().map_or(0, |fb| fb.allocated_capacity())
            }
            CompiledOnlineLiaMode::Fallback(fb) => fb.allocated_capacity(),
        }
    }

    fn step_core_past_only(
        core: &mut MonitorCore<CompiledOnlineLiaMode>,
        ts: ExactRat,
        snap: IntSnapshot,
    ) -> Result<(usize, bool), OnlineStepError> {
        let (gidx, next_idx) = core.validate_step_prefix::<LiaBackend>(&ts, &snap)?;
        let mut fallback_target = None;

        let ans = match &mut core.mode {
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
                let fast_ans = if let Some(ev) = spec.eval_event(&snap, &[]) {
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
                            fb.push_event(ts.clone(), snap.clone())?;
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
                        Some(deque.step_with_crt(&contrib, extra_congr))
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(ans) = fast_ans {
                    ans
                } else {
                    transition_to_fallback(fallback, &mut fallback_target, ts.clone(), snap, || {
                        "LIA Helly event triggered fallback without bounded window".to_string()
                    })?
                }
            }
            CompiledOnlineLiaMode::Fallback(fb) => fb.step_past_only_atomic(ts.clone(), snap)?,
        };

        if let Some(fb) = fallback_target {
            core.mode = CompiledOnlineLiaMode::Fallback(fb);
        }
        core.advance_cursor(ts, next_idx);
        Ok((gidx, ans))
    }

    pub fn step(&mut self, ts: ExactRat, snap: IntSnapshot) -> Result<bool, OnlineStepError> {
        if self.requires_delayed() {
            return Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor);
        }
        Self::step_core_past_only(&mut self.core, ts, snap).map(|(_, ans)| ans)
    }

    pub fn step_delayed(
        &mut self,
        ts: ExactRat,
        snap: IntSnapshot,
    ) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        self.core.step_delayed_with::<LiaBackend>(
            ts,
            snap,
            Self::step_core_past_only,
            |m| match m {
                CompiledOnlineLiaMode::Fallback(fb) => Some(fb),
                _ => None,
            },
            "future-horizon LIA monitor routed outside fallback",
        )
    }

    pub fn flush_delayed(&mut self) -> Result<Vec<(usize, bool)>, OnlineStepError> {
        self.core.flush_delayed_with(|m| match m {
            CompiledOnlineLiaMode::Fallback(fb) => Some(fb),
            _ => None,
        })
    }
}

/// Compile an `IntFormula` into an online runtime monitor routing propositional (`SingleAnchor`/`SinceQueue`),
/// LIA Helly (`LiaHellyDeque`), and negated-congruence / future-horizon (`LiaFallbackWindow`).
pub fn compile_online_lia(f: &IntFormula) -> Result<CompiledOnlineLiaMonitor, LiaCompileError> {
    let (has_future, past_horizon, future_horizon, cached_plan) = compute_lia_horizons(f)?;
    if has_future {
        let plan = cached_plan.ok_or(LiaCompileError::UnboundedHorizon)?;
        return Ok(CompiledOnlineLiaMonitor::from_fallback(plan, true));
    }

    match classify_lia_online(f) {
        OnlineLiaClass::PropSinceZeroIn => Ok(CompiledOnlineLiaMonitor::from_mode(
            OnlineLiaRoute::PropSinceZeroIn,
            false,
            past_horizon,
            future_horizon,
            CompiledOnlineLiaMode::PropSince(PropNode::<LiaBackend>::compile(f)?),
        )),
        OnlineLiaClass::PropSinceGeneral => Ok(CompiledOnlineLiaMonitor::from_mode(
            OnlineLiaRoute::PropSinceGeneral,
            false,
            past_horizon,
            future_horizon,
            CompiledOnlineLiaMode::PropSince(PropNode::<LiaBackend>::compile(f)?),
        )),
        OnlineLiaClass::LiaHellyWindow => {
            if let Some(spec) = LiaHellyMonitorSpec::extract(f) {
                let static_crt = match spec.static_congr() {
                    Some((m, r)) => CrtState::from_mod(&m, &r),
                    None => CrtState::Any,
                };
                let deque = LiaHellyDeque::try_new(spec.window().clone(), static_crt)
                    .ok_or(LiaCompileError::MalformedInterval)?;
                let fallback = cached_plan.map(FallbackWindowCore::new);
                return Ok(CompiledOnlineLiaMonitor::from_mode(
                    OnlineLiaRoute::LiaHellyWindow,
                    false,
                    past_horizon,
                    future_horizon,
                    CompiledOnlineLiaMode::LiaHelly {
                        spec,
                        deque,
                        fallback,
                    },
                ));
            }
            let plan = cached_plan.ok_or(LiaCompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLiaMonitor::from_fallback(plan, false))
        }
        OnlineLiaClass::GeneralFallback => {
            let plan = cached_plan.ok_or(LiaCompileError::UnboundedHorizon)?;
            Ok(CompiledOnlineLiaMonitor::from_fallback(plan, false))
        }
    }
}
