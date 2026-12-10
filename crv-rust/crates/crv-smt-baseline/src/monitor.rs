use std::collections::{BTreeSet, VecDeque};
use std::time::Instant;

use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{
    ArithAtom, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, Interval, Poly, RightBound, Snapshot,
};
use crv_cuda::HellyEventInput;
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use z3::ast::{Bool, Real, exists_const};
use z3::{Params, SatResult, Solver, Tactic};

use crate::ast_bridge::{
    bool_and, bool_or, core_formula_to_z3_ast_prevalidated, exact_rat_to_real,
    helly_event_to_bool, int_formula_to_z3_ast_prevalidated, translate_core_snapshot,
};
use crate::config::{Z3BaselineConfig, Z3Mode};
use crate::metrics::{MetricsRecorder, MonitorMetrics};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum StepVerdict {
    Sat,
    Unsat,
    Timeout,
    Unknown,
}

impl StepVerdict {
    pub fn as_bool(self) -> Option<bool> {
        match self {
            StepVerdict::Sat => Some(true),
            StepVerdict::Unsat => Some(false),
            StepVerdict::Timeout | StepVerdict::Unknown => None,
        }
    }

    pub fn is_timeout_or_unknown(self) -> bool {
        matches!(self, StepVerdict::Timeout | StepVerdict::Unknown)
    }
}

#[derive(Debug, Clone)]
pub struct WindowSlot {
    pub event_idx: usize,
    pub timestamp: ExactRat,
    pub act_lit: Bool,
    pub psi: Bool,
    pub anchor_lit: Option<Bool>,
    pub alpha_ast: Option<Bool>,
    pub beta_ast: Option<Bool>,
}

fn exact_rat_is_wf(r: &ExactRat) -> bool {
    match r {
        ExactRat::Small { den, .. } => *den > 0,
        ExactRat::Big(big) => big.den_bigint() > &BigInt::from(0),
    }
}

fn interval_is_wf(iv: &Interval) -> bool {
    exact_rat_is_wf(&iv.left)
        && match &iv.right {
            RightBound::Finite(u) => exact_rat_is_wf(u),
            RightBound::Infinite => true,
        }
        && iv.is_well_formed()
}

fn helly_input_is_wf(input: &HellyEventInput) -> bool {
    input.lowers.iter().all(|lb| match lb {
        LowerBound::Finite { val, .. } => exact_rat_is_wf(val),
        _ => true,
    }) && input.uppers.iter().all(|ub| match ub {
        UpperBound::Finite { val, .. } => exact_rat_is_wf(val),
        _ => true,
    }) && input.excluded.iter().all(exact_rat_is_wf)
}

fn poly_rationals_wf(p: &Poly) -> bool {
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

fn core_formula_rationals_wf(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(ArithAtom { lhs, rhs, .. }) => {
                if !poly_rationals_wf(lhs) || !poly_rationals_wf(rhs) {
                    return false;
                }
            }
            CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                stack.push(p);
            }
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            CoreFormula::Prev(iv, p)
            | CoreFormula::Once(iv, p)
            | CoreFormula::Next(iv, p)
            | CoreFormula::Eventually(iv, p) => {
                if !interval_is_wf(iv) {
                    return false;
                }
                stack.push(p);
            }
            CoreFormula::Since(iv, p, q) | CoreFormula::Until(iv, p, q) => {
                if !interval_is_wf(iv) {
                    return false;
                }
                stack.push(q);
                stack.push(p);
            }
        }
    }
    true
}

fn interval_eq(a: &Interval, b: &Interval) -> bool {
    let right_eq = match (&a.right, &b.right) {
        (RightBound::Infinite, RightBound::Infinite) => true,
        (RightBound::Finite(u), RightBound::Finite(v)) => {
            a.right_open == b.right_open && u.eq_rat(v)
        }
        _ => false,
    };
    a.left_open == b.left_open && a.left.eq_rat(&b.left) && right_eq
}

fn poly_is_valid_in_env(p: &Poly, env_len: usize) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            Poly::Const(q) => {
                if !exact_rat_is_wf(q) {
                    return false;
                }
            }
            Poly::Var(v) => {
                if *v >= env_len {
                    return false;
                }
            }
            Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    true
}

fn core_formula_is_valid_in_env(f: &CoreFormula, env_len: usize) -> bool {
    let mut stack = vec![(f, env_len)];
    while let Some((node, cur_len)) = stack.pop() {
        match node {
            CoreFormula::Atom(ArithAtom { lhs, rhs, .. }) => {
                if !poly_is_valid_in_env(lhs, cur_len) || !poly_is_valid_in_env(rhs, cur_len) {
                    return false;
                }
            }
            CoreFormula::Rel { args, .. } => {
                if !args.iter().all(|&v| v < cur_len) {
                    return false;
                }
            }
            CoreFormula::Tp(v) => {
                if *v >= cur_len {
                    return false;
                }
            }
            CoreFormula::Neg(p) => stack.push((p, cur_len)),
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push((q, cur_len));
                stack.push((p, cur_len));
            }
            CoreFormula::Prev(iv, p)
            | CoreFormula::Once(iv, p)
            | CoreFormula::Next(iv, p)
            | CoreFormula::Eventually(iv, p) => {
                if !interval_is_wf(iv) {
                    return false;
                }
                stack.push((p, cur_len));
            }
            CoreFormula::Since(iv, p, q) | CoreFormula::Until(iv, p, q) => {
                if !interval_is_wf(iv) {
                    return false;
                }
                stack.push((q, cur_len));
                stack.push((p, cur_len));
            }
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                stack.push((p, cur_len.saturating_add(1)));
            }
        }
    }
    true
}

fn int_poly_vars_in_bounds(p: &IntPoly, env_len: usize) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            IntPoly::Const(_) => {}
            IntPoly::Var(v) => {
                if *v >= env_len {
                    return false;
                }
            }
            IntPoly::Add(a, b) | IntPoly::Sub(a, b) | IntPoly::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    true
}

fn int_formula_is_valid_in_env(f: &IntFormula, env_len: usize) -> bool {
    let mut stack = vec![(f, env_len)];
    while let Some((node, cur_len)) = stack.pop() {
        match node {
            IntFormula::Atom(IntArithAtom::Cmp { lhs, rhs, .. }) => {
                if !int_poly_vars_in_bounds(lhs, cur_len)
                    || !int_poly_vars_in_bounds(rhs, cur_len)
                {
                    return false;
                }
            }
            IntFormula::Atom(IntArithAtom::Congr { expr, modulus, .. }) => {
                if *modulus == 0 || !int_poly_vars_in_bounds(expr, cur_len) {
                    return false;
                }
            }
            IntFormula::Rel { args, .. } => {
                if !args.iter().all(|&v| v < cur_len) {
                    return false;
                }
            }
            IntFormula::Tp(v) => {
                if *v >= cur_len {
                    return false;
                }
            }
            IntFormula::Neg(p) => stack.push((p, cur_len)),
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                stack.push((q, cur_len));
                stack.push((p, cur_len));
            }
            IntFormula::Prev(iv, p)
            | IntFormula::Once(iv, p)
            | IntFormula::Next(iv, p)
            | IntFormula::Eventually(iv, p) => {
                if !interval_is_wf(iv) {
                    return false;
                }
                stack.push((p, cur_len));
            }
            IntFormula::Since(iv, p, q) | IntFormula::Until(iv, p, q) => {
                if !interval_is_wf(iv) {
                    return false;
                }
                stack.push((q, cur_len));
                stack.push((p, cur_len));
            }
            IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                stack.push((p, cur_len.saturating_add(1)));
            }
        }
    }
    true
}

fn core_formula_has_ex_adom(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::ExAdom(_) => return true,
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p)
            | CoreFormula::ExR(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p) => stack.push(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    false
}

fn env_same(prev: Option<&[ExactRat]>, curr: &[ExactRat]) -> bool {
    match prev {
        None => false,
        Some(p) => p.len() == curr.len() && p.iter().zip(curr.iter()).all(|(a, b)| a.eq_rat(b)),
    }
}

/// Linear ordered two-way merge of a strictly sorted slice and a strictly sorted `BTreeSet`
/// (with `Eq`/`Ord` agreeing on `eq_rat` / `cmp_rat` for `.wf()` values).
fn merge_sorted_slices<'a>(
    left: impl Iterator<Item = &'a ExactRat>,
    right: impl Iterator<Item = &'a ExactRat>,
    cap_hint: usize,
) -> Vec<ExactRat> {
    let mut out = Vec::with_capacity(cap_hint);
    let mut lit = left.peekable();
    let mut rit = right.peekable();
    while let (Some(&l), Some(&r)) = (lit.peek(), rit.peek()) {
        match l.cmp(r) {
            std::cmp::Ordering::Less => {
                out.push(l.clone());
                lit.next();
            }
            std::cmp::Ordering::Greater => {
                out.push(r.clone());
                rit.next();
            }
            std::cmp::Ordering::Equal => {
                out.push(l.clone());
                lit.next();
                rit.next();
            }
        }
    }
    for l in lit {
        out.push(l.clone());
    }
    for r in rit {
        out.push(r.clone());
    }
    out
}

fn within_upper_horizon(iv: &Interval, dt: &ExactRat) -> bool {
    match &iv.right {
        RightBound::Infinite => true,
        RightBound::Finite(u) => {
            if iv.right_open {
                dt.lt_rat(u)
            } else {
                dt.le_rat(u)
            }
        }
    }
}

fn build_solver(config: &Z3BaselineConfig) -> Solver {
    let solver = match config.mode {
        Z3Mode::IncQf => {
            Solver::new_for_logic(config.logic.logic_name()).unwrap_or_else(Solver::new)
        }
        Z3Mode::IncQe => {
            let tactic = Tactic::new("qe").and_then(&Tactic::new("smt"));
            tactic.solver()
        }
    };
    if config.timeout_ms > 0 {
        let mut params = Params::new();
        params.set_u32("timeout", config.timeout_ms);
        let _ = solver.set_params(&params);
    }
    solver
}

fn classify_sat_result(solver: &Solver, res: SatResult) -> StepVerdict {
    match res {
        SatResult::Sat => StepVerdict::Sat,
        SatResult::Unsat => StepVerdict::Unsat,
        SatResult::Unknown => {
            let reason = solver.get_reason_unknown().unwrap_or_default();
            if reason.contains("timeout") || reason.contains("canceled") {
                StepVerdict::Timeout
            } else {
                StepVerdict::Unknown
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MonitorApiKind {
    Helly,
    SinceShared,
    CoreTrace,
    IntTrace,
}

#[derive(Debug, Clone)]
struct SinceRawSlot {
    snap: Snapshot,
    lhs: CoreFormula,
    rhs: CoreFormula,
    has_ex_adom: bool,
}

/// Stateful in-process incremental Z3 monitor using Assumption Literals + Amortized Periodic Rebuild.
/// Never uses `push()`/`pop()` or external `/usr/bin/z3` subprocesses.
pub struct IncrementalZ3Monitor {
    config: Z3BaselineConfig,
    solver: Solver,
    active_queue: VecDeque<WindowSlot>,
    since_raw_slots: VecDeque<SinceRawSlot>,
    since_adom_set: BTreeSet<ExactRat>,
    since_adom_sorted: Vec<ExactRat>,
    since_adom_dirty: bool,
    last_since_env: Option<Vec<ExactRat>>,
    retired_count: usize,
    next_event_id: usize,
    last_ts: Option<ExactRat>,
    committed_horizon: Option<Interval>,
    committed_mode: Option<MonitorApiKind>,
    skolem_z: Real,
    metrics: MetricsRecorder,
}

impl IncrementalZ3Monitor {
    fn new_unchecked(config: Z3BaselineConfig) -> Self {
        let t0 = Instant::now();
        let solver = build_solver(&config);
        let skolem_z = Real::new_const("z_shared");
        let setup_ns = t0.elapsed().as_nanos();
        Self {
            config,
            solver,
            active_queue: VecDeque::new(),
            since_raw_slots: VecDeque::new(),
            since_adom_set: BTreeSet::new(),
            since_adom_sorted: Vec::new(),
            since_adom_dirty: false,
            last_since_env: None,
            retired_count: 0,
            next_event_id: 0,
            last_ts: None,
            committed_horizon: None,
            committed_mode: None,
            skolem_z,
            metrics: MetricsRecorder::new(setup_ns),
        }
    }

    pub fn try_new(config: Z3BaselineConfig) -> Result<Self, String> {
        config.validate(0)?;
        Ok(Self::new_unchecked(config))
    }

    pub fn new(config: Z3BaselineConfig) -> Self {
        Self::new_unchecked(config)
    }

    fn checked_rebuild_threshold(&self, cap: usize) -> Result<usize, String> {
        if self.config.rebuild_factor == 0 {
            return Err("IncrementalZ3Monitor rebuild_factor must be > 0".to_string());
        }
        if self.config.min_rebuild_cap == 0 {
            return Err("IncrementalZ3Monitor min_rebuild_cap must be > 0".to_string());
        }
        self.config.rebuild_factor.checked_mul(cap).ok_or_else(|| {
            format!(
                "IncrementalZ3Monitor rebuild threshold overflow: rebuild_factor={} * cap={cap}",
                self.config.rebuild_factor
            )
        })
    }

    pub fn config(&self) -> Z3BaselineConfig {
        self.config
    }

    pub fn active_len(&self) -> usize {
        self.active_queue.len()
    }

    pub fn retired_count(&self) -> usize {
        self.retired_count
    }

    pub fn next_event_id(&self) -> usize {
        self.next_event_id
    }

    #[cfg(test)]
    fn set_next_event_id_for_test(&mut self, id: usize) {
        self.next_event_id = id;
    }

    pub fn rebuild_count(&self) -> usize {
        self.metrics.rebuild_count
    }

    pub fn recorder(&self) -> &MetricsRecorder {
        &self.metrics
    }

    pub fn metrics_snapshot(
        &self,
        policy_id: impl Into<String>,
        window_size: usize,
    ) -> MonitorMetrics {
        self.metrics.finalize(
            policy_id,
            window_size,
            self.config.mode.label(),
            self.config.rebuild_factor,
        )
    }

    pub fn record_parity_mismatch(&mut self) {
        self.metrics.parity_mismatch += 1;
    }

    fn retire_expired(&mut self, ts: &ExactRat, horizon: &Interval) {
        while let Some(front) = self.active_queue.front() {
            let dt = ts.sub(&front.timestamp);
            if within_upper_horizon(horizon, &dt) {
                break;
            }
            let slot = self.active_queue.pop_front().expect("front existed");
            let _ = self.since_raw_slots.pop_front();
            self.solver.assert(slot.act_lit.not());
            if let Some(h) = &slot.anchor_lit {
                self.solver.assert(h.not());
            }
            self.retired_count += 1;
        }
    }

    fn reset_and_replay_solver(&mut self, is_since_mode: bool, count_as_gc_rebuild: bool) {
        self.solver.reset();
        if self.config.timeout_ms > 0 {
            let mut params = Params::new();
            params.set_u32("timeout", self.config.timeout_ms);
            let _ = self.solver.set_params(&params);
        }

        if is_since_mode {
            if self.config.mode == Z3Mode::IncQf {
                for k in 0..self.active_queue.len() {
                    let slot_k = &self.active_queue[k];
                    if let (Some(h_k), Some(beta_k)) = (&slot_k.anchor_lit, &slot_k.beta_ast) {
                        self.solver.assert(slot_k.act_lit.implies(&h_k.implies(beta_k)));
                    }
                    if let Some(alpha_k) = &slot_k.alpha_ast {
                        for j in 0..k {
                            if let Some(h_j) = &self.active_queue[j].anchor_lit {
                                self.solver.assert(slot_k.act_lit.implies(&h_j.implies(alpha_k)));
                            }
                        }
                    }
                }
            }
        } else if self.config.mode == Z3Mode::IncQf {
            for slot in &self.active_queue {
                self.solver.assert(slot.act_lit.implies(&slot.psi));
            }
        }

        self.retired_count = 0;
        if count_as_gc_rebuild {
            self.metrics.rebuild_count += 1;
        }
    }

    fn maybe_periodic_rebuild(&mut self, is_since_mode: bool) -> Result<(), String> {
        let cap = self.active_queue.len().max(self.config.min_rebuild_cap);
        let threshold = self.checked_rebuild_threshold(cap)?;
        if self.retired_count < threshold {
            return Ok(());
        }
        self.reset_and_replay_solver(is_since_mode, true);
        Ok(())
    }

    /// 4-step incremental FIFO monitoring for 1D Helly window intersection.
    pub fn step_helly_event(
        &mut self,
        ts: ExactRat,
        window_horizon: &Interval,
        input: &HellyEventInput,
    ) -> Result<StepVerdict, String> {
        let t0 = Instant::now();
        // Atomic pre-validation and pure AST translation BEFORE mutating any state, solver, or metrics.
        if let Some(prev_mode) = self.committed_mode {
            if prev_mode != MonitorApiKind::Helly {
                return Err(
                    "IncrementalZ3Monitor cannot mix step_helly_event with another step API"
                        .to_string(),
                );
            }
        }
        if !exact_rat_is_wf(&ts) {
            return Err("non-well-formed timestamp in step_helly_event".to_string());
        }
        if !interval_is_wf(window_horizon) {
            return Err("non-well-formed window horizon in step_helly_event".to_string());
        }
        if !helly_input_is_wf(input) {
            return Err("non-well-formed rational in HellyEventInput".to_string());
        }
        if let Some(prev) = &self.last_ts {
            if ts.lt_rat(prev) {
                return Err("out-of-order timestamp in step_helly_event".to_string());
            }
        }
        if let Some(prev_h) = &self.committed_horizon {
            if !interval_eq(prev_h, window_horizon) {
                return Err(
                    "IncrementalZ3Monitor requires a fixed window horizon across steps".to_string(),
                );
            }
        }

        let next_id = self
            .next_event_id
            .checked_add(1)
            .ok_or_else(|| "event id overflow in step_helly_event".to_string())?;
        let worst_cap = self
            .active_queue
            .len()
            .checked_add(1)
            .ok_or_else(|| "active_queue overflow in step_helly_event".to_string())?
            .max(self.config.min_rebuild_cap);
        let _ = self.checked_rebuild_threshold(worst_cap)?;
        let idx = self.next_event_id;
        let act_lit = Bool::new_const(format!("act_{idx}"));
        let psi_new = helly_event_to_bool(input, &self.skolem_z);

        // Pre-validation and AST translation succeeded: commit state mutations atomically.
        if self.committed_mode.is_none() {
            self.committed_mode = Some(MonitorApiKind::Helly);
        }
        if self.committed_horizon.is_none() {
            self.committed_horizon = Some(window_horizon.clone());
        }
        self.next_event_id = next_id;
        self.last_ts = Some(ts.clone());

        // Step 1: Retire slots strictly past upper horizon (`!within_upper_horizon`)
        self.retire_expired(&ts, window_horizon);

        // Step 2: Inject new event
        if self.config.mode == Z3Mode::IncQf {
            self.solver.assert(act_lit.implies(&psi_new));
        }
        self.active_queue.push_back(WindowSlot {
            event_idx: idx,
            timestamp: ts.clone(),
            act_lit,
            psi: psi_new,
            anchor_lit: None,
            alpha_ast: None,
            beta_ast: None,
        });

        // Step 3: Activate only slots within both lower and upper bounds of `window_horizon`
        let active_slots: Vec<&WindowSlot> = self
            .active_queue
            .iter()
            .filter(|s| {
                let dt = ts.sub(&s.timestamp);
                window_horizon.contains(&dt)
            })
            .collect();

        let verdict = match self.config.mode {
            Z3Mode::IncQf => {
                let assumptions: Vec<Bool> =
                    active_slots.iter().map(|s| s.act_lit.clone()).collect();
                let res = self.solver.check_assumptions(&assumptions);
                classify_sat_result(&self.solver, res)
            }
            Z3Mode::IncQe => {
                let guarded: Vec<Bool> = active_slots
                    .iter()
                    .map(|s| s.act_lit.implies(&s.psi))
                    .collect();
                let q = exists_const(&[&self.skolem_z], &[], &bool_and(&guarded));
                let step_lit = Bool::new_const(format!("qe_step_{idx}"));
                self.solver.assert(step_lit.implies(&q));
                let mut assumptions: Vec<Bool> =
                    active_slots.iter().map(|s| s.act_lit.clone()).collect();
                assumptions.push(step_lit.clone());
                let res = self.solver.check_assumptions(&assumptions);
                let v = classify_sat_result(&self.solver, res);
                self.solver.assert(step_lit.not());
                self.retired_count += 1;
                v
            }
        };

        // Step 4: Amortized periodic rebuild
        self.maybe_periodic_rebuild(false)?;

        self.metrics
            .record_event(t0.elapsed().as_nanos(), verdict.is_timeout_or_unknown());
        Ok(verdict)
    }

    /// Incremental `Since` shared-witness encoding (`∃x. (α(x) S_I β(x))`) with anchor booleans `h_j` (Doc §3).
    pub fn step_since_shared(
        &mut self,
        ts: ExactRat,
        iv: &Interval,
        lhs: &CoreFormula,
        rhs: &CoreFormula,
        snap: &Snapshot,
        adom: &[ExactRat],
        env: &[ExactRat],
    ) -> Result<StepVerdict, String> {
        let t0 = Instant::now();

        // Atomic pre-validation and pure AST translation BEFORE mutating any state, solver, or metrics.
        if let Some(prev_mode) = self.committed_mode {
            if prev_mode != MonitorApiKind::SinceShared {
                return Err(
                    "IncrementalZ3Monitor cannot mix step_since_shared with another step API"
                        .to_string(),
                );
            }
        }
        if !exact_rat_is_wf(&ts) {
            return Err("non-well-formed timestamp in step_since_shared".to_string());
        }
        if !interval_is_wf(iv) {
            return Err("non-well-formed interval in step_since_shared".to_string());
        }
        if !snap.is_wf() {
            return Err("non-well-formed snapshot rational in step_since_shared".to_string());
        }
        if !adom.iter().all(exact_rat_is_wf) || !env.iter().all(exact_rat_is_wf) {
            return Err("non-well-formed rational in adom/env in step_since_shared".to_string());
        }
        if !core_formula_rationals_wf(lhs) || !core_formula_rationals_wf(rhs) {
            return Err("non-well-formed rational in formula in step_since_shared".to_string());
        }
        if let Some(prev) = &self.last_ts {
            if ts.lt_rat(prev) {
                return Err("out-of-order timestamp in step_since_shared".to_string());
            }
        }
        if let Some(prev_h) = &self.committed_horizon {
            if !interval_eq(prev_h, iv) {
                return Err(
                    "IncrementalZ3Monitor requires a fixed window horizon across steps".to_string(),
                );
            }
        }

        let next_id = self
            .next_event_id
            .checked_add(1)
            .ok_or_else(|| "event id overflow in step_since_shared".to_string())?;
        let worst_cap = self
            .active_queue
            .len()
            .checked_add(1)
            .ok_or_else(|| "active_queue overflow in step_since_shared".to_string())?
            .max(self.config.min_rebuild_cap);
        let _ = self.checked_rebuild_threshold(worst_cap)?;
        let idx = self.next_event_id;

        // O(|adom| log |D|) filtering of genuinely new domain values without touching `since_adom_set`.
        let mut staged_new: BTreeSet<ExactRat> = BTreeSet::new();
        for r in adom {
            if !self.since_adom_set.contains(r) {
                staged_new.insert(r.clone());
            }
        }
        let adom_grew = !staged_new.is_empty();

        // Determine surviving slots past retirement BEFORE mutating any state or solver.
        let mut first_surviving_idx = 0usize;
        while first_surviving_idx < self.active_queue.len() {
            let dt = ts.sub(&self.active_queue[first_surviving_idx].timestamp);
            if within_upper_horizon(iv, &dt) {
                break;
            }
            first_surviving_idx += 1;
        }
        let has_surviving = first_surviving_idx < self.active_queue.len();
        let curr_has_ex_adom = core_formula_has_ex_adom(lhs) || core_formula_has_ex_adom(rhs);
        let surviving_has_ex_adom = (first_surviving_idx..self.since_raw_slots.len())
            .any(|j| self.since_raw_slots[j].has_ex_adom);
        let need_adom_slice = curr_has_ex_adom || (has_surviving && surviving_has_ex_adom);

        let merged_adom_buf: Option<Vec<ExactRat>> = if need_adom_slice {
            if self.since_adom_dirty {
                Some(merge_sorted_slices(
                    self.since_adom_set.iter(),
                    staged_new.iter(),
                    self.since_adom_set.len() + staged_new.len(),
                ))
            } else if adom_grew {
                Some(merge_sorted_slices(
                    self.since_adom_sorted.iter(),
                    staged_new.iter(),
                    self.since_adom_sorted.len() + staged_new.len(),
                ))
            } else {
                None
            }
        } else {
            None
        };
        let adom_for_translation: &[ExactRat] = if need_adom_slice {
            merged_adom_buf
                .as_deref()
                .unwrap_or(&self.since_adom_sorted)
        } else {
            &[]
        };

        let mut ext_env = Vec::with_capacity(env.len() + 1);
        ext_env.push(self.skolem_z.clone());
        for r in env {
            ext_env.push(exact_rat_to_real(r));
        }

        let mut depth = 0usize;
        let alpha_ast =
            translate_core_snapshot(lhs, snap, idx, adom_for_translation, &ext_env, &mut depth)
                .ok_or_else(|| {
                    "Since lhs contains nested temporal operator or invalid AST".to_string()
                })?;
        let beta_ast =
            translate_core_snapshot(rhs, snap, idx, adom_for_translation, &ext_env, &mut depth)
                .ok_or_else(|| {
                    "Since rhs contains nested temporal operator or invalid AST".to_string()
                })?;

        let env_changed = has_surviving && !env_same(self.last_since_env.as_deref(), env);
        let needs_retroactive_retranslate =
            has_surviving && (env_changed || (adom_grew && surviving_has_ex_adom));

        let retranslated: Option<Vec<(Bool, Bool)>> = if needs_retroactive_retranslate {
            let mut updated = Vec::with_capacity(self.active_queue.len() - first_surviving_idx);
            for j in first_surviving_idx..self.active_queue.len() {
                let slot = &self.active_queue[j];
                let raw = &self.since_raw_slots[j];
                let slot_adom: &[ExactRat] = if raw.has_ex_adom {
                    adom_for_translation
                } else {
                    &[]
                };
                let mut slot_depth = 0usize;
                let new_alpha = translate_core_snapshot(
                    &raw.lhs,
                    &raw.snap,
                    slot.event_idx,
                    slot_adom,
                    &ext_env,
                    &mut slot_depth,
                )
                .ok_or_else(|| {
                    "Since historical lhs contains nested temporal operator or invalid AST"
                        .to_string()
                })?;
                let new_beta = translate_core_snapshot(
                    &raw.rhs,
                    &raw.snap,
                    slot.event_idx,
                    slot_adom,
                    &ext_env,
                    &mut slot_depth,
                )
                .ok_or_else(|| {
                    "Since historical rhs contains nested temporal operator or invalid AST"
                        .to_string()
                })?;
                updated.push((new_alpha, new_beta));
            }
            Some(updated)
        } else {
            None
        };

        // Translation and any historical re-translation succeeded: commit state mutations atomically.
        if self.committed_mode.is_none() {
            self.committed_mode = Some(MonitorApiKind::SinceShared);
        }
        if self.committed_horizon.is_none() {
            self.committed_horizon = Some(iv.clone());
        }
        self.next_event_id = next_id;
        self.last_ts = Some(ts.clone());

        let act_lit = Bool::new_const(format!("act_{idx}"));
        let h_lit = Bool::new_const(format!("h_{idx}"));

        // Step 1: Retire expired slots from both `active_queue` and `since_raw_slots`
        self.retire_expired(&ts, iv);

        if let Some(updated) = retranslated {
            debug_assert_eq!(updated.len(), self.active_queue.len());
            for (slot, (new_alpha, new_beta)) in self.active_queue.iter_mut().zip(updated.into_iter())
            {
                slot.alpha_ast = Some(new_alpha);
                slot.beta_ast = Some(new_beta);
            }
            self.reset_and_replay_solver(true, false);
        }
        if adom_grew {
            for r in staged_new {
                self.since_adom_set.insert(r);
            }
        }
        if let Some(merged) = merged_adom_buf {
            self.since_adom_sorted = merged;
            self.since_adom_dirty = false;
        } else if adom_grew {
            self.since_adom_dirty = true;
        }
        self.last_since_env = Some(env.to_vec());

        // Step 2: Inject new event with anchor boolean h_idx
        if self.config.mode == Z3Mode::IncQf {
            self.solver.assert(act_lit.implies(&h_lit.implies(&beta_ast)));
            for prev in &self.active_queue {
                if let Some(prev_h) = &prev.anchor_lit {
                    self.solver.assert(act_lit.implies(&prev_h.implies(&alpha_ast)));
                }
            }
        }

        self.active_queue.push_back(WindowSlot {
            event_idx: idx,
            timestamp: ts.clone(),
            act_lit,
            psi: Bool::from_bool(true),
            anchor_lit: Some(h_lit),
            alpha_ast: Some(alpha_ast),
            beta_ast: Some(beta_ast),
        });
        self.since_raw_slots.push_back(SinceRawSlot {
            snap: snap.clone(),
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            has_ex_adom: curr_has_ex_adom,
        });

        // Step 3: Valid-anchor disjunction via assumption literal (respects delayed activation 0 ∉ I)
        let valid_anchors: Vec<Bool> = self
            .active_queue
            .iter()
            .filter_map(|slot| {
                let dt = ts.sub(&slot.timestamp);
                if iv.contains(&dt) {
                    slot.anchor_lit.clone()
                } else {
                    None
                }
            })
            .collect();

        let step_lit = Bool::new_const(format!("since_step_{idx}"));
        match self.config.mode {
            Z3Mode::IncQf => {
                self.solver.assert(step_lit.implies(&bool_or(&valid_anchors)));
            }
            Z3Mode::IncQe => {
                let mut conj = Vec::new();
                for k in 0..self.active_queue.len() {
                    let slot_k = &self.active_queue[k];
                    if let (Some(h_k), Some(beta_k)) = (&slot_k.anchor_lit, &slot_k.beta_ast) {
                        conj.push(slot_k.act_lit.implies(&h_k.implies(beta_k)));
                    }
                    if let Some(alpha_k) = &slot_k.alpha_ast {
                        for j in 0..k {
                            if let Some(h_j) = &self.active_queue[j].anchor_lit {
                                conj.push(slot_k.act_lit.implies(&h_j.implies(alpha_k)));
                            }
                        }
                    }
                }
                conj.push(bool_or(&valid_anchors));
                let q = exists_const(&[&self.skolem_z], &[], &bool_and(&conj));
                self.solver.assert(step_lit.implies(&q));
            }
        }
        let mut assumptions: Vec<Bool> =
            self.active_queue.iter().map(|s| s.act_lit.clone()).collect();
        assumptions.push(step_lit.clone());

        let res = self.solver.check_assumptions(&assumptions);
        let verdict = classify_sat_result(&self.solver, res);
        self.solver.assert(step_lit.not());
        self.retired_count += 1;

        // Step 4: Amortized periodic rebuild
        self.maybe_periodic_rebuild(true)?;

        self.metrics
            .record_event(t0.elapsed().as_nanos(), verdict.is_timeout_or_unknown());
        Ok(verdict)
    }

    /// Checked variant of [`step_core_at`](Self::step_core_at) rejecting cross-API reuse,
    /// invalid/out-of-range trace anchors, out-of-order timestamps, malformed rationals, and
    /// event-ID overflow cleanly with zero mutation to monitor state, solver, or metrics.
    fn step_core_at_prevalidated(
        &mut self,
        f: &CoreFormula,
        trace: &IndexedTrace,
        i: usize,
        env: &[ExactRat],
        past_horizon_iv: Option<&Interval>,
        t0: Instant,
    ) -> Result<StepVerdict, String> {
        let skolemize = self.config.mode == Z3Mode::IncQf;
        let (_sk, psi) = core_formula_to_z3_ast_prevalidated(f, trace, i, env, skolemize)?;
        let ts = trace.ts()[i].clone();
        let next_id = self
            .next_event_id
            .checked_add(1)
            .ok_or_else(|| "event id overflow in step_core_at".to_string())?;
        let worst_cap = self
            .active_queue
            .len()
            .checked_add(1)
            .ok_or_else(|| "active_queue overflow in step_core_at".to_string())?
            .max(self.config.min_rebuild_cap);
        let _ = self.checked_rebuild_threshold(worst_cap)?;
        let idx = self.next_event_id;
        let act_lit = Bool::new_const(format!("act_{idx}"));
        let q_lit = Bool::new_const(format!("q_{idx}"));
        let slot_psi = Bool::from_bool(true);

        if self.committed_mode.is_none() {
            self.committed_mode = Some(MonitorApiKind::CoreTrace);
        }
        self.next_event_id = next_id;
        self.last_ts = Some(ts.clone());

        if let Some(horizon_iv) = past_horizon_iv {
            self.retire_expired(&ts, horizon_iv);
        }

        self.solver.assert(act_lit.implies(&slot_psi));
        self.active_queue.push_back(WindowSlot {
            event_idx: idx,
            timestamp: ts,
            act_lit,
            psi: slot_psi,
            anchor_lit: None,
            alpha_ast: None,
            beta_ast: None,
        });

        self.solver.assert(q_lit.implies(&psi));

        let mut assumptions: Vec<Bool> =
            self.active_queue.iter().map(|s| s.act_lit.clone()).collect();
        assumptions.push(q_lit.clone());

        let res = self.solver.check_assumptions(&assumptions);
        let verdict = classify_sat_result(&self.solver, res);
        self.solver.assert(q_lit.not());
        self.retired_count += 1;

        self.maybe_periodic_rebuild(false)?;

        self.metrics
            .record_event(t0.elapsed().as_nanos(), verdict.is_timeout_or_unknown());
        Ok(verdict)
    }

    pub fn try_step_core_at(
        &mut self,
        f: &CoreFormula,
        trace: &IndexedTrace,
        i: usize,
        env: &[ExactRat],
    ) -> Result<StepVerdict, String> {
        let t0 = Instant::now();
        // Atomic pre-validation BEFORE mutating `committed_mode`, `next_event_id`, `last_ts`,
        // `active_queue`, `solver`, or `metrics`.
        if let Some(prev_mode) = self.committed_mode {
            if prev_mode != MonitorApiKind::CoreTrace {
                return Err(
                    "IncrementalZ3Monitor cannot mix step_core_at with another step API"
                        .to_string(),
                );
            }
        }
        if i >= trace.ts().len() || i >= trace.snapshots().len() || !trace.is_wf() {
            return Err("invalid or out-of-range trace anchor in step_core_at".to_string());
        }
        if !env.iter().all(exact_rat_is_wf)
            || !core_formula_rationals_wf(f)
            || !core_formula_is_valid_in_env(f, env.len())
        {
            return Err("non-well-formed rational or out-of-bounds variable in step_core_at".to_string());
        }
        if let Some(prev) = &self.last_ts {
            if trace.ts()[i].lt_rat(prev) {
                return Err("out-of-order timestamp in step_core_at".to_string());
            }
        }
        let _ = self
            .next_event_id
            .checked_add(1)
            .ok_or_else(|| "event id overflow in step_core_at".to_string())?;
        let past_horizon_iv = f.horizon().past.map(|past_h| Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(past_h),
            left_open: false,
            right_open: false,
        });
        self.step_core_at_prevalidated(f, trace, i, env, past_horizon_iv.as_ref(), t0)
    }

    /// Batch-evaluates a `CoreFormula` across all anchors `0..trace.ts().len()`,
    /// running `trace.is_wf()` and formula/env validation ONCE upfront.
    pub fn try_eval_core_trace(
        &mut self,
        f: &CoreFormula,
        trace: &IndexedTrace,
        env: &[ExactRat],
    ) -> Result<Vec<StepVerdict>, String> {
        if let Some(prev_mode) = self.committed_mode {
            if prev_mode != MonitorApiKind::CoreTrace {
                return Err(
                    "IncrementalZ3Monitor cannot mix try_eval_core_trace with another step API"
                        .to_string(),
                );
            }
        }
        if !trace.is_wf() || trace.ts().len() != trace.snapshots().len() {
            return Err("invalid or non-well-formed IndexedTrace in try_eval_core_trace".to_string());
        }
        if !env.iter().all(exact_rat_is_wf)
            || !core_formula_rationals_wf(f)
            || !core_formula_is_valid_in_env(f, env.len())
        {
            return Err(
                "non-well-formed rational or out-of-bounds variable in try_eval_core_trace"
                    .to_string(),
            );
        }
        let n = trace.ts().len();
        if let Some(prev) = &self.last_ts {
            if let Some(first_ts) = trace.ts().first() {
                if first_ts.lt_rat(prev) {
                    return Err("out-of-order timestamp in try_eval_core_trace".to_string());
                }
            }
        }
        let _ = self
            .next_event_id
            .checked_add(n)
            .ok_or_else(|| "event id overflow in try_eval_core_trace".to_string())?;
        let max_cap = self
            .active_queue
            .len()
            .checked_add(n)
            .ok_or_else(|| "active_queue overflow in try_eval_core_trace".to_string())?
            .max(self.config.min_rebuild_cap);
        let _ = self.checked_rebuild_threshold(max_cap)?;
        self.config.validate(max_cap)?;
        if (trace.base_idx() as u128).checked_add(n as u128).is_none() {
            return Err("trace global index overflow in try_eval_core_trace".to_string());
        }
        let past_horizon_iv = f.horizon().past.map(|past_h| Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(past_h),
            left_open: false,
            right_open: false,
        });
        let mut verdicts = Vec::with_capacity(n);
        for i in 0..n {
            let t0 = Instant::now();
            verdicts.push(self.step_core_at_prevalidated(
                f,
                trace,
                i,
                env,
                past_horizon_iv.as_ref(),
                t0,
            )?);
        }
        Ok(verdicts)
    }

    /// Evaluates a `CoreFormula` at trace index `i` using horizon-bounded FIFO window retention
    /// and per-step assumption literals (no `retire_all_active`, no `push`/`pop`).
    /// Returns `StepVerdict::Unknown` without modifying state or metrics when pre-validation fails.
    pub fn step_core_at(
        &mut self,
        f: &CoreFormula,
        trace: &IndexedTrace,
        i: usize,
        env: &[ExactRat],
    ) -> StepVerdict {
        self.try_step_core_at(f, trace, i, env)
            .unwrap_or(StepVerdict::Unknown)
    }

    fn step_int_at_prevalidated(
        &mut self,
        f: &IntFormula,
        trace: &IntIndexedTrace,
        i: usize,
        env: &[ExactInt],
        past_horizon_iv: Option<&Interval>,
        t0: Instant,
    ) -> Result<StepVerdict, String> {
        let skolemize = self.config.mode == Z3Mode::IncQf;
        let (_sk, psi) = int_formula_to_z3_ast_prevalidated(f, trace, i, env, skolemize)?;
        let ts = trace.ts()[i].clone();
        let next_id = self
            .next_event_id
            .checked_add(1)
            .ok_or_else(|| "event id overflow in step_int_at".to_string())?;
        let worst_cap = self
            .active_queue
            .len()
            .checked_add(1)
            .ok_or_else(|| "active_queue overflow in step_int_at".to_string())?
            .max(self.config.min_rebuild_cap);
        let _ = self.checked_rebuild_threshold(worst_cap)?;
        let idx = self.next_event_id;
        let act_lit = Bool::new_const(format!("act_{idx}"));
        let q_lit = Bool::new_const(format!("q_{idx}"));
        let slot_psi = Bool::from_bool(true);

        if self.committed_mode.is_none() {
            self.committed_mode = Some(MonitorApiKind::IntTrace);
        }
        self.next_event_id = next_id;
        self.last_ts = Some(ts.clone());

        if let Some(horizon_iv) = past_horizon_iv {
            self.retire_expired(&ts, horizon_iv);
        }

        self.solver.assert(act_lit.implies(&slot_psi));
        self.active_queue.push_back(WindowSlot {
            event_idx: idx,
            timestamp: ts,
            act_lit,
            psi: slot_psi,
            anchor_lit: None,
            alpha_ast: None,
            beta_ast: None,
        });

        self.solver.assert(q_lit.implies(&psi));

        let mut assumptions: Vec<Bool> =
            self.active_queue.iter().map(|s| s.act_lit.clone()).collect();
        assumptions.push(q_lit.clone());

        let res = self.solver.check_assumptions(&assumptions);
        let verdict = classify_sat_result(&self.solver, res);
        self.solver.assert(q_lit.not());
        self.retired_count += 1;

        self.maybe_periodic_rebuild(false)?;

        self.metrics
            .record_event(t0.elapsed().as_nanos(), verdict.is_timeout_or_unknown());
        Ok(verdict)
    }

    /// Checked variant of [`step_int_at`](Self::step_int_at) rejecting cross-API reuse,
    /// invalid/out-of-range trace anchors, out-of-order timestamps, malformed intervals, and
    /// event-ID overflow cleanly with zero mutation to monitor state, solver, or metrics.
    pub fn try_step_int_at(
        &mut self,
        f: &IntFormula,
        trace: &IntIndexedTrace,
        i: usize,
        env: &[ExactInt],
    ) -> Result<StepVerdict, String> {
        let t0 = Instant::now();
        // Atomic pre-validation BEFORE mutating `committed_mode`, `next_event_id`, `last_ts`,
        // `active_queue`, `solver`, or `metrics`.
        if let Some(prev_mode) = self.committed_mode {
            if prev_mode != MonitorApiKind::IntTrace {
                return Err(
                    "IncrementalZ3Monitor cannot mix step_int_at with another step API".to_string(),
                );
            }
        }
        if i >= trace.ts().len() || i >= trace.snapshots().len() || !trace.is_wf() {
            return Err("invalid or out-of-range trace anchor in step_int_at".to_string());
        }
        if !f.all_moduli_valid() || !int_formula_is_valid_in_env(f, env.len()) {
            return Err(
                "invalid modulus, interval, or out-of-bounds variable in step_int_at".to_string(),
            );
        }
        if let Some(prev) = &self.last_ts {
            if trace.ts()[i].lt_rat(prev) {
                return Err("out-of-order timestamp in step_int_at".to_string());
            }
        }
        let _ = self
            .next_event_id
            .checked_add(1)
            .ok_or_else(|| "event id overflow in step_int_at".to_string())?;
        let past_horizon_iv = f.horizon().past.map(|past_h| Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(past_h),
            left_open: false,
            right_open: false,
        });
        self.step_int_at_prevalidated(f, trace, i, env, past_horizon_iv.as_ref(), t0)
    }

    /// Batch-evaluates an `IntFormula` across all anchors `0..trace.ts().len()`,
    /// running `trace.is_wf()` and formula/env validation ONCE upfront.
    pub fn try_eval_int_trace(
        &mut self,
        f: &IntFormula,
        trace: &IntIndexedTrace,
        env: &[ExactInt],
    ) -> Result<Vec<StepVerdict>, String> {
        if let Some(prev_mode) = self.committed_mode {
            if prev_mode != MonitorApiKind::IntTrace {
                return Err(
                    "IncrementalZ3Monitor cannot mix try_eval_int_trace with another step API"
                        .to_string(),
                );
            }
        }
        if !trace.is_wf() || trace.ts().len() != trace.snapshots().len() {
            return Err("invalid or non-well-formed IntIndexedTrace in try_eval_int_trace".to_string());
        }
        if !f.all_moduli_valid() || !int_formula_is_valid_in_env(f, env.len()) {
            return Err(
                "invalid modulus, interval, or out-of-bounds variable in try_eval_int_trace"
                    .to_string(),
            );
        }
        let n = trace.ts().len();
        if let Some(prev) = &self.last_ts {
            if let Some(first_ts) = trace.ts().first() {
                if first_ts.lt_rat(prev) {
                    return Err("out-of-order timestamp in try_eval_int_trace".to_string());
                }
            }
        }
        let _ = self
            .next_event_id
            .checked_add(n)
            .ok_or_else(|| "event id overflow in try_eval_int_trace".to_string())?;
        let max_cap = self
            .active_queue
            .len()
            .checked_add(n)
            .ok_or_else(|| "active_queue overflow in try_eval_int_trace".to_string())?
            .max(self.config.min_rebuild_cap);
        let _ = self.checked_rebuild_threshold(max_cap)?;
        self.config.validate(max_cap)?;
        if (trace.base_idx() as u128).checked_add(n as u128).is_none() {
            return Err("trace global index overflow in try_eval_int_trace".to_string());
        }
        let past_horizon_iv = f.horizon().past.map(|past_h| Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(past_h),
            left_open: false,
            right_open: false,
        });
        let mut verdicts = Vec::with_capacity(n);
        for i in 0..n {
            let t0 = Instant::now();
            verdicts.push(self.step_int_at_prevalidated(
                f,
                trace,
                i,
                env,
                past_horizon_iv.as_ref(),
                t0,
            )?);
        }
        Ok(verdicts)
    }

    /// Evaluates an `IntFormula` at trace index `i` using horizon-bounded FIFO window retention
    /// and per-step assumption literals (no `retire_all_active`, no `push`/`pop`).
    /// Returns `StepVerdict::Unknown` without modifying state or metrics when pre-validation fails.
    pub fn step_int_at(
        &mut self,
        f: &IntFormula,
        trace: &IntIndexedTrace,
        i: usize,
        env: &[ExactInt],
    ) -> StepVerdict {
        self.try_step_int_at(f, trace, i, env)
            .unwrap_or(StepVerdict::Unknown)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Z3Logic;
    use crv_core::rqc::LowerBound;
    use crv_core::{CmpOp, Poly};

    fn mode_cfg(mode: Z3Mode) -> Z3BaselineConfig {
        Z3BaselineConfig {
            mode,
            logic: if mode == Z3Mode::IncQf {
                Z3Logic::QfLra
            } else {
                Z3Logic::Lra
            },
            rebuild_factor: 2,
            min_rebuild_cap: 4,
            timeout_ms: 2000,
        }
    }

    #[test]
    fn monitor_next_event_id_overflow_precheck_atomic_no_pollution() {
        let iv = Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(5)),
            left_open: false,
            right_open: false,
        };
        let ge_10 = HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::from_i64(10),
                strict: false,
            }],
            uppers: vec![],
            excluded: vec![],
        };
        let true_atom = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::constant(ExactRat::zero()),
            rhs: Poly::constant(ExactRat::zero()),
        });
        let snap = Snapshot::new();

        for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
            // 1. step_helly_event at usize::MAX must return Err with zero state mutation
            let mut helly_mon = IncrementalZ3Monitor::new(mode_cfg(mode));
            assert_eq!(
                helly_mon.step_helly_event(ExactRat::from_i64(0), &iv, &ge_10),
                Ok(StepVerdict::Sat)
            );
            helly_mon.set_next_event_id_for_test(usize::MAX);
            let active_before = helly_mon.active_len();
            let retired_before = helly_mon.retired_count();
            let total_before = helly_mon.recorder().total_events;

            let err = helly_mon
                .step_helly_event(ExactRat::from_i64(10), &iv, &ge_10)
                .expect_err("usize::MAX event id must fail before state mutation");
            assert!(err.contains("event id overflow"));
            assert_eq!(helly_mon.next_event_id(), usize::MAX);
            assert_eq!(helly_mon.active_len(), active_before);
            assert_eq!(helly_mon.retired_count(), retired_before);
            assert_eq!(helly_mon.recorder().total_events, total_before);

            // 2. step_since_shared at usize::MAX must return Err with zero state mutation
            let mut since_mon = IncrementalZ3Monitor::new(mode_cfg(mode));
            assert_eq!(
                since_mon.step_since_shared(
                    ExactRat::zero(),
                    &iv,
                    &true_atom,
                    &true_atom,
                    &snap,
                    &[],
                    &[],
                ),
                Ok(StepVerdict::Sat)
            );
            since_mon.set_next_event_id_for_test(usize::MAX);
            let active_before = since_mon.active_len();
            let retired_before = since_mon.retired_count();
            let total_before = since_mon.recorder().total_events;

            let err = since_mon
                .step_since_shared(
                    ExactRat::from_i64(10),
                    &iv,
                    &true_atom,
                    &true_atom,
                    &snap,
                    &[],
                    &[],
                )
                .expect_err("usize::MAX event id must fail before state mutation");
            assert!(err.contains("event id overflow"));
            assert_eq!(since_mon.next_event_id(), usize::MAX);
            assert_eq!(since_mon.active_len(), active_before);
            assert_eq!(since_mon.retired_count(), retired_before);
            assert_eq!(since_mon.recorder().total_events, total_before);

            // 3. step_core_at at usize::MAX returns Unknown without panic/wrap or mutating active_queue
            let trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![snap.clone()], 0)
                .expect("valid trace");
            let mut core_mon = IncrementalZ3Monitor::new(mode_cfg(mode));
            core_mon.set_next_event_id_for_test(usize::MAX);
            assert_eq!(
                core_mon.step_core_at(&true_atom, &trace, 0, &[]),
                StepVerdict::Unknown
            );
            assert_eq!(core_mon.next_event_id(), usize::MAX);
            assert_eq!(core_mon.active_len(), 0);
            assert_eq!(core_mon.retired_count(), 0);
        }
    }
}
