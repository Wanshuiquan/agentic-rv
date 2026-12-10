//! Incremental sliding-window state machines and Verus-verified primitives for `crv-dogwood`
//! (`algorithm/08-incremental-online-extensions.md` §3–§5, `CrvBlock1/DogwoodIncremental.lean`).
//!
//! Includes:
//! - Natively Verus-verified `clamp_exact_int_to_i64`, `[M-8]` unclamped running-sum proof,
//!   and `O(1)` `PrevSlot` (`step_verified`);
//! - `ExactSumWindow`, `ExactCountWindow`, `DedupCountWindow`, and `DedupSumWindow`;
//! - Static fragment compiler (`compile_incremental_plan`) and per-partition stateful
//!   evaluator (`PartitionLeafEngine` / `DogwoodIncrementalNode`) with lossless fallback.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use vstd::prelude::*;

use crv_core::int_num::ExactInt;

use crate::eval::{
    Agg, Arith, Cmp, DogwoodEvent, DogwoodFormula, Predicate, Term, bare_var, direct_predicate,
    eval_bool, eval_comparison, validate_formula_field_paths, validate_term_field_paths,
};
#[cfg(verus_keep_ghost)]
use crate::value::clamp_i64_spec;
use crate::value::{
    DogwoodValue, Env, Row, arith_saturate_i64, clamp_i128_to_i64, distinct_rows, drop_var,
    join_rows, lookup, overlay,
};

verus! {

fn extract_u16_limb(limb: &ExactInt) -> (res: i128)
    requires
        0 <= limb.view_int() && limb.view_int() < 65_536,
    ensures
        res as int == limb.view_int(),
{
    match limb.try_to_usize() {
        Some(u) => u as i128,
        None => {
            proof {
                assert(false);
            }
            0
        }
    }
}

/// Clamp an arbitrary-precision `ExactInt` strictly at the output boundary to `[i64::MIN, i64::MAX]`
/// (`[M-8]`, `CRV.Dogwood.clampI64`).
pub fn clamp_exact_int_to_i64(val: &ExactInt) -> (res: i64)
    ensures
        res as int == clamp_i64_spec(val.view_int()),
{
    match val {
        ExactInt::Small(v) => clamp_i128_to_i64(*v),
        ExactInt::Big(_) => {
            let min_i = ExactInt::from_i64(i64::MIN);
            if val.le_int(&min_i) {
                return i64::MIN;
            }
            let max_i = ExactInt::from_i64(i64::MAX);
            if max_i.le_int(val) {
                return i64::MAX;
            }
            // Here `i64::MIN < val < i64::MAX`, so `diff = val - i64::MIN` satisfies `1 <= diff < 2^64 - 1`.
            let diff = val.sub(&min_i);
            let base = ExactInt::from_usize(65_536);
            let (q0, d0_int) = diff.div_rem_euclid_pos(&base);
            let (q1, d1_int) = q0.div_rem_euclid_pos(&base);
            let (d3_int, d2_int) = q1.div_rem_euclid_pos(&base);
            let d0 = extract_u16_limb(&d0_int);
            let d1 = extract_u16_limb(&d1_int);
            let d2 = extract_u16_limb(&d2_int);
            let d3 = extract_u16_limb(&d3_int);
            let reconstructed: i128 = d0
                + d1 * 65_536
                + d2 * 4_294_967_296
                + d3 * 281_474_976_710_656
                + (i64::MIN as i128);
            reconstructed as i64
        }
    }
}

/// `[M-8]` Exact algebraic recovery proof: maintaining an unclamped running sum guarantees that
/// subtracting an expiring `head` recovers `tail_sum` cleanly (whereas premature clamping loses it).
pub proof fn lemma_unclamped_running_sum_immune_to_saturation(head: int, tail_sum: int)
    ensures
        (head + tail_sum) - head == tail_sum,
        clamp_i64_spec((head + tail_sum) - head) == clamp_i64_spec(tail_sum),
{
}

/// Concrete `[M-8]` counterexample showing premature internal clamping corrupts window expiry
/// (`CrvBlock1/DogwoodIncremental.lean:154-165`).
pub proof fn lemma_internal_clamp_unsound_counterexample()
    ensures
        ({
            let head = (i64::MAX as int) - 5;
            let tail_sum: int = 100;
            let faulty = clamp_i64_spec(clamp_i64_spec(head + tail_sum) - head);
            let exact = clamp_i64_spec((head + tail_sum) - head);
            faulty == 5 && exact == 100 && faulty != exact
        }),
{
}

pub open spec fn sat_delta_spec(now_ts: int, prev_ts: int) -> int {
    clamp_i64_spec(now_ts - prev_ts)
}

pub open spec fn prev_within_spec(now_ts: int, prev_ts: int, window_secs: int) -> bool {
    let delta = sat_delta_spec(now_ts, prev_ts);
    0 <= delta && delta <= window_secs
}

/// Worst-case `O(1)` online state slot for `Previous(W, phi)` (`algorithm/08` §3.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct PrevSlot {
    prev_ts: Option<i64>,
    prev_val: bool,
}

impl PrevSlot {
    pub closed spec fn prev_ts_spec(&self) -> Option<i64> {
        self.prev_ts
    }

    pub closed spec fn prev_val_spec(&self) -> bool {
        self.prev_val
    }

    pub fn prev_ts(&self) -> (res: Option<i64>)
        ensures
            res == self.prev_ts_spec(),
    {
        self.prev_ts
    }

    pub fn prev_val(&self) -> (res: bool)
        ensures
            res == self.prev_val_spec(),
    {
        self.prev_val
    }

    pub fn new() -> (res: Self)
        ensures
            res.prev_ts_spec().is_none(),
            !res.prev_val_spec(),
    {
        PrevSlot {
            prev_ts: None,
            prev_val: false,
        }
    }

    /// Advance `PrevSlot` by one monotone event (`0 <= now_ts.saturating_sub(prev_ts) <= window_secs`,
    /// matching `eval::within` saturating semantics on `i64` timestamps).
    pub fn step_verified(&mut self, now_ts: i64, curr_val: bool, window_secs: i64) -> (ans: bool)
        requires
            match old(self).prev_ts_spec() {
                Some(pts) => pts <= now_ts,
                None => true,
            },
        ensures
            final(self).prev_ts_spec() == Some(now_ts),
            final(self).prev_val_spec() == curr_val,
            ans <==> match old(self).prev_ts_spec() {
                Some(pts) => {
                    old(self).prev_val_spec()
                        && prev_within_spec(now_ts as int, pts as int, window_secs as int)
                }
                None => false,
            },
    {
        let ans = match self.prev_ts {
            None => false,
            Some(pts) => {
                let diff: i128 = (now_ts as i128) - (pts as i128);
                let delta: i64 = clamp_i128_to_i64(diff);
                self.prev_val && 0 <= delta && delta <= window_secs
            }
        };
        self.prev_ts = Some(now_ts);
        self.prev_val = curr_val;
        ans
    }
}

} // verus!

impl Default for PrevSlot {
    fn default() -> Self {
        Self::new()
    }
}

/// Incremental sliding-window exact sum retaining an unclamped `ExactInt` accumulator internally
/// and clamping solely via `clamp_exact_int_to_i64` at output (`[M-8]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExactSumWindow {
    window_secs: i64,
    fifo: VecDeque<(i64, ExactInt)>,
    running_sum: ExactInt,
}

impl ExactSumWindow {
    pub fn new(window_secs: i64) -> Option<Self> {
        if window_secs < 0 {
            return None;
        }
        Some(Self {
            window_secs,
            fifo: VecDeque::new(),
            running_sum: ExactInt::zero(),
        })
    }

    pub fn window_secs(&self) -> i64 {
        self.window_secs
    }

    pub fn clear(&mut self) {
        self.fifo.clear();
        self.running_sum = ExactInt::zero();
    }

    pub fn evict_expired(&mut self, now_ts: i64) {
        let cutoff = (now_ts as i128) - (self.window_secs as i128);
        while let Some(&(front_ts, _)) = self.fifo.front() {
            if (front_ts as i128) < cutoff {
                if let Some((_, old_val)) = self.fifo.pop_front() {
                    self.running_sum = self.running_sum.sub(&old_val);
                }
            } else {
                break;
            }
        }
    }

    pub fn step(&mut self, now_ts: i64, val: Option<ExactInt>) -> i64 {
        self.evict_expired(now_ts);
        if let Some(v) = val {
            self.running_sum = self.running_sum.add(&v);
            self.fifo.push_back((now_ts, v));
        }
        self.output_clamped()
    }

    pub fn output_clamped(&self) -> i64 {
        clamp_exact_int_to_i64(&self.running_sum)
    }

    pub fn running_sum(&self) -> &ExactInt {
        &self.running_sum
    }

    pub fn active_len(&self) -> usize {
        self.fifo.len()
    }
}

/// `O(1)`-amortized sliding-window event counter for `Tp`-pinned unique events.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExactCountWindow {
    window_secs: i64,
    fifo: VecDeque<i64>,
}

impl ExactCountWindow {
    pub fn new(window_secs: i64) -> Option<Self> {
        if window_secs < 0 {
            return None;
        }
        Some(Self {
            window_secs,
            fifo: VecDeque::new(),
        })
    }

    pub fn window_secs(&self) -> i64 {
        self.window_secs
    }

    pub fn clear(&mut self) {
        self.fifo.clear();
    }

    pub fn evict_expired(&mut self, now_ts: i64) {
        let cutoff = (now_ts as i128) - (self.window_secs as i128);
        while let Some(&front_ts) = self.fifo.front() {
            if (front_ts as i128) < cutoff {
                let _ = self.fifo.pop_front();
            } else {
                break;
            }
        }
    }

    pub fn step(&mut self, now_ts: i64, present: bool) -> i64 {
        self.evict_expired(now_ts);
        if present {
            self.fifo.push_back(now_ts);
        }
        self.output_clamped()
    }

    pub fn output_clamped(&self) -> i64 {
        clamp_exact_int_to_i64(&ExactInt::from_usize(self.fifo.len()))
    }

    pub fn active_len(&self) -> usize {
        self.fifo.len()
    }
}

/// Length-framed canonical projection key matching `project_dedup` (`rows_eq` / `dom_eq`) semantics.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DedupKey(pub String);

impl DedupKey {
    /// Encode `row` projected onto `for_vars` using injective length-prefixed framing.
    pub fn from_projected_row(for_vars: &[String], row: &Row) -> Self {
        let mut encoded = String::new();
        for var in for_vars {
            if let Some(val) = lookup(row, var) {
                let canon = val.canonicalize();
                let _ = write!(encoded, "{}:{}{}:{}", var.len(), var, canon.len(), canon);
            }
        }
        Self(encoded)
    }
}

/// Reference-counted sliding-window distinct key counter (`CrvBlock1/DogwoodIncremental.lean`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DedupCountWindow {
    window_secs: i64,
    fifo: VecDeque<(i64, DedupKey)>,
    counts: BTreeMap<DedupKey, usize>,
    distinct_count: usize,
}

impl DedupCountWindow {
    pub fn new(window_secs: i64) -> Option<Self> {
        if window_secs < 0 {
            return None;
        }
        Some(Self {
            window_secs,
            fifo: VecDeque::new(),
            counts: BTreeMap::new(),
            distinct_count: 0,
        })
    }

    pub fn window_secs(&self) -> i64 {
        self.window_secs
    }

    pub fn clear(&mut self) {
        self.fifo.clear();
        self.counts.clear();
        self.distinct_count = 0;
    }

    pub fn evict_expired(&mut self, now_ts: i64) {
        let cutoff = (now_ts as i128) - (self.window_secs as i128);
        while let Some((front_ts, _)) = self.fifo.front() {
            if (*front_ts as i128) < cutoff {
                if let Some((_, key)) = self.fifo.pop_front() {
                    if let Some(cnt) = self.counts.get_mut(&key) {
                        if *cnt <= 1 {
                            self.counts.remove(&key);
                            self.distinct_count -= 1;
                        } else {
                            *cnt -= 1;
                        }
                    }
                }
            } else {
                break;
            }
        }
    }

    pub fn step_batch<I>(&mut self, now_ts: i64, keys: I) -> i64
    where
        I: IntoIterator<Item = DedupKey>,
    {
        self.evict_expired(now_ts);
        for key in keys {
            match self.counts.get_mut(&key) {
                Some(cnt) => {
                    *cnt += 1;
                }
                None => {
                    self.counts.insert(key.clone(), 1);
                    self.distinct_count += 1;
                }
            }
            self.fifo.push_back((now_ts, key));
        }
        self.output_clamped()
    }

    pub fn step(&mut self, now_ts: i64, key: Option<DedupKey>) -> i64 {
        self.step_batch(now_ts, key)
    }

    pub fn distinct_count(&self) -> usize {
        self.distinct_count
    }

    pub fn output_clamped(&self) -> i64 {
        clamp_exact_int_to_i64(&ExactInt::from_usize(self.distinct_count))
    }

    pub fn active_len(&self) -> usize {
        self.fifo.len()
    }
}

/// Reference-counted sliding-window deduplicated sum (`CrvBlock1/DogwoodIncremental.lean`, `[M-8]`).
///
/// Assumes each `DedupKey` uniquely determines its column weight (`col ∈ for_vars`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DedupSumWindow {
    window_secs: i64,
    fifo: VecDeque<(i64, DedupKey)>,
    counts: BTreeMap<DedupKey, (usize, ExactInt)>,
    running_sum: ExactInt,
}

impl DedupSumWindow {
    pub fn new(window_secs: i64) -> Option<Self> {
        if window_secs < 0 {
            return None;
        }
        Some(Self {
            window_secs,
            fifo: VecDeque::new(),
            counts: BTreeMap::new(),
            running_sum: ExactInt::zero(),
        })
    }

    pub fn window_secs(&self) -> i64 {
        self.window_secs
    }

    pub fn clear(&mut self) {
        self.fifo.clear();
        self.counts.clear();
        self.running_sum = ExactInt::zero();
    }

    pub fn evict_expired(&mut self, now_ts: i64) {
        let cutoff = (now_ts as i128) - (self.window_secs as i128);
        while let Some((front_ts, _)) = self.fifo.front() {
            if (*front_ts as i128) < cutoff {
                if let Some((_, key)) = self.fifo.pop_front() {
                    let remove_weight = match self.counts.get_mut(&key) {
                        Some((cnt, weight)) => {
                            if *cnt <= 1 {
                                Some(weight.clone_int())
                            } else {
                                *cnt -= 1;
                                None
                            }
                        }
                        None => None,
                    };
                    if let Some(weight) = remove_weight {
                        self.counts.remove(&key);
                        self.running_sum = self.running_sum.sub(&weight);
                    }
                }
            } else {
                break;
            }
        }
    }

    pub fn step_batch<I>(&mut self, now_ts: i64, items: I) -> i64
    where
        I: IntoIterator<Item = (DedupKey, ExactInt)>,
    {
        self.evict_expired(now_ts);
        for (key, weight) in items {
            match self.counts.get_mut(&key) {
                Some((cnt, _)) => {
                    *cnt += 1;
                }
                None => {
                    self.running_sum = self.running_sum.add(&weight);
                    self.counts.insert(key.clone(), (1, weight));
                }
            }
            self.fifo.push_back((now_ts, key));
        }
        self.output_clamped()
    }

    pub fn step(&mut self, now_ts: i64, item: Option<(DedupKey, ExactInt)>) -> i64 {
        self.step_batch(now_ts, item)
    }

    pub fn output_clamped(&self) -> i64 {
        clamp_exact_int_to_i64(&self.running_sum)
    }

    pub fn running_sum(&self) -> &ExactInt {
        &self.running_sum
    }

    pub fn distinct_count(&self) -> usize {
        self.counts.len()
    }

    pub fn active_len(&self) -> usize {
        self.fifo.len()
    }
}

// ---------------------------------------------------------------------------
// Static fragment analyzer (`compile_incremental_plan`) & runtime tree
// ---------------------------------------------------------------------------

fn free_vars_collect_set<'a>(
    init_term: Option<&'a Term>,
    init_formula: Option<&'a DogwoodFormula>,
    out: &mut BTreeSet<String>,
) {
    enum FvOp<'a> {
        Term(&'a Term),
        Formula(&'a DogwoodFormula),
        FilterAdded { start: usize, bound: &'a [String] },
    }
    let mut collected: Vec<String> = Vec::new();
    let mut ops = Vec::new();
    if let Some(t) = init_term {
        ops.push(FvOp::Term(t));
    }
    if let Some(f) = init_formula {
        ops.push(FvOp::Formula(f));
    }
    while let Some(op) = ops.pop() {
        match op {
            FvOp::Term(t) => match t {
                Term::Var(x) => collected.push(x.clone()),
                Term::Lit(_) | Term::Wildcard | Term::ContextField(_) | Term::ScopeField(_) => {}
                Term::Array(items) => {
                    for item in items.iter().rev() {
                        ops.push(FvOp::Term(item));
                    }
                }
                Term::Arith { left, right, .. } => {
                    ops.push(FvOp::Term(right));
                    ops.push(FvOp::Term(left));
                }
                Term::Agg { for_vars, body, .. } => {
                    ops.push(FvOp::FilterAdded {
                        start: collected.len(),
                        bound: for_vars,
                    });
                    ops.push(FvOp::Formula(body));
                }
            },
            FvOp::Formula(f) => match f {
                DogwoodFormula::Predicate(p) => {
                    for (_, term) in p.args.iter().rev() {
                        ops.push(FvOp::Term(term));
                    }
                }
                DogwoodFormula::Tp(x) => collected.push(x.clone()),
                DogwoodFormula::And(l, r)
                | DogwoodFormula::Or(l, r)
                | DogwoodFormula::Since(_, l, r) => {
                    ops.push(FvOp::Formula(r));
                    ops.push(FvOp::Formula(l));
                }
                DogwoodFormula::Not(inner)
                | DogwoodFormula::Formerly(_, inner)
                | DogwoodFormula::Previous(_, inner) => ops.push(FvOp::Formula(inner)),
                DogwoodFormula::Exists(x, body) => {
                    ops.push(FvOp::FilterAdded {
                        start: collected.len(),
                        bound: std::slice::from_ref(x),
                    });
                    ops.push(FvOp::Formula(body));
                }
                DogwoodFormula::Comparison { left, right, .. } => {
                    ops.push(FvOp::Term(right));
                    ops.push(FvOp::Term(left));
                }
            },
            FvOp::FilterAdded { start, bound } => {
                let tail = collected.split_off(start);
                for v in tail {
                    if !bound.contains(&v) {
                        collected.push(v);
                    }
                }
            }
        }
    }
    for v in collected {
        out.insert(v);
    }
}

fn is_closed_formula(f: &DogwoodFormula) -> bool {
    let mut free = BTreeSet::new();
    free_vars_collect_set(None, Some(f), &mut free);
    free.is_empty()
}

fn is_closed_term(t: &Term) -> bool {
    let mut free = BTreeSet::new();
    free_vars_collect_set(Some(t), None, &mut free);
    free.is_empty()
}

fn ast_has_context_or_scope(init_term: Option<&Term>, init_formula: Option<&DogwoodFormula>) -> bool {
    enum Node<'a> {
        Term(&'a Term),
        Formula(&'a DogwoodFormula),
    }
    let mut stack = Vec::new();
    if let Some(t) = init_term {
        stack.push(Node::Term(t));
    }
    if let Some(f) = init_formula {
        stack.push(Node::Formula(f));
    }
    while let Some(node) = stack.pop() {
        match node {
            Node::Term(t) => match t {
                Term::ContextField(_) | Term::ScopeField(_) => return true,
                Term::Var(_) | Term::Lit(_) | Term::Wildcard => {}
                Term::Array(items) => {
                    for it in items.iter().rev() {
                        stack.push(Node::Term(it));
                    }
                }
                Term::Arith { left, right, .. } => {
                    stack.push(Node::Term(right));
                    stack.push(Node::Term(left));
                }
                Term::Agg { body, .. } => stack.push(Node::Formula(body)),
            },
            Node::Formula(f) => match f {
                DogwoodFormula::Predicate(p) => {
                    for (_, t) in p.args.iter().rev() {
                        stack.push(Node::Term(t));
                    }
                }
                DogwoodFormula::Tp(_) => {}
                DogwoodFormula::And(l, r)
                | DogwoodFormula::Or(l, r)
                | DogwoodFormula::Since(_, l, r) => {
                    stack.push(Node::Formula(r));
                    stack.push(Node::Formula(l));
                }
                DogwoodFormula::Not(inner)
                | DogwoodFormula::Formerly(_, inner)
                | DogwoodFormula::Previous(_, inner)
                | DogwoodFormula::Exists(_, inner) => stack.push(Node::Formula(inner)),
                DogwoodFormula::Comparison { left, right, .. } => {
                    stack.push(Node::Term(right));
                    stack.push(Node::Term(left));
                }
            },
        }
    }
    false
}

fn formula_has_context_or_scope(f: &DogwoodFormula) -> bool {
    ast_has_context_or_scope(None, Some(f))
}

enum InstantCheck<'a> {
    PureTerm(&'a Term),
    PureFormulaNoTpExists(&'a DogwoodFormula),
    InstantRowProducer(&'a DogwoodFormula),
    SingleRowInstant(&'a DogwoodFormula),
}

fn run_instant_check(mut stack: Vec<InstantCheck<'_>>) -> bool {
    while let Some(item) = stack.pop() {
        match item {
            InstantCheck::PureTerm(t) => match t {
                Term::Var(_) | Term::Lit(_) | Term::Wildcard => {}
                Term::ContextField(_) | Term::ScopeField(_) | Term::Agg { .. } => return false,
                Term::Array(items) => {
                    for it in items.iter().rev() {
                        stack.push(InstantCheck::PureTerm(it));
                    }
                }
                Term::Arith { left, right, .. } => {
                    stack.push(InstantCheck::PureTerm(right));
                    stack.push(InstantCheck::PureTerm(left));
                }
            },
            InstantCheck::PureFormulaNoTpExists(f) => match f {
                DogwoodFormula::Predicate(p) => {
                    for (_, t) in p.args.iter().rev() {
                        stack.push(InstantCheck::PureTerm(t));
                    }
                }
                DogwoodFormula::And(l, r) | DogwoodFormula::Or(l, r) => {
                    stack.push(InstantCheck::PureFormulaNoTpExists(r));
                    stack.push(InstantCheck::PureFormulaNoTpExists(l));
                }
                DogwoodFormula::Not(inner) => {
                    stack.push(InstantCheck::PureFormulaNoTpExists(inner));
                }
                DogwoodFormula::Comparison { left, right, .. } => {
                    stack.push(InstantCheck::PureTerm(right));
                    stack.push(InstantCheck::PureTerm(left));
                }
                DogwoodFormula::Tp(_)
                | DogwoodFormula::Formerly(_, _)
                | DogwoodFormula::Previous(_, _)
                | DogwoodFormula::Since(_, _, _)
                | DogwoodFormula::Exists(_, _) => return false,
            },
            InstantCheck::InstantRowProducer(f) => match f {
                DogwoodFormula::Predicate(p) => {
                    for (_, t) in p.args.iter().rev() {
                        stack.push(InstantCheck::PureTerm(t));
                    }
                }
                DogwoodFormula::Tp(_) => {}
                DogwoodFormula::And(l, r) | DogwoodFormula::Or(l, r) => {
                    stack.push(InstantCheck::InstantRowProducer(r));
                    stack.push(InstantCheck::InstantRowProducer(l));
                }
                DogwoodFormula::Not(inner) => stack.push(InstantCheck::InstantRowProducer(inner)),
                DogwoodFormula::Comparison { left, right, .. } => {
                    stack.push(InstantCheck::PureTerm(right));
                    stack.push(InstantCheck::PureTerm(left));
                }
                DogwoodFormula::Formerly(_, _)
                | DogwoodFormula::Previous(_, _)
                | DogwoodFormula::Since(_, _, _)
                | DogwoodFormula::Exists(_, _) => return false,
            },
            InstantCheck::SingleRowInstant(f) => match f {
                DogwoodFormula::Predicate(p) => {
                    for (_, t) in p.args.iter().rev() {
                        stack.push(InstantCheck::PureTerm(t));
                    }
                }
                DogwoodFormula::Comparison { left, right, .. } => {
                    stack.push(InstantCheck::PureTerm(right));
                    stack.push(InstantCheck::PureTerm(left));
                }
                DogwoodFormula::Not(inner) => stack.push(InstantCheck::InstantRowProducer(inner)),
                DogwoodFormula::And(l, r) => {
                    stack.push(InstantCheck::SingleRowInstant(r));
                    stack.push(InstantCheck::SingleRowInstant(l));
                }
                DogwoodFormula::Tp(_)
                | DogwoodFormula::Or(_, _)
                | DogwoodFormula::Formerly(_, _)
                | DogwoodFormula::Previous(_, _)
                | DogwoodFormula::Since(_, _, _)
                | DogwoodFormula::Exists(_, _) => return false,
            },
        }
    }
    true
}

fn term_is_pure_instant(t: &Term) -> bool {
    run_instant_check(vec![InstantCheck::PureTerm(t)])
}

fn formula_is_instant_row_producer(f: &DogwoodFormula) -> bool {
    run_instant_check(vec![InstantCheck::InstantRowProducer(f)])
}

fn formula_is_single_row_instant(f: &DogwoodFormula) -> bool {
    run_instant_check(vec![InstantCheck::SingleRowInstant(f)])
}

fn formula_mentions_var(f: &DogwoodFormula, var: &str) -> bool {
    enum Node<'a> {
        Term(&'a Term),
        Formula(&'a DogwoodFormula),
    }
    let mut stack = vec![Node::Formula(f)];
    while let Some(node) = stack.pop() {
        match node {
            Node::Term(t) => match t {
                Term::Var(x) => {
                    if x == var {
                        return true;
                    }
                }
                Term::Lit(_) | Term::Wildcard | Term::ContextField(_) | Term::ScopeField(_) => {}
                Term::Array(items) => {
                    for it in items.iter().rev() {
                        stack.push(Node::Term(it));
                    }
                }
                Term::Arith { left, right, .. } => {
                    stack.push(Node::Term(right));
                    stack.push(Node::Term(left));
                }
                Term::Agg { for_vars, body, .. } => {
                    if !for_vars.iter().any(|v| v == var) {
                        stack.push(Node::Formula(body));
                    }
                }
            },
            Node::Formula(node) => match node {
                DogwoodFormula::Predicate(p) => {
                    for (_, t) in p.args.iter().rev() {
                        stack.push(Node::Term(t));
                    }
                }
                DogwoodFormula::Tp(x) => {
                    if x == var {
                        return true;
                    }
                }
                DogwoodFormula::And(l, r)
                | DogwoodFormula::Or(l, r)
                | DogwoodFormula::Since(_, l, r) => {
                    stack.push(Node::Formula(r));
                    stack.push(Node::Formula(l));
                }
                DogwoodFormula::Not(inner)
                | DogwoodFormula::Formerly(_, inner)
                | DogwoodFormula::Previous(_, inner) => stack.push(Node::Formula(inner)),
                DogwoodFormula::Exists(x, body) => {
                    if x != var {
                        stack.push(Node::Formula(body));
                    }
                }
                DogwoodFormula::Comparison { left, right, .. } => {
                    stack.push(Node::Term(right));
                    stack.push(Node::Term(left));
                }
            },
        }
    }
    false
}

fn has_unique_names(vars: &[String]) -> bool {
    let set: BTreeSet<&str> = vars.iter().map(String::as_str).collect();
    set.len() == vars.len()
}

fn split_pinned_tp<'a>(inner: &'a DogwoodFormula) -> Option<(Option<&'a DogwoodFormula>, &'a str)> {
    match inner {
        DogwoodFormula::Tp(t) => Some((None, t.as_str())),
        DogwoodFormula::And(l, r) => {
            if let DogwoodFormula::Tp(t) = r.as_ref() {
                if formula_is_single_row_instant(l) && !formula_mentions_var(l, t) {
                    return Some((Some(l.as_ref()), t.as_str()));
                }
            }
            if let DogwoodFormula::Tp(t) = l.as_ref() {
                if formula_is_single_row_instant(r) && !formula_mentions_var(r, t) {
                    return Some((Some(r.as_ref()), t.as_str()));
                }
            }
            None
        }
        _ => None,
    }
}

/// Opaque compiled aggregate-window template validated by the incremental fragment analyzer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AggWindowPlan(pub(crate) AggWindowPlanKind);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum AggWindowPlanKind {
    PinnedExactCount {
        window_secs: i64,
        base: Option<DogwoodFormula>,
    },
    PinnedExactSum {
        window_secs: i64,
        col: String,
        base: Option<DogwoodFormula>,
    },
    DedupCount {
        window_secs: i64,
        for_vars: Vec<String>,
        since_lhs: Option<DogwoodFormula>,
        producer: DogwoodFormula,
    },
    DedupSum {
        window_secs: i64,
        col: String,
        for_vars: Vec<String>,
        since_lhs: Option<DogwoodFormula>,
        producer: DogwoodFormula,
    },
}

impl AggWindowPlan {
    pub fn kind_name(&self) -> &'static str {
        match &self.0 {
            AggWindowPlanKind::PinnedExactCount { .. } => "PinnedExactCount",
            AggWindowPlanKind::PinnedExactSum { .. } => "PinnedExactSum",
            AggWindowPlanKind::DedupCount { .. } => "DedupCount",
            AggWindowPlanKind::DedupSum { .. } => "DedupSum",
        }
    }
}

/// Opaque static compiled incremental template for a closed `Term` without context/scope fields.
// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
pub struct IncrementalTermPlan(pub(crate) IncrementalTermPlanKind);

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
pub(crate) enum IncrementalTermPlanKind {
    Pure(Term),
    Arith {
        op: Arith,
        left: Box<IncrementalTermPlan>,
        right: Box<IncrementalTermPlan>,
    },
    Array(Vec<IncrementalTermPlan>),
    Agg(AggWindowPlan),
}

impl IncrementalTermPlan {
    pub fn kind_name(&self) -> &'static str {
        match &self.0 {
            IncrementalTermPlanKind::Pure(_) => "Pure",
            IncrementalTermPlanKind::Arith { .. } => "Arith",
            IncrementalTermPlanKind::Array(_) => "Array",
            IncrementalTermPlanKind::Agg(_) => "Agg",
        }
    }
}

/// Opaque static compiled incremental template for a closed `DogwoodFormula` without context/scope fields.
// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
pub struct IncrementalPlan(pub(crate) IncrementalPlanKind);

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
pub(crate) enum IncrementalPlanKind {
    InstantClosed(DogwoodFormula),
    Not(Box<IncrementalPlan>),
    And(Box<IncrementalPlan>, Box<IncrementalPlan>),
    Or(Box<IncrementalPlan>, Box<IncrementalPlan>),
    Formerly {
        window_secs: i64,
        body: Box<IncrementalPlan>,
    },
    Previous {
        window_secs: i64,
        body: Box<IncrementalPlan>,
    },
    Since {
        window_secs: i64,
        lhs: Box<IncrementalPlan>,
        rhs: Box<IncrementalPlan>,
    },
    Comparison {
        op: Cmp,
        left: IncrementalTermPlan,
        right: IncrementalTermPlan,
    },
}

impl IncrementalPlan {
    pub fn kind_name(&self) -> &'static str {
        match &self.0 {
            IncrementalPlanKind::InstantClosed(_) => "InstantClosed",
            IncrementalPlanKind::Not(_) => "Not",
            IncrementalPlanKind::And(_, _) => "And",
            IncrementalPlanKind::Or(_, _) => "Or",
            IncrementalPlanKind::Formerly { .. } => "Formerly",
            IncrementalPlanKind::Previous { .. } => "Previous",
            IncrementalPlanKind::Since { .. } => "Since",
            IncrementalPlanKind::Comparison { .. } => "Comparison",
        }
    }
}

#[inline]
fn term_plan_is_leaf(n: &IncrementalTermPlanKind) -> bool {
    matches!(
        n,
        IncrementalTermPlanKind::Pure(_) | IncrementalTermPlanKind::Agg(_)
    )
}

#[inline]
fn drain_term_plan(n: &mut IncrementalTermPlanKind, stack: &mut Vec<IncrementalTermPlanKind>) {
    match n {
        IncrementalTermPlanKind::Pure(_) | IncrementalTermPlanKind::Agg(_) => {}
        IncrementalTermPlanKind::Arith { left, right, .. } => {
            if !term_plan_is_leaf(&right.0) {
                stack.push(std::mem::replace(
                    &mut right.0,
                    IncrementalTermPlanKind::Pure(Term::Wildcard),
                ));
            }
            if !term_plan_is_leaf(&left.0) {
                stack.push(std::mem::replace(
                    &mut left.0,
                    IncrementalTermPlanKind::Pure(Term::Wildcard),
                ));
            }
        }
        IncrementalTermPlanKind::Array(items) => {
            for mut it in std::mem::take(items) {
                if !term_plan_is_leaf(&it.0) {
                    stack.push(std::mem::replace(
                        &mut it.0,
                        IncrementalTermPlanKind::Pure(Term::Wildcard),
                    ));
                }
            }
        }
    }
}

impl Drop for IncrementalTermPlanKind {
    fn drop(&mut self) {
        if term_plan_is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_term_plan(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_term_plan(&mut node, &mut stack);
        }
    }
}

impl Drop for IncrementalTermPlan {
    fn drop(&mut self) {
        if term_plan_is_leaf(&self.0) {
            return;
        }
        let mut stack = Vec::new();
        drain_term_plan(&mut self.0, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_term_plan(&mut node, &mut stack);
        }
    }
}

impl Clone for IncrementalTermPlanKind {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a IncrementalTermPlanKind),
            BuildArith(Arith),
            BuildArray(usize),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<IncrementalTermPlanKind> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IncrementalTermPlanKind::Pure(t) => {
                        vals.push(IncrementalTermPlanKind::Pure(t.clone()));
                    }
                    IncrementalTermPlanKind::Agg(a) => {
                        vals.push(IncrementalTermPlanKind::Agg(a.clone()));
                    }
                    IncrementalTermPlanKind::Arith { op, left, right } => {
                        ops.push(Op::BuildArith(*op));
                        ops.push(Op::Enter(&right.0));
                        ops.push(Op::Enter(&left.0));
                    }
                    IncrementalTermPlanKind::Array(items) => {
                        ops.push(Op::BuildArray(items.len()));
                        for it in items.iter().rev() {
                            ops.push(Op::Enter(&it.0));
                        }
                    }
                },
                Op::BuildArith(op) => {
                    let right = vals.pop().unwrap();
                    let left = vals.pop().unwrap();
                    vals.push(IncrementalTermPlanKind::Arith {
                        op,
                        left: Box::new(IncrementalTermPlan(left)),
                        right: Box::new(IncrementalTermPlan(right)),
                    });
                }
                Op::BuildArray(n) => {
                    let start = vals.len() - n;
                    let items: Vec<IncrementalTermPlan> =
                        vals.drain(start..).map(IncrementalTermPlan).collect();
                    vals.push(IncrementalTermPlanKind::Array(items));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl Clone for IncrementalTermPlan {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl core::fmt::Debug for IncrementalTermPlanKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a IncrementalTermPlanKind),
            Str(&'static str),
            Arith(Arith),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Arith(op) => core::fmt::Debug::fmt(&op, f)?,
                Tok::Enter(node) => match node {
                    IncrementalTermPlanKind::Pure(t) => f.debug_tuple("Pure").field(t).finish()?,
                    IncrementalTermPlanKind::Agg(a) => f.debug_tuple("Agg").field(a).finish()?,
                    IncrementalTermPlanKind::Arith { op, left, right } => {
                        f.write_str("Arith { op: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(&right.0));
                        stack.push(Tok::Str(", right: "));
                        stack.push(Tok::Enter(&left.0));
                        stack.push(Tok::Str(", left: "));
                        stack.push(Tok::Arith(*op));
                    }
                    IncrementalTermPlanKind::Array(items) => {
                        f.write_str("Array([")?;
                        stack.push(Tok::Str("])"));
                        for (idx, it) in items.iter().enumerate().rev() {
                            stack.push(Tok::Enter(&it.0));
                            if idx > 0 {
                                stack.push(Tok::Str(", "));
                            }
                        }
                    }
                },
            }
        }
        Ok(())
    }
}

impl core::fmt::Debug for IncrementalTermPlan {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("IncrementalTermPlan(")?;
        core::fmt::Debug::fmt(&self.0, f)?;
        f.write_str(")")
    }
}

impl PartialEq for IncrementalTermPlanKind {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (IncrementalTermPlanKind::Pure(x), IncrementalTermPlanKind::Pure(y))
                    if x == y => {}
                (IncrementalTermPlanKind::Agg(x), IncrementalTermPlanKind::Agg(y))
                    if x == y => {}
                (
                    IncrementalTermPlanKind::Arith {
                        op: o1,
                        left: l1,
                        right: r1,
                    },
                    IncrementalTermPlanKind::Arith {
                        op: o2,
                        left: l2,
                        right: r2,
                    },
                ) if o1 == o2 => {
                    stack.push((&r1.0, &r2.0));
                    stack.push((&l1.0, &l2.0));
                }
                (IncrementalTermPlanKind::Array(xs), IncrementalTermPlanKind::Array(ys))
                    if xs.len() == ys.len() =>
                {
                    for (x, y) in xs.iter().zip(ys.iter()).rev() {
                        stack.push((&x.0, &y.0));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for IncrementalTermPlanKind {}

impl PartialEq for IncrementalTermPlan {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for IncrementalTermPlan {}

#[inline]
fn plan_is_leaf(n: &IncrementalPlanKind) -> bool {
    matches!(
        n,
        IncrementalPlanKind::InstantClosed(_) | IncrementalPlanKind::Comparison { .. }
    )
}

#[inline]
fn drain_plan(n: &mut IncrementalPlanKind, stack: &mut Vec<IncrementalPlanKind>) {
    match n {
        IncrementalPlanKind::InstantClosed(_) | IncrementalPlanKind::Comparison { .. } => {}
        IncrementalPlanKind::Not(inner)
        | IncrementalPlanKind::Formerly { body: inner, .. }
        | IncrementalPlanKind::Previous { body: inner, .. } => {
            if !plan_is_leaf(&inner.0) {
                stack.push(std::mem::replace(
                    &mut inner.0,
                    IncrementalPlanKind::InstantClosed(DogwoodFormula::Tp(String::new())),
                ));
            }
        }
        IncrementalPlanKind::And(l, r)
        | IncrementalPlanKind::Or(l, r)
        | IncrementalPlanKind::Since { lhs: l, rhs: r, .. } => {
            if !plan_is_leaf(&r.0) {
                stack.push(std::mem::replace(
                    &mut r.0,
                    IncrementalPlanKind::InstantClosed(DogwoodFormula::Tp(String::new())),
                ));
            }
            if !plan_is_leaf(&l.0) {
                stack.push(std::mem::replace(
                    &mut l.0,
                    IncrementalPlanKind::InstantClosed(DogwoodFormula::Tp(String::new())),
                ));
            }
        }
    }
}

impl Drop for IncrementalPlanKind {
    fn drop(&mut self) {
        if plan_is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_plan(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_plan(&mut node, &mut stack);
        }
    }
}

impl Drop for IncrementalPlan {
    fn drop(&mut self) {
        if plan_is_leaf(&self.0) {
            return;
        }
        let mut stack = Vec::new();
        drain_plan(&mut self.0, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_plan(&mut node, &mut stack);
        }
    }
}

impl Clone for IncrementalPlanKind {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a IncrementalPlanKind),
            BuildNot,
            BuildAnd,
            BuildOr,
            BuildFormerly(i64),
            BuildPrevious(i64),
            BuildSince(i64),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<IncrementalPlanKind> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IncrementalPlanKind::InstantClosed(f) => {
                        vals.push(IncrementalPlanKind::InstantClosed(f.clone()));
                    }
                    IncrementalPlanKind::Comparison { op, left, right } => {
                        vals.push(IncrementalPlanKind::Comparison {
                            op: *op,
                            left: left.clone(),
                            right: right.clone(),
                        });
                    }
                    IncrementalPlanKind::Not(inner) => {
                        ops.push(Op::BuildNot);
                        ops.push(Op::Enter(&inner.0));
                    }
                    IncrementalPlanKind::And(l, r) => {
                        ops.push(Op::BuildAnd);
                        ops.push(Op::Enter(&r.0));
                        ops.push(Op::Enter(&l.0));
                    }
                    IncrementalPlanKind::Or(l, r) => {
                        ops.push(Op::BuildOr);
                        ops.push(Op::Enter(&r.0));
                        ops.push(Op::Enter(&l.0));
                    }
                    IncrementalPlanKind::Formerly { window_secs, body } => {
                        ops.push(Op::BuildFormerly(*window_secs));
                        ops.push(Op::Enter(&body.0));
                    }
                    IncrementalPlanKind::Previous { window_secs, body } => {
                        ops.push(Op::BuildPrevious(*window_secs));
                        ops.push(Op::Enter(&body.0));
                    }
                    IncrementalPlanKind::Since {
                        window_secs,
                        lhs,
                        rhs,
                    } => {
                        ops.push(Op::BuildSince(*window_secs));
                        ops.push(Op::Enter(&rhs.0));
                        ops.push(Op::Enter(&lhs.0));
                    }
                },
                Op::BuildNot => {
                    let inner = vals.pop().unwrap();
                    vals.push(IncrementalPlanKind::Not(Box::new(IncrementalPlan(inner))));
                }
                Op::BuildAnd => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(IncrementalPlanKind::And(
                        Box::new(IncrementalPlan(l)),
                        Box::new(IncrementalPlan(r)),
                    ));
                }
                Op::BuildOr => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(IncrementalPlanKind::Or(
                        Box::new(IncrementalPlan(l)),
                        Box::new(IncrementalPlan(r)),
                    ));
                }
                Op::BuildFormerly(window_secs) => {
                    let body = vals.pop().unwrap();
                    vals.push(IncrementalPlanKind::Formerly {
                        window_secs,
                        body: Box::new(IncrementalPlan(body)),
                    });
                }
                Op::BuildPrevious(window_secs) => {
                    let body = vals.pop().unwrap();
                    vals.push(IncrementalPlanKind::Previous {
                        window_secs,
                        body: Box::new(IncrementalPlan(body)),
                    });
                }
                Op::BuildSince(window_secs) => {
                    let rhs = vals.pop().unwrap();
                    let lhs = vals.pop().unwrap();
                    vals.push(IncrementalPlanKind::Since {
                        window_secs,
                        lhs: Box::new(IncrementalPlan(lhs)),
                        rhs: Box::new(IncrementalPlan(rhs)),
                    });
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl Clone for IncrementalPlan {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl core::fmt::Debug for IncrementalPlanKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a IncrementalPlanKind),
            Str(&'static str),
            I64(i64),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::I64(v) => core::fmt::Debug::fmt(&v, f)?,
                Tok::Enter(node) => match node {
                    IncrementalPlanKind::InstantClosed(inner) => {
                        f.debug_tuple("InstantClosed").field(inner).finish()?
                    }
                    IncrementalPlanKind::Comparison { op, left, right } => f
                        .debug_struct("Comparison")
                        .field("op", op)
                        .field("left", left)
                        .field("right", right)
                        .finish()?,
                    IncrementalPlanKind::Not(inner) => {
                        f.write_str("Not(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(&inner.0));
                    }
                    IncrementalPlanKind::And(l, r) => {
                        f.write_str("And(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(&r.0));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(&l.0));
                    }
                    IncrementalPlanKind::Or(l, r) => {
                        f.write_str("Or(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(&r.0));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(&l.0));
                    }
                    IncrementalPlanKind::Formerly { window_secs, body } => {
                        f.write_str("Formerly { window_secs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(&body.0));
                        stack.push(Tok::Str(", body: "));
                        stack.push(Tok::I64(*window_secs));
                    }
                    IncrementalPlanKind::Previous { window_secs, body } => {
                        f.write_str("Previous { window_secs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(&body.0));
                        stack.push(Tok::Str(", body: "));
                        stack.push(Tok::I64(*window_secs));
                    }
                    IncrementalPlanKind::Since {
                        window_secs,
                        lhs,
                        rhs,
                    } => {
                        f.write_str("Since { window_secs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(&rhs.0));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(&lhs.0));
                        stack.push(Tok::Str(", lhs: "));
                        stack.push(Tok::I64(*window_secs));
                    }
                },
            }
        }
        Ok(())
    }
}

impl core::fmt::Debug for IncrementalPlan {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("IncrementalPlan(")?;
        core::fmt::Debug::fmt(&self.0, f)?;
        f.write_str(")")
    }
}

impl PartialEq for IncrementalPlanKind {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (
                    IncrementalPlanKind::InstantClosed(x),
                    IncrementalPlanKind::InstantClosed(y),
                ) if x == y => {}
                (
                    IncrementalPlanKind::Comparison {
                        op: o1,
                        left: l1,
                        right: r1,
                    },
                    IncrementalPlanKind::Comparison {
                        op: o2,
                        left: l2,
                        right: r2,
                    },
                ) if o1 == o2 && l1 == l2 && r1 == r2 => {}
                (IncrementalPlanKind::Not(x), IncrementalPlanKind::Not(y)) => {
                    stack.push((&x.0, &y.0))
                }
                (IncrementalPlanKind::And(l1, r1), IncrementalPlanKind::And(l2, r2))
                | (IncrementalPlanKind::Or(l1, r1), IncrementalPlanKind::Or(l2, r2)) => {
                    stack.push((&r1.0, &r2.0));
                    stack.push((&l1.0, &l2.0));
                }
                (
                    IncrementalPlanKind::Formerly {
                        window_secs: w1,
                        body: b1,
                    },
                    IncrementalPlanKind::Formerly {
                        window_secs: w2,
                        body: b2,
                    },
                )
                | (
                    IncrementalPlanKind::Previous {
                        window_secs: w1,
                        body: b1,
                    },
                    IncrementalPlanKind::Previous {
                        window_secs: w2,
                        body: b2,
                    },
                ) if w1 == w2 => stack.push((&b1.0, &b2.0)),
                (
                    IncrementalPlanKind::Since {
                        window_secs: w1,
                        lhs: l1,
                        rhs: r1,
                    },
                    IncrementalPlanKind::Since {
                        window_secs: w2,
                        lhs: l2,
                        rhs: r2,
                    },
                ) if w1 == w2 => {
                    stack.push((&r1.0, &r2.0));
                    stack.push((&l1.0, &l2.0));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for IncrementalPlanKind {}

impl PartialEq for IncrementalPlan {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for IncrementalPlan {}

fn compile_agg_plan(
    kind: &Agg,
    for_vars: &[String],
    body: &DogwoodFormula,
) -> Option<AggWindowPlan> {
    if let Agg::Sum(col) = kind {
        if !for_vars.contains(col) {
            return None;
        }
    }

    match body {
        DogwoodFormula::Formerly(w, inner) => {
            let secs = w.checked_seconds()?;
            if secs < 0 || !formula_is_instant_row_producer(inner) {
                return None;
            }
            if has_unique_names(for_vars) {
                if let Some((base, t_var)) = split_pinned_tp(inner) {
                    if for_vars.iter().any(|v| v == t_var) {
                        match kind {
                            Agg::Count => {
                                return Some(AggWindowPlan(AggWindowPlanKind::PinnedExactCount {
                                    window_secs: secs,
                                    base: base.cloned(),
                                }));
                            }
                            Agg::Sum(col) if col != t_var => {
                                return Some(AggWindowPlan(AggWindowPlanKind::PinnedExactSum {
                                    window_secs: secs,
                                    col: col.clone(),
                                    base: base.cloned(),
                                }));
                            }
                            Agg::Sum(_) => {}
                        }
                    }
                }
            }
            match kind {
                Agg::Count => Some(AggWindowPlan(AggWindowPlanKind::DedupCount {
                    window_secs: secs,
                    for_vars: for_vars.to_vec(),
                    since_lhs: None,
                    producer: inner.as_ref().clone(),
                })),
                Agg::Sum(col) => Some(AggWindowPlan(AggWindowPlanKind::DedupSum {
                    window_secs: secs,
                    col: col.clone(),
                    for_vars: for_vars.to_vec(),
                    since_lhs: None,
                    producer: inner.as_ref().clone(),
                })),
            }
        }
        DogwoodFormula::Since(w, lhs, rhs) => {
            let secs = w.checked_seconds()?;
            if secs < 0
                || !is_closed_formula(lhs)
                || !run_instant_check(vec![InstantCheck::PureFormulaNoTpExists(lhs)])
                || !formula_is_instant_row_producer(rhs)
            {
                return None;
            }
            match kind {
                Agg::Count => Some(AggWindowPlan(AggWindowPlanKind::DedupCount {
                    window_secs: secs,
                    for_vars: for_vars.to_vec(),
                    since_lhs: Some(lhs.as_ref().clone()),
                    producer: rhs.as_ref().clone(),
                })),
                Agg::Sum(col) => Some(AggWindowPlan(AggWindowPlanKind::DedupSum {
                    window_secs: secs,
                    col: col.clone(),
                    for_vars: for_vars.to_vec(),
                    since_lhs: Some(lhs.as_ref().clone()),
                    producer: rhs.as_ref().clone(),
                })),
            }
        }
        _ => None,
    }
}

enum BuildTerm<'a> {
    Pure(&'a Term),
    Plan(IncrementalTermPlan),
}

impl<'a> BuildTerm<'a> {
    fn into_plan(self) -> IncrementalTermPlan {
        match self {
            BuildTerm::Pure(t) => IncrementalTermPlan(IncrementalTermPlanKind::Pure(t.clone())),
            BuildTerm::Plan(p) => p,
        }
    }
}

fn compile_term_plan_inner(t: &Term) -> Option<IncrementalTermPlan> {
    validate_term_field_paths(t).ok()?;
    enum Op<'a> {
        Enter(&'a Term),
        BuildArith(&'a Term, Arith),
        BuildArray(&'a Term, usize),
    }
    let mut ops = vec![Op::Enter(t)];
    let mut vals: Vec<BuildTerm<'_>> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Term::Var(_) | Term::Lit(_) | Term::Wildcard => {
                    vals.push(BuildTerm::Pure(node));
                }
                Term::ContextField(_) | Term::ScopeField(_) => return None,
                Term::Arith { op, left, right } => {
                    ops.push(Op::BuildArith(node, *op));
                    ops.push(Op::Enter(right));
                    ops.push(Op::Enter(left));
                }
                Term::Array(items) => {
                    ops.push(Op::BuildArray(node, items.len()));
                    for it in items.iter().rev() {
                        ops.push(Op::Enter(it));
                    }
                }
                Term::Agg {
                    kind,
                    for_vars,
                    body,
                } => {
                    let plan = compile_agg_plan(kind, for_vars, body)?;
                    vals.push(BuildTerm::Plan(IncrementalTermPlan(
                        IncrementalTermPlanKind::Agg(plan),
                    )));
                }
            },
            Op::BuildArith(orig, op) => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                if matches!(l, BuildTerm::Pure(_)) && matches!(r, BuildTerm::Pure(_)) {
                    vals.push(BuildTerm::Pure(orig));
                } else {
                    vals.push(BuildTerm::Plan(IncrementalTermPlan(
                        IncrementalTermPlanKind::Arith {
                            op,
                            left: Box::new(l.into_plan()),
                            right: Box::new(r.into_plan()),
                        },
                    )));
                }
            }
            Op::BuildArray(orig, n) => {
                let start = vals.len() - n;
                let children: Vec<BuildTerm<'_>> = vals.drain(start..).collect();
                if children.iter().all(|c| matches!(c, BuildTerm::Pure(_))) {
                    vals.push(BuildTerm::Pure(orig));
                } else {
                    let plans: Vec<IncrementalTermPlan> =
                        children.into_iter().map(BuildTerm::into_plan).collect();
                    vals.push(BuildTerm::Plan(IncrementalTermPlan(
                        IncrementalTermPlanKind::Array(plans),
                    )));
                }
            }
        }
    }
    Some(vals.pop().unwrap().into_plan())
}

/// Statically analyze and compile a closed `Term` without context/scope fields into an
/// opaque [`IncrementalTermPlan`].
pub fn compile_incremental_term_plan(term: &Term) -> Option<IncrementalTermPlan> {
    validate_term_field_paths(term).ok()?;
    if !is_closed_term(term) || ast_has_context_or_scope(Some(term), None) {
        return None;
    }
    compile_term_plan_inner(term)
}

/// Statically analyze and compile a closed `DogwoodFormula` into an opaque incremental plan.
///
/// Returns `None` (`GeneralFallback`) whenever `ContextField`, `ScopeField`, open variables,
/// `Exists` outside `Agg`, `Tp` outside `Agg`, negative/overflowing `Window`, or unsupported
/// aggregate shapes are present.
pub fn compile_incremental_plan(formula: &DogwoodFormula) -> Option<IncrementalPlan> {
    validate_formula_field_paths(formula).ok()?;
    if !is_closed_formula(formula) || formula_has_context_or_scope(formula) {
        return None;
    }
    enum BuildPlan<'a> {
        Pure(&'a DogwoodFormula),
        Plan(IncrementalPlan),
    }
    impl<'a> BuildPlan<'a> {
        fn into_plan(self) -> IncrementalPlan {
            match self {
                BuildPlan::Pure(f) => {
                    IncrementalPlan(IncrementalPlanKind::InstantClosed(f.clone()))
                }
                BuildPlan::Plan(p) => p,
            }
        }
    }
    enum Op<'a> {
        Enter(&'a DogwoodFormula),
        BuildNot(&'a DogwoodFormula),
        BuildAnd(&'a DogwoodFormula),
        BuildOr(&'a DogwoodFormula),
        BuildFormerly(i64),
        BuildPrevious(i64),
        BuildSince(i64),
    }
    let mut ops = vec![Op::Enter(formula)];
    let mut vals: Vec<BuildPlan<'_>> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                DogwoodFormula::Predicate(p) => {
                    if p.args.iter().all(|(_, t)| term_is_pure_instant(t)) {
                        vals.push(BuildPlan::Pure(node));
                    } else {
                        return None;
                    }
                }
                DogwoodFormula::Comparison { op, left, right } => {
                    let lp = compile_term_plan_inner(left)?;
                    let rp = compile_term_plan_inner(right)?;
                    if matches!(lp.0, IncrementalTermPlanKind::Pure(_))
                        && matches!(rp.0, IncrementalTermPlanKind::Pure(_))
                    {
                        vals.push(BuildPlan::Pure(node));
                    } else {
                        vals.push(BuildPlan::Plan(IncrementalPlan(
                            IncrementalPlanKind::Comparison {
                                op: *op,
                                left: lp,
                                right: rp,
                            },
                        )));
                    }
                }
                DogwoodFormula::Not(inner) => {
                    ops.push(Op::BuildNot(node));
                    ops.push(Op::Enter(inner));
                }
                DogwoodFormula::And(l, r) => {
                    ops.push(Op::BuildAnd(node));
                    ops.push(Op::Enter(r));
                    ops.push(Op::Enter(l));
                }
                DogwoodFormula::Or(l, r) => {
                    ops.push(Op::BuildOr(node));
                    ops.push(Op::Enter(r));
                    ops.push(Op::Enter(l));
                }
                DogwoodFormula::Formerly(w, body) => {
                    let secs = w.checked_seconds()?;
                    if secs < 0 {
                        return None;
                    }
                    ops.push(Op::BuildFormerly(secs));
                    ops.push(Op::Enter(body));
                }
                DogwoodFormula::Previous(w, body) => {
                    let secs = w.checked_seconds()?;
                    if secs < 0 {
                        return None;
                    }
                    ops.push(Op::BuildPrevious(secs));
                    ops.push(Op::Enter(body));
                }
                DogwoodFormula::Since(w, lhs, rhs) => {
                    let secs = w.checked_seconds()?;
                    if secs < 0 {
                        return None;
                    }
                    ops.push(Op::BuildSince(secs));
                    ops.push(Op::Enter(rhs));
                    ops.push(Op::Enter(lhs));
                }
                DogwoodFormula::Tp(_) | DogwoodFormula::Exists(_, _) => return None,
            },
            Op::BuildNot(orig) => {
                let inner = vals.pop().unwrap();
                if matches!(inner, BuildPlan::Pure(_)) {
                    vals.push(BuildPlan::Pure(orig));
                } else {
                    vals.push(BuildPlan::Plan(IncrementalPlan(IncrementalPlanKind::Not(
                        Box::new(inner.into_plan()),
                    ))));
                }
            }
            Op::BuildAnd(orig) => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                if matches!(l, BuildPlan::Pure(_)) && matches!(r, BuildPlan::Pure(_)) {
                    vals.push(BuildPlan::Pure(orig));
                } else {
                    vals.push(BuildPlan::Plan(IncrementalPlan(IncrementalPlanKind::And(
                        Box::new(l.into_plan()),
                        Box::new(r.into_plan()),
                    ))));
                }
            }
            Op::BuildOr(orig) => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                if matches!(l, BuildPlan::Pure(_)) && matches!(r, BuildPlan::Pure(_)) {
                    vals.push(BuildPlan::Pure(orig));
                } else {
                    vals.push(BuildPlan::Plan(IncrementalPlan(IncrementalPlanKind::Or(
                        Box::new(l.into_plan()),
                        Box::new(r.into_plan()),
                    ))));
                }
            }
            Op::BuildFormerly(window_secs) => {
                let body = vals.pop().unwrap().into_plan();
                vals.push(BuildPlan::Plan(IncrementalPlan(
                    IncrementalPlanKind::Formerly {
                        window_secs,
                        body: Box::new(body),
                    },
                )));
            }
            Op::BuildPrevious(window_secs) => {
                let body = vals.pop().unwrap().into_plan();
                vals.push(BuildPlan::Plan(IncrementalPlan(
                    IncrementalPlanKind::Previous {
                        window_secs,
                        body: Box::new(body),
                    },
                )));
            }
            Op::BuildSince(window_secs) => {
                let rhs = vals.pop().unwrap().into_plan();
                let lhs = vals.pop().unwrap().into_plan();
                vals.push(BuildPlan::Plan(IncrementalPlan(
                    IncrementalPlanKind::Since {
                        window_secs,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    },
                )));
            }
        }
    }
    Some(vals.pop().unwrap().into_plan())
}

pub fn is_incrementally_supported(formula: &DogwoodFormula) -> bool {
    compile_incremental_plan(formula).is_some()
}

// ---------------------------------------------------------------------------
// Single-event instantaneous evaluation (matching `eval.rs` verbatim)
// ---------------------------------------------------------------------------

enum InstEnvSlot<'a> {
    Borrowed(&'a Env),
    Owned(Env),
}

impl<'a> InstEnvSlot<'a> {
    #[inline]
    fn as_env(&self) -> &Env {
        match self {
            InstEnvSlot::Borrowed(e) => e,
            InstEnvSlot::Owned(e) => e,
        }
    }
}

enum InstRet {
    Term(Option<DogwoodValue>),
    Bool(bool),
    Rows(Vec<Row>),
}

enum InstMatchTarget<'a> {
    BoolOnly,
    SingleRow,
    BoolAndDirect {
        rhs: &'a DogwoodFormula,
        env_id: usize,
    },
}

enum InstFrame<'a> {
    EvalTerm {
        env_id: usize,
        t: &'a Term,
    },
    EvalBool {
        env_id: usize,
        f: &'a DogwoodFormula,
    },
    EvalRows {
        env_id: usize,
        f: &'a DogwoodFormula,
    },
    MatchPredLoop {
        env_id: usize,
        pred: &'a Predicate,
        arg_idx: usize,
        binds: Row,
        target: InstMatchTarget<'a>,
    },
    MatchPredWaitTerm {
        expected: &'a DogwoodValue,
    },
    TermArrayLoop {
        env_id: usize,
        items: &'a [Term],
        idx: usize,
        acc: Vec<DogwoodValue>,
    },
    TermArrayWaitItem {
        env_id: usize,
        items: &'a [Term],
        idx: usize,
        acc: Vec<DogwoodValue>,
    },
    TermArithWaitLeft {
        op: Arith,
        right: &'a Term,
        env_id: usize,
    },
    TermArithWaitRight {
        op: Arith,
        a: i64,
    },
    BoolAndRight {
        env_id: usize,
        rhs: &'a DogwoodFormula,
    },
    BoolOrRight {
        env_id: usize,
        rhs: &'a DogwoodFormula,
    },
    BoolNot,
    BoolCmpWaitLeft {
        op: Cmp,
        right: &'a Term,
        env_id: usize,
    },
    BoolCmpWaitRight {
        op: Cmp,
        left: Option<DogwoodValue>,
    },
    RowsAndWaitLeft {
        env_id: usize,
        r: &'a DogwoodFormula,
    },
    RowsAndLoop {
        env_id: usize,
        r: &'a DogwoodFormula,
        left_rows: Vec<Row>,
        idx: usize,
        acc: Vec<Row>,
    },
    RowsAndWaitRight {
        env_id: usize,
        r: &'a DogwoodFormula,
        left_rows: Vec<Row>,
        idx: usize,
        acc: Vec<Row>,
    },
    RowsOrWaitLeft {
        env_id: usize,
        r: &'a DogwoodFormula,
    },
    RowsOrWaitRight {
        left_rows: Vec<Row>,
    },
    RowsNotWait,
    RowsCmpEqBindWait {
        name: &'a str,
    },
    RowsCmpWaitLeft {
        op: Cmp,
        right: &'a Term,
        env_id: usize,
    },
    RowsCmpWaitRight {
        op: Cmp,
        left: Option<DogwoodValue>,
    },
}

fn inst_match_pred_finish<'a>(
    target: InstMatchTarget<'a>,
    binds: Option<Row>,
    envs: &mut Vec<InstEnvSlot<'a>>,
    frames: &mut Vec<InstFrame<'a>>,
) -> Option<InstRet> {
    match target {
        InstMatchTarget::BoolOnly => Some(InstRet::Bool(binds.is_some())),
        InstMatchTarget::SingleRow => Some(InstRet::Rows(binds.into_iter().collect())),
        InstMatchTarget::BoolAndDirect { rhs, env_id } => {
            if let Some(row) = binds {
                let next_id = if row.is_empty() {
                    env_id
                } else {
                    let next_env = overlay(envs[env_id].as_env(), &row);
                    let id = envs.len();
                    envs.push(InstEnvSlot::Owned(next_env));
                    id
                };
                frames.push(InstFrame::EvalBool {
                    env_id: next_id,
                    f: rhs,
                });
                None
            } else {
                Some(InstRet::Bool(false))
            }
        }
    }
}

fn run_eval_instant<'a>(
    ev: &'a DogwoodEvent,
    tp_idx: usize,
    envs: &mut Vec<InstEnvSlot<'a>>,
    mut frames: Vec<InstFrame<'a>>,
) -> InstRet {
    let mut ret: Option<InstRet> = None;
    loop {
        match ret.take() {
            None => {
                let Some(frame) = frames.pop() else {
                    unreachable!();
                };
                match frame {
                    InstFrame::EvalTerm { env_id, t } => match t {
                        Term::Var(x) => {
                            ret = Some(InstRet::Term(lookup(envs[env_id].as_env(), x).cloned()));
                        }
                        Term::Lit(v) => ret = Some(InstRet::Term(Some(v.clone()))),
                        Term::Wildcard
                        | Term::ContextField(_)
                        | Term::ScopeField(_)
                        | Term::Agg { .. } => ret = Some(InstRet::Term(None)),
                        Term::Array(items) => {
                            frames.push(InstFrame::TermArrayLoop {
                                env_id,
                                items,
                                idx: 0,
                                acc: Vec::with_capacity(items.len()),
                            });
                        }
                        Term::Arith { op, left, right } => {
                            frames.push(InstFrame::TermArithWaitLeft {
                                op: *op,
                                right,
                                env_id,
                            });
                            frames.push(InstFrame::EvalTerm { env_id, t: left });
                        }
                    },
                    InstFrame::TermArrayLoop {
                        env_id,
                        items,
                        idx,
                        acc,
                    } => {
                        if idx < items.len() {
                            frames.push(InstFrame::TermArrayWaitItem {
                                env_id,
                                items,
                                idx,
                                acc,
                            });
                            frames.push(InstFrame::EvalTerm {
                                env_id,
                                t: &items[idx],
                            });
                        } else {
                            ret = Some(InstRet::Term(Some(DogwoodValue::Array(acc))));
                        }
                    }
                    InstFrame::MatchPredLoop {
                        env_id,
                        pred,
                        mut arg_idx,
                        mut binds,
                        target,
                    } => {
                        if ev.identity != pred.identity {
                            ret = inst_match_pred_finish(target, None, envs, &mut frames);
                            continue;
                        }
                        enum PredStep<'b> {
                            Done,
                            Aborted,
                            NeedTerm(&'b Term, &'b DogwoodValue),
                        }
                        let mut step = PredStep::Done;
                        while arg_idx < pred.args.len() {
                            let (path, term) = &pred.args[arg_idx];
                            let Some(value) = lookup(&ev.fields, path) else {
                                step = PredStep::Aborted;
                                break;
                            };
                            if value.is_null() {
                                step = PredStep::Aborted;
                                break;
                            }
                            match term {
                                Term::Wildcard => {
                                    arg_idx += 1;
                                }
                                Term::Var(x) => {
                                    let env_ref = envs[env_id].as_env();
                                    if let Some(old) =
                                        lookup(env_ref, x).or_else(|| lookup(&binds, x))
                                    {
                                        if !old.dom_eq(value) {
                                            step = PredStep::Aborted;
                                            break;
                                        }
                                    } else {
                                        binds.push((x.clone(), value.clone()));
                                    }
                                    arg_idx += 1;
                                }
                                other => {
                                    step = PredStep::NeedTerm(other, value);
                                    break;
                                }
                            }
                        }
                        match step {
                            PredStep::NeedTerm(other, value) => {
                                frames.push(InstFrame::MatchPredLoop {
                                    env_id,
                                    pred,
                                    arg_idx: arg_idx + 1,
                                    binds,
                                    target,
                                });
                                frames.push(InstFrame::MatchPredWaitTerm { expected: value });
                                frames.push(InstFrame::EvalTerm { env_id, t: other });
                            }
                            PredStep::Aborted => {
                                ret = inst_match_pred_finish(target, None, envs, &mut frames);
                            }
                            PredStep::Done => {
                                binds.sort_by(|a, b| a.0.cmp(&b.0));
                                ret = inst_match_pred_finish(target, Some(binds), envs, &mut frames);
                            }
                        }
                    }
                    InstFrame::EvalBool { env_id, f } => match f {
                        DogwoodFormula::Predicate(p) => {
                            frames.push(InstFrame::MatchPredLoop {
                                env_id,
                                pred: p,
                                arg_idx: 0,
                                binds: Vec::new(),
                                target: InstMatchTarget::BoolOnly,
                            });
                        }
                        DogwoodFormula::Tp(x) => {
                            let v = DogwoodValue::Int(tp_idx as i64);
                            let ans = lookup(envs[env_id].as_env(), x)
                                .is_none_or(|bound| bound.dom_eq(&v));
                            ret = Some(InstRet::Bool(ans));
                        }
                        DogwoodFormula::And(l, r) => {
                            if let Some(p) = direct_predicate(l) {
                                frames.push(InstFrame::MatchPredLoop {
                                    env_id,
                                    pred: p,
                                    arg_idx: 0,
                                    binds: Vec::new(),
                                    target: InstMatchTarget::BoolAndDirect { rhs: r, env_id },
                                });
                            } else {
                                frames.push(InstFrame::BoolAndRight { env_id, rhs: r });
                                frames.push(InstFrame::EvalBool { env_id, f: l });
                            }
                        }
                        DogwoodFormula::Or(l, r) => {
                            frames.push(InstFrame::BoolOrRight { env_id, rhs: r });
                            frames.push(InstFrame::EvalBool { env_id, f: l });
                        }
                        DogwoodFormula::Not(inner) => {
                            frames.push(InstFrame::BoolNot);
                            frames.push(InstFrame::EvalBool { env_id, f: inner });
                        }
                        DogwoodFormula::Comparison { op, left, right } => {
                            frames.push(InstFrame::BoolCmpWaitLeft {
                                op: *op,
                                right,
                                env_id,
                            });
                            frames.push(InstFrame::EvalTerm { env_id, t: left });
                        }
                        DogwoodFormula::Formerly(_, _)
                        | DogwoodFormula::Previous(_, _)
                        | DogwoodFormula::Since(_, _, _)
                        | DogwoodFormula::Exists(_, _) => {
                            ret = Some(InstRet::Bool(eval_bool(
                                std::slice::from_ref(ev),
                                0,
                                envs[env_id].as_env(),
                                f,
                            )));
                        }
                    },
                    InstFrame::EvalRows { env_id, f } => match f {
                        DogwoodFormula::Predicate(p) => {
                            frames.push(InstFrame::MatchPredLoop {
                                env_id,
                                pred: p,
                                arg_idx: 0,
                                binds: Vec::new(),
                                target: InstMatchTarget::SingleRow,
                            });
                        }
                        DogwoodFormula::Tp(x) => {
                            let v = DogwoodValue::Int(tp_idx as i64);
                            let rows = if lookup(envs[env_id].as_env(), x)
                                .is_none_or(|bound| bound.dom_eq(&v))
                            {
                                vec![vec![(x.clone(), v)]]
                            } else {
                                vec![]
                            };
                            ret = Some(InstRet::Rows(rows));
                        }
                        DogwoodFormula::And(l, r) => {
                            frames.push(InstFrame::RowsAndWaitLeft { env_id, r });
                            frames.push(InstFrame::EvalRows { env_id, f: l });
                        }
                        DogwoodFormula::Or(l, r) => {
                            frames.push(InstFrame::RowsOrWaitLeft { env_id, r });
                            frames.push(InstFrame::EvalRows { env_id, f: l });
                        }
                        DogwoodFormula::Not(inner) => {
                            frames.push(InstFrame::RowsNotWait);
                            frames.push(InstFrame::EvalBool { env_id, f: inner });
                        }
                        DogwoodFormula::Comparison { op, left, right } => {
                            if *op == Cmp::Eq {
                                let env_ref = envs[env_id].as_env();
                                let ux = bare_var(left).filter(|x| lookup(env_ref, x).is_none());
                                let uy = bare_var(right).filter(|y| lookup(env_ref, y).is_none());
                                match (ux, uy) {
                                    (Some(name), None) => {
                                        frames.push(InstFrame::RowsCmpEqBindWait { name });
                                        frames.push(InstFrame::EvalTerm { env_id, t: right });
                                        continue;
                                    }
                                    (None, Some(name)) => {
                                        frames.push(InstFrame::RowsCmpEqBindWait { name });
                                        frames.push(InstFrame::EvalTerm { env_id, t: left });
                                        continue;
                                    }
                                    _ => {}
                                }
                            }
                            frames.push(InstFrame::RowsCmpWaitLeft {
                                op: *op,
                                right,
                                env_id,
                            });
                            frames.push(InstFrame::EvalTerm { env_id, t: left });
                        }
                        DogwoodFormula::Formerly(_, _)
                        | DogwoodFormula::Previous(_, _)
                        | DogwoodFormula::Since(_, _, _)
                        | DogwoodFormula::Exists(_, _) => {
                            let _ = drop_var(envs[env_id].as_env(), "");
                            ret = Some(InstRet::Rows(vec![]));
                        }
                    },
                    InstFrame::RowsAndLoop {
                        env_id,
                        r,
                        left_rows,
                        idx,
                        acc,
                    } => {
                        if idx < left_rows.len() {
                            let next_id = if left_rows[idx].is_empty() {
                                env_id
                            } else {
                                let next_env = overlay(envs[env_id].as_env(), &left_rows[idx]);
                                let id = envs.len();
                                envs.push(InstEnvSlot::Owned(next_env));
                                id
                            };
                            frames.push(InstFrame::RowsAndWaitRight {
                                env_id,
                                r,
                                left_rows,
                                idx,
                                acc,
                            });
                            frames.push(InstFrame::EvalRows {
                                env_id: next_id,
                                f: r,
                            });
                        } else {
                            ret = Some(InstRet::Rows(acc));
                        }
                    }
                    _ => unreachable!(),
                }
            }
            Some(val) => {
                let Some(cont) = frames.pop() else {
                    return val;
                };
                match (cont, val) {
                    (InstFrame::MatchPredWaitTerm { expected }, InstRet::Term(opt_lit)) => {
                        if opt_lit.as_ref().is_some_and(|lit| lit.dom_eq(expected)) {
                            ret = None;
                        } else {
                            let Some(InstFrame::MatchPredLoop { target, .. }) = frames.pop() else {
                                unreachable!();
                            };
                            ret = inst_match_pred_finish(target, None, envs, &mut frames);
                        }
                    }
                    (
                        InstFrame::TermArrayWaitItem {
                            env_id,
                            items,
                            idx,
                            mut acc,
                        },
                        InstRet::Term(opt_v),
                    ) => {
                        if let Some(v) = opt_v {
                            acc.push(v);
                            frames.push(InstFrame::TermArrayLoop {
                                env_id,
                                items,
                                idx: idx + 1,
                                acc,
                            });
                        } else {
                            ret = Some(InstRet::Term(None));
                        }
                    }
                    (InstFrame::TermArithWaitLeft { op, right, env_id }, InstRet::Term(opt_a)) => {
                        if let Some(a) = opt_a.and_then(|v| v.as_int()) {
                            frames.push(InstFrame::TermArithWaitRight { op, a });
                            frames.push(InstFrame::EvalTerm { env_id, t: right });
                        } else {
                            ret = Some(InstRet::Term(None));
                        }
                    }
                    (InstFrame::TermArithWaitRight { op, a }, InstRet::Term(opt_b)) => {
                        if let Some(b) = opt_b.and_then(|v| v.as_int()) {
                            let op_code = match op {
                                Arith::Add => 0,
                                Arith::Sub => 1,
                                Arith::Mul => 2,
                            };
                            ret = Some(InstRet::Term(Some(DogwoodValue::Int(arith_saturate_i64(
                                a, b, op_code,
                            )))));
                        } else {
                            ret = Some(InstRet::Term(None));
                        }
                    }
                    (InstFrame::BoolAndRight { env_id, rhs }, InstRet::Bool(ok)) => {
                        if ok {
                            frames.push(InstFrame::EvalBool { env_id, f: rhs });
                        } else {
                            ret = Some(InstRet::Bool(false));
                        }
                    }
                    (InstFrame::BoolOrRight { env_id, rhs }, InstRet::Bool(ok)) => {
                        if ok {
                            ret = Some(InstRet::Bool(true));
                        } else {
                            frames.push(InstFrame::EvalBool { env_id, f: rhs });
                        }
                    }
                    (InstFrame::BoolNot, InstRet::Bool(b)) => {
                        ret = Some(InstRet::Bool(!b));
                    }
                    (InstFrame::BoolCmpWaitLeft { op, right, env_id }, InstRet::Term(left)) => {
                        frames.push(InstFrame::BoolCmpWaitRight { op, left });
                        frames.push(InstFrame::EvalTerm { env_id, t: right });
                    }
                    (InstFrame::BoolCmpWaitRight { op, left }, InstRet::Term(right)) => {
                        ret = Some(InstRet::Bool(eval_comparison(
                            op,
                            left.as_ref(),
                            right.as_ref(),
                        )));
                    }
                    (InstFrame::RowsAndWaitLeft { env_id, r }, InstRet::Rows(left_rows)) => {
                        frames.push(InstFrame::RowsAndLoop {
                            env_id,
                            r,
                            left_rows,
                            idx: 0,
                            acc: Vec::new(),
                        });
                    }
                    (
                        InstFrame::RowsAndWaitRight {
                            env_id,
                            r,
                            left_rows,
                            idx,
                            mut acc,
                        },
                        InstRet::Rows(right_rows),
                    ) => {
                        for b in right_rows {
                            if let Some(joined) = join_rows(&left_rows[idx], &b) {
                                acc.push(joined);
                            }
                        }
                        frames.push(InstFrame::RowsAndLoop {
                            env_id,
                            r,
                            left_rows,
                            idx: idx + 1,
                            acc,
                        });
                    }
                    (InstFrame::RowsOrWaitLeft { env_id, r }, InstRet::Rows(left_rows)) => {
                        frames.push(InstFrame::RowsOrWaitRight { left_rows });
                        frames.push(InstFrame::EvalRows { env_id, f: r });
                    }
                    (InstFrame::RowsOrWaitRight { mut left_rows }, InstRet::Rows(right_rows)) => {
                        left_rows.extend(right_rows);
                        ret = Some(InstRet::Rows(distinct_rows(left_rows)));
                    }
                    (InstFrame::RowsNotWait, InstRet::Bool(b)) => {
                        ret = Some(InstRet::Rows(if b { vec![] } else { vec![vec![]] }));
                    }
                    (InstFrame::RowsCmpEqBindWait { name }, InstRet::Term(opt_v)) => {
                        ret = Some(InstRet::Rows(
                            opt_v
                                .map(|v| vec![vec![(name.to_string(), v)]])
                                .unwrap_or_default(),
                        ));
                    }
                    (InstFrame::RowsCmpWaitLeft { op, right, env_id }, InstRet::Term(left)) => {
                        frames.push(InstFrame::RowsCmpWaitRight { op, left });
                        frames.push(InstFrame::EvalTerm { env_id, t: right });
                    }
                    (InstFrame::RowsCmpWaitRight { op, left }, InstRet::Term(right)) => {
                        ret = Some(InstRet::Rows(
                            if eval_comparison(op, left.as_ref(), right.as_ref()) {
                                vec![vec![]]
                            } else {
                                vec![]
                            },
                        ));
                    }
                    _ => unreachable!(),
                }
            }
        }
    }
}

fn eval_instant_term(env: &Env, t: &Term) -> Option<DogwoodValue> {
    let dummy = DogwoodEvent::new(
        0,
        crate::eval::Identity {
            namespace: Vec::new(),
            action: String::new(),
            kind: String::new(),
        },
        Vec::new(),
    );
    let mut envs = vec![InstEnvSlot::Borrowed(env)];
    match run_eval_instant(&dummy, 0, &mut envs, vec![InstFrame::EvalTerm { env_id: 0, t }]) {
        InstRet::Term(v) => v,
        _ => unreachable!(),
    }
}

fn eval_instant_bool(ev: &DogwoodEvent, tp_idx: usize, env: &Env, f: &DogwoodFormula) -> bool {
    let mut envs = vec![InstEnvSlot::Borrowed(env)];
    match run_eval_instant(ev, tp_idx, &mut envs, vec![InstFrame::EvalBool { env_id: 0, f }]) {
        InstRet::Bool(b) => b,
        _ => unreachable!(),
    }
}

fn eval_instant_rows(ev: &DogwoodEvent, tp_idx: usize, env: &Env, f: &DogwoodFormula) -> Vec<Row> {
    let mut envs = vec![InstEnvSlot::Borrowed(env)];
    match run_eval_instant(ev, tp_idx, &mut envs, vec![InstFrame::EvalRows { env_id: 0, f }]) {
        InstRet::Rows(rows) => rows,
        _ => unreachable!(),
    }
}

// ---------------------------------------------------------------------------
// Stateful incremental AST runtime
// ---------------------------------------------------------------------------

/// Stateful aggregate-window engine encapsulating internal sliding-window accumulators.
#[derive(Debug, Clone)]
pub struct AggWindowEngine(AggWindowEngineKind);

#[derive(Debug, Clone)]
enum AggWindowEngineKind {
    PinnedExactCount {
        window: ExactCountWindow,
        base: Option<DogwoodFormula>,
    },
    PinnedExactSum {
        window: ExactSumWindow,
        col: String,
        base: Option<DogwoodFormula>,
    },
    DedupCount {
        window: DedupCountWindow,
        for_vars: Vec<String>,
        since_lhs: Option<DogwoodFormula>,
        producer: DogwoodFormula,
    },
    DedupSum {
        window: DedupSumWindow,
        col: String,
        for_vars: Vec<String>,
        since_lhs: Option<DogwoodFormula>,
        producer: DogwoodFormula,
    },
}

impl AggWindowEngine {
    pub fn from_plan(plan: &AggWindowPlan) -> Option<Self> {
        let kind = match &plan.0 {
            AggWindowPlanKind::PinnedExactCount { window_secs, base } => {
                if *window_secs < 0 {
                    return None;
                }
                if let Some(f) = base {
                    validate_formula_field_paths(f).ok()?;
                    if formula_has_context_or_scope(f) || !formula_is_single_row_instant(f) {
                        return None;
                    }
                }
                AggWindowEngineKind::PinnedExactCount {
                    window: ExactCountWindow::new(*window_secs)?,
                    base: base.clone(),
                }
            }
            AggWindowPlanKind::PinnedExactSum {
                window_secs,
                col,
                base,
            } => {
                if *window_secs < 0 {
                    return None;
                }
                if let Some(f) = base {
                    validate_formula_field_paths(f).ok()?;
                    if formula_has_context_or_scope(f) || !formula_is_single_row_instant(f) {
                        return None;
                    }
                }
                AggWindowEngineKind::PinnedExactSum {
                    window: ExactSumWindow::new(*window_secs)?,
                    col: col.clone(),
                    base: base.clone(),
                }
            }
            AggWindowPlanKind::DedupCount {
                window_secs,
                for_vars,
                since_lhs,
                producer,
            } => {
                if *window_secs < 0 {
                    return None;
                }
                if let Some(lhs) = since_lhs {
                    validate_formula_field_paths(lhs).ok()?;
                    if !is_closed_formula(lhs)
                        || formula_has_context_or_scope(lhs)
                        || !run_instant_check(vec![InstantCheck::PureFormulaNoTpExists(lhs)])
                    {
                        return None;
                    }
                }
                validate_formula_field_paths(producer).ok()?;
                if formula_has_context_or_scope(producer)
                    || !formula_is_instant_row_producer(producer)
                {
                    return None;
                }
                AggWindowEngineKind::DedupCount {
                    window: DedupCountWindow::new(*window_secs)?,
                    for_vars: for_vars.clone(),
                    since_lhs: since_lhs.clone(),
                    producer: producer.clone(),
                }
            }
            AggWindowPlanKind::DedupSum {
                window_secs,
                col,
                for_vars,
                since_lhs,
                producer,
            } => {
                if *window_secs < 0 || !for_vars.contains(col) {
                    return None;
                }
                if let Some(lhs) = since_lhs {
                    validate_formula_field_paths(lhs).ok()?;
                    if !is_closed_formula(lhs)
                        || formula_has_context_or_scope(lhs)
                        || !run_instant_check(vec![InstantCheck::PureFormulaNoTpExists(lhs)])
                    {
                        return None;
                    }
                }
                validate_formula_field_paths(producer).ok()?;
                if formula_has_context_or_scope(producer)
                    || !formula_is_instant_row_producer(producer)
                {
                    return None;
                }
                AggWindowEngineKind::DedupSum {
                    window: DedupSumWindow::new(*window_secs)?,
                    col: col.clone(),
                    for_vars: for_vars.clone(),
                    since_lhs: since_lhs.clone(),
                    producer: producer.clone(),
                }
            }
        };
        Some(Self(kind))
    }

    pub fn step(&mut self, ev: &DogwoodEvent, tp_idx: usize) -> i64 {
        let empty_env = Vec::new();
        match &mut self.0 {
            AggWindowEngineKind::PinnedExactCount { window, base } => {
                let present = match base {
                    None => true,
                    Some(f) => !eval_instant_rows(ev, tp_idx, &empty_env, f).is_empty(),
                };
                window.step(ev.ts, present)
            }
            AggWindowEngineKind::PinnedExactSum { window, col, base } => {
                let contrib = match base {
                    None => Some(ExactInt::zero()),
                    Some(f) => {
                        let rows = eval_instant_rows(ev, tp_idx, &empty_env, f);
                        rows.first().map(|row| {
                            let val = lookup(row, col)
                                .and_then(DogwoodValue::as_int)
                                .unwrap_or(0);
                            ExactInt::from_i64(val)
                        })
                    }
                };
                window.step(ev.ts, contrib)
            }
            AggWindowEngineKind::DedupCount {
                window,
                for_vars,
                since_lhs,
                producer,
            } => {
                if let Some(lhs) = since_lhs {
                    if !eval_instant_bool(ev, tp_idx, &empty_env, lhs) {
                        window.clear();
                    }
                }
                let rows = eval_instant_rows(ev, tp_idx, &empty_env, producer);
                let mut seen = BTreeSet::new();
                let mut keys = Vec::with_capacity(rows.len());
                for row in &rows {
                    let key = DedupKey::from_projected_row(for_vars, row);
                    if seen.insert(key.clone()) {
                        keys.push(key);
                    }
                }
                window.step_batch(ev.ts, keys)
            }
            AggWindowEngineKind::DedupSum {
                window,
                col,
                for_vars,
                since_lhs,
                producer,
            } => {
                if let Some(lhs) = since_lhs {
                    if !eval_instant_bool(ev, tp_idx, &empty_env, lhs) {
                        window.clear();
                    }
                }
                let rows = eval_instant_rows(ev, tp_idx, &empty_env, producer);
                let mut seen = BTreeSet::new();
                let mut items = Vec::with_capacity(rows.len());
                for row in &rows {
                    let key = DedupKey::from_projected_row(for_vars, row);
                    if seen.insert(key.clone()) {
                        let val = lookup(row, col)
                            .and_then(DogwoodValue::as_int)
                            .unwrap_or(0);
                        items.push((key, ExactInt::from_i64(val)));
                    }
                }
                window.step_batch(ev.ts, items)
            }
        }
    }
}

/// Stateful incremental term evaluator encapsulating nested aggregate engines.
// Explicit iterative Drop, Clone, Debug implemented below.
pub struct IncrementalTermNode(IncrementalTermNodeKind);

// Explicit iterative Drop, Clone, Debug implemented below.
enum IncrementalTermNodeKind {
    Pure(Term),
    Arith {
        op: Arith,
        left: Box<IncrementalTermNode>,
        right: Box<IncrementalTermNode>,
    },
    Array(Vec<IncrementalTermNode>),
    Agg(AggWindowEngine),
}

#[inline]
fn term_node_is_leaf(n: &IncrementalTermNodeKind) -> bool {
    matches!(n, IncrementalTermNodeKind::Pure(_) | IncrementalTermNodeKind::Agg(_))
}

#[inline]
fn drain_term_node(n: &mut IncrementalTermNodeKind, stack: &mut Vec<IncrementalTermNodeKind>) {
    match n {
        IncrementalTermNodeKind::Pure(_) | IncrementalTermNodeKind::Agg(_) => {}
        IncrementalTermNodeKind::Arith { left, right, .. } => {
            if !term_node_is_leaf(&right.0) {
                stack.push(std::mem::replace(
                    &mut right.0,
                    IncrementalTermNodeKind::Pure(Term::Wildcard),
                ));
            }
            if !term_node_is_leaf(&left.0) {
                stack.push(std::mem::replace(
                    &mut left.0,
                    IncrementalTermNodeKind::Pure(Term::Wildcard),
                ));
            }
        }
        IncrementalTermNodeKind::Array(items) => {
            for mut it in std::mem::take(items) {
                if !term_node_is_leaf(&it.0) {
                    stack.push(std::mem::replace(
                        &mut it.0,
                        IncrementalTermNodeKind::Pure(Term::Wildcard),
                    ));
                }
            }
        }
    }
}

impl Drop for IncrementalTermNodeKind {
    fn drop(&mut self) {
        if term_node_is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_term_node(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_term_node(&mut node, &mut stack);
        }
    }
}

impl Drop for IncrementalTermNode {
    fn drop(&mut self) {
        // Explicit no-op; iterative `IncrementalTermNodeKind::drop` drains the tree.
        let mut stack = Vec::new();
        if !term_node_is_leaf(&self.0) {
            drain_term_node(&mut self.0, &mut stack);
            while let Some(mut node) = stack.pop() {
                drain_term_node(&mut node, &mut stack);
            }
        }
    }
}

impl Clone for IncrementalTermNodeKind {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a IncrementalTermNodeKind),
            BuildArith(Arith),
            BuildArray(usize),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<IncrementalTermNodeKind> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IncrementalTermNodeKind::Pure(t) => {
                        vals.push(IncrementalTermNodeKind::Pure(t.clone()));
                    }
                    IncrementalTermNodeKind::Agg(a) => {
                        vals.push(IncrementalTermNodeKind::Agg(a.clone()));
                    }
                    IncrementalTermNodeKind::Arith { op, left, right } => {
                        ops.push(Op::BuildArith(*op));
                        ops.push(Op::Enter(&right.0));
                        ops.push(Op::Enter(&left.0));
                    }
                    IncrementalTermNodeKind::Array(items) => {
                        ops.push(Op::BuildArray(items.len()));
                        for it in items.iter().rev() {
                            ops.push(Op::Enter(&it.0));
                        }
                    }
                },
                Op::BuildArith(op) => {
                    let right = IncrementalTermNode(vals.pop().unwrap());
                    let left = IncrementalTermNode(vals.pop().unwrap());
                    vals.push(IncrementalTermNodeKind::Arith {
                        op,
                        left: Box::new(left),
                        right: Box::new(right),
                    });
                }
                Op::BuildArray(n) => {
                    let start = vals.len() - n;
                    let items: Vec<IncrementalTermNode> =
                        vals.drain(start..).map(IncrementalTermNode).collect();
                    vals.push(IncrementalTermNodeKind::Array(items));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl Clone for IncrementalTermNode {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl core::fmt::Debug for IncrementalTermNodeKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a IncrementalTermNodeKind),
            Str(&'static str),
            Arith(Arith),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Arith(op) => core::fmt::Debug::fmt(&op, f)?,
                Tok::Enter(node) => match node {
                    IncrementalTermNodeKind::Pure(t) => f.debug_tuple("Pure").field(t).finish()?,
                    IncrementalTermNodeKind::Agg(a) => f.debug_tuple("Agg").field(a).finish()?,
                    IncrementalTermNodeKind::Arith { op, left, right } => {
                        f.write_str("Arith { op: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(&right.0));
                        stack.push(Tok::Str("IncrementalTermNode("));
                        stack.push(Tok::Str(", right: "));
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(&left.0));
                        stack.push(Tok::Str("IncrementalTermNode("));
                        stack.push(Tok::Str(", left: "));
                        stack.push(Tok::Arith(*op));
                    }
                    IncrementalTermNodeKind::Array(items) => {
                        f.write_str("Array([")?;
                        stack.push(Tok::Str("])"));
                        for (idx, it) in items.iter().enumerate().rev() {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Enter(&it.0));
                            stack.push(Tok::Str("IncrementalTermNode("));
                            if idx > 0 {
                                stack.push(Tok::Str(", "));
                            }
                        }
                    }
                },
            }
        }
        Ok(())
    }
}

impl core::fmt::Debug for IncrementalTermNode {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("IncrementalTermNode(")?;
        core::fmt::Debug::fmt(&self.0, f)?;
        f.write_str(")")
    }
}

impl IncrementalTermNode {
    pub fn from_plan(plan: &IncrementalTermPlan) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a IncrementalTermPlanKind),
            BuildArith(Arith),
            BuildArray(usize),
        }
        let mut ops = vec![Op::Enter(&plan.0)];
        let mut vals: Vec<IncrementalTermNode> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IncrementalTermPlanKind::Pure(t) => {
                        validate_term_field_paths(t).ok()?;
                        if !is_closed_term(t)
                            || ast_has_context_or_scope(Some(t), None)
                            || !term_is_pure_instant(t)
                        {
                            return None;
                        }
                        vals.push(Self(IncrementalTermNodeKind::Pure(t.clone())));
                    }
                    IncrementalTermPlanKind::Arith { op, left, right } => {
                        ops.push(Op::BuildArith(*op));
                        ops.push(Op::Enter(&right.0));
                        ops.push(Op::Enter(&left.0));
                    }
                    IncrementalTermPlanKind::Array(items) => {
                        ops.push(Op::BuildArray(items.len()));
                        for it in items.iter().rev() {
                            ops.push(Op::Enter(&it.0));
                        }
                    }
                    IncrementalTermPlanKind::Agg(agg) => {
                        vals.push(Self(IncrementalTermNodeKind::Agg(AggWindowEngine::from_plan(
                            agg,
                        )?)));
                    }
                },
                Op::BuildArith(op) => {
                    let right = vals.pop().unwrap();
                    let left = vals.pop().unwrap();
                    vals.push(Self(IncrementalTermNodeKind::Arith {
                        op,
                        left: Box::new(left),
                        right: Box::new(right),
                    }));
                }
                Op::BuildArray(n) => {
                    let start = vals.len() - n;
                    let items: Vec<IncrementalTermNode> = vals.drain(start..).collect();
                    vals.push(Self(IncrementalTermNodeKind::Array(items)));
                }
            }
        }
        Some(vals.pop().unwrap())
    }

    pub fn eval_step(&mut self, ev: &DogwoodEvent, tp_idx: usize) -> Option<DogwoodValue> {
        enum Op<'a> {
            Enter(&'a mut IncrementalTermNodeKind),
            FinishArith(Arith),
            FinishArray(usize),
        }
        let mut ops = vec![Op::Enter(&mut self.0)];
        let mut vals: Vec<Option<DogwoodValue>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IncrementalTermNodeKind::Pure(t) => {
                        vals.push(eval_instant_term(&Vec::new(), t));
                    }
                    IncrementalTermNodeKind::Agg(engine) => {
                        vals.push(Some(DogwoodValue::Int(engine.step(ev, tp_idx))));
                    }
                    IncrementalTermNodeKind::Arith { op, left, right } => {
                        ops.push(Op::FinishArith(*op));
                        ops.push(Op::Enter(&mut right.0));
                        ops.push(Op::Enter(&mut left.0));
                    }
                    IncrementalTermNodeKind::Array(items) => {
                        ops.push(Op::FinishArray(items.len()));
                        for it in items.iter_mut().rev() {
                            ops.push(Op::Enter(&mut it.0));
                        }
                    }
                },
                Op::FinishArith(op) => {
                    let rv = vals.pop().unwrap();
                    let lv = vals.pop().unwrap();
                    let res = match (
                        lv.and_then(|v| v.as_int()),
                        rv.and_then(|v| v.as_int()),
                    ) {
                        (Some(a), Some(b)) => {
                            let op_code = match op {
                                Arith::Add => 0,
                                Arith::Sub => 1,
                                Arith::Mul => 2,
                            };
                            Some(DogwoodValue::Int(arith_saturate_i64(a, b, op_code)))
                        }
                        _ => None,
                    };
                    vals.push(res);
                }
                Op::FinishArray(n) => {
                    let start = vals.len() - n;
                    let mut out = Vec::with_capacity(n);
                    let mut ok = true;
                    for opt in vals.drain(start..) {
                        match opt {
                            Some(v) if ok => out.push(v),
                            _ => ok = false,
                        }
                    }
                    vals.push(if ok {
                        Some(DogwoodValue::Array(out))
                    } else {
                        None
                    });
                }
            }
        }
        vals.pop().unwrap()
    }
}

/// Per-partition incremental evaluator node matching `eval_bool` on closed fragments
/// while keeping mutable temporal/aggregate node state private.
// Explicit iterative Drop, Clone, Debug implemented below.
pub struct DogwoodIncrementalNode(DogwoodIncrementalNodeKind);

// Explicit iterative Drop, Clone, Debug implemented below.
enum DogwoodIncrementalNodeKind {
    InstantClosed(DogwoodFormula),
    Not(Box<DogwoodIncrementalNode>),
    And(Box<DogwoodIncrementalNode>, Box<DogwoodIncrementalNode>),
    Or(Box<DogwoodIncrementalNode>, Box<DogwoodIncrementalNode>),
    Formerly {
        window_secs: i64,
        latest_ts: Option<i64>,
        body: Box<DogwoodIncrementalNode>,
    },
    Previous {
        window_secs: i64,
        slot: PrevSlot,
        body: Box<DogwoodIncrementalNode>,
    },
    Since {
        window_secs: i64,
        latest_ts: Option<i64>,
        lhs: Box<DogwoodIncrementalNode>,
        rhs: Box<DogwoodIncrementalNode>,
    },
    Comparison {
        op: Cmp,
        left: IncrementalTermNode,
        right: IncrementalTermNode,
    },
}

#[inline]
fn formula_node_is_leaf(n: &DogwoodIncrementalNodeKind) -> bool {
    matches!(
        n,
        DogwoodIncrementalNodeKind::InstantClosed(_) | DogwoodIncrementalNodeKind::Comparison { .. }
    )
}

#[inline]
fn drain_formula_node(
    n: &mut DogwoodIncrementalNodeKind,
    stack: &mut Vec<DogwoodIncrementalNodeKind>,
) {
    match n {
        DogwoodIncrementalNodeKind::InstantClosed(_)
        | DogwoodIncrementalNodeKind::Comparison { .. } => {}
        DogwoodIncrementalNodeKind::Not(inner)
        | DogwoodIncrementalNodeKind::Formerly { body: inner, .. }
        | DogwoodIncrementalNodeKind::Previous { body: inner, .. } => {
            if !formula_node_is_leaf(&inner.0) {
                stack.push(std::mem::replace(
                    &mut inner.0,
                    DogwoodIncrementalNodeKind::InstantClosed(DogwoodFormula::Tp(String::new())),
                ));
            }
        }
        DogwoodIncrementalNodeKind::And(l, r)
        | DogwoodIncrementalNodeKind::Or(l, r)
        | DogwoodIncrementalNodeKind::Since { lhs: l, rhs: r, .. } => {
            if !formula_node_is_leaf(&r.0) {
                stack.push(std::mem::replace(
                    &mut r.0,
                    DogwoodIncrementalNodeKind::InstantClosed(DogwoodFormula::Tp(String::new())),
                ));
            }
            if !formula_node_is_leaf(&l.0) {
                stack.push(std::mem::replace(
                    &mut l.0,
                    DogwoodIncrementalNodeKind::InstantClosed(DogwoodFormula::Tp(String::new())),
                ));
            }
        }
    }
}

impl Drop for DogwoodIncrementalNodeKind {
    fn drop(&mut self) {
        if formula_node_is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_formula_node(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_formula_node(&mut node, &mut stack);
        }
    }
}

impl Drop for DogwoodIncrementalNode {
    fn drop(&mut self) {
        if formula_node_is_leaf(&self.0) {
            return;
        }
        let mut stack = Vec::new();
        drain_formula_node(&mut self.0, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_formula_node(&mut node, &mut stack);
        }
    }
}

impl Clone for DogwoodIncrementalNodeKind {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a DogwoodIncrementalNodeKind),
            BuildNot,
            BuildAnd,
            BuildOr,
            BuildFormerly(i64, Option<i64>),
            BuildPrevious(i64, PrevSlot),
            BuildSince(i64, Option<i64>),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<DogwoodIncrementalNodeKind> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    DogwoodIncrementalNodeKind::InstantClosed(f) => {
                        vals.push(DogwoodIncrementalNodeKind::InstantClosed(f.clone()));
                    }
                    DogwoodIncrementalNodeKind::Comparison { op, left, right } => {
                        vals.push(DogwoodIncrementalNodeKind::Comparison {
                            op: *op,
                            left: left.clone(),
                            right: right.clone(),
                        });
                    }
                    DogwoodIncrementalNodeKind::Not(inner) => {
                        ops.push(Op::BuildNot);
                        ops.push(Op::Enter(&inner.0));
                    }
                    DogwoodIncrementalNodeKind::And(l, r) => {
                        ops.push(Op::BuildAnd);
                        ops.push(Op::Enter(&r.0));
                        ops.push(Op::Enter(&l.0));
                    }
                    DogwoodIncrementalNodeKind::Or(l, r) => {
                        ops.push(Op::BuildOr);
                        ops.push(Op::Enter(&r.0));
                        ops.push(Op::Enter(&l.0));
                    }
                    DogwoodIncrementalNodeKind::Formerly {
                        window_secs,
                        latest_ts,
                        body,
                    } => {
                        ops.push(Op::BuildFormerly(*window_secs, *latest_ts));
                        ops.push(Op::Enter(&body.0));
                    }
                    DogwoodIncrementalNodeKind::Previous {
                        window_secs,
                        slot,
                        body,
                    } => {
                        ops.push(Op::BuildPrevious(*window_secs, *slot));
                        ops.push(Op::Enter(&body.0));
                    }
                    DogwoodIncrementalNodeKind::Since {
                        window_secs,
                        latest_ts,
                        lhs,
                        rhs,
                    } => {
                        ops.push(Op::BuildSince(*window_secs, *latest_ts));
                        ops.push(Op::Enter(&rhs.0));
                        ops.push(Op::Enter(&lhs.0));
                    }
                },
                Op::BuildNot => {
                    let inner = DogwoodIncrementalNode(vals.pop().unwrap());
                    vals.push(DogwoodIncrementalNodeKind::Not(Box::new(inner)));
                }
                Op::BuildAnd => {
                    let r = DogwoodIncrementalNode(vals.pop().unwrap());
                    let l = DogwoodIncrementalNode(vals.pop().unwrap());
                    vals.push(DogwoodIncrementalNodeKind::And(Box::new(l), Box::new(r)));
                }
                Op::BuildOr => {
                    let r = DogwoodIncrementalNode(vals.pop().unwrap());
                    let l = DogwoodIncrementalNode(vals.pop().unwrap());
                    vals.push(DogwoodIncrementalNodeKind::Or(Box::new(l), Box::new(r)));
                }
                Op::BuildFormerly(window_secs, latest_ts) => {
                    let body = DogwoodIncrementalNode(vals.pop().unwrap());
                    vals.push(DogwoodIncrementalNodeKind::Formerly {
                        window_secs,
                        latest_ts,
                        body: Box::new(body),
                    });
                }
                Op::BuildPrevious(window_secs, slot) => {
                    let body = DogwoodIncrementalNode(vals.pop().unwrap());
                    vals.push(DogwoodIncrementalNodeKind::Previous {
                        window_secs,
                        slot,
                        body: Box::new(body),
                    });
                }
                Op::BuildSince(window_secs, latest_ts) => {
                    let rhs = DogwoodIncrementalNode(vals.pop().unwrap());
                    let lhs = DogwoodIncrementalNode(vals.pop().unwrap());
                    vals.push(DogwoodIncrementalNodeKind::Since {
                        window_secs,
                        latest_ts,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    });
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl Clone for DogwoodIncrementalNode {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl core::fmt::Debug for DogwoodIncrementalNodeKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a DogwoodIncrementalNodeKind),
            Str(&'static str),
            I64(i64),
            OptI64(Option<i64>),
            Slot(PrevSlot),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::I64(v) => core::fmt::Debug::fmt(&v, f)?,
                Tok::OptI64(v) => core::fmt::Debug::fmt(&v, f)?,
                Tok::Slot(s) => core::fmt::Debug::fmt(&s, f)?,
                Tok::Enter(node) => match node {
                    DogwoodIncrementalNodeKind::InstantClosed(inner) => {
                        f.debug_tuple("InstantClosed").field(inner).finish()?
                    }
                    DogwoodIncrementalNodeKind::Comparison { op, left, right } => f
                        .debug_struct("Comparison")
                        .field("op", op)
                        .field("left", left)
                        .field("right", right)
                        .finish()?,
                    DogwoodIncrementalNodeKind::Not(inner) => {
                        f.write_str("Not(DogwoodIncrementalNode(")?;
                        stack.push(Tok::Str("))"));
                        stack.push(Tok::Enter(&inner.0));
                    }
                    DogwoodIncrementalNodeKind::And(l, r) => {
                        f.write_str("And(DogwoodIncrementalNode(")?;
                        stack.push(Tok::Str("))"));
                        stack.push(Tok::Enter(&r.0));
                        stack.push(Tok::Str("), DogwoodIncrementalNode("));
                        stack.push(Tok::Enter(&l.0));
                    }
                    DogwoodIncrementalNodeKind::Or(l, r) => {
                        f.write_str("Or(DogwoodIncrementalNode(")?;
                        stack.push(Tok::Str("))"));
                        stack.push(Tok::Enter(&r.0));
                        stack.push(Tok::Str("), DogwoodIncrementalNode("));
                        stack.push(Tok::Enter(&l.0));
                    }
                    DogwoodIncrementalNodeKind::Formerly {
                        window_secs,
                        latest_ts,
                        body,
                    } => {
                        f.write_str("Formerly { window_secs: ")?;
                        stack.push(Tok::Str(") }"));
                        stack.push(Tok::Enter(&body.0));
                        stack.push(Tok::Str(", body: DogwoodIncrementalNode("));
                        stack.push(Tok::OptI64(*latest_ts));
                        stack.push(Tok::Str(", latest_ts: "));
                        stack.push(Tok::I64(*window_secs));
                    }
                    DogwoodIncrementalNodeKind::Previous {
                        window_secs,
                        slot,
                        body,
                    } => {
                        f.write_str("Previous { window_secs: ")?;
                        stack.push(Tok::Str(") }"));
                        stack.push(Tok::Enter(&body.0));
                        stack.push(Tok::Str(", body: DogwoodIncrementalNode("));
                        stack.push(Tok::Slot(*slot));
                        stack.push(Tok::Str(", slot: "));
                        stack.push(Tok::I64(*window_secs));
                    }
                    DogwoodIncrementalNodeKind::Since {
                        window_secs,
                        latest_ts,
                        lhs,
                        rhs,
                    } => {
                        f.write_str("Since { window_secs: ")?;
                        stack.push(Tok::Str(") }"));
                        stack.push(Tok::Enter(&rhs.0));
                        stack.push(Tok::Str("), rhs: DogwoodIncrementalNode("));
                        stack.push(Tok::Enter(&lhs.0));
                        stack.push(Tok::Str(", lhs: DogwoodIncrementalNode("));
                        stack.push(Tok::OptI64(*latest_ts));
                        stack.push(Tok::Str(", latest_ts: "));
                        stack.push(Tok::I64(*window_secs));
                    }
                },
            }
        }
        Ok(())
    }
}

impl core::fmt::Debug for DogwoodIncrementalNode {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("DogwoodIncrementalNode(")?;
        core::fmt::Debug::fmt(&self.0, f)?;
        f.write_str(")")
    }
}

impl DogwoodIncrementalNode {
    pub fn from_plan(plan: &IncrementalPlan) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a IncrementalPlanKind),
            BuildNot,
            BuildAnd,
            BuildOr,
            BuildFormerly(i64),
            BuildPrevious(i64),
            BuildSince(i64),
        }
        let mut ops = vec![Op::Enter(&plan.0)];
        let mut vals: Vec<DogwoodIncrementalNode> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IncrementalPlanKind::InstantClosed(f) => {
                        validate_formula_field_paths(f).ok()?;
                        if !is_closed_formula(f)
                            || formula_has_context_or_scope(f)
                            || !run_instant_check(vec![InstantCheck::PureFormulaNoTpExists(f)])
                        {
                            return None;
                        }
                        vals.push(Self(DogwoodIncrementalNodeKind::InstantClosed(f.clone())));
                    }
                    IncrementalPlanKind::Comparison { op, left, right } => {
                        vals.push(Self(DogwoodIncrementalNodeKind::Comparison {
                            op: *op,
                            left: IncrementalTermNode::from_plan(left)?,
                            right: IncrementalTermNode::from_plan(right)?,
                        }));
                    }
                    IncrementalPlanKind::Not(inner) => {
                        ops.push(Op::BuildNot);
                        ops.push(Op::Enter(&inner.0));
                    }
                    IncrementalPlanKind::And(l, r) => {
                        ops.push(Op::BuildAnd);
                        ops.push(Op::Enter(&r.0));
                        ops.push(Op::Enter(&l.0));
                    }
                    IncrementalPlanKind::Or(l, r) => {
                        ops.push(Op::BuildOr);
                        ops.push(Op::Enter(&r.0));
                        ops.push(Op::Enter(&l.0));
                    }
                    IncrementalPlanKind::Formerly { window_secs, body } => {
                        if *window_secs < 0 {
                            return None;
                        }
                        ops.push(Op::BuildFormerly(*window_secs));
                        ops.push(Op::Enter(&body.0));
                    }
                    IncrementalPlanKind::Previous { window_secs, body } => {
                        if *window_secs < 0 {
                            return None;
                        }
                        ops.push(Op::BuildPrevious(*window_secs));
                        ops.push(Op::Enter(&body.0));
                    }
                    IncrementalPlanKind::Since {
                        window_secs,
                        lhs,
                        rhs,
                    } => {
                        if *window_secs < 0 {
                            return None;
                        }
                        ops.push(Op::BuildSince(*window_secs));
                        ops.push(Op::Enter(&rhs.0));
                        ops.push(Op::Enter(&lhs.0));
                    }
                },
                Op::BuildNot => {
                    let inner = vals.pop().unwrap();
                    vals.push(Self(DogwoodIncrementalNodeKind::Not(Box::new(inner))));
                }
                Op::BuildAnd => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(Self(DogwoodIncrementalNodeKind::And(
                        Box::new(l),
                        Box::new(r),
                    )));
                }
                Op::BuildOr => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(Self(DogwoodIncrementalNodeKind::Or(
                        Box::new(l),
                        Box::new(r),
                    )));
                }
                Op::BuildFormerly(window_secs) => {
                    let body = vals.pop().unwrap();
                    vals.push(Self(DogwoodIncrementalNodeKind::Formerly {
                        window_secs,
                        latest_ts: None,
                        body: Box::new(body),
                    }));
                }
                Op::BuildPrevious(window_secs) => {
                    let body = vals.pop().unwrap();
                    vals.push(Self(DogwoodIncrementalNodeKind::Previous {
                        window_secs,
                        slot: PrevSlot::new(),
                        body: Box::new(body),
                    }));
                }
                Op::BuildSince(window_secs) => {
                    let rhs = vals.pop().unwrap();
                    let lhs = vals.pop().unwrap();
                    vals.push(Self(DogwoodIncrementalNodeKind::Since {
                        window_secs,
                        latest_ts: None,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    }));
                }
            }
        }
        Some(vals.pop().unwrap())
    }

    /// Advance the stateful node by one monotone event; always updates all subtrees (no short-circuit).
    pub fn step(&mut self, ev: &DogwoodEvent, tp_idx: usize) -> bool {
        enum Op<'a> {
            Enter(&'a mut DogwoodIncrementalNodeKind),
            FinishNot,
            FinishAnd,
            FinishOr,
            FinishFormerly {
                window_secs: i64,
                latest_ts: &'a mut Option<i64>,
            },
            FinishPrevious {
                window_secs: i64,
                slot: &'a mut PrevSlot,
            },
            FinishSince {
                window_secs: i64,
                latest_ts: &'a mut Option<i64>,
            },
        }
        let mut ops = vec![Op::Enter(&mut self.0)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    DogwoodIncrementalNodeKind::InstantClosed(f) => {
                        vals.push(eval_instant_bool(ev, tp_idx, &Vec::new(), f));
                    }
                    DogwoodIncrementalNodeKind::Comparison { op, left, right } => {
                        let a = left.eval_step(ev, tp_idx);
                        let b = right.eval_step(ev, tp_idx);
                        vals.push(eval_comparison(*op, a.as_ref(), b.as_ref()));
                    }
                    DogwoodIncrementalNodeKind::Not(inner) => {
                        ops.push(Op::FinishNot);
                        ops.push(Op::Enter(&mut inner.0));
                    }
                    DogwoodIncrementalNodeKind::And(l, r) => {
                        ops.push(Op::FinishAnd);
                        ops.push(Op::Enter(&mut r.0));
                        ops.push(Op::Enter(&mut l.0));
                    }
                    DogwoodIncrementalNodeKind::Or(l, r) => {
                        ops.push(Op::FinishOr);
                        ops.push(Op::Enter(&mut r.0));
                        ops.push(Op::Enter(&mut l.0));
                    }
                    DogwoodIncrementalNodeKind::Formerly {
                        window_secs,
                        latest_ts,
                        body,
                    } => {
                        ops.push(Op::FinishFormerly {
                            window_secs: *window_secs,
                            latest_ts,
                        });
                        ops.push(Op::Enter(&mut body.0));
                    }
                    DogwoodIncrementalNodeKind::Previous {
                        window_secs,
                        slot,
                        body,
                    } => {
                        ops.push(Op::FinishPrevious {
                            window_secs: *window_secs,
                            slot,
                        });
                        ops.push(Op::Enter(&mut body.0));
                    }
                    DogwoodIncrementalNodeKind::Since {
                        window_secs,
                        latest_ts,
                        lhs,
                        rhs,
                    } => {
                        ops.push(Op::FinishSince {
                            window_secs: *window_secs,
                            latest_ts,
                        });
                        ops.push(Op::Enter(&mut rhs.0));
                        ops.push(Op::Enter(&mut lhs.0));
                    }
                },
                Op::FinishNot => {
                    let v = vals.pop().unwrap();
                    vals.push(!v);
                }
                Op::FinishAnd => {
                    let rv = vals.pop().unwrap();
                    let lv = vals.pop().unwrap();
                    vals.push(lv && rv);
                }
                Op::FinishOr => {
                    let rv = vals.pop().unwrap();
                    let lv = vals.pop().unwrap();
                    vals.push(lv || rv);
                }
                Op::FinishFormerly {
                    window_secs,
                    latest_ts,
                } => {
                    let ok = vals.pop().unwrap();
                    if ok {
                        *latest_ts = Some(ev.ts);
                    } else if let Some(prev) = *latest_ts {
                        if (ev.ts as i128) - (prev as i128) > (window_secs as i128) {
                            *latest_ts = None;
                        }
                    }
                    vals.push(latest_ts.is_some());
                }
                Op::FinishPrevious { window_secs, slot } => {
                    let curr_val = vals.pop().unwrap();
                    if let Some(pts) = slot.prev_ts() {
                        if pts > ev.ts {
                            // Monotonicity is enforced by TemporalAdapter::try_observe; fallback guard.
                            vals.push(false);
                            continue;
                        }
                    }
                    vals.push(slot.step_verified(ev.ts, curr_val, window_secs));
                }
                Op::FinishSince {
                    window_secs,
                    latest_ts,
                } => {
                    let eta = vals.pop().unwrap();
                    let theta = vals.pop().unwrap();
                    if eta {
                        *latest_ts = Some(ev.ts);
                    } else if !theta {
                        *latest_ts = None;
                    } else if let Some(prev) = *latest_ts {
                        if (ev.ts as i128) - (prev as i128) > (window_secs as i128) {
                            *latest_ts = None;
                        }
                    }
                    vals.push(latest_ts.is_some());
                }
            }
        }
        vals.pop().unwrap()
    }
}

/// Partition-local leaf monitor caching the latest verdict and guarding against `i64` span overflow.
#[derive(Debug, Clone)]
pub struct PartitionLeafEngine {
    root: DogwoodIncrementalNode,
    first_ts: Option<i64>,
    last_ts: Option<i64>,
    event_count: usize,
    cached_verdict: bool,
    fell_back: bool,
}

impl PartitionLeafEngine {
    pub fn from_plan(plan: &IncrementalPlan) -> Option<Self> {
        Some(Self {
            root: DogwoodIncrementalNode::from_plan(plan)?,
            first_ts: None,
            last_ts: None,
            event_count: 0,
            cached_verdict: false,
            fell_back: false,
        })
    }

    /// Step the partition leaf engine with one event.
    ///
    /// Returns `false` if runtime overflow or non-monotonicity forces fallback to `eval_checked_bool`/`eval_bool`.
    pub fn step(&mut self, ev: &DogwoodEvent) -> bool {
        if self.fell_back {
            return false;
        }
        if let Some(prev) = self.last_ts {
            if ev.ts < prev {
                self.fell_back = true;
                return false;
            }
        }
        match self.first_ts {
            None => {
                self.first_ts = Some(ev.ts);
            }
            Some(t0) => {
                if ev.ts.checked_sub(t0).is_none() {
                    self.fell_back = true;
                    return false;
                }
            }
        }
        let idx = self.event_count;
        if i64::try_from(idx).is_err() {
            self.fell_back = true;
            return false;
        }
        self.event_count += 1;
        self.last_ts = Some(ev.ts);
        self.cached_verdict = self.root.step(ev, idx);
        true
    }

    pub fn verdict(&self) -> bool {
        self.cached_verdict
    }

    pub fn is_active(&self) -> bool {
        !self.fell_back
    }
}
