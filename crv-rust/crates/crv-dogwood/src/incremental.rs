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

use crate::compiler::{free_vars_collect, is_closed as is_closed_formula};
use crate::eval::{
    Agg, Arith, Cmp, DogwoodEvent, DogwoodFormula, Term, eval_bool_at_tp, eval_comparison,
    eval_rows_at_tp, eval_term_at_tp, validate_formula_field_paths, validate_term_field_paths,
};
#[cfg(verus_keep_ghost)]
use crate::value::clamp_i64_spec;
use crate::value::{DogwoodValue, Row, arith_saturate_i64, clamp_i128_to_i64, lookup};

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

#[inline]
fn evict_fifo_while<T>(
    fifo: &mut VecDeque<T>,
    window_secs: i64,
    now_ts: i64,
    mut ts_of: impl FnMut(&T) -> i64,
    mut on_evict: impl FnMut(T),
) {
    let cutoff = (now_ts as i128) - (window_secs as i128);
    while let Some(front) = fifo.front() {
        if (ts_of(front) as i128) < cutoff {
            if let Some(item) = fifo.pop_front() {
                on_evict(item);
            }
        } else {
            break;
        }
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
        let running_sum = &mut self.running_sum;
        evict_fifo_while(
            &mut self.fifo,
            self.window_secs,
            now_ts,
            |&(ts, _)| ts,
            |(_, old_val)| *running_sum = running_sum.sub(&old_val),
        );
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
        evict_fifo_while(&mut self.fifo, self.window_secs, now_ts, |&ts| ts, |_| {});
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
        let counts = &mut self.counts;
        let distinct_count = &mut self.distinct_count;
        evict_fifo_while(
            &mut self.fifo,
            self.window_secs,
            now_ts,
            |&(ts, _)| ts,
            |(_, key)| {
                if let std::collections::btree_map::Entry::Occupied(mut e) = counts.entry(key) {
                    if *e.get() <= 1 {
                        e.remove();
                        *distinct_count -= 1;
                    } else {
                        *e.get_mut() -= 1;
                    }
                }
            },
        );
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
        let counts = &mut self.counts;
        let running_sum = &mut self.running_sum;
        evict_fifo_while(
            &mut self.fifo,
            self.window_secs,
            now_ts,
            |&(ts, _)| ts,
            |(_, key)| {
                if let std::collections::btree_map::Entry::Occupied(mut e) = counts.entry(key) {
                    if e.get().0 <= 1 {
                        let (_, weight) = e.remove();
                        *running_sum = running_sum.sub(&weight);
                    } else {
                        e.get_mut().0 -= 1;
                    }
                }
            },
        );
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

fn is_closed_term(t: &Term) -> bool {
    let mut free = Vec::new();
    free_vars_collect(Some(t), None, &mut free);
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
// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented via `TermAst`.
pub struct IncrementalTermPlan(pub(crate) TermAst<AggWindowPlan>);

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
pub(crate) enum TermAst<Agg> {
    Pure(Term),
    Arith {
        op: Arith,
        left: Box<TermAst<Agg>>,
        right: Box<TermAst<Agg>>,
    },
    Array(Vec<TermAst<Agg>>),
    Agg(Agg),
}

impl IncrementalTermPlan {
    pub fn kind_name(&self) -> &'static str {
        match &self.0 {
            TermAst::Pure(_) => "Pure",
            TermAst::Arith { .. } => "Arith",
            TermAst::Array(_) => "Array",
            TermAst::Agg(_) => "Agg",
        }
    }
}

/// Opaque static compiled incremental template for a closed `DogwoodFormula` without context/scope fields.
// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented via `FormulaAst`.
pub struct IncrementalPlan(pub(crate) FormulaAst<AggWindowPlan, (), ()>);

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
pub(crate) enum FormulaAst<Agg, W, P> {
    InstantClosed(DogwoodFormula),
    Not(Box<FormulaAst<Agg, W, P>>),
    And(Box<FormulaAst<Agg, W, P>>, Box<FormulaAst<Agg, W, P>>),
    Or(Box<FormulaAst<Agg, W, P>>, Box<FormulaAst<Agg, W, P>>),
    Formerly {
        window_secs: i64,
        state: W,
        body: Box<FormulaAst<Agg, W, P>>,
    },
    Previous {
        window_secs: i64,
        state: P,
        body: Box<FormulaAst<Agg, W, P>>,
    },
    Since {
        window_secs: i64,
        state: W,
        lhs: Box<FormulaAst<Agg, W, P>>,
        rhs: Box<FormulaAst<Agg, W, P>>,
    },
    Comparison {
        op: Cmp,
        left: TermAst<Agg>,
        right: TermAst<Agg>,
    },
}

impl IncrementalPlan {
    pub fn kind_name(&self) -> &'static str {
        match &self.0 {
            FormulaAst::InstantClosed(_) => "InstantClosed",
            FormulaAst::Not(_) => "Not",
            FormulaAst::And(_, _) => "And",
            FormulaAst::Or(_, _) => "Or",
            FormulaAst::Formerly { .. } => "Formerly",
            FormulaAst::Previous { .. } => "Previous",
            FormulaAst::Since { .. } => "Since",
            FormulaAst::Comparison { .. } => "Comparison",
        }
    }
}

#[inline]
fn term_ast_is_leaf<Agg>(n: &TermAst<Agg>) -> bool {
    matches!(n, TermAst::Pure(_) | TermAst::Agg(_))
}

#[inline]
fn drain_term_ast<Agg>(n: &mut TermAst<Agg>, stack: &mut Vec<TermAst<Agg>>) {
    match n {
        TermAst::Pure(_) | TermAst::Agg(_) => {}
        TermAst::Arith { left, right, .. } => {
            if !term_ast_is_leaf(right) {
                stack.push(std::mem::replace(
                    right.as_mut(),
                    TermAst::Pure(Term::Wildcard),
                ));
            }
            if !term_ast_is_leaf(left) {
                stack.push(std::mem::replace(
                    left.as_mut(),
                    TermAst::Pure(Term::Wildcard),
                ));
            }
        }
        TermAst::Array(items) => {
            for mut it in std::mem::take(items) {
                if !term_ast_is_leaf(&it) {
                    stack.push(std::mem::replace(&mut it, TermAst::Pure(Term::Wildcard)));
                }
            }
        }
    }
}

impl<Agg> Drop for TermAst<Agg> {
    fn drop(&mut self) {
        if term_ast_is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_term_ast(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_term_ast(&mut node, &mut stack);
        }
    }
}

impl<Agg: Clone> Clone for TermAst<Agg> {
    fn clone(&self) -> Self {
        enum Op<'a, Agg> {
            Enter(&'a TermAst<Agg>),
            BuildArith(Arith),
            BuildArray(usize),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<TermAst<Agg>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    TermAst::Pure(t) => vals.push(TermAst::Pure(t.clone())),
                    TermAst::Agg(a) => vals.push(TermAst::Agg(a.clone())),
                    TermAst::Arith { op, left, right } => {
                        ops.push(Op::BuildArith(*op));
                        ops.push(Op::Enter(right));
                        ops.push(Op::Enter(left));
                    }
                    TermAst::Array(items) => {
                        ops.push(Op::BuildArray(items.len()));
                        for it in items.iter().rev() {
                            ops.push(Op::Enter(it));
                        }
                    }
                },
                Op::BuildArith(op) => {
                    let right = vals.pop().unwrap();
                    let left = vals.pop().unwrap();
                    vals.push(TermAst::Arith {
                        op,
                        left: Box::new(left),
                        right: Box::new(right),
                    });
                }
                Op::BuildArray(n) => {
                    let start = vals.len() - n;
                    let items: Vec<TermAst<Agg>> = vals.drain(start..).collect();
                    vals.push(TermAst::Array(items));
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

impl<Agg: core::fmt::Debug> core::fmt::Debug for TermAst<Agg> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a, Agg> {
            Enter(&'a TermAst<Agg>),
            Str(&'static str),
            Arith(Arith),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Arith(op) => core::fmt::Debug::fmt(&op, f)?,
                Tok::Enter(node) => match node {
                    TermAst::Pure(t) => f.debug_tuple("Pure").field(t).finish()?,
                    TermAst::Agg(a) => f.debug_tuple("Agg").field(a).finish()?,
                    TermAst::Arith { op, left, right } => {
                        f.write_str("Arith { op: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(right));
                        stack.push(Tok::Str(", right: "));
                        stack.push(Tok::Enter(left));
                        stack.push(Tok::Str(", left: "));
                        stack.push(Tok::Arith(*op));
                    }
                    TermAst::Array(items) => {
                        f.write_str("Array([")?;
                        stack.push(Tok::Str("])"));
                        for (idx, it) in items.iter().enumerate().rev() {
                            stack.push(Tok::Enter(it));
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

impl<Agg: PartialEq> PartialEq for TermAst<Agg> {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (TermAst::Pure(x), TermAst::Pure(y)) if x == y => {}
                (TermAst::Agg(x), TermAst::Agg(y)) if x == y => {}
                (
                    TermAst::Arith {
                        op: o1,
                        left: l1,
                        right: r1,
                    },
                    TermAst::Arith {
                        op: o2,
                        left: l2,
                        right: r2,
                    },
                ) if o1 == o2 => {
                    stack.push((r1.as_ref(), r2.as_ref()));
                    stack.push((l1.as_ref(), l2.as_ref()));
                }
                (TermAst::Array(xs), TermAst::Array(ys)) if xs.len() == ys.len() => {
                    for (x, y) in xs.iter().zip(ys.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl<Agg: Eq> Eq for TermAst<Agg> {}

impl PartialEq for IncrementalTermPlan {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for IncrementalTermPlan {}

#[inline]
fn formula_ast_is_leaf<Agg, W, P>(n: &FormulaAst<Agg, W, P>) -> bool {
    matches!(
        n,
        FormulaAst::InstantClosed(_) | FormulaAst::Comparison { .. }
    )
}

#[inline]
fn drain_formula_ast<Agg, W, P>(
    n: &mut FormulaAst<Agg, W, P>,
    stack: &mut Vec<FormulaAst<Agg, W, P>>,
) {
    match n {
        FormulaAst::InstantClosed(_) | FormulaAst::Comparison { .. } => {}
        FormulaAst::Not(inner)
        | FormulaAst::Formerly { body: inner, .. }
        | FormulaAst::Previous { body: inner, .. } => {
            if !formula_ast_is_leaf(inner) {
                stack.push(std::mem::replace(
                    inner.as_mut(),
                    FormulaAst::InstantClosed(DogwoodFormula::Tp(String::new())),
                ));
            }
        }
        FormulaAst::And(l, r) | FormulaAst::Or(l, r) | FormulaAst::Since { lhs: l, rhs: r, .. } => {
            if !formula_ast_is_leaf(r) {
                stack.push(std::mem::replace(
                    r.as_mut(),
                    FormulaAst::InstantClosed(DogwoodFormula::Tp(String::new())),
                ));
            }
            if !formula_ast_is_leaf(l) {
                stack.push(std::mem::replace(
                    l.as_mut(),
                    FormulaAst::InstantClosed(DogwoodFormula::Tp(String::new())),
                ));
            }
        }
    }
}

impl<Agg, W, P> Drop for FormulaAst<Agg, W, P> {
    fn drop(&mut self) {
        if formula_ast_is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_formula_ast(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_formula_ast(&mut node, &mut stack);
        }
    }
}

impl<Agg: Clone, W: Clone, P: Clone> Clone for FormulaAst<Agg, W, P> {
    fn clone(&self) -> Self {
        enum Op<'a, Agg, W, P> {
            Enter(&'a FormulaAst<Agg, W, P>),
            BuildNot,
            BuildAnd,
            BuildOr,
            BuildFormerly(i64, W),
            BuildPrevious(i64, P),
            BuildSince(i64, W),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<FormulaAst<Agg, W, P>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    FormulaAst::InstantClosed(f) => {
                        vals.push(FormulaAst::InstantClosed(f.clone()));
                    }
                    FormulaAst::Comparison { op, left, right } => {
                        vals.push(FormulaAst::Comparison {
                            op: *op,
                            left: left.clone(),
                            right: right.clone(),
                        });
                    }
                    FormulaAst::Not(inner) => {
                        ops.push(Op::BuildNot);
                        ops.push(Op::Enter(inner));
                    }
                    FormulaAst::And(l, r) => {
                        ops.push(Op::BuildAnd);
                        ops.push(Op::Enter(r));
                        ops.push(Op::Enter(l));
                    }
                    FormulaAst::Or(l, r) => {
                        ops.push(Op::BuildOr);
                        ops.push(Op::Enter(r));
                        ops.push(Op::Enter(l));
                    }
                    FormulaAst::Formerly {
                        window_secs,
                        state,
                        body,
                    } => {
                        ops.push(Op::BuildFormerly(*window_secs, state.clone()));
                        ops.push(Op::Enter(body));
                    }
                    FormulaAst::Previous {
                        window_secs,
                        state,
                        body,
                    } => {
                        ops.push(Op::BuildPrevious(*window_secs, state.clone()));
                        ops.push(Op::Enter(body));
                    }
                    FormulaAst::Since {
                        window_secs,
                        state,
                        lhs,
                        rhs,
                    } => {
                        ops.push(Op::BuildSince(*window_secs, state.clone()));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                },
                Op::BuildNot => {
                    let inner = vals.pop().unwrap();
                    vals.push(FormulaAst::Not(Box::new(inner)));
                }
                Op::BuildAnd => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(FormulaAst::And(Box::new(l), Box::new(r)));
                }
                Op::BuildOr => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(FormulaAst::Or(Box::new(l), Box::new(r)));
                }
                Op::BuildFormerly(window_secs, state) => {
                    let body = vals.pop().unwrap();
                    vals.push(FormulaAst::Formerly {
                        window_secs,
                        state,
                        body: Box::new(body),
                    });
                }
                Op::BuildPrevious(window_secs, state) => {
                    let body = vals.pop().unwrap();
                    vals.push(FormulaAst::Previous {
                        window_secs,
                        state,
                        body: Box::new(body),
                    });
                }
                Op::BuildSince(window_secs, state) => {
                    let rhs = vals.pop().unwrap();
                    let lhs = vals.pop().unwrap();
                    vals.push(FormulaAst::Since {
                        window_secs,
                        state,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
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

impl<Agg: core::fmt::Debug, W: core::fmt::Debug, P: core::fmt::Debug> core::fmt::Debug
    for FormulaAst<Agg, W, P>
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a, Agg, W, P> {
            Enter(&'a FormulaAst<Agg, W, P>),
            Str(&'static str),
            I64(i64),
            WState(&'a W),
            PState(&'a P),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::I64(v) => core::fmt::Debug::fmt(&v, f)?,
                Tok::WState(w) => core::fmt::Debug::fmt(w, f)?,
                Tok::PState(p) => core::fmt::Debug::fmt(p, f)?,
                Tok::Enter(node) => match node {
                    FormulaAst::InstantClosed(inner) => {
                        f.debug_tuple("InstantClosed").field(inner).finish()?
                    }
                    FormulaAst::Comparison { op, left, right } => f
                        .debug_struct("Comparison")
                        .field("op", op)
                        .field("left", left)
                        .field("right", right)
                        .finish()?,
                    FormulaAst::Not(inner) => {
                        f.write_str("Not(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(inner));
                    }
                    FormulaAst::And(l, r) => {
                        f.write_str("And(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(r));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(l));
                    }
                    FormulaAst::Or(l, r) => {
                        f.write_str("Or(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(r));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(l));
                    }
                    FormulaAst::Formerly {
                        window_secs,
                        state,
                        body,
                    } => {
                        f.write_str("Formerly { window_secs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(body));
                        stack.push(Tok::Str(", body: "));
                        stack.push(Tok::WState(state));
                        stack.push(Tok::Str(", state: "));
                        stack.push(Tok::I64(*window_secs));
                    }
                    FormulaAst::Previous {
                        window_secs,
                        state,
                        body,
                    } => {
                        f.write_str("Previous { window_secs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(body));
                        stack.push(Tok::Str(", body: "));
                        stack.push(Tok::PState(state));
                        stack.push(Tok::Str(", state: "));
                        stack.push(Tok::I64(*window_secs));
                    }
                    FormulaAst::Since {
                        window_secs,
                        state,
                        lhs,
                        rhs,
                    } => {
                        f.write_str("Since { window_secs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                        stack.push(Tok::Str(", lhs: "));
                        stack.push(Tok::WState(state));
                        stack.push(Tok::Str(", state: "));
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

impl<Agg: PartialEq, W: PartialEq, P: PartialEq> PartialEq for FormulaAst<Agg, W, P> {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (FormulaAst::InstantClosed(x), FormulaAst::InstantClosed(y)) if x == y => {}
                (
                    FormulaAst::Comparison {
                        op: o1,
                        left: l1,
                        right: r1,
                    },
                    FormulaAst::Comparison {
                        op: o2,
                        left: l2,
                        right: r2,
                    },
                ) if o1 == o2 && l1 == l2 && r1 == r2 => {}
                (FormulaAst::Not(x), FormulaAst::Not(y)) => {
                    stack.push((x.as_ref(), y.as_ref()))
                }
                (FormulaAst::And(l1, r1), FormulaAst::And(l2, r2))
                | (FormulaAst::Or(l1, r1), FormulaAst::Or(l2, r2)) => {
                    stack.push((r1.as_ref(), r2.as_ref()));
                    stack.push((l1.as_ref(), l2.as_ref()));
                }
                (
                    FormulaAst::Formerly {
                        window_secs: w1,
                        state: s1,
                        body: b1,
                    },
                    FormulaAst::Formerly {
                        window_secs: w2,
                        state: s2,
                        body: b2,
                    },
                ) if w1 == w2 && s1 == s2 => stack.push((b1.as_ref(), b2.as_ref())),
                (
                    FormulaAst::Previous {
                        window_secs: w1,
                        state: s1,
                        body: b1,
                    },
                    FormulaAst::Previous {
                        window_secs: w2,
                        state: s2,
                        body: b2,
                    },
                ) if w1 == w2 && s1 == s2 => stack.push((b1.as_ref(), b2.as_ref())),
                (
                    FormulaAst::Since {
                        window_secs: w1,
                        state: s1,
                        lhs: l1,
                        rhs: r1,
                    },
                    FormulaAst::Since {
                        window_secs: w2,
                        state: s2,
                        lhs: l2,
                        rhs: r2,
                    },
                ) if w1 == w2 && s1 == s2 => {
                    stack.push((r1.as_ref(), r2.as_ref()));
                    stack.push((l1.as_ref(), l2.as_ref()));
                }
                _ => return false,
            }
        }
        true
    }
}

impl<Agg: Eq, W: Eq, P: Eq> Eq for FormulaAst<Agg, W, P> {}

impl PartialEq for IncrementalPlan {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for IncrementalPlan {}

fn make_dedup_plan(
    kind: &Agg,
    window_secs: i64,
    for_vars: &[String],
    since_lhs: Option<DogwoodFormula>,
    producer: DogwoodFormula,
) -> AggWindowPlan {
    match kind {
        Agg::Count => AggWindowPlan(AggWindowPlanKind::DedupCount {
            window_secs,
            for_vars: for_vars.to_vec(),
            since_lhs,
            producer,
        }),
        Agg::Sum(col) => AggWindowPlan(AggWindowPlanKind::DedupSum {
            window_secs,
            col: col.clone(),
            for_vars: for_vars.to_vec(),
            since_lhs,
            producer,
        }),
    }
}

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
            Some(make_dedup_plan(
                kind,
                secs,
                for_vars,
                None,
                inner.as_ref().clone(),
            ))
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
            Some(make_dedup_plan(
                kind,
                secs,
                for_vars,
                Some(lhs.as_ref().clone()),
                rhs.as_ref().clone(),
            ))
        }
        _ => None,
    }
}

enum BuildTerm<'a> {
    Pure(&'a Term),
    Plan(TermAst<AggWindowPlan>),
}

impl<'a> BuildTerm<'a> {
    fn into_ast(self) -> TermAst<AggWindowPlan> {
        match self {
            BuildTerm::Pure(t) => TermAst::Pure(t.clone()),
            BuildTerm::Plan(p) => p,
        }
    }
}

fn compile_term_ast_inner(t: &Term) -> Option<TermAst<AggWindowPlan>> {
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
                    vals.push(BuildTerm::Plan(TermAst::Agg(plan)));
                }
            },
            Op::BuildArith(orig, op) => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                if matches!(l, BuildTerm::Pure(_)) && matches!(r, BuildTerm::Pure(_)) {
                    vals.push(BuildTerm::Pure(orig));
                } else {
                    vals.push(BuildTerm::Plan(TermAst::Arith {
                        op,
                        left: Box::new(l.into_ast()),
                        right: Box::new(r.into_ast()),
                    }));
                }
            }
            Op::BuildArray(orig, n) => {
                let start = vals.len() - n;
                let children: Vec<BuildTerm<'_>> = vals.drain(start..).collect();
                if children.iter().all(|c| matches!(c, BuildTerm::Pure(_))) {
                    vals.push(BuildTerm::Pure(orig));
                } else {
                    let plans: Vec<TermAst<AggWindowPlan>> =
                        children.into_iter().map(BuildTerm::into_ast).collect();
                    vals.push(BuildTerm::Plan(TermAst::Array(plans)));
                }
            }
        }
    }
    Some(vals.pop().unwrap().into_ast())
}

/// Statically analyze and compile a closed `Term` without context/scope fields into an
/// opaque [`IncrementalTermPlan`].
pub fn compile_incremental_term_plan(term: &Term) -> Option<IncrementalTermPlan> {
    validate_term_field_paths(term).ok()?;
    if !is_closed_term(term) || ast_has_context_or_scope(Some(term), None) {
        return None;
    }
    compile_term_ast_inner(term).map(IncrementalTermPlan)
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
        Ast(FormulaAst<AggWindowPlan, (), ()>),
    }
    impl<'a> BuildPlan<'a> {
        fn into_ast(self) -> FormulaAst<AggWindowPlan, (), ()> {
            match self {
                BuildPlan::Pure(f) => FormulaAst::InstantClosed(f.clone()),
                BuildPlan::Ast(p) => p,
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
                    let lp = compile_term_ast_inner(left)?;
                    let rp = compile_term_ast_inner(right)?;
                    if matches!(lp, TermAst::Pure(_)) && matches!(rp, TermAst::Pure(_)) {
                        vals.push(BuildPlan::Pure(node));
                    } else {
                        vals.push(BuildPlan::Ast(FormulaAst::Comparison {
                            op: *op,
                            left: lp,
                            right: rp,
                        }));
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
                    vals.push(BuildPlan::Ast(FormulaAst::Not(Box::new(inner.into_ast()))));
                }
            }
            Op::BuildAnd(orig) => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                if matches!(l, BuildPlan::Pure(_)) && matches!(r, BuildPlan::Pure(_)) {
                    vals.push(BuildPlan::Pure(orig));
                } else {
                    vals.push(BuildPlan::Ast(FormulaAst::And(
                        Box::new(l.into_ast()),
                        Box::new(r.into_ast()),
                    )));
                }
            }
            Op::BuildOr(orig) => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                if matches!(l, BuildPlan::Pure(_)) && matches!(r, BuildPlan::Pure(_)) {
                    vals.push(BuildPlan::Pure(orig));
                } else {
                    vals.push(BuildPlan::Ast(FormulaAst::Or(
                        Box::new(l.into_ast()),
                        Box::new(r.into_ast()),
                    )));
                }
            }
            Op::BuildFormerly(window_secs) => {
                let body = vals.pop().unwrap().into_ast();
                vals.push(BuildPlan::Ast(FormulaAst::Formerly {
                    window_secs,
                    state: (),
                    body: Box::new(body),
                }));
            }
            Op::BuildPrevious(window_secs) => {
                let body = vals.pop().unwrap().into_ast();
                vals.push(BuildPlan::Ast(FormulaAst::Previous {
                    window_secs,
                    state: (),
                    body: Box::new(body),
                }));
            }
            Op::BuildSince(window_secs) => {
                let rhs = vals.pop().unwrap().into_ast();
                let lhs = vals.pop().unwrap().into_ast();
                vals.push(BuildPlan::Ast(FormulaAst::Since {
                    window_secs,
                    state: (),
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                }));
            }
        }
    }
    Some(IncrementalPlan(vals.pop().unwrap().into_ast()))
}

pub fn is_incrementally_supported(formula: &DogwoodFormula) -> bool {
    compile_incremental_plan(formula).is_some()
}

// ---------------------------------------------------------------------------
// Stateful incremental AST runtime
// ---------------------------------------------------------------------------

#[inline]
fn row_int_col(row: &Row, col: &str) -> ExactInt {
    ExactInt::from_i64(lookup(row, col).and_then(DogwoodValue::as_int).unwrap_or(0))
}

fn collect_dedup_rows<T>(
    ev: &DogwoodEvent,
    tp_idx: usize,
    for_vars: &[String],
    since_lhs: Option<&DogwoodFormula>,
    producer: &DogwoodFormula,
    clear_window: impl FnOnce(),
    mut map_item: impl FnMut(DedupKey, &Row) -> T,
) -> Vec<T> {
    let empty_env = Vec::new();
    if let Some(lhs) = since_lhs {
        if !eval_bool_at_tp(ev, tp_idx, &empty_env, lhs) {
            clear_window();
        }
    }
    let rows = eval_rows_at_tp(ev, tp_idx, &empty_env, producer);
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(rows.len());
    for row in &rows {
        let key = DedupKey::from_projected_row(for_vars, row);
        if seen.insert(key.clone()) {
            out.push(map_item(key, row));
        }
    }
    out
}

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
                AggWindowEngineKind::PinnedExactCount {
                    window: ExactCountWindow::new(*window_secs)?,
                    base: base.clone(),
                }
            }
            AggWindowPlanKind::PinnedExactSum {
                window_secs,
                col,
                base,
            } => AggWindowEngineKind::PinnedExactSum {
                window: ExactSumWindow::new(*window_secs)?,
                col: col.clone(),
                base: base.clone(),
            },
            AggWindowPlanKind::DedupCount {
                window_secs,
                for_vars,
                since_lhs,
                producer,
            } => AggWindowEngineKind::DedupCount {
                window: DedupCountWindow::new(*window_secs)?,
                for_vars: for_vars.clone(),
                since_lhs: since_lhs.clone(),
                producer: producer.clone(),
            },
            AggWindowPlanKind::DedupSum {
                window_secs,
                col,
                for_vars,
                since_lhs,
                producer,
            } => AggWindowEngineKind::DedupSum {
                window: DedupSumWindow::new(*window_secs)?,
                col: col.clone(),
                for_vars: for_vars.clone(),
                since_lhs: since_lhs.clone(),
                producer: producer.clone(),
            },
        };
        Some(Self(kind))
    }

    pub fn step(&mut self, ev: &DogwoodEvent, tp_idx: usize) -> i64 {
        let empty_env = Vec::new();
        match &mut self.0 {
            AggWindowEngineKind::PinnedExactCount { window, base } => {
                let present = base
                    .as_ref()
                    .is_none_or(|f| !eval_rows_at_tp(ev, tp_idx, &empty_env, f).is_empty());
                window.step(ev.ts, present)
            }
            AggWindowEngineKind::PinnedExactSum { window, col, base } => {
                let contrib = match base {
                    None => Some(ExactInt::zero()),
                    Some(f) => eval_rows_at_tp(ev, tp_idx, &empty_env, f)
                        .first()
                        .map(|row| row_int_col(row, col)),
                };
                window.step(ev.ts, contrib)
            }
            AggWindowEngineKind::DedupCount {
                window,
                for_vars,
                since_lhs,
                producer,
            } => {
                let keys = collect_dedup_rows(
                    ev,
                    tp_idx,
                    for_vars,
                    since_lhs.as_ref(),
                    producer,
                    || window.clear(),
                    |key, _| key,
                );
                window.step_batch(ev.ts, keys)
            }
            AggWindowEngineKind::DedupSum {
                window,
                col,
                for_vars,
                since_lhs,
                producer,
            } => {
                let items = collect_dedup_rows(
                    ev,
                    tp_idx,
                    for_vars,
                    since_lhs.as_ref(),
                    producer,
                    || window.clear(),
                    |key, row| (key, row_int_col(row, col)),
                );
                window.step_batch(ev.ts, items)
            }
        }
    }
}

/// Stateful incremental term evaluator encapsulating nested aggregate engines.
// Explicit iterative Drop, Clone, Debug implemented via `TermAst`.
pub struct IncrementalTermNode(TermAst<AggWindowEngine>);

impl Clone for IncrementalTermNode {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl core::fmt::Debug for IncrementalTermNode {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("IncrementalTermNode(")?;
        core::fmt::Debug::fmt(&self.0, f)?;
        f.write_str(")")
    }
}

fn term_ast_from_plan(ast: &TermAst<AggWindowPlan>) -> Option<TermAst<AggWindowEngine>> {
    enum Op<'a> {
        Enter(&'a TermAst<AggWindowPlan>),
        BuildArith(Arith),
        BuildArray(usize),
    }
    let mut ops = vec![Op::Enter(ast)];
    let mut vals: Vec<TermAst<AggWindowEngine>> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                TermAst::Pure(t) => vals.push(TermAst::Pure(t.clone())),
                TermAst::Arith { op, left, right } => {
                    ops.push(Op::BuildArith(*op));
                    ops.push(Op::Enter(right));
                    ops.push(Op::Enter(left));
                }
                TermAst::Array(items) => {
                    ops.push(Op::BuildArray(items.len()));
                    for it in items.iter().rev() {
                        ops.push(Op::Enter(it));
                    }
                }
                TermAst::Agg(agg) => vals.push(TermAst::Agg(AggWindowEngine::from_plan(agg)?)),
            },
            Op::BuildArith(op) => {
                let right = vals.pop().unwrap();
                let left = vals.pop().unwrap();
                vals.push(TermAst::Arith {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                });
            }
            Op::BuildArray(n) => {
                let start = vals.len() - n;
                let items: Vec<TermAst<AggWindowEngine>> = vals.drain(start..).collect();
                vals.push(TermAst::Array(items));
            }
        }
    }
    Some(vals.pop().unwrap())
}

impl TermAst<AggWindowEngine> {
    fn eval_step(&mut self, ev: &DogwoodEvent, tp_idx: usize) -> Option<DogwoodValue> {
        enum Op<'a> {
            Enter(&'a mut TermAst<AggWindowEngine>),
            FinishArith(Arith),
            FinishArray(usize),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<Option<DogwoodValue>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    TermAst::Pure(t) => {
                        vals.push(eval_term_at_tp(ev, tp_idx, &Vec::new(), t));
                    }
                    TermAst::Agg(engine) => {
                        vals.push(Some(DogwoodValue::Int(engine.step(ev, tp_idx))));
                    }
                    TermAst::Arith { op, left, right } => {
                        ops.push(Op::FinishArith(*op));
                        ops.push(Op::Enter(right));
                        ops.push(Op::Enter(left));
                    }
                    TermAst::Array(items) => {
                        ops.push(Op::FinishArray(items.len()));
                        for it in items.iter_mut().rev() {
                            ops.push(Op::Enter(it));
                        }
                    }
                },
                Op::FinishArith(op) => {
                    let rv = vals.pop().unwrap();
                    let lv = vals.pop().unwrap();
                    let res = match (lv.and_then(|v| v.as_int()), rv.and_then(|v| v.as_int())) {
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
                    vals.push(ok.then_some(DogwoodValue::Array(out)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl IncrementalTermNode {
    pub fn from_plan(plan: &IncrementalTermPlan) -> Option<Self> {
        term_ast_from_plan(&plan.0).map(Self)
    }

    pub fn eval_step(&mut self, ev: &DogwoodEvent, tp_idx: usize) -> Option<DogwoodValue> {
        self.0.eval_step(ev, tp_idx)
    }
}

/// Per-partition incremental evaluator node matching `eval_bool` on closed fragments
/// while keeping mutable temporal/aggregate node state private.
// Explicit iterative Drop, Clone, Debug implemented via `FormulaAst`.
pub struct DogwoodIncrementalNode(FormulaAst<AggWindowEngine, Option<i64>, PrevSlot>);

impl Clone for DogwoodIncrementalNode {
    fn clone(&self) -> Self {
        Self(self.0.clone())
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
            Enter(&'a FormulaAst<AggWindowPlan, (), ()>),
            BuildNot,
            BuildAnd,
            BuildOr,
            BuildFormerly(i64),
            BuildPrevious(i64),
            BuildSince(i64),
        }
        let mut ops = vec![Op::Enter(&plan.0)];
        let mut vals: Vec<FormulaAst<AggWindowEngine, Option<i64>, PrevSlot>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    FormulaAst::InstantClosed(f) => {
                        vals.push(FormulaAst::InstantClosed(f.clone()));
                    }
                    FormulaAst::Comparison { op, left, right } => {
                        vals.push(FormulaAst::Comparison {
                            op: *op,
                            left: term_ast_from_plan(left)?,
                            right: term_ast_from_plan(right)?,
                        });
                    }
                    FormulaAst::Not(inner) => {
                        ops.push(Op::BuildNot);
                        ops.push(Op::Enter(inner));
                    }
                    FormulaAst::And(l, r) => {
                        ops.push(Op::BuildAnd);
                        ops.push(Op::Enter(r));
                        ops.push(Op::Enter(l));
                    }
                    FormulaAst::Or(l, r) => {
                        ops.push(Op::BuildOr);
                        ops.push(Op::Enter(r));
                        ops.push(Op::Enter(l));
                    }
                    FormulaAst::Formerly {
                        window_secs, body, ..
                    } => {
                        ops.push(Op::BuildFormerly(*window_secs));
                        ops.push(Op::Enter(body));
                    }
                    FormulaAst::Previous {
                        window_secs, body, ..
                    } => {
                        ops.push(Op::BuildPrevious(*window_secs));
                        ops.push(Op::Enter(body));
                    }
                    FormulaAst::Since {
                        window_secs,
                        lhs,
                        rhs,
                        ..
                    } => {
                        ops.push(Op::BuildSince(*window_secs));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                },
                Op::BuildNot => {
                    let inner = vals.pop().unwrap();
                    vals.push(FormulaAst::Not(Box::new(inner)));
                }
                Op::BuildAnd => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(FormulaAst::And(Box::new(l), Box::new(r)));
                }
                Op::BuildOr => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(FormulaAst::Or(Box::new(l), Box::new(r)));
                }
                Op::BuildFormerly(window_secs) => {
                    let body = vals.pop().unwrap();
                    vals.push(FormulaAst::Formerly {
                        window_secs,
                        state: None,
                        body: Box::new(body),
                    });
                }
                Op::BuildPrevious(window_secs) => {
                    let body = vals.pop().unwrap();
                    vals.push(FormulaAst::Previous {
                        window_secs,
                        state: PrevSlot::new(),
                        body: Box::new(body),
                    });
                }
                Op::BuildSince(window_secs) => {
                    let rhs = vals.pop().unwrap();
                    let lhs = vals.pop().unwrap();
                    vals.push(FormulaAst::Since {
                        window_secs,
                        state: None,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    });
                }
            }
        }
        Some(Self(vals.pop().unwrap()))
    }

    /// Advance the stateful node by one monotone event; always updates all subtrees (no short-circuit).
    pub fn step(&mut self, ev: &DogwoodEvent, tp_idx: usize) -> bool {
        enum Op<'a> {
            Enter(&'a mut FormulaAst<AggWindowEngine, Option<i64>, PrevSlot>),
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
                    FormulaAst::InstantClosed(f) => {
                        vals.push(eval_bool_at_tp(ev, tp_idx, &Vec::new(), f));
                    }
                    FormulaAst::Comparison { op, left, right } => {
                        let a = left.eval_step(ev, tp_idx);
                        let b = right.eval_step(ev, tp_idx);
                        vals.push(eval_comparison(*op, a.as_ref(), b.as_ref()));
                    }
                    FormulaAst::Not(inner) => {
                        ops.push(Op::FinishNot);
                        ops.push(Op::Enter(inner));
                    }
                    FormulaAst::And(l, r) => {
                        ops.push(Op::FinishAnd);
                        ops.push(Op::Enter(r));
                        ops.push(Op::Enter(l));
                    }
                    FormulaAst::Or(l, r) => {
                        ops.push(Op::FinishOr);
                        ops.push(Op::Enter(r));
                        ops.push(Op::Enter(l));
                    }
                    FormulaAst::Formerly {
                        window_secs,
                        state: latest_ts,
                        body,
                    } => {
                        ops.push(Op::FinishFormerly {
                            window_secs: *window_secs,
                            latest_ts,
                        });
                        ops.push(Op::Enter(body));
                    }
                    FormulaAst::Previous {
                        window_secs,
                        state: slot,
                        body,
                    } => {
                        ops.push(Op::FinishPrevious {
                            window_secs: *window_secs,
                            slot,
                        });
                        ops.push(Op::Enter(body));
                    }
                    FormulaAst::Since {
                        window_secs,
                        state: latest_ts,
                        lhs,
                        rhs,
                    } => {
                        ops.push(Op::FinishSince {
                            window_secs: *window_secs,
                            latest_ts,
                        });
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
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
