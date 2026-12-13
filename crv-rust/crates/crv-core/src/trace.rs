//! Indexed non-decreasing traces (`IndexedTrace`, Mode B), strict timestamp
//! equivalence predicates (Mode A), and window-local trace slicing (`slice_trace`)
//! preserving equal-timestamp ties and rebasing `base_idx`.
//!
//! Extracted from `crv-lean/CrvBase.lean`, `CrvBlock1/StrictBridge.lean`, and
//! `CrvBlock1/HorizonLocality.lean`.

use std::sync::Arc;

use vstd::prelude::*;

use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_add, rat_eq, rat_le, rat_lt, rat_sub, rat_wf, rat_zero};

verus! {

/// Relation tuples at one timepoint indexed by relation name.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Snapshot {
    pub(crate) relations: Arc<Vec<(String, Vec<Vec<ExactRat>>)>>,
}

impl Snapshot {
    pub closed spec fn relations_spec(&self) -> Seq<(String, Vec<Vec<ExactRat>>)> {
        self.relations@
    }

    pub fn relations(&self) -> (out: &[(String, Vec<Vec<ExactRat>>)])
        ensures
            out@ == self.relations_spec(),
    {
        self.relations.as_slice()
    }
}

impl Snapshot {
    /// Returns the rows of the first matching relation name.
    pub fn tuples_for(&self, rel: &str) -> (out: &[Vec<ExactRat>])
        ensures
            (exists|i: int| 0 <= i < self.relations_spec().len()
                && #[trigger] self.relations_spec()[i].0@ == rel@)
            ==> (exists|i: int| 0 <= i < self.relations_spec().len()
                && #[trigger] self.relations_spec()[i].0@ == rel@
                && (forall|j: int| 0 <= j < i ==> #[trigger] self.relations_spec()[j].0@ != rel@)
                && out@ == self.relations_spec()[i].1@),
            (forall|i: int| 0 <= i < self.relations_spec().len()
                ==> #[trigger] self.relations_spec()[i].0@ != rel@) ==> out@.len() == 0,
    {
        let relations = self.relations();
        let mut i = 0usize;
        while i < relations.len()
            invariant
                i <= relations@.len(), relations@ == self.relations_spec(),
                forall|j: int| 0 <= j < i ==> #[trigger] self.relations_spec()[j].0@ != rel@,
            decreases relations@.len() - i,
        {
            let item = &relations[i];
            if item.0.as_str() == rel {
                let out = item.1.as_slice();
                assert(self.relations_spec()[i as int].0@ == rel@);
                return out;
            }
            i += 1;
        }
        &[]
    }
}

} // verus!

impl Snapshot {
    pub fn new() -> Self {
        Self {
            relations: Arc::new(Vec::new()),
        }
    }

    pub fn insert(&mut self, rel: impl Into<String>, tuples: Vec<Vec<ExactRat>>) {
        let name = rel.into();
        let relations = Arc::make_mut(&mut self.relations);
        for (existing, slot) in relations.iter_mut() {
            if *existing == name {
                *slot = tuples;
                return;
            }
        }
        relations.push((name, tuples));
    }

    /// Checked relation insertion rejecting any tuple containing non-well-formed rationals
    /// (`den <= 0`) without mutating `self`.
    pub fn try_insert(
        &mut self,
        rel: impl Into<String>,
        tuples: Vec<Vec<ExactRat>>,
    ) -> Result<(), &'static str> {
        let valid = tuples
            .iter()
            .all(|t| t.iter().all(|v| exact_rat_is_wf(v)));
        if !valid {
            return Err("snapshot tuple contains non-well-formed rational");
        }
        self.insert(rel, tuples);
        Ok(())
    }

    pub fn is_wf(&self) -> bool {
        snapshot_is_wf(self)
    }

    pub fn holds(&self, rel: &str, tuple: &[ExactRat]) -> bool {
        self.is_wf() && tuple.iter().all(exact_rat_is_wf) && self.holds_wf(rel, tuple)
    }

    /// Checked relation membership rejecting malformed snapshots or tuples (`den <= 0`).
    pub fn try_holds(&self, rel: &str, tuple: &[ExactRat]) -> Result<bool, &'static str> {
        if !self.is_wf() {
            return Err("snapshot contains non-well-formed rational");
        }
        if !tuple.iter().all(exact_rat_is_wf) {
            return Err("query tuple contains non-well-formed rational");
        }
        Ok(self.holds_wf(rel, tuple))
    }

    fn collect_active_domain_values(&self, filter_wf: bool) -> Vec<ExactRat> {
        let mut out = Vec::new();
        for (_, tuples) in self.relations.iter() {
            for t in tuples {
                for v in t {
                    if filter_wf && !exact_rat_is_wf(v) {
                        continue;
                    }
                    if !out.iter().any(|existing: &ExactRat| existing.eq_rat(v)) {
                        out.push(v.clone());
                    }
                }
            }
        }
        out
    }

    /// Collect deduplicated well-formed active-domain values across `self` (filtering out
    /// any `!exact_rat_is_wf` entry).
    pub fn active_domain_values(&self) -> Vec<ExactRat> {
        self.collect_active_domain_values(true)
    }

    /// Checked active-domain extraction returning `Err` if `self` contains any
    /// non-well-formed rational (`den <= 0`).
    pub fn try_active_domain_values(&self) -> Result<Vec<ExactRat>, &'static str> {
        if !self.is_wf() {
            return Err("snapshot contains non-well-formed rational");
        }
        Ok(self.collect_active_domain_values(false))
    }
}

verus! {

fn clone_snapshot(s: &Snapshot) -> (res: Snapshot)
    ensures
        res == *s,
{
    Snapshot { relations: s.relations.clone() }
}

/// Runtime check for `ExactRat::wf()` (`den > 0`).
pub fn exact_rat_is_wf(r: &ExactRat) -> (b: bool)
    ensures
        b == r.wf(),
{
    match r {
        ExactRat::Small { den, .. } => *den > 0,
        ExactRat::Big(b) => b.den_is_positive(),
    }
}

/// Ghost well-formedness predicate asserting every rational in `s` satisfies `ExactRat::wf()`.
pub open spec fn snapshot_wf_spec(s: Snapshot) -> bool {
    forall|i: int, j: int, k: int|
        0 <= i < s.relations_spec().len()
        && 0 <= j < s.relations_spec()[i].1@.len()
        && 0 <= k < s.relations_spec()[i].1@[j]@.len()
        ==> (#[trigger] s.relations_spec()[i].1@[j]@[k]).wf()
}

/// Check the same nested bounds as the ghost predicate, with early exit.
pub fn snapshot_is_wf(s: &Snapshot) -> (b: bool)
    ensures
        b == snapshot_wf_spec(*s),
{
    let mut i = 0;
    while i < s.relations.len()
        invariant
            i <= s.relations@.len(),
            forall|r: int| 0 <= r < i ==> {
                let ts = #[trigger] s.relations@[r].1@;
                forall|j: int| 0 <= j < ts.len() ==> {
                    let row = #[trigger] ts[j]@;
                    forall|k: int| 0 <= k < row.len() ==> (#[trigger] row[k]).wf()
                }
            },
        decreases s.relations@.len() - i,
    {
        let tuples = &s.relations[i].1;
        let mut j = 0;
        while j < tuples.len()
            invariant
                i < s.relations@.len(),
                *tuples == s.relations@[i as int].1,
                j <= tuples@.len(),
                forall|r: int| 0 <= r < j ==> {
                    let row = #[trigger] tuples@[r]@;
                    forall|k: int| 0 <= k < row.len() ==> (#[trigger] row[k]).wf()
                },
            decreases tuples@.len() - j,
        {
            let row = &tuples[j];
            let mut k = 0;
            while k < row.len()
                invariant
                    i < s.relations@.len(),
                    *tuples == s.relations@[i as int].1,
                    j < tuples@.len(),
                    *row == tuples@[j as int],
                    k <= row@.len(),
                    forall|r: int| 0 <= r < k ==> (#[trigger] row@[r]).wf(),
                decreases row@.len() - k,
            {
                if !exact_rat_is_wf(&row[k]) {
                    assert(!s.relations_spec()[i as int].1@[j as int]@[k as int].wf());
                    assert(!snapshot_wf_spec(*s));
                    return false;
                }
                k += 1;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

pub open spec fn monotone_times_spec(ts: Seq<ExactRat>) -> bool {
    (forall|i: int| 0 <= i < ts.len() ==> (#[trigger] ts[i]).wf())
        && (forall|i: int, j: int|
        0 <= i < j < ts.len() ==> rat_le((#[trigger] ts[i]).view_rat(), (#[trigger] ts[j]).view_rat()))
}

pub open spec fn strict_mono_times_spec(ts: Seq<ExactRat>) -> bool {
    (forall|i: int| 0 <= i < ts.len() ==> (#[trigger] ts[i]).wf())
        && (forall|i: int, j: int|
        0 <= i < j < ts.len() ==> rat_lt((#[trigger] ts[i]).view_rat(), (#[trigger] ts[j]).view_rat()))
}

pub proof fn lemma_rat_sub_window_bounds(
    anchor: (int, int),
    dm: (int, int),
    lo_bound: (int, int),
    x: (int, int),
)
    requires
        rat_wf(anchor),
        rat_wf(dm),
        rat_wf(lo_bound),
        rat_wf(x),
        rat_le(rat_zero(), dm),
        rat_eq(lo_bound, rat_sub(anchor, dm)),
    ensures
        rat_le(lo_bound, anchor),
        rat_le(lo_bound, x) ==> (rat_le(rat_sub(anchor, dm), x) && rat_le(rat_sub(anchor, x), dm)),
        rat_lt(x, lo_bound) ==> (rat_lt(x, rat_sub(anchor, dm)) && rat_lt(dm, rat_sub(anchor, x))),
{
    let diff = rat_sub(anchor, dm);
    let dx = rat_sub(anchor, x);
    assert(diff.1 > 0 && dx.1 > 0) by (nonlinear_arith)
        requires
            anchor.1 > 0,
            dm.1 > 0,
            x.1 > 0,
            diff.1 == anchor.1 * dm.1,
            dx.1 == anchor.1 * x.1;
    assert(lo_bound.0 * anchor.1 <= anchor.0 * lo_bound.1) by (nonlinear_arith)
        requires
            anchor.1 > 0,
            dm.1 > 0,
            lo_bound.1 > 0,
            0 * dm.1 <= dm.0 * 1,
            diff.0 == anchor.0 * dm.1 - dm.0 * anchor.1,
            diff.1 == anchor.1 * dm.1,
            lo_bound.0 * diff.1 == diff.0 * lo_bound.1;
    let a0 = anchor.0;
    let a1 = anchor.1;
    let d0 = dm.0;
    let d1 = dm.1;
    let x0 = x.0;
    let x1 = x.1;
    let p1 = a0 * d1 * x1;
    let p2 = d0 * a1 * x1;
    let p3 = x0 * a1 * d1;
    assert((a0 * d1 - d0 * a1) * x1 == p1 - p2) by (nonlinear_arith)
        requires p1 == a0 * d1 * x1, p2 == d0 * a1 * x1;
    assert(x0 * (a1 * d1) == p3) by (nonlinear_arith)
        requires p3 == x0 * a1 * d1;
    assert((a0 * x1 - x0 * a1) * d1 == p1 - p3) by (nonlinear_arith)
        requires p1 == a0 * d1 * x1, p3 == x0 * a1 * d1;
    assert(d0 * (a1 * x1) == p2) by (nonlinear_arith)
        requires p2 == d0 * a1 * x1;
    assert(diff.0 * x.1 - x.0 * diff.1 == dx.0 * dm.1 - dm.0 * dx.1);
    if rat_le(lo_bound, x) {
        ExactRat::lemma_rat_le_trans(diff, lo_bound, x);
    }
    if rat_lt(x, lo_bound) {
        ExactRat::lemma_rat_lt_le_trans(x, lo_bound, diff);
    }
}

pub proof fn lemma_rat_add_window_bounds(
    anchor: (int, int),
    dp: (int, int),
    hi_bound: (int, int),
    x: (int, int),
)
    requires
        rat_wf(anchor),
        rat_wf(dp),
        rat_wf(hi_bound),
        rat_wf(x),
        rat_le(rat_zero(), dp),
        rat_eq(hi_bound, rat_add(anchor, dp)),
    ensures
        rat_le(anchor, hi_bound),
        rat_le(x, hi_bound) ==> (rat_le(x, rat_add(anchor, dp)) && rat_le(rat_sub(x, anchor), dp)),
        rat_lt(hi_bound, x) ==> (rat_lt(rat_add(anchor, dp), x) && rat_lt(dp, rat_sub(x, anchor))),
{
    let sum = rat_add(anchor, dp);
    let dx = rat_sub(x, anchor);
    assert(sum.1 > 0 && dx.1 > 0) by (nonlinear_arith)
        requires
            anchor.1 > 0,
            dp.1 > 0,
            x.1 > 0,
            sum.1 == anchor.1 * dp.1,
            dx.1 == x.1 * anchor.1;
    assert(anchor.0 * hi_bound.1 <= hi_bound.0 * anchor.1) by (nonlinear_arith)
        requires
            anchor.1 > 0,
            dp.1 > 0,
            hi_bound.1 > 0,
            0 * dp.1 <= dp.0 * 1,
            sum.0 == anchor.0 * dp.1 + dp.0 * anchor.1,
            sum.1 == anchor.1 * dp.1,
            hi_bound.0 * sum.1 == sum.0 * hi_bound.1;
    let a0 = anchor.0;
    let a1 = anchor.1;
    let d0 = dp.0;
    let d1 = dp.1;
    let x0 = x.0;
    let x1 = x.1;
    let p1 = a0 * d1 * x1;
    let p2 = d0 * a1 * x1;
    let p3 = x0 * a1 * d1;
    assert((a0 * d1 + d0 * a1) * x1 == p1 + p2) by (nonlinear_arith)
        requires p1 == a0 * d1 * x1, p2 == d0 * a1 * x1;
    assert(x0 * (a1 * d1) == p3) by (nonlinear_arith)
        requires p3 == x0 * a1 * d1;
    assert((x0 * a1 - a0 * x1) * d1 == p3 - p1) by (nonlinear_arith)
        requires p1 == a0 * d1 * x1, p3 == x0 * a1 * d1;
    assert(d0 * (a1 * x1) == p2) by (nonlinear_arith)
        requires p2 == d0 * a1 * x1;
    assert(sum.0 * x.1 - x.0 * sum.1 == dp.0 * dx.1 - dx.0 * dp.1);
    if rat_le(x, hi_bound) {
        ExactRat::lemma_rat_le_trans(x, hi_bound, sum);
    }
    if rat_lt(hi_bound, x) {
        ExactRat::lemma_rat_le_lt_trans(sum, hi_bound, x);
    }
}

/// Mode B trace with non-decreasing timestamps `ts`, snapshots per index, and
/// global index base `base_idx` for `tp` preservation under slicing/eviction.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct IndexedTrace {
    pub(crate) ts: Vec<ExactRat>,
    pub(crate) snapshots: Vec<Snapshot>,
    pub(crate) base_idx: usize,
    pub(crate) range: Option<(usize, usize)>,
}

/// Ghost predicate asserting every snapshot in `snaps` contains only well-formed rationals.
pub open spec fn all_snapshot_values_wf(snaps: Seq<Snapshot>) -> bool {
    forall|k: int| 0 <= k < snaps.len() ==> #[trigger] snapshot_wf_spec(snaps[k])
}

/// Ghost membership predicate for values appearing in any relation tuple of a `Snapshot`.
pub open spec fn snapshot_contains_rat(s: Snapshot, val: (int, int)) -> bool {
    rat_wf(val)
        && exists|i: int, j: int, k: int|
        0 <= i < s.relations_spec().len()
        && 0 <= j < s.relations_spec()[i].1@.len()
        && 0 <= k < s.relations_spec()[i].1@[j]@.len()
        && (#[trigger] s.relations_spec()[i].1@[j]@[k]).wf()
        && rat_eq(s.relations_spec()[i].1@[j]@[k].view_rat(), val)
}

/// The active domain contains the real values of all well-formed cells.
pub open spec fn snapshot_contains_real(s: Snapshot, val: real) -> bool {
    exists|q: (int, int)| #[trigger] snapshot_contains_rat(s, q)
        && (q.0 as real) / (q.1 as real) == val
}

/// Lookup matches the first occurrence of the relation name, as tuples_for does.
pub open spec fn snapshot_holds_spec(s: Snapshot, rel: Seq<char>, args: Seq<real>) -> bool {
    exists|i: int, j: int|
        0 <= i < s.relations_spec().len()
        && 0 <= j < s.relations_spec()[i].1@.len()
        && s.relations_spec()[i].0@ == rel
        && (forall|h: int| 0 <= h < i ==> (#[trigger] s.relations_spec()[h].0@) != rel)
        && (#[trigger] s.relations_spec()[i].1@[j]@).len() == args.len()
        && (forall|k: int| 0 <= k < args.len() ==> {
            let v = #[trigger] s.relations_spec()[i].1@[j]@[k];
            v.wf() && (v.view_rat().0 as real) / (v.view_rat().1 as real) == args[k]
        })
}

spec fn snapshot_tuple_matches(candidate: Seq<ExactRat>, query: Seq<ExactRat>) -> bool {
    candidate.len() == query.len() && forall|k: int| 0 <= k < query.len() ==> {
        let v = #[trigger] candidate[k];
        v.wf() && crate::lra_rqc_philly::lra_rat_value(v.view_rat())
            == crate::lra_rqc_philly::lra_rat_value(query[k].view_rat())
    }
}

fn snapshot_tuple_matches_wf(candidate: &[ExactRat], query: &[ExactRat]) -> (out: bool)
    requires crate::compiler::env_rat_wf(candidate@), crate::compiler::env_rat_wf(query@),
    ensures out == snapshot_tuple_matches(candidate@, query@),
{
    if candidate.len() != query.len() { return false; }
    let mut k = 0usize;
    while k < query.len()
        invariant
            k <= query@.len() == candidate@.len(),
            crate::compiler::env_rat_wf(candidate@), crate::compiler::env_rat_wf(query@),
            forall|j: int| 0 <= j < k ==> crate::lra_rqc_philly::lra_rat_value((#[trigger] candidate@[j]).view_rat())
                == crate::lra_rqc_philly::lra_rat_value(query@[j].view_rat()),
        decreases query@.len() - k,
    {
        let a = &candidate[k];
        let b = &query[k];
        proof { crate::locality::lemma_real_fraction_order(a.view_rat(), b.view_rat()); }
        if !a.eq_rat(b) {
            assert(!snapshot_tuple_matches(candidate@, query@));
            return false;
        }
        k += 1;
    }
    true
}

proof fn lemma_snapshot_holds_first(
    s: Snapshot, rel: Seq<char>, tuple: Seq<ExactRat>, i: int,
)
    requires
        0 <= i < s.relations_spec().len(), s.relations_spec()[i].0@ == rel,
        forall|p: int| 0 <= p < i ==> (#[trigger] s.relations_spec()[p].0@) != rel,
    ensures snapshot_holds_spec(s, rel, crate::compiler::core_lra_real_env(tuple)) ==
        (exists|j: int| 0 <= j < s.relations_spec()[i].1@.len()
            && #[trigger] snapshot_tuple_matches(s.relations_spec()[i].1@[j]@, tuple)),
{
    let rs = s.relations_spec();
    let args = crate::compiler::core_lra_real_env(tuple);
    if snapshot_holds_spec(s, rel, args) {
        let (p, j) = choose|p: int, j: int|
            0 <= p < rs.len() && 0 <= j < rs[p].1@.len() && rs[p].0@ == rel
                && (forall|h: int| 0 <= h < p ==> (#[trigger] rs[h].0@) != rel)
                && (#[trigger] rs[p].1@[j]@).len() == args.len()
                && (forall|k: int| 0 <= k < args.len() ==> {
                    let v = #[trigger] rs[p].1@[j]@[k];
                    v.wf() && crate::lra_rqc_philly::lra_rat_value(v.view_rat()) == args[k]
                });
        assert(p == i);
        assert(snapshot_tuple_matches(rs[i].1@[j]@, tuple));
    }
    if exists|j: int| 0 <= j < rs[i].1@.len()
        && #[trigger] snapshot_tuple_matches(rs[i].1@[j]@, tuple) {
        let j = choose|j: int| 0 <= j < rs[i].1@.len()
            && #[trigger] snapshot_tuple_matches(rs[i].1@[j]@, tuple);
        assert forall|k: int| 0 <= k < args.len() implies {
            let v = #[trigger] rs[i].1@[j]@[k];
            v.wf() && crate::lra_rqc_philly::lra_rat_value(v.view_rat()) == args[k]
        } by {}
        assert(snapshot_holds_spec(s, rel, args));
    }
}

impl Snapshot {
    #[verifier::spinoff_prover]
    pub(crate) fn holds_wf(&self, rel: &str, tuple: &[ExactRat]) -> (out: bool)
            requires snapshot_wf_spec(*self), crate::compiler::env_rat_wf(tuple@),
            ensures out == snapshot_holds_spec(*self, rel@, crate::compiler::core_lra_real_env(tuple@)),
    {
        let rs = self.relations();
        let mut i = 0usize;
        while i < rs.len()
            invariant
                rs@ == self.relations_spec(), i <= rs@.len(),
                snapshot_wf_spec(*self), crate::compiler::env_rat_wf(tuple@),
                forall|p: int| 0 <= p < i ==> (#[trigger] rs@[p].0@) != rel@,
            decreases rs@.len() - i,
        {
            let pair = &rs[i];
            if pair.0.as_str() == rel {
                let rows = &pair.1;
                proof { lemma_snapshot_holds_first(*self, rel@, tuple@, i as int); }
                let mut j = 0usize;
                while j < rows.len()
                    invariant
                        0 <= i < rs@.len(), j <= rows@.len(),
                        rs@ == self.relations_spec(), *rows == rs@[i as int].1,
                        snapshot_wf_spec(*self), crate::compiler::env_rat_wf(tuple@),
                        snapshot_holds_spec(*self, rel@, crate::compiler::core_lra_real_env(tuple@)) ==
                            (exists|k: int| 0 <= k < rows@.len() && #[trigger] snapshot_tuple_matches(rows@[k]@, tuple@)),
                        forall|k: int| 0 <= k < j ==> !#[trigger] snapshot_tuple_matches(rows@[k]@, tuple@),
                    decreases rows@.len() - j,
                {
                    let row = rows[j].as_slice();
                    assert forall|k: int| 0 <= k < row@.len() implies (#[trigger] row@[k]).wf() by {
                        assert(row@[k] == rs@[i as int].1@[j as int]@[k]);
                    }
                    if snapshot_tuple_matches_wf(row, tuple) {
                        assert(snapshot_tuple_matches(rows@[j as int]@, tuple@));
                        return true;
                    }
                    j += 1;
                }
                return false;
            }
            i += 1;
        }
        false
    }
}

/// The half-open interval of indices selected by a closed timestamp window.
pub open spec fn window_bounds(ts: Seq<ExactRat>, anchor: int, dm: ExactRat, dp: ExactRat, lo: int, hi: int) -> bool {
    0 <= lo
        && lo <= anchor
        && anchor < hi
        && hi <= ts.len() as int
        && (forall|k: int|
            lo <= k <= anchor
                ==> rat_le(rat_sub(ts[anchor].view_rat(), (#[trigger] ts[k]).view_rat()), dm.view_rat())
                && rat_le(rat_sub(ts[anchor].view_rat(), dm.view_rat()), (#[trigger] ts[k]).view_rat()))
            && (forall|k: int|
                0 <= k < lo
                    ==> rat_lt(dm.view_rat(), rat_sub(ts[anchor].view_rat(), (#[trigger] ts[k]).view_rat()))
                    && rat_lt((#[trigger] ts[k]).view_rat(), rat_sub(ts[anchor].view_rat(), dm.view_rat())))
            && (forall|k: int|
                anchor <= k < hi
                    ==> rat_le(rat_sub((#[trigger] ts[k]).view_rat(), ts[anchor].view_rat()), dp.view_rat())
                    && rat_le((#[trigger] ts[k]).view_rat(), rat_add(ts[anchor].view_rat(), dp.view_rat())))
            && (forall|k: int|
                hi <= k < ts.len() as int
                    ==> rat_lt(dp.view_rat(), rat_sub((#[trigger] ts[k]).view_rat(), ts[anchor].view_rat()))
                    && rat_lt(rat_add(ts[anchor].view_rat(), dp.view_rat()), (#[trigger] ts[k]).view_rat()))
}

/// Ghost membership predicate for the trace-wide active domain (`CRV.IndexedTrace.dataDomain`).
pub open spec fn trace_active_domain_contains(t: IndexedTrace, val: (int, int)) -> bool {
    exists|k: int|
        0 <= k < t.snapshots_spec().len()
            && #[trigger] snapshot_contains_rat(t.snapshots_spec()[k], val)
}

// The four coordinates follow the storage order: snapshot, relation, row, cell.
#[cfg(verus_keep_ghost)]
type Position = (int, int, int, int);

spec fn cell_at(t: IndexedTrace, p: Position) -> ExactRat {
    t.snapshots_spec()[p.0].relations_spec()[p.1].1@[p.2]@[p.3]
}

spec fn valid_cell(t: IndexedTrace, p: Position) -> bool {
    0 <= p.0 < t.snapshots_spec().len()
        && 0 <= p.1 < t.snapshots_spec()[p.0].relations_spec().len()
        && 0 <= p.2 < t.snapshots_spec()[p.0].relations_spec()[p.1].1@.len()
        && 0 <= p.3 < t.snapshots_spec()[p.0].relations_spec()[p.1].1@[p.2]@.len()
}

spec fn before(p: Position, stop: Position) -> bool {
    p.0 < stop.0 || (p.0 == stop.0 && (p.1 < stop.1 || (p.1 == stop.1
        && (p.2 < stop.2 || (p.2 == stop.2 && p.3 < stop.3)))))
}

spec fn sound_domain(t: IndexedTrace, out: Seq<ExactRat>) -> bool {
    &&& forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).wf()
        && trace_active_domain_contains(t, out[k].view_rat())
    &&& forall|a: int, b: int| 0 <= a < b < out.len()
        ==> !rat_eq((#[trigger] out[a]).view_rat(), (#[trigger] out[b]).view_rat())
}

spec fn domain_so_far(t: IndexedTrace, out: Seq<ExactRat>, stop: Position) -> bool {
    sound_domain(t, out)
        && (forall|p: Position| #[trigger] valid_cell(t, p) && before(p, stop)
            ==> crate::rqc::contains_rat_elem(out, cell_at(t, p).view_rat()))
}

// Search in encounter order and clone only a new value.
fn domain_insert(_t: &IndexedTrace, mut xs: Vec<ExactRat>, v: &ExactRat) -> (ys: Vec<ExactRat>)
    requires
        sound_domain(*_t, xs@),
        v.wf(),
        trace_active_domain_contains(*_t, v.view_rat()),
    ensures
        sound_domain(*_t, ys@),
        crate::rqc::contains_rat_elem(ys@, v.view_rat()),
        forall|r: (int, int)| #[trigger] crate::rqc::contains_rat_elem(xs@, r)
            ==> crate::rqc::contains_rat_elem(ys@, r),
{
    let mut i = 0;
    while i < xs.len()
        invariant
            sound_domain(*_t, xs@),
            v.wf(),
            i <= xs@.len(),
            forall|a: int| 0 <= a < i ==> !rat_eq((#[trigger] xs@[a]).view_rat(), v.view_rat()),
        decreases xs@.len() - i,
    {
        if xs[i].eq_rat(v) {
            assert(crate::rqc::contains_rat_elem(xs@, v.view_rat()));
            return xs;
        }
        i += 1;
    }
    let ghost prev = xs@;
    xs.push(v.clone_rat());
    assert(xs@[i as int] == *v);
    assert forall|r: (int, int)| #[trigger] crate::rqc::contains_rat_elem(prev, r)
        implies crate::rqc::contains_rat_elem(xs@, r) by {
        let j = choose|j: int| 0 <= j < prev.len() && rat_eq((#[trigger] prev[j]).view_rat(), r);
        assert(xs@[j] == prev[j]);
    }
    xs
}

proof fn domain_complete(t: IndexedTrace, out: Seq<ExactRat>, r: (int, int))
    requires
        domain_so_far(t, out, (t.snapshots_spec().len() as int, 0, 0, 0)),
        rat_wf(r),
        trace_active_domain_contains(t, r),
    ensures
        crate::rqc::contains_rat_elem(out, r),
{
    let i = choose|i: int| 0 <= i < t.snapshots_spec().len()
        && #[trigger] snapshot_contains_rat(t.snapshots_spec()[i], r);
    let rels = t.snapshots_spec()[i].relations_spec();
    let (a, b, c) = choose|a: int, b: int, c: int|
        0 <= a < rels.len() && 0 <= b < rels[a].1@.len() && 0 <= c < rels[a].1@[b]@.len()
        && (#[trigger] rels[a].1@[b]@[c]).wf()
        && rat_eq(rels[a].1@[b]@[c].view_rat(), r);
    let p = (i, a, b, c);
    let v = cell_at(t, p);
    assert(valid_cell(t, p));
    assert(crate::rqc::contains_rat_elem(out, v.view_rat()));
    let j = choose|j: int| 0 <= j < out.len() && rat_eq((#[trigger] out[j]).view_rat(), v.view_rat());
    ExactRat::lemma_rat_eq_trans(out[j].view_rat(), v.view_rat(), r);
}

/// Construct the logical view of a nonempty subrange, retaining aligned
/// timestamp and snapshot indices and the original global timepoints.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_trace_slice(t: IndexedTrace, lo: int, hi: int) -> (w: IndexedTrace)
    requires
        t.wf_spec(),
        0 <= lo < hi <= t.ts_spec().len(),
    ensures
        w.wf_spec(),
        w.base_idx_spec() == t.base_idx_spec() + lo,
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
{
    let start = match t.range {
        Some((lo, end)) if lo <= end && end <= t.ts@.len() && end <= t.snapshots@.len() => {
            assert(t.ts_spec().len() == end - lo);
            assert(lo + hi <= end);
            lo as int
        },
        _ => {
            assert(hi <= usize::MAX);
            0int
        },
    };
    assert(start + hi <= t.ts@.len());
    assert(start + hi <= t.snapshots@.len());
    assert(start + hi <= usize::MAX);
    let w = IndexedTrace {
        ts: t.ts,
        snapshots: t.snapshots,
        base_idx: (t.base_idx as int + lo) as usize,
        range: Some(((start + lo) as usize,(start + hi) as usize)),
    };
    assert(w.ts_spec() =~= t.ts_spec().subrange(lo,hi));
    assert(w.snapshots_spec() =~= t.snapshots_spec().subrange(lo,hi));
    let times = w.ts_spec();
    let snaps = w.snapshots_spec();
    assert forall|i: int| 0 <= i < times.len() implies (#[trigger] times[i]).wf() by {
        assert(times[i] == t.ts_spec()[lo+i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < times.len() implies
        rat_le((#[trigger] times[i]).view_rat(),(#[trigger] times[j]).view_rat()) by {
        assert(times[i] == t.ts_spec()[lo+i]);
        assert(times[j] == t.ts_spec()[lo+j]);
    }
    assert forall|i: int| 0 <= i < snaps.len() implies #[trigger] snapshot_wf_spec(snaps[i]) by {
        assert(snaps[i] == t.snapshots_spec()[lo+i]);
    }
    w
}

impl IndexedTrace {
    pub closed spec fn ts_spec(&self) -> Seq<ExactRat> {
        match self.range {
            Some((lo, hi)) if lo <= hi && hi <= self.ts@.len() && hi <= self.snapshots@.len() =>
                self.ts@.subrange(lo as int, hi as int),
            _ => self.ts@,
        }
    }

    pub closed spec fn snapshots_spec(&self) -> Seq<Snapshot> {
        match self.range {
            Some((lo, hi)) if lo <= hi && hi <= self.ts@.len() && hi <= self.snapshots@.len() =>
                self.snapshots@.subrange(lo as int, hi as int),
            _ => self.snapshots@,
        }
    }

    pub closed spec fn base_idx_spec(&self) -> usize {
        self.base_idx
    }

    pub open spec fn wf_spec(&self) -> bool {
        0 < self.ts_spec().len()
            && self.ts_spec().len() == self.snapshots_spec().len()
            && self.base_idx_spec() + self.ts_spec().len() <= usize::MAX
            && monotone_times_spec(self.ts_spec())
            && all_snapshot_values_wf(self.snapshots_spec())
    }

    pub open spec fn wf(&self) -> bool {
        self.wf_spec()
    }

    pub fn ts(&self) -> (res: &[ExactRat])
        ensures
            res@ == self.ts_spec(),
    {
        let column = self.ts.as_slice();
        match self.range {
            Some((lo, hi)) if lo <= hi && hi <= self.ts.len() && hi <= self.snapshots.len() =>
                vstd::slice::slice_subrange(column, lo, hi),
            _ => column,
        }
    }

    pub fn snapshots(&self) -> (res: &[Snapshot])
        ensures
            res@ == self.snapshots_spec(),
    {
        let column = self.snapshots.as_slice();
        match self.range {
            Some((lo, hi)) if lo <= hi && hi <= self.ts.len() && hi <= self.snapshots.len() =>
                vstd::slice::slice_subrange(column, lo, hi),
            _ => column,
        }
    }

    pub fn base_idx(&self) -> (res: usize)
        ensures
            res == self.base_idx_spec(),
    {
        self.base_idx
    }

    /// Runtime validation matching `IndexedTrace::wf()` / `wf_spec()` exactly.
    pub fn is_wf(&self) -> (b: bool)
        ensures
            b == self.wf(),
    {
        let ts = self.ts();
        let snapshots = self.snapshots();
        if ts.len() == 0
            || ts.len() != snapshots.len()
            || ts.len() > usize::MAX - self.base_idx
        {
            return false;
        }
        let mut k: usize = 0;
        while k < ts.len()
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                0 <= k <= ts@.len(),
                ts@.len() == snapshots@.len(),
                forall|j: int| 0 <= j < k ==> (#[trigger] ts@[j]).wf(),
            decreases ts@.len() - k,
        {
            if !exact_rat_is_wf(&ts[k]) {
                return false;
            }
            k += 1;
        }
        let mut i: usize = 1;
        while i < ts.len()
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                1 <= i <= ts@.len(),
                forall|j: int| 0 <= j < ts@.len() ==> (#[trigger] ts@[j]).wf(),
                forall|a: int, b: int|
                    0 <= a < b < i ==> rat_le((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b]).view_rat()),
            decreases ts@.len() - i,
        {
            if !ts[i - 1].le_rat(&ts[i]) {
                proof {
                    assert(0 <= (i - 1) < (i as int) < ts@.len());
                    assert(!rat_le(ts@[(i - 1) as int].view_rat(), ts@[i as int].view_rat()));
                }
                return false;
            }
            proof {
                assert forall|a: int, b: int|
                    0 <= a < b < i + 1
                    implies rat_le((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b]).view_rat()) by {
                    if b == i && a < i - 1 {
                        ExactRat::lemma_rat_le_trans(
                            ts@[a].view_rat(),
                            ts@[i - 1].view_rat(),
                            ts@[i as int].view_rat(),
                        );
                    }
                };
            }
            i += 1;
        }
        let mut s_idx: usize = 0;
        while s_idx < snapshots.len()
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                0 <= s_idx <= snapshots@.len(),
                forall|j: int| 0 <= j < s_idx ==> #[trigger] snapshot_wf_spec(snapshots@[j]),
            decreases snapshots@.len() - s_idx,
        {
            if !snapshot_is_wf(&snapshots[s_idx]) {
                return false;
            }
            s_idx += 1;
        }
        true
    }

    pub fn try_new(ts: Vec<ExactRat>, snapshots: Vec<Snapshot>, base_idx: usize) -> (res: Option<Self>)
        ensures
            match res {
                Some(t) => t.wf()
                    && t.wf_spec()
                    && t.base_idx_spec() == base_idx
                    && t.base_idx_spec() + t.ts_spec().len() <= usize::MAX
                    && t.ts_spec() == ts@
                    && t.snapshots_spec() == snapshots@,
                None => true,
            },
    {
        if ts.len() == 0 || ts.len() != snapshots.len() || ts.len() > usize::MAX - base_idx {
            return None;
        }
        let mut k: usize = 0;
        while k < ts.len()
            invariant
                0 <= k <= ts@.len(),
                ts@.len() == snapshots@.len(),
                forall|j: int| 0 <= j < k ==> (#[trigger] ts@[j]).wf(),
            decreases ts@.len() - k,
        {
            if !exact_rat_is_wf(&ts[k]) {
                return None;
            }
            k += 1;
        }
        let mut s_idx: usize = 0;
        while s_idx < snapshots.len()
            invariant
                0 <= s_idx <= snapshots@.len(),
                forall|j: int| 0 <= j < s_idx ==> #[trigger] snapshot_wf_spec(snapshots@[j]),
            decreases snapshots@.len() - s_idx,
        {
            if !snapshot_is_wf(&snapshots[s_idx]) {
                return None;
            }
            s_idx += 1;
        }
        let mut i: usize = 1;
        while i < ts.len()
            invariant
                1 <= i <= ts@.len(),
                forall|j: int| 0 <= j < ts@.len() ==> (#[trigger] ts@[j]).wf(),
                forall|a: int, b: int|
                    0 <= a < b < i ==> rat_le((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b]).view_rat()),
            decreases ts@.len() - i,
        {
            if !ts[i - 1].le_rat(&ts[i]) {
                return None;
            }
            proof {
                assert forall|a: int, b: int|
                    0 <= a < b < i + 1
                    implies rat_le((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b]).view_rat()) by {
                    if b == i {
                        if a < i - 1 {
                            ExactRat::lemma_rat_le_trans(
                                ts@[a].view_rat(),
                                ts@[i - 1].view_rat(),
                                ts@[i as int].view_rat(),
                            );
                        }
                    }
                };
            }
            i += 1;
        }
        Some(IndexedTrace {
            ts,
            snapshots,
            base_idx,
            range: None,
        })
    }

    pub fn is_strict_mono(&self) -> (b: bool)
        requires
            self.wf_spec(),
        ensures
            b == strict_mono_times_spec(self.ts_spec()),
    {
        let ts = self.ts();
        if ts.len() <= 1 {
            return true;
        }
        let mut i: usize = 1;
        while i < ts.len()
            invariant
                ts@ == self.ts_spec(),
                self.wf_spec(),
                1 <= i <= ts.len(),
                forall|a: int, b_idx: int|
                    0 <= a < b_idx < i ==> rat_lt((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b_idx]).view_rat()),
            decreases ts.len() - i,
        {
            if !ts[i - 1].lt_rat(&ts[i]) {
                return false;
            }
            proof {
                assert forall|a: int, b_idx: int|
                    0 <= a < b_idx < i + 1
                    implies rat_lt((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b_idx]).view_rat()) by {
                    if b_idx == i {
                        if a < i - 1 {
                            ExactRat::lemma_rat_lt_trans(
                                ts@[a].view_rat(),
                                ts@[i - 1].view_rat(),
                                ts@[i as int].view_rat(),
                            );
                        }
                    }
                };
            }
            i += 1;
        }
        true
    }

    pub fn global_idx(&self, local_idx: usize) -> (res: usize)
        requires
            local_idx < self.ts_spec().len(),
            self.base_idx_spec() + self.ts_spec().len() <= usize::MAX,
        ensures
            res == self.base_idx_spec() + local_idx,
    {
        self.base_idx + local_idx
    }

    /// Horizon-local trace slice preserving all equal-timestamp ties in
    /// `[ts[anchor] - dm, ts[anchor] + dp]` and rebasing `base_idx := base_idx + lo`.
    /// Mirrors `CRV.sliceTrace` and `CRV.sliceIndex` in `CrvBlock1/HorizonLocality.lean`.
    pub fn slice_trace(&self, anchor: usize, dm: &ExactRat, dp: &ExactRat) -> (res: (IndexedTrace, usize))
        requires
            self.wf_spec(),
            anchor < self.ts_spec().len(),
            dm.wf(),
            dp.wf(),
            rat_le(rat_zero(), dm.view_rat()),
            rat_le(rat_zero(), dp.view_rat()),
            self.base_idx_spec() + self.ts_spec().len() <= usize::MAX,
        ensures
            res.0.wf_spec(),
            res.1 <= anchor,
            (anchor - res.1) + res.0.ts_spec().len() <= self.ts_spec().len(),
            ({
                let lo: int = (anchor as int) - res.1 as int;
                let hi_excl: int = lo + res.0.ts_spec().len() as int;
                0 <= lo
                    && lo <= (anchor as int)
                    && (anchor as int) < hi_excl
                    && hi_excl <= self.ts_spec().len() as int
                    && res.0.ts_spec() =~= self.ts_spec().subrange(lo, hi_excl)
                    && res.0.snapshots_spec() =~= self.snapshots_spec().subrange(lo, hi_excl)
                    && res.0.base_idx_spec() == self.base_idx_spec() + lo
                    && (forall|k: int|
                        lo <= k <= (anchor as int)
                            ==> rat_le(rat_sub(self.ts_spec()[(anchor as int)].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()), dm.view_rat())
                            && rat_le(rat_sub(self.ts_spec()[(anchor as int)].view_rat(), dm.view_rat()), (#[trigger] self.ts_spec()[k]).view_rat()))
                        && (forall|k: int|
                            0 <= k < lo
                                ==> rat_lt(dm.view_rat(), rat_sub(self.ts_spec()[(anchor as int)].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()))
                                && rat_lt((#[trigger] self.ts_spec()[k]).view_rat(), rat_sub(self.ts_spec()[(anchor as int)].view_rat(), dm.view_rat())))
                        && (forall|k: int|
                            (anchor as int) <= k < hi_excl
                                ==> rat_le(rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[(anchor as int)].view_rat()), dp.view_rat())
                                && rat_le((#[trigger] self.ts_spec()[k]).view_rat(), rat_add(self.ts_spec()[(anchor as int)].view_rat(), dp.view_rat())))
                        && (forall|k: int|
                            hi_excl <= k < self.ts_spec().len() as int
                                ==> rat_lt(dp.view_rat(), rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[(anchor as int)].view_rat()))
                                && rat_lt(rat_add(self.ts_spec()[(anchor as int)].view_rat(), dp.view_rat()), (#[trigger] self.ts_spec()[k]).view_rat()))
            }),
            res.1 < res.0.ts_spec().len(),
            res.0.base_idx_spec() <= self.base_idx_spec() + anchor,
            res.0.base_idx_spec() + res.1 == self.base_idx_spec() + anchor,
            rat_eq(res.0.ts_spec()[res.1 as int].view_rat(), self.ts_spec()[anchor as int].view_rat()),
    {
        let ts = self.ts();
        let snapshots = self.snapshots();
        let t_anchor = &ts[anchor];
        let lo_bound = t_anchor.sub(dm);
        let hi_bound = t_anchor.add(dp);

        proof {
            lemma_rat_sub_window_bounds(
                ts@[anchor as int].view_rat(),
                dm.view_rat(),
                lo_bound.view_rat(),
                ts@[anchor as int].view_rat(),
            );
            lemma_rat_add_window_bounds(
                ts@[anchor as int].view_rat(),
                dp.view_rat(),
                hi_bound.view_rat(),
                ts@[anchor as int].view_rat(),
            );
        }

        let mut lo: usize = 0;
        let mut hi_l: usize = anchor;
        while lo < hi_l
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                self.wf_spec(),
                lo_bound.wf(),
                anchor < ts.len(),
                0 <= lo <= hi_l <= anchor,
                forall|k: int|
                    0 <= k < lo ==> rat_lt((#[trigger] ts@[k]).view_rat(), lo_bound.view_rat()),
                rat_le(lo_bound.view_rat(), ts@[hi_l as int].view_rat()),
            decreases hi_l - lo,
        {
            let mid = lo + (hi_l - lo) / 2;
            if ts[mid].lt_rat(&lo_bound) {
                proof {
                    assert forall|k: int| 0 <= k < mid + 1
                        implies rat_lt((#[trigger] ts@[k]).view_rat(), lo_bound.view_rat()) by {
                        if k < mid as int {
                            ExactRat::lemma_rat_le_lt_trans(
                                ts@[k].view_rat(),
                                ts@[mid as int].view_rat(),
                                lo_bound.view_rat(),
                            );
                        }
                    };
                }
                lo = mid + 1;
            } else {
                proof {
                    ExactRat::lemma_rat_order_total(
                        ts@[mid as int].view_rat(),
                        lo_bound.view_rat(),
                    );
                }
                hi_l = mid;
            }
        }

        let mut hi: usize = anchor;
        let mut hi_r: usize = ts.len() - 1;
        while hi < hi_r
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                self.wf_spec(),
                hi_bound.wf(),
                anchor <= hi <= hi_r < ts.len(),
                rat_le(ts@[hi as int].view_rat(), hi_bound.view_rat()),
                forall|k: int|
                    hi_r < k < ts@.len() ==> rat_lt(hi_bound.view_rat(), (#[trigger] ts@[k]).view_rat()),
            decreases hi_r - hi,
        {
            let mid = hi + 1 + (hi_r - hi - 1) / 2;
            if ts[mid].le_rat(&hi_bound) {
                hi = mid;
            } else {
                proof {
                    ExactRat::lemma_rat_order_total(
                        hi_bound.view_rat(),
                        ts@[mid as int].view_rat(),
                    );
                    assert forall|k: int| (mid as int - 1) < k < ts@.len()
                        implies rat_lt(hi_bound.view_rat(), (#[trigger] ts@[k]).view_rat()) by {
                        if k > mid as int {
                            ExactRat::lemma_rat_lt_le_trans(
                                hi_bound.view_rat(),
                                ts@[mid as int].view_rat(),
                                ts@[k].view_rat(),
                            );
                        }
                    };
                }
                hi_r = mid - 1;
            }
        }

        let mut sliced_ts: Vec<ExactRat> = Vec::new();
        let mut sliced_snaps: Vec<Snapshot> = Vec::new();
        let mut idx: usize = lo;
        while idx <= hi
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                self.wf_spec(),
                lo <= anchor <= hi < ts.len(),
                lo <= idx <= hi + 1,
                sliced_ts@.len() == idx - lo,
                sliced_snaps@.len() == idx - lo,
                monotone_times_spec(sliced_ts@),
                all_snapshot_values_wf(sliced_snaps@),
                forall|k: int| 0 <= k < sliced_ts@.len() ==> sliced_ts@[k] == ts@[lo + k],
                forall|k: int| 0 <= k < sliced_snaps@.len() ==> sliced_snaps@[k] == snapshots@[lo + k],
            decreases (hi + 1) - idx,
        {
            sliced_ts.push(ts[idx].clone_rat());
            sliced_snaps.push(clone_snapshot(&snapshots[idx]));
            idx += 1;
        }

        let slice = IndexedTrace {
            ts: sliced_ts,
            snapshots: sliced_snaps,
            base_idx: self.base_idx + lo,
            range: None,
        };
        proof {
            let hi_excl: int = (hi as int) + 1;
            assert(slice.ts_spec() =~= self.ts_spec().subrange(lo as int, hi_excl));
            assert(slice.snapshots_spec() =~= self.snapshots_spec().subrange(lo as int, hi_excl));
            assert forall|k: int|
                (lo as int) <= k <= (anchor as int)
                implies rat_le(
                    rat_sub(self.ts_spec()[anchor as int].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()),
                    dm.view_rat(),
                )
                && rat_le(
                    rat_sub(self.ts_spec()[anchor as int].view_rat(), dm.view_rat()),
                    self.ts_spec()[k].view_rat(),
                ) by {
                if k > lo as int {
                    ExactRat::lemma_rat_le_trans(
                        lo_bound.view_rat(),
                        ts@[lo as int].view_rat(),
                        ts@[k].view_rat(),
                    );
                }
                lemma_rat_sub_window_bounds(
                    ts@[anchor as int].view_rat(),
                    dm.view_rat(),
                    lo_bound.view_rat(),
                    ts@[k].view_rat(),
                );
            };
            assert forall|k: int|
                0 <= k < (lo as int)
                implies rat_lt(
                    dm.view_rat(),
                    rat_sub(self.ts_spec()[anchor as int].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()),
                )
                && rat_lt(
                    self.ts_spec()[k].view_rat(),
                    rat_sub(self.ts_spec()[anchor as int].view_rat(), dm.view_rat()),
                ) by {
                lemma_rat_sub_window_bounds(
                    ts@[anchor as int].view_rat(),
                    dm.view_rat(),
                    lo_bound.view_rat(),
                    ts@[k].view_rat(),
                );
            };
            assert forall|k: int|
                (anchor as int) <= k < hi_excl
                implies rat_le(
                    rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[anchor as int].view_rat()),
                    dp.view_rat(),
                )
                && rat_le(
                    self.ts_spec()[k].view_rat(),
                    rat_add(self.ts_spec()[anchor as int].view_rat(), dp.view_rat()),
                ) by {
                if k < hi as int {
                    ExactRat::lemma_rat_le_trans(
                        ts@[k].view_rat(),
                        ts@[hi as int].view_rat(),
                        hi_bound.view_rat(),
                    );
                }
                lemma_rat_add_window_bounds(
                    ts@[anchor as int].view_rat(),
                    dp.view_rat(),
                    hi_bound.view_rat(),
                    ts@[k].view_rat(),
                );
            };
            assert forall|k: int|
                hi_excl <= k < (self.ts_spec().len() as int)
                implies rat_lt(
                    dp.view_rat(),
                    rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[anchor as int].view_rat()),
                )
                && rat_lt(
                    rat_add(self.ts_spec()[anchor as int].view_rat(), dp.view_rat()),
                    self.ts_spec()[k].view_rat(),
                ) by {
                lemma_rat_add_window_bounds(
                    ts@[anchor as int].view_rat(),
                    dp.view_rat(),
                    hi_bound.view_rat(),
                    ts@[k].view_rat(),
                );
            };
        }
        (slice, anchor - lo)
    }

    /// Collect deduplicated active-domain values across all snapshots in
    /// first-occurrence encounter order (unsorted).
    pub fn active_domain_values(&self) -> (out: Vec<ExactRat>)
        requires
            self.wf(),
        ensures
            forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).wf(),
            forall|a: int, b: int| 0 <= a < b < out@.len()
                ==> !rat_eq((#[trigger] out@[a]).view_rat(), (#[trigger] out@[b]).view_rat()),
            forall|k: int| 0 <= k < out@.len() ==> trace_active_domain_contains(*self, (#[trigger] out@[k]).view_rat()),
            forall|r: (int, int)| rat_wf(r) && #[trigger] trace_active_domain_contains(*self, r)
                ==> exists|k: int| 0 <= k < out@.len() && rat_eq((#[trigger] out@[k]).view_rat(), r),
    {
        let snapshots = self.snapshots();
        let mut out: Vec<ExactRat> = Vec::new();
        let mut i = 0;
        while i < snapshots.len()
            invariant
                snapshots@ == self.snapshots_spec(),
                self.wf(),
                i <= snapshots@.len(),
                domain_so_far(*self, out@, (i as int, 0, 0, 0)),
            decreases snapshots@.len() - i,
        {
            let s = &snapshots[i];
            let mut j = 0;
            while j < s.relations.len()
                invariant
                snapshots@ == self.snapshots_spec(),
                    self.wf(),
                    i < snapshots@.len(),
                    *s == snapshots@[i as int],
                    j <= s.relations@.len(),
                    domain_so_far(*self, out@, (i as int, j as int, 0, 0)),
                decreases s.relations@.len() - j,
            {
                let rows = &s.relations[j].1;
                let mut k = 0;
                while k < rows.len()
                    invariant
                snapshots@ == self.snapshots_spec(),
                        self.wf(),
                        i < snapshots@.len(),
                        *s == snapshots@[i as int],
                        j < s.relations@.len(),
                        *rows == s.relations@[j as int].1,
                        k <= rows@.len(),
                        domain_so_far(*self, out@, (i as int, j as int, k as int, 0)),
                    decreases rows@.len() - k,
                {
                    let row = &rows[k];
                    let mut l = 0;
                    while l < row.len()
                        invariant
                snapshots@ == self.snapshots_spec(),
                            self.wf(),
                            i < snapshots@.len(),
                            *s == snapshots@[i as int],
                            j < s.relations@.len(),
                            *rows == s.relations@[j as int].1,
                            k < rows@.len(),
                            *row == rows@[k as int],
                            l <= row@.len(),
                            domain_so_far(*self, out@, (i as int, j as int, k as int, l as int)),
                        decreases row@.len() - l,
                    {
                        let v = &row[l];
                        let ghost previous = out@;
                        let ghost pos = (i as int, j as int, k as int, l as int);
                        assert(snapshot_wf_spec(*s));
                        assert(s.relations_spec()[j as int].1@[k as int]@[l as int].wf());
                        assert(v.wf());
                        // Preserve the filter for ordinary Rust callers with malformed traces.
                        if exact_rat_is_wf(v) {
                            proof {
                                assert(s.relations_spec()[j as int].1@[k as int]@[l as int] == *v);
                                assert(snapshot_contains_rat(*s, v.view_rat()));
                                assert(trace_active_domain_contains(*self, v.view_rat()));
                            }
                            out = domain_insert(self, out, v);
                        }
                        assert forall|p: Position| #[trigger] valid_cell(*self, p)
                            && before(p, (i as int, j as int, k as int, l + 1))
                            implies crate::rqc::contains_rat_elem(out@, cell_at(*self, p).view_rat()) by {
                            if p == pos {
                                assert(cell_at(*self, p) == *v);
                            } else {
                                assert(before(p, pos));
                                assert(crate::rqc::contains_rat_elem(previous, cell_at(*self, p).view_rat()));
                            }
                        }
                        l += 1;
                    }
                    k += 1;
                }
                j += 1;
            }
            i += 1;
        }
        assert forall|r: (int, int)|
            rat_wf(r) && #[trigger] trace_active_domain_contains(*self, r)
            implies crate::rqc::contains_rat_elem(out@, r) by {
            domain_complete(*self, out@, r);
        }
        out
    }
}

} // verus!

impl IndexedTrace {
    pub fn from_parts(
        ts: Vec<ExactRat>,
        snapshots: Vec<Snapshot>,
        base_idx: usize,
    ) -> Result<Self, &'static str> {
        if ts.is_empty() {
            return Err("trace must be non-empty");
        }
        if ts.len() != snapshots.len() {
            return Err("timestamps and snapshots lengths must match");
        }
        if base_idx.checked_add(ts.len()).is_none() {
            return Err("base_idx + trace length overflows usize");
        }
        if !ts.iter().all(exact_rat_is_wf) {
            return Err("timestamps must be well-formed rationals");
        }
        if !snapshots.iter().all(Snapshot::is_wf) {
            return Err("snapshot values must be well-formed rationals");
        }
        if !ts.windows(2).all(|w| w[0].le_rat(&w[1])) {
            return Err("timestamps must be monotone non-decreasing");
        }
        Ok(Self {
            ts,
            snapshots,
            base_idx,
            range: None,
        })
    }
}

#[cfg(test)]
mod snapshot_tests {
    use super::*;
    use crate::num::BigRat;

    #[test]
    fn trace_views_keep_snapshot_alignment_and_global_indices() {
        let c = ExactRat::from_i64;
        let mut snapshots = Vec::new();
        for value in 0..4 {
            let mut s = Snapshot::new();
            s.insert("R", vec![vec![c(value)]]);
            snapshots.push(s);
        }
        let trace = IndexedTrace {
            ts: vec![c(0), c(5), c(5), c(9)],
            snapshots,
            base_idx: 17,
            range: Some((1, 4)),
        };
        assert!(trace.is_wf());
        assert_eq!(trace.ts(), &[c(5), c(5), c(9)]);
        assert_eq!(trace.snapshots()[0].tuples_for("R"), &[vec![c(1)]]);
        assert_eq!(trace.global_idx(2), 19);
        let (sliced, local) = trace.slice_trace(1, &c(0), &c(0));
        assert_eq!(local, 1);
        assert!(sliced.is_wf());
        assert_eq!(sliced.global_idx(local), trace.global_idx(1));
        assert_eq!(sliced.ts(), &[c(5), c(5)]);
        assert_eq!(sliced.snapshots()[1].tuples_for("R"), &[vec![c(2)]]);
        let invalid = IndexedTrace { range: Some((2, 5)), ..trace };
        assert_eq!(invalid.ts(), &[c(0), c(5), c(5), c(9)]);
        assert_eq!(invalid.snapshots().len(), 4);
    }

    #[test]
    fn clone_snapshot_isolates_mutations() {
        let mut original = Snapshot::new();
        original.insert("R", vec![vec![ExactRat::one()]]);
        let mut cloned = clone_snapshot(&original);
        assert_eq!(cloned, original);

        cloned.insert("R", vec![vec![ExactRat::zero()]]);
        original.insert("S", vec![Vec::new()]);
        assert_eq!(original.tuples_for("R"), &[vec![ExactRat::one()]]);
        assert_eq!(cloned.tuples_for("R"), &[vec![ExactRat::zero()]]);
        assert!(cloned.tuples_for("S").is_empty());
    }

    #[test]
    fn domain_uses_cells_in_first_occurrence_order_across_empty_rows_and_ties() {
        let mut a = Snapshot::new();
        let mut b = Snapshot::new();
        let half = ExactRat::Big(BigRat::from_i128_pair(1, 2));
        let other_half = ExactRat::Small { num: 3, den: 6 };
        a.insert("empty", vec![]);
        a.insert("名字", vec![vec![], vec![half, ExactRat::from_i64(-3)]]);
        b.insert("R", vec![vec![other_half, ExactRat::from_i64(8)], vec![]]);
        b.insert("S", vec![vec![ExactRat::from_i64(-3)]]);
        let t = IndexedTrace::from_parts(
            vec![ExactRat::from_i64(22), ExactRat::from_i64(22)], vec![a, b], 37,
        ).unwrap();
        let out = t.active_domain_values();
        assert_eq!(out.len(), 3);
        assert!(matches!(out.first(), Some(ExactRat::Big(_))));
        assert!(out[0].eq_rat(&ExactRat::new(1, 2)));
        assert!(out[1].eq_rat(&ExactRat::from_i64(-3)));
        assert!(out[2].eq_rat(&ExactRat::from_i64(8)));
    }

    #[test]
    fn reject_invalid_final_cell_without_accepting_an_earlier_row() {
        let mut s = Snapshot::new();
        s.insert("ok", vec![vec![ExactRat::one()]]);
        s.insert("bad", vec![vec![], vec![ExactRat::zero(), ExactRat::Small { num: 1, den: 0 }]]);
        assert!(!snapshot_is_wf(&s));
        assert!(s.try_active_domain_values().is_err());
        assert!(IndexedTrace::try_new(vec![ExactRat::zero()], vec![s.clone()], 0).is_none());
        let t = IndexedTrace { ts: vec![ExactRat::zero()], snapshots: vec![s], base_idx: 0, range: None };
        assert_eq!(t.active_domain_values(), vec![ExactRat::one(), ExactRat::zero()]);
    }
}
