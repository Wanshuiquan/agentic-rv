//! Indexed non-decreasing traces (`IndexedTrace`, Mode B), strict timestamp
//! equivalence predicates (Mode A), and window-local trace slicing (`slice_trace`)
//! preserving equal-timestamp ties and rebasing `base_idx`.
//!
//! Extracted from `crv-lean/CrvBase.lean`, `CrvBlock1/StrictBridge.lean`, and
//! `CrvBlock1/HorizonLocality.lean`.

use vstd::prelude::*;

use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_eq, rat_le, rat_lt, rat_zero};

/// Relation tuples at one timepoint indexed by relation name.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Snapshot {
    pub relations: Vec<(String, Vec<Vec<ExactRat>>)>,
}

impl Snapshot {
    pub fn new() -> Self {
        Self {
            relations: Vec::new(),
        }
    }

    pub fn insert(&mut self, rel: impl Into<String>, tuples: Vec<Vec<ExactRat>>) {
        let name = rel.into();
        for (existing, slot) in &mut self.relations {
            if *existing == name {
                *slot = tuples;
                return;
            }
        }
        self.relations.push((name, tuples));
    }

    pub fn tuples_for(&self, rel: &str) -> &[Vec<ExactRat>] {
        for (name, tuples) in &self.relations {
            if name == rel {
                return tuples.as_slice();
            }
        }
        &[]
    }

    pub fn holds(&self, rel: &str, tuple: &[ExactRat]) -> bool {
        self.tuples_for(rel).iter().any(|candidate| {
            candidate.len() == tuple.len()
                && candidate
                    .iter()
                    .zip(tuple.iter())
                    .all(|(a, b)| a.eq_rat(b))
        })
    }

    pub fn active_domain_values(&self) -> Vec<ExactRat> {
        let mut out = Vec::new();
        for (_, tuples) in &self.relations {
            for t in tuples {
                for v in t {
                    if !out.iter().any(|existing: &ExactRat| existing.eq_rat(v)) {
                        out.push(v.clone());
                    }
                }
            }
        }
        out
    }
}

verus! {

#[allow(dead_code)]
#[verifier::external_type_specification]
pub struct ExSnapshot(Snapshot);

#[verifier::external_body]
fn clone_snapshot(s: &Snapshot) -> Snapshot {
    s.clone()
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

/// Mode B trace with non-decreasing timestamps `ts`, snapshots per index, and
/// global index base `base_idx` for `tp` preservation under slicing/eviction.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct IndexedTrace {
    pub ts: Vec<ExactRat>,
    pub snapshots: Vec<Snapshot>,
    pub base_idx: usize,
}

impl IndexedTrace {
    pub open spec fn wf_spec(&self) -> bool {
        self.ts@.len() > 0
            && self.ts@.len() == self.snapshots@.len()
            && monotone_times_spec(self.ts@)
    }

    pub fn try_new(ts: Vec<ExactRat>, snapshots: Vec<Snapshot>, base_idx: usize) -> (res: Option<Self>)
        requires
            forall|k: int| 0 <= k < ts@.len() ==> (#[trigger] ts@[k]).wf(),
        ensures
            match res {
                Some(t) => t.wf_spec()
                    && t.base_idx == base_idx
                    && t.base_idx + t.ts@.len() <= usize::MAX
                    && t.ts@ == ts@
                    && t.snapshots@ == snapshots@,
                None => true,
            },
    {
        if ts.len() == 0 || ts.len() != snapshots.len() || ts.len() > usize::MAX - base_idx {
            return None;
        }
        let mut i: usize = 1;
        while i < ts.len()
            invariant
                1 <= i <= ts@.len(),
                forall|k: int| 0 <= k < ts@.len() ==> (#[trigger] ts@[k]).wf(),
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
        })
    }

    pub fn is_strict_mono(&self) -> (b: bool)
        requires
            self.wf_spec(),
        ensures
            b == strict_mono_times_spec(self.ts@),
    {
        if self.ts.len() <= 1 {
            return true;
        }
        let mut i: usize = 1;
        while i < self.ts.len()
            invariant
                self.wf_spec(),
                1 <= i <= self.ts.len(),
                forall|a: int, b_idx: int|
                    0 <= a < b_idx < i ==> rat_lt((#[trigger] self.ts@[a]).view_rat(), (#[trigger] self.ts@[b_idx]).view_rat()),
            decreases self.ts.len() - i,
        {
            if !self.ts[i - 1].lt_rat(&self.ts[i]) {
                return false;
            }
            proof {
                assert forall|a: int, b_idx: int|
                    0 <= a < b_idx < i + 1
                    implies rat_lt((#[trigger] self.ts@[a]).view_rat(), (#[trigger] self.ts@[b_idx]).view_rat()) by {
                    if b_idx == i {
                        if a < i - 1 {
                            ExactRat::lemma_rat_lt_trans(
                                self.ts@[a].view_rat(),
                                self.ts@[i - 1].view_rat(),
                                self.ts@[i as int].view_rat(),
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
            local_idx < self.ts@.len(),
            self.base_idx + self.ts@.len() <= usize::MAX,
        ensures
            res == self.base_idx + local_idx,
    {
        self.base_idx + local_idx
    }

    /// Horizon-local trace slice preserving all equal-timestamp ties in
    /// `[ts[anchor] - dm, ts[anchor] + dp]` and rebasing `base_idx := base_idx + lo`.
    /// Mirrors `CRV.sliceTrace` and `CRV.sliceIndex` in `CrvBlock1/HorizonLocality.lean`.
    pub fn slice_trace(&self, anchor: usize, dm: &ExactRat, dp: &ExactRat) -> (res: (IndexedTrace, usize))
        requires
            self.wf_spec(),
            anchor < self.ts@.len(),
            dm.wf(),
            dp.wf(),
            rat_le(rat_zero(), dm.view_rat()),
            rat_le(rat_zero(), dp.view_rat()),
            self.base_idx + self.ts@.len() <= usize::MAX,
        ensures
            res.0.wf_spec(),
            res.1 < res.0.ts@.len(),
            res.0.base_idx <= self.base_idx + anchor,
            res.0.base_idx + res.1 == self.base_idx + anchor,
            rat_eq(res.0.ts@[res.1 as int].view_rat(), self.ts@[anchor as int].view_rat()),
    {
        let t_anchor = &self.ts[anchor];
        let lo_bound = t_anchor.sub(dm);
        let hi_bound = t_anchor.add(dp);

        let mut lo: usize = 0;
        while lo < anchor && self.ts[lo].lt_rat(&lo_bound)
            invariant
                self.wf_spec(),
                lo_bound.wf(),
                anchor < self.ts.len(),
                0 <= lo <= anchor,
            decreases anchor - lo,
        {
            lo += 1;
        }

        let mut hi: usize = anchor;
        while hi + 1 < self.ts.len() && self.ts[hi + 1].le_rat(&hi_bound)
            invariant
                self.wf_spec(),
                hi_bound.wf(),
                anchor <= hi < self.ts.len(),
            decreases self.ts.len() - 1 - hi,
        {
            hi += 1;
        }

        let mut sliced_ts: Vec<ExactRat> = Vec::new();
        let mut sliced_snaps: Vec<Snapshot> = Vec::new();
        let mut idx: usize = lo;
        while idx <= hi
            invariant
                self.wf_spec(),
                lo <= anchor <= hi < self.ts.len(),
                lo <= idx <= hi + 1,
                sliced_ts@.len() == idx - lo,
                sliced_snaps@.len() == idx - lo,
                monotone_times_spec(sliced_ts@),
                forall|k: int| 0 <= k < sliced_ts@.len() ==> sliced_ts@[k] == self.ts@[lo + k],
            decreases (hi + 1) - idx,
        {
            sliced_ts.push(self.ts[idx].clone_rat());
            sliced_snaps.push(clone_snapshot(&self.snapshots[idx]));
            idx += 1;
        }

        let slice = IndexedTrace {
            ts: sliced_ts,
            snapshots: sliced_snaps,
            base_idx: self.base_idx + lo,
        };
        (slice, anchor - lo)
    }

    #[verifier::external_body]
    pub fn active_domain_values(&self) -> Vec<ExactRat> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < self.snapshots.len() {
            for v in self.snapshots[i].active_domain_values() {
                if !out.iter().any(|existing: &ExactRat| existing.eq_rat(&v)) {
                    out.push(v);
                }
            }
            i += 1;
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
        Self::try_new(ts, snapshots, base_idx)
            .ok_or("timestamps must be monotone non-decreasing")
    }
}
