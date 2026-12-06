//! Engine-level lifecycle adapter (`TemporalAdapter`) implementing `try_observe`
//! pre-mutation validation, partition routing, and complete leaf evaluation
//! (`algorithm/00` §3).

use std::collections::BTreeMap;
use vstd::prelude::*;

use crate::compiler::{BoolPlan, RowsPlan, certify_safe_fragment, eval_checked_bool, to_core_plan};
use crate::eval::{DogwoodEvent, DogwoodFormula, eval_bool};
use crate::value::{DogwoodValue, lookup};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdapterRejection {
    Nonconforming { reason: String },
    Unavailable { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedLeaf {
    pub id: String,
    pub formula: DogwoodFormula,
    pub compiled: Option<(BoolPlan, RowsPlan)>,
}

/// Complete lifecycle backend matching Dogwood's `TemporalEngine` contract (`engine.rs:316-422`).
#[derive(Debug, Clone)]
pub struct TemporalAdapter {
    partitioning_enabled: bool,
    generation: u64,
    partition_keys: Vec<Vec<String>>,
    authored_ids: Vec<String>,
    leaves: Vec<PreparedLeaf>,
    global_trace: Vec<DogwoodEvent>,
    partitioned_traces: BTreeMap<String, Vec<DogwoodEvent>>,
    last_partition: Option<String>,
}

verus! {

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTemporalAdapter(TemporalAdapter);

pub uninterp spec fn adapter_monotone_spec(adapter: TemporalAdapter) -> bool;

} // verus!

impl TemporalAdapter {
    pub fn new(enable_partitioning: bool) -> Self {
        Self {
            partitioning_enabled: enable_partitioning,
            generation: 0,
            partition_keys: Vec::new(),
            authored_ids: Vec::new(),
            leaves: Vec::new(),
            global_trace: Vec::new(),
            partitioned_traces: BTreeMap::new(),
            last_partition: None,
        }
    }

    pub fn set_generation(&mut self, generation: u64) {
        self.generation = generation;
    }

    pub fn generation(&self) -> u64 {
        self.generation
    }

    pub fn supports_partitioning(&self) -> bool {
        self.partitioning_enabled
    }

    pub fn set_partition_keys(&mut self, keys: Vec<Vec<String>>) {
        self.partition_keys = keys;
    }

    pub fn set_authored_leaves(&mut self, leaf_ids: Vec<String>) {
        self.authored_ids = leaf_ids;
    }

    pub fn supports_policy_update(&self) -> bool {
        false
    }

    pub fn prepare(&mut self, leaves: Vec<(String, DogwoodFormula)>) -> Result<(), String> {
        self.leaves = leaves
            .into_iter()
            .map(|(id, formula)| {
                let compiled = certify_safe_fragment(&formula).map(|s| to_core_plan(&s));
                PreparedLeaf {
                    id,
                    formula,
                    compiled,
                }
            })
            .collect();
        Ok(())
    }

    fn partition_key_for(&self, event: &DogwoodEvent) -> Result<String, AdapterRejection> {
        let mut key_parts = Vec::with_capacity(self.partition_keys.len());
        for path in &self.partition_keys {
            let joined = path.join(".");
            let Some(val) = lookup(&event.fields, &joined) else {
                return Err(AdapterRejection::Nonconforming {
                    reason: format!("missing required partition key `{joined}`"),
                });
            };
            if val.is_null() {
                return Err(AdapterRejection::Nonconforming {
                    reason: format!("partition key `{joined}` is null"),
                });
            }
            key_parts.push(val.canonicalize());
        }
        Ok(key_parts.join("|"))
    }

    /// Pre-mutation validation followed by atomic append (`[M-11]`).
    /// On violation, returns `Err(AdapterRejection::Nonconforming)` without mutating history.
    pub fn try_observe(&mut self, event: DogwoodEvent) -> Result<(), AdapterRejection> {
        if self.partitioning_enabled && !self.partition_keys.is_empty() {
            let pkey = self.partition_key_for(&event)?;
            if let Some(last) = self
                .partitioned_traces
                .get(&pkey)
                .and_then(|tr| tr.last())
            {
                if event.ts < last.ts {
                    return Err(AdapterRejection::Nonconforming {
                        reason: format!(
                            "out-of-order timestamp {} < {} in partition `{pkey}`",
                            event.ts, last.ts
                        ),
                    });
                }
            }
            self.partitioned_traces
                .entry(pkey.clone())
                .or_default()
                .push(event);
            self.last_partition = Some(pkey);
        } else {
            if let Some(last) = self.global_trace.last() {
                if event.ts < last.ts {
                    return Err(AdapterRejection::Nonconforming {
                        reason: format!(
                            "out-of-order timestamp {} < {}",
                            event.ts, last.ts
                        ),
                    });
                }
            }
            self.global_trace.push(event);
        }
        Ok(())
    }

    pub fn observe(&mut self, event: DogwoodEvent) {
        let _ = self.try_observe(event);
    }

    pub fn active_trace_len(&self) -> usize {
        if self.partitioning_enabled && !self.partition_keys.is_empty() {
            self.last_partition
                .as_ref()
                .and_then(|k| self.partitioned_traces.get(k))
                .map_or(0, Vec::len)
        } else {
            self.global_trace.len()
        }
    }

    /// Return the active trace slice (partitioned by last event when enabled, otherwise global).
    pub fn active_trace(&self) -> Result<&[DogwoodEvent], String> {
        let trace: &[DogwoodEvent] = if self.partitioning_enabled && !self.partition_keys.is_empty() {
            let Some(ref pkey) = self.last_partition else {
                return Err("no event observed".to_string());
            };
            self.partitioned_traces
                .get(pkey)
                .map(Vec::as_slice)
                .unwrap_or(&[])
        } else {
            self.global_trace.as_slice()
        };
        if trace.is_empty() {
            return Err("no event observed".to_string());
        }
        Ok(trace)
    }

    /// Evaluate every prepared leaf ID at the most recently observed event (`engine.rs:368-371`).
    pub fn evaluate(&self) -> Result<BTreeMap<String, bool>, String> {
        let trace = self.active_trace()?;

        let empty_env = Vec::new();
        let idx = trace.len() - 1;
        let mut out = BTreeMap::new();
        for leaf in &self.leaves {
            let verdict = if let Some((ref bool_plan, _)) = leaf.compiled {
                eval_checked_bool(bool_plan, trace, idx, &empty_env)
                    .unwrap_or_else(|| eval_bool(trace, idx, &empty_env, &leaf.formula))
            } else {
                eval_bool(trace, idx, &empty_env, &leaf.formula)
            };
            out.insert(leaf.id.clone(), verdict);
        }
        Ok(out)
    }
}

pub fn make_canonical_null_stripped_obj(entries: Vec<(String, DogwoodValue)>) -> DogwoodValue {
    DogwoodValue::Obj(entries)
}
