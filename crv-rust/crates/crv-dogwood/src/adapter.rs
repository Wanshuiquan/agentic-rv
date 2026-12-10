//! Engine-level lifecycle adapter (`TemporalAdapter`) implementing `try_observe`
//! pre-mutation validation, partition routing, and complete leaf evaluation
//! (`algorithm/00` §3).

use std::collections::BTreeMap;
use vstd::prelude::*;

use crate::compiler::{BoolPlan, RowsPlan, certify_safe_fragment, eval_checked_bool, to_core_plan};
use crate::eval::{DogwoodEvent, DogwoodFormula, eval_bool, validate_formula_field_paths};
use crate::incremental::{IncrementalPlan, PartitionLeafEngine, compile_incremental_plan};
use crate::value::{DogwoodValue, lookup, try_encode_field_path};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdapterRejection {
    Nonconforming { reason: String },
    Unavailable { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedLeaf {
    pub(crate) id: String,
    pub(crate) formula: DogwoodFormula,
    pub(crate) compiled: Option<(BoolPlan, RowsPlan)>,
}

impl PreparedLeaf {
    pub fn id(&self) -> &str {
        &self.id
    }

    pub fn formula(&self) -> &DogwoodFormula {
        &self.formula
    }

    pub fn compiled(&self) -> Option<&(BoolPlan, RowsPlan)> {
        self.compiled.as_ref()
    }
}

/// Complete lifecycle backend matching Dogwood's `TemporalEngine` contract (`engine.rs:316-422`).
#[derive(Debug, Clone)]
pub struct TemporalAdapter {
    partitioning_enabled: bool,
    generation: u64,
    partition_keys: Vec<Vec<String>>,
    authored_ids: Vec<String>,
    leaves: Vec<PreparedLeaf>,
    has_observed: bool,
    global_trace: Vec<DogwoodEvent>,
    partitioned_traces: BTreeMap<String, Vec<DogwoodEvent>>,
    last_partition: Option<String>,
    incremental_plans: Vec<Option<IncrementalPlan>>,
    global_incremental: Vec<Option<PartitionLeafEngine>>,
    partitioned_incremental: BTreeMap<String, Vec<Option<PartitionLeafEngine>>>,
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
            has_observed: false,
            global_trace: Vec::new(),
            partitioned_traces: BTreeMap::new(),
            last_partition: None,
            incremental_plans: Vec::new(),
            global_incremental: Vec::new(),
            partitioned_incremental: BTreeMap::new(),
        }
    }

    pub fn has_observed(&self) -> bool {
        self.has_observed
    }

    pub fn partition_keys(&self) -> &[Vec<String>] {
        &self.partition_keys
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

    pub fn set_partition_keys(&mut self, keys: Vec<Vec<String>>) -> Result<(), String> {
        for (idx, path) in keys.iter().enumerate() {
            if try_encode_field_path(path).is_none() {
                return Err(format!(
                    "partition key at index {idx} has an empty field path; expected at least one segment"
                ));
            }
        }
        if keys == self.partition_keys {
            return Ok(());
        }
        if self.has_observed
            || !self.global_trace.is_empty()
            || !self.partitioned_traces.is_empty()
        {
            return Err(
                "cannot change partition keys after event observation has started".to_string(),
            );
        }
        self.partition_keys = keys;
        self.last_partition = None;
        self.global_incremental = Self::init_engines(&self.incremental_plans);
        self.partitioned_incremental.clear();
        Ok(())
    }

    pub fn set_authored_leaves(&mut self, leaf_ids: Vec<String>) {
        self.authored_ids = leaf_ids;
    }

    pub fn supports_policy_update(&self) -> bool {
        false
    }

    fn init_engines(plans: &[Option<IncrementalPlan>]) -> Vec<Option<PartitionLeafEngine>> {
        plans
            .iter()
            .map(|opt| opt.as_ref().and_then(PartitionLeafEngine::from_plan))
            .collect()
    }

    fn step_engines(engines: &mut [Option<PartitionLeafEngine>], event: &DogwoodEvent) {
        for slot in engines.iter_mut() {
            if let Some(engine) = slot.as_mut() {
                if !engine.step(event) {
                    *slot = None;
                }
            }
        }
    }

    fn rebuild_incremental_states(&mut self) {
        self.global_incremental = Self::init_engines(&self.incremental_plans);
        for ev in &self.global_trace {
            Self::step_engines(&mut self.global_incremental, ev);
        }
        self.partitioned_incremental.clear();
        for (pkey, trace) in &self.partitioned_traces {
            let mut engines = Self::init_engines(&self.incremental_plans);
            for ev in trace {
                Self::step_engines(&mut engines, ev);
            }
            self.partitioned_incremental.insert(pkey.clone(), engines);
        }
    }

    /// Number of prepared leaves that statically compiled to incremental online monitors.
    pub fn incremental_leaf_count(&self) -> usize {
        self.incremental_plans.iter().filter(|p| p.is_some()).count()
    }

    /// Whether leaf `leaf_idx` is currently served by an active incremental monitor in the active trace.
    pub fn is_active_leaf_incremental(&self, leaf_idx: usize) -> bool {
        let engines = if self.partitioning_enabled && !self.partition_keys.is_empty() {
            self.last_partition
                .as_ref()
                .and_then(|pkey| self.partitioned_incremental.get(pkey))
                .map(Vec::as_slice)
        } else {
            Some(self.global_incremental.as_slice())
        };
        engines
            .and_then(|vec| vec.get(leaf_idx))
            .and_then(|opt| opt.as_ref())
            .is_some_and(PartitionLeafEngine::is_active)
    }

    pub fn prepare(&mut self, leaves: Vec<(String, DogwoodFormula)>) -> Result<(), String> {
        let mut seen_ids: BTreeMap<&str, usize> = BTreeMap::new();
        for (idx, (id, formula)) in leaves.iter().enumerate() {
            if let Some(&first_idx) = seen_ids.get(id.as_str()) {
                return Err(format!(
                    "duplicate leaf id `{}` at indices {} and {}",
                    crate::value::bounded_snippet(id),
                    first_idx,
                    idx
                ));
            }
            seen_ids.insert(id.as_str(), idx);
            validate_formula_field_paths(formula).map_err(|msg| {
                format!(
                    "leaf `{}` has invalid field path: {msg}",
                    crate::value::bounded_snippet(id)
                )
            })?;
        }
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
        self.incremental_plans = self
            .leaves
            .iter()
            .map(|leaf| compile_incremental_plan(&leaf.formula))
            .collect();
        self.rebuild_incremental_states();
        Ok(())
    }

    fn partition_key_for(&self, event: &DogwoodEvent) -> Result<String, AdapterRejection> {
        let mut key_parts = Vec::with_capacity(self.partition_keys.len());
        for path in &self.partition_keys {
            let Some(joined) = try_encode_field_path(path) else {
                return Err(AdapterRejection::Nonconforming {
                    reason: "partition key field path must contain at least one segment".to_string(),
                });
            };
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
            let plans = &self.incremental_plans;
            let engines = self
                .partitioned_incremental
                .entry(pkey.clone())
                .or_insert_with(|| Self::init_engines(plans));
            Self::step_engines(engines, &event);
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
            Self::step_engines(&mut self.global_incremental, &event);
            self.global_trace.push(event);
        }
        self.has_observed = true;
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
        let active_engines: Option<&[Option<PartitionLeafEngine>]> =
            if self.partitioning_enabled && !self.partition_keys.is_empty() {
                self.last_partition
                    .as_ref()
                    .and_then(|pkey| self.partitioned_incremental.get(pkey))
                    .map(Vec::as_slice)
            } else {
                Some(self.global_incremental.as_slice())
            };

        let empty_env = Vec::new();
        let idx = trace.len() - 1;
        let mut out = BTreeMap::new();
        for (leaf_idx, leaf) in self.leaves.iter().enumerate() {
            let verdict = if let Some(engine) = active_engines
                .and_then(|engines| engines.get(leaf_idx))
                .and_then(|opt| opt.as_ref())
                .filter(|e| e.is_active())
            {
                engine.verdict()
            } else if let Some((ref bool_plan, _)) = leaf.compiled {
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
