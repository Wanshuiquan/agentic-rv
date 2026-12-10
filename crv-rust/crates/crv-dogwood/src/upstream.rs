//! Thin bridge implementing upstream `dogwood_language::TemporalEngine`
//! over [`TemporalAdapter`](crate::adapter::TemporalAdapter).
//!
//! Enabled with `--features dogwood-upstream`.

use std::collections::{BTreeMap, BTreeSet};

use dogwood_language::cedar::Schema;
use dogwood_language::temporal_ast::{
    AggExprKind, ArithOp, BinderSlot, CmpOp as DwCmpOp, Condition, ConditionKind, Term as DwTerm,
    TimeUnit as DwTimeUnit, WithinSpec,
};
use dogwood_language::{
    Error as DwError, Event as DwEvent, EventSignature, PartitionKey, Rejection as DwRejection,
    TemporalBindings, TemporalEngine, TemporalField, Value as DwValue,
};

use crate::adapter::{AdapterRejection, TemporalAdapter};
use crate::eval::{
    Agg, Arith, Cmp, DogwoodEvent, DogwoodFormula, Identity, Predicate, Term, TimeUnit, Window,
};
use crate::value::{DogwoodValue, try_encode_field_path};

/// Official upstream `dogwood_language::TemporalEngine` wrapper backed by `crv-dogwood`.
#[derive(Debug, Clone)]
pub struct DogwoodTemporalEngine {
    adapter: TemporalAdapter,
    needed_logged_paths: Vec<(String, Vec<String>)>,
    needed_partition_paths: Vec<(String, Vec<String>)>,
    needed_context_paths: Vec<Vec<String>>,
    needed_scope_paths: Vec<Vec<String>>,
    partition_key_error: Option<String>,
}

impl DogwoodTemporalEngine {
    pub fn new(enable_partitioning: bool) -> Self {
        Self {
            adapter: TemporalAdapter::new(enable_partitioning),
            needed_logged_paths: Vec::new(),
            needed_partition_paths: Vec::new(),
            needed_context_paths: Vec::new(),
            needed_scope_paths: Vec::new(),
            partition_key_error: None,
        }
    }

    pub fn adapter(&self) -> &TemporalAdapter {
        &self.adapter
    }

    pub fn try_set_partition_keys(&mut self, keys: &[PartitionKey]) -> Result<(), String> {
        let mut encoded = Vec::with_capacity(keys.len());
        let mut raw_paths = Vec::with_capacity(keys.len());
        for (idx, k) in keys.iter().enumerate() {
            let Some(key_str) = try_encode_field_path(&k.field_path) else {
                return Err(format!(
                    "partition key at index {idx} has an empty field path; expected at least one segment"
                ));
            };
            encoded.push((key_str, k.field_path.clone()));
            raw_paths.push(k.field_path.clone());
        }
        self.adapter.set_partition_keys(raw_paths)?;
        self.needed_partition_paths = encoded;
        self.partition_key_error = None;
        Ok(())
    }
}

fn convert_value(root: &DwValue) -> DogwoodValue {
    enum ValFrame<'a> {
        Enter(&'a DwValue),
        FinishArray(usize),
        FinishObject(Vec<String>),
    }

    let mut work: Vec<ValFrame<'_>> = vec![ValFrame::Enter(root)];
    let mut out: Vec<DogwoodValue> = Vec::new();
    while let Some(frame) = work.pop() {
        match frame {
            ValFrame::Enter(v) => match v {
                DwValue::Null => out.push(DogwoodValue::Null),
                DwValue::Bool(b) => out.push(DogwoodValue::Bool(*b)),
                DwValue::Int(i) => out.push(DogwoodValue::Int(*i)),
                DwValue::Decimal(s) => out.push(DogwoodValue::decimal_from_raw(s.clone())),
                DwValue::String(s) => out.push(DogwoodValue::Str(s.clone())),
                DwValue::Entity { ty, id } => out.push(DogwoodValue::Entity {
                    ty: ty.clone(),
                    id: id.clone(),
                }),
                DwValue::Array(items) => {
                    work.push(ValFrame::FinishArray(items.len()));
                    for item in items.iter().rev() {
                        work.push(ValFrame::Enter(item));
                    }
                }
                DwValue::Object(map) => {
                    let keys: Vec<String> = map.keys().cloned().collect();
                    work.push(ValFrame::FinishObject(keys));
                    for val in map.values().rev() {
                        work.push(ValFrame::Enter(val));
                    }
                }
            },
            ValFrame::FinishArray(n) => {
                let start = out.len() - n;
                let items = out.drain(start..).collect();
                out.push(DogwoodValue::Array(items));
            }
            ValFrame::FinishObject(keys) => {
                let start = out.len() - keys.len();
                let pairs = keys.into_iter().zip(out.drain(start..)).collect();
                out.push(DogwoodValue::Obj(pairs));
            }
        }
    }
    out.pop().expect("convert_value produced no value")
}

fn convert_unit(u: DwTimeUnit) -> TimeUnit {
    match u {
        DwTimeUnit::Seconds => TimeUnit::Seconds,
        DwTimeUnit::Minutes => TimeUnit::Minutes,
        DwTimeUnit::Hours => TimeUnit::Hours,
        DwTimeUnit::Days => TimeUnit::Days,
    }
}

fn convert_window(w: &WithinSpec) -> Result<Window, String> {
    match w {
        WithinSpec::Concrete(iv) => Ok(Window {
            amount: iv.amount,
            unit: convert_unit(iv.unit),
        }),
        WithinSpec::ParamRef(p) => Err(format!("unexpanded macro window parameter ?{p}")),
    }
}

fn convert_binder(slot: &BinderSlot) -> Result<String, String> {
    match slot {
        BinderSlot::Name(s) => Ok(s.clone()),
        BinderSlot::ParamRef(p) => Err(format!("unexpanded macro param ?{p}")),
        BinderSlot::BinderRef(b) => Err(format!("unexpanded macro binder ${b}")),
    }
}

fn convert_arith(op: ArithOp) -> Arith {
    match op {
        ArithOp::Add => Arith::Add,
        ArithOp::Sub => Arith::Sub,
        ArithOp::Mul => Arith::Mul,
    }
}

fn convert_cmp(op: DwCmpOp) -> Cmp {
    match op {
        DwCmpOp::Eq => Cmp::Eq,
        DwCmpOp::NotEq => Cmp::Ne,
        DwCmpOp::Lt => Cmp::Lt,
        DwCmpOp::Le => Cmp::Le,
        DwCmpOp::Gt => Cmp::Gt,
        DwCmpOp::Ge => Cmp::Ge,
    }
}

enum AstRoot<'a> {
    Cond(&'a Condition),
    Term(&'a DwTerm),
}

enum ConvTask<'a> {
    EnterCond(&'a Condition),
    EnterTerm(&'a DwTerm),
    BuildAnd,
    BuildOr,
    BuildNot,
    BuildFormerly(Window),
    BuildPrevious(Window),
    BuildSince(Window),
    BuildPred {
        namespace: Vec<String>,
        action: String,
        kind: String,
        arg_names: Vec<String>,
    },
    BuildCmp(Cmp),
    BuildExists(String),
    BuildTermArray(usize),
    BuildTermArith(Arith),
    BuildTermAgg {
        kind: Agg,
        for_vars: Vec<String>,
    },
}

fn convert_ast(
    root: AstRoot<'_>,
    logged_paths: &mut BTreeMap<String, Vec<String>>,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) -> Result<(Option<DogwoodFormula>, Option<Term>), String> {
    let mut work: Vec<ConvTask<'_>> = Vec::new();
    match root {
        AstRoot::Cond(c) => work.push(ConvTask::EnterCond(c)),
        AstRoot::Term(t) => work.push(ConvTask::EnterTerm(t)),
    }
    let mut conds: Vec<DogwoodFormula> = Vec::new();
    let mut terms: Vec<Term> = Vec::new();

    while let Some(task) = work.pop() {
        match task {
            ConvTask::EnterCond(c) => match &c.kind {
                ConditionKind::And { left, right } => {
                    work.push(ConvTask::BuildAnd);
                    work.push(ConvTask::EnterCond(right));
                    work.push(ConvTask::EnterCond(left));
                }
                ConditionKind::Or { left, right } => {
                    work.push(ConvTask::BuildOr);
                    work.push(ConvTask::EnterCond(right));
                    work.push(ConvTask::EnterCond(left));
                }
                ConditionKind::Not { inner } => {
                    work.push(ConvTask::BuildNot);
                    work.push(ConvTask::EnterCond(inner));
                }
                ConditionKind::Formerly { within, body } => {
                    work.push(ConvTask::BuildFormerly(convert_window(within)?));
                    work.push(ConvTask::EnterCond(body));
                }
                ConditionKind::Previous { within, body } => {
                    work.push(ConvTask::BuildPrevious(convert_window(within)?));
                    work.push(ConvTask::EnterCond(body));
                }
                ConditionKind::Since {
                    left,
                    within,
                    right,
                } => {
                    work.push(ConvTask::BuildSince(convert_window(within)?));
                    work.push(ConvTask::EnterCond(right));
                    work.push(ConvTask::EnterCond(left));
                }
                ConditionKind::Predicate(p) => {
                    let mut arg_names = Vec::with_capacity(p.args.len());
                    for arg in &p.args {
                        let segs = arg.field_path();
                        if segs.is_empty() {
                            return Err("predicate field path must contain at least one segment".to_string());
                        }
                        logged_paths
                            .entry(arg.name.clone())
                            .or_insert(segs);
                        arg_names.push(arg.name.clone());
                    }
                    work.push(ConvTask::BuildPred {
                        namespace: p.namespace.clone(),
                        action: p.action.clone(),
                        kind: p.kind.clone(),
                        arg_names,
                    });
                    for arg in p.args.iter().rev() {
                        work.push(ConvTask::EnterTerm(&arg.value));
                    }
                }
                ConditionKind::Comparison { op, left, right } => {
                    work.push(ConvTask::BuildCmp(convert_cmp(*op)));
                    work.push(ConvTask::EnterTerm(right));
                    work.push(ConvTask::EnterTerm(left));
                }
                ConditionKind::Exists { var, body } => {
                    work.push(ConvTask::BuildExists(convert_binder(&var.slot)?));
                    work.push(ConvTask::EnterCond(body));
                }
                ConditionKind::Tp { var } => {
                    conds.push(DogwoodFormula::Tp(convert_binder(var)?));
                }
                ConditionKind::Call(call) => {
                    return Err(format!("unexpanded macro call {}", call.name));
                }
                ConditionKind::SigilRef { name, .. } => {
                    return Err(format!("unexpanded sigil ref {name}"));
                }
                ConditionKind::Refine { .. } => {
                    return Err("unexpanded refine node".to_string());
                }
            },
            ConvTask::EnterTerm(t) => match t {
                DwTerm::Entity { ty, id } => terms.push(Term::Lit(DogwoodValue::Entity {
                    ty: ty.clone(),
                    id: id.clone(),
                })),
                DwTerm::Integer(i) => terms.push(Term::Lit(DogwoodValue::Int(*i))),
                DwTerm::Decimal(raw) => {
                    terms.push(Term::Lit(DogwoodValue::decimal_from_raw(raw.clone())))
                }
                DwTerm::String(s) => terms.push(Term::Lit(DogwoodValue::Str(s.clone()))),
                DwTerm::Bool(b) => terms.push(Term::Lit(DogwoodValue::Bool(*b))),
                DwTerm::ContextField(path) => {
                    if path.is_empty() {
                        return Err("context field path must contain at least one segment".to_string());
                    }
                    ctx_paths.insert(path.clone());
                    terms.push(Term::ContextField(path.clone()));
                }
                DwTerm::ScopeField(path) => {
                    if path.is_empty() {
                        return Err("scope field path must contain at least one segment".to_string());
                    }
                    scope_paths.insert(path.clone());
                    terms.push(Term::ScopeField(path.clone()));
                }
                DwTerm::Var(name) => terms.push(Term::Var(name.clone())),
                DwTerm::Wildcard => terms.push(Term::Wildcard),
                DwTerm::Array(items) => {
                    work.push(ConvTask::BuildTermArray(items.len()));
                    for item in items.iter().rev() {
                        work.push(ConvTask::EnterTerm(item));
                    }
                }
                DwTerm::Arith { op, left, right } => {
                    work.push(ConvTask::BuildTermArith(convert_arith(*op)));
                    work.push(ConvTask::EnterTerm(right));
                    work.push(ConvTask::EnterTerm(left));
                }
                DwTerm::Agg(agg) => match &agg.kind {
                    AggExprKind::Count { for_vars, body } => {
                        let vars = for_vars
                            .iter()
                            .map(|b| convert_binder(&b.slot))
                            .collect::<Result<Vec<_>, _>>()?;
                        work.push(ConvTask::BuildTermAgg {
                            kind: Agg::Count,
                            for_vars: vars,
                        });
                        work.push(ConvTask::EnterCond(body));
                    }
                    AggExprKind::Sum {
                        bound_var,
                        for_vars,
                        body,
                    } => {
                        let col = convert_binder(bound_var)?;
                        let vars = for_vars
                            .iter()
                            .map(|b| convert_binder(&b.slot))
                            .collect::<Result<Vec<_>, _>>()?;
                        work.push(ConvTask::BuildTermAgg {
                            kind: Agg::Sum(col),
                            for_vars: vars,
                        });
                        work.push(ConvTask::EnterCond(body));
                    }
                    AggExprKind::Call(c) => {
                        return Err(format!("unexpanded macro aggregate call {}", c.name));
                    }
                },
                DwTerm::ParamRef(p) => return Err(format!("unexpanded macro param ?{p}")),
                DwTerm::BinderRef(b) => return Err(format!("unexpanded macro binder ${b}")),
            },
            ConvTask::BuildAnd => {
                let r = conds.pop().expect("BuildAnd missing rhs");
                let l = conds.pop().expect("BuildAnd missing lhs");
                conds.push(DogwoodFormula::And(Box::new(l), Box::new(r)));
            }
            ConvTask::BuildOr => {
                let r = conds.pop().expect("BuildOr missing rhs");
                let l = conds.pop().expect("BuildOr missing lhs");
                conds.push(DogwoodFormula::Or(Box::new(l), Box::new(r)));
            }
            ConvTask::BuildNot => {
                let inner = conds.pop().expect("BuildNot missing inner");
                conds.push(DogwoodFormula::Not(Box::new(inner)));
            }
            ConvTask::BuildFormerly(w) => {
                let body = conds.pop().expect("BuildFormerly missing body");
                conds.push(DogwoodFormula::Formerly(w, Box::new(body)));
            }
            ConvTask::BuildPrevious(w) => {
                let body = conds.pop().expect("BuildPrevious missing body");
                conds.push(DogwoodFormula::Previous(w, Box::new(body)));
            }
            ConvTask::BuildSince(w) => {
                let r = conds.pop().expect("BuildSince missing rhs");
                let l = conds.pop().expect("BuildSince missing lhs");
                conds.push(DogwoodFormula::Since(w, Box::new(l), Box::new(r)));
            }
            ConvTask::BuildPred {
                namespace,
                action,
                kind,
                arg_names,
            } => {
                let start = terms.len() - arg_names.len();
                let args = arg_names.into_iter().zip(terms.drain(start..)).collect();
                conds.push(DogwoodFormula::Predicate(Predicate {
                    identity: Identity {
                        namespace,
                        action,
                        kind,
                    },
                    args,
                }));
            }
            ConvTask::BuildCmp(op) => {
                let r = terms.pop().expect("BuildCmp missing rhs");
                let l = terms.pop().expect("BuildCmp missing lhs");
                conds.push(DogwoodFormula::Comparison {
                    op,
                    left: l,
                    right: r,
                });
            }
            ConvTask::BuildExists(v) => {
                let body = conds.pop().expect("BuildExists missing body");
                conds.push(DogwoodFormula::Exists(v, Box::new(body)));
            }
            ConvTask::BuildTermArray(n) => {
                let start = terms.len() - n;
                let items = terms.drain(start..).collect();
                terms.push(Term::Array(items));
            }
            ConvTask::BuildTermArith(op) => {
                let r = terms.pop().expect("BuildTermArith missing rhs");
                let l = terms.pop().expect("BuildTermArith missing lhs");
                terms.push(Term::Arith {
                    op,
                    left: Box::new(l),
                    right: Box::new(r),
                });
            }
            ConvTask::BuildTermAgg { kind, for_vars } => {
                let body = conds.pop().expect("BuildTermAgg missing body");
                terms.push(Term::Agg {
                    kind,
                    for_vars,
                    body: Box::new(body),
                });
            }
        }
    }

    Ok((conds.pop(), terms.pop()))
}

#[cfg_attr(not(test), allow(dead_code))]
fn convert_term(
    t: &DwTerm,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) -> Result<Term, String> {
    let mut logged_paths = BTreeMap::new();
    convert_ast(AstRoot::Term(t), &mut logged_paths, ctx_paths, scope_paths)
        .map(|(_, term)| term.expect("term root"))
}

#[cfg_attr(not(test), allow(dead_code))]
fn convert_condition(
    c: &Condition,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) -> Result<DogwoodFormula, String> {
    let mut logged_paths = BTreeMap::new();
    convert_condition_with_logged(c, &mut logged_paths, ctx_paths, scope_paths)
}

fn convert_condition_with_logged(
    c: &Condition,
    logged_paths: &mut BTreeMap<String, Vec<String>>,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) -> Result<DogwoodFormula, String> {
    convert_ast(AstRoot::Cond(c), logged_paths, ctx_paths, scope_paths)
        .map(|(cond, _)| cond.expect("cond root"))
}

/// Zero-clone reference-level scope attribute resolver matching upstream
/// `Event::scope_attr` (`value.rs:811-824`) for non-empty attribute tails on
/// `"principal"` and `"resource"`. Returns `None` for `"action"`, `"context"`,
/// any unsupported root, missing uid/attribute, or non-object mid-path value.
fn resolve_scope_attr_ref<'a>(
    event: &'a DwEvent,
    root: &str,
    attrs: &[String],
) -> Option<&'a DwValue> {
    let (first_attr, deeper) = attrs.split_first()?;
    let uid = match root {
        "principal" => event.principal_uid()?,
        "resource" => event.resource_uid()?,
        _ => return None,
    };
    let mut cur = event
        .entity_attributes(&uid)
        .find(|(name, _)| *name == first_attr.as_str())
        .map(|(_, val)| val)?;
    for seg in deeper {
        match cur {
            DwValue::Object(map) => cur = map.get(seg.as_str())?,
            _ => return None,
        }
    }
    Some(cur)
}

impl TemporalEngine for DogwoodTemporalEngine {
    fn prepare(
        &mut self,
        leaves: &[TemporalField],
        _schema: &Schema,
        _events: &[EventSignature],
    ) -> Result<(), DwError> {
        if let Some(err) = &self.partition_key_error {
            return Err(DwError::Leaf {
                id: "__crv_dogwood_partition_keys".to_string(),
                message: err.clone(),
            });
        }
        let mut logged_paths = BTreeMap::new();
        let mut ctx_paths = BTreeSet::new();
        let mut scope_paths = BTreeSet::new();
        let mut converted_leaves = Vec::with_capacity(leaves.len());
        for leaf in leaves {
            let f = convert_condition_with_logged(
                &leaf.condition.condition,
                &mut logged_paths,
                &mut ctx_paths,
                &mut scope_paths,
            )
            .map_err(|message| DwError::Leaf {
                id: leaf.id.clone(),
                message,
            })?;
            converted_leaves.push((leaf.id.clone(), f));
        }
        self.adapter
            .prepare(converted_leaves)
            .map_err(|message| DwError::Leaf {
                id: "__crv_dogwood_prepare".to_string(),
                message,
            })?;
        self.needed_logged_paths = logged_paths.into_iter().collect();
        self.needed_context_paths = ctx_paths.into_iter().collect();
        self.needed_scope_paths = scope_paths.into_iter().collect();
        Ok(())
    }

    fn observe(&mut self, event: &DwEvent) {
        let _ = self.try_observe(event);
    }

    fn try_observe(&mut self, event: &DwEvent) -> Result<(), DwRejection> {
        if let Some(err) = &self.partition_key_error {
            return Err(DwRejection::Nonconforming {
                reason: err.clone(),
            });
        }
        let fields = if self.needed_logged_paths.is_empty()
            && self.needed_partition_paths.is_empty()
        {
            Vec::new()
        } else {
            let mut extracted = Vec::with_capacity(
                self.needed_logged_paths.len() + self.needed_partition_paths.len(),
            );
            for (key, segs) in &self.needed_logged_paths {
                if segs.is_empty() {
                    return Err(DwRejection::Nonconforming {
                        reason: "logged field path must contain at least one segment".to_string(),
                    });
                }
                if let Some(val_ref) = event.field_path(segs) {
                    extracted.push((key.clone(), convert_value(val_ref)));
                }
            }
            for (key, segs) in &self.needed_partition_paths {
                if segs.is_empty() {
                    return Err(DwRejection::Nonconforming {
                        reason: "partition key field path must contain at least one segment"
                            .to_string(),
                    });
                }
                if extracted.iter().all(|(existing, _)| existing != key) {
                    if let Some(val_ref) = event.field_path(segs) {
                        extracted.push((key.clone(), convert_value(val_ref)));
                    }
                }
            }
            extracted
        };
        let mut context_values = Vec::new();
        for path in &self.needed_context_paths {
            if path.is_empty() {
                return Err(DwRejection::Nonconforming {
                    reason: "context field path must contain at least one segment".to_string(),
                });
            }
            if let Some(v) = event.request_context_path(path) {
                context_values.push((path.clone(), convert_value(v)));
            }
        }
        let mut scope_values = Vec::new();
        for path in &self.needed_scope_paths {
            let Some((root, attrs)) = path.split_first() else {
                return Err(DwRejection::Nonconforming {
                    reason: "scope field path must contain at least one segment".to_string(),
                });
            };
            if attrs.is_empty() {
                if matches!(root.as_str(), "principal" | "resource") {
                    if let Some(v) = event.scope_attr(root, &[]) {
                        scope_values.push((path.clone(), convert_value(&v)));
                    }
                }
            } else if let Some(v_ref) = resolve_scope_attr_ref(event, root, attrs) {
                scope_values.push((path.clone(), convert_value(v_ref)));
            }
        }
        let translated = DogwoodEvent {
            ts: event.timestamp(),
            identity: Identity {
                namespace: event.namespace().to_vec(),
                action: event.action().to_string(),
                kind: event.kind().to_string(),
            },
            fields,
            context_values,
            scope_values,
        };
        self.adapter.try_observe(translated).map_err(|e| match e {
            AdapterRejection::Nonconforming { reason } => DwRejection::Nonconforming { reason },
            AdapterRejection::Unavailable { reason } => DwRejection::Unavailable { reason },
        })
    }

    fn set_generation(&mut self, generation: u64) {
        self.adapter.set_generation(generation);
    }

    fn evaluate(&mut self) -> Result<TemporalBindings, String> {
        if let Some(err) = &self.partition_key_error {
            return Err(err.clone());
        }
        self.adapter.evaluate()
    }

    fn supports_partitioning(&self) -> bool {
        self.adapter.supports_partitioning()
    }

    fn set_partition_keys(&mut self, keys: &[PartitionKey]) {
        if let Err(err) = self.try_set_partition_keys(keys) {
            self.partition_key_error = Some(err);
        }
    }

    fn set_authored_leaves(&mut self, authored: &[TemporalField]) {
        self.adapter
            .set_authored_leaves(authored.iter().map(|f| f.id.clone()).collect());
    }

    fn supports_policy_update(&self) -> bool {
        self.adapter.supports_policy_update()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dogwood_language::temporal_ast::{AggExpr, NamedArg, Predicate as DwPred, Type, TypedBinder};
    use dogwood_language::{ParsedPolicySet, PolicySchema, ServiceSchema};
    use std::collections::BTreeMap;

    fn drain_dw_value(v: DwValue) {
        let mut stack = vec![v];
        while let Some(cur) = stack.pop() {
            match cur {
                DwValue::Array(mut items) => {
                    for item in items.drain(..) {
                        stack.push(item);
                    }
                }
                DwValue::Object(mut map) => {
                    while let Some((_, val)) = map.pop_first() {
                        stack.push(val);
                    }
                }
                _ => {}
            }
        }
    }

    #[test]
    fn upstream_converters_deep_32768_on_2mib_stack() {
        let handle = std::thread::Builder::new()
            .name("upstream-deep-32768".to_string())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let schema = PolicySchema::from_cedarschema_str(
                    r#"
namespace App {
  entity User;
  action Read appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { user: String, amount: Long } }
  };
}
"#,
                )
                .unwrap();
                let service = ServiceSchema::defaults();
                let parsed = ParsedPolicySet::parse_with(
                    r#"
permit(principal is App::User, action == App::Action::"Read", resource) when {
  temporal {
    App::Action::"Read"::request{ input.user: context.input.user }
  }
};
"#,
                    &service,
                    &Default::default(),
                )
                .unwrap();
                let lowered = parsed.lower(&schema).unwrap();
                let base_leaf = lowered.temporal_fields().next().unwrap().clone();
                let span = base_leaf.condition.span.clone();

                // 1. Deep Value (Array + Object alternating, depth 32,768)
                let mut dv = DwValue::Int(77);
                for i in 0..32_768usize {
                    if i % 2 == 0 {
                        dv = DwValue::Array(vec![DwValue::Bool(true), dv]);
                    } else {
                        let mut m = BTreeMap::new();
                        m.insert("k".to_string(), dv);
                        m.insert("n".to_string(), DwValue::Decimal("1.50".to_string()));
                        dv = DwValue::Object(m);
                    }
                }
                let conv_v = convert_value(&dv);
                assert!(matches!(conv_v, DogwoodValue::Obj(_)));
                drop(conv_v);
                drain_dw_value(dv);

                // 2. Deep Term (32,768 nested Arith wrapping Agg(Count) wrapping 32,768 Condition)
                let mut inner_cond = base_leaf.condition.condition.clone();
                for _ in 0..32_768usize {
                    inner_cond = Condition {
                        span: span.clone(),
                        kind: ConditionKind::Not {
                            inner: Box::new(inner_cond),
                        },
                    };
                }
                let agg_term = DwTerm::Agg(Box::new(AggExpr {
                    span: span.clone(),
                    kind: AggExprKind::Count {
                        for_vars: vec![TypedBinder {
                            slot: BinderSlot::Name("x".to_string()),
                            ty: Type::Named(vec!["String".to_string()]),
                        }],
                        body: Box::new(inner_cond),
                    },
                }));
                let mut deep_term = agg_term;
                for i in 0..32_768usize {
                    deep_term = DwTerm::Arith {
                        op: ArithOp::Add,
                        left: Box::new(DwTerm::Integer(i as i64)),
                        right: Box::new(deep_term),
                    };
                }

                let pred_cond = Condition {
                    span: span.clone(),
                    kind: ConditionKind::Predicate(DwPred {
                        span: span.clone(),
                        namespace: vec!["App".to_string(), "Action".to_string()],
                        action: "Read".to_string(),
                        kind: "request".to_string(),
                        args: vec![NamedArg {
                            name: "input.user".to_string(),
                            value: DwTerm::ScopeField(vec!["principal".to_string()]),
                        }],
                    }),
                };
                let mut outer_cond = Condition {
                    span: span.clone(),
                    kind: ConditionKind::Comparison {
                        op: DwCmpOp::Ge,
                        left: deep_term,
                        right: DwTerm::Integer(0),
                    },
                };
                outer_cond = Condition {
                    span: span.clone(),
                    kind: ConditionKind::And {
                        left: Box::new(outer_cond),
                        right: Box::new(pred_cond),
                    },
                };
                for _ in 0..32_768usize {
                    outer_cond = Condition {
                        span: span.clone(),
                        kind: ConditionKind::Not {
                            inner: Box::new(outer_cond),
                        },
                    };
                }

                let mut ctx_paths = BTreeSet::new();
                let mut scope_paths = BTreeSet::new();
                let conv_cond = convert_condition(&outer_cond, &mut ctx_paths, &mut scope_paths)
                    .expect("iterative condition/term conversion must succeed");
                assert!(ctx_paths.contains(&vec!["input".to_string(), "user".to_string()]));
                assert!(scope_paths.contains(&vec!["principal".to_string()]));
                assert!(matches!(conv_cond, DogwoodFormula::Not(_)));

                // Verify convert_term wrapper separately on a 32,768-deep Arith term
                let mut t_only = DwTerm::Integer(1);
                for _ in 0..32_768usize {
                    t_only = DwTerm::Arith {
                        op: ArithOp::Sub,
                        left: Box::new(t_only),
                        right: Box::new(DwTerm::Integer(0)),
                    };
                }
                let mut ctx2 = BTreeSet::new();
                let mut scope2 = BTreeSet::new();
                let conv_t = convert_term(&t_only, &mut ctx2, &mut scope2).unwrap();
                assert!(matches!(conv_t, Term::Arith { .. }));
            })
            .expect("spawn thread");
        handle.join().expect("thread finished without stack overflow");
    }

    #[test]
    fn resolve_scope_attr_ref_matches_upstream_and_avoids_clone_on_32768() {
        let mut obj = DwValue::Int(42);
        for _ in 0..32_768usize {
            let mut m = BTreeMap::new();
            m.insert("n".to_string(), obj);
            obj = DwValue::Object(m);
        }
        let mut arr = DwValue::Int(1);
        for _ in 0..32_768usize {
            arr = DwValue::Array(vec![arr]);
        }

        let ev = DwEvent::builder("App::Action::Read", "request")
            .timestamp(1)
            .principal("App::User::\"alice\"")
            .resource("App::User::\"doc\"")
            .entity("App::User::\"alice\"", [("payload", arr)])
            .entity(
                "App::User::\"doc\"",
                [
                    ("payload", obj),
                    (
                        "nested",
                        DwValue::Object(BTreeMap::from([(
                            "leaf".to_string(),
                            DwValue::String("ok".to_string()),
                        )])),
                    ),
                ],
            )
            .request_context("input", "user", DwValue::String("alice".to_string()))
            .build();

        std::thread::scope(|s| {
            let ev_ref = &ev;
            std::thread::Builder::new()
                .name("resolve-scope-attr-2mib".to_string())
                .stack_size(2 * 1024 * 1024)
                .spawn_scoped(s, move || {
                    let p = resolve_scope_attr_ref(ev_ref, "principal", &["payload".to_string()])
                        .expect("principal.payload present");
                    assert!(matches!(p, DwValue::Array(_)));
                    let conv_p = convert_value(p);
                    assert!(matches!(conv_p, DogwoodValue::Array(_)));

                    let r = resolve_scope_attr_ref(ev_ref, "resource", &["payload".to_string()])
                        .expect("resource.payload present");
                    assert!(matches!(r, DwValue::Object(_)));
                    let conv_r = convert_value(r);
                    assert!(matches!(conv_r, DogwoodValue::Obj(_)));

                    assert_eq!(
                        resolve_scope_attr_ref(
                            ev_ref,
                            "resource",
                            &["nested".to_string(), "leaf".to_string()],
                        ),
                        Some(&DwValue::String("ok".to_string()))
                    );
                    assert_eq!(
                        ev_ref
                            .scope_attr("resource", &["nested".to_string(), "leaf".to_string()])
                            .as_ref(),
                        resolve_scope_attr_ref(
                            ev_ref,
                            "resource",
                            &["nested".to_string(), "leaf".to_string()],
                        )
                    );

                    // `"action"` and `"context"` (plus unknown roots / empty attrs / missing paths) match upstream `None`
                    assert_eq!(
                        resolve_scope_attr_ref(ev_ref, "action", &["id".to_string()]),
                        ev_ref.scope_attr("action", &["id".to_string()]).as_ref()
                    );
                    assert_eq!(
                        resolve_scope_attr_ref(
                            ev_ref,
                            "context",
                            &["input".to_string(), "user".to_string()],
                        ),
                        ev_ref
                            .scope_attr("context", &["input".to_string(), "user".to_string()])
                            .as_ref()
                    );
                    assert_eq!(resolve_scope_attr_ref(ev_ref, "principal", &[]), None);
                    assert_eq!(
                        resolve_scope_attr_ref(
                            ev_ref,
                            "resource",
                            &[
                                "nested".to_string(),
                                "leaf".to_string(),
                                "deep".to_string()
                            ],
                        ),
                        None
                    );
                })
                .expect("spawn 2 MiB scoped thread")
                .join()
                .expect("scoped 2 MiB thread finished without stack overflow");
        });
        // `dogwood_language::Event` holds private entity maps whose upstream `Value` derives
        // default recursive `Drop`; drop `ev` on a dedicated disposal thread after `2 MiB` tests pass.
        std::thread::Builder::new()
            .name("dispose-dw-event".to_string())
            .stack_size(32 * 1024 * 1024)
            .spawn(move || drop(ev))
            .expect("spawn disposal thread")
            .join()
            .expect("disposal thread finished");
    }
}
