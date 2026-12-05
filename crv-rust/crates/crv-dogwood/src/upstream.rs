//! Thin bridge implementing upstream `dogwood_language::TemporalEngine`
//! over [`TemporalAdapter`](crate::adapter::TemporalAdapter).
//!
//! Enabled with `--features dogwood-upstream`.

use std::collections::BTreeSet;

use dogwood_language::cedar::Schema;
use dogwood_language::temporal_ast::{
    AggExprKind, ArithOp, BinderSlot, CmpOp as DwCmpOp, Condition, ConditionKind, Term as DwTerm,
    TimeUnit as DwTimeUnit, WithinSpec, field_path,
};
use dogwood_language::{
    Error as DwError, Event as DwEvent, EventSignature, PartitionKey, Rejection as DwRejection,
    TemporalBindings, TemporalEngine, TemporalField, Value as DwValue,
};

use crate::adapter::{AdapterRejection, TemporalAdapter};
use crate::eval::{
    Agg, Arith, Cmp, DogwoodEvent, DogwoodFormula, Identity, Predicate, Term, TimeUnit, Window,
};
use crate::value::DogwoodValue;

/// Official upstream `dogwood_language::TemporalEngine` wrapper backed by `crv-dogwood`.
#[derive(Debug, Clone)]
pub struct DogwoodTemporalEngine {
    adapter: TemporalAdapter,
    needed_context_paths: Vec<Vec<String>>,
    needed_scope_paths: Vec<Vec<String>>,
}

impl DogwoodTemporalEngine {
    pub fn new(enable_partitioning: bool) -> Self {
        Self {
            adapter: TemporalAdapter::new(enable_partitioning),
            needed_context_paths: Vec::new(),
            needed_scope_paths: Vec::new(),
        }
    }

    pub fn adapter(&self) -> &TemporalAdapter {
        &self.adapter
    }
}

fn convert_value(v: &DwValue) -> DogwoodValue {
    match v {
        DwValue::Null => DogwoodValue::Null,
        DwValue::Bool(b) => DogwoodValue::Bool(*b),
        DwValue::Int(i) => DogwoodValue::Int(*i),
        DwValue::Decimal(s) => DogwoodValue::decimal_from_raw(s.clone()),
        DwValue::String(s) => DogwoodValue::Str(s.clone()),
        DwValue::Entity { ty, id } => DogwoodValue::Entity {
            ty: ty.clone(),
            id: id.clone(),
        },
        DwValue::Array(items) => DogwoodValue::Array(items.iter().map(convert_value).collect()),
        DwValue::Object(map) => DogwoodValue::Obj(
            map.iter()
                .map(|(k, val)| (k.clone(), convert_value(val)))
                .collect(),
        ),
    }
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

fn convert_term(
    t: &DwTerm,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) -> Result<Term, String> {
    match t {
        DwTerm::Entity { ty, id } => Ok(Term::Lit(DogwoodValue::Entity {
            ty: ty.clone(),
            id: id.clone(),
        })),
        DwTerm::Integer(i) => Ok(Term::Lit(DogwoodValue::Int(*i))),
        DwTerm::Decimal(raw) => Ok(Term::Lit(DogwoodValue::decimal_from_raw(raw.clone()))),
        DwTerm::String(s) => Ok(Term::Lit(DogwoodValue::Str(s.clone()))),
        DwTerm::Bool(b) => Ok(Term::Lit(DogwoodValue::Bool(*b))),
        DwTerm::ContextField(path) => {
            ctx_paths.insert(path.clone());
            Ok(Term::ContextField(path.clone()))
        }
        DwTerm::ScopeField(path) => {
            scope_paths.insert(path.clone());
            Ok(Term::ScopeField(path.clone()))
        }
        DwTerm::Var(name) => Ok(Term::Var(name.clone())),
        DwTerm::Wildcard => Ok(Term::Wildcard),
        DwTerm::Array(items) => {
            let mut converted = Vec::with_capacity(items.len());
            for item in items {
                converted.push(convert_term(item, ctx_paths, scope_paths)?);
            }
            Ok(Term::Array(converted))
        }
        DwTerm::Arith { op, left, right } => Ok(Term::Arith {
            op: convert_arith(*op),
            left: Box::new(convert_term(left, ctx_paths, scope_paths)?),
            right: Box::new(convert_term(right, ctx_paths, scope_paths)?),
        }),
        DwTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { for_vars, body } => {
                let vars = for_vars
                    .iter()
                    .map(|b| convert_binder(&b.slot))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Term::Agg {
                    kind: Agg::Count,
                    for_vars: vars,
                    body: Box::new(convert_condition(body, ctx_paths, scope_paths)?),
                })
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
                Ok(Term::Agg {
                    kind: Agg::Sum(col),
                    for_vars: vars,
                    body: Box::new(convert_condition(body, ctx_paths, scope_paths)?),
                })
            }
            AggExprKind::Call(c) => Err(format!("unexpanded macro aggregate call {}", c.name)),
        },
        DwTerm::ParamRef(p) => Err(format!("unexpanded macro param ?{p}")),
        DwTerm::BinderRef(b) => Err(format!("unexpanded macro binder ${b}")),
    }
}

fn convert_condition(
    c: &Condition,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) -> Result<DogwoodFormula, String> {
    match &c.kind {
        ConditionKind::And { left, right } => Ok(DogwoodFormula::And(
            Box::new(convert_condition(left, ctx_paths, scope_paths)?),
            Box::new(convert_condition(right, ctx_paths, scope_paths)?),
        )),
        ConditionKind::Or { left, right } => Ok(DogwoodFormula::Or(
            Box::new(convert_condition(left, ctx_paths, scope_paths)?),
            Box::new(convert_condition(right, ctx_paths, scope_paths)?),
        )),
        ConditionKind::Not { inner } => Ok(DogwoodFormula::Not(Box::new(convert_condition(
            inner,
            ctx_paths,
            scope_paths,
        )?))),
        ConditionKind::Formerly { within, body } => Ok(DogwoodFormula::Formerly(
            convert_window(within)?,
            Box::new(convert_condition(body, ctx_paths, scope_paths)?),
        )),
        ConditionKind::Previous { within, body } => Ok(DogwoodFormula::Previous(
            convert_window(within)?,
            Box::new(convert_condition(body, ctx_paths, scope_paths)?),
        )),
        ConditionKind::Since {
            left,
            within,
            right,
        } => Ok(DogwoodFormula::Since(
            convert_window(within)?,
            Box::new(convert_condition(left, ctx_paths, scope_paths)?),
            Box::new(convert_condition(right, ctx_paths, scope_paths)?),
        )),
        ConditionKind::Predicate(p) => {
            let mut args = Vec::with_capacity(p.args.len());
            for arg in &p.args {
                args.push((
                    arg.name.clone(),
                    convert_term(&arg.value, ctx_paths, scope_paths)?,
                ));
            }
            Ok(DogwoodFormula::Predicate(Predicate {
                identity: Identity {
                    namespace: p.namespace.clone(),
                    action: p.action.clone(),
                    kind: p.kind.clone(),
                },
                args,
            }))
        }
        ConditionKind::Comparison { op, left, right } => Ok(DogwoodFormula::Comparison {
            op: convert_cmp(*op),
            left: convert_term(left, ctx_paths, scope_paths)?,
            right: convert_term(right, ctx_paths, scope_paths)?,
        }),
        ConditionKind::Exists { var, body } => Ok(DogwoodFormula::Exists(
            convert_binder(&var.slot)?,
            Box::new(convert_condition(body, ctx_paths, scope_paths)?),
        )),
        ConditionKind::Tp { var } => Ok(DogwoodFormula::Tp(convert_binder(var)?)),
        ConditionKind::Call(call) => Err(format!("unexpanded macro call {}", call.name)),
        ConditionKind::SigilRef { name, .. } => Err(format!("unexpanded sigil ref {name}")),
        ConditionKind::Refine { .. } => Err("unexpanded refine node".to_string()),
    }
}

impl TemporalEngine for DogwoodTemporalEngine {
    fn prepare(
        &mut self,
        leaves: &[TemporalField],
        _schema: &Schema,
        _events: &[EventSignature],
    ) -> Result<(), DwError> {
        let mut ctx_paths = BTreeSet::new();
        let mut scope_paths = BTreeSet::new();
        let mut converted_leaves = Vec::with_capacity(leaves.len());
        for leaf in leaves {
            let f = convert_condition(&leaf.condition.condition, &mut ctx_paths, &mut scope_paths)
                .map_err(|message| DwError::Leaf {
                    id: leaf.id.clone(),
                    message,
                })?;
            converted_leaves.push((leaf.id.clone(), f));
        }
        self.needed_context_paths = ctx_paths.into_iter().collect();
        self.needed_scope_paths = scope_paths.into_iter().collect();
        self.adapter
            .prepare(converted_leaves)
            .map_err(|message| DwError::Leaf {
                id: "__crv_dogwood_prepare".to_string(),
                message,
            })
    }

    fn observe(&mut self, event: &DwEvent) {
        let _ = self.try_observe(event);
    }

    fn try_observe(&mut self, event: &DwEvent) -> Result<(), DwRejection> {
        let fields = event
            .logged_leaves()
            .into_iter()
            .map(|(path, val)| (field_path::join(&path), convert_value(val)))
            .collect();
        let mut context_values = Vec::new();
        for path in &self.needed_context_paths {
            if let Some(v) = event.request_context_path(path) {
                context_values.push((path.clone(), convert_value(v)));
            }
        }
        let mut scope_values = Vec::new();
        for path in &self.needed_scope_paths {
            if let Some((root, attrs)) = path.split_first() {
                if let Some(v) = event.scope_attr(root, attrs) {
                    scope_values.push((path.clone(), convert_value(&v)));
                }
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
        self.adapter.evaluate()
    }

    fn supports_partitioning(&self) -> bool {
        self.adapter.supports_partitioning()
    }

    fn set_partition_keys(&mut self, keys: &[PartitionKey]) {
        self.adapter
            .set_partition_keys(keys.iter().map(|k| k.field_path.clone()).collect());
    }

    fn set_authored_leaves(&mut self, authored: &[TemporalField]) {
        self.adapter
            .set_authored_leaves(authored.iter().map(|f| f.id.clone()).collect());
    }

    fn supports_policy_update(&self) -> bool {
        self.adapter.supports_policy_update()
    }
}
