//! Serde JSON/JSONL schemas for policies, intervals, traces, and Dogwood inputs.

use std::collections::BTreeMap;

use crv_core::formula::{ArithAtom, CoreFormula, Poly, VarId};
use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_core::rqc::CmpOp;
use crv_core::trace::{IndexedTrace, Snapshot};
use crv_dogwood::{
    Agg, Arith, Cmp, DogwoodEvent, DogwoodFormula, DogwoodValue, Identity, Predicate, Term,
    TimeUnit, Window,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(untagged)]
pub enum RationalSpec {
    Int(i64),
    Text(String),
    Pair { num: i64, den: i64 },
}

pub fn parse_rational_text(raw: &str) -> Result<ExactRat, String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("empty rational literal".to_string());
    }
    if let Some((num_s, den_s)) = s.split_once('/') {
        let num = BigInt::parse_bytes(num_s.trim().as_bytes(), 10)
            .ok_or_else(|| format!("invalid rational numerator `{num_s}`"))?;
        let den = BigInt::parse_bytes(den_s.trim().as_bytes(), 10)
            .ok_or_else(|| format!("invalid rational denominator `{den_s}`"))?;
        if den == BigInt::from(0) {
            return Err("rational denominator cannot be zero".to_string());
        }
        return Ok(ExactRat::from_big_rational(BigRational::new(num, den)));
    }
    if let Some((whole_s, frac_s)) = s.split_once('.') {
        if frac_s.is_empty() || !frac_s.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid decimal literal `{s}`"));
        }
        let neg = whole_s.starts_with('-');
        let whole_digits = whole_s.strip_prefix('-').or_else(|| whole_s.strip_prefix('+')).unwrap_or(whole_s);
        if whole_digits.is_empty() || !whole_digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid decimal literal `{s}`"));
        }
        let combined = format!("{whole_digits}{frac_s}");
        let mut numer = BigInt::parse_bytes(combined.as_bytes(), 10)
            .ok_or_else(|| format!("invalid decimal digits in `{s}`"))?;
        if neg {
            numer = -numer;
        }
        let scale = BigInt::from(10u32).pow(frac_s.len() as u32);
        return Ok(ExactRat::from_big_rational(BigRational::new(numer, scale)));
    }
    let int_val = BigInt::parse_bytes(s.as_bytes(), 10)
        .ok_or_else(|| format!("invalid integer/rational literal `{s}`"))?;
    Ok(ExactRat::from_big_rational(BigRational::from_integer(int_val)))
}

impl RationalSpec {
    pub fn to_exact_rat(&self) -> Result<ExactRat, String> {
        match self {
            RationalSpec::Int(n) => Ok(ExactRat::from_i64(*n)),
            RationalSpec::Text(s) => parse_rational_text(s),
            RationalSpec::Pair { num, den } => {
                if *den == 0 {
                    Err("rational denominator cannot be zero".to_string())
                } else {
                    Ok(ExactRat::new(*num as i128, *den as i128))
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CmpOpSpec {
    #[serde(alias = "==")]
    Eq,
    #[serde(alias = "!=")]
    Ne,
    #[serde(alias = "<")]
    Lt,
    #[serde(alias = "<=")]
    Le,
    #[serde(alias = ">")]
    Gt,
    #[serde(alias = ">=")]
    Ge,
}

impl From<CmpOpSpec> for CmpOp {
    fn from(value: CmpOpSpec) -> Self {
        match value {
            CmpOpSpec::Eq => CmpOp::Eq,
            CmpOpSpec::Ne => CmpOp::Ne,
            CmpOpSpec::Lt => CmpOp::Lt,
            CmpOpSpec::Le => CmpOp::Le,
            CmpOpSpec::Gt => CmpOp::Gt,
            CmpOpSpec::Ge => CmpOp::Ge,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IntervalSpec {
    pub left: RationalSpec,
    #[serde(default)]
    pub right: Option<RationalSpec>,
    #[serde(default)]
    pub left_open: bool,
    #[serde(default)]
    pub right_open: bool,
}

impl IntervalSpec {
    pub fn to_interval(&self) -> Result<Interval, String> {
        let left = self.left.to_exact_rat()?;
        let right = match &self.right {
            Some(r) => RightBound::Finite(r.to_exact_rat()?),
            None => RightBound::Infinite,
        };
        let iv = Interval {
            left,
            right,
            left_open: self.left_open,
            right_open: self.right_open,
        };
        if !iv.is_well_formed() {
            return Err("malformed metric interval (negative start or empty bounds)".to_string());
        }
        Ok(iv)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PolySpec {
    Const { value: RationalSpec },
    Var { id: VarId },
    Add { lhs: Box<PolySpec>, rhs: Box<PolySpec> },
    Sub { lhs: Box<PolySpec>, rhs: Box<PolySpec> },
    Mul { lhs: Box<PolySpec>, rhs: Box<PolySpec> },
}

impl PolySpec {
    pub fn to_poly(&self) -> Result<Poly, String> {
        match self {
            PolySpec::Const { value } => Ok(Poly::Const(value.to_exact_rat()?)),
            PolySpec::Var { id } => Ok(Poly::Var(*id)),
            PolySpec::Add { lhs, rhs } => Ok(Poly::Add(
                Box::new(lhs.to_poly()?),
                Box::new(rhs.to_poly()?),
            )),
            PolySpec::Sub { lhs, rhs } => Ok(Poly::Sub(
                Box::new(lhs.to_poly()?),
                Box::new(rhs.to_poly()?),
            )),
            PolySpec::Mul { lhs, rhs } => Ok(Poly::Mul(
                Box::new(lhs.to_poly()?),
                Box::new(rhs.to_poly()?),
            )),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CoreFormulaSpec {
    Atom {
        op: CmpOpSpec,
        lhs: PolySpec,
        rhs: PolySpec,
    },
    Rel {
        rel: String,
        #[serde(default)]
        args: Vec<VarId>,
    },
    Tp {
        var: VarId,
    },
    Neg {
        inner: Box<CoreFormulaSpec>,
    },
    Conj {
        lhs: Box<CoreFormulaSpec>,
        rhs: Box<CoreFormulaSpec>,
    },
    Disj {
        lhs: Box<CoreFormulaSpec>,
        rhs: Box<CoreFormulaSpec>,
    },
    Prev {
        interval: IntervalSpec,
        inner: Box<CoreFormulaSpec>,
    },
    Once {
        interval: IntervalSpec,
        inner: Box<CoreFormulaSpec>,
    },
    Since {
        interval: IntervalSpec,
        lhs: Box<CoreFormulaSpec>,
        rhs: Box<CoreFormulaSpec>,
    },
    Next {
        interval: IntervalSpec,
        inner: Box<CoreFormulaSpec>,
    },
    Eventually {
        interval: IntervalSpec,
        inner: Box<CoreFormulaSpec>,
    },
    Until {
        interval: IntervalSpec,
        lhs: Box<CoreFormulaSpec>,
        rhs: Box<CoreFormulaSpec>,
    },
    ExAdom {
        inner: Box<CoreFormulaSpec>,
    },
    ExR {
        inner: Box<CoreFormulaSpec>,
    },
}

fn parse_interval_raw(spec: &IntervalSpec) -> Result<Interval, String> {
    let left = spec.left.to_exact_rat()?;
    let right = match &spec.right {
        Some(r) => RightBound::Finite(r.to_exact_rat()?),
        None => RightBound::Infinite,
    };
    // Preserve potentially malformed intervals so compile_lra can emit CompileError::MalformedInterval.
    Ok(Interval {
        left,
        right,
        left_open: spec.left_open,
        right_open: spec.right_open,
    })
}

impl CoreFormulaSpec {
    pub fn to_core_formula(&self) -> Result<CoreFormula, String> {
        match self {
            CoreFormulaSpec::Atom { op, lhs, rhs } => Ok(CoreFormula::Atom(ArithAtom::new(
                (*op).into(),
                lhs.to_poly()?,
                rhs.to_poly()?,
            ))),
            CoreFormulaSpec::Rel { rel, args } => Ok(CoreFormula::Rel {
                rel: rel.clone(),
                args: args.clone(),
            }),
            CoreFormulaSpec::Tp { var } => Ok(CoreFormula::Tp(*var)),
            CoreFormulaSpec::Neg { inner } => Ok(CoreFormula::Neg(Box::new(inner.to_core_formula()?))),
            CoreFormulaSpec::Conj { lhs, rhs } => Ok(CoreFormula::Conj(
                Box::new(lhs.to_core_formula()?),
                Box::new(rhs.to_core_formula()?),
            )),
            CoreFormulaSpec::Disj { lhs, rhs } => Ok(CoreFormula::Disj(
                Box::new(lhs.to_core_formula()?),
                Box::new(rhs.to_core_formula()?),
            )),
            CoreFormulaSpec::Prev { interval, inner } => Ok(CoreFormula::Prev(
                parse_interval_raw(interval)?,
                Box::new(inner.to_core_formula()?),
            )),
            CoreFormulaSpec::Once { interval, inner } => Ok(CoreFormula::Once(
                parse_interval_raw(interval)?,
                Box::new(inner.to_core_formula()?),
            )),
            CoreFormulaSpec::Since { interval, lhs, rhs } => Ok(CoreFormula::Since(
                parse_interval_raw(interval)?,
                Box::new(lhs.to_core_formula()?),
                Box::new(rhs.to_core_formula()?),
            )),
            CoreFormulaSpec::Next { interval, inner } => Ok(CoreFormula::Next(
                parse_interval_raw(interval)?,
                Box::new(inner.to_core_formula()?),
            )),
            CoreFormulaSpec::Eventually { interval, inner } => Ok(CoreFormula::Eventually(
                parse_interval_raw(interval)?,
                Box::new(inner.to_core_formula()?),
            )),
            CoreFormulaSpec::Until { interval, lhs, rhs } => Ok(CoreFormula::Until(
                parse_interval_raw(interval)?,
                Box::new(lhs.to_core_formula()?),
                Box::new(rhs.to_core_formula()?),
            )),
            CoreFormulaSpec::ExAdom { inner } => {
                Ok(CoreFormula::ExAdom(Box::new(inner.to_core_formula()?)))
            }
            CoreFormulaSpec::ExR { inner } => {
                Ok(CoreFormula::ExR(Box::new(inner.to_core_formula()?)))
            }
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceEventSpec {
    pub ts: RationalSpec,
    #[serde(default)]
    pub relations: BTreeMap<String, Vec<Vec<RationalSpec>>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceSpec {
    #[serde(default)]
    pub base_idx: usize,
    pub events: Vec<TraceEventSpec>,
}

pub fn parse_core_trace_str(raw: &str) -> Result<IndexedTrace, String> {
    if raw.trim().is_empty() {
        return Err("empty trace input".to_string());
    }
    let trace_spec = match serde_json::from_str::<serde_json::Value>(raw) {
        Ok(serde_json::Value::Array(_)) => {
            let events: Vec<TraceEventSpec> = serde_json::from_str(raw)
                .map_err(|e| format!("invalid core trace JSON array: {e}"))?;
            TraceSpec {
                base_idx: 0,
                events,
            }
        }
        Ok(serde_json::Value::Object(map)) => {
            if map.contains_key("events") || map.contains_key("base_idx") {
                serde_json::from_str::<TraceSpec>(raw)
                    .map_err(|e| format!("invalid core trace container JSON: {e}"))?
            } else {
                let single: TraceEventSpec = serde_json::from_str(raw)
                    .map_err(|e| format!("invalid single core trace event JSON: {e}"))?;
                TraceSpec {
                    base_idx: 0,
                    events: vec![single],
                }
            }
        }
        Ok(_) => {
            return Err("expected core trace JSON container, array, or JSONL events".to_string());
        }
        Err(single_err) => {
            if !raw.contains('\n') {
                return Err(format!("invalid core trace JSON: {single_err}"));
            }
            let mut events = Vec::new();
            for (line_no, line) in raw.lines().enumerate() {
                let line_t = line.trim();
                if line_t.is_empty() {
                    continue;
                }
                let val: serde_json::Value = serde_json::from_str(line_t)
                    .map_err(|e| format!("failed to parse core JSONL event on line {}: {e}", line_no + 1))?;
                if let serde_json::Value::Object(ref m) = val {
                    if m.contains_key("events") || m.contains_key("base_idx") {
                        return Err(format!(
                            "unexpected trace container object in JSONL on line {}",
                            line_no + 1
                        ));
                    }
                }
                let ev: TraceEventSpec = serde_json::from_value(val)
                    .map_err(|e| format!("invalid core JSONL event on line {}: {e}", line_no + 1))?;
                events.push(ev);
            }
            TraceSpec {
                base_idx: 0,
                events,
            }
        }
    };

    let mut ts = Vec::with_capacity(trace_spec.events.len());
    let mut snapshots = Vec::with_capacity(trace_spec.events.len());
    for ev in trace_spec.events {
        ts.push(ev.ts.to_exact_rat()?);
        let mut snap = Snapshot::new();
        for (rel, tuples) in ev.relations {
            let mut conv_tuples = Vec::with_capacity(tuples.len());
            for tuple in tuples {
                let mut conv_vals = Vec::with_capacity(tuple.len());
                for v in tuple {
                    conv_vals.push(v.to_exact_rat()?);
                }
                conv_tuples.push(conv_vals);
            }
            snap.insert(rel, conv_tuples);
        }
        snapshots.push(snap);
    }
    IndexedTrace::from_parts(ts, snapshots, trace_spec.base_idx).map_err(|e| e.to_string())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TemporalEventSpec {
    pub ts: RationalSpec,
    pub theta: bool,
    pub eta: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TemporalTraceSpec {
    pub events: Vec<TemporalEventSpec>,
}

pub fn parse_temporal_trace_str(raw: &str) -> Result<(Vec<ExactRat>, Vec<bool>, Vec<bool>), String> {
    if raw.trim().is_empty() {
        return Err("empty temporal trace input".to_string());
    }
    let events = match serde_json::from_str::<serde_json::Value>(raw) {
        Ok(serde_json::Value::Array(_)) => serde_json::from_str::<Vec<TemporalEventSpec>>(raw)
            .map_err(|e| format!("invalid temporal trace JSON array: {e}"))?,
        Ok(serde_json::Value::Object(map)) => {
            if map.contains_key("events") {
                serde_json::from_str::<TemporalTraceSpec>(raw)
                    .map_err(|e| format!("invalid temporal trace container JSON: {e}"))?
                    .events
            } else {
                let single: TemporalEventSpec = serde_json::from_str(raw)
                    .map_err(|e| format!("invalid single temporal event JSON: {e}"))?;
                vec![single]
            }
        }
        Ok(_) => {
            return Err(
                "expected temporal trace JSON container, array, or JSONL events".to_string(),
            );
        }
        Err(single_err) => {
            if !raw.contains('\n') {
                return Err(format!("invalid temporal trace JSON: {single_err}"));
            }
            let mut out = Vec::new();
            for (idx, line) in raw.lines().enumerate() {
                let t = line.trim();
                if t.is_empty() {
                    continue;
                }
                let val: serde_json::Value = serde_json::from_str(t)
                    .map_err(|e| format!("failed to parse temporal JSONL line {}: {e}", idx + 1))?;
                if let serde_json::Value::Object(ref m) = val {
                    if m.contains_key("events") {
                        return Err(format!(
                            "unexpected temporal container object in JSONL on line {}",
                            idx + 1
                        ));
                    }
                }
                let ev: TemporalEventSpec = serde_json::from_value(val)
                    .map_err(|e| format!("invalid temporal JSONL event on line {}: {e}", idx + 1))?;
                out.push(ev);
            }
            out
        }
    };
    if events.is_empty() {
        return Err("temporal trace must contain at least one event".to_string());
    }
    let mut ts = Vec::with_capacity(events.len());
    let mut theta = Vec::with_capacity(events.len());
    let mut eta = Vec::with_capacity(events.len());
    for (i, ev) in events.into_iter().enumerate() {
        let r = ev.ts.to_exact_rat()?;
        if let Some(prev) = ts.last() {
            if r < *prev {
                return Err(format!("non-monotone timestamp at index {i}"));
            }
        }
        ts.push(r);
        theta.push(ev.theta);
        eta.push(ev.eta);
    }
    Ok((ts, theta, eta))
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TimeUnitSpec {
    Seconds,
    Minutes,
    Hours,
    Days,
}

impl From<TimeUnitSpec> for TimeUnit {
    fn from(u: TimeUnitSpec) -> Self {
        match u {
            TimeUnitSpec::Seconds => TimeUnit::Seconds,
            TimeUnitSpec::Minutes => TimeUnit::Minutes,
            TimeUnitSpec::Hours => TimeUnit::Hours,
            TimeUnitSpec::Days => TimeUnit::Days,
        }
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct WindowSpec {
    pub amount: i64,
    #[serde(default = "default_seconds")]
    pub unit: TimeUnitSpec,
}

fn default_seconds() -> TimeUnitSpec {
    TimeUnitSpec::Seconds
}

impl From<WindowSpec> for Window {
    fn from(w: WindowSpec) -> Self {
        Window {
            amount: w.amount,
            unit: w.unit.into(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IdentitySpec {
    #[serde(default)]
    pub namespace: Vec<String>,
    pub action: String,
    pub kind: String,
}

impl From<IdentitySpec> for Identity {
    fn from(i: IdentitySpec) -> Self {
        Identity {
            namespace: i.namespace,
            action: i.action,
            kind: i.kind,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum DogwoodValueSpec {
    Null,
    Bool { value: bool },
    Int { value: i64 },
    Decimal { raw: String },
    Str { value: String },
    Entity { ty: String, id: String },
    Array { items: Vec<DogwoodValueSpec> },
    Obj { fields: Vec<(String, DogwoodValueSpec)> },
}

impl DogwoodValueSpec {
    pub fn to_dogwood_value(&self) -> DogwoodValue {
        match self {
            DogwoodValueSpec::Null => DogwoodValue::Null,
            DogwoodValueSpec::Bool { value } => DogwoodValue::Bool(*value),
            DogwoodValueSpec::Int { value } => DogwoodValue::Int(*value),
            DogwoodValueSpec::Decimal { raw } => DogwoodValue::decimal_from_raw(raw.clone()),
            DogwoodValueSpec::Str { value } => DogwoodValue::Str(value.clone()),
            DogwoodValueSpec::Entity { ty, id } => DogwoodValue::Entity {
                ty: ty.clone(),
                id: id.clone(),
            },
            DogwoodValueSpec::Array { items } => {
                DogwoodValue::Array(items.iter().map(Self::to_dogwood_value).collect())
            }
            DogwoodValueSpec::Obj { fields } => DogwoodValue::Obj(
                fields
                    .iter()
                    .map(|(k, v)| (k.clone(), v.to_dogwood_value()))
                    .collect(),
            ),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DogwoodTermSpec {
    Var { name: String },
    Lit { value: DogwoodValueSpec },
    Wildcard,
    Array { items: Vec<DogwoodTermSpec> },
    ContextField { path: Vec<String> },
    ScopeField { path: Vec<String> },
    Arith {
        op: DogwoodArithSpec,
        lhs: Box<DogwoodTermSpec>,
        rhs: Box<DogwoodTermSpec>,
    },
    Agg {
        agg: DogwoodAggSpec,
        #[serde(default)]
        for_vars: Vec<String>,
        body: Box<DogwoodFormulaSpec>,
    },
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DogwoodArithSpec {
    Add,
    Sub,
    Mul,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DogwoodAggSpec {
    Sum { column: String },
    Count,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DogwoodFormulaSpec {
    Predicate {
        identity: IdentitySpec,
        #[serde(default)]
        args: Vec<(String, DogwoodTermSpec)>,
    },
    Tp {
        name: String,
    },
    And {
        lhs: Box<DogwoodFormulaSpec>,
        rhs: Box<DogwoodFormulaSpec>,
    },
    Or {
        lhs: Box<DogwoodFormulaSpec>,
        rhs: Box<DogwoodFormulaSpec>,
    },
    Not {
        inner: Box<DogwoodFormulaSpec>,
    },
    Formerly {
        window: WindowSpec,
        inner: Box<DogwoodFormulaSpec>,
    },
    Previous {
        window: WindowSpec,
        inner: Box<DogwoodFormulaSpec>,
    },
    Since {
        window: WindowSpec,
        lhs: Box<DogwoodFormulaSpec>,
        rhs: Box<DogwoodFormulaSpec>,
    },
    Exists {
        var: String,
        inner: Box<DogwoodFormulaSpec>,
    },
    Comparison {
        op: CmpOpSpec,
        lhs: DogwoodTermSpec,
        rhs: DogwoodTermSpec,
    },
}

impl DogwoodTermSpec {
    pub fn to_term(&self) -> Term {
        match self {
            DogwoodTermSpec::Var { name } => Term::Var(name.clone()),
            DogwoodTermSpec::Lit { value } => Term::Lit(value.to_dogwood_value()),
            DogwoodTermSpec::Wildcard => Term::Wildcard,
            DogwoodTermSpec::Array { items } => {
                Term::Array(items.iter().map(Self::to_term).collect())
            }
            DogwoodTermSpec::ContextField { path } => Term::ContextField(path.clone()),
            DogwoodTermSpec::ScopeField { path } => Term::ScopeField(path.clone()),
            DogwoodTermSpec::Arith { op, lhs, rhs } => Term::Arith {
                op: match op {
                    DogwoodArithSpec::Add => Arith::Add,
                    DogwoodArithSpec::Sub => Arith::Sub,
                    DogwoodArithSpec::Mul => Arith::Mul,
                },
                left: Box::new(lhs.to_term()),
                right: Box::new(rhs.to_term()),
            },
            DogwoodTermSpec::Agg {
                agg,
                for_vars,
                body,
            } => Term::Agg {
                kind: match agg {
                    DogwoodAggSpec::Sum { column } => Agg::Sum(column.clone()),
                    DogwoodAggSpec::Count => Agg::Count,
                },
                for_vars: for_vars.clone(),
                body: Box::new(body.to_formula()),
            },
        }
    }
}

impl DogwoodFormulaSpec {
    pub fn to_formula(&self) -> DogwoodFormula {
        match self {
            DogwoodFormulaSpec::Predicate { identity, args } => DogwoodFormula::Predicate(Predicate {
                identity: identity.clone().into(),
                args: args
                    .iter()
                    .map(|(k, t)| (k.clone(), t.to_term()))
                    .collect(),
            }),
            DogwoodFormulaSpec::Tp { name } => DogwoodFormula::Tp(name.clone()),
            DogwoodFormulaSpec::And { lhs, rhs } => DogwoodFormula::And(
                Box::new(lhs.to_formula()),
                Box::new(rhs.to_formula()),
            ),
            DogwoodFormulaSpec::Or { lhs, rhs } => DogwoodFormula::Or(
                Box::new(lhs.to_formula()),
                Box::new(rhs.to_formula()),
            ),
            DogwoodFormulaSpec::Not { inner } => {
                DogwoodFormula::Not(Box::new(inner.to_formula()))
            }
            DogwoodFormulaSpec::Formerly { window, inner } => {
                DogwoodFormula::Formerly((*window).into(), Box::new(inner.to_formula()))
            }
            DogwoodFormulaSpec::Previous { window, inner } => {
                DogwoodFormula::Previous((*window).into(), Box::new(inner.to_formula()))
            }
            DogwoodFormulaSpec::Since { window, lhs, rhs } => DogwoodFormula::Since(
                (*window).into(),
                Box::new(lhs.to_formula()),
                Box::new(rhs.to_formula()),
            ),
            DogwoodFormulaSpec::Exists { var, inner } => {
                DogwoodFormula::Exists(var.clone(), Box::new(inner.to_formula()))
            }
            DogwoodFormulaSpec::Comparison { op, lhs, rhs } => DogwoodFormula::Comparison {
                op: match op {
                    CmpOpSpec::Eq => Cmp::Eq,
                    CmpOpSpec::Ne => Cmp::Ne,
                    CmpOpSpec::Lt => Cmp::Lt,
                    CmpOpSpec::Le => Cmp::Le,
                    CmpOpSpec::Gt => Cmp::Gt,
                    CmpOpSpec::Ge => Cmp::Ge,
                },
                left: lhs.to_term(),
                right: rhs.to_term(),
            },
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DogwoodLeafSpec {
    pub id: String,
    pub formula: DogwoodFormulaSpec,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DogwoodPolicyFileSpec {
    #[serde(default)]
    pub partition_keys: Vec<Vec<String>>,
    pub leaves: Vec<DogwoodLeafSpec>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DogwoodEventSpec {
    pub ts: i64,
    pub identity: IdentitySpec,
    #[serde(default)]
    pub fields: Vec<(String, DogwoodValueSpec)>,
    #[serde(default)]
    pub context_values: Vec<(Vec<String>, DogwoodValueSpec)>,
    #[serde(default)]
    pub scope_values: Vec<(Vec<String>, DogwoodValueSpec)>,
}

impl DogwoodEventSpec {
    pub fn to_event(&self) -> DogwoodEvent {
        DogwoodEvent {
            ts: self.ts,
            identity: self.identity.clone().into(),
            fields: self
                .fields
                .iter()
                .map(|(k, v)| (k.clone(), v.to_dogwood_value()))
                .collect(),
            context_values: self
                .context_values
                .iter()
                .map(|(p, v)| (p.clone(), v.to_dogwood_value()))
                .collect(),
            scope_values: self
                .scope_values
                .iter()
                .map(|(p, v)| (p.clone(), v.to_dogwood_value()))
                .collect(),
        }
    }
}

pub fn parse_dogwood_events_str(raw: &str) -> Result<Vec<DogwoodEvent>, String> {
    if raw.trim().is_empty() {
        return Err("empty Dogwood trace input".to_string());
    }
    let specs = match serde_json::from_str::<serde_json::Value>(raw) {
        Ok(serde_json::Value::Array(_)) => serde_json::from_str::<Vec<DogwoodEventSpec>>(raw)
            .map_err(|e| format!("invalid Dogwood trace JSON array: {e}"))?,
        Ok(serde_json::Value::Object(map)) => {
            if map.contains_key("events") {
                return Err(
                    "Dogwood traces expect an array or JSONL of events, not an `events` container"
                        .to_string(),
                );
            }
            let single: DogwoodEventSpec = serde_json::from_str(raw)
                .map_err(|e| format!("invalid single Dogwood event JSON: {e}"))?;
            vec![single]
        }
        Ok(_) => {
            return Err("expected Dogwood JSON event array or JSONL events".to_string());
        }
        Err(single_err) => {
            if !raw.contains('\n') {
                return Err(format!("invalid Dogwood trace JSON: {single_err}"));
            }
            let mut out = Vec::new();
            for (idx, line) in raw.lines().enumerate() {
                let t = line.trim();
                if t.is_empty() {
                    continue;
                }
                let val: serde_json::Value = serde_json::from_str(t)
                    .map_err(|e| format!("failed to parse Dogwood JSONL line {}: {e}", idx + 1))?;
                if let serde_json::Value::Object(ref m) = val {
                    if m.contains_key("events") {
                        return Err(format!(
                            "unexpected container object in Dogwood JSONL on line {}",
                            idx + 1
                        ));
                    }
                }
                let ev: DogwoodEventSpec = serde_json::from_value(val)
                    .map_err(|e| format!("invalid Dogwood JSONL event on line {}: {e}", idx + 1))?;
                out.push(ev);
            }
            out
        }
    };
    if specs.is_empty() {
        return Err("Dogwood trace must contain at least one event".to_string());
    }
    Ok(specs.into_iter().map(|s| s.to_event()).collect())
}
