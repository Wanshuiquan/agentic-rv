//! Dogwood typed runtime values, canonicalization (`dom_eq`), 4-digit fixed-point
//! decimals, row joins/projections, and `i128`-accumulated single-clamped `sum`.
//!
//! Extracted from `crv-lean/CrvBlock1/DogwoodBridge.lean`.

use std::collections::BTreeSet;
use vstd::prelude::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DogwoodValue {
    Null,
    Bool(bool),
    Int(i64),
    Decimal { canonical: Option<i64>, raw: String },
    Str(String),
    Entity { ty: String, id: String },
    Array(Vec<DogwoodValue>),
    Obj(Vec<(String, DogwoodValue)>),
}

pub type Row = Vec<(String, DogwoodValue)>;
pub type Env = Row;

pub fn frame_str(s: &str) -> String {
    format!("{}:{}", s.len(), s)
}

/// Parse Cedar's 4-digit fixed-point decimal syntax (`CrvBlock1/DogwoodBridge.lean:112-123`).
pub fn canonical_decimal(raw: &str) -> Option<i64> {
    let mut parts = raw.split('.');
    let whole = parts.next()?;
    let fraction = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    let (negative, digits) = if let Some(rest) = whole.strip_prefix('-') {
        (true, rest)
    } else {
        (false, whole)
    };
    if digits.is_empty()
        || fraction.is_empty()
        || fraction.len() > 4
        || !digits.bytes().all(|b| b.is_ascii_digit())
        || !fraction.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let n: i128 = digits.parse().ok()?;
    let f: i128 = fraction.parse().ok()?;
    let scaled: i128 = (if negative { -n } else { n }).checked_mul(10_000)?;
    let subunit: i128 = f.checked_mul(10i128.pow((4 - fraction.len()) as u32))?;
    let result: i128 = if negative {
        scaled.checked_sub(subunit)?
    } else {
        scaled.checked_add(subunit)?
    };
    let _ = i64::try_from(scaled).ok()?;
    i64::try_from(result).ok()
}

impl DogwoodValue {
    pub fn decimal_from_raw(raw: impl Into<String>) -> Self {
        let s = raw.into();
        let canonical = canonical_decimal(&s);
        DogwoodValue::Decimal { canonical, raw: s }
    }

    pub fn is_null(&self) -> bool {
        matches!(self, DogwoodValue::Null)
    }

    pub fn as_int(&self) -> Option<i64> {
        match self {
            DogwoodValue::Int(v) => Some(*v),
            _ => None,
        }
    }

    /// Canonical equality key matching `CRV.Dogwood.canonicalize` (`CrvBlock1/DogwoodBridge.lean:35-55`).
    pub fn canonicalize(&self) -> String {
        match self {
            DogwoodValue::Null => "N".to_string(),
            DogwoodValue::Bool(b) => if *b { "B1" } else { "B0" }.to_string(),
            DogwoodValue::Int(n) => format!("I{n}"),
            DogwoodValue::Decimal {
                canonical: Some(scaled),
                ..
            } => format!("D{scaled}"),
            DogwoodValue::Decimal {
                canonical: None,
                raw,
            } => format!("U{}", frame_str(raw)),
            DogwoodValue::Str(s) => format!("S{}", frame_str(s)),
            DogwoodValue::Entity { ty, id } => {
                format!("E{}{}", frame_str(ty), frame_str(id))
            }
            DogwoodValue::Array(items) => {
                let mut set = BTreeSet::new();
                for item in items {
                    if !item.is_null() {
                        set.insert(item.canonicalize());
                    }
                }
                let mut out = String::from("A");
                for k in set {
                    out.push_str(&frame_str(&k));
                }
                out
            }
            DogwoodValue::Obj(members) => {
                let mut seen_keys = BTreeSet::new();
                let mut field_keys = BTreeSet::new();
                for (name, val) in members.iter().rev() {
                    if seen_keys.insert(name.clone()) && !val.is_null() {
                        let mut encoded = frame_str(name);
                        encoded.push_str(&frame_str(&val.canonicalize()));
                        field_keys.insert(encoded);
                    }
                }
                let mut out = String::from("O");
                for k in field_keys {
                    out.push_str(&frame_str(&k));
                }
                out
            }
        }
    }

    pub fn dom_eq(&self, other: &Self) -> bool {
        self.canonicalize() == other.canonicalize()
    }
}

pub fn lookup<'a>(row: &'a [(String, DogwoodValue)], name: &str) -> Option<&'a DogwoodValue> {
    row.iter().find(|(k, _)| k == name).map(|(_, v)| v)
}

pub fn drop_var(row: &[(String, DogwoodValue)], name: &str) -> Row {
    row.iter()
        .filter(|(k, _)| k != name)
        .cloned()
        .collect()
}

pub fn install(row: Row, field: (String, DogwoodValue)) -> Row {
    let mut out = Vec::with_capacity(row.len() + 1);
    out.push(field);
    for (k, v) in row {
        if k != out[0].0 {
            out.push((k, v));
        }
    }
    out
}

pub fn overlay(env: &Env, row: &Row) -> Env {
    let mut acc = env.clone();
    for field in row {
        acc = install(acc, field.clone());
    }
    acc
}

pub fn shed(env: &Env, names: &[String]) -> Env {
    let mut acc = env.clone();
    for n in names {
        acc = drop_var(&acc, n);
    }
    acc
}

pub fn rows_eq(a: &Row, b: &Row) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|((kx, vx), (ky, vy))| kx == ky && vx.dom_eq(vy))
}

pub fn distinct_rows(rows: Vec<Row>) -> Vec<Row> {
    let mut seen: Vec<Row> = Vec::new();
    for row in rows {
        if !seen.iter().any(|existing| rows_eq(existing, &row)) {
            seen.push(row);
        }
    }
    seen
}

/// Project `vars` in exact order (`missing` columns omitted) and deduplicate (`CRV.Dogwood.projectDedup`).
pub fn project_dedup(vars: &[String], rows: &[Row]) -> Vec<Row> {
    let projected: Vec<Row> = rows
        .iter()
        .map(|row| {
            vars.iter()
                .filter_map(|x| lookup(row, x).map(|v| (x.clone(), v.clone())))
                .collect()
        })
        .collect();
    distinct_rows(projected)
}

pub fn join_rows(left: &Row, right: &Row) -> Option<Row> {
    let mut acc = left.clone();
    for (k, v) in right {
        match lookup(&acc, k) {
            None => acc.push((k.clone(), v.clone())),
            Some(existing) => {
                if !existing.dom_eq(v) {
                    return None;
                }
            }
        }
    }
    Some(acc)
}

pub fn sum_column_i128(rows: &[Row], name: &str) -> i128 {
    let mut total: i128 = 0;
    for row in rows {
        if let Some(val) = lookup(row, name) {
            if let Some(n) = val.as_int() {
                total += n as i128;
            }
        }
    }
    total
}

verus! {

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDogwoodValue(DogwoodValue);

pub open spec fn fits_i64_spec(x: int) -> bool {
    (i64::MIN as int) <= x && x <= (i64::MAX as int)
}

pub open spec fn clamp_i64_spec(x: int) -> int {
    if x < (i64::MIN as int) {
        i64::MIN as int
    } else if x > (i64::MAX as int) {
        i64::MAX as int
    } else {
        x
    }
}

/// Wider `i128` sum followed by a single clamp to `[i64::MIN, i64::MAX]` (`CRV.Dogwood.sumClampI64`).
pub fn clamp_i128_to_i64(x: i128) -> (res: i64)
    ensures
        res as int == clamp_i64_spec(x as int),
{
    if x < i64::MIN as i128 {
        i64::MIN
    } else if x > i64::MAX as i128 {
        i64::MAX
    } else {
        x as i64
    }
}

/// Checked `i64` saturating binary arithmetic matching `Term::Arith` per-node saturation (`CRV.Dogwood.arithSaturateI64`).
pub fn arith_saturate_i64(a: i64, b: i64, op_kind: u8) -> (res: i64)
    requires
        op_kind <= 2,
{
    let exact: i128 = if op_kind == 0 {
        (a as i128) + (b as i128)
    } else if op_kind == 1 {
        (a as i128) - (b as i128)
    } else {
        proof {
            assert((i128::MIN as int) <= (a as int) * (b as int) && (a as int) * (b as int) <= (i128::MAX as int))
                by (nonlinear_arith)
                requires
                    (i64::MIN as int) <= (a as int) && (a as int) <= (i64::MAX as int),
                    (i64::MIN as int) <= (b as int) && (b as int) <= (i64::MAX as int);
        }
        (a as i128) * (b as i128)
    };
    clamp_i128_to_i64(exact)
}

} // verus!

pub fn sum_clamp_i64(rows: &[Row], name: &str) -> (i64, bool) {
    let total = sum_column_i128(rows, name);
    let clamped = clamp_i128_to_i64(total);
    let fits = total >= i64::MIN as i128 && total <= i64::MAX as i128;
    (clamped, fits)
}
