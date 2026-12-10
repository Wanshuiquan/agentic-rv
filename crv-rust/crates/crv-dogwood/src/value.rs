//! Dogwood typed runtime values, canonicalization (`dom_eq`), 4-digit fixed-point
//! decimals, row joins/projections, and `i128`-accumulated single-clamped `sum`.
//!
//! Extracted from `crv-lean/CrvBlock1/DogwoodBridge.lean`.

use std::collections::BTreeSet;
use vstd::prelude::*;

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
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
    format!("{}:{}", s.chars().count(), s)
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
        enum Op<'a> {
            Enter(&'a DogwoodValue),
            FinishArray(usize),
            FinishObj(Vec<&'a str>),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<String> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    DogwoodValue::Null => vals.push("N".to_string()),
                    DogwoodValue::Bool(b) => vals.push(if *b { "B1" } else { "B0" }.to_string()),
                    DogwoodValue::Int(n) => vals.push(format!("I{n}")),
                    DogwoodValue::Decimal {
                        canonical: Some(scaled),
                        ..
                    } => vals.push(format!("D{scaled}")),
                    DogwoodValue::Decimal {
                        canonical: None,
                        raw,
                    } => vals.push(format!("U{}", frame_str(raw))),
                    DogwoodValue::Str(s) => vals.push(format!("S{}", frame_str(s))),
                    DogwoodValue::Entity { ty, id } => {
                        vals.push(format!("E{}{}", frame_str(ty), frame_str(id)))
                    }
                    DogwoodValue::Array(items) => {
                        let non_null: Vec<&DogwoodValue> =
                            items.iter().filter(|it| !it.is_null()).collect();
                        ops.push(Op::FinishArray(non_null.len()));
                        for item in non_null.into_iter().rev() {
                            ops.push(Op::Enter(item));
                        }
                    }
                    DogwoodValue::Obj(members) => {
                        let mut seen_keys = BTreeSet::new();
                        let mut active: Vec<(&str, &DogwoodValue)> = Vec::new();
                        for (name, val) in members.iter().rev() {
                            if seen_keys.insert(name.as_str()) && !val.is_null() {
                                active.push((name.as_str(), val));
                            }
                        }
                        let names: Vec<&str> = active.iter().map(|(n, _)| *n).collect();
                        ops.push(Op::FinishObj(names));
                        for (_, val) in active.into_iter().rev() {
                            ops.push(Op::Enter(val));
                        }
                    }
                },
                Op::FinishArray(n) => {
                    let start = vals.len() - n;
                    let mut set = BTreeSet::new();
                    for k in vals.drain(start..) {
                        set.insert(k);
                    }
                    let mut out = String::from("A");
                    for k in set {
                        out.push_str(&frame_str(&k));
                    }
                    vals.push(out);
                }
                Op::FinishObj(names) => {
                    let start = vals.len() - names.len();
                    let mut field_keys = BTreeSet::new();
                    for (name, val_canon) in names.into_iter().zip(vals.drain(start..)) {
                        let mut encoded = frame_str(name);
                        encoded.push_str(&frame_str(&val_canon));
                        field_keys.insert(encoded);
                    }
                    let mut out = String::from("O");
                    for k in field_keys {
                        out.push_str(&frame_str(&k));
                    }
                    vals.push(out);
                }
            }
        }
        vals.pop().unwrap_or_default()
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

/// Injectively encode a non-empty segmented field path using Dogwood's `field_path::join` rules:
/// inside each segment, escape `\` as `\\` and `.` as `\.`, then join segments with `.`.
/// Returns `None` when `segments.is_empty()` so zero-segment paths never collide with `[""]`.
pub fn try_encode_field_path(segments: &[String]) -> Option<String> {
    if segments.is_empty() {
        return None;
    }
    let mut out = String::new();
    for (i, segment) in segments.iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        for ch in segment.chars() {
            if ch == '\\' || ch == '.' {
                out.push('\\');
            }
            out.push(ch);
        }
    }
    Some(out)
}

/// Injectively encode a non-empty segmented field path, panicking on an empty `&[]` path.
/// Prefer [`try_encode_field_path`] at untrusted/fallible boundaries.
pub fn encode_field_path(segments: &[String]) -> String {
    try_encode_field_path(segments).expect("Dogwood field path must contain at least one segment")
}

pub(crate) fn bounded_snippet(raw: &str) -> String {
    const MAX_ERR_SNIPPET_CHARS: usize = 64;
    let total_bytes = raw.len();
    let mut chars = raw.chars();
    let prefix: String = chars.by_ref().take(MAX_ERR_SNIPPET_CHARS).collect();
    if chars.next().is_some() {
        format!("{prefix}...(truncated, len={total_bytes})")
    } else {
        prefix
    }
}

impl Drop for DogwoodValue {
    fn drop(&mut self) {
        #[inline]
        fn is_container(v: &DogwoodValue) -> bool {
            matches!(v, DogwoodValue::Array(_) | DogwoodValue::Obj(_))
        }
        #[inline]
        fn drain(node: &mut DogwoodValue, stack: &mut Vec<DogwoodValue>) {
            match node {
                DogwoodValue::Array(items) => {
                    for v in std::mem::take(items) {
                        if is_container(&v) {
                            stack.push(v);
                        }
                    }
                }
                DogwoodValue::Obj(members) => {
                    for (_, v) in std::mem::take(members) {
                        if is_container(&v) {
                            stack.push(v);
                        }
                    }
                }
                _ => {}
            }
        }
        if !is_container(self) {
            return;
        }
        let mut stack: Vec<DogwoodValue> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl Clone for DogwoodValue {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a DogwoodValue),
            BuildArray(usize),
            BuildObj(Vec<String>),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<DogwoodValue> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    DogwoodValue::Null => vals.push(DogwoodValue::Null),
                    DogwoodValue::Bool(b) => vals.push(DogwoodValue::Bool(*b)),
                    DogwoodValue::Int(n) => vals.push(DogwoodValue::Int(*n)),
                    DogwoodValue::Decimal { canonical, raw } => vals.push(DogwoodValue::Decimal {
                        canonical: *canonical,
                        raw: raw.clone(),
                    }),
                    DogwoodValue::Str(s) => vals.push(DogwoodValue::Str(s.clone())),
                    DogwoodValue::Entity { ty, id } => vals.push(DogwoodValue::Entity {
                        ty: ty.clone(),
                        id: id.clone(),
                    }),
                    DogwoodValue::Array(items) => {
                        ops.push(Op::BuildArray(items.len()));
                        for item in items.iter().rev() {
                            ops.push(Op::Enter(item));
                        }
                    }
                    DogwoodValue::Obj(members) => {
                        let keys: Vec<String> = members.iter().map(|(k, _)| k.clone()).collect();
                        ops.push(Op::BuildObj(keys));
                        for (_, v) in members.iter().rev() {
                            ops.push(Op::Enter(v));
                        }
                    }
                },
                Op::BuildArray(n) => {
                    let start = vals.len() - n;
                    let items: Vec<DogwoodValue> = vals.drain(start..).collect();
                    vals.push(DogwoodValue::Array(items));
                }
                Op::BuildObj(keys) => {
                    let start = vals.len() - keys.len();
                    let pairs: Vec<(String, DogwoodValue)> =
                        keys.into_iter().zip(vals.drain(start..)).collect();
                    vals.push(DogwoodValue::Obj(pairs));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl core::fmt::Debug for DogwoodValue {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a DogwoodValue),
            Str(&'static str),
            EscStr(&'a str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::EscStr(s) => core::fmt::Debug::fmt(s, f)?,
                Tok::Enter(node) => match node {
                    DogwoodValue::Null => f.write_str("Null")?,
                    DogwoodValue::Bool(b) => f.debug_tuple("Bool").field(b).finish()?,
                    DogwoodValue::Int(n) => f.debug_tuple("Int").field(n).finish()?,
                    DogwoodValue::Decimal { canonical, raw } => f
                        .debug_struct("Decimal")
                        .field("canonical", canonical)
                        .field("raw", raw)
                        .finish()?,
                    DogwoodValue::Str(s) => f.debug_tuple("Str").field(s).finish()?,
                    DogwoodValue::Entity { ty, id } => {
                        f.debug_struct("Entity").field("ty", ty).field("id", id).finish()?
                    }
                    DogwoodValue::Array(items) => {
                        f.write_str("Array([")?;
                        stack.push(Tok::Str("])"));
                        for (idx, item) in items.iter().enumerate().rev() {
                            stack.push(Tok::Enter(item));
                            if idx > 0 {
                                stack.push(Tok::Str(", "));
                            }
                        }
                    }
                    DogwoodValue::Obj(members) => {
                        f.write_str("Obj([")?;
                        stack.push(Tok::Str("])"));
                        for (idx, (k, v)) in members.iter().enumerate().rev() {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Enter(v));
                            stack.push(Tok::Str(", "));
                            stack.push(Tok::EscStr(k));
                            stack.push(Tok::Str("("));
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

impl PartialEq for DogwoodValue {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (DogwoodValue::Null, DogwoodValue::Null) => {}
                (DogwoodValue::Bool(a), DogwoodValue::Bool(b)) if a == b => {}
                (DogwoodValue::Int(a), DogwoodValue::Int(b)) if a == b => {}
                (
                    DogwoodValue::Decimal {
                        canonical: c1,
                        raw: r1,
                    },
                    DogwoodValue::Decimal {
                        canonical: c2,
                        raw: r2,
                    },
                ) if c1 == c2 && r1 == r2 => {}
                (DogwoodValue::Str(a), DogwoodValue::Str(b)) if a == b => {}
                (
                    DogwoodValue::Entity { ty: t1, id: i1 },
                    DogwoodValue::Entity { ty: t2, id: i2 },
                ) if t1 == t2 && i1 == i2 => {}
                (DogwoodValue::Array(a), DogwoodValue::Array(b)) if a.len() == b.len() => {
                    for (x, y) in a.iter().zip(b.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                (DogwoodValue::Obj(a), DogwoodValue::Obj(b)) if a.len() == b.len() => {
                    for ((k1, v1), (k2, v2)) in a.iter().zip(b.iter()).rev() {
                        if k1 != k2 {
                            return false;
                        }
                        stack.push((v1, v2));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for DogwoodValue {}
