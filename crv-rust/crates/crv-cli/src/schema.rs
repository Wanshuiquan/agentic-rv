//! Serde JSON/JSONL schemas for policies, intervals, traces, and Dogwood inputs.

use std::collections::BTreeMap;

use crv_core::formula::{ArithAtom, CoreFormula, Poly, VarId};
use crv_core::interval::{Interval, RightBound};
use crv_core::iter_json::{is_valid_json_number, IterJsonValue};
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

fn format_bounded_snippet(raw: &str) -> String {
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

fn validate_iter_json_tree(root: &IterJsonValue, ctx: &str) -> Result<(), String> {
    root.validate_all_unique_keys(ctx)?;
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            IterJsonValue::Array(items) => {
                for item in items.iter().rev() {
                    stack.push(item);
                }
            }
            IterJsonValue::Object(entries) => {
                for (_, val) in entries.iter().rev() {
                    stack.push(val);
                }
            }
            IterJsonValue::Number(s) if !is_valid_json_number(s) => {
                return Err(format!(
                    "{ctx}: invalid RFC 8259 JSON number `{}`",
                    format_bounded_snippet(s)
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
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
            .ok_or_else(|| format!("invalid rational numerator `{}`", format_bounded_snippet(num_s)))?;
        let den = BigInt::parse_bytes(den_s.trim().as_bytes(), 10)
            .ok_or_else(|| format!("invalid rational denominator `{}`", format_bounded_snippet(den_s)))?;
        if den == BigInt::from(0) {
            return Err("rational denominator cannot be zero".to_string());
        }
        return Ok(ExactRat::from_big_rational(BigRational::new(num, den)));
    }
    if let Some((whole_s, frac_s)) = s.split_once('.') {
        if frac_s.is_empty() || !frac_s.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid decimal literal `{}`", format_bounded_snippet(s)));
        }
        let neg = whole_s.starts_with('-');
        let whole_digits = whole_s
            .strip_prefix('-')
            .or_else(|| whole_s.strip_prefix('+'))
            .unwrap_or(whole_s);
        if whole_digits.is_empty() || !whole_digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid decimal literal `{}`", format_bounded_snippet(s)));
        }
        let frac_trimmed = frac_s.trim_end_matches('0');
        if frac_trimmed.is_empty() {
            let mut int_val = BigInt::parse_bytes(whole_digits.as_bytes(), 10)
                .ok_or_else(|| format!("invalid decimal literal `{}`", format_bounded_snippet(s)))?;
            if neg {
                int_val = -int_val;
            }
            return Ok(ExactRat::from_big_rational(BigRational::from_integer(int_val)));
        }
        const MAX_DECIMAL_FRAC_DIGITS: usize = 65_536;
        let exp = u32::try_from(frac_trimmed.len())
            .ok()
            .filter(|&e| (e as usize) <= MAX_DECIMAL_FRAC_DIGITS)
            .ok_or_else(|| {
                format!(
                    "decimal literal `{}` exceeds maximum {MAX_DECIMAL_FRAC_DIGITS} fractional digits (got {})",
                    format_bounded_snippet(s),
                    frac_trimmed.len()
                )
            })?;
        let combined = format!("{whole_digits}{frac_trimmed}");
        let mut numer = BigInt::parse_bytes(combined.as_bytes(), 10)
            .ok_or_else(|| format!("invalid decimal digits in `{}`", format_bounded_snippet(s)))?;
        if neg {
            numer = -numer;
        }
        let scale = BigInt::from(10u32).pow(exp);
        return Ok(ExactRat::from_big_rational(BigRational::new(numer, scale)));
    }
    let int_val = BigInt::parse_bytes(s.as_bytes(), 10)
        .ok_or_else(|| format!("invalid integer/rational literal `{}`", format_bounded_snippet(s)))?;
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CmpOpSpec {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IntervalSpec {
    pub left: RationalSpec,
    pub right: Option<RationalSpec>,
    pub left_open: bool,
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

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq, Serialize, Deserialize, write_json/to_json_string implemented below.
pub enum PolySpec {
    Const { value: RationalSpec },
    Var { id: VarId },
    Add { lhs: Box<PolySpec>, rhs: Box<PolySpec> },
    Sub { lhs: Box<PolySpec>, rhs: Box<PolySpec> },
    Mul { lhs: Box<PolySpec>, rhs: Box<PolySpec> },
}

impl Drop for PolySpec {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &PolySpec) -> bool {
            matches!(n, PolySpec::Const { .. } | PolySpec::Var { .. })
        }
        #[inline]
        fn drain(n: &mut PolySpec, stack: &mut Vec<PolySpec>) {
            match n {
                PolySpec::Const { .. } | PolySpec::Var { .. } => {}
                PolySpec::Add { lhs, rhs }
                | PolySpec::Sub { lhs, rhs }
                | PolySpec::Mul { lhs, rhs } => {
                    if !is_leaf(rhs) {
                        stack.push(std::mem::replace(rhs.as_mut(), PolySpec::Var { id: 0 }));
                    }
                    if !is_leaf(lhs) {
                        stack.push(std::mem::replace(lhs.as_mut(), PolySpec::Var { id: 0 }));
                    }
                }
            }
        }
        if is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl Clone for PolySpec {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a PolySpec),
            BuildAdd,
            BuildSub,
            BuildMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<PolySpec> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    PolySpec::Const { value } => vals.push(PolySpec::Const {
                        value: value.clone(),
                    }),
                    PolySpec::Var { id } => vals.push(PolySpec::Var { id: *id }),
                    PolySpec::Add { lhs, rhs } => {
                        ops.push(Op::BuildAdd);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    PolySpec::Sub { lhs, rhs } => {
                        ops.push(Op::BuildSub);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    PolySpec::Mul { lhs, rhs } => {
                        ops.push(Op::BuildMul);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                },
                Op::BuildAdd => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(PolySpec::Add { lhs, rhs });
                }
                Op::BuildSub => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(PolySpec::Sub { lhs, rhs });
                }
                Op::BuildMul => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(PolySpec::Mul { lhs, rhs });
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl core::fmt::Debug for PolySpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a PolySpec),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    PolySpec::Const { value } => {
                        f.debug_struct("Const").field("value", value).finish()?
                    }
                    PolySpec::Var { id } => f.debug_struct("Var").field("id", id).finish()?,
                    PolySpec::Add { lhs, rhs } => {
                        f.write_str("Add { lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                    }
                    PolySpec::Sub { lhs, rhs } => {
                        f.write_str("Sub { lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                    }
                    PolySpec::Mul { lhs, rhs } => {
                        f.write_str("Mul { lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                    }
                },
            }
        }
        Ok(())
    }
}

impl PartialEq for PolySpec {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (PolySpec::Const { value: va }, PolySpec::Const { value: vb }) => {
                    if va != vb {
                        return false;
                    }
                }
                (PolySpec::Var { id: ia }, PolySpec::Var { id: ib }) => {
                    if ia != ib {
                        return false;
                    }
                }
                (PolySpec::Add { lhs: la, rhs: ra }, PolySpec::Add { lhs: lb, rhs: rb })
                | (PolySpec::Sub { lhs: la, rhs: ra }, PolySpec::Sub { lhs: lb, rhs: rb })
                | (PolySpec::Mul { lhs: la, rhs: ra }, PolySpec::Mul { lhs: lb, rhs: rb }) => {
                    stack.push((ra.as_ref(), rb.as_ref()));
                    stack.push((la.as_ref(), lb.as_ref()));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for PolySpec {}

impl PolySpec {
    pub fn to_poly(&self) -> Result<Poly, String> {
        enum Op<'a> {
            Enter(&'a PolySpec),
            BuildAdd,
            BuildSub,
            BuildMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<Poly> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    PolySpec::Const { value } => vals.push(Poly::Const(value.to_exact_rat()?)),
                    PolySpec::Var { id } => vals.push(Poly::Var(*id)),
                    PolySpec::Add { lhs, rhs } => {
                        ops.push(Op::BuildAdd);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    PolySpec::Sub { lhs, rhs } => {
                        ops.push(Op::BuildSub);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    PolySpec::Mul { lhs, rhs } => {
                        ops.push(Op::BuildMul);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                },
                Op::BuildAdd => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(Poly::Add(lhs, rhs));
                }
                Op::BuildSub => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(Poly::Sub(lhs, rhs));
                }
                Op::BuildMul => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(Poly::Mul(lhs, rhs));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }
}

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq, Serialize, Deserialize, write_json/to_json_string implemented below.
pub enum CoreFormulaSpec {
    Atom {
        op: CmpOpSpec,
        lhs: PolySpec,
        rhs: PolySpec,
    },
    Rel {
        rel: String,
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

impl Drop for CoreFormulaSpec {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &CoreFormulaSpec) -> bool {
            matches!(
                n,
                CoreFormulaSpec::Atom { .. }
                    | CoreFormulaSpec::Rel { .. }
                    | CoreFormulaSpec::Tp { .. }
            )
        }
        #[inline]
        fn drain(n: &mut CoreFormulaSpec, stack: &mut Vec<CoreFormulaSpec>) {
            match n {
                CoreFormulaSpec::Atom { .. }
                | CoreFormulaSpec::Rel { .. }
                | CoreFormulaSpec::Tp { .. } => {}
                CoreFormulaSpec::Neg { inner }
                | CoreFormulaSpec::Prev { inner, .. }
                | CoreFormulaSpec::Once { inner, .. }
                | CoreFormulaSpec::Next { inner, .. }
                | CoreFormulaSpec::Eventually { inner, .. }
                | CoreFormulaSpec::ExAdom { inner }
                | CoreFormulaSpec::ExR { inner } => {
                    if !is_leaf(inner) {
                        stack.push(std::mem::replace(
                            inner.as_mut(),
                            CoreFormulaSpec::Tp { var: 0 },
                        ));
                    }
                }
                CoreFormulaSpec::Conj { lhs, rhs }
                | CoreFormulaSpec::Disj { lhs, rhs }
                | CoreFormulaSpec::Since { lhs, rhs, .. }
                | CoreFormulaSpec::Until { lhs, rhs, .. } => {
                    if !is_leaf(rhs) {
                        stack.push(std::mem::replace(
                            rhs.as_mut(),
                            CoreFormulaSpec::Tp { var: 0 },
                        ));
                    }
                    if !is_leaf(lhs) {
                        stack.push(std::mem::replace(
                            lhs.as_mut(),
                            CoreFormulaSpec::Tp { var: 0 },
                        ));
                    }
                }
            }
        }
        if is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl Clone for CoreFormulaSpec {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a CoreFormulaSpec),
            BuildNeg,
            BuildConj,
            BuildDisj,
            BuildPrev(IntervalSpec),
            BuildOnce(IntervalSpec),
            BuildSince(IntervalSpec),
            BuildNext(IntervalSpec),
            BuildEventually(IntervalSpec),
            BuildUntil(IntervalSpec),
            BuildExAdom,
            BuildExR,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<CoreFormulaSpec> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    CoreFormulaSpec::Atom { op, lhs, rhs } => vals.push(CoreFormulaSpec::Atom {
                        op: *op,
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                    }),
                    CoreFormulaSpec::Rel { rel, args } => vals.push(CoreFormulaSpec::Rel {
                        rel: rel.clone(),
                        args: args.clone(),
                    }),
                    CoreFormulaSpec::Tp { var } => vals.push(CoreFormulaSpec::Tp { var: *var }),
                    CoreFormulaSpec::Neg { inner } => {
                        ops.push(Op::BuildNeg);
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Conj { lhs, rhs } => {
                        ops.push(Op::BuildConj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    CoreFormulaSpec::Disj { lhs, rhs } => {
                        ops.push(Op::BuildDisj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    CoreFormulaSpec::Prev { interval, inner } => {
                        ops.push(Op::BuildPrev(interval.clone()));
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Once { interval, inner } => {
                        ops.push(Op::BuildOnce(interval.clone()));
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Since { interval, lhs, rhs } => {
                        ops.push(Op::BuildSince(interval.clone()));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    CoreFormulaSpec::Next { interval, inner } => {
                        ops.push(Op::BuildNext(interval.clone()));
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Eventually { interval, inner } => {
                        ops.push(Op::BuildEventually(interval.clone()));
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Until { interval, lhs, rhs } => {
                        ops.push(Op::BuildUntil(interval.clone()));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    CoreFormulaSpec::ExAdom { inner } => {
                        ops.push(Op::BuildExAdom);
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::ExR { inner } => {
                        ops.push(Op::BuildExR);
                        ops.push(Op::Enter(inner));
                    }
                },
                Op::BuildNeg => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::Neg { inner });
                }
                Op::BuildConj => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::Conj { lhs, rhs });
                }
                Op::BuildDisj => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::Disj { lhs, rhs });
                }
                Op::BuildPrev(interval) => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::Prev { interval, inner });
                }
                Op::BuildOnce(interval) => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::Once { interval, inner });
                }
                Op::BuildSince(interval) => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::Since { interval, lhs, rhs });
                }
                Op::BuildNext(interval) => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::Next { interval, inner });
                }
                Op::BuildEventually(interval) => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::Eventually { interval, inner });
                }
                Op::BuildUntil(interval) => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::Until { interval, lhs, rhs });
                }
                Op::BuildExAdom => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::ExAdom { inner });
                }
                Op::BuildExR => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormulaSpec::ExR { inner });
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl core::fmt::Debug for CoreFormulaSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a CoreFormulaSpec),
            Str(&'static str),
            Iv(&'a IntervalSpec),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Iv(iv) => core::fmt::Debug::fmt(iv, f)?,
                Tok::Enter(node) => match node {
                    CoreFormulaSpec::Atom { op, lhs, rhs } => f
                        .debug_struct("Atom")
                        .field("op", op)
                        .field("lhs", lhs)
                        .field("rhs", rhs)
                        .finish()?,
                    CoreFormulaSpec::Rel { rel, args } => f
                        .debug_struct("Rel")
                        .field("rel", rel)
                        .field("args", args)
                        .finish()?,
                    CoreFormulaSpec::Tp { var } => f.debug_struct("Tp").field("var", var).finish()?,
                    CoreFormulaSpec::Neg { inner } => {
                        f.write_str("Neg { inner: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(inner));
                    }
                    CoreFormulaSpec::Conj { lhs, rhs } => {
                        f.write_str("Conj { lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                    }
                    CoreFormulaSpec::Disj { lhs, rhs } => {
                        f.write_str("Disj { lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                    }
                    CoreFormulaSpec::Prev { interval, inner } => {
                        f.write_str("Prev { interval: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(inner));
                        stack.push(Tok::Str(", inner: "));
                        stack.push(Tok::Iv(interval));
                    }
                    CoreFormulaSpec::Once { interval, inner } => {
                        f.write_str("Once { interval: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(inner));
                        stack.push(Tok::Str(", inner: "));
                        stack.push(Tok::Iv(interval));
                    }
                    CoreFormulaSpec::Since { interval, lhs, rhs } => {
                        f.write_str("Since { interval: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                        stack.push(Tok::Str(", lhs: "));
                        stack.push(Tok::Iv(interval));
                    }
                    CoreFormulaSpec::Next { interval, inner } => {
                        f.write_str("Next { interval: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(inner));
                        stack.push(Tok::Str(", inner: "));
                        stack.push(Tok::Iv(interval));
                    }
                    CoreFormulaSpec::Eventually { interval, inner } => {
                        f.write_str("Eventually { interval: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(inner));
                        stack.push(Tok::Str(", inner: "));
                        stack.push(Tok::Iv(interval));
                    }
                    CoreFormulaSpec::Until { interval, lhs, rhs } => {
                        f.write_str("Until { interval: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                        stack.push(Tok::Str(", lhs: "));
                        stack.push(Tok::Iv(interval));
                    }
                    CoreFormulaSpec::ExAdom { inner } => {
                        f.write_str("ExAdom { inner: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(inner));
                    }
                    CoreFormulaSpec::ExR { inner } => {
                        f.write_str("ExR { inner: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Enter(inner));
                    }
                },
            }
        }
        Ok(())
    }
}

impl PartialEq for CoreFormulaSpec {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (
                    CoreFormulaSpec::Atom {
                        op: oa,
                        lhs: la,
                        rhs: ra,
                    },
                    CoreFormulaSpec::Atom {
                        op: ob,
                        lhs: lb,
                        rhs: rb,
                    },
                ) => {
                    if oa != ob || la != lb || ra != rb {
                        return false;
                    }
                }
                (
                    CoreFormulaSpec::Rel { rel: ra, args: aa },
                    CoreFormulaSpec::Rel { rel: rb, args: ab },
                ) => {
                    if ra != rb || aa != ab {
                        return false;
                    }
                }
                (CoreFormulaSpec::Tp { var: va }, CoreFormulaSpec::Tp { var: vb }) => {
                    if va != vb {
                        return false;
                    }
                }
                (
                    CoreFormulaSpec::Neg { inner: ia },
                    CoreFormulaSpec::Neg { inner: ib },
                )
                | (
                    CoreFormulaSpec::ExAdom { inner: ia },
                    CoreFormulaSpec::ExAdom { inner: ib },
                )
                | (
                    CoreFormulaSpec::ExR { inner: ia },
                    CoreFormulaSpec::ExR { inner: ib },
                ) => {
                    stack.push((ia.as_ref(), ib.as_ref()));
                }
                (
                    CoreFormulaSpec::Conj { lhs: la, rhs: ra },
                    CoreFormulaSpec::Conj { lhs: lb, rhs: rb },
                )
                | (
                    CoreFormulaSpec::Disj { lhs: la, rhs: ra },
                    CoreFormulaSpec::Disj { lhs: lb, rhs: rb },
                ) => {
                    stack.push((ra.as_ref(), rb.as_ref()));
                    stack.push((la.as_ref(), lb.as_ref()));
                }
                (
                    CoreFormulaSpec::Prev {
                        interval: iva,
                        inner: ia,
                    },
                    CoreFormulaSpec::Prev {
                        interval: ivb,
                        inner: ib,
                    },
                )
                | (
                    CoreFormulaSpec::Once {
                        interval: iva,
                        inner: ia,
                    },
                    CoreFormulaSpec::Once {
                        interval: ivb,
                        inner: ib,
                    },
                )
                | (
                    CoreFormulaSpec::Next {
                        interval: iva,
                        inner: ia,
                    },
                    CoreFormulaSpec::Next {
                        interval: ivb,
                        inner: ib,
                    },
                )
                | (
                    CoreFormulaSpec::Eventually {
                        interval: iva,
                        inner: ia,
                    },
                    CoreFormulaSpec::Eventually {
                        interval: ivb,
                        inner: ib,
                    },
                ) => {
                    if iva != ivb {
                        return false;
                    }
                    stack.push((ia.as_ref(), ib.as_ref()));
                }
                (
                    CoreFormulaSpec::Since {
                        interval: iva,
                        lhs: la,
                        rhs: ra,
                    },
                    CoreFormulaSpec::Since {
                        interval: ivb,
                        lhs: lb,
                        rhs: rb,
                    },
                )
                | (
                    CoreFormulaSpec::Until {
                        interval: iva,
                        lhs: la,
                        rhs: ra,
                    },
                    CoreFormulaSpec::Until {
                        interval: ivb,
                        lhs: lb,
                        rhs: rb,
                    },
                ) => {
                    if iva != ivb {
                        return false;
                    }
                    stack.push((ra.as_ref(), rb.as_ref()));
                    stack.push((la.as_ref(), lb.as_ref()));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for CoreFormulaSpec {}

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
        enum Op<'a> {
            Enter(&'a CoreFormulaSpec),
            BuildNeg,
            BuildConj,
            BuildDisj,
            BuildPrev(Interval),
            BuildOnce(Interval),
            BuildSince(Interval),
            BuildNext(Interval),
            BuildEventually(Interval),
            BuildUntil(Interval),
            BuildExAdom,
            BuildExR,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<CoreFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    CoreFormulaSpec::Atom { op, lhs, rhs } => vals.push(CoreFormula::Atom(
                        ArithAtom::new((*op).into(), lhs.to_poly()?, rhs.to_poly()?),
                    )),
                    CoreFormulaSpec::Rel { rel, args } => vals.push(CoreFormula::Rel {
                        rel: rel.clone(),
                        args: args.clone(),
                    }),
                    CoreFormulaSpec::Tp { var } => vals.push(CoreFormula::Tp(*var)),
                    CoreFormulaSpec::Neg { inner } => {
                        ops.push(Op::BuildNeg);
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Conj { lhs, rhs } => {
                        ops.push(Op::BuildConj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    CoreFormulaSpec::Disj { lhs, rhs } => {
                        ops.push(Op::BuildDisj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    CoreFormulaSpec::Prev { interval, inner } => {
                        ops.push(Op::BuildPrev(parse_interval_raw(interval)?));
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Once { interval, inner } => {
                        ops.push(Op::BuildOnce(parse_interval_raw(interval)?));
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Since { interval, lhs, rhs } => {
                        ops.push(Op::BuildSince(parse_interval_raw(interval)?));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    CoreFormulaSpec::Next { interval, inner } => {
                        ops.push(Op::BuildNext(parse_interval_raw(interval)?));
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Eventually { interval, inner } => {
                        ops.push(Op::BuildEventually(parse_interval_raw(interval)?));
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::Until { interval, lhs, rhs } => {
                        ops.push(Op::BuildUntil(parse_interval_raw(interval)?));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    CoreFormulaSpec::ExAdom { inner } => {
                        ops.push(Op::BuildExAdom);
                        ops.push(Op::Enter(inner));
                    }
                    CoreFormulaSpec::ExR { inner } => {
                        ops.push(Op::BuildExR);
                        ops.push(Op::Enter(inner));
                    }
                },
                Op::BuildNeg => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::Neg(inner));
                }
                Op::BuildConj => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::Conj(lhs, rhs));
                }
                Op::BuildDisj => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::Disj(lhs, rhs));
                }
                Op::BuildPrev(iv) => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::Prev(iv, inner));
                }
                Op::BuildOnce(iv) => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::Once(iv, inner));
                }
                Op::BuildSince(iv) => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::Since(iv, lhs, rhs));
                }
                Op::BuildNext(iv) => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::Next(iv, inner));
                }
                Op::BuildEventually(iv) => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::Eventually(iv, inner));
                }
                Op::BuildUntil(iv) => {
                    let rhs = Box::new(vals.pop().unwrap());
                    let lhs = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::Until(iv, lhs, rhs));
                }
                Op::BuildExAdom => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::ExAdom(inner));
                }
                Op::BuildExR => {
                    let inner = Box::new(vals.pop().unwrap());
                    vals.push(CoreFormula::ExR(inner));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TraceEventSpec {
    pub ts: RationalSpec,
    pub relations: BTreeMap<String, Vec<Vec<RationalSpec>>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TraceSpec {
    pub base_idx: usize,
    pub events: Vec<TraceEventSpec>,
}

pub fn parse_core_trace_str(raw: &str) -> Result<IndexedTrace, String> {
    if raw.trim().is_empty() {
        return Err("empty trace input".to_string());
    }
    let trace_spec = match IterJsonValue::parse(raw) {
        Ok(ref val @ IterJsonValue::Array(ref items)) => {
            validate_iter_json_tree(val, "core trace array")
                .map_err(|e| format!("invalid core trace JSON array: {e}"))?;
            let events = items
                .iter()
                .map(TraceEventSpec::from_iter_json_trusted_unique)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("invalid core trace JSON array: {e}"))?;
            TraceSpec {
                base_idx: 0,
                events,
            }
        }
        Ok(ref val @ IterJsonValue::Object(_)) => {
            validate_iter_json_tree(val, "core trace")
                .map_err(|e| format!("invalid core trace container JSON: {e}"))?;
            let entries = val
                .as_unique_object("core trace")
                .map_err(|e| format!("invalid core trace container JSON: {e}"))?;
            if obj_get(entries, "events").is_some() || obj_get(entries, "base_idx").is_some() {
                TraceSpec::from_iter_json_trusted_unique(val)
                    .map_err(|e| format!("invalid core trace container JSON: {e}"))?
            } else {
                let single = TraceEventSpec::from_iter_json_trusted_unique(val)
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
                let val = IterJsonValue::parse(line_t)
                    .map_err(|e| format!("failed to parse core JSONL event on line {}: {e}", line_no + 1))?;
                validate_iter_json_tree(&val, &format!("core JSONL line {}", line_no + 1))
                    .map_err(|e| format!("invalid core JSONL event on line {}: {e}", line_no + 1))?;
                if let IterJsonValue::Object(_) = val {
                    let m = val
                        .as_unique_object(&format!("core JSONL line {}", line_no + 1))
                        .map_err(|e| format!("invalid core JSONL event on line {}: {e}", line_no + 1))?;
                    if obj_get(m, "events").is_some() || obj_get(m, "base_idx").is_some() {
                        return Err(format!(
                            "unexpected trace container object in JSONL on line {}",
                            line_no + 1
                        ));
                    }
                }
                let ev = TraceEventSpec::from_iter_json_trusted_unique(&val)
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TemporalEventSpec {
    pub ts: RationalSpec,
    pub theta: bool,
    pub eta: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TemporalTraceSpec {
    pub events: Vec<TemporalEventSpec>,
}

pub fn parse_temporal_trace_str(raw: &str) -> Result<(Vec<ExactRat>, Vec<bool>, Vec<bool>), String> {
    if raw.trim().is_empty() {
        return Err("empty temporal trace input".to_string());
    }
    let events = match IterJsonValue::parse(raw) {
        Ok(ref val @ IterJsonValue::Array(ref items)) => {
            validate_iter_json_tree(val, "temporal trace array")
                .map_err(|e| format!("invalid temporal trace JSON array: {e}"))?;
            items
                .iter()
                .map(TemporalEventSpec::from_iter_json_trusted_unique)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("invalid temporal trace JSON array: {e}"))?
        }
        Ok(ref val @ IterJsonValue::Object(_)) => {
            validate_iter_json_tree(val, "temporal trace")
                .map_err(|e| format!("invalid temporal trace container JSON: {e}"))?;
            let entries = val
                .as_unique_object("temporal trace")
                .map_err(|e| format!("invalid temporal trace container JSON: {e}"))?;
            if obj_get(entries, "events").is_some() {
                TemporalTraceSpec::from_iter_json_trusted_unique(val)
                    .map_err(|e| format!("invalid temporal trace container JSON: {e}"))?
                    .events
            } else {
                let single = TemporalEventSpec::from_iter_json_trusted_unique(val)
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
                let val = IterJsonValue::parse(t)
                    .map_err(|e| format!("failed to parse temporal JSONL line {}: {e}", idx + 1))?;
                validate_iter_json_tree(&val, &format!("temporal JSONL line {}", idx + 1))
                    .map_err(|e| format!("invalid temporal JSONL event on line {}: {e}", idx + 1))?;
                if let IterJsonValue::Object(_) = val {
                    let m = val
                        .as_unique_object(&format!("temporal JSONL line {}", idx + 1))
                        .map_err(|e| {
                            format!("invalid temporal JSONL event on line {}: {e}", idx + 1)
                        })?;
                    if obj_get(m, "events").is_some() {
                        return Err(format!(
                            "unexpected temporal container object in JSONL on line {}",
                            idx + 1
                        ));
                    }
                }
                let ev = TemporalEventSpec::from_iter_json_trusted_unique(&val)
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct WindowSpec {
    pub amount: i64,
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IdentitySpec {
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

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq, Serialize, Deserialize, write_json/to_json_string implemented below.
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

impl Drop for DogwoodValueSpec {
    fn drop(&mut self) {
        #[inline]
        fn is_container(v: &DogwoodValueSpec) -> bool {
            matches!(v, DogwoodValueSpec::Array { .. } | DogwoodValueSpec::Obj { .. })
        }
        #[inline]
        fn drain(v: &mut DogwoodValueSpec, stack: &mut Vec<DogwoodValueSpec>) {
            match v {
                DogwoodValueSpec::Array { items } => {
                    for it in std::mem::take(items) {
                        if is_container(&it) {
                            stack.push(it);
                        }
                    }
                }
                DogwoodValueSpec::Obj { fields } => {
                    for (_, it) in std::mem::take(fields) {
                        if is_container(&it) {
                            stack.push(it);
                        }
                    }
                }
                _ => {}
            }
        }
        if !is_container(self) {
            return;
        }
        let mut stack = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl Clone for DogwoodValueSpec {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a DogwoodValueSpec),
            BuildArray(usize),
            BuildObj(Vec<String>),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<DogwoodValueSpec> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    DogwoodValueSpec::Null => vals.push(DogwoodValueSpec::Null),
                    DogwoodValueSpec::Bool { value } => {
                        vals.push(DogwoodValueSpec::Bool { value: *value })
                    }
                    DogwoodValueSpec::Int { value } => {
                        vals.push(DogwoodValueSpec::Int { value: *value })
                    }
                    DogwoodValueSpec::Decimal { raw } => {
                        vals.push(DogwoodValueSpec::Decimal { raw: raw.clone() })
                    }
                    DogwoodValueSpec::Str { value } => {
                        vals.push(DogwoodValueSpec::Str {
                            value: value.clone(),
                        })
                    }
                    DogwoodValueSpec::Entity { ty, id } => vals.push(DogwoodValueSpec::Entity {
                        ty: ty.clone(),
                        id: id.clone(),
                    }),
                    DogwoodValueSpec::Array { items } => {
                        ops.push(Op::BuildArray(items.len()));
                        for it in items.iter().rev() {
                            ops.push(Op::Enter(it));
                        }
                    }
                    DogwoodValueSpec::Obj { fields } => {
                        let keys: Vec<String> = fields.iter().map(|(k, _)| k.clone()).collect();
                        ops.push(Op::BuildObj(keys));
                        for (_, v) in fields.iter().rev() {
                            ops.push(Op::Enter(v));
                        }
                    }
                },
                Op::BuildArray(n) => {
                    let start = vals.len() - n;
                    let items: Vec<DogwoodValueSpec> = vals.drain(start..).collect();
                    vals.push(DogwoodValueSpec::Array { items });
                }
                Op::BuildObj(keys) => {
                    let start = vals.len() - keys.len();
                    let fields: Vec<(String, DogwoodValueSpec)> =
                        keys.into_iter().zip(vals.drain(start..)).collect();
                    vals.push(DogwoodValueSpec::Obj { fields });
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl core::fmt::Debug for DogwoodValueSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a DogwoodValueSpec),
            Str(&'static str),
            EscStr(&'a str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::EscStr(s) => core::fmt::Debug::fmt(s, f)?,
                Tok::Enter(node) => match node {
                    DogwoodValueSpec::Null => f.write_str("Null")?,
                    DogwoodValueSpec::Bool { value } => {
                        f.debug_struct("Bool").field("value", value).finish()?
                    }
                    DogwoodValueSpec::Int { value } => {
                        f.debug_struct("Int").field("value", value).finish()?
                    }
                    DogwoodValueSpec::Decimal { raw } => {
                        f.debug_struct("Decimal").field("raw", raw).finish()?
                    }
                    DogwoodValueSpec::Str { value } => {
                        f.debug_struct("Str").field("value", value).finish()?
                    }
                    DogwoodValueSpec::Entity { ty, id } => {
                        f.debug_struct("Entity").field("ty", ty).field("id", id).finish()?
                    }
                    DogwoodValueSpec::Array { items } => {
                        f.write_str("Array { items: [")?;
                        stack.push(Tok::Str("] }"));
                        for (idx, it) in items.iter().enumerate().rev() {
                            stack.push(Tok::Enter(it));
                            if idx > 0 {
                                stack.push(Tok::Str(", "));
                            }
                        }
                    }
                    DogwoodValueSpec::Obj { fields } => {
                        f.write_str("Obj { fields: [")?;
                        stack.push(Tok::Str("] }"));
                        for (idx, (k, v)) in fields.iter().enumerate().rev() {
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

impl PartialEq for DogwoodValueSpec {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (DogwoodValueSpec::Null, DogwoodValueSpec::Null) => {}
                (
                    DogwoodValueSpec::Bool { value: va },
                    DogwoodValueSpec::Bool { value: vb },
                ) => {
                    if va != vb {
                        return false;
                    }
                }
                (
                    DogwoodValueSpec::Int { value: va },
                    DogwoodValueSpec::Int { value: vb },
                ) => {
                    if va != vb {
                        return false;
                    }
                }
                (
                    DogwoodValueSpec::Decimal { raw: ra },
                    DogwoodValueSpec::Decimal { raw: rb },
                ) => {
                    if ra != rb {
                        return false;
                    }
                }
                (
                    DogwoodValueSpec::Str { value: va },
                    DogwoodValueSpec::Str { value: vb },
                ) => {
                    if va != vb {
                        return false;
                    }
                }
                (
                    DogwoodValueSpec::Entity { ty: ta, id: ia },
                    DogwoodValueSpec::Entity { ty: tb, id: ib },
                ) => {
                    if ta != tb || ia != ib {
                        return false;
                    }
                }
                (
                    DogwoodValueSpec::Array { items: ia },
                    DogwoodValueSpec::Array { items: ib },
                ) => {
                    if ia.len() != ib.len() {
                        return false;
                    }
                    for (xa, xb) in ia.iter().zip(ib.iter()).rev() {
                        stack.push((xa, xb));
                    }
                }
                (
                    DogwoodValueSpec::Obj { fields: fa },
                    DogwoodValueSpec::Obj { fields: fb },
                ) => {
                    if fa.len() != fb.len() {
                        return false;
                    }
                    for ((ka, va), (kb, vb)) in fa.iter().zip(fb.iter()).rev() {
                        if ka != kb {
                            return false;
                        }
                        stack.push((va, vb));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for DogwoodValueSpec {}

impl DogwoodValueSpec {
    pub fn to_dogwood_value(&self) -> DogwoodValue {
        enum Op<'a> {
            Enter(&'a DogwoodValueSpec),
            BuildArray(usize),
            BuildObj(Vec<String>),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<DogwoodValue> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    DogwoodValueSpec::Null => vals.push(DogwoodValue::Null),
                    DogwoodValueSpec::Bool { value } => vals.push(DogwoodValue::Bool(*value)),
                    DogwoodValueSpec::Int { value } => vals.push(DogwoodValue::Int(*value)),
                    DogwoodValueSpec::Decimal { raw } => {
                        vals.push(DogwoodValue::decimal_from_raw(raw.clone()))
                    }
                    DogwoodValueSpec::Str { value } => vals.push(DogwoodValue::Str(value.clone())),
                    DogwoodValueSpec::Entity { ty, id } => vals.push(DogwoodValue::Entity {
                        ty: ty.clone(),
                        id: id.clone(),
                    }),
                    DogwoodValueSpec::Array { items } => {
                        ops.push(Op::BuildArray(items.len()));
                        for it in items.iter().rev() {
                            ops.push(Op::Enter(it));
                        }
                    }
                    DogwoodValueSpec::Obj { fields } => {
                        let keys: Vec<String> = fields.iter().map(|(k, _)| k.clone()).collect();
                        ops.push(Op::BuildObj(keys));
                        for (_, v) in fields.iter().rev() {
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

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq, Serialize, write_json/to_json_string implemented below.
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
        for_vars: Vec<String>,
        body: Box<DogwoodFormulaSpec>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DogwoodArithSpec {
    Add,
    Sub,
    Mul,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DogwoodAggSpec {
    Sum { column: String },
    Count,
}

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq, Serialize, Deserialize, write_json/to_json_string implemented below.
pub enum DogwoodFormulaSpec {
    Predicate {
        identity: IdentitySpec,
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

enum DropDwSpec {
    Term(DogwoodTermSpec),
    Formula(DogwoodFormulaSpec),
}

#[inline]
fn dw_term_spec_is_leaf(t: &DogwoodTermSpec) -> bool {
    matches!(
        t,
        DogwoodTermSpec::Var { .. }
            | DogwoodTermSpec::Lit { .. }
            | DogwoodTermSpec::Wildcard
            | DogwoodTermSpec::ContextField { .. }
            | DogwoodTermSpec::ScopeField { .. }
    )
}

#[inline]
fn dw_formula_spec_is_leaf(f: &DogwoodFormulaSpec) -> bool {
    matches!(f, DogwoodFormulaSpec::Tp { .. })
}

#[inline]
fn drain_dw_term_spec(t: &mut DogwoodTermSpec, stack: &mut Vec<DropDwSpec>) {
    match t {
        DogwoodTermSpec::Array { items } => {
            for it in std::mem::take(items) {
                if !dw_term_spec_is_leaf(&it) {
                    stack.push(DropDwSpec::Term(it));
                }
            }
        }
        DogwoodTermSpec::Arith { lhs, rhs, .. } => {
            if !dw_term_spec_is_leaf(rhs) {
                stack.push(DropDwSpec::Term(std::mem::replace(
                    rhs.as_mut(),
                    DogwoodTermSpec::Wildcard,
                )));
            }
            if !dw_term_spec_is_leaf(lhs) {
                stack.push(DropDwSpec::Term(std::mem::replace(
                    lhs.as_mut(),
                    DogwoodTermSpec::Wildcard,
                )));
            }
        }
        DogwoodTermSpec::Agg { body, .. } => {
            if !dw_formula_spec_is_leaf(body) {
                stack.push(DropDwSpec::Formula(std::mem::replace(
                    body.as_mut(),
                    DogwoodFormulaSpec::Tp {
                        name: String::new(),
                    },
                )));
            }
        }
        DogwoodTermSpec::Var { .. }
        | DogwoodTermSpec::Lit { .. }
        | DogwoodTermSpec::Wildcard
        | DogwoodTermSpec::ContextField { .. }
        | DogwoodTermSpec::ScopeField { .. } => {}
    }
}

#[inline]
fn drain_dw_formula_spec(f: &mut DogwoodFormulaSpec, stack: &mut Vec<DropDwSpec>) {
    match f {
        DogwoodFormulaSpec::Predicate { args, .. } => {
            for (_, t) in std::mem::take(args) {
                if !dw_term_spec_is_leaf(&t) {
                    stack.push(DropDwSpec::Term(t));
                }
            }
        }
        DogwoodFormulaSpec::And { lhs, rhs }
        | DogwoodFormulaSpec::Or { lhs, rhs }
        | DogwoodFormulaSpec::Since { lhs, rhs, .. } => {
            if !dw_formula_spec_is_leaf(rhs) {
                stack.push(DropDwSpec::Formula(std::mem::replace(
                    rhs.as_mut(),
                    DogwoodFormulaSpec::Tp {
                        name: String::new(),
                    },
                )));
            }
            if !dw_formula_spec_is_leaf(lhs) {
                stack.push(DropDwSpec::Formula(std::mem::replace(
                    lhs.as_mut(),
                    DogwoodFormulaSpec::Tp {
                        name: String::new(),
                    },
                )));
            }
        }
        DogwoodFormulaSpec::Not { inner }
        | DogwoodFormulaSpec::Formerly { inner, .. }
        | DogwoodFormulaSpec::Previous { inner, .. }
        | DogwoodFormulaSpec::Exists { inner, .. } => {
            if !dw_formula_spec_is_leaf(inner) {
                stack.push(DropDwSpec::Formula(std::mem::replace(
                    inner.as_mut(),
                    DogwoodFormulaSpec::Tp {
                        name: String::new(),
                    },
                )));
            }
        }
        DogwoodFormulaSpec::Comparison { lhs, rhs, .. } => {
            if !dw_term_spec_is_leaf(rhs) {
                stack.push(DropDwSpec::Term(std::mem::replace(
                    rhs,
                    DogwoodTermSpec::Wildcard,
                )));
            }
            if !dw_term_spec_is_leaf(lhs) {
                stack.push(DropDwSpec::Term(std::mem::replace(
                    lhs,
                    DogwoodTermSpec::Wildcard,
                )));
            }
        }
        DogwoodFormulaSpec::Tp { .. } => {}
    }
}

fn drain_dw_spec_stack(mut stack: Vec<DropDwSpec>) {
    while let Some(item) = stack.pop() {
        match item {
            DropDwSpec::Term(mut t) => drain_dw_term_spec(&mut t, &mut stack),
            DropDwSpec::Formula(mut f) => drain_dw_formula_spec(&mut f, &mut stack),
        }
    }
}

impl Drop for DogwoodTermSpec {
    fn drop(&mut self) {
        if dw_term_spec_is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_dw_term_spec(self, &mut stack);
        drain_dw_spec_stack(stack);
    }
}

impl Drop for DogwoodFormulaSpec {
    fn drop(&mut self) {
        if dw_formula_spec_is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_dw_formula_spec(self, &mut stack);
        drain_dw_spec_stack(stack);
    }
}

enum DwSpecCloneOp<'a> {
    EnterTerm(&'a DogwoodTermSpec),
    EnterFormula(&'a DogwoodFormulaSpec),
    BuildTermArray(usize),
    BuildTermArith(DogwoodArithSpec),
    BuildTermAgg(DogwoodAggSpec, Vec<String>),
    BuildPred(IdentitySpec, Vec<String>),
    BuildAnd,
    BuildOr,
    BuildNot,
    BuildFormerly(WindowSpec),
    BuildPrevious(WindowSpec),
    BuildSince(WindowSpec),
    BuildExists(String),
    BuildComparison(CmpOpSpec),
}

fn run_dw_spec_clone(
    mut ops: Vec<DwSpecCloneOp<'_>>,
    term_vals: &mut Vec<DogwoodTermSpec>,
    formula_vals: &mut Vec<DogwoodFormulaSpec>,
) {
    while let Some(op) = ops.pop() {
        match op {
            DwSpecCloneOp::EnterTerm(t) => match t {
                DogwoodTermSpec::Var { name } => {
                    term_vals.push(DogwoodTermSpec::Var { name: name.clone() })
                }
                DogwoodTermSpec::Lit { value } => term_vals.push(DogwoodTermSpec::Lit {
                    value: value.clone(),
                }),
                DogwoodTermSpec::Wildcard => term_vals.push(DogwoodTermSpec::Wildcard),
                DogwoodTermSpec::ContextField { path } => {
                    term_vals.push(DogwoodTermSpec::ContextField { path: path.clone() })
                }
                DogwoodTermSpec::ScopeField { path } => {
                    term_vals.push(DogwoodTermSpec::ScopeField { path: path.clone() })
                }
                DogwoodTermSpec::Array { items } => {
                    ops.push(DwSpecCloneOp::BuildTermArray(items.len()));
                    for it in items.iter().rev() {
                        ops.push(DwSpecCloneOp::EnterTerm(it));
                    }
                }
                DogwoodTermSpec::Arith { op, lhs, rhs } => {
                    ops.push(DwSpecCloneOp::BuildTermArith(*op));
                    ops.push(DwSpecCloneOp::EnterTerm(rhs));
                    ops.push(DwSpecCloneOp::EnterTerm(lhs));
                }
                DogwoodTermSpec::Agg {
                    agg,
                    for_vars,
                    body,
                } => {
                    ops.push(DwSpecCloneOp::BuildTermAgg(agg.clone(), for_vars.clone()));
                    ops.push(DwSpecCloneOp::EnterFormula(body));
                }
            },
            DwSpecCloneOp::EnterFormula(f) => match f {
                DogwoodFormulaSpec::Predicate { identity, args } => {
                    let keys: Vec<String> = args.iter().map(|(k, _)| k.clone()).collect();
                    ops.push(DwSpecCloneOp::BuildPred(identity.clone(), keys));
                    for (_, t) in args.iter().rev() {
                        ops.push(DwSpecCloneOp::EnterTerm(t));
                    }
                }
                DogwoodFormulaSpec::Tp { name } => {
                    formula_vals.push(DogwoodFormulaSpec::Tp { name: name.clone() })
                }
                DogwoodFormulaSpec::And { lhs, rhs } => {
                    ops.push(DwSpecCloneOp::BuildAnd);
                    ops.push(DwSpecCloneOp::EnterFormula(rhs));
                    ops.push(DwSpecCloneOp::EnterFormula(lhs));
                }
                DogwoodFormulaSpec::Or { lhs, rhs } => {
                    ops.push(DwSpecCloneOp::BuildOr);
                    ops.push(DwSpecCloneOp::EnterFormula(rhs));
                    ops.push(DwSpecCloneOp::EnterFormula(lhs));
                }
                DogwoodFormulaSpec::Not { inner } => {
                    ops.push(DwSpecCloneOp::BuildNot);
                    ops.push(DwSpecCloneOp::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Formerly { window, inner } => {
                    ops.push(DwSpecCloneOp::BuildFormerly(*window));
                    ops.push(DwSpecCloneOp::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Previous { window, inner } => {
                    ops.push(DwSpecCloneOp::BuildPrevious(*window));
                    ops.push(DwSpecCloneOp::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Since { window, lhs, rhs } => {
                    ops.push(DwSpecCloneOp::BuildSince(*window));
                    ops.push(DwSpecCloneOp::EnterFormula(rhs));
                    ops.push(DwSpecCloneOp::EnterFormula(lhs));
                }
                DogwoodFormulaSpec::Exists { var, inner } => {
                    ops.push(DwSpecCloneOp::BuildExists(var.clone()));
                    ops.push(DwSpecCloneOp::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Comparison { op, lhs, rhs } => {
                    ops.push(DwSpecCloneOp::BuildComparison(*op));
                    ops.push(DwSpecCloneOp::EnterTerm(rhs));
                    ops.push(DwSpecCloneOp::EnterTerm(lhs));
                }
            },
            DwSpecCloneOp::BuildTermArray(n) => {
                let start = term_vals.len() - n;
                let items: Vec<DogwoodTermSpec> = term_vals.drain(start..).collect();
                term_vals.push(DogwoodTermSpec::Array { items });
            }
            DwSpecCloneOp::BuildTermArith(op) => {
                let rhs = Box::new(term_vals.pop().unwrap());
                let lhs = Box::new(term_vals.pop().unwrap());
                term_vals.push(DogwoodTermSpec::Arith { op, lhs, rhs });
            }
            DwSpecCloneOp::BuildTermAgg(agg, for_vars) => {
                let body = Box::new(formula_vals.pop().unwrap());
                term_vals.push(DogwoodTermSpec::Agg {
                    agg,
                    for_vars,
                    body,
                });
            }
            DwSpecCloneOp::BuildPred(identity, keys) => {
                let start = term_vals.len() - keys.len();
                let args: Vec<(String, DogwoodTermSpec)> =
                    keys.into_iter().zip(term_vals.drain(start..)).collect();
                formula_vals.push(DogwoodFormulaSpec::Predicate { identity, args });
            }
            DwSpecCloneOp::BuildAnd => {
                let rhs = Box::new(formula_vals.pop().unwrap());
                let lhs = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormulaSpec::And { lhs, rhs });
            }
            DwSpecCloneOp::BuildOr => {
                let rhs = Box::new(formula_vals.pop().unwrap());
                let lhs = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormulaSpec::Or { lhs, rhs });
            }
            DwSpecCloneOp::BuildNot => {
                let inner = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormulaSpec::Not { inner });
            }
            DwSpecCloneOp::BuildFormerly(window) => {
                let inner = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormulaSpec::Formerly { window, inner });
            }
            DwSpecCloneOp::BuildPrevious(window) => {
                let inner = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormulaSpec::Previous { window, inner });
            }
            DwSpecCloneOp::BuildSince(window) => {
                let rhs = Box::new(formula_vals.pop().unwrap());
                let lhs = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormulaSpec::Since { window, lhs, rhs });
            }
            DwSpecCloneOp::BuildExists(var) => {
                let inner = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormulaSpec::Exists { var, inner });
            }
            DwSpecCloneOp::BuildComparison(op) => {
                let rhs = term_vals.pop().unwrap();
                let lhs = term_vals.pop().unwrap();
                formula_vals.push(DogwoodFormulaSpec::Comparison { op, lhs, rhs });
            }
        }
    }
}

impl Clone for DogwoodTermSpec {
    fn clone(&self) -> Self {
        let mut t = Vec::new();
        let mut f = Vec::new();
        run_dw_spec_clone(vec![DwSpecCloneOp::EnterTerm(self)], &mut t, &mut f);
        t.pop().unwrap()
    }
}

impl Clone for DogwoodFormulaSpec {
    fn clone(&self) -> Self {
        let mut t = Vec::new();
        let mut f = Vec::new();
        run_dw_spec_clone(vec![DwSpecCloneOp::EnterFormula(self)], &mut t, &mut f);
        f.pop().unwrap()
    }
}

enum DwSpecDbgTok<'a> {
    Term(&'a DogwoodTermSpec),
    Formula(&'a DogwoodFormulaSpec),
    Str(&'static str),
    EscStr(&'a str),
    VecStr(&'a [String]),
    Identity(&'a IdentitySpec),
    Arith(DogwoodArithSpec),
    Agg(&'a DogwoodAggSpec),
    Cmp(CmpOpSpec),
    Win(WindowSpec),
}

fn fmt_dw_spec_debug(
    mut stack: Vec<DwSpecDbgTok<'_>>,
    f: &mut core::fmt::Formatter<'_>,
) -> core::fmt::Result {
    while let Some(tok) = stack.pop() {
        match tok {
            DwSpecDbgTok::Str(s) => f.write_str(s)?,
            DwSpecDbgTok::EscStr(s) => core::fmt::Debug::fmt(s, f)?,
            DwSpecDbgTok::VecStr(v) => core::fmt::Debug::fmt(v, f)?,
            DwSpecDbgTok::Identity(id) => core::fmt::Debug::fmt(id, f)?,
            DwSpecDbgTok::Arith(op) => core::fmt::Debug::fmt(&op, f)?,
            DwSpecDbgTok::Agg(agg) => core::fmt::Debug::fmt(agg, f)?,
            DwSpecDbgTok::Cmp(op) => core::fmt::Debug::fmt(&op, f)?,
            DwSpecDbgTok::Win(w) => core::fmt::Debug::fmt(&w, f)?,
            DwSpecDbgTok::Term(t) => match t {
                DogwoodTermSpec::Var { name } => f.debug_struct("Var").field("name", name).finish()?,
                DogwoodTermSpec::Lit { value } => {
                    f.debug_struct("Lit").field("value", value).finish()?
                }
                DogwoodTermSpec::Wildcard => f.write_str("Wildcard")?,
                DogwoodTermSpec::ContextField { path } => {
                    f.debug_struct("ContextField").field("path", path).finish()?
                }
                DogwoodTermSpec::ScopeField { path } => {
                    f.debug_struct("ScopeField").field("path", path).finish()?
                }
                DogwoodTermSpec::Array { items } => {
                    f.write_str("Array { items: [")?;
                    stack.push(DwSpecDbgTok::Str("] }"));
                    for (idx, it) in items.iter().enumerate().rev() {
                        stack.push(DwSpecDbgTok::Term(it));
                        if idx > 0 {
                            stack.push(DwSpecDbgTok::Str(", "));
                        }
                    }
                }
                DogwoodTermSpec::Arith { op, lhs, rhs } => {
                    f.write_str("Arith { op: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Term(rhs));
                    stack.push(DwSpecDbgTok::Str(", rhs: "));
                    stack.push(DwSpecDbgTok::Term(lhs));
                    stack.push(DwSpecDbgTok::Str(", lhs: "));
                    stack.push(DwSpecDbgTok::Arith(*op));
                }
                DogwoodTermSpec::Agg {
                    agg,
                    for_vars,
                    body,
                } => {
                    f.write_str("Agg { agg: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Formula(body));
                    stack.push(DwSpecDbgTok::Str(", body: "));
                    stack.push(DwSpecDbgTok::VecStr(for_vars));
                    stack.push(DwSpecDbgTok::Str(", for_vars: "));
                    stack.push(DwSpecDbgTok::Agg(agg));
                }
            },
            DwSpecDbgTok::Formula(node) => match node {
                DogwoodFormulaSpec::Predicate { identity, args } => {
                    f.write_str("Predicate { identity: ")?;
                    stack.push(DwSpecDbgTok::Str("] }"));
                    for (idx, (k, t)) in args.iter().enumerate().rev() {
                        stack.push(DwSpecDbgTok::Str(")"));
                        stack.push(DwSpecDbgTok::Term(t));
                        stack.push(DwSpecDbgTok::Str(", "));
                        stack.push(DwSpecDbgTok::EscStr(k));
                        stack.push(DwSpecDbgTok::Str("("));
                        if idx > 0 {
                            stack.push(DwSpecDbgTok::Str(", "));
                        }
                    }
                    stack.push(DwSpecDbgTok::Str(", args: ["));
                    stack.push(DwSpecDbgTok::Identity(identity));
                }
                DogwoodFormulaSpec::Tp { name } => {
                    f.debug_struct("Tp").field("name", name).finish()?
                }
                DogwoodFormulaSpec::And { lhs, rhs } => {
                    f.write_str("And { lhs: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Formula(rhs));
                    stack.push(DwSpecDbgTok::Str(", rhs: "));
                    stack.push(DwSpecDbgTok::Formula(lhs));
                }
                DogwoodFormulaSpec::Or { lhs, rhs } => {
                    f.write_str("Or { lhs: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Formula(rhs));
                    stack.push(DwSpecDbgTok::Str(", rhs: "));
                    stack.push(DwSpecDbgTok::Formula(lhs));
                }
                DogwoodFormulaSpec::Not { inner } => {
                    f.write_str("Not { inner: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Formula(inner));
                }
                DogwoodFormulaSpec::Formerly { window, inner } => {
                    f.write_str("Formerly { window: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Formula(inner));
                    stack.push(DwSpecDbgTok::Str(", inner: "));
                    stack.push(DwSpecDbgTok::Win(*window));
                }
                DogwoodFormulaSpec::Previous { window, inner } => {
                    f.write_str("Previous { window: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Formula(inner));
                    stack.push(DwSpecDbgTok::Str(", inner: "));
                    stack.push(DwSpecDbgTok::Win(*window));
                }
                DogwoodFormulaSpec::Since { window, lhs, rhs } => {
                    f.write_str("Since { window: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Formula(rhs));
                    stack.push(DwSpecDbgTok::Str(", rhs: "));
                    stack.push(DwSpecDbgTok::Formula(lhs));
                    stack.push(DwSpecDbgTok::Str(", lhs: "));
                    stack.push(DwSpecDbgTok::Win(*window));
                }
                DogwoodFormulaSpec::Exists { var, inner } => {
                    f.write_str("Exists { var: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Formula(inner));
                    stack.push(DwSpecDbgTok::Str(", inner: "));
                    stack.push(DwSpecDbgTok::EscStr(var));
                }
                DogwoodFormulaSpec::Comparison { op, lhs, rhs } => {
                    f.write_str("Comparison { op: ")?;
                    stack.push(DwSpecDbgTok::Str(" }"));
                    stack.push(DwSpecDbgTok::Term(rhs));
                    stack.push(DwSpecDbgTok::Str(", rhs: "));
                    stack.push(DwSpecDbgTok::Term(lhs));
                    stack.push(DwSpecDbgTok::Str(", lhs: "));
                    stack.push(DwSpecDbgTok::Cmp(*op));
                }
            },
        }
    }
    Ok(())
}

impl core::fmt::Debug for DogwoodTermSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_dw_spec_debug(vec![DwSpecDbgTok::Term(self)], f)
    }
}

impl core::fmt::Debug for DogwoodFormulaSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_dw_spec_debug(vec![DwSpecDbgTok::Formula(self)], f)
    }
}

enum DwSpecEqPair<'a> {
    Term(&'a DogwoodTermSpec, &'a DogwoodTermSpec),
    Formula(&'a DogwoodFormulaSpec, &'a DogwoodFormulaSpec),
}

fn dw_spec_eq(init: DwSpecEqPair<'_>) -> bool {
    let mut stack = vec![init];
    while let Some(pair) = stack.pop() {
        match pair {
            DwSpecEqPair::Term(a, b) => match (a, b) {
                (DogwoodTermSpec::Var { name: na }, DogwoodTermSpec::Var { name: nb }) => {
                    if na != nb {
                        return false;
                    }
                }
                (DogwoodTermSpec::Lit { value: va }, DogwoodTermSpec::Lit { value: vb }) => {
                    if va != vb {
                        return false;
                    }
                }
                (DogwoodTermSpec::Wildcard, DogwoodTermSpec::Wildcard) => {}
                (
                    DogwoodTermSpec::Array { items: ia },
                    DogwoodTermSpec::Array { items: ib },
                ) => {
                    if ia.len() != ib.len() {
                        return false;
                    }
                    for (xa, xb) in ia.iter().zip(ib.iter()).rev() {
                        stack.push(DwSpecEqPair::Term(xa, xb));
                    }
                }
                (
                    DogwoodTermSpec::ContextField { path: pa },
                    DogwoodTermSpec::ContextField { path: pb },
                )
                | (
                    DogwoodTermSpec::ScopeField { path: pa },
                    DogwoodTermSpec::ScopeField { path: pb },
                ) => {
                    if pa != pb {
                        return false;
                    }
                }
                (
                    DogwoodTermSpec::Arith {
                        op: oa,
                        lhs: la,
                        rhs: ra,
                    },
                    DogwoodTermSpec::Arith {
                        op: ob,
                        lhs: lb,
                        rhs: rb,
                    },
                ) => {
                    if oa != ob {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Term(ra.as_ref(), rb.as_ref()));
                    stack.push(DwSpecEqPair::Term(la.as_ref(), lb.as_ref()));
                }
                (
                    DogwoodTermSpec::Agg {
                        agg: aa,
                        for_vars: fa,
                        body: ba,
                    },
                    DogwoodTermSpec::Agg {
                        agg: ab,
                        for_vars: fb,
                        body: bb,
                    },
                ) => {
                    if aa != ab || fa != fb {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Formula(ba.as_ref(), bb.as_ref()));
                }
                _ => return false,
            },
            DwSpecEqPair::Formula(a, b) => match (a, b) {
                (
                    DogwoodFormulaSpec::Predicate {
                        identity: ia,
                        args: aa,
                    },
                    DogwoodFormulaSpec::Predicate {
                        identity: ib,
                        args: ab,
                    },
                ) => {
                    if ia != ib || aa.len() != ab.len() {
                        return false;
                    }
                    for ((ka, ta), (kb, tb)) in aa.iter().zip(ab.iter()).rev() {
                        if ka != kb {
                            return false;
                        }
                        stack.push(DwSpecEqPair::Term(ta, tb));
                    }
                }
                (
                    DogwoodFormulaSpec::Tp { name: na },
                    DogwoodFormulaSpec::Tp { name: nb },
                ) => {
                    if na != nb {
                        return false;
                    }
                }
                (
                    DogwoodFormulaSpec::And { lhs: la, rhs: ra },
                    DogwoodFormulaSpec::And { lhs: lb, rhs: rb },
                )
                | (
                    DogwoodFormulaSpec::Or { lhs: la, rhs: ra },
                    DogwoodFormulaSpec::Or { lhs: lb, rhs: rb },
                ) => {
                    stack.push(DwSpecEqPair::Formula(ra.as_ref(), rb.as_ref()));
                    stack.push(DwSpecEqPair::Formula(la.as_ref(), lb.as_ref()));
                }
                (
                    DogwoodFormulaSpec::Not { inner: ia },
                    DogwoodFormulaSpec::Not { inner: ib },
                ) => {
                    stack.push(DwSpecEqPair::Formula(ia.as_ref(), ib.as_ref()));
                }
                (
                    DogwoodFormulaSpec::Formerly {
                        window: wa,
                        inner: ia,
                    },
                    DogwoodFormulaSpec::Formerly {
                        window: wb,
                        inner: ib,
                    },
                )
                | (
                    DogwoodFormulaSpec::Previous {
                        window: wa,
                        inner: ia,
                    },
                    DogwoodFormulaSpec::Previous {
                        window: wb,
                        inner: ib,
                    },
                ) => {
                    if wa != wb {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Formula(ia.as_ref(), ib.as_ref()));
                }
                (
                    DogwoodFormulaSpec::Since {
                        window: wa,
                        lhs: la,
                        rhs: ra,
                    },
                    DogwoodFormulaSpec::Since {
                        window: wb,
                        lhs: lb,
                        rhs: rb,
                    },
                ) => {
                    if wa != wb {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Formula(ra.as_ref(), rb.as_ref()));
                    stack.push(DwSpecEqPair::Formula(la.as_ref(), lb.as_ref()));
                }
                (
                    DogwoodFormulaSpec::Exists { var: va, inner: ia },
                    DogwoodFormulaSpec::Exists { var: vb, inner: ib },
                ) => {
                    if va != vb {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Formula(ia.as_ref(), ib.as_ref()));
                }
                (
                    DogwoodFormulaSpec::Comparison {
                        op: oa,
                        lhs: la,
                        rhs: ra,
                    },
                    DogwoodFormulaSpec::Comparison {
                        op: ob,
                        lhs: lb,
                        rhs: rb,
                    },
                ) => {
                    if oa != ob {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Term(ra, rb));
                    stack.push(DwSpecEqPair::Term(la, lb));
                }
                _ => return false,
            },
        }
    }
    true
}

impl PartialEq for DogwoodTermSpec {
    fn eq(&self, other: &Self) -> bool {
        dw_spec_eq(DwSpecEqPair::Term(self, other))
    }
}

impl Eq for DogwoodTermSpec {}

impl PartialEq for DogwoodFormulaSpec {
    fn eq(&self, other: &Self) -> bool {
        dw_spec_eq(DwSpecEqPair::Formula(self, other))
    }
}

impl Eq for DogwoodFormulaSpec {}

enum DwSpecToAstOp<'a> {
    EnterTerm(&'a DogwoodTermSpec),
    EnterFormula(&'a DogwoodFormulaSpec),
    BuildTermArray(usize),
    BuildTermArith(Arith),
    BuildTermAgg(Agg, Vec<String>),
    BuildPred(Identity, Vec<String>),
    BuildAnd,
    BuildOr,
    BuildNot,
    BuildFormerly(Window),
    BuildPrevious(Window),
    BuildSince(Window),
    BuildExists(String),
    BuildComparison(Cmp),
}

fn convert_dw_spec_ast(
    mut ops: Vec<DwSpecToAstOp<'_>>,
    term_vals: &mut Vec<Term>,
    formula_vals: &mut Vec<DogwoodFormula>,
) -> Result<(), String> {
    while let Some(op) = ops.pop() {
        match op {
            DwSpecToAstOp::EnterTerm(t) => match t {
                DogwoodTermSpec::Var { name } => term_vals.push(Term::Var(name.clone())),
                DogwoodTermSpec::Lit { value } => term_vals.push(Term::Lit(value.to_dogwood_value())),
                DogwoodTermSpec::Wildcard => term_vals.push(Term::Wildcard),
                DogwoodTermSpec::Array { items } => {
                    ops.push(DwSpecToAstOp::BuildTermArray(items.len()));
                    for it in items.iter().rev() {
                        ops.push(DwSpecToAstOp::EnterTerm(it));
                    }
                }
                DogwoodTermSpec::ContextField { path } => {
                    if path.is_empty() {
                        return Err(
                            "context field path must contain at least one segment".to_string()
                        );
                    }
                    term_vals.push(Term::ContextField(path.clone()));
                }
                DogwoodTermSpec::ScopeField { path } => {
                    if path.is_empty() {
                        return Err(
                            "scope field path must contain at least one segment".to_string()
                        );
                    }
                    term_vals.push(Term::ScopeField(path.clone()));
                }
                DogwoodTermSpec::Arith { op, lhs, rhs } => {
                    let arith_op = match op {
                        DogwoodArithSpec::Add => Arith::Add,
                        DogwoodArithSpec::Sub => Arith::Sub,
                        DogwoodArithSpec::Mul => Arith::Mul,
                    };
                    ops.push(DwSpecToAstOp::BuildTermArith(arith_op));
                    ops.push(DwSpecToAstOp::EnterTerm(rhs));
                    ops.push(DwSpecToAstOp::EnterTerm(lhs));
                }
                DogwoodTermSpec::Agg {
                    agg,
                    for_vars,
                    body,
                } => {
                    let kind = match agg {
                        DogwoodAggSpec::Sum { column } => Agg::Sum(column.clone()),
                        DogwoodAggSpec::Count => Agg::Count,
                    };
                    ops.push(DwSpecToAstOp::BuildTermAgg(kind, for_vars.clone()));
                    ops.push(DwSpecToAstOp::EnterFormula(body));
                }
            },
            DwSpecToAstOp::EnterFormula(f) => match f {
                DogwoodFormulaSpec::Predicate { identity, args } => {
                    let keys: Vec<String> = args.iter().map(|(k, _)| k.clone()).collect();
                    ops.push(DwSpecToAstOp::BuildPred(identity.clone().into(), keys));
                    for (_, t) in args.iter().rev() {
                        ops.push(DwSpecToAstOp::EnterTerm(t));
                    }
                }
                DogwoodFormulaSpec::Tp { name } => {
                    formula_vals.push(DogwoodFormula::Tp(name.clone()))
                }
                DogwoodFormulaSpec::And { lhs, rhs } => {
                    ops.push(DwSpecToAstOp::BuildAnd);
                    ops.push(DwSpecToAstOp::EnterFormula(rhs));
                    ops.push(DwSpecToAstOp::EnterFormula(lhs));
                }
                DogwoodFormulaSpec::Or { lhs, rhs } => {
                    ops.push(DwSpecToAstOp::BuildOr);
                    ops.push(DwSpecToAstOp::EnterFormula(rhs));
                    ops.push(DwSpecToAstOp::EnterFormula(lhs));
                }
                DogwoodFormulaSpec::Not { inner } => {
                    ops.push(DwSpecToAstOp::BuildNot);
                    ops.push(DwSpecToAstOp::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Formerly { window, inner } => {
                    ops.push(DwSpecToAstOp::BuildFormerly((*window).into()));
                    ops.push(DwSpecToAstOp::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Previous { window, inner } => {
                    ops.push(DwSpecToAstOp::BuildPrevious((*window).into()));
                    ops.push(DwSpecToAstOp::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Since { window, lhs, rhs } => {
                    ops.push(DwSpecToAstOp::BuildSince((*window).into()));
                    ops.push(DwSpecToAstOp::EnterFormula(rhs));
                    ops.push(DwSpecToAstOp::EnterFormula(lhs));
                }
                DogwoodFormulaSpec::Exists { var, inner } => {
                    ops.push(DwSpecToAstOp::BuildExists(var.clone()));
                    ops.push(DwSpecToAstOp::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Comparison { op, lhs, rhs } => {
                    let cmp_op = match op {
                        CmpOpSpec::Eq => Cmp::Eq,
                        CmpOpSpec::Ne => Cmp::Ne,
                        CmpOpSpec::Lt => Cmp::Lt,
                        CmpOpSpec::Le => Cmp::Le,
                        CmpOpSpec::Gt => Cmp::Gt,
                        CmpOpSpec::Ge => Cmp::Ge,
                    };
                    ops.push(DwSpecToAstOp::BuildComparison(cmp_op));
                    ops.push(DwSpecToAstOp::EnterTerm(rhs));
                    ops.push(DwSpecToAstOp::EnterTerm(lhs));
                }
            },
            DwSpecToAstOp::BuildTermArray(n) => {
                let start = term_vals.len() - n;
                let items: Vec<Term> = term_vals.drain(start..).collect();
                term_vals.push(Term::Array(items));
            }
            DwSpecToAstOp::BuildTermArith(op) => {
                let right = Box::new(term_vals.pop().unwrap());
                let left = Box::new(term_vals.pop().unwrap());
                term_vals.push(Term::Arith { op, left, right });
            }
            DwSpecToAstOp::BuildTermAgg(kind, for_vars) => {
                let body = Box::new(formula_vals.pop().unwrap());
                term_vals.push(Term::Agg {
                    kind,
                    for_vars,
                    body,
                });
            }
            DwSpecToAstOp::BuildPred(identity, keys) => {
                let start = term_vals.len() - keys.len();
                let args: Vec<(String, Term)> =
                    keys.into_iter().zip(term_vals.drain(start..)).collect();
                formula_vals.push(DogwoodFormula::Predicate(Predicate { identity, args }));
            }
            DwSpecToAstOp::BuildAnd => {
                let r = Box::new(formula_vals.pop().unwrap());
                let l = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormula::And(l, r));
            }
            DwSpecToAstOp::BuildOr => {
                let r = Box::new(formula_vals.pop().unwrap());
                let l = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormula::Or(l, r));
            }
            DwSpecToAstOp::BuildNot => {
                let inner = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormula::Not(inner));
            }
            DwSpecToAstOp::BuildFormerly(w) => {
                let inner = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormula::Formerly(w, inner));
            }
            DwSpecToAstOp::BuildPrevious(w) => {
                let inner = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormula::Previous(w, inner));
            }
            DwSpecToAstOp::BuildSince(w) => {
                let r = Box::new(formula_vals.pop().unwrap());
                let l = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormula::Since(w, l, r));
            }
            DwSpecToAstOp::BuildExists(x) => {
                let inner = Box::new(formula_vals.pop().unwrap());
                formula_vals.push(DogwoodFormula::Exists(x, inner));
            }
            DwSpecToAstOp::BuildComparison(op) => {
                let right = term_vals.pop().unwrap();
                let left = term_vals.pop().unwrap();
                formula_vals.push(DogwoodFormula::Comparison { op, left, right });
            }
        }
    }
    Ok(())
}

impl DogwoodTermSpec {
    pub fn to_term(&self) -> Result<Term, String> {
        let mut t = Vec::new();
        let mut f = Vec::new();
        convert_dw_spec_ast(vec![DwSpecToAstOp::EnterTerm(self)], &mut t, &mut f)?;
        Ok(t.pop().unwrap())
    }
}

impl DogwoodFormulaSpec {
    pub fn to_formula(&self) -> Result<DogwoodFormula, String> {
        let mut t = Vec::new();
        let mut f = Vec::new();
        convert_dw_spec_ast(vec![DwSpecToAstOp::EnterFormula(self)], &mut t, &mut f)?;
        Ok(f.pop().unwrap())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DogwoodLeafSpec {
    pub id: String,
    pub formula: DogwoodFormulaSpec,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DogwoodPolicyFileSpec {
    pub partition_keys: Vec<Vec<String>>,
    pub leaves: Vec<DogwoodLeafSpec>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DogwoodEventSpec {
    pub ts: i64,
    pub identity: IdentitySpec,
    pub fields: Vec<(String, DogwoodValueSpec)>,
    pub context_values: Vec<(Vec<String>, DogwoodValueSpec)>,
    pub scope_values: Vec<(Vec<String>, DogwoodValueSpec)>,
}

impl DogwoodEventSpec {
    pub fn to_event(&self) -> Result<DogwoodEvent, String> {
        for (path, _) in &self.context_values {
            if path.is_empty() {
                return Err(
                    "DogwoodEventSpec::context_values path must contain at least one segment"
                        .to_string(),
                );
            }
        }
        for (path, _) in &self.scope_values {
            if path.is_empty() {
                return Err(
                    "DogwoodEventSpec::scope_values path must contain at least one segment"
                        .to_string(),
                );
            }
        }
        Ok(DogwoodEvent {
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
        })
    }
}

pub fn parse_dogwood_events_str(raw: &str) -> Result<Vec<DogwoodEvent>, String> {
    if raw.trim().is_empty() {
        return Err("empty Dogwood trace input".to_string());
    }
    let specs = match IterJsonValue::parse(raw) {
        Ok(ref val @ IterJsonValue::Array(ref items)) => {
            validate_iter_json_tree(val, "Dogwood trace array")
                .map_err(|e| format!("invalid Dogwood trace JSON array: {e}"))?;
            items
                .iter()
                .map(DogwoodEventSpec::from_iter_json_trusted_unique)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("invalid Dogwood trace JSON array: {e}"))?
        }
        Ok(ref val @ IterJsonValue::Object(_)) => {
            validate_iter_json_tree(val, "Dogwood trace")
                .map_err(|e| format!("invalid single Dogwood event JSON: {e}"))?;
            let entries = val
                .as_unique_object("Dogwood trace")
                .map_err(|e| format!("invalid single Dogwood event JSON: {e}"))?;
            if obj_get(entries, "events").is_some() {
                return Err(
                    "Dogwood traces expect an array or JSONL of events, not an `events` container"
                        .to_string(),
                );
            }
            let single = DogwoodEventSpec::from_iter_json_trusted_unique(val)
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
                let val = IterJsonValue::parse(t)
                    .map_err(|e| format!("failed to parse Dogwood JSONL line {}: {e}", idx + 1))?;
                validate_iter_json_tree(&val, &format!("Dogwood JSONL line {}", idx + 1))
                    .map_err(|e| format!("invalid Dogwood JSONL event on line {}: {e}", idx + 1))?;
                if let IterJsonValue::Object(_) = val {
                    let m = val
                        .as_unique_object(&format!("Dogwood JSONL line {}", idx + 1))
                        .map_err(|e| {
                            format!("invalid Dogwood JSONL event on line {}: {e}", idx + 1)
                        })?;
                    if obj_get(m, "events").is_some() {
                        return Err(format!(
                            "unexpected container object in Dogwood JSONL on line {}",
                            idx + 1
                        ));
                    }
                }
                let ev = DogwoodEventSpec::from_iter_json_trusted_unique(&val)
                    .map_err(|e| format!("invalid Dogwood JSONL event on line {}: {e}", idx + 1))?;
                out.push(ev);
            }
            out
        }
    };
    if specs.is_empty() {
        return Err("Dogwood trace must contain at least one event".to_string());
    }
    specs.into_iter().map(|s| s.to_event()).collect()
}

// ---------------------------------------------------------------------------
// Iterative heap-backed JSON decoders (no serde_json recursion limit / no call-stack recursion)
// ---------------------------------------------------------------------------

#[inline]
fn obj_entries<'a>(
    v: &'a IterJsonValue,
    ctx: &str,
) -> Result<&'a [(String, IterJsonValue)], String> {
    v.as_unique_object(ctx)
}

#[inline]
fn obj_get<'a>(entries: &'a [(String, IterJsonValue)], key: &str) -> Option<&'a IterJsonValue> {
    entries.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v)
}

#[inline]
fn obj_req<'a>(
    entries: &'a [(String, IterJsonValue)],
    key: &str,
    ctx: &str,
) -> Result<&'a IterJsonValue, String> {
    obj_get(entries, key).ok_or_else(|| format!("missing field `{key}` in {ctx}"))
}

#[inline]
fn parse_str<'a>(v: &'a IterJsonValue, ctx: &str) -> Result<&'a str, String> {
    v.as_str()
        .ok_or_else(|| format!("expected string for {ctx}"))
}

#[inline]
fn obj_req_str<'a>(
    entries: &'a [(String, IterJsonValue)],
    key: &str,
    ctx: &str,
) -> Result<&'a str, String> {
    parse_str(obj_req(entries, key, ctx)?, ctx)
}

#[inline]
fn parse_bool(v: &IterJsonValue, ctx: &str) -> Result<bool, String> {
    v.as_bool()
        .ok_or_else(|| format!("expected boolean for {ctx}"))
}

#[inline]
fn parse_i64(v: &IterJsonValue, ctx: &str) -> Result<i64, String> {
    v.as_i64()
        .ok_or_else(|| format!("expected signed 64-bit integer for {ctx}"))
}

#[inline]
fn parse_usize(v: &IterJsonValue, ctx: &str) -> Result<usize, String> {
    let n = v
        .as_u64()
        .ok_or_else(|| format!("expected non-negative integer for {ctx}"))?;
    usize::try_from(n).map_err(|_| format!("integer `{n}` overflows usize in {ctx}"))
}

#[inline]
fn parse_array<'a>(v: &'a IterJsonValue, ctx: &str) -> Result<&'a [IterJsonValue], String> {
    v.as_array()
        .ok_or_else(|| format!("expected JSON array for {ctx}"))
}

#[inline]
fn parse_pair<'a>(v: &'a IterJsonValue, ctx: &str) -> Result<(&'a IterJsonValue, &'a IterJsonValue), String> {
    let items = parse_array(v, ctx)?;
    if items.len() != 2 {
        return Err(format!("expected 2-element tuple array in {ctx}, got {}", items.len()));
    }
    Ok((&items[0], &items[1]))
}

#[inline]
fn parse_string_vec(v: &IterJsonValue, ctx: &str) -> Result<Vec<String>, String> {
    let items = parse_array(v, ctx)?;
    let mut out = Vec::with_capacity(items.len());
    for it in items {
        out.push(parse_str(it, ctx)?.to_owned());
    }
    Ok(out)
}

#[inline]
fn parse_nonempty_string_vec(v: &IterJsonValue, ctx: &str) -> Result<Vec<String>, String> {
    let out = parse_string_vec(v, ctx)?;
    if out.is_empty() {
        return Err(format!("{ctx}: field path must contain at least one segment"));
    }
    Ok(out)
}

#[inline]
fn parse_var_id_vec(v: &IterJsonValue, ctx: &str) -> Result<Vec<VarId>, String> {
    let items = parse_array(v, ctx)?;
    let mut out = Vec::with_capacity(items.len());
    for it in items {
        out.push(parse_usize(it, ctx)?);
    }
    Ok(out)
}

impl RationalSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        match v {
            IterJsonValue::Number(_) => {
                let n = v
                    .as_i64()
                    .ok_or_else(|| "expected signed 64-bit integer for RationalSpec".to_string())?;
                Ok(RationalSpec::Int(n))
            }
            IterJsonValue::Str(s) => Ok(RationalSpec::Text(s.clone())),
            IterJsonValue::Object(_) => {
                let entries = obj_entries(v, "RationalSpec::Pair")?;
                let num = parse_i64(obj_req(entries, "num", "RationalSpec::Pair")?, "RationalSpec::Pair::num")?;
                let den = parse_i64(obj_req(entries, "den", "RationalSpec::Pair")?, "RationalSpec::Pair::den")?;
                Ok(RationalSpec::Pair { num, den })
            }
            _ => Err("expected integer, string, or {num, den} object for RationalSpec".to_string()),
        }
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "RationalSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl CmpOpSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        match parse_str(v, "CmpOpSpec")? {
            "eq" | "==" => Ok(CmpOpSpec::Eq),
            "ne" | "!=" => Ok(CmpOpSpec::Ne),
            "lt" | "<" => Ok(CmpOpSpec::Lt),
            "le" | "<=" => Ok(CmpOpSpec::Le),
            "gt" | ">" => Ok(CmpOpSpec::Gt),
            "ge" | ">=" => Ok(CmpOpSpec::Ge),
            other => Err(format!(
                "unknown comparison operator `{}`",
                format_bounded_snippet(other)
            )),
        }
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "CmpOpSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl IntervalSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "IntervalSpec")?;
        let left =
            RationalSpec::from_iter_json_trusted_unique(obj_req(entries, "left", "IntervalSpec")?)?;
        let right = match obj_get(entries, "right") {
            None | Some(IterJsonValue::Null) => None,
            Some(rv) => Some(RationalSpec::from_iter_json_trusted_unique(rv)?),
        };
        let left_open = match obj_get(entries, "left_open") {
            None => false,
            Some(bv) => parse_bool(bv, "IntervalSpec::left_open")?,
        };
        let right_open = match obj_get(entries, "right_open") {
            None => false,
            Some(bv) => parse_bool(bv, "IntervalSpec::right_open")?,
        };
        Ok(IntervalSpec {
            left,
            right,
            left_open,
            right_open,
        })
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "IntervalSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl PolySpec {
    fn from_iter_json_trusted_unique(root: &IterJsonValue) -> Result<Self, String> {
        enum Op<'a> {
            Enter(&'a IterJsonValue),
            BuildAdd,
            BuildSub,
            BuildMul,
        }
        let mut ops = vec![Op::Enter(root)];
        let mut vals: Vec<PolySpec> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => {
                    let entries = obj_entries(node, "PolySpec")?;
                    match obj_req_str(entries, "kind", "PolySpec")? {
                        "const" => {
                            let val = RationalSpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "value",
                                "PolySpec::Const",
                            )?)?;
                            vals.push(PolySpec::Const { value: val });
                        }
                        "var" => {
                            let id = parse_usize(
                                obj_req(entries, "id", "PolySpec::Var")?,
                                "PolySpec::Var::id",
                            )?;
                            vals.push(PolySpec::Var { id });
                        }
                        "add" => {
                            let lhs = obj_req(entries, "lhs", "PolySpec::Add")?;
                            let rhs = obj_req(entries, "rhs", "PolySpec::Add")?;
                            ops.push(Op::BuildAdd);
                            ops.push(Op::Enter(rhs));
                            ops.push(Op::Enter(lhs));
                        }
                        "sub" => {
                            let lhs = obj_req(entries, "lhs", "PolySpec::Sub")?;
                            let rhs = obj_req(entries, "rhs", "PolySpec::Sub")?;
                            ops.push(Op::BuildSub);
                            ops.push(Op::Enter(rhs));
                            ops.push(Op::Enter(lhs));
                        }
                        "mul" => {
                            let lhs = obj_req(entries, "lhs", "PolySpec::Mul")?;
                            let rhs = obj_req(entries, "rhs", "PolySpec::Mul")?;
                            ops.push(Op::BuildMul);
                            ops.push(Op::Enter(rhs));
                            ops.push(Op::Enter(lhs));
                        }
                        other => {
                            return Err(format!(
                                "unknown PolySpec kind `{}`",
                                format_bounded_snippet(other)
                            ));
                        }
                    }
                }
                Op::BuildAdd => {
                    let rhs = Box::new(vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                    let lhs = Box::new(vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                    vals.push(PolySpec::Add { lhs, rhs });
                }
                Op::BuildSub => {
                    let rhs = Box::new(vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                    let lhs = Box::new(vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                    vals.push(PolySpec::Sub { lhs, rhs });
                }
                Op::BuildMul => {
                    let rhs = Box::new(vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                    let lhs = Box::new(vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                    vals.push(PolySpec::Mul { lhs, rhs });
                }
            }
        }
        vals.pop()
            .ok_or_else(|| "empty PolySpec decode output".to_string())
    }

    pub fn from_iter_json(root: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(root, "PolySpec")?;
        Self::from_iter_json_trusted_unique(root)
    }
}

impl CoreFormulaSpec {
    fn from_iter_json_trusted_unique(root: &IterJsonValue) -> Result<Self, String> {
        enum Op<'a> {
            Enter(&'a IterJsonValue),
            BuildNeg,
            BuildConj,
            BuildDisj,
            BuildPrev(IntervalSpec),
            BuildOnce(IntervalSpec),
            BuildSince(IntervalSpec),
            BuildNext(IntervalSpec),
            BuildEventually(IntervalSpec),
            BuildUntil(IntervalSpec),
            BuildExAdom,
            BuildExR,
        }
        let mut ops = vec![Op::Enter(root)];
        let mut vals: Vec<CoreFormulaSpec> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => {
                    let entries = obj_entries(node, "CoreFormulaSpec")?;
                    match obj_req_str(entries, "kind", "CoreFormulaSpec")? {
                        "atom" => {
                            let op = CmpOpSpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "op",
                                "CoreFormulaSpec::Atom",
                            )?)?;
                            let lhs = PolySpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "lhs",
                                "CoreFormulaSpec::Atom",
                            )?)?;
                            let rhs = PolySpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "rhs",
                                "CoreFormulaSpec::Atom",
                            )?)?;
                            vals.push(CoreFormulaSpec::Atom { op, lhs, rhs });
                        }
                        "rel" => {
                            let rel =
                                obj_req_str(entries, "rel", "CoreFormulaSpec::Rel")?.to_owned();
                            let args = match obj_get(entries, "args") {
                                None => Vec::new(),
                                Some(av) => parse_var_id_vec(av, "CoreFormulaSpec::Rel::args")?,
                            };
                            vals.push(CoreFormulaSpec::Rel { rel, args });
                        }
                        "tp" => {
                            let var = parse_usize(
                                obj_req(entries, "var", "CoreFormulaSpec::Tp")?,
                                "CoreFormulaSpec::Tp::var",
                            )?;
                            vals.push(CoreFormulaSpec::Tp { var });
                        }
                        "neg" => {
                            let inner = obj_req(entries, "inner", "CoreFormulaSpec::Neg")?;
                            ops.push(Op::BuildNeg);
                            ops.push(Op::Enter(inner));
                        }
                        "conj" => {
                            let lhs = obj_req(entries, "lhs", "CoreFormulaSpec::Conj")?;
                            let rhs = obj_req(entries, "rhs", "CoreFormulaSpec::Conj")?;
                            ops.push(Op::BuildConj);
                            ops.push(Op::Enter(rhs));
                            ops.push(Op::Enter(lhs));
                        }
                        "disj" => {
                            let lhs = obj_req(entries, "lhs", "CoreFormulaSpec::Disj")?;
                            let rhs = obj_req(entries, "rhs", "CoreFormulaSpec::Disj")?;
                            ops.push(Op::BuildDisj);
                            ops.push(Op::Enter(rhs));
                            ops.push(Op::Enter(lhs));
                        }
                        "prev" => {
                            let interval = IntervalSpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "interval",
                                "CoreFormulaSpec::Prev",
                            )?)?;
                            let inner = obj_req(entries, "inner", "CoreFormulaSpec::Prev")?;
                            ops.push(Op::BuildPrev(interval));
                            ops.push(Op::Enter(inner));
                        }
                        "once" => {
                            let interval = IntervalSpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "interval",
                                "CoreFormulaSpec::Once",
                            )?)?;
                            let inner = obj_req(entries, "inner", "CoreFormulaSpec::Once")?;
                            ops.push(Op::BuildOnce(interval));
                            ops.push(Op::Enter(inner));
                        }
                        "since" => {
                            let interval = IntervalSpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "interval",
                                "CoreFormulaSpec::Since",
                            )?)?;
                            let lhs = obj_req(entries, "lhs", "CoreFormulaSpec::Since")?;
                            let rhs = obj_req(entries, "rhs", "CoreFormulaSpec::Since")?;
                            ops.push(Op::BuildSince(interval));
                            ops.push(Op::Enter(rhs));
                            ops.push(Op::Enter(lhs));
                        }
                        "next" => {
                            let interval = IntervalSpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "interval",
                                "CoreFormulaSpec::Next",
                            )?)?;
                            let inner = obj_req(entries, "inner", "CoreFormulaSpec::Next")?;
                            ops.push(Op::BuildNext(interval));
                            ops.push(Op::Enter(inner));
                        }
                        "eventually" => {
                            let interval = IntervalSpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "interval",
                                "CoreFormulaSpec::Eventually",
                            )?)?;
                            let inner = obj_req(entries, "inner", "CoreFormulaSpec::Eventually")?;
                            ops.push(Op::BuildEventually(interval));
                            ops.push(Op::Enter(inner));
                        }
                        "until" => {
                            let interval = IntervalSpec::from_iter_json_trusted_unique(obj_req(
                                entries,
                                "interval",
                                "CoreFormulaSpec::Until",
                            )?)?;
                            let lhs = obj_req(entries, "lhs", "CoreFormulaSpec::Until")?;
                            let rhs = obj_req(entries, "rhs", "CoreFormulaSpec::Until")?;
                            ops.push(Op::BuildUntil(interval));
                            ops.push(Op::Enter(rhs));
                            ops.push(Op::Enter(lhs));
                        }
                        "ex_adom" => {
                            let inner = obj_req(entries, "inner", "CoreFormulaSpec::ExAdom")?;
                            ops.push(Op::BuildExAdom);
                            ops.push(Op::Enter(inner));
                        }
                        "ex_r" => {
                            let inner = obj_req(entries, "inner", "CoreFormulaSpec::ExR")?;
                            ops.push(Op::BuildExR);
                            ops.push(Op::Enter(inner));
                        }
                        other => {
                            return Err(format!(
                                "unknown CoreFormulaSpec kind `{}`",
                                format_bounded_snippet(other)
                            ));
                        }
                    }
                }
                Op::BuildNeg => {
                    let inner = Box::new(vals.pop().ok_or_else(|| "missing inner".to_string())?);
                    vals.push(CoreFormulaSpec::Neg { inner });
                }
                Op::BuildConj => {
                    let rhs = Box::new(vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                    let lhs = Box::new(vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                    vals.push(CoreFormulaSpec::Conj { lhs, rhs });
                }
                Op::BuildDisj => {
                    let rhs = Box::new(vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                    let lhs = Box::new(vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                    vals.push(CoreFormulaSpec::Disj { lhs, rhs });
                }
                Op::BuildPrev(interval) => {
                    let inner = Box::new(vals.pop().ok_or_else(|| "missing inner".to_string())?);
                    vals.push(CoreFormulaSpec::Prev { interval, inner });
                }
                Op::BuildOnce(interval) => {
                    let inner = Box::new(vals.pop().ok_or_else(|| "missing inner".to_string())?);
                    vals.push(CoreFormulaSpec::Once { interval, inner });
                }
                Op::BuildSince(interval) => {
                    let rhs = Box::new(vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                    let lhs = Box::new(vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                    vals.push(CoreFormulaSpec::Since { interval, lhs, rhs });
                }
                Op::BuildNext(interval) => {
                    let inner = Box::new(vals.pop().ok_or_else(|| "missing inner".to_string())?);
                    vals.push(CoreFormulaSpec::Next { interval, inner });
                }
                Op::BuildEventually(interval) => {
                    let inner = Box::new(vals.pop().ok_or_else(|| "missing inner".to_string())?);
                    vals.push(CoreFormulaSpec::Eventually { interval, inner });
                }
                Op::BuildUntil(interval) => {
                    let rhs = Box::new(vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                    let lhs = Box::new(vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                    vals.push(CoreFormulaSpec::Until { interval, lhs, rhs });
                }
                Op::BuildExAdom => {
                    let inner = Box::new(vals.pop().ok_or_else(|| "missing inner".to_string())?);
                    vals.push(CoreFormulaSpec::ExAdom { inner });
                }
                Op::BuildExR => {
                    let inner = Box::new(vals.pop().ok_or_else(|| "missing inner".to_string())?);
                    vals.push(CoreFormulaSpec::ExR { inner });
                }
            }
        }
        vals.pop()
            .ok_or_else(|| "empty CoreFormulaSpec decode output".to_string())
    }

    pub fn from_iter_json(root: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(root, "CoreFormulaSpec")?;
        Self::from_iter_json_trusted_unique(root)
    }
}

impl TraceEventSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "TraceEventSpec")?;
        let ts = RationalSpec::from_iter_json_trusted_unique(obj_req(
            entries,
            "ts",
            "TraceEventSpec",
        )?)?;
        let mut relations = BTreeMap::new();
        if let Some(rel_val) = obj_get(entries, "relations") {
            let rel_map = obj_entries(rel_val, "TraceEventSpec::relations")?;
            for (rel_name, tuples_val) in rel_map {
                let raw_tuples = parse_array(tuples_val, "TraceEventSpec::relations tuples")?;
                let mut conv_tuples = Vec::with_capacity(raw_tuples.len());
                for t_val in raw_tuples {
                    let raw_args = parse_array(t_val, "TraceEventSpec tuple")?;
                    let mut conv_args = Vec::with_capacity(raw_args.len());
                    for a in raw_args {
                        conv_args.push(RationalSpec::from_iter_json_trusted_unique(a)?);
                    }
                    conv_tuples.push(conv_args);
                }
                relations.insert(rel_name.clone(), conv_tuples);
            }
        }
        Ok(TraceEventSpec { ts, relations })
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "TraceEventSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl TraceSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "TraceSpec")?;
        let base_idx = match obj_get(entries, "base_idx") {
            None => 0,
            Some(bv) => parse_usize(bv, "TraceSpec::base_idx")?,
        };
        let raw_events = parse_array(
            obj_req(entries, "events", "TraceSpec")?,
            "TraceSpec::events",
        )?;
        let mut events = Vec::with_capacity(raw_events.len());
        for ev in raw_events {
            events.push(TraceEventSpec::from_iter_json_trusted_unique(ev)?);
        }
        Ok(TraceSpec { base_idx, events })
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "TraceSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl TemporalEventSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "TemporalEventSpec")?;
        let ts = RationalSpec::from_iter_json_trusted_unique(obj_req(
            entries,
            "ts",
            "TemporalEventSpec",
        )?)?;
        let theta = parse_bool(
            obj_req(entries, "theta", "TemporalEventSpec")?,
            "TemporalEventSpec::theta",
        )?;
        let eta = parse_bool(
            obj_req(entries, "eta", "TemporalEventSpec")?,
            "TemporalEventSpec::eta",
        )?;
        Ok(TemporalEventSpec { ts, theta, eta })
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "TemporalEventSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl TemporalTraceSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "TemporalTraceSpec")?;
        let raw_events = parse_array(
            obj_req(entries, "events", "TemporalTraceSpec")?,
            "TemporalTraceSpec::events",
        )?;
        let mut events = Vec::with_capacity(raw_events.len());
        for ev in raw_events {
            events.push(TemporalEventSpec::from_iter_json_trusted_unique(ev)?);
        }
        Ok(TemporalTraceSpec { events })
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "TemporalTraceSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl TimeUnitSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        match parse_str(v, "TimeUnitSpec")? {
            "seconds" => Ok(TimeUnitSpec::Seconds),
            "minutes" => Ok(TimeUnitSpec::Minutes),
            "hours" => Ok(TimeUnitSpec::Hours),
            "days" => Ok(TimeUnitSpec::Days),
            other => Err(format!(
                "unknown time unit `{}`",
                format_bounded_snippet(other)
            )),
        }
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "TimeUnitSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl WindowSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "WindowSpec")?;
        let amount = parse_i64(
            obj_req(entries, "amount", "WindowSpec")?,
            "WindowSpec::amount",
        )?;
        let unit = match obj_get(entries, "unit") {
            None => default_seconds(),
            Some(uv) => TimeUnitSpec::from_iter_json_trusted_unique(uv)?,
        };
        Ok(WindowSpec { amount, unit })
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "WindowSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl IdentitySpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "IdentitySpec")?;
        let namespace = match obj_get(entries, "namespace") {
            None => Vec::new(),
            Some(nv) => parse_string_vec(nv, "IdentitySpec::namespace")?,
        };
        let action = obj_req_str(entries, "action", "IdentitySpec")?.to_owned();
        let kind = obj_req_str(entries, "kind", "IdentitySpec")?.to_owned();
        Ok(IdentitySpec {
            namespace,
            action,
            kind,
        })
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "IdentitySpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl DogwoodValueSpec {
    fn from_iter_json_trusted_unique(root: &IterJsonValue) -> Result<Self, String> {
        enum Op<'a> {
            Enter(&'a IterJsonValue),
            BuildArray(usize),
            BuildObj(Vec<String>),
        }
        let mut ops = vec![Op::Enter(root)];
        let mut vals: Vec<DogwoodValueSpec> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => {
                    let entries = obj_entries(node, "DogwoodValueSpec")?;
                    match obj_req_str(entries, "type", "DogwoodValueSpec")? {
                        "null" => vals.push(DogwoodValueSpec::Null),
                        "bool" => vals.push(DogwoodValueSpec::Bool {
                            value: parse_bool(
                                obj_req(entries, "value", "DogwoodValueSpec::Bool")?,
                                "DogwoodValueSpec::Bool::value",
                            )?,
                        }),
                        "int" => vals.push(DogwoodValueSpec::Int {
                            value: parse_i64(
                                obj_req(entries, "value", "DogwoodValueSpec::Int")?,
                                "DogwoodValueSpec::Int::value",
                            )?,
                        }),
                        "decimal" => vals.push(DogwoodValueSpec::Decimal {
                            raw: obj_req_str(entries, "raw", "DogwoodValueSpec::Decimal")?
                                .to_owned(),
                        }),
                        "str" => vals.push(DogwoodValueSpec::Str {
                            value: obj_req_str(entries, "value", "DogwoodValueSpec::Str")?
                                .to_owned(),
                        }),
                        "entity" => vals.push(DogwoodValueSpec::Entity {
                            ty: obj_req_str(entries, "ty", "DogwoodValueSpec::Entity")?
                                .to_owned(),
                            id: obj_req_str(entries, "id", "DogwoodValueSpec::Entity")?
                                .to_owned(),
                        }),
                        "array" => {
                            let items = parse_array(
                                obj_req(entries, "items", "DogwoodValueSpec::Array")?,
                                "DogwoodValueSpec::Array::items",
                            )?;
                            ops.push(Op::BuildArray(items.len()));
                            for it in items.iter().rev() {
                                ops.push(Op::Enter(it));
                            }
                        }
                        "obj" => {
                            let fields_arr = parse_array(
                                obj_req(entries, "fields", "DogwoodValueSpec::Obj")?,
                                "DogwoodValueSpec::Obj::fields",
                            )?;
                            let mut keys = Vec::with_capacity(fields_arr.len());
                            let mut child_vals = Vec::with_capacity(fields_arr.len());
                            for pair_v in fields_arr {
                                let (k_v, val_v) = parse_pair(pair_v, "DogwoodValueSpec::Obj field")?;
                                keys.push(parse_str(k_v, "DogwoodValueSpec::Obj field key")?.to_owned());
                                child_vals.push(val_v);
                            }
                            ops.push(Op::BuildObj(keys));
                            for val_v in child_vals.into_iter().rev() {
                                ops.push(Op::Enter(val_v));
                            }
                        }
                        other => {
                            return Err(format!(
                                "unknown DogwoodValueSpec type `{}`",
                                format_bounded_snippet(other)
                            ));
                        }
                    }
                }
                Op::BuildArray(n) => {
                    let start = vals.len() - n;
                    let items: Vec<DogwoodValueSpec> = vals.drain(start..).collect();
                    vals.push(DogwoodValueSpec::Array { items });
                }
                Op::BuildObj(keys) => {
                    let start = vals.len() - keys.len();
                    let fields: Vec<(String, DogwoodValueSpec)> =
                        keys.into_iter().zip(vals.drain(start..)).collect();
                    vals.push(DogwoodValueSpec::Obj { fields });
                }
            }
        }
        vals.pop()
            .ok_or_else(|| "empty DogwoodValueSpec decode output".to_string())
    }

    pub fn from_iter_json(root: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(root, "DogwoodValueSpec")?;
        Self::from_iter_json_trusted_unique(root)
    }
}

impl DogwoodArithSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        match parse_str(v, "DogwoodArithSpec")? {
            "add" => Ok(DogwoodArithSpec::Add),
            "sub" => Ok(DogwoodArithSpec::Sub),
            "mul" => Ok(DogwoodArithSpec::Mul),
            other => Err(format!(
                "unknown DogwoodArithSpec `{}`",
                format_bounded_snippet(other)
            )),
        }
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "DogwoodArithSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl DogwoodAggSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "DogwoodAggSpec")?;
        match obj_req_str(entries, "kind", "DogwoodAggSpec")? {
            "sum" => Ok(DogwoodAggSpec::Sum {
                column: obj_req_str(entries, "column", "DogwoodAggSpec::Sum")?.to_owned(),
            }),
            "count" => Ok(DogwoodAggSpec::Count),
            other => Err(format!(
                "unknown DogwoodAggSpec kind `{}`",
                format_bounded_snippet(other)
            )),
        }
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "DogwoodAggSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

enum DwAstDecOp<'a> {
    EnterTerm(&'a IterJsonValue),
    EnterFormula(&'a IterJsonValue),
    BuildTermArray(usize),
    BuildTermArith(DogwoodArithSpec),
    BuildTermAgg(DogwoodAggSpec, Vec<String>),
    BuildPred(IdentitySpec, Vec<String>),
    BuildAnd,
    BuildOr,
    BuildNot,
    BuildFormerly(WindowSpec),
    BuildPrevious(WindowSpec),
    BuildSince(WindowSpec),
    BuildExists(String),
    BuildComparison(CmpOpSpec),
}

fn decode_dw_ast_iter(
    start: DwAstDecOp<'_>,
) -> Result<(Option<DogwoodTermSpec>, Option<DogwoodFormulaSpec>), String> {
    let mut ops = vec![start];
    let mut term_vals: Vec<DogwoodTermSpec> = Vec::new();
    let mut formula_vals: Vec<DogwoodFormulaSpec> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            DwAstDecOp::EnterTerm(tv) => {
                let entries = obj_entries(tv, "DogwoodTermSpec")?;
                match obj_req_str(entries, "kind", "DogwoodTermSpec")? {
                    "var" => term_vals.push(DogwoodTermSpec::Var {
                        name: obj_req_str(entries, "name", "DogwoodTermSpec::Var")?.to_owned(),
                    }),
                    "lit" => term_vals.push(DogwoodTermSpec::Lit {
                        value: DogwoodValueSpec::from_iter_json_trusted_unique(obj_req(
                            entries,
                            "value",
                            "DogwoodTermSpec::Lit",
                        )?)?,
                    }),
                    "wildcard" => term_vals.push(DogwoodTermSpec::Wildcard),
                    "array" => {
                        let items = parse_array(
                            obj_req(entries, "items", "DogwoodTermSpec::Array")?,
                            "DogwoodTermSpec::Array::items",
                        )?;
                        ops.push(DwAstDecOp::BuildTermArray(items.len()));
                        for it in items.iter().rev() {
                            ops.push(DwAstDecOp::EnterTerm(it));
                        }
                    }
                    "context_field" => term_vals.push(DogwoodTermSpec::ContextField {
                        path: parse_nonempty_string_vec(
                            obj_req(entries, "path", "DogwoodTermSpec::ContextField")?,
                            "DogwoodTermSpec::ContextField::path",
                        )?,
                    }),
                    "scope_field" => term_vals.push(DogwoodTermSpec::ScopeField {
                        path: parse_nonempty_string_vec(
                            obj_req(entries, "path", "DogwoodTermSpec::ScopeField")?,
                            "DogwoodTermSpec::ScopeField::path",
                        )?,
                    }),
                    "arith" => {
                        let aop = DogwoodArithSpec::from_iter_json_trusted_unique(obj_req(
                            entries,
                            "op",
                            "DogwoodTermSpec::Arith",
                        )?)?;
                        let lhs = obj_req(entries, "lhs", "DogwoodTermSpec::Arith")?;
                        let rhs = obj_req(entries, "rhs", "DogwoodTermSpec::Arith")?;
                        ops.push(DwAstDecOp::BuildTermArith(aop));
                        ops.push(DwAstDecOp::EnterTerm(rhs));
                        ops.push(DwAstDecOp::EnterTerm(lhs));
                    }
                    "agg" => {
                        let agg = DogwoodAggSpec::from_iter_json_trusted_unique(obj_req(
                            entries,
                            "agg",
                            "DogwoodTermSpec::Agg",
                        )?)?;
                        let for_vars = match obj_get(entries, "for_vars") {
                            None => Vec::new(),
                            Some(fv) => parse_string_vec(fv, "DogwoodTermSpec::Agg::for_vars")?,
                        };
                        let body = obj_req(entries, "body", "DogwoodTermSpec::Agg")?;
                        ops.push(DwAstDecOp::BuildTermAgg(agg, for_vars));
                        ops.push(DwAstDecOp::EnterFormula(body));
                    }
                    other => {
                        return Err(format!(
                            "unknown DogwoodTermSpec kind `{}`",
                            format_bounded_snippet(other)
                        ));
                    }
                }
            }
            DwAstDecOp::EnterFormula(fv) => {
                let entries = obj_entries(fv, "DogwoodFormulaSpec")?;
                match obj_req_str(entries, "kind", "DogwoodFormulaSpec")? {
                    "predicate" => {
                        let identity = IdentitySpec::from_iter_json_trusted_unique(obj_req(
                            entries,
                            "identity",
                            "DogwoodFormulaSpec::Predicate",
                        )?)?;
                        let mut keys = Vec::new();
                        let mut arg_terms = Vec::new();
                        if let Some(av) = obj_get(entries, "args") {
                            let arr = parse_array(av, "DogwoodFormulaSpec::Predicate::args")?;
                            keys.reserve(arr.len());
                            arg_terms.reserve(arr.len());
                            for pair_v in arr {
                                let (k_v, t_v) =
                                    parse_pair(pair_v, "DogwoodFormulaSpec::Predicate arg")?;
                                keys.push(
                                    parse_str(k_v, "DogwoodFormulaSpec::Predicate arg key")?
                                        .to_owned(),
                                );
                                arg_terms.push(t_v);
                            }
                        }
                        ops.push(DwAstDecOp::BuildPred(identity, keys));
                        for t_v in arg_terms.into_iter().rev() {
                            ops.push(DwAstDecOp::EnterTerm(t_v));
                        }
                    }
                    "tp" => formula_vals.push(DogwoodFormulaSpec::Tp {
                        name: obj_req_str(entries, "name", "DogwoodFormulaSpec::Tp")?.to_owned(),
                    }),
                    "and" => {
                        let lhs = obj_req(entries, "lhs", "DogwoodFormulaSpec::And")?;
                        let rhs = obj_req(entries, "rhs", "DogwoodFormulaSpec::And")?;
                        ops.push(DwAstDecOp::BuildAnd);
                        ops.push(DwAstDecOp::EnterFormula(rhs));
                        ops.push(DwAstDecOp::EnterFormula(lhs));
                    }
                    "or" => {
                        let lhs = obj_req(entries, "lhs", "DogwoodFormulaSpec::Or")?;
                        let rhs = obj_req(entries, "rhs", "DogwoodFormulaSpec::Or")?;
                        ops.push(DwAstDecOp::BuildOr);
                        ops.push(DwAstDecOp::EnterFormula(rhs));
                        ops.push(DwAstDecOp::EnterFormula(lhs));
                    }
                    "not" => {
                        let inner = obj_req(entries, "inner", "DogwoodFormulaSpec::Not")?;
                        ops.push(DwAstDecOp::BuildNot);
                        ops.push(DwAstDecOp::EnterFormula(inner));
                    }
                    "formerly" => {
                        let window = WindowSpec::from_iter_json_trusted_unique(obj_req(
                            entries,
                            "window",
                            "DogwoodFormulaSpec::Formerly",
                        )?)?;
                        let inner = obj_req(entries, "inner", "DogwoodFormulaSpec::Formerly")?;
                        ops.push(DwAstDecOp::BuildFormerly(window));
                        ops.push(DwAstDecOp::EnterFormula(inner));
                    }
                    "previous" => {
                        let window = WindowSpec::from_iter_json_trusted_unique(obj_req(
                            entries,
                            "window",
                            "DogwoodFormulaSpec::Previous",
                        )?)?;
                        let inner = obj_req(entries, "inner", "DogwoodFormulaSpec::Previous")?;
                        ops.push(DwAstDecOp::BuildPrevious(window));
                        ops.push(DwAstDecOp::EnterFormula(inner));
                    }
                    "since" => {
                        let window = WindowSpec::from_iter_json_trusted_unique(obj_req(
                            entries,
                            "window",
                            "DogwoodFormulaSpec::Since",
                        )?)?;
                        let lhs = obj_req(entries, "lhs", "DogwoodFormulaSpec::Since")?;
                        let rhs = obj_req(entries, "rhs", "DogwoodFormulaSpec::Since")?;
                        ops.push(DwAstDecOp::BuildSince(window));
                        ops.push(DwAstDecOp::EnterFormula(rhs));
                        ops.push(DwAstDecOp::EnterFormula(lhs));
                    }
                    "exists" => {
                        let var = obj_req_str(entries, "var", "DogwoodFormulaSpec::Exists")?
                            .to_owned();
                        let inner = obj_req(entries, "inner", "DogwoodFormulaSpec::Exists")?;
                        ops.push(DwAstDecOp::BuildExists(var));
                        ops.push(DwAstDecOp::EnterFormula(inner));
                    }
                    "comparison" => {
                        let cop = CmpOpSpec::from_iter_json_trusted_unique(obj_req(
                            entries,
                            "op",
                            "DogwoodFormulaSpec::Comparison",
                        )?)?;
                        let lhs = obj_req(entries, "lhs", "DogwoodFormulaSpec::Comparison")?;
                        let rhs = obj_req(entries, "rhs", "DogwoodFormulaSpec::Comparison")?;
                        ops.push(DwAstDecOp::BuildComparison(cop));
                        ops.push(DwAstDecOp::EnterTerm(rhs));
                        ops.push(DwAstDecOp::EnterTerm(lhs));
                    }
                    other => {
                        return Err(format!(
                            "unknown DogwoodFormulaSpec kind `{}`",
                            format_bounded_snippet(other)
                        ));
                    }
                }
            }
            DwAstDecOp::BuildTermArray(n) => {
                let start = term_vals.len() - n;
                let items: Vec<DogwoodTermSpec> = term_vals.drain(start..).collect();
                term_vals.push(DogwoodTermSpec::Array { items });
            }
            DwAstDecOp::BuildTermArith(op) => {
                let rhs = Box::new(term_vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                let lhs = Box::new(term_vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                term_vals.push(DogwoodTermSpec::Arith { op, lhs, rhs });
            }
            DwAstDecOp::BuildTermAgg(agg, for_vars) => {
                let body = Box::new(formula_vals.pop().ok_or_else(|| "missing body".to_string())?);
                term_vals.push(DogwoodTermSpec::Agg {
                    agg,
                    for_vars,
                    body,
                });
            }
            DwAstDecOp::BuildPred(identity, keys) => {
                let start = term_vals.len() - keys.len();
                let args: Vec<(String, DogwoodTermSpec)> =
                    keys.into_iter().zip(term_vals.drain(start..)).collect();
                formula_vals.push(DogwoodFormulaSpec::Predicate { identity, args });
            }
            DwAstDecOp::BuildAnd => {
                let rhs = Box::new(formula_vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                let lhs = Box::new(formula_vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                formula_vals.push(DogwoodFormulaSpec::And { lhs, rhs });
            }
            DwAstDecOp::BuildOr => {
                let rhs = Box::new(formula_vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                let lhs = Box::new(formula_vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                formula_vals.push(DogwoodFormulaSpec::Or { lhs, rhs });
            }
            DwAstDecOp::BuildNot => {
                let inner = Box::new(formula_vals.pop().ok_or_else(|| "missing inner".to_string())?);
                formula_vals.push(DogwoodFormulaSpec::Not { inner });
            }
            DwAstDecOp::BuildFormerly(window) => {
                let inner = Box::new(formula_vals.pop().ok_or_else(|| "missing inner".to_string())?);
                formula_vals.push(DogwoodFormulaSpec::Formerly { window, inner });
            }
            DwAstDecOp::BuildPrevious(window) => {
                let inner = Box::new(formula_vals.pop().ok_or_else(|| "missing inner".to_string())?);
                formula_vals.push(DogwoodFormulaSpec::Previous { window, inner });
            }
            DwAstDecOp::BuildSince(window) => {
                let rhs = Box::new(formula_vals.pop().ok_or_else(|| "missing rhs".to_string())?);
                let lhs = Box::new(formula_vals.pop().ok_or_else(|| "missing lhs".to_string())?);
                formula_vals.push(DogwoodFormulaSpec::Since { window, lhs, rhs });
            }
            DwAstDecOp::BuildExists(var) => {
                let inner = Box::new(formula_vals.pop().ok_or_else(|| "missing inner".to_string())?);
                formula_vals.push(DogwoodFormulaSpec::Exists { var, inner });
            }
            DwAstDecOp::BuildComparison(op) => {
                let rhs = term_vals.pop().ok_or_else(|| "missing rhs".to_string())?;
                let lhs = term_vals.pop().ok_or_else(|| "missing lhs".to_string())?;
                formula_vals.push(DogwoodFormulaSpec::Comparison { op, lhs, rhs });
            }
        }
    }
    Ok((term_vals.pop(), formula_vals.pop()))
}

impl DogwoodTermSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let (t, _) = decode_dw_ast_iter(DwAstDecOp::EnterTerm(v))?;
        t.ok_or_else(|| "empty DogwoodTermSpec decode output".to_string())
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "DogwoodTermSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl DogwoodFormulaSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let (_, f) = decode_dw_ast_iter(DwAstDecOp::EnterFormula(v))?;
        f.ok_or_else(|| "empty DogwoodFormulaSpec decode output".to_string())
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "DogwoodFormulaSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl DogwoodLeafSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "DogwoodLeafSpec")?;
        let id = obj_req_str(entries, "id", "DogwoodLeafSpec")?.to_owned();
        let formula = DogwoodFormulaSpec::from_iter_json_trusted_unique(obj_req(
            entries,
            "formula",
            "DogwoodLeafSpec",
        )?)?;
        Ok(DogwoodLeafSpec { id, formula })
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "DogwoodLeafSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl DogwoodPolicyFileSpec {
    pub fn validate_unique_leaf_ids(&self) -> Result<(), String> {
        let mut seen_ids: BTreeMap<&str, usize> = BTreeMap::new();
        for (idx, leaf) in self.leaves.iter().enumerate() {
            if let Some(&first_idx) = seen_ids.get(leaf.id.as_str()) {
                return Err(format!(
                    "duplicate leaf id `{}` at indices {} and {}",
                    format_bounded_snippet(&leaf.id),
                    first_idx,
                    idx
                ));
            }
            seen_ids.insert(leaf.id.as_str(), idx);
        }
        Ok(())
    }

    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "DogwoodPolicyFileSpec")?;
        let partition_keys = match obj_get(entries, "partition_keys") {
            None => Vec::new(),
            Some(pv) => {
                let arr = parse_array(pv, "DogwoodPolicyFileSpec::partition_keys")?;
                let mut out = Vec::with_capacity(arr.len());
                for item in arr {
                    out.push(parse_nonempty_string_vec(
                        item,
                        "DogwoodPolicyFileSpec::partition_keys item",
                    )?);
                }
                out
            }
        };
        let raw_leaves = parse_array(
            obj_req(entries, "leaves", "DogwoodPolicyFileSpec")?,
            "DogwoodPolicyFileSpec::leaves",
        )?;
        let mut leaves = Vec::with_capacity(raw_leaves.len());
        for lf in raw_leaves {
            leaves.push(DogwoodLeafSpec::from_iter_json_trusted_unique(lf)?);
        }
        let spec = DogwoodPolicyFileSpec {
            partition_keys,
            leaves,
        };
        spec.validate_unique_leaf_ids()?;
        Ok(spec)
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "DogwoodPolicyFileSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

impl DogwoodEventSpec {
    fn from_iter_json_trusted_unique(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "DogwoodEventSpec")?;
        let ts = parse_i64(obj_req(entries, "ts", "DogwoodEventSpec")?, "DogwoodEventSpec::ts")?;
        let identity = IdentitySpec::from_iter_json_trusted_unique(obj_req(
            entries,
            "identity",
            "DogwoodEventSpec",
        )?)?;
        let fields = match obj_get(entries, "fields") {
            None => Vec::new(),
            Some(fv) => {
                let arr = parse_array(fv, "DogwoodEventSpec::fields")?;
                let mut out = Vec::with_capacity(arr.len());
                for pair_v in arr {
                    let (k_v, val_v) = parse_pair(pair_v, "DogwoodEventSpec::fields item")?;
                    let key = parse_str(k_v, "DogwoodEventSpec::fields key")?.to_owned();
                    let val = DogwoodValueSpec::from_iter_json_trusted_unique(val_v)?;
                    out.push((key, val));
                }
                out
            }
        };
        let context_values = match obj_get(entries, "context_values") {
            None => Vec::new(),
            Some(cv) => {
                let arr = parse_array(cv, "DogwoodEventSpec::context_values")?;
                let mut out = Vec::with_capacity(arr.len());
                for pair_v in arr {
                    let (k_v, val_v) = parse_pair(pair_v, "DogwoodEventSpec::context_values item")?;
                    let key =
                        parse_nonempty_string_vec(k_v, "DogwoodEventSpec::context_values path")?;
                    let val = DogwoodValueSpec::from_iter_json_trusted_unique(val_v)?;
                    out.push((key, val));
                }
                out
            }
        };
        let scope_values = match obj_get(entries, "scope_values") {
            None => Vec::new(),
            Some(sv) => {
                let arr = parse_array(sv, "DogwoodEventSpec::scope_values")?;
                let mut out = Vec::with_capacity(arr.len());
                for pair_v in arr {
                    let (k_v, val_v) = parse_pair(pair_v, "DogwoodEventSpec::scope_values item")?;
                    let key =
                        parse_nonempty_string_vec(k_v, "DogwoodEventSpec::scope_values path")?;
                    let val = DogwoodValueSpec::from_iter_json_trusted_unique(val_v)?;
                    out.push((key, val));
                }
                out
            }
        };
        Ok(DogwoodEventSpec {
            ts,
            identity,
            fields,
            context_values,
            scope_values,
        })
    }

    pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
        validate_iter_json_tree(v, "DogwoodEventSpec")?;
        Self::from_iter_json_trusted_unique(v)
    }
}

pub fn parse_core_formula_str(raw: &str) -> Result<CoreFormulaSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "CoreFormulaSpec")?;
    CoreFormulaSpec::from_iter_json_trusted_unique(&val)
}

pub fn parse_interval_spec_str(raw: &str) -> Result<IntervalSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "IntervalSpec")?;
    IntervalSpec::from_iter_json_trusted_unique(&val)
}

pub fn parse_env_specs_str(raw: &str) -> Result<Vec<RationalSpec>, String> {
    let val = IterJsonValue::parse_unique(raw, "--env")?;
    let items = parse_array(&val, "--env")?;
    let mut out = Vec::with_capacity(items.len());
    for it in items {
        out.push(RationalSpec::from_iter_json_trusted_unique(it)?);
    }
    Ok(out)
}

pub fn parse_dogwood_policy_str(raw: &str) -> Result<DogwoodPolicyFileSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "DogwoodPolicyFileSpec")?;
    DogwoodPolicyFileSpec::from_iter_json_trusted_unique(&val)
}

// ---------------------------------------------------------------------------
// Bounded iterative `serde::Deserialize` seed + symmetric AST depth <= 64
// ---------------------------------------------------------------------------

const MAX_SERDE_CONTAINER_DEPTH: usize = 256;

struct BoundedIterJsonSeed {
    depth: usize,
    max_depth: usize,
}

impl BoundedIterJsonSeed {
    fn new(max_depth: usize) -> Self {
        Self { depth: 0, max_depth }
    }

    fn checked_next_depth<E: serde::de::Error>(&self) -> Result<usize, E> {
        if self.depth >= self.max_depth {
            return Err(serde::de::Error::custom(format!(
                "nesting depth exceeds safe serde::Deserializer container limit ({})",
                self.max_depth
            )));
        }
        Ok(self.depth + 1)
    }
}

impl<'de> serde::de::DeserializeSeed<'de> for BoundedIterJsonSeed {
    type Value = IterJsonValue;

    fn deserialize<D: serde::Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> serde::de::Visitor<'de> for BoundedIterJsonSeed {
    type Value = IterJsonValue;

    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("a bounded JSON value")
    }

    fn visit_bool<E: serde::de::Error>(self, v: bool) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Bool(v))
    }

    fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Number(v.to_string()))
    }

    fn visit_i128<E: serde::de::Error>(self, v: i128) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Number(v.to_string()))
    }

    fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Number(v.to_string()))
    }

    fn visit_u128<E: serde::de::Error>(self, v: u128) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Number(v.to_string()))
    }

    fn visit_f64<E: serde::de::Error>(self, v: f64) -> Result<Self::Value, E> {
        if !v.is_finite() {
            return Err(E::custom("non-finite float literal"));
        }
        let s = v.to_string();
        let tagged = if s.contains('.') || s.contains('e') || s.contains('E') {
            s
        } else {
            format!("{s}.0")
        };
        Ok(IterJsonValue::Number(tagged))
    }

    fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Str(v.to_owned()))
    }

    fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Str(v))
    }

    fn visit_none<E: serde::de::Error>(self) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Null)
    }

    fn visit_some<D: serde::Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> Result<Self::Value, D::Error> {
        let next_depth = self.checked_next_depth()?;
        deserializer.deserialize_any(BoundedIterJsonSeed {
            depth: next_depth,
            max_depth: self.max_depth,
        })
    }

    fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Null)
    }

    fn visit_seq<A: serde::de::SeqAccess<'de>>(
        self,
        mut seq: A,
    ) -> Result<Self::Value, A::Error> {
        let child_depth = self.checked_next_depth()?;
        let mut items = Vec::new();
        while let Some(elem) = seq.next_element_seed(BoundedIterJsonSeed {
            depth: child_depth,
            max_depth: self.max_depth,
        })? {
            items.push(elem);
        }
        Ok(IterJsonValue::Array(items))
    }

    fn visit_map<A: serde::de::MapAccess<'de>>(
        self,
        mut map: A,
    ) -> Result<Self::Value, A::Error> {
        let child_depth = self.checked_next_depth()?;
        let mut seen = std::collections::BTreeSet::new();
        let mut entries = Vec::new();
        while let Some(key) = map.next_key::<String>()? {
            if !seen.insert(key.clone()) {
                return Err(serde::de::Error::custom(format!(
                    "JSON object: duplicate field `{}`",
                    format_bounded_snippet(&key)
                )));
            }
            let val = map.next_value_seed(BoundedIterJsonSeed {
                depth: child_depth,
                max_depth: self.max_depth,
            })?;
            entries.push((key, val));
        }
        Ok(IterJsonValue::Object(entries))
    }
}

fn deserialize_via_bounded_seed<'de, T, D>(
    deserializer: D,
    convert: impl FnOnce(&IterJsonValue) -> Result<T, String>,
) -> Result<T, D::Error>
where
    D: serde::Deserializer<'de>,
{
    use serde::de::DeserializeSeed as _;
    let val = BoundedIterJsonSeed::new(MAX_SERDE_CONTAINER_DEPTH).deserialize(deserializer)?;
    convert(&val).map_err(serde::de::Error::custom)
}

impl<'de> Deserialize<'de> for RationalSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for CmpOpSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for IntervalSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for PolySpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, |val| {
            let spec = Self::from_iter_json_trusted_unique(val)?;
            if spec_depth_exceeds_limit(DepthRoot::Poly(&spec), SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
                return Err(SERDE_DEPTH_ERR.to_string());
            }
            Ok(spec)
        })
    }
}

impl<'de> Deserialize<'de> for CoreFormulaSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, |val| {
            let spec = Self::from_iter_json_trusted_unique(val)?;
            if spec_depth_exceeds_limit(DepthRoot::Core(&spec), SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
                return Err(SERDE_DEPTH_ERR.to_string());
            }
            Ok(spec)
        })
    }
}

impl<'de> Deserialize<'de> for TraceEventSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for TraceSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for TemporalEventSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for TemporalTraceSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for TimeUnitSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for WindowSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for IdentitySpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for DogwoodValueSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, |val| {
            let spec = Self::from_iter_json_trusted_unique(val)?;
            if spec_depth_exceeds_limit(DepthRoot::DwVal(&spec), SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
                return Err(SERDE_DEPTH_ERR.to_string());
            }
            Ok(spec)
        })
    }
}

impl<'de> Deserialize<'de> for DogwoodTermSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, |val| {
            let spec = Self::from_iter_json_trusted_unique(val)?;
            if spec_depth_exceeds_limit(DepthRoot::DwTerm(&spec), SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
                return Err(SERDE_DEPTH_ERR.to_string());
            }
            Ok(spec)
        })
    }
}

impl<'de> Deserialize<'de> for DogwoodArithSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for DogwoodAggSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, Self::from_iter_json_trusted_unique)
    }
}

impl<'de> Deserialize<'de> for DogwoodFormulaSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, |val| {
            let spec = Self::from_iter_json_trusted_unique(val)?;
            if spec_depth_exceeds_limit(
                DepthRoot::DwFormula(&spec),
                SAFE_SERDE_SERIALIZER_MAX_DEPTH,
            ) {
                return Err(SERDE_DEPTH_ERR.to_string());
            }
            Ok(spec)
        })
    }
}

impl<'de> Deserialize<'de> for DogwoodLeafSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, |val| {
            let spec = Self::from_iter_json_trusted_unique(val)?;
            if spec_depth_exceeds_limit(
                DepthRoot::DwFormula(&spec.formula),
                SAFE_SERDE_SERIALIZER_MAX_DEPTH,
            ) {
                return Err(SERDE_DEPTH_ERR.to_string());
            }
            Ok(spec)
        })
    }
}

impl<'de> Deserialize<'de> for DogwoodPolicyFileSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, |val| {
            let spec = Self::from_iter_json_trusted_unique(val)?;
            if spec.leaves.iter().any(|l| {
                spec_depth_exceeds_limit(
                    DepthRoot::DwFormula(&l.formula),
                    SAFE_SERDE_SERIALIZER_MAX_DEPTH,
                )
            }) {
                return Err(SERDE_DEPTH_ERR.to_string());
            }
            Ok(spec)
        })
    }
}

impl<'de> Deserialize<'de> for DogwoodEventSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_via_bounded_seed(deserializer, |val| {
            let spec = Self::from_iter_json_trusted_unique(val)?;
            let too_deep = spec
                .fields
                .iter()
                .map(|(_, v)| v)
                .chain(spec.context_values.iter().map(|(_, v)| v))
                .chain(spec.scope_values.iter().map(|(_, v)| v))
                .any(|v| {
                    spec_depth_exceeds_limit(DepthRoot::DwVal(v), SAFE_SERDE_SERIALIZER_MAX_DEPTH)
                });
            if too_deep {
                return Err(SERDE_DEPTH_ERR.to_string());
            }
            Ok(spec)
        })
    }
}

// ---------------------------------------------------------------------------
// Iterative heap-backed JSON serialization & depth-guarded `serde::Serialize`
// ---------------------------------------------------------------------------

const SAFE_SERDE_SERIALIZER_MAX_DEPTH: usize = 64;
const SERDE_DEPTH_ERR: &str =
    "nesting depth exceeds safe recursive serde::Serializer limit; use write_json / to_json_string";

enum DepthRoot<'a> {
    Poly(&'a PolySpec),
    Core(&'a CoreFormulaSpec),
    DwVal(&'a DogwoodValueSpec),
    DwTerm(&'a DogwoodTermSpec),
    DwFormula(&'a DogwoodFormulaSpec),
}

fn spec_depth_exceeds_limit(root: DepthRoot<'_>, max_depth: usize) -> bool {
    let mut stack = vec![(root, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        if depth > max_depth {
            return true;
        }
        let next = depth + 1;
        match node {
            DepthRoot::Poly(p) => match p {
                PolySpec::Const { .. } | PolySpec::Var { .. } => {}
                PolySpec::Add { lhs, rhs }
                | PolySpec::Sub { lhs, rhs }
                | PolySpec::Mul { lhs, rhs } => {
                    stack.push((DepthRoot::Poly(rhs), next));
                    stack.push((DepthRoot::Poly(lhs), next));
                }
            },
            DepthRoot::Core(c) => match c {
                CoreFormulaSpec::Atom { lhs, rhs, .. } => {
                    stack.push((DepthRoot::Poly(rhs), next));
                    stack.push((DepthRoot::Poly(lhs), next));
                }
                CoreFormulaSpec::Rel { .. } | CoreFormulaSpec::Tp { .. } => {}
                CoreFormulaSpec::Neg { inner }
                | CoreFormulaSpec::Prev { inner, .. }
                | CoreFormulaSpec::Once { inner, .. }
                | CoreFormulaSpec::Next { inner, .. }
                | CoreFormulaSpec::Eventually { inner, .. }
                | CoreFormulaSpec::ExAdom { inner }
                | CoreFormulaSpec::ExR { inner } => {
                    stack.push((DepthRoot::Core(inner), next));
                }
                CoreFormulaSpec::Conj { lhs, rhs }
                | CoreFormulaSpec::Disj { lhs, rhs }
                | CoreFormulaSpec::Since { lhs, rhs, .. }
                | CoreFormulaSpec::Until { lhs, rhs, .. } => {
                    stack.push((DepthRoot::Core(rhs), next));
                    stack.push((DepthRoot::Core(lhs), next));
                }
            },
            DepthRoot::DwVal(v) => match v {
                DogwoodValueSpec::Null
                | DogwoodValueSpec::Bool { .. }
                | DogwoodValueSpec::Int { .. }
                | DogwoodValueSpec::Decimal { .. }
                | DogwoodValueSpec::Str { .. }
                | DogwoodValueSpec::Entity { .. } => {}
                DogwoodValueSpec::Array { items } => {
                    for it in items.iter().rev() {
                        stack.push((DepthRoot::DwVal(it), next));
                    }
                }
                DogwoodValueSpec::Obj { fields } => {
                    for (_, it) in fields.iter().rev() {
                        stack.push((DepthRoot::DwVal(it), next));
                    }
                }
            },
            DepthRoot::DwTerm(t) => match t {
                DogwoodTermSpec::Var { .. }
                | DogwoodTermSpec::Wildcard
                | DogwoodTermSpec::ContextField { .. }
                | DogwoodTermSpec::ScopeField { .. } => {}
                DogwoodTermSpec::Lit { value } => {
                    stack.push((DepthRoot::DwVal(value), next));
                }
                DogwoodTermSpec::Array { items } => {
                    for it in items.iter().rev() {
                        stack.push((DepthRoot::DwTerm(it), next));
                    }
                }
                DogwoodTermSpec::Arith { lhs, rhs, .. } => {
                    stack.push((DepthRoot::DwTerm(rhs), next));
                    stack.push((DepthRoot::DwTerm(lhs), next));
                }
                DogwoodTermSpec::Agg { body, .. } => {
                    stack.push((DepthRoot::DwFormula(body), next));
                }
            },
            DepthRoot::DwFormula(f) => match f {
                DogwoodFormulaSpec::Predicate { args, .. } => {
                    for (_, t) in args.iter().rev() {
                        stack.push((DepthRoot::DwTerm(t), next));
                    }
                }
                DogwoodFormulaSpec::Tp { .. } => {}
                DogwoodFormulaSpec::And { lhs, rhs }
                | DogwoodFormulaSpec::Or { lhs, rhs }
                | DogwoodFormulaSpec::Since { lhs, rhs, .. } => {
                    stack.push((DepthRoot::DwFormula(rhs), next));
                    stack.push((DepthRoot::DwFormula(lhs), next));
                }
                DogwoodFormulaSpec::Not { inner }
                | DogwoodFormulaSpec::Formerly { inner, .. }
                | DogwoodFormulaSpec::Previous { inner, .. }
                | DogwoodFormulaSpec::Exists { inner, .. } => {
                    stack.push((DepthRoot::DwFormula(inner), next));
                }
                DogwoodFormulaSpec::Comparison { lhs, rhs, .. } => {
                    stack.push((DepthRoot::DwTerm(rhs), next));
                    stack.push((DepthRoot::DwTerm(lhs), next));
                }
            },
        }
    }
    false
}

struct BoundedPoly<'a>(&'a PolySpec);
struct BoundedCore<'a>(&'a CoreFormulaSpec);
struct BoundedDwVal<'a>(&'a DogwoodValueSpec);
struct BoundedDwValSlice<'a>(&'a [DogwoodValueSpec]);
struct BoundedDwValPairs<'a>(&'a [(String, DogwoodValueSpec)]);
struct BoundedDwValPair<'a>(&'a str, &'a DogwoodValueSpec);
struct BoundedDwTerm<'a>(&'a DogwoodTermSpec);
struct BoundedDwTermSlice<'a>(&'a [DogwoodTermSpec]);
struct BoundedDwTermPairs<'a>(&'a [(String, DogwoodTermSpec)]);
struct BoundedDwTermPair<'a>(&'a str, &'a DogwoodTermSpec);
struct BoundedDwFormula<'a>(&'a DogwoodFormulaSpec);

impl serde::Serialize for BoundedPoly<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        match self.0 {
            PolySpec::Const { value } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "const")?;
                map.serialize_entry("value", value)?;
                map.end()
            }
            PolySpec::Var { id } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "var")?;
                map.serialize_entry("id", id)?;
                map.end()
            }
            PolySpec::Add { lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "add")?;
                map.serialize_entry("lhs", &BoundedPoly(lhs))?;
                map.serialize_entry("rhs", &BoundedPoly(rhs))?;
                map.end()
            }
            PolySpec::Sub { lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "sub")?;
                map.serialize_entry("lhs", &BoundedPoly(lhs))?;
                map.serialize_entry("rhs", &BoundedPoly(rhs))?;
                map.end()
            }
            PolySpec::Mul { lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "mul")?;
                map.serialize_entry("lhs", &BoundedPoly(lhs))?;
                map.serialize_entry("rhs", &BoundedPoly(rhs))?;
                map.end()
            }
        }
    }
}

impl serde::Serialize for BoundedCore<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        match self.0 {
            CoreFormulaSpec::Atom { op, lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(4))?;
                map.serialize_entry("kind", "atom")?;
                map.serialize_entry("op", op)?;
                map.serialize_entry("lhs", &BoundedPoly(lhs))?;
                map.serialize_entry("rhs", &BoundedPoly(rhs))?;
                map.end()
            }
            CoreFormulaSpec::Rel { rel, args } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "rel")?;
                map.serialize_entry("rel", rel)?;
                map.serialize_entry("args", args)?;
                map.end()
            }
            CoreFormulaSpec::Tp { var } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "tp")?;
                map.serialize_entry("var", var)?;
                map.end()
            }
            CoreFormulaSpec::Neg { inner } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "neg")?;
                map.serialize_entry("inner", &BoundedCore(inner))?;
                map.end()
            }
            CoreFormulaSpec::Conj { lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "conj")?;
                map.serialize_entry("lhs", &BoundedCore(lhs))?;
                map.serialize_entry("rhs", &BoundedCore(rhs))?;
                map.end()
            }
            CoreFormulaSpec::Disj { lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "disj")?;
                map.serialize_entry("lhs", &BoundedCore(lhs))?;
                map.serialize_entry("rhs", &BoundedCore(rhs))?;
                map.end()
            }
            CoreFormulaSpec::Prev { interval, inner } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "prev")?;
                map.serialize_entry("interval", interval)?;
                map.serialize_entry("inner", &BoundedCore(inner))?;
                map.end()
            }
            CoreFormulaSpec::Once { interval, inner } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "once")?;
                map.serialize_entry("interval", interval)?;
                map.serialize_entry("inner", &BoundedCore(inner))?;
                map.end()
            }
            CoreFormulaSpec::Since { interval, lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(4))?;
                map.serialize_entry("kind", "since")?;
                map.serialize_entry("interval", interval)?;
                map.serialize_entry("lhs", &BoundedCore(lhs))?;
                map.serialize_entry("rhs", &BoundedCore(rhs))?;
                map.end()
            }
            CoreFormulaSpec::Next { interval, inner } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "next")?;
                map.serialize_entry("interval", interval)?;
                map.serialize_entry("inner", &BoundedCore(inner))?;
                map.end()
            }
            CoreFormulaSpec::Eventually { interval, inner } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "eventually")?;
                map.serialize_entry("interval", interval)?;
                map.serialize_entry("inner", &BoundedCore(inner))?;
                map.end()
            }
            CoreFormulaSpec::Until { interval, lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(4))?;
                map.serialize_entry("kind", "until")?;
                map.serialize_entry("interval", interval)?;
                map.serialize_entry("lhs", &BoundedCore(lhs))?;
                map.serialize_entry("rhs", &BoundedCore(rhs))?;
                map.end()
            }
            CoreFormulaSpec::ExAdom { inner } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "ex_adom")?;
                map.serialize_entry("inner", &BoundedCore(inner))?;
                map.end()
            }
            CoreFormulaSpec::ExR { inner } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "ex_r")?;
                map.serialize_entry("inner", &BoundedCore(inner))?;
                map.end()
            }
        }
    }
}

impl serde::Serialize for BoundedDwValSlice<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.0.len()))?;
        for item in self.0 {
            seq.serialize_element(&BoundedDwVal(item))?;
        }
        seq.end()
    }
}

impl serde::Serialize for BoundedDwValPair<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(2))?;
        seq.serialize_element(self.0)?;
        seq.serialize_element(&BoundedDwVal(self.1))?;
        seq.end()
    }
}

impl serde::Serialize for BoundedDwValPairs<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.0.len()))?;
        for (k, v) in self.0 {
            seq.serialize_element(&BoundedDwValPair(k, v))?;
        }
        seq.end()
    }
}

impl serde::Serialize for BoundedDwVal<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        match self.0 {
            DogwoodValueSpec::Null => {
                let mut map = serializer.serialize_map(Some(1))?;
                map.serialize_entry("type", "null")?;
                map.end()
            }
            DogwoodValueSpec::Bool { value } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("type", "bool")?;
                map.serialize_entry("value", value)?;
                map.end()
            }
            DogwoodValueSpec::Int { value } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("type", "int")?;
                map.serialize_entry("value", value)?;
                map.end()
            }
            DogwoodValueSpec::Decimal { raw } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("type", "decimal")?;
                map.serialize_entry("raw", raw)?;
                map.end()
            }
            DogwoodValueSpec::Str { value } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("type", "str")?;
                map.serialize_entry("value", value)?;
                map.end()
            }
            DogwoodValueSpec::Entity { ty, id } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("type", "entity")?;
                map.serialize_entry("ty", ty)?;
                map.serialize_entry("id", id)?;
                map.end()
            }
            DogwoodValueSpec::Array { items } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("type", "array")?;
                map.serialize_entry("items", &BoundedDwValSlice(items))?;
                map.end()
            }
            DogwoodValueSpec::Obj { fields } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("type", "obj")?;
                map.serialize_entry("fields", &BoundedDwValPairs(fields))?;
                map.end()
            }
        }
    }
}

impl serde::Serialize for BoundedDwTermSlice<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.0.len()))?;
        for item in self.0 {
            seq.serialize_element(&BoundedDwTerm(item))?;
        }
        seq.end()
    }
}

impl serde::Serialize for BoundedDwTermPair<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(2))?;
        seq.serialize_element(self.0)?;
        seq.serialize_element(&BoundedDwTerm(self.1))?;
        seq.end()
    }
}

impl serde::Serialize for BoundedDwTermPairs<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.0.len()))?;
        for (k, v) in self.0 {
            seq.serialize_element(&BoundedDwTermPair(k, v))?;
        }
        seq.end()
    }
}

impl serde::Serialize for BoundedDwTerm<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        match self.0 {
            DogwoodTermSpec::Var { name } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "var")?;
                map.serialize_entry("name", name)?;
                map.end()
            }
            DogwoodTermSpec::Lit { value } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "lit")?;
                map.serialize_entry("value", &BoundedDwVal(value))?;
                map.end()
            }
            DogwoodTermSpec::Wildcard => {
                let mut map = serializer.serialize_map(Some(1))?;
                map.serialize_entry("kind", "wildcard")?;
                map.end()
            }
            DogwoodTermSpec::Array { items } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "array")?;
                map.serialize_entry("items", &BoundedDwTermSlice(items))?;
                map.end()
            }
            DogwoodTermSpec::ContextField { path } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "context_field")?;
                map.serialize_entry("path", path)?;
                map.end()
            }
            DogwoodTermSpec::ScopeField { path } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "scope_field")?;
                map.serialize_entry("path", path)?;
                map.end()
            }
            DogwoodTermSpec::Arith { op, lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(4))?;
                map.serialize_entry("kind", "arith")?;
                map.serialize_entry("op", op)?;
                map.serialize_entry("lhs", &BoundedDwTerm(lhs))?;
                map.serialize_entry("rhs", &BoundedDwTerm(rhs))?;
                map.end()
            }
            DogwoodTermSpec::Agg { agg, for_vars, body } => {
                let mut map = serializer.serialize_map(Some(4))?;
                map.serialize_entry("kind", "agg")?;
                map.serialize_entry("agg", agg)?;
                map.serialize_entry("for_vars", for_vars)?;
                map.serialize_entry("body", &BoundedDwFormula(body))?;
                map.end()
            }
        }
    }
}

impl serde::Serialize for BoundedDwFormula<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        match self.0 {
            DogwoodFormulaSpec::Predicate { identity, args } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "predicate")?;
                map.serialize_entry("identity", identity)?;
                map.serialize_entry("args", &BoundedDwTermPairs(args))?;
                map.end()
            }
            DogwoodFormulaSpec::Tp { name } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "tp")?;
                map.serialize_entry("name", name)?;
                map.end()
            }
            DogwoodFormulaSpec::And { lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "and")?;
                map.serialize_entry("lhs", &BoundedDwFormula(lhs))?;
                map.serialize_entry("rhs", &BoundedDwFormula(rhs))?;
                map.end()
            }
            DogwoodFormulaSpec::Or { lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "or")?;
                map.serialize_entry("lhs", &BoundedDwFormula(lhs))?;
                map.serialize_entry("rhs", &BoundedDwFormula(rhs))?;
                map.end()
            }
            DogwoodFormulaSpec::Not { inner } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "not")?;
                map.serialize_entry("inner", &BoundedDwFormula(inner))?;
                map.end()
            }
            DogwoodFormulaSpec::Formerly { window, inner } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "formerly")?;
                map.serialize_entry("window", window)?;
                map.serialize_entry("inner", &BoundedDwFormula(inner))?;
                map.end()
            }
            DogwoodFormulaSpec::Previous { window, inner } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "previous")?;
                map.serialize_entry("window", window)?;
                map.serialize_entry("inner", &BoundedDwFormula(inner))?;
                map.end()
            }
            DogwoodFormulaSpec::Since { window, lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(4))?;
                map.serialize_entry("kind", "since")?;
                map.serialize_entry("window", window)?;
                map.serialize_entry("lhs", &BoundedDwFormula(lhs))?;
                map.serialize_entry("rhs", &BoundedDwFormula(rhs))?;
                map.end()
            }
            DogwoodFormulaSpec::Exists { var, inner } => {
                let mut map = serializer.serialize_map(Some(3))?;
                map.serialize_entry("kind", "exists")?;
                map.serialize_entry("var", var)?;
                map.serialize_entry("inner", &BoundedDwFormula(inner))?;
                map.end()
            }
            DogwoodFormulaSpec::Comparison { op, lhs, rhs } => {
                let mut map = serializer.serialize_map(Some(4))?;
                map.serialize_entry("kind", "comparison")?;
                map.serialize_entry("op", op)?;
                map.serialize_entry("lhs", &BoundedDwTerm(lhs))?;
                map.serialize_entry("rhs", &BoundedDwTerm(rhs))?;
                map.end()
            }
        }
    }
}

impl serde::Serialize for PolySpec {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if spec_depth_exceeds_limit(DepthRoot::Poly(self), SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
            return Err(serde::ser::Error::custom(SERDE_DEPTH_ERR));
        }
        BoundedPoly(self).serialize(serializer)
    }
}

impl serde::Serialize for CoreFormulaSpec {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if spec_depth_exceeds_limit(DepthRoot::Core(self), SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
            return Err(serde::ser::Error::custom(SERDE_DEPTH_ERR));
        }
        BoundedCore(self).serialize(serializer)
    }
}

impl serde::Serialize for DogwoodValueSpec {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if spec_depth_exceeds_limit(DepthRoot::DwVal(self), SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
            return Err(serde::ser::Error::custom(SERDE_DEPTH_ERR));
        }
        BoundedDwVal(self).serialize(serializer)
    }
}

impl serde::Serialize for DogwoodTermSpec {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if spec_depth_exceeds_limit(DepthRoot::DwTerm(self), SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
            return Err(serde::ser::Error::custom(SERDE_DEPTH_ERR));
        }
        BoundedDwTerm(self).serialize(serializer)
    }
}

impl serde::Serialize for DogwoodFormulaSpec {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if spec_depth_exceeds_limit(DepthRoot::DwFormula(self), SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
            return Err(serde::ser::Error::custom(SERDE_DEPTH_ERR));
        }
        BoundedDwFormula(self).serialize(serializer)
    }
}

fn write_escaped_json_str(w: &mut impl std::io::Write, s: &str) -> std::io::Result<()> {
    w.write_all(b"\"")?;
    let bytes = s.as_bytes();
    let mut chunk_start = 0;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\\' || b < 0x20 {
            if chunk_start < i {
                w.write_all(&bytes[chunk_start..i])?;
            }
            match b {
                b'"' => w.write_all(b"\\\"")?,
                b'\\' => w.write_all(b"\\\\")?,
                0x08 => w.write_all(b"\\b")?,
                0x0c => w.write_all(b"\\f")?,
                b'\n' => w.write_all(b"\\n")?,
                b'\r' => w.write_all(b"\\r")?,
                b'\t' => w.write_all(b"\\t")?,
                other => write!(w, "\\u{:04x}", other)?,
            }
            chunk_start = i + 1;
        }
        i += 1;
    }
    if chunk_start < bytes.len() {
        w.write_all(&bytes[chunk_start..])?;
    }
    w.write_all(b"\"")
}

enum JsonSerTok<'a> {
    Bytes(&'static [u8]),
    Str(&'a str),
    Usize(usize),
    I64(i64),
    Bool(bool),
    Rat(&'a RationalSpec),
    Cmp(CmpOpSpec),
    Interval(&'a IntervalSpec),
    Poly(&'a PolySpec),
    Core(&'a CoreFormulaSpec),
    Ident(&'a IdentitySpec),
    Window(&'a WindowSpec),
    DwArith(DogwoodArithSpec),
    DwAgg(&'a DogwoodAggSpec),
    DwVal(&'a DogwoodValueSpec),
    DwTerm(&'a DogwoodTermSpec),
    DwFormula(&'a DogwoodFormulaSpec),
    DwLeaf(&'a DogwoodLeafSpec),
    DwPolicy(&'a DogwoodPolicyFileSpec),
    DwEvent(&'a DogwoodEventSpec),
}

fn push_str_slice<'a>(stack: &mut Vec<JsonSerTok<'a>>, items: &'a [String]) {
    stack.push(JsonSerTok::Bytes(b"]"));
    for (idx, s) in items.iter().enumerate().rev() {
        stack.push(JsonSerTok::Str(s));
        if idx > 0 {
            stack.push(JsonSerTok::Bytes(b","));
        }
    }
    stack.push(JsonSerTok::Bytes(b"["));
}

fn push_kv_dwval_slice<'a>(stack: &mut Vec<JsonSerTok<'a>>, items: &'a [(String, DogwoodValueSpec)]) {
    stack.push(JsonSerTok::Bytes(b"]"));
    for (idx, (k, v)) in items.iter().enumerate().rev() {
        stack.push(JsonSerTok::Bytes(b"]"));
        stack.push(JsonSerTok::DwVal(v));
        stack.push(JsonSerTok::Bytes(b","));
        stack.push(JsonSerTok::Str(k));
        stack.push(JsonSerTok::Bytes(b"["));
        if idx > 0 {
            stack.push(JsonSerTok::Bytes(b","));
        }
    }
    stack.push(JsonSerTok::Bytes(b"["));
}

fn push_path_dwval_slice<'a>(
    stack: &mut Vec<JsonSerTok<'a>>,
    items: &'a [(Vec<String>, DogwoodValueSpec)],
) {
    stack.push(JsonSerTok::Bytes(b"]"));
    for (idx, (path, v)) in items.iter().enumerate().rev() {
        stack.push(JsonSerTok::Bytes(b"]"));
        stack.push(JsonSerTok::DwVal(v));
        stack.push(JsonSerTok::Bytes(b","));
        push_str_slice(stack, path);
        stack.push(JsonSerTok::Bytes(b"["));
        if idx > 0 {
            stack.push(JsonSerTok::Bytes(b","));
        }
    }
    stack.push(JsonSerTok::Bytes(b"["));
}

fn write_spec_toks<'a>(
    mut stack: Vec<JsonSerTok<'a>>,
    w: &mut impl std::io::Write,
) -> std::io::Result<()> {
    while let Some(tok) = stack.pop() {
        match tok {
            JsonSerTok::Bytes(bs) => w.write_all(bs)?,
            JsonSerTok::Str(s) => write_escaped_json_str(w, s)?,
            JsonSerTok::Usize(u) => write!(w, "{u}")?,
            JsonSerTok::I64(n) => write!(w, "{n}")?,
            JsonSerTok::Bool(b) => w.write_all(if b { b"true" } else { b"false" })?,
            JsonSerTok::Rat(r) => match r {
                RationalSpec::Int(n) => write!(w, "{n}")?,
                RationalSpec::Text(s) => write_escaped_json_str(w, s)?,
                RationalSpec::Pair { num, den } => write!(w, "{{\"num\":{num},\"den\":{den}}}")?,
            },
            JsonSerTok::Cmp(c) => w.write_all(match c {
                CmpOpSpec::Eq => b"\"eq\"",
                CmpOpSpec::Ne => b"\"ne\"",
                CmpOpSpec::Lt => b"\"lt\"",
                CmpOpSpec::Le => b"\"le\"",
                CmpOpSpec::Gt => b"\"gt\"",
                CmpOpSpec::Ge => b"\"ge\"",
            })?,
            JsonSerTok::Interval(iv) => {
                stack.push(JsonSerTok::Bytes(b"}"));
                stack.push(JsonSerTok::Bool(iv.right_open));
                stack.push(JsonSerTok::Bytes(b",\"right_open\":"));
                stack.push(JsonSerTok::Bool(iv.left_open));
                stack.push(JsonSerTok::Bytes(b",\"left_open\":"));
                if let Some(r) = &iv.right {
                    stack.push(JsonSerTok::Rat(r));
                } else {
                    stack.push(JsonSerTok::Bytes(b"null"));
                }
                stack.push(JsonSerTok::Bytes(b",\"right\":"));
                stack.push(JsonSerTok::Rat(&iv.left));
                stack.push(JsonSerTok::Bytes(b"{\"left\":"));
            }
            JsonSerTok::Poly(p) => match p {
                PolySpec::Const { value } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Rat(value));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"const\",\"value\":"));
                }
                PolySpec::Var { id } => write!(w, "{{\"kind\":\"var\",\"id\":{id}}}")?,
                PolySpec::Add { lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Poly(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::Poly(lhs));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"add\",\"lhs\":"));
                }
                PolySpec::Sub { lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Poly(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::Poly(lhs));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"sub\",\"lhs\":"));
                }
                PolySpec::Mul { lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Poly(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::Poly(lhs));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"mul\",\"lhs\":"));
                }
            },
            JsonSerTok::Core(c) => match c {
                CoreFormulaSpec::Atom { op, lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Poly(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::Poly(lhs));
                    stack.push(JsonSerTok::Bytes(b",\"lhs\":"));
                    stack.push(JsonSerTok::Cmp(*op));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"atom\",\"op\":"));
                }
                CoreFormulaSpec::Rel { rel, args } => {
                    stack.push(JsonSerTok::Bytes(b"]}"));
                    for (idx, v) in args.iter().enumerate().rev() {
                        stack.push(JsonSerTok::Usize(*v));
                        if idx > 0 {
                            stack.push(JsonSerTok::Bytes(b","));
                        }
                    }
                    stack.push(JsonSerTok::Bytes(b",\"args\":["));
                    stack.push(JsonSerTok::Str(rel));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"rel\",\"rel\":"));
                }
                CoreFormulaSpec::Tp { var } => write!(w, "{{\"kind\":\"tp\",\"var\":{var}}}")?,
                CoreFormulaSpec::Neg { inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(inner));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"neg\",\"inner\":"));
                }
                CoreFormulaSpec::Conj { lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::Core(lhs));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"conj\",\"lhs\":"));
                }
                CoreFormulaSpec::Disj { lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::Core(lhs));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"disj\",\"lhs\":"));
                }
                CoreFormulaSpec::Prev { interval, inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(inner));
                    stack.push(JsonSerTok::Bytes(b",\"inner\":"));
                    stack.push(JsonSerTok::Interval(interval));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"prev\",\"interval\":"));
                }
                CoreFormulaSpec::Once { interval, inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(inner));
                    stack.push(JsonSerTok::Bytes(b",\"inner\":"));
                    stack.push(JsonSerTok::Interval(interval));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"once\",\"interval\":"));
                }
                CoreFormulaSpec::Since { interval, lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::Core(lhs));
                    stack.push(JsonSerTok::Bytes(b",\"lhs\":"));
                    stack.push(JsonSerTok::Interval(interval));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"since\",\"interval\":"));
                }
                CoreFormulaSpec::Next { interval, inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(inner));
                    stack.push(JsonSerTok::Bytes(b",\"inner\":"));
                    stack.push(JsonSerTok::Interval(interval));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"next\",\"interval\":"));
                }
                CoreFormulaSpec::Eventually { interval, inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(inner));
                    stack.push(JsonSerTok::Bytes(b",\"inner\":"));
                    stack.push(JsonSerTok::Interval(interval));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"eventually\",\"interval\":"));
                }
                CoreFormulaSpec::Until { interval, lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::Core(lhs));
                    stack.push(JsonSerTok::Bytes(b",\"lhs\":"));
                    stack.push(JsonSerTok::Interval(interval));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"until\",\"interval\":"));
                }
                CoreFormulaSpec::ExAdom { inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(inner));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"ex_adom\",\"inner\":"));
                }
                CoreFormulaSpec::ExR { inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Core(inner));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"ex_r\",\"inner\":"));
                }
            },
            JsonSerTok::Ident(id) => {
                stack.push(JsonSerTok::Bytes(b"}"));
                stack.push(JsonSerTok::Str(&id.kind));
                stack.push(JsonSerTok::Bytes(b",\"kind\":"));
                stack.push(JsonSerTok::Str(&id.action));
                stack.push(JsonSerTok::Bytes(b",\"action\":"));
                push_str_slice(&mut stack, &id.namespace);
                stack.push(JsonSerTok::Bytes(b"{\"namespace\":"));
            }
            JsonSerTok::Window(win) => {
                let unit_bs: &'static [u8] = match win.unit {
                    TimeUnitSpec::Seconds => b"\"seconds\"}",
                    TimeUnitSpec::Minutes => b"\"minutes\"}",
                    TimeUnitSpec::Hours => b"\"hours\"}",
                    TimeUnitSpec::Days => b"\"days\"}",
                };
                write!(w, "{{\"amount\":{},\"unit\":", win.amount)?;
                w.write_all(unit_bs)?;
            }
            JsonSerTok::DwArith(op) => w.write_all(match op {
                DogwoodArithSpec::Add => b"\"add\"",
                DogwoodArithSpec::Sub => b"\"sub\"",
                DogwoodArithSpec::Mul => b"\"mul\"",
            })?,
            JsonSerTok::DwAgg(agg) => match agg {
                DogwoodAggSpec::Sum { column } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Str(column));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"sum\",\"column\":"));
                }
                DogwoodAggSpec::Count => w.write_all(b"{\"kind\":\"count\"}")?,
            },
            JsonSerTok::DwVal(v) => match v {
                DogwoodValueSpec::Null => w.write_all(b"{\"type\":\"null\"}")?,
                DogwoodValueSpec::Bool { value } => {
                    w.write_all(if *value {
                        b"{\"type\":\"bool\",\"value\":true}"
                    } else {
                        b"{\"type\":\"bool\",\"value\":false}"
                    })?;
                }
                DogwoodValueSpec::Int { value } => {
                    write!(w, "{{\"type\":\"int\",\"value\":{value}}}")?;
                }
                DogwoodValueSpec::Decimal { raw } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Str(raw));
                    stack.push(JsonSerTok::Bytes(b"{\"type\":\"decimal\",\"raw\":"));
                }
                DogwoodValueSpec::Str { value } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Str(value));
                    stack.push(JsonSerTok::Bytes(b"{\"type\":\"str\",\"value\":"));
                }
                DogwoodValueSpec::Entity { ty, id } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Str(id));
                    stack.push(JsonSerTok::Bytes(b",\"id\":"));
                    stack.push(JsonSerTok::Str(ty));
                    stack.push(JsonSerTok::Bytes(b"{\"type\":\"entity\",\"ty\":"));
                }
                DogwoodValueSpec::Array { items } => {
                    stack.push(JsonSerTok::Bytes(b"]}"));
                    for (idx, it) in items.iter().enumerate().rev() {
                        stack.push(JsonSerTok::DwVal(it));
                        if idx > 0 {
                            stack.push(JsonSerTok::Bytes(b","));
                        }
                    }
                    stack.push(JsonSerTok::Bytes(b"{\"type\":\"array\",\"items\":["));
                }
                DogwoodValueSpec::Obj { fields } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    push_kv_dwval_slice(&mut stack, fields);
                    stack.push(JsonSerTok::Bytes(b"{\"type\":\"obj\",\"fields\":"));
                }
            },
            JsonSerTok::DwTerm(t) => match t {
                DogwoodTermSpec::Var { name } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Str(name));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"var\",\"name\":"));
                }
                DogwoodTermSpec::Lit { value } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwVal(value));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"lit\",\"value\":"));
                }
                DogwoodTermSpec::Wildcard => w.write_all(b"{\"kind\":\"wildcard\"}")?,
                DogwoodTermSpec::Array { items } => {
                    stack.push(JsonSerTok::Bytes(b"]}"));
                    for (idx, it) in items.iter().enumerate().rev() {
                        stack.push(JsonSerTok::DwTerm(it));
                        if idx > 0 {
                            stack.push(JsonSerTok::Bytes(b","));
                        }
                    }
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"array\",\"items\":["));
                }
                DogwoodTermSpec::ContextField { path } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    push_str_slice(&mut stack, path);
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"context_field\",\"path\":"));
                }
                DogwoodTermSpec::ScopeField { path } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    push_str_slice(&mut stack, path);
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"scope_field\",\"path\":"));
                }
                DogwoodTermSpec::Arith { op, lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwTerm(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::DwTerm(lhs));
                    stack.push(JsonSerTok::Bytes(b",\"lhs\":"));
                    stack.push(JsonSerTok::DwArith(*op));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"arith\",\"op\":"));
                }
                DogwoodTermSpec::Agg { agg, for_vars, body } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwFormula(body));
                    stack.push(JsonSerTok::Bytes(b",\"body\":"));
                    push_str_slice(&mut stack, for_vars);
                    stack.push(JsonSerTok::Bytes(b",\"for_vars\":"));
                    stack.push(JsonSerTok::DwAgg(agg));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"agg\",\"agg\":"));
                }
            },
            JsonSerTok::DwFormula(f) => match f {
                DogwoodFormulaSpec::Predicate { identity, args } => {
                    stack.push(JsonSerTok::Bytes(b"]}"));
                    for (idx, (k, t)) in args.iter().enumerate().rev() {
                        stack.push(JsonSerTok::Bytes(b"]"));
                        stack.push(JsonSerTok::DwTerm(t));
                        stack.push(JsonSerTok::Bytes(b","));
                        stack.push(JsonSerTok::Str(k));
                        stack.push(JsonSerTok::Bytes(b"["));
                        if idx > 0 {
                            stack.push(JsonSerTok::Bytes(b","));
                        }
                    }
                    stack.push(JsonSerTok::Bytes(b",\"args\":["));
                    stack.push(JsonSerTok::Ident(identity));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"predicate\",\"identity\":"));
                }
                DogwoodFormulaSpec::Tp { name } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::Str(name));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"tp\",\"name\":"));
                }
                DogwoodFormulaSpec::And { lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwFormula(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::DwFormula(lhs));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"and\",\"lhs\":"));
                }
                DogwoodFormulaSpec::Or { lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwFormula(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::DwFormula(lhs));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"or\",\"lhs\":"));
                }
                DogwoodFormulaSpec::Not { inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwFormula(inner));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"not\",\"inner\":"));
                }
                DogwoodFormulaSpec::Formerly { window, inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwFormula(inner));
                    stack.push(JsonSerTok::Bytes(b",\"inner\":"));
                    stack.push(JsonSerTok::Window(window));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"formerly\",\"window\":"));
                }
                DogwoodFormulaSpec::Previous { window, inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwFormula(inner));
                    stack.push(JsonSerTok::Bytes(b",\"inner\":"));
                    stack.push(JsonSerTok::Window(window));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"previous\",\"window\":"));
                }
                DogwoodFormulaSpec::Since { window, lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwFormula(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::DwFormula(lhs));
                    stack.push(JsonSerTok::Bytes(b",\"lhs\":"));
                    stack.push(JsonSerTok::Window(window));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"since\",\"window\":"));
                }
                DogwoodFormulaSpec::Exists { var, inner } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwFormula(inner));
                    stack.push(JsonSerTok::Bytes(b",\"inner\":"));
                    stack.push(JsonSerTok::Str(var));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"exists\",\"var\":"));
                }
                DogwoodFormulaSpec::Comparison { op, lhs, rhs } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    stack.push(JsonSerTok::DwTerm(rhs));
                    stack.push(JsonSerTok::Bytes(b",\"rhs\":"));
                    stack.push(JsonSerTok::DwTerm(lhs));
                    stack.push(JsonSerTok::Bytes(b",\"lhs\":"));
                    stack.push(JsonSerTok::Cmp(*op));
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"comparison\",\"op\":"));
                }
            },
            JsonSerTok::DwLeaf(leaf) => {
                stack.push(JsonSerTok::Bytes(b"}"));
                stack.push(JsonSerTok::DwFormula(&leaf.formula));
                stack.push(JsonSerTok::Bytes(b",\"formula\":"));
                stack.push(JsonSerTok::Str(&leaf.id));
                stack.push(JsonSerTok::Bytes(b"{\"id\":"));
            }
            JsonSerTok::DwPolicy(pol) => {
                stack.push(JsonSerTok::Bytes(b"]}"));
                for (idx, lf) in pol.leaves.iter().enumerate().rev() {
                    stack.push(JsonSerTok::DwLeaf(lf));
                    if idx > 0 {
                        stack.push(JsonSerTok::Bytes(b","));
                    }
                }
                stack.push(JsonSerTok::Bytes(b",\"leaves\":["));
                stack.push(JsonSerTok::Bytes(b"]"));
                for (idx, pk) in pol.partition_keys.iter().enumerate().rev() {
                    push_str_slice(&mut stack, pk);
                    if idx > 0 {
                        stack.push(JsonSerTok::Bytes(b","));
                    }
                }
                stack.push(JsonSerTok::Bytes(b"{\"partition_keys\":["));
            }
            JsonSerTok::DwEvent(ev) => {
                stack.push(JsonSerTok::Bytes(b"}"));
                push_path_dwval_slice(&mut stack, &ev.scope_values);
                stack.push(JsonSerTok::Bytes(b",\"scope_values\":"));
                push_path_dwval_slice(&mut stack, &ev.context_values);
                stack.push(JsonSerTok::Bytes(b",\"context_values\":"));
                push_kv_dwval_slice(&mut stack, &ev.fields);
                stack.push(JsonSerTok::Bytes(b",\"fields\":"));
                stack.push(JsonSerTok::Ident(&ev.identity));
                stack.push(JsonSerTok::Bytes(b",\"identity\":"));
                stack.push(JsonSerTok::I64(ev.ts));
                stack.push(JsonSerTok::Bytes(b"{\"ts\":"));
            }
        }
    }
    Ok(())
}

fn to_json_string_via(tok: JsonSerTok<'_>) -> String {
    let mut buf = Vec::new();
    write_spec_toks(vec![tok], &mut buf).expect("writing JSON into Vec<u8> cannot fail");
    String::from_utf8(buf).expect("serialized JSON is valid UTF-8")
}

impl PolySpec {
    pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_spec_toks(vec![JsonSerTok::Poly(self)], w)
    }

    pub fn to_json_string(&self) -> String {
        to_json_string_via(JsonSerTok::Poly(self))
    }
}

impl CoreFormulaSpec {
    pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_spec_toks(vec![JsonSerTok::Core(self)], w)
    }

    pub fn to_json_string(&self) -> String {
        to_json_string_via(JsonSerTok::Core(self))
    }
}

impl DogwoodValueSpec {
    pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_spec_toks(vec![JsonSerTok::DwVal(self)], w)
    }

    pub fn to_json_string(&self) -> String {
        to_json_string_via(JsonSerTok::DwVal(self))
    }
}

impl DogwoodTermSpec {
    pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_spec_toks(vec![JsonSerTok::DwTerm(self)], w)
    }

    pub fn to_json_string(&self) -> String {
        to_json_string_via(JsonSerTok::DwTerm(self))
    }
}

impl DogwoodFormulaSpec {
    pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_spec_toks(vec![JsonSerTok::DwFormula(self)], w)
    }

    pub fn to_json_string(&self) -> String {
        to_json_string_via(JsonSerTok::DwFormula(self))
    }
}

impl DogwoodLeafSpec {
    pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_spec_toks(vec![JsonSerTok::DwLeaf(self)], w)
    }

    pub fn to_json_string(&self) -> String {
        to_json_string_via(JsonSerTok::DwLeaf(self))
    }
}

impl DogwoodPolicyFileSpec {
    pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_spec_toks(vec![JsonSerTok::DwPolicy(self)], w)
    }

    pub fn to_json_string(&self) -> String {
        to_json_string_via(JsonSerTok::DwPolicy(self))
    }
}

impl DogwoodEventSpec {
    pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_spec_toks(vec![JsonSerTok::DwEvent(self)], w)
    }

    pub fn to_json_string(&self) -> String {
        to_json_string_via(JsonSerTok::DwEvent(self))
    }
}
