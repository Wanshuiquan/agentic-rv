//! Serde JSON/JSONL schemas for policies, intervals, traces, and Dogwood inputs.

use std::collections::{BTreeMap, BTreeSet};

use crv_core::formula::{ArithAtom, CoreFormula, Poly, VarId};
use crv_core::interval::{Interval, RightBound};
use crv_core::iter_json::{IterJsonValue, write_escaped_str};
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

pub(super) fn format_bounded_snippet(raw: &str) -> String {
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

// ---------------------------------------------------------------------------
// Shared iterative heap-stack traits (32,768-depth stack safety on 2 MiB)
// ---------------------------------------------------------------------------

pub(super) trait IterDrop: Sized {
    type Item;
    fn is_leaf(&self) -> bool;
    fn drain_children(&mut self, stack: &mut Vec<Self::Item>);
    fn drain_item(item: Self::Item, stack: &mut Vec<Self::Item>);
}

pub(super) fn iter_drop<T: IterDrop>(root: &mut T) {
    if root.is_leaf() {
        return;
    }
    let mut stack = Vec::new();
    root.drain_children(&mut stack);
    while let Some(item) = stack.pop() {
        T::drain_item(item, &mut stack);
    }
}

#[inline]
pub(super) fn take_non_leaf<T, Item>(
    slot: &mut T,
    dummy: T,
    is_leaf: fn(&T) -> bool,
    wrap: fn(T) -> Item,
    stack: &mut Vec<Item>,
) {
    if !is_leaf(slot) {
        stack.push(wrap(std::mem::replace(slot, dummy)));
    }
}

pub(super) trait IterEqPair<'a>: Sized {
    fn step(self, stack: &mut Vec<Self>) -> bool;
}

pub(super) fn iter_eq<'a, P: IterEqPair<'a>>(init: P) -> bool {
    let mut stack = vec![init];
    while let Some(pair) = stack.pop() {
        if !pair.step(&mut stack) {
            return false;
        }
    }
    true
}

pub(super) trait IterDebugTok<'a>: Sized {
    fn step(self, f: &mut core::fmt::Formatter<'_>, stack: &mut Vec<Self>) -> core::fmt::Result;
}

pub(super) fn fmt_iter_debug<'a, T: IterDebugTok<'a>>(
    init: T,
    f: &mut core::fmt::Formatter<'_>,
) -> core::fmt::Result {
    let mut stack = vec![init];
    while let Some(tok) = stack.pop() {
        tok.step(f, &mut stack)?;
    }
    Ok(())
}

pub(super) enum PostOrderOp<'a, N, B> {
    Enter(&'a N),
    Build(B),
}

pub(super) trait FromIterJsonTrusted: Sized {
    const TYPE_NAME: &'static str;
    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String>;
}

macro_rules! impl_from_iter_json {
    ($($ty:ty),* $(,)?) => {
        $(
            impl $ty {
                pub fn from_iter_json(v: &IterJsonValue) -> Result<Self, String> {
                    v.validate_all_unique_keys(<Self as FromIterJsonTrusted>::TYPE_NAME)?;
                    <Self as FromIterJsonTrusted>::from_iter_json_trusted(v)
                }
            }
        )*
    };
}

// ---------------------------------------------------------------------------
// Scalar / non-recursive schema types
// ---------------------------------------------------------------------------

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
        let iv = parse_interval_raw(self)?;
        if !iv.is_well_formed() {
            return Err("malformed metric interval (negative start or empty bounds)".to_string());
        }
        Ok(iv)
    }
}

pub(super) fn parse_interval_raw(spec: &IntervalSpec) -> Result<Interval, String> {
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

// ---------------------------------------------------------------------------
// PolySpec (iterative Drop, Clone, Debug, PartialEq, Eq, to_poly, decode)
// ---------------------------------------------------------------------------

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq, Serialize, Deserialize, write_json/to_json_string implemented below.
pub enum PolySpec {
    Const { value: RationalSpec },
    Var { id: VarId },
    Add { lhs: Box<PolySpec>, rhs: Box<PolySpec> },
    Sub { lhs: Box<PolySpec>, rhs: Box<PolySpec> },
    Mul { lhs: Box<PolySpec>, rhs: Box<PolySpec> },
}

#[derive(Clone, Copy)]
enum PolyBinOp {
    Add,
    Sub,
    Mul,
}

trait PolyAstBuilder: Sized {
    fn build_const(val: &RationalSpec) -> Result<Self, String>;
    fn build_var(id: VarId) -> Self;
    fn build_bin(op: PolyBinOp, lhs: Box<Self>, rhs: Box<Self>) -> Self;
}

impl PolyAstBuilder for PolySpec {
    fn build_const(val: &RationalSpec) -> Result<Self, String> {
        Ok(PolySpec::Const { value: val.clone() })
    }
    fn build_var(id: VarId) -> Self {
        PolySpec::Var { id }
    }
    fn build_bin(op: PolyBinOp, lhs: Box<Self>, rhs: Box<Self>) -> Self {
        match op {
            PolyBinOp::Add => PolySpec::Add { lhs, rhs },
            PolyBinOp::Sub => PolySpec::Sub { lhs, rhs },
            PolyBinOp::Mul => PolySpec::Mul { lhs, rhs },
        }
    }
}

impl PolyAstBuilder for Poly {
    fn build_const(val: &RationalSpec) -> Result<Self, String> {
        Ok(Poly::Const(val.to_exact_rat()?))
    }
    fn build_var(id: VarId) -> Self {
        Poly::Var(id)
    }
    fn build_bin(op: PolyBinOp, lhs: Box<Self>, rhs: Box<Self>) -> Self {
        match op {
            PolyBinOp::Add => Poly::Add(lhs, rhs),
            PolyBinOp::Sub => Poly::Sub(lhs, rhs),
            PolyBinOp::Mul => Poly::Mul(lhs, rhs),
        }
    }
}

fn eval_poly_from_spec<Out: PolyAstBuilder>(root: &PolySpec) -> Result<Out, String> {
    eval_poly_postorder(root, |node, ops, vals| {
        match node {
            PolySpec::Const { value } => vals.push(Out::build_const(value)?),
            PolySpec::Var { id } => vals.push(Out::build_var(*id)),
            PolySpec::Add { lhs, rhs } | PolySpec::Sub { lhs, rhs } | PolySpec::Mul { lhs, rhs } => {
                let b = match node {
                    PolySpec::Add { .. } => PolyBinOp::Add,
                    PolySpec::Sub { .. } => PolyBinOp::Sub,
                    _ => PolyBinOp::Mul,
                };
                ops.push(PostOrderOp::Build(b));
                ops.push(PostOrderOp::Enter(rhs));
                ops.push(PostOrderOp::Enter(lhs));
            }
        }
        Ok(())
    })
}

fn eval_poly_postorder<'a, In: 'a, Out: PolyAstBuilder, E>(
    root: &'a In,
    mut enter: impl FnMut(
        &'a In,
        &mut Vec<PostOrderOp<'a, In, PolyBinOp>>,
        &mut Vec<Out>,
    ) -> Result<(), E>,
) -> Result<Out, E> {
    let mut ops = vec![PostOrderOp::Enter(root)];
    let mut vals = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            PostOrderOp::Enter(node) => enter(node, &mut ops, &mut vals)?,
            PostOrderOp::Build(b) => {
                let rhs = Box::new(vals.pop().unwrap());
                let lhs = Box::new(vals.pop().unwrap());
                vals.push(Out::build_bin(b, lhs, rhs));
            }
        }
    }
    Ok(vals.pop().unwrap())
}

impl IterDrop for PolySpec {
    type Item = Self;

    #[inline]
    fn is_leaf(&self) -> bool {
        matches!(self, PolySpec::Const { .. } | PolySpec::Var { .. })
    }

    #[inline]
    fn drain_children(&mut self, stack: &mut Vec<Self>) {
        if let PolySpec::Add { lhs, rhs } | PolySpec::Sub { lhs, rhs } | PolySpec::Mul { lhs, rhs } =
            self
        {
            take_non_leaf(rhs.as_mut(), PolySpec::Var { id: 0 }, Self::is_leaf, |x| x, stack);
            take_non_leaf(lhs.as_mut(), PolySpec::Var { id: 0 }, Self::is_leaf, |x| x, stack);
        }
    }

    #[inline]
    fn drain_item(mut item: Self, stack: &mut Vec<Self>) {
        item.drain_children(stack);
    }
}

impl Drop for PolySpec {
    fn drop(&mut self) {
        iter_drop(self);
    }
}

impl Clone for PolySpec {
    fn clone(&self) -> Self {
        eval_poly_from_spec(self).unwrap()
    }
}

enum PolyDbgTok<'a> {
    Enter(&'a PolySpec),
    Str(&'static str),
}

impl<'a> IterDebugTok<'a> for PolyDbgTok<'a> {
    fn step(self, f: &mut core::fmt::Formatter<'_>, stack: &mut Vec<Self>) -> core::fmt::Result {
        match self {
            Self::Str(s) => f.write_str(s),
            Self::Enter(node) => match node {
                PolySpec::Const { value } => f.debug_struct("Const").field("value", value).finish(),
                PolySpec::Var { id } => f.debug_struct("Var").field("id", id).finish(),
                PolySpec::Add { lhs, rhs }
                | PolySpec::Sub { lhs, rhs }
                | PolySpec::Mul { lhs, rhs } => {
                    let name = match node {
                        PolySpec::Add { .. } => "Add",
                        PolySpec::Sub { .. } => "Sub",
                        _ => "Mul",
                    };
                    f.write_str(name)?;
                    f.write_str(" { lhs: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Enter(rhs));
                    stack.push(Self::Str(", rhs: "));
                    stack.push(Self::Enter(lhs));
                    Ok(())
                }
            },
        }
    }
}

impl core::fmt::Debug for PolySpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_iter_debug(PolyDbgTok::Enter(self), f)
    }
}

impl<'a> IterEqPair<'a> for (&'a PolySpec, &'a PolySpec) {
    fn step(self, stack: &mut Vec<Self>) -> bool {
        match self {
            (PolySpec::Const { value: va }, PolySpec::Const { value: vb }) => va == vb,
            (PolySpec::Var { id: ia }, PolySpec::Var { id: ib }) => ia == ib,
            (PolySpec::Add { lhs: la, rhs: ra }, PolySpec::Add { lhs: lb, rhs: rb })
            | (PolySpec::Sub { lhs: la, rhs: ra }, PolySpec::Sub { lhs: lb, rhs: rb })
            | (PolySpec::Mul { lhs: la, rhs: ra }, PolySpec::Mul { lhs: lb, rhs: rb }) => {
                stack.push((ra.as_ref(), rb.as_ref()));
                stack.push((la.as_ref(), lb.as_ref()));
                true
            }
            _ => false,
        }
    }
}

impl PartialEq for PolySpec {
    fn eq(&self, other: &Self) -> bool {
        iter_eq((self, other))
    }
}

impl Eq for PolySpec {}

impl PolySpec {
    pub fn to_poly(&self) -> Result<Poly, String> {
        eval_poly_from_spec(self)
    }
}

// ---------------------------------------------------------------------------
// CoreFormulaSpec (iterative Drop, Clone, Debug, PartialEq, Eq, to_core_formula)
// ---------------------------------------------------------------------------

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

enum CoreOp<Iv> {
    Neg,
    Conj,
    Disj,
    Prev(Iv),
    Once(Iv),
    Since(Iv),
    Next(Iv),
    Eventually(Iv),
    Until(Iv),
    ExAdom,
    ExR,
}

trait CoreAstBuilder: Sized {
    type Iv;
    fn build_atom(op: CmpOpSpec, lhs: &PolySpec, rhs: &PolySpec) -> Result<Self, String>;
    fn build_rel(rel: &str, args: &[VarId]) -> Self;
    fn build_tp(var: VarId) -> Self;
    fn conv_iv(iv: &IntervalSpec) -> Result<Self::Iv, String>;
    fn build_op(op: CoreOp<Self::Iv>, vals: &mut Vec<Self>) -> Self;
}

impl CoreAstBuilder for CoreFormulaSpec {
    type Iv = IntervalSpec;

    fn build_atom(op: CmpOpSpec, lhs: &PolySpec, rhs: &PolySpec) -> Result<Self, String> {
        Ok(CoreFormulaSpec::Atom {
            op,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
        })
    }
    fn build_rel(rel_str: &str, args: &[VarId]) -> Self {
        CoreFormulaSpec::Rel {
            rel: rel_str.to_owned(),
            args: args.to_vec(),
        }
    }
    fn build_tp(var: VarId) -> Self {
        CoreFormulaSpec::Tp { var }
    }
    fn conv_iv(iv: &IntervalSpec) -> Result<IntervalSpec, String> {
        Ok(iv.clone())
    }
    fn build_op(op: CoreOp<IntervalSpec>, vals: &mut Vec<Self>) -> Self {
        let mut pop = || Box::new(vals.pop().unwrap());
        match op {
            CoreOp::Neg => CoreFormulaSpec::Neg { inner: pop() },
            CoreOp::Conj => {
                let rhs = pop();
                CoreFormulaSpec::Conj { lhs: pop(), rhs }
            }
            CoreOp::Disj => {
                let rhs = pop();
                CoreFormulaSpec::Disj { lhs: pop(), rhs }
            }
            CoreOp::Prev(interval) => CoreFormulaSpec::Prev { interval, inner: pop() },
            CoreOp::Once(interval) => CoreFormulaSpec::Once { interval, inner: pop() },
            CoreOp::Since(interval) => {
                let rhs = pop();
                CoreFormulaSpec::Since { interval, lhs: pop(), rhs }
            }
            CoreOp::Next(interval) => CoreFormulaSpec::Next { interval, inner: pop() },
            CoreOp::Eventually(interval) => CoreFormulaSpec::Eventually { interval, inner: pop() },
            CoreOp::Until(interval) => {
                let rhs = pop();
                CoreFormulaSpec::Until { interval, lhs: pop(), rhs }
            }
            CoreOp::ExAdom => CoreFormulaSpec::ExAdom { inner: pop() },
            CoreOp::ExR => CoreFormulaSpec::ExR { inner: pop() },
        }
    }
}

impl CoreAstBuilder for CoreFormula {
    type Iv = Interval;

    fn build_atom(op: CmpOpSpec, lhs: &PolySpec, rhs: &PolySpec) -> Result<Self, String> {
        Ok(CoreFormula::Atom(ArithAtom::new(op.into(), lhs.to_poly()?, rhs.to_poly()?)))
    }
    fn build_rel(rel_str: &str, args: &[VarId]) -> Self {
        CoreFormula::Rel {
            rel: rel_str.to_owned(),
            args: args.to_vec(),
        }
    }
    fn build_tp(var: VarId) -> Self {
        CoreFormula::Tp(var)
    }
    fn conv_iv(iv: &IntervalSpec) -> Result<Interval, String> {
        parse_interval_raw(iv)
    }
    fn build_op(op: CoreOp<Interval>, vals: &mut Vec<Self>) -> Self {
        let mut pop = || Box::new(vals.pop().unwrap());
        match op {
            CoreOp::Neg => CoreFormula::Neg(pop()),
            CoreOp::Conj => {
                let rhs = pop();
                CoreFormula::Conj(pop(), rhs)
            }
            CoreOp::Disj => {
                let rhs = pop();
                CoreFormula::Disj(pop(), rhs)
            }
            CoreOp::Prev(iv) => CoreFormula::Prev(iv, pop()),
            CoreOp::Once(iv) => CoreFormula::Once(iv, pop()),
            CoreOp::Since(iv) => {
                let rhs = pop();
                CoreFormula::Since(iv, pop(), rhs)
            }
            CoreOp::Next(iv) => CoreFormula::Next(iv, pop()),
            CoreOp::Eventually(iv) => CoreFormula::Eventually(iv, pop()),
            CoreOp::Until(iv) => {
                let rhs = pop();
                CoreFormula::Until(iv, pop(), rhs)
            }
            CoreOp::ExAdom => CoreFormula::ExAdom(pop()),
            CoreOp::ExR => CoreFormula::ExR(pop()),
        }
    }
}

fn eval_core_from_spec<Out: CoreAstBuilder>(root: &CoreFormulaSpec) -> Result<Out, String> {
    eval_core_postorder(root, |node, ops, vals| {
        match node {
            CoreFormulaSpec::Atom { op, lhs, rhs } => vals.push(Out::build_atom(*op, lhs, rhs)?),
            CoreFormulaSpec::Rel { rel, args } => vals.push(Out::build_rel(rel, args)),
            CoreFormulaSpec::Tp { var } => vals.push(Out::build_tp(*var)),
            CoreFormulaSpec::Neg { inner }
            | CoreFormulaSpec::ExAdom { inner }
            | CoreFormulaSpec::ExR { inner } => {
                let op = match node {
                    CoreFormulaSpec::Neg { .. } => CoreOp::Neg,
                    CoreFormulaSpec::ExAdom { .. } => CoreOp::ExAdom,
                    _ => CoreOp::ExR,
                };
                ops.push(PostOrderOp::Build(op));
                ops.push(PostOrderOp::Enter(inner));
            }
            CoreFormulaSpec::Conj { lhs, rhs } | CoreFormulaSpec::Disj { lhs, rhs } => {
                let op = if matches!(node, CoreFormulaSpec::Conj { .. }) {
                    CoreOp::Conj
                } else {
                    CoreOp::Disj
                };
                ops.push(PostOrderOp::Build(op));
                ops.push(PostOrderOp::Enter(rhs));
                ops.push(PostOrderOp::Enter(lhs));
            }
            CoreFormulaSpec::Prev { interval, inner }
            | CoreFormulaSpec::Once { interval, inner }
            | CoreFormulaSpec::Next { interval, inner }
            | CoreFormulaSpec::Eventually { interval, inner } => {
                let iv = Out::conv_iv(interval)?;
                let op = match node {
                    CoreFormulaSpec::Prev { .. } => CoreOp::Prev(iv),
                    CoreFormulaSpec::Once { .. } => CoreOp::Once(iv),
                    CoreFormulaSpec::Next { .. } => CoreOp::Next(iv),
                    _ => CoreOp::Eventually(iv),
                };
                ops.push(PostOrderOp::Build(op));
                ops.push(PostOrderOp::Enter(inner));
            }
            CoreFormulaSpec::Since { interval, lhs, rhs }
            | CoreFormulaSpec::Until { interval, lhs, rhs } => {
                let iv = Out::conv_iv(interval)?;
                let op = if matches!(node, CoreFormulaSpec::Since { .. }) {
                    CoreOp::Since(iv)
                } else {
                    CoreOp::Until(iv)
                };
                ops.push(PostOrderOp::Build(op));
                ops.push(PostOrderOp::Enter(rhs));
                ops.push(PostOrderOp::Enter(lhs));
            }
        }
        Ok(())
    })
}

fn eval_core_postorder<'a, In: 'a, Out: CoreAstBuilder, E>(
    root: &'a In,
    mut enter: impl FnMut(
        &'a In,
        &mut Vec<PostOrderOp<'a, In, CoreOp<Out::Iv>>>,
        &mut Vec<Out>,
    ) -> Result<(), E>,
) -> Result<Out, E> {
    let mut ops = vec![PostOrderOp::Enter(root)];
    let mut vals = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            PostOrderOp::Enter(node) => enter(node, &mut ops, &mut vals)?,
            PostOrderOp::Build(b) => {
                let built = Out::build_op(b, &mut vals);
                vals.push(built);
            }
        }
    }
    Ok(vals.pop().unwrap())
}

impl IterDrop for CoreFormulaSpec {
    type Item = Self;

    #[inline]
    fn is_leaf(&self) -> bool {
        matches!(
            self,
            CoreFormulaSpec::Atom { .. }
                | CoreFormulaSpec::Rel { .. }
                | CoreFormulaSpec::Tp { .. }
        )
    }

    #[inline]
    fn drain_children(&mut self, stack: &mut Vec<Self>) {
        match self {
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
                take_non_leaf(inner.as_mut(), CoreFormulaSpec::Tp { var: 0 }, Self::is_leaf, |x| x, stack);
            }
            CoreFormulaSpec::Conj { lhs, rhs }
            | CoreFormulaSpec::Disj { lhs, rhs }
            | CoreFormulaSpec::Since { lhs, rhs, .. }
            | CoreFormulaSpec::Until { lhs, rhs, .. } => {
                take_non_leaf(rhs.as_mut(), CoreFormulaSpec::Tp { var: 0 }, Self::is_leaf, |x| x, stack);
                take_non_leaf(lhs.as_mut(), CoreFormulaSpec::Tp { var: 0 }, Self::is_leaf, |x| x, stack);
            }
        }
    }

    #[inline]
    fn drain_item(mut item: Self, stack: &mut Vec<Self>) {
        item.drain_children(stack);
    }
}

impl Drop for CoreFormulaSpec {
    fn drop(&mut self) {
        iter_drop(self);
    }
}

impl Clone for CoreFormulaSpec {
    fn clone(&self) -> Self {
        eval_core_from_spec(self).unwrap()
    }
}

enum CoreDbgTok<'a> {
    Enter(&'a CoreFormulaSpec),
    Str(&'static str),
    Iv(&'a IntervalSpec),
}

impl<'a> IterDebugTok<'a> for CoreDbgTok<'a> {
    fn step(self, f: &mut core::fmt::Formatter<'_>, stack: &mut Vec<Self>) -> core::fmt::Result {
        match self {
            Self::Str(s) => f.write_str(s),
            Self::Iv(iv) => core::fmt::Debug::fmt(iv, f),
            Self::Enter(node) => match node {
                CoreFormulaSpec::Atom { op, lhs, rhs } => f
                    .debug_struct("Atom")
                    .field("op", op)
                    .field("lhs", lhs)
                    .field("rhs", rhs)
                    .finish(),
                CoreFormulaSpec::Rel { rel, args } => {
                    f.debug_struct("Rel").field("rel", rel).field("args", args).finish()
                }
                CoreFormulaSpec::Tp { var } => f.debug_struct("Tp").field("var", var).finish(),
                CoreFormulaSpec::Neg { inner }
                | CoreFormulaSpec::ExAdom { inner }
                | CoreFormulaSpec::ExR { inner } => {
                    let name = match node {
                        CoreFormulaSpec::Neg { .. } => "Neg",
                        CoreFormulaSpec::ExAdom { .. } => "ExAdom",
                        _ => "ExR",
                    };
                    f.write_str(name)?;
                    f.write_str(" { inner: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Enter(inner));
                    Ok(())
                }
                CoreFormulaSpec::Conj { lhs, rhs } | CoreFormulaSpec::Disj { lhs, rhs } => {
                    let name = if matches!(node, CoreFormulaSpec::Conj { .. }) { "Conj" } else { "Disj" };
                    f.write_str(name)?;
                    f.write_str(" { lhs: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Enter(rhs));
                    stack.push(Self::Str(", rhs: "));
                    stack.push(Self::Enter(lhs));
                    Ok(())
                }
                CoreFormulaSpec::Prev { interval, inner }
                | CoreFormulaSpec::Once { interval, inner }
                | CoreFormulaSpec::Next { interval, inner }
                | CoreFormulaSpec::Eventually { interval, inner } => {
                    let name = match node {
                        CoreFormulaSpec::Prev { .. } => "Prev",
                        CoreFormulaSpec::Once { .. } => "Once",
                        CoreFormulaSpec::Next { .. } => "Next",
                        _ => "Eventually",
                    };
                    f.write_str(name)?;
                    f.write_str(" { interval: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Enter(inner));
                    stack.push(Self::Str(", inner: "));
                    stack.push(Self::Iv(interval));
                    Ok(())
                }
                CoreFormulaSpec::Since { interval, lhs, rhs }
                | CoreFormulaSpec::Until { interval, lhs, rhs } => {
                    let name = if matches!(node, CoreFormulaSpec::Since { .. }) { "Since" } else { "Until" };
                    f.write_str(name)?;
                    f.write_str(" { interval: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Enter(rhs));
                    stack.push(Self::Str(", rhs: "));
                    stack.push(Self::Enter(lhs));
                    stack.push(Self::Str(", lhs: "));
                    stack.push(Self::Iv(interval));
                    Ok(())
                }
            },
        }
    }
}

impl core::fmt::Debug for CoreFormulaSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_iter_debug(CoreDbgTok::Enter(self), f)
    }
}

impl<'a> IterEqPair<'a> for (&'a CoreFormulaSpec, &'a CoreFormulaSpec) {
    fn step(self, stack: &mut Vec<Self>) -> bool {
        match self {
            (
                CoreFormulaSpec::Atom { op: oa, lhs: la, rhs: ra },
                CoreFormulaSpec::Atom { op: ob, lhs: lb, rhs: rb },
            ) => oa == ob && la == lb && ra == rb,
            (
                CoreFormulaSpec::Rel { rel: ra, args: aa },
                CoreFormulaSpec::Rel { rel: rb, args: ab },
            ) => ra == rb && aa == ab,
            (CoreFormulaSpec::Tp { var: va }, CoreFormulaSpec::Tp { var: vb }) => va == vb,
            (CoreFormulaSpec::Neg { inner: ia }, CoreFormulaSpec::Neg { inner: ib })
            | (CoreFormulaSpec::ExAdom { inner: ia }, CoreFormulaSpec::ExAdom { inner: ib })
            | (CoreFormulaSpec::ExR { inner: ia }, CoreFormulaSpec::ExR { inner: ib }) => {
                stack.push((ia.as_ref(), ib.as_ref()));
                true
            }
            (CoreFormulaSpec::Conj { lhs: la, rhs: ra }, CoreFormulaSpec::Conj { lhs: lb, rhs: rb })
            | (
                CoreFormulaSpec::Disj { lhs: la, rhs: ra },
                CoreFormulaSpec::Disj { lhs: lb, rhs: rb },
            ) => {
                stack.push((ra.as_ref(), rb.as_ref()));
                stack.push((la.as_ref(), lb.as_ref()));
                true
            }
            (
                CoreFormulaSpec::Prev { interval: iva, inner: ia },
                CoreFormulaSpec::Prev { interval: ivb, inner: ib },
            )
            | (
                CoreFormulaSpec::Once { interval: iva, inner: ia },
                CoreFormulaSpec::Once { interval: ivb, inner: ib },
            )
            | (
                CoreFormulaSpec::Next { interval: iva, inner: ia },
                CoreFormulaSpec::Next { interval: ivb, inner: ib },
            )
            | (
                CoreFormulaSpec::Eventually { interval: iva, inner: ia },
                CoreFormulaSpec::Eventually { interval: ivb, inner: ib },
            ) => {
                if iva != ivb {
                    return false;
                }
                stack.push((ia.as_ref(), ib.as_ref()));
                true
            }
            (
                CoreFormulaSpec::Since { interval: iva, lhs: la, rhs: ra },
                CoreFormulaSpec::Since { interval: ivb, lhs: lb, rhs: rb },
            )
            | (
                CoreFormulaSpec::Until { interval: iva, lhs: la, rhs: ra },
                CoreFormulaSpec::Until { interval: ivb, lhs: lb, rhs: rb },
            ) => {
                if iva != ivb {
                    return false;
                }
                stack.push((ra.as_ref(), rb.as_ref()));
                stack.push((la.as_ref(), lb.as_ref()));
                true
            }
            _ => false,
        }
    }
}

impl PartialEq for CoreFormulaSpec {
    fn eq(&self, other: &Self) -> bool {
        iter_eq((self, other))
    }
}

impl Eq for CoreFormulaSpec {}

impl CoreFormulaSpec {
    pub fn to_core_formula(&self) -> Result<CoreFormula, String> {
        eval_core_from_spec(self)
    }
}

// ---------------------------------------------------------------------------
// Trace specs & shared JSON/JSONL event parser
// ---------------------------------------------------------------------------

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

pub(super) struct TraceJsonLabels {
    pub(super) empty_err: &'static str,
    pub(super) array_ctx: &'static str,
    pub(super) array_err_prefix: &'static str,
    pub(super) obj_ctx: &'static str,
    pub(super) obj_validate_prefix: &'static str,
    pub(super) non_container_err: &'static str,
    pub(super) single_parse_prefix: &'static str,
    pub(super) jsonl_parse_prefix: &'static str,
    pub(super) jsonl_ctx_prefix: &'static str,
    pub(super) jsonl_err_prefix: &'static str,
    pub(super) jsonl_container_err_prefix: &'static str,
}

pub(super) fn parse_json_or_jsonl_events<E, Out>(
    raw: &str,
    labels: &TraceJsonLabels,
    mut decode_event: impl FnMut(&IterJsonValue) -> Result<E, String>,
    is_container_obj: impl Fn(&[(String, IterJsonValue)]) -> bool,
    on_object: impl FnOnce(&IterJsonValue, &[(String, IterJsonValue)]) -> Result<Out, String>,
    from_events: impl FnOnce(Vec<E>) -> Out,
) -> Result<Out, String> {
    if raw.trim().is_empty() {
        return Err(labels.empty_err.to_string());
    }
    match IterJsonValue::parse(raw) {
        Ok(ref val @ IterJsonValue::Array(ref items)) => {
            val.validate_all_unique_keys(labels.array_ctx)
                .map_err(|e| format!("{}: {e}", labels.array_err_prefix))?;
            let events = items
                .iter()
                .map(&mut decode_event)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("{}: {e}", labels.array_err_prefix))?;
            Ok(from_events(events))
        }
        Ok(ref val @ IterJsonValue::Object(_)) => {
            val.validate_all_unique_keys(labels.obj_ctx)
                .map_err(|e| format!("{}: {e}", labels.obj_validate_prefix))?;
            let entries = val.as_object().expect("matched IterJsonValue::Object");
            on_object(val, entries)
        }
        Ok(_) => Err(labels.non_container_err.to_string()),
        Err(single_err) => {
            if !raw.contains('\n') {
                return Err(format!("{}: {single_err}", labels.single_parse_prefix));
            }
            let mut events = Vec::new();
            for (idx, line) in raw.lines().enumerate() {
                let line_t = line.trim();
                if line_t.is_empty() {
                    continue;
                }
                let line_no = idx + 1;
                let val = IterJsonValue::parse(line_t)
                    .map_err(|e| format!("{} {line_no}: {e}", labels.jsonl_parse_prefix))?;
                val.validate_all_unique_keys(&format!("{} {line_no}", labels.jsonl_ctx_prefix))
                    .map_err(|e| format!("{} {line_no}: {e}", labels.jsonl_err_prefix))?;
                if let Some(entries) = val.as_object() {
                    if is_container_obj(entries) {
                        return Err(format!("{} {line_no}", labels.jsonl_container_err_prefix));
                    }
                }
                let ev = decode_event(&val)
                    .map_err(|e| format!("{} {line_no}: {e}", labels.jsonl_err_prefix))?;
                events.push(ev);
            }
            Ok(from_events(events))
        }
    }
}

pub fn parse_core_trace_str(raw: &str) -> Result<IndexedTrace, String> {
    const LABELS: TraceJsonLabels = TraceJsonLabels {
        empty_err: "empty trace input",
        array_ctx: "core trace array",
        array_err_prefix: "invalid core trace JSON array",
        obj_ctx: "core trace",
        obj_validate_prefix: "invalid core trace container JSON",
        non_container_err: "expected core trace JSON container, array, or JSONL events",
        single_parse_prefix: "invalid core trace JSON",
        jsonl_parse_prefix: "failed to parse core JSONL event on line",
        jsonl_ctx_prefix: "core JSONL line",
        jsonl_err_prefix: "invalid core JSONL event on line",
        jsonl_container_err_prefix: "unexpected trace container object in JSONL on line",
    };
    let trace_spec = parse_json_or_jsonl_events(
        raw,
        &LABELS,
        TraceEventSpec::from_iter_json_trusted,
        |entries| obj_get(entries, "events").is_some() || obj_get(entries, "base_idx").is_some(),
        |val, entries| {
            if obj_get(entries, "events").is_some() || obj_get(entries, "base_idx").is_some() {
                TraceSpec::from_iter_json_trusted(val)
                    .map_err(|e| format!("invalid core trace container JSON: {e}"))
            } else {
                let single = TraceEventSpec::from_iter_json_trusted(val)
                    .map_err(|e| format!("invalid single core trace event JSON: {e}"))?;
                Ok(TraceSpec { base_idx: 0, events: vec![single] })
            }
        },
        |events| TraceSpec { base_idx: 0, events },
    )?;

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

pub fn parse_temporal_trace_str(raw: &str) -> Result<(Vec<ExactRat>, Vec<bool>, Vec<bool>), String> {
    const LABELS: TraceJsonLabels = TraceJsonLabels {
        empty_err: "empty temporal trace input",
        array_ctx: "temporal trace array",
        array_err_prefix: "invalid temporal trace JSON array",
        obj_ctx: "temporal trace",
        obj_validate_prefix: "invalid temporal trace container JSON",
        non_container_err: "expected temporal trace JSON container, array, or JSONL events",
        single_parse_prefix: "invalid temporal trace JSON",
        jsonl_parse_prefix: "failed to parse temporal JSONL line",
        jsonl_ctx_prefix: "temporal JSONL line",
        jsonl_err_prefix: "invalid temporal JSONL event on line",
        jsonl_container_err_prefix: "unexpected temporal container object in JSONL on line",
    };
    let events = parse_json_or_jsonl_events(
        raw,
        &LABELS,
        TemporalEventSpec::from_iter_json_trusted,
        |entries| obj_get(entries, "events").is_some(),
        |val, entries| {
            if obj_get(entries, "events").is_some() {
                TemporalTraceSpec::from_iter_json_trusted(val)
                    .map(|t| t.events)
                    .map_err(|e| format!("invalid temporal trace container JSON: {e}"))
            } else {
                let single = TemporalEventSpec::from_iter_json_trusted(val)
                    .map_err(|e| format!("invalid single temporal event JSON: {e}"))?;
                Ok(vec![single])
            }
        },
        |events| events,
    )?;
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

// ---------------------------------------------------------------------------
// Dogwood schema types
// ---------------------------------------------------------------------------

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

enum DwValOp {
    Array(usize),
    Obj(Vec<String>),
}

trait DwValBuilder: Sized {
    fn build_leaf(node: &DogwoodValueSpec) -> Self;
    fn build_array(items: Vec<Self>) -> Self;
    fn build_obj(fields: Vec<(String, Self)>) -> Self;
}

impl DwValBuilder for DogwoodValueSpec {
    fn build_leaf(node: &DogwoodValueSpec) -> Self {
        match node {
            DogwoodValueSpec::Null => DogwoodValueSpec::Null,
            DogwoodValueSpec::Bool { value } => DogwoodValueSpec::Bool { value: *value },
            DogwoodValueSpec::Int { value } => DogwoodValueSpec::Int { value: *value },
            DogwoodValueSpec::Decimal { raw } => DogwoodValueSpec::Decimal { raw: raw.clone() },
            DogwoodValueSpec::Str { value } => DogwoodValueSpec::Str { value: value.clone() },
            DogwoodValueSpec::Entity { ty, id } => DogwoodValueSpec::Entity { ty: ty.clone(), id: id.clone() },
            _ => unreachable!(),
        }
    }
    fn build_array(items: Vec<Self>) -> Self {
        DogwoodValueSpec::Array { items }
    }
    fn build_obj(fields: Vec<(String, Self)>) -> Self {
        DogwoodValueSpec::Obj { fields }
    }
}

impl DwValBuilder for DogwoodValue {
    fn build_leaf(node: &DogwoodValueSpec) -> Self {
        match node {
            DogwoodValueSpec::Null => DogwoodValue::Null,
            DogwoodValueSpec::Bool { value } => DogwoodValue::Bool(*value),
            DogwoodValueSpec::Int { value } => DogwoodValue::Int(*value),
            DogwoodValueSpec::Decimal { raw } => DogwoodValue::decimal_from_raw(raw.clone()),
            DogwoodValueSpec::Str { value } => DogwoodValue::Str(value.clone()),
            DogwoodValueSpec::Entity { ty, id } => DogwoodValue::Entity { ty: ty.clone(), id: id.clone() },
            _ => unreachable!(),
        }
    }
    fn build_array(items: Vec<Self>) -> Self {
        DogwoodValue::Array(items)
    }
    fn build_obj(fields: Vec<(String, Self)>) -> Self {
        DogwoodValue::Obj(fields)
    }
}

fn eval_dw_val_from_spec<Out: DwValBuilder>(root: &DogwoodValueSpec) -> Out {
    eval_dw_val_postorder::<DogwoodValueSpec, Out, std::convert::Infallible>(
        root,
        |node, ops, vals| {
            match node {
                DogwoodValueSpec::Array { items } => {
                    ops.push(PostOrderOp::Build(DwValOp::Array(items.len())));
                    for it in items.iter().rev() {
                        ops.push(PostOrderOp::Enter(it));
                    }
                }
                DogwoodValueSpec::Obj { fields } => {
                    let keys = fields.iter().map(|(k, _)| k.clone()).collect();
                    ops.push(PostOrderOp::Build(DwValOp::Obj(keys)));
                    for (_, v) in fields.iter().rev() {
                        ops.push(PostOrderOp::Enter(v));
                    }
                }
                leaf => vals.push(Out::build_leaf(leaf)),
            }
            Ok(())
        },
    )
    .unwrap()
}

fn eval_dw_val_postorder<'a, In: 'a, Out: DwValBuilder, E>(
    root: &'a In,
    mut enter: impl FnMut(
        &'a In,
        &mut Vec<PostOrderOp<'a, In, DwValOp>>,
        &mut Vec<Out>,
    ) -> Result<(), E>,
) -> Result<Out, E> {
    let mut ops = vec![PostOrderOp::Enter(root)];
    let mut vals = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            PostOrderOp::Enter(node) => enter(node, &mut ops, &mut vals)?,
            PostOrderOp::Build(DwValOp::Array(n)) => {
                let start = vals.len() - n;
                let items = vals.drain(start..).collect();
                vals.push(Out::build_array(items));
            }
            PostOrderOp::Build(DwValOp::Obj(keys)) => {
                let start = vals.len() - keys.len();
                let fields = keys.into_iter().zip(vals.drain(start..)).collect();
                vals.push(Out::build_obj(fields));
            }
        }
    }
    Ok(vals.pop().unwrap())
}

impl IterDrop for DogwoodValueSpec {
    type Item = Self;

    #[inline]
    fn is_leaf(&self) -> bool {
        !matches!(self, DogwoodValueSpec::Array { .. } | DogwoodValueSpec::Obj { .. })
    }

    #[inline]
    fn drain_children(&mut self, stack: &mut Vec<Self>) {
        match self {
            DogwoodValueSpec::Array { items } => {
                for it in std::mem::take(items) {
                    if !it.is_leaf() {
                        stack.push(it);
                    }
                }
            }
            DogwoodValueSpec::Obj { fields } => {
                for (_, it) in std::mem::take(fields) {
                    if !it.is_leaf() {
                        stack.push(it);
                    }
                }
            }
            _ => {}
        }
    }

    #[inline]
    fn drain_item(mut item: Self, stack: &mut Vec<Self>) {
        item.drain_children(stack);
    }
}

impl Drop for DogwoodValueSpec {
    fn drop(&mut self) {
        iter_drop(self);
    }
}

impl Clone for DogwoodValueSpec {
    fn clone(&self) -> Self {
        eval_dw_val_from_spec(self)
    }
}

enum DwValDbgTok<'a> {
    Enter(&'a DogwoodValueSpec),
    Str(&'static str),
    EscStr(&'a str),
}

impl<'a> IterDebugTok<'a> for DwValDbgTok<'a> {
    fn step(self, f: &mut core::fmt::Formatter<'_>, stack: &mut Vec<Self>) -> core::fmt::Result {
        match self {
            Self::Str(s) => f.write_str(s),
            Self::EscStr(s) => core::fmt::Debug::fmt(s, f),
            Self::Enter(node) => match node {
                DogwoodValueSpec::Null => f.write_str("Null"),
                DogwoodValueSpec::Bool { value } => f.debug_struct("Bool").field("value", value).finish(),
                DogwoodValueSpec::Int { value } => f.debug_struct("Int").field("value", value).finish(),
                DogwoodValueSpec::Decimal { raw } => f.debug_struct("Decimal").field("raw", raw).finish(),
                DogwoodValueSpec::Str { value } => f.debug_struct("Str").field("value", value).finish(),
                DogwoodValueSpec::Entity { ty, id } => {
                    f.debug_struct("Entity").field("ty", ty).field("id", id).finish()
                }
                DogwoodValueSpec::Array { items } => {
                    f.write_str("Array { items: [")?;
                    stack.push(Self::Str("] }"));
                    for (idx, it) in items.iter().enumerate().rev() {
                        stack.push(Self::Enter(it));
                        if idx > 0 {
                            stack.push(Self::Str(", "));
                        }
                    }
                    Ok(())
                }
                DogwoodValueSpec::Obj { fields } => {
                    f.write_str("Obj { fields: [")?;
                    stack.push(Self::Str("] }"));
                    for (idx, (k, v)) in fields.iter().enumerate().rev() {
                        stack.push(Self::Str(")"));
                        stack.push(Self::Enter(v));
                        stack.push(Self::Str(", "));
                        stack.push(Self::EscStr(k));
                        stack.push(Self::Str("("));
                        if idx > 0 {
                            stack.push(Self::Str(", "));
                        }
                    }
                    Ok(())
                }
            },
        }
    }
}

impl core::fmt::Debug for DogwoodValueSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_iter_debug(DwValDbgTok::Enter(self), f)
    }
}

impl<'a> IterEqPair<'a> for (&'a DogwoodValueSpec, &'a DogwoodValueSpec) {
    fn step(self, stack: &mut Vec<Self>) -> bool {
        match self {
            (DogwoodValueSpec::Null, DogwoodValueSpec::Null) => true,
            (DogwoodValueSpec::Bool { value: va }, DogwoodValueSpec::Bool { value: vb }) => va == vb,
            (DogwoodValueSpec::Int { value: va }, DogwoodValueSpec::Int { value: vb }) => va == vb,
            (DogwoodValueSpec::Decimal { raw: ra }, DogwoodValueSpec::Decimal { raw: rb }) => ra == rb,
            (DogwoodValueSpec::Str { value: va }, DogwoodValueSpec::Str { value: vb }) => va == vb,
            (
                DogwoodValueSpec::Entity { ty: ta, id: ia },
                DogwoodValueSpec::Entity { ty: tb, id: ib },
            ) => ta == tb && ia == ib,
            (DogwoodValueSpec::Array { items: ia }, DogwoodValueSpec::Array { items: ib }) => {
                if ia.len() != ib.len() {
                    return false;
                }
                for (xa, xb) in ia.iter().zip(ib.iter()).rev() {
                    stack.push((xa, xb));
                }
                true
            }
            (DogwoodValueSpec::Obj { fields: fa }, DogwoodValueSpec::Obj { fields: fb }) => {
                if fa.len() != fb.len() {
                    return false;
                }
                for ((ka, va), (kb, vb)) in fa.iter().zip(fb.iter()).rev() {
                    if ka != kb {
                        return false;
                    }
                    stack.push((va, vb));
                }
                true
            }
            _ => false,
        }
    }
}

impl PartialEq for DogwoodValueSpec {
    fn eq(&self, other: &Self) -> bool {
        iter_eq((self, other))
    }
}

impl Eq for DogwoodValueSpec {}

impl DogwoodValueSpec {
    pub fn to_dogwood_value(&self) -> DogwoodValue {
        eval_dw_val_from_spec(self)
    }
}

// ---------------------------------------------------------------------------
// DogwoodTermSpec & DogwoodFormulaSpec (mutually recursive iterative AST)
// ---------------------------------------------------------------------------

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

pub(super) enum DropDwSpec {
    Term(DogwoodTermSpec),
    Formula(DogwoodFormulaSpec),
}

impl IterDrop for DogwoodTermSpec {
    type Item = DropDwSpec;

    #[inline]
    fn is_leaf(&self) -> bool {
        matches!(
            self,
            DogwoodTermSpec::Var { .. }
                | DogwoodTermSpec::Lit { .. }
                | DogwoodTermSpec::Wildcard
                | DogwoodTermSpec::ContextField { .. }
                | DogwoodTermSpec::ScopeField { .. }
        )
    }

    #[inline]
    fn drain_children(&mut self, stack: &mut Vec<DropDwSpec>) {
        match self {
            DogwoodTermSpec::Array { items } => {
                for it in std::mem::take(items) {
                    if !it.is_leaf() {
                        stack.push(DropDwSpec::Term(it));
                    }
                }
            }
            DogwoodTermSpec::Arith { lhs, rhs, .. } => {
                take_non_leaf(rhs.as_mut(), DogwoodTermSpec::Wildcard, Self::is_leaf, DropDwSpec::Term, stack);
                take_non_leaf(lhs.as_mut(), DogwoodTermSpec::Wildcard, Self::is_leaf, DropDwSpec::Term, stack);
            }
            DogwoodTermSpec::Agg { body, .. } => {
                take_non_leaf(
                    body.as_mut(),
                    DogwoodFormulaSpec::Tp { name: String::new() },
                    DogwoodFormulaSpec::is_leaf,
                    DropDwSpec::Formula,
                    stack,
                );
            }
            _ => {}
        }
    }

    #[inline]
    fn drain_item(item: DropDwSpec, stack: &mut Vec<DropDwSpec>) {
        match item {
            DropDwSpec::Term(mut t) => t.drain_children(stack),
            DropDwSpec::Formula(mut f) => f.drain_children(stack),
        }
    }
}

impl IterDrop for DogwoodFormulaSpec {
    type Item = DropDwSpec;

    #[inline]
    fn is_leaf(&self) -> bool {
        matches!(self, DogwoodFormulaSpec::Tp { .. })
    }

    #[inline]
    fn drain_children(&mut self, stack: &mut Vec<DropDwSpec>) {
        let dummy_f = || DogwoodFormulaSpec::Tp { name: String::new() };
        match self {
            DogwoodFormulaSpec::Predicate { args, .. } => {
                for (_, t) in std::mem::take(args) {
                    if !t.is_leaf() {
                        stack.push(DropDwSpec::Term(t));
                    }
                }
            }
            DogwoodFormulaSpec::And { lhs, rhs }
            | DogwoodFormulaSpec::Or { lhs, rhs }
            | DogwoodFormulaSpec::Since { lhs, rhs, .. } => {
                take_non_leaf(rhs.as_mut(), dummy_f(), Self::is_leaf, DropDwSpec::Formula, stack);
                take_non_leaf(lhs.as_mut(), dummy_f(), Self::is_leaf, DropDwSpec::Formula, stack);
            }
            DogwoodFormulaSpec::Not { inner }
            | DogwoodFormulaSpec::Formerly { inner, .. }
            | DogwoodFormulaSpec::Previous { inner, .. }
            | DogwoodFormulaSpec::Exists { inner, .. } => {
                take_non_leaf(inner.as_mut(), dummy_f(), Self::is_leaf, DropDwSpec::Formula, stack);
            }
            DogwoodFormulaSpec::Comparison { lhs, rhs, .. } => {
                take_non_leaf(rhs, DogwoodTermSpec::Wildcard, DogwoodTermSpec::is_leaf, DropDwSpec::Term, stack);
                take_non_leaf(lhs, DogwoodTermSpec::Wildcard, DogwoodTermSpec::is_leaf, DropDwSpec::Term, stack);
            }
            DogwoodFormulaSpec::Tp { .. } => {}
        }
    }

    #[inline]
    fn drain_item(item: DropDwSpec, stack: &mut Vec<DropDwSpec>) {
        DogwoodTermSpec::drain_item(item, stack);
    }
}

impl Drop for DogwoodTermSpec {
    fn drop(&mut self) {
        iter_drop(self);
    }
}

impl Drop for DogwoodFormulaSpec {
    fn drop(&mut self) {
        iter_drop(self);
    }
}

enum DwAstStep<'a, TIn, FIn, A, G, I, W, C> {
    EnterTerm(&'a TIn),
    EnterFormula(&'a FIn),
    Build(DwAstBuild<A, G, I, W, C>),
}

enum DwAstBuild<A, G, I, W, C> {
    TermArray(usize),
    TermArith(A),
    TermAgg(G, Vec<String>),
    Pred(I, Vec<String>),
    And,
    Or,
    Not,
    Formerly(W),
    Previous(W),
    Since(W),
    Exists(String),
    Comparison(C),
}

trait DwAstBuilder: Sized {
    type Term;
    type Formula;
    type Arith;
    type Agg;
    type Ident;
    type Win;
    type Cmp;

    fn term_var(name: String) -> Self::Term;
    fn term_lit(value: &DogwoodValueSpec) -> Self::Term;
    fn term_wildcard() -> Self::Term;
    fn term_context_field(path: Vec<String>) -> Result<Self::Term, String>;
    fn term_scope_field(path: Vec<String>) -> Result<Self::Term, String>;
    fn term_array(items: Vec<Self::Term>) -> Self::Term;
    fn term_arith(op: Self::Arith, lhs: Box<Self::Term>, rhs: Box<Self::Term>) -> Self::Term;
    fn term_agg(agg: Self::Agg, for_vars: Vec<String>, body: Box<Self::Formula>) -> Self::Term;

    fn formula_tp(name: String) -> Self::Formula;
    fn formula_pred(ident: Self::Ident, args: Vec<(String, Self::Term)>) -> Self::Formula;
    fn formula_and(lhs: Box<Self::Formula>, rhs: Box<Self::Formula>) -> Self::Formula;
    fn formula_or(lhs: Box<Self::Formula>, rhs: Box<Self::Formula>) -> Self::Formula;
    fn formula_not(inner: Box<Self::Formula>) -> Self::Formula;
    fn formula_formerly(win: Self::Win, inner: Box<Self::Formula>) -> Self::Formula;
    fn formula_previous(win: Self::Win, inner: Box<Self::Formula>) -> Self::Formula;
    fn formula_since(win: Self::Win, lhs: Box<Self::Formula>, rhs: Box<Self::Formula>) -> Self::Formula;
    fn formula_exists(var: String, inner: Box<Self::Formula>) -> Self::Formula;
    fn formula_cmp(op: Self::Cmp, lhs: Self::Term, rhs: Self::Term) -> Self::Formula;

    fn conv_arith(op: DogwoodArithSpec) -> Self::Arith;
    fn conv_agg(agg: &DogwoodAggSpec) -> Self::Agg;
    fn conv_ident(ident: &IdentitySpec) -> Self::Ident;
    fn conv_win(win: WindowSpec) -> Self::Win;
    fn conv_cmp(op: CmpOpSpec) -> Self::Cmp;
}

struct DwSpecBuilder;

impl DwAstBuilder for DwSpecBuilder {
    type Term = DogwoodTermSpec;
    type Formula = DogwoodFormulaSpec;
    type Arith = DogwoodArithSpec;
    type Agg = DogwoodAggSpec;
    type Ident = IdentitySpec;
    type Win = WindowSpec;
    type Cmp = CmpOpSpec;

    fn term_var(name: String) -> Self::Term { DogwoodTermSpec::Var { name } }
    fn term_lit(value: &DogwoodValueSpec) -> Self::Term { DogwoodTermSpec::Lit { value: value.clone() } }
    fn term_wildcard() -> Self::Term { DogwoodTermSpec::Wildcard }
    fn term_context_field(path: Vec<String>) -> Result<Self::Term, String> {
        Ok(DogwoodTermSpec::ContextField { path })
    }
    fn term_scope_field(path: Vec<String>) -> Result<Self::Term, String> {
        Ok(DogwoodTermSpec::ScopeField { path })
    }
    fn term_array(items: Vec<Self::Term>) -> Self::Term { DogwoodTermSpec::Array { items } }
    fn term_arith(op: Self::Arith, lhs: Box<Self::Term>, rhs: Box<Self::Term>) -> Self::Term {
        DogwoodTermSpec::Arith { op, lhs, rhs }
    }
    fn term_agg(agg: Self::Agg, for_vars: Vec<String>, body: Box<Self::Formula>) -> Self::Term {
        DogwoodTermSpec::Agg { agg, for_vars, body }
    }

    fn formula_tp(name: String) -> Self::Formula { DogwoodFormulaSpec::Tp { name } }
    fn formula_pred(identity: Self::Ident, args: Vec<(String, Self::Term)>) -> Self::Formula {
        DogwoodFormulaSpec::Predicate { identity, args }
    }
    fn formula_and(lhs: Box<Self::Formula>, rhs: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormulaSpec::And { lhs, rhs }
    }
    fn formula_or(lhs: Box<Self::Formula>, rhs: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormulaSpec::Or { lhs, rhs }
    }
    fn formula_not(inner: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormulaSpec::Not { inner }
    }
    fn formula_formerly(window: Self::Win, inner: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormulaSpec::Formerly { window, inner }
    }
    fn formula_previous(window: Self::Win, inner: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormulaSpec::Previous { window, inner }
    }
    fn formula_since(window: Self::Win, lhs: Box<Self::Formula>, rhs: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormulaSpec::Since { window, lhs, rhs }
    }
    fn formula_exists(var: String, inner: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormulaSpec::Exists { var, inner }
    }
    fn formula_cmp(op: Self::Cmp, lhs: Self::Term, rhs: Self::Term) -> Self::Formula {
        DogwoodFormulaSpec::Comparison { op, lhs, rhs }
    }

    fn conv_arith(op: DogwoodArithSpec) -> Self::Arith { op }
    fn conv_agg(agg: &DogwoodAggSpec) -> Self::Agg { agg.clone() }
    fn conv_ident(ident: &IdentitySpec) -> Self::Ident { ident.clone() }
    fn conv_win(win: WindowSpec) -> Self::Win { win }
    fn conv_cmp(op: CmpOpSpec) -> Self::Cmp { op }
}

struct DwCoreAstBuilder;

impl DwAstBuilder for DwCoreAstBuilder {
    type Term = Term;
    type Formula = DogwoodFormula;
    type Arith = Arith;
    type Agg = Agg;
    type Ident = Identity;
    type Win = Window;
    type Cmp = Cmp;

    fn term_var(name: String) -> Self::Term { Term::Var(name) }
    fn term_lit(value: &DogwoodValueSpec) -> Self::Term { Term::Lit(value.to_dogwood_value()) }
    fn term_wildcard() -> Self::Term { Term::Wildcard }
    fn term_context_field(path: Vec<String>) -> Result<Self::Term, String> {
        if path.is_empty() {
            return Err("context field path must contain at least one segment".to_string());
        }
        Ok(Term::ContextField(path))
    }
    fn term_scope_field(path: Vec<String>) -> Result<Self::Term, String> {
        if path.is_empty() {
            return Err("scope field path must contain at least one segment".to_string());
        }
        Ok(Term::ScopeField(path))
    }
    fn term_array(items: Vec<Self::Term>) -> Self::Term { Term::Array(items) }
    fn term_arith(op: Self::Arith, left: Box<Self::Term>, right: Box<Self::Term>) -> Self::Term {
        Term::Arith { op, left, right }
    }
    fn term_agg(kind: Self::Agg, for_vars: Vec<String>, body: Box<Self::Formula>) -> Self::Term {
        Term::Agg { kind, for_vars, body }
    }

    fn formula_tp(name: String) -> Self::Formula { DogwoodFormula::Tp(name) }
    fn formula_pred(identity: Self::Ident, args: Vec<(String, Self::Term)>) -> Self::Formula {
        DogwoodFormula::Predicate(Predicate { identity, args })
    }
    fn formula_and(lhs: Box<Self::Formula>, rhs: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormula::And(lhs, rhs)
    }
    fn formula_or(lhs: Box<Self::Formula>, rhs: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormula::Or(lhs, rhs)
    }
    fn formula_not(inner: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormula::Not(inner)
    }
    fn formula_formerly(win: Self::Win, inner: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormula::Formerly(win, inner)
    }
    fn formula_previous(win: Self::Win, inner: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormula::Previous(win, inner)
    }
    fn formula_since(win: Self::Win, lhs: Box<Self::Formula>, rhs: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormula::Since(win, lhs, rhs)
    }
    fn formula_exists(var: String, inner: Box<Self::Formula>) -> Self::Formula {
        DogwoodFormula::Exists(var, inner)
    }
    fn formula_cmp(op: Self::Cmp, left: Self::Term, right: Self::Term) -> Self::Formula {
        DogwoodFormula::Comparison { op, left, right }
    }

    fn conv_arith(op: DogwoodArithSpec) -> Self::Arith {
        match op {
            DogwoodArithSpec::Add => Arith::Add,
            DogwoodArithSpec::Sub => Arith::Sub,
            DogwoodArithSpec::Mul => Arith::Mul,
        }
    }
    fn conv_agg(agg: &DogwoodAggSpec) -> Self::Agg {
        match agg {
            DogwoodAggSpec::Sum { column } => Agg::Sum(column.clone()),
            DogwoodAggSpec::Count => Agg::Count,
        }
    }
    fn conv_ident(ident: &IdentitySpec) -> Self::Ident { ident.clone().into() }
    fn conv_win(win: WindowSpec) -> Self::Win { win.into() }
    fn conv_cmp(op: CmpOpSpec) -> Self::Cmp {
        match op {
            CmpOpSpec::Eq => Cmp::Eq,
            CmpOpSpec::Ne => Cmp::Ne,
            CmpOpSpec::Lt => Cmp::Lt,
            CmpOpSpec::Le => Cmp::Le,
            CmpOpSpec::Gt => Cmp::Gt,
            CmpOpSpec::Ge => Cmp::Ge,
        }
    }
}

type DwStepVec<'a, TIn, FIn, B> = Vec<
    DwAstStep<
        'a,
        TIn,
        FIn,
        <B as DwAstBuilder>::Arith,
        <B as DwAstBuilder>::Agg,
        <B as DwAstBuilder>::Ident,
        <B as DwAstBuilder>::Win,
        <B as DwAstBuilder>::Cmp,
    >,
>;

fn eval_dw_ast_postorder<'a, TIn: 'a, FIn: 'a, B: DwAstBuilder>(
    start: DwAstStep<'a, TIn, FIn, B::Arith, B::Agg, B::Ident, B::Win, B::Cmp>,
    mut enter_term: impl FnMut(
        &'a TIn,
        &mut DwStepVec<'a, TIn, FIn, B>,
        &mut Vec<B::Term>,
    ) -> Result<(), String>,
    mut enter_formula: impl FnMut(
        &'a FIn,
        &mut DwStepVec<'a, TIn, FIn, B>,
        &mut Vec<B::Formula>,
    ) -> Result<(), String>,
) -> Result<(Option<B::Term>, Option<B::Formula>), String> {
    let mut ops = vec![start];
    let mut t_vals: Vec<B::Term> = Vec::new();
    let mut f_vals: Vec<B::Formula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            DwAstStep::EnterTerm(t) => enter_term(t, &mut ops, &mut t_vals)?,
            DwAstStep::EnterFormula(f) => enter_formula(f, &mut ops, &mut f_vals)?,
            DwAstStep::Build(b) => match b {
                DwAstBuild::TermArray(n) => {
                    let start = t_vals.len() - n;
                    let items = t_vals.drain(start..).collect();
                    t_vals.push(B::term_array(items));
                }
                DwAstBuild::TermArith(aop) => {
                    let rhs = Box::new(t_vals.pop().unwrap());
                    let lhs = Box::new(t_vals.pop().unwrap());
                    t_vals.push(B::term_arith(aop, lhs, rhs));
                }
                DwAstBuild::TermAgg(agg, for_vars) => {
                    let body = Box::new(f_vals.pop().unwrap());
                    t_vals.push(B::term_agg(agg, for_vars, body));
                }
                DwAstBuild::Pred(ident, keys) => {
                    let start = t_vals.len() - keys.len();
                    let args = keys.into_iter().zip(t_vals.drain(start..)).collect();
                    f_vals.push(B::formula_pred(ident, args));
                }
                DwAstBuild::And => {
                    let rhs = Box::new(f_vals.pop().unwrap());
                    let lhs = Box::new(f_vals.pop().unwrap());
                    f_vals.push(B::formula_and(lhs, rhs));
                }
                DwAstBuild::Or => {
                    let rhs = Box::new(f_vals.pop().unwrap());
                    let lhs = Box::new(f_vals.pop().unwrap());
                    f_vals.push(B::formula_or(lhs, rhs));
                }
                DwAstBuild::Not => {
                    let inner = Box::new(f_vals.pop().unwrap());
                    f_vals.push(B::formula_not(inner));
                }
                DwAstBuild::Formerly(w) => {
                    let inner = Box::new(f_vals.pop().unwrap());
                    f_vals.push(B::formula_formerly(w, inner));
                }
                DwAstBuild::Previous(w) => {
                    let inner = Box::new(f_vals.pop().unwrap());
                    f_vals.push(B::formula_previous(w, inner));
                }
                DwAstBuild::Since(w) => {
                    let rhs = Box::new(f_vals.pop().unwrap());
                    let lhs = Box::new(f_vals.pop().unwrap());
                    f_vals.push(B::formula_since(w, lhs, rhs));
                }
                DwAstBuild::Exists(v) => {
                    let inner = Box::new(f_vals.pop().unwrap());
                    f_vals.push(B::formula_exists(v, inner));
                }
                DwAstBuild::Comparison(op) => {
                    let rhs = t_vals.pop().unwrap();
                    let lhs = t_vals.pop().unwrap();
                    f_vals.push(B::formula_cmp(op, lhs, rhs));
                }
            },
        }
    }
    Ok((t_vals.pop(), f_vals.pop()))
}

fn eval_dw_from_spec<'a, B: DwAstBuilder>(
    start: DwAstStep<'a, DogwoodTermSpec, DogwoodFormulaSpec, B::Arith, B::Agg, B::Ident, B::Win, B::Cmp>,
) -> Result<(Option<B::Term>, Option<B::Formula>), String> {
    eval_dw_ast_postorder::<DogwoodTermSpec, DogwoodFormulaSpec, B>(
        start,
        |t, ops, t_vals| {
            match t {
                DogwoodTermSpec::Var { name } => t_vals.push(B::term_var(name.clone())),
                DogwoodTermSpec::Lit { value } => t_vals.push(B::term_lit(value)),
                DogwoodTermSpec::Wildcard => t_vals.push(B::term_wildcard()),
                DogwoodTermSpec::ContextField { path } => {
                    t_vals.push(B::term_context_field(path.clone())?)
                }
                DogwoodTermSpec::ScopeField { path } => {
                    t_vals.push(B::term_scope_field(path.clone())?)
                }
                DogwoodTermSpec::Array { items } => {
                    ops.push(DwAstStep::Build(DwAstBuild::TermArray(items.len())));
                    for it in items.iter().rev() {
                        ops.push(DwAstStep::EnterTerm(it));
                    }
                }
                DogwoodTermSpec::Arith { op, lhs, rhs } => {
                    ops.push(DwAstStep::Build(DwAstBuild::TermArith(B::conv_arith(*op))));
                    ops.push(DwAstStep::EnterTerm(rhs));
                    ops.push(DwAstStep::EnterTerm(lhs));
                }
                DogwoodTermSpec::Agg { agg, for_vars, body } => {
                    ops.push(DwAstStep::Build(DwAstBuild::TermAgg(
                        B::conv_agg(agg),
                        for_vars.clone(),
                    )));
                    ops.push(DwAstStep::EnterFormula(body));
                }
            }
            Ok(())
        },
        |f, ops, f_vals| {
            match f {
                DogwoodFormulaSpec::Predicate { identity, args } => {
                    let keys = args.iter().map(|(k, _)| k.clone()).collect();
                    ops.push(DwAstStep::Build(DwAstBuild::Pred(B::conv_ident(identity), keys)));
                    for (_, t) in args.iter().rev() {
                        ops.push(DwAstStep::EnterTerm(t));
                    }
                }
                DogwoodFormulaSpec::Tp { name } => f_vals.push(B::formula_tp(name.clone())),
                DogwoodFormulaSpec::And { lhs, rhs } => {
                    ops.push(DwAstStep::Build(DwAstBuild::And));
                    ops.push(DwAstStep::EnterFormula(rhs));
                    ops.push(DwAstStep::EnterFormula(lhs));
                }
                DogwoodFormulaSpec::Or { lhs, rhs } => {
                    ops.push(DwAstStep::Build(DwAstBuild::Or));
                    ops.push(DwAstStep::EnterFormula(rhs));
                    ops.push(DwAstStep::EnterFormula(lhs));
                }
                DogwoodFormulaSpec::Not { inner } => {
                    ops.push(DwAstStep::Build(DwAstBuild::Not));
                    ops.push(DwAstStep::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Formerly { window, inner } => {
                    ops.push(DwAstStep::Build(DwAstBuild::Formerly(B::conv_win(*window))));
                    ops.push(DwAstStep::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Previous { window, inner } => {
                    ops.push(DwAstStep::Build(DwAstBuild::Previous(B::conv_win(*window))));
                    ops.push(DwAstStep::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Since { window, lhs, rhs } => {
                    ops.push(DwAstStep::Build(DwAstBuild::Since(B::conv_win(*window))));
                    ops.push(DwAstStep::EnterFormula(rhs));
                    ops.push(DwAstStep::EnterFormula(lhs));
                }
                DogwoodFormulaSpec::Exists { var, inner } => {
                    ops.push(DwAstStep::Build(DwAstBuild::Exists(var.clone())));
                    ops.push(DwAstStep::EnterFormula(inner));
                }
                DogwoodFormulaSpec::Comparison { op, lhs, rhs } => {
                    ops.push(DwAstStep::Build(DwAstBuild::Comparison(B::conv_cmp(*op))));
                    ops.push(DwAstStep::EnterTerm(rhs));
                    ops.push(DwAstStep::EnterTerm(lhs));
                }
            }
            Ok(())
        },
    )
}

impl Clone for DogwoodTermSpec {
    fn clone(&self) -> Self {
        eval_dw_from_spec::<DwSpecBuilder>(DwAstStep::EnterTerm(self))
            .unwrap()
            .0
            .unwrap()
    }
}

impl Clone for DogwoodFormulaSpec {
    fn clone(&self) -> Self {
        eval_dw_from_spec::<DwSpecBuilder>(DwAstStep::EnterFormula(self))
            .unwrap()
            .1
            .unwrap()
    }
}

impl DogwoodTermSpec {
    pub fn to_term(&self) -> Result<Term, String> {
        Ok(eval_dw_from_spec::<DwCoreAstBuilder>(DwAstStep::EnterTerm(self))?
            .0
            .unwrap())
    }
}

impl DogwoodFormulaSpec {
    pub fn to_formula(&self) -> Result<DogwoodFormula, String> {
        Ok(eval_dw_from_spec::<DwCoreAstBuilder>(DwAstStep::EnterFormula(self))?
            .1
            .unwrap())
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

impl<'a> IterDebugTok<'a> for DwSpecDbgTok<'a> {
    fn step(self, f: &mut core::fmt::Formatter<'_>, stack: &mut Vec<Self>) -> core::fmt::Result {
        match self {
            Self::Str(s) => f.write_str(s),
            Self::EscStr(s) => core::fmt::Debug::fmt(s, f),
            Self::VecStr(v) => core::fmt::Debug::fmt(v, f),
            Self::Identity(id) => core::fmt::Debug::fmt(id, f),
            Self::Arith(op) => core::fmt::Debug::fmt(&op, f),
            Self::Agg(agg) => core::fmt::Debug::fmt(agg, f),
            Self::Cmp(op) => core::fmt::Debug::fmt(&op, f),
            Self::Win(w) => core::fmt::Debug::fmt(&w, f),
            Self::Term(t) => match t {
                DogwoodTermSpec::Var { name } => f.debug_struct("Var").field("name", name).finish(),
                DogwoodTermSpec::Lit { value } => f.debug_struct("Lit").field("value", value).finish(),
                DogwoodTermSpec::Wildcard => f.write_str("Wildcard"),
                DogwoodTermSpec::ContextField { path } => {
                    f.debug_struct("ContextField").field("path", path).finish()
                }
                DogwoodTermSpec::ScopeField { path } => {
                    f.debug_struct("ScopeField").field("path", path).finish()
                }
                DogwoodTermSpec::Array { items } => {
                    f.write_str("Array { items: [")?;
                    stack.push(Self::Str("] }"));
                    for (idx, it) in items.iter().enumerate().rev() {
                        stack.push(Self::Term(it));
                        if idx > 0 {
                            stack.push(Self::Str(", "));
                        }
                    }
                    Ok(())
                }
                DogwoodTermSpec::Arith { op, lhs, rhs } => {
                    f.write_str("Arith { op: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Term(rhs));
                    stack.push(Self::Str(", rhs: "));
                    stack.push(Self::Term(lhs));
                    stack.push(Self::Str(", lhs: "));
                    stack.push(Self::Arith(*op));
                    Ok(())
                }
                DogwoodTermSpec::Agg { agg, for_vars, body } => {
                    f.write_str("Agg { agg: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Formula(body));
                    stack.push(Self::Str(", body: "));
                    stack.push(Self::VecStr(for_vars));
                    stack.push(Self::Str(", for_vars: "));
                    stack.push(Self::Agg(agg));
                    Ok(())
                }
            },
            Self::Formula(node) => match node {
                DogwoodFormulaSpec::Predicate { identity, args } => {
                    f.write_str("Predicate { identity: ")?;
                    stack.push(Self::Str("] }"));
                    for (idx, (k, t)) in args.iter().enumerate().rev() {
                        stack.push(Self::Str(")"));
                        stack.push(Self::Term(t));
                        stack.push(Self::Str(", "));
                        stack.push(Self::EscStr(k));
                        stack.push(Self::Str("("));
                        if idx > 0 {
                            stack.push(Self::Str(", "));
                        }
                    }
                    stack.push(Self::Str(", args: ["));
                    stack.push(Self::Identity(identity));
                    Ok(())
                }
                DogwoodFormulaSpec::Tp { name } => f.debug_struct("Tp").field("name", name).finish(),
                DogwoodFormulaSpec::And { lhs, rhs } | DogwoodFormulaSpec::Or { lhs, rhs } => {
                    let name = if matches!(node, DogwoodFormulaSpec::And { .. }) { "And" } else { "Or" };
                    f.write_str(name)?;
                    f.write_str(" { lhs: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Formula(rhs));
                    stack.push(Self::Str(", rhs: "));
                    stack.push(Self::Formula(lhs));
                    Ok(())
                }
                DogwoodFormulaSpec::Not { inner } => {
                    f.write_str("Not { inner: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Formula(inner));
                    Ok(())
                }
                DogwoodFormulaSpec::Formerly { window, inner }
                | DogwoodFormulaSpec::Previous { window, inner } => {
                    let name = if matches!(node, DogwoodFormulaSpec::Formerly { .. }) {
                        "Formerly"
                    } else {
                        "Previous"
                    };
                    f.write_str(name)?;
                    f.write_str(" { window: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Formula(inner));
                    stack.push(Self::Str(", inner: "));
                    stack.push(Self::Win(*window));
                    Ok(())
                }
                DogwoodFormulaSpec::Since { window, lhs, rhs } => {
                    f.write_str("Since { window: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Formula(rhs));
                    stack.push(Self::Str(", rhs: "));
                    stack.push(Self::Formula(lhs));
                    stack.push(Self::Str(", lhs: "));
                    stack.push(Self::Win(*window));
                    Ok(())
                }
                DogwoodFormulaSpec::Exists { var, inner } => {
                    f.write_str("Exists { var: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Formula(inner));
                    stack.push(Self::Str(", inner: "));
                    stack.push(Self::EscStr(var));
                    Ok(())
                }
                DogwoodFormulaSpec::Comparison { op, lhs, rhs } => {
                    f.write_str("Comparison { op: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Term(rhs));
                    stack.push(Self::Str(", rhs: "));
                    stack.push(Self::Term(lhs));
                    stack.push(Self::Str(", lhs: "));
                    stack.push(Self::Cmp(*op));
                    Ok(())
                }
            },
        }
    }
}

impl core::fmt::Debug for DogwoodTermSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_iter_debug(DwSpecDbgTok::Term(self), f)
    }
}

impl core::fmt::Debug for DogwoodFormulaSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_iter_debug(DwSpecDbgTok::Formula(self), f)
    }
}

enum DwSpecEqPair<'a> {
    Term(&'a DogwoodTermSpec, &'a DogwoodTermSpec),
    Formula(&'a DogwoodFormulaSpec, &'a DogwoodFormulaSpec),
}

impl<'a> IterEqPair<'a> for DwSpecEqPair<'a> {
    fn step(self, stack: &mut Vec<Self>) -> bool {
        match self {
            DwSpecEqPair::Term(a, b) => match (a, b) {
                (DogwoodTermSpec::Var { name: na }, DogwoodTermSpec::Var { name: nb }) => na == nb,
                (DogwoodTermSpec::Lit { value: va }, DogwoodTermSpec::Lit { value: vb }) => va == vb,
                (DogwoodTermSpec::Wildcard, DogwoodTermSpec::Wildcard) => true,
                (DogwoodTermSpec::Array { items: ia }, DogwoodTermSpec::Array { items: ib }) => {
                    if ia.len() != ib.len() {
                        return false;
                    }
                    for (xa, xb) in ia.iter().zip(ib.iter()).rev() {
                        stack.push(DwSpecEqPair::Term(xa, xb));
                    }
                    true
                }
                (
                    DogwoodTermSpec::ContextField { path: pa },
                    DogwoodTermSpec::ContextField { path: pb },
                )
                | (
                    DogwoodTermSpec::ScopeField { path: pa },
                    DogwoodTermSpec::ScopeField { path: pb },
                ) => pa == pb,
                (
                    DogwoodTermSpec::Arith { op: oa, lhs: la, rhs: ra },
                    DogwoodTermSpec::Arith { op: ob, lhs: lb, rhs: rb },
                ) => {
                    if oa != ob {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Term(ra.as_ref(), rb.as_ref()));
                    stack.push(DwSpecEqPair::Term(la.as_ref(), lb.as_ref()));
                    true
                }
                (
                    DogwoodTermSpec::Agg { agg: aa, for_vars: fa, body: ba },
                    DogwoodTermSpec::Agg { agg: ab, for_vars: fb, body: bb },
                ) => {
                    if aa != ab || fa != fb {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Formula(ba.as_ref(), bb.as_ref()));
                    true
                }
                _ => false,
            },
            DwSpecEqPair::Formula(a, b) => match (a, b) {
                (
                    DogwoodFormulaSpec::Predicate { identity: ia, args: aa },
                    DogwoodFormulaSpec::Predicate { identity: ib, args: ab },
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
                    true
                }
                (DogwoodFormulaSpec::Tp { name: na }, DogwoodFormulaSpec::Tp { name: nb }) => na == nb,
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
                    true
                }
                (DogwoodFormulaSpec::Not { inner: ia }, DogwoodFormulaSpec::Not { inner: ib }) => {
                    stack.push(DwSpecEqPair::Formula(ia.as_ref(), ib.as_ref()));
                    true
                }
                (
                    DogwoodFormulaSpec::Formerly { window: wa, inner: ia },
                    DogwoodFormulaSpec::Formerly { window: wb, inner: ib },
                )
                | (
                    DogwoodFormulaSpec::Previous { window: wa, inner: ia },
                    DogwoodFormulaSpec::Previous { window: wb, inner: ib },
                ) => {
                    if wa != wb {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Formula(ia.as_ref(), ib.as_ref()));
                    true
                }
                (
                    DogwoodFormulaSpec::Since { window: wa, lhs: la, rhs: ra },
                    DogwoodFormulaSpec::Since { window: wb, lhs: lb, rhs: rb },
                ) => {
                    if wa != wb {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Formula(ra.as_ref(), rb.as_ref()));
                    stack.push(DwSpecEqPair::Formula(la.as_ref(), lb.as_ref()));
                    true
                }
                (
                    DogwoodFormulaSpec::Exists { var: va, inner: ia },
                    DogwoodFormulaSpec::Exists { var: vb, inner: ib },
                ) => {
                    if va != vb {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Formula(ia.as_ref(), ib.as_ref()));
                    true
                }
                (
                    DogwoodFormulaSpec::Comparison { op: oa, lhs: la, rhs: ra },
                    DogwoodFormulaSpec::Comparison { op: ob, lhs: lb, rhs: rb },
                ) => {
                    if oa != ob {
                        return false;
                    }
                    stack.push(DwSpecEqPair::Term(ra, rb));
                    stack.push(DwSpecEqPair::Term(la, lb));
                    true
                }
                _ => false,
            },
        }
    }
}

impl PartialEq for DogwoodTermSpec {
    fn eq(&self, other: &Self) -> bool {
        iter_eq(DwSpecEqPair::Term(self, other))
    }
}

impl Eq for DogwoodTermSpec {}

impl PartialEq for DogwoodFormulaSpec {
    fn eq(&self, other: &Self) -> bool {
        iter_eq(DwSpecEqPair::Formula(self, other))
    }
}

impl Eq for DogwoodFormulaSpec {}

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

fn convert_path_values(
    items: &[(Vec<String>, DogwoodValueSpec)],
    label: &str,
) -> Result<Vec<(Vec<String>, DogwoodValue)>, String> {
    items
        .iter()
        .map(|(p, v)| {
            if p.is_empty() {
                Err(format!("{label} path must contain at least one segment"))
            } else {
                Ok((p.clone(), v.to_dogwood_value()))
            }
        })
        .collect()
}

impl DogwoodEventSpec {
    pub fn to_event(&self) -> Result<DogwoodEvent, String> {
        Ok(DogwoodEvent {
            ts: self.ts,
            identity: self.identity.clone().into(),
            fields: self
                .fields
                .iter()
                .map(|(k, v)| (k.clone(), v.to_dogwood_value()))
                .collect(),
            context_values: convert_path_values(&self.context_values, "DogwoodEventSpec::context_values")?,
            scope_values: convert_path_values(&self.scope_values, "DogwoodEventSpec::scope_values")?,
        })
    }
}

pub fn parse_dogwood_events_str(raw: &str) -> Result<Vec<DogwoodEvent>, String> {
    const LABELS: TraceJsonLabels = TraceJsonLabels {
        empty_err: "empty Dogwood trace input",
        array_ctx: "Dogwood trace array",
        array_err_prefix: "invalid Dogwood trace JSON array",
        obj_ctx: "Dogwood trace",
        obj_validate_prefix: "invalid single Dogwood event JSON",
        non_container_err: "expected Dogwood JSON event array or JSONL events",
        single_parse_prefix: "invalid Dogwood trace JSON",
        jsonl_parse_prefix: "failed to parse Dogwood JSONL line",
        jsonl_ctx_prefix: "Dogwood JSONL line",
        jsonl_err_prefix: "invalid Dogwood JSONL event on line",
        jsonl_container_err_prefix: "unexpected container object in Dogwood JSONL on line",
    };
    let specs = parse_json_or_jsonl_events(
        raw,
        &LABELS,
        DogwoodEventSpec::from_iter_json_trusted,
        |entries| obj_get(entries, "events").is_some(),
        |val, entries| {
            if obj_get(entries, "events").is_some() {
                return Err(
                    "Dogwood traces expect an array or JSONL of events, not an `events` container"
                        .to_string(),
                );
            }
            let single = DogwoodEventSpec::from_iter_json_trusted(val)
                .map_err(|e| format!("invalid single Dogwood event JSON: {e}"))?;
            Ok(vec![single])
        },
        |events| events,
    )?;
    if specs.is_empty() {
        return Err("Dogwood trace must contain at least one event".to_string());
    }
    specs.into_iter().map(|s| s.to_event()).collect()
}

// ---------------------------------------------------------------------------
// Iterative heap-backed JSON decoders (no serde_json recursion limit / no call-stack recursion)
// ---------------------------------------------------------------------------

#[inline]
pub(super) fn obj_entries<'a>(
    v: &'a IterJsonValue,
    ctx: &str,
) -> Result<&'a [(String, IterJsonValue)], String> {
    v.as_object()
        .ok_or_else(|| format!("{ctx}: expected JSON object"))
}

#[inline]
pub(super) fn obj_get<'a>(entries: &'a [(String, IterJsonValue)], key: &str) -> Option<&'a IterJsonValue> {
    entries.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v)
}

#[inline]
pub(super) fn obj_req<'a>(
    entries: &'a [(String, IterJsonValue)],
    key: &str,
    ctx: &str,
) -> Result<&'a IterJsonValue, String> {
    obj_get(entries, key).ok_or_else(|| format!("missing field `{key}` in {ctx}"))
}

#[inline]
pub(super) fn parse_str<'a>(v: &'a IterJsonValue, ctx: &str) -> Result<&'a str, String> {
    v.as_str().ok_or_else(|| format!("expected string for {ctx}"))
}

#[inline]
pub(super) fn obj_req_str<'a>(
    entries: &'a [(String, IterJsonValue)],
    key: &str,
    ctx: &str,
) -> Result<&'a str, String> {
    parse_str(obj_req(entries, key, ctx)?, ctx)
}

#[inline]
pub(super) fn parse_bool(v: &IterJsonValue, ctx: &str) -> Result<bool, String> {
    v.as_bool().ok_or_else(|| format!("expected boolean for {ctx}"))
}

#[inline]
pub(super) fn parse_i64(v: &IterJsonValue, ctx: &str) -> Result<i64, String> {
    v.as_i64()
        .ok_or_else(|| format!("expected signed 64-bit integer for {ctx}"))
}

#[inline]
pub(super) fn parse_usize(v: &IterJsonValue, ctx: &str) -> Result<usize, String> {
    let n = v
        .as_u64()
        .ok_or_else(|| format!("expected non-negative integer for {ctx}"))?;
    usize::try_from(n).map_err(|_| format!("integer `{n}` overflows usize in {ctx}"))
}

#[inline]
pub(super) fn parse_array<'a>(v: &'a IterJsonValue, ctx: &str) -> Result<&'a [IterJsonValue], String> {
    v.as_array()
        .ok_or_else(|| format!("expected JSON array for {ctx}"))
}

#[inline]
fn parse_pair<'a>(
    v: &'a IterJsonValue,
    ctx: &str,
) -> Result<(&'a IterJsonValue, &'a IterJsonValue), String> {
    let items = parse_array(v, ctx)?;
    if items.len() != 2 {
        return Err(format!("expected 2-element tuple array in {ctx}, got {}", items.len()));
    }
    Ok((&items[0], &items[1]))
}

#[inline]
fn parse_string_vec(v: &IterJsonValue, ctx: &str) -> Result<Vec<String>, String> {
    parse_array(v, ctx)?
        .iter()
        .map(|it| parse_str(it, ctx).map(str::to_owned))
        .collect()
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
pub(super) fn parse_var_id_vec(v: &IterJsonValue, ctx: &str) -> Result<Vec<VarId>, String> {
    parse_array(v, ctx)?
        .iter()
        .map(|it| parse_usize(it, ctx))
        .collect()
}

impl FromIterJsonTrusted for RationalSpec {
    const TYPE_NAME: &'static str = "RationalSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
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
}

impl FromIterJsonTrusted for CmpOpSpec {
    const TYPE_NAME: &'static str = "CmpOpSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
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
}

impl FromIterJsonTrusted for IntervalSpec {
    const TYPE_NAME: &'static str = "IntervalSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "IntervalSpec")?;
        let left = RationalSpec::from_iter_json_trusted(obj_req(entries, "left", "IntervalSpec")?)?;
        let right = match obj_get(entries, "right") {
            None | Some(IterJsonValue::Null) => None,
            Some(rv) => Some(RationalSpec::from_iter_json_trusted(rv)?),
        };
        let left_open = obj_get(entries, "left_open")
            .map(|bv| parse_bool(bv, "IntervalSpec::left_open"))
            .transpose()?
            .unwrap_or(false);
        let right_open = obj_get(entries, "right_open")
            .map(|bv| parse_bool(bv, "IntervalSpec::right_open"))
            .transpose()?
            .unwrap_or(false);
        Ok(IntervalSpec {
            left,
            right,
            left_open,
            right_open,
        })
    }
}

impl FromIterJsonTrusted for PolySpec {
    const TYPE_NAME: &'static str = "PolySpec";

    fn from_iter_json_trusted(root: &IterJsonValue) -> Result<Self, String> {
        eval_poly_postorder(root, |node, ops, vals| {
            let entries = obj_entries(node, "PolySpec")?;
            match obj_req_str(entries, "kind", "PolySpec")? {
                "const" => {
                    let value = RationalSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "value",
                        "PolySpec::Const",
                    )?)?;
                    vals.push(PolySpec::Const { value });
                }
                "var" => {
                    let id = parse_usize(obj_req(entries, "id", "PolySpec::Var")?, "PolySpec::Var::id")?;
                    vals.push(PolySpec::Var { id });
                }
                kind @ ("add" | "sub" | "mul") => {
                    let (ctx, op) = match kind {
                        "add" => ("PolySpec::Add", PolyBinOp::Add),
                        "sub" => ("PolySpec::Sub", PolyBinOp::Sub),
                        _ => ("PolySpec::Mul", PolyBinOp::Mul),
                    };
                    let lhs = obj_req(entries, "lhs", ctx)?;
                    let rhs = obj_req(entries, "rhs", ctx)?;
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(rhs));
                    ops.push(PostOrderOp::Enter(lhs));
                }
                other => {
                    return Err(format!(
                        "unknown PolySpec kind `{}`",
                        format_bounded_snippet(other)
                    ));
                }
            }
            Ok(())
        })
    }
}

impl FromIterJsonTrusted for CoreFormulaSpec {
    const TYPE_NAME: &'static str = "CoreFormulaSpec";

    fn from_iter_json_trusted(root: &IterJsonValue) -> Result<Self, String> {
        eval_core_postorder(root, |node, ops, vals| {
            let entries = obj_entries(node, "CoreFormulaSpec")?;
            match obj_req_str(entries, "kind", "CoreFormulaSpec")? {
                "atom" => {
                    let op = CmpOpSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "op",
                        "CoreFormulaSpec::Atom",
                    )?)?;
                    let lhs = PolySpec::from_iter_json_trusted(obj_req(
                        entries,
                        "lhs",
                        "CoreFormulaSpec::Atom",
                    )?)?;
                    let rhs = PolySpec::from_iter_json_trusted(obj_req(
                        entries,
                        "rhs",
                        "CoreFormulaSpec::Atom",
                    )?)?;
                    vals.push(CoreFormulaSpec::Atom { op, lhs, rhs });
                }
                "rel" => {
                    let rel = obj_req_str(entries, "rel", "CoreFormulaSpec::Rel")?.to_owned();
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
                kind @ ("neg" | "ex_adom" | "ex_r") => {
                    let (ctx, op) = match kind {
                        "neg" => ("CoreFormulaSpec::Neg", CoreOp::Neg),
                        "ex_adom" => ("CoreFormulaSpec::ExAdom", CoreOp::ExAdom),
                        _ => ("CoreFormulaSpec::ExR", CoreOp::ExR),
                    };
                    let inner = obj_req(entries, "inner", ctx)?;
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(inner));
                }
                kind @ ("conj" | "disj") => {
                    let (ctx, op) = if kind == "conj" {
                        ("CoreFormulaSpec::Conj", CoreOp::Conj)
                    } else {
                        ("CoreFormulaSpec::Disj", CoreOp::Disj)
                    };
                    let lhs = obj_req(entries, "lhs", ctx)?;
                    let rhs = obj_req(entries, "rhs", ctx)?;
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(rhs));
                    ops.push(PostOrderOp::Enter(lhs));
                }
                kind @ ("prev" | "once" | "next" | "eventually") => {
                    let ctx = match kind {
                        "prev" => "CoreFormulaSpec::Prev",
                        "once" => "CoreFormulaSpec::Once",
                        "next" => "CoreFormulaSpec::Next",
                        _ => "CoreFormulaSpec::Eventually",
                    };
                    let iv = IntervalSpec::from_iter_json_trusted(obj_req(entries, "interval", ctx)?)?;
                    let inner = obj_req(entries, "inner", ctx)?;
                    let op = match kind {
                        "prev" => CoreOp::Prev(iv),
                        "once" => CoreOp::Once(iv),
                        "next" => CoreOp::Next(iv),
                        _ => CoreOp::Eventually(iv),
                    };
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(inner));
                }
                kind @ ("since" | "until") => {
                    let ctx = if kind == "since" {
                        "CoreFormulaSpec::Since"
                    } else {
                        "CoreFormulaSpec::Until"
                    };
                    let iv = IntervalSpec::from_iter_json_trusted(obj_req(entries, "interval", ctx)?)?;
                    let lhs = obj_req(entries, "lhs", ctx)?;
                    let rhs = obj_req(entries, "rhs", ctx)?;
                    let op = if kind == "since" { CoreOp::Since(iv) } else { CoreOp::Until(iv) };
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(rhs));
                    ops.push(PostOrderOp::Enter(lhs));
                }
                other => {
                    return Err(format!(
                        "unknown CoreFormulaSpec kind `{}`",
                        format_bounded_snippet(other)
                    ));
                }
            }
            Ok(())
        })
    }
}

impl FromIterJsonTrusted for TraceEventSpec {
    const TYPE_NAME: &'static str = "TraceEventSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "TraceEventSpec")?;
        let ts = RationalSpec::from_iter_json_trusted(obj_req(entries, "ts", "TraceEventSpec")?)?;
        let mut relations = BTreeMap::new();
        if let Some(rel_val) = obj_get(entries, "relations") {
            let rel_map = obj_entries(rel_val, "TraceEventSpec::relations")?;
            for (rel_name, tuples_val) in rel_map {
                let raw_tuples = parse_array(tuples_val, "TraceEventSpec::relations tuples")?;
                let mut conv_tuples = Vec::with_capacity(raw_tuples.len());
                for t_val in raw_tuples {
                    let raw_args = parse_array(t_val, "TraceEventSpec tuple")?;
                    let conv_args = raw_args
                        .iter()
                        .map(RationalSpec::from_iter_json_trusted)
                        .collect::<Result<Vec<_>, _>>()?;
                    conv_tuples.push(conv_args);
                }
                relations.insert(rel_name.clone(), conv_tuples);
            }
        }
        Ok(TraceEventSpec { ts, relations })
    }
}

impl FromIterJsonTrusted for TraceSpec {
    const TYPE_NAME: &'static str = "TraceSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "TraceSpec")?;
        let base_idx = obj_get(entries, "base_idx")
            .map(|bv| parse_usize(bv, "TraceSpec::base_idx"))
            .transpose()?
            .unwrap_or(0);
        let raw_events = parse_array(obj_req(entries, "events", "TraceSpec")?, "TraceSpec::events")?;
        let events = raw_events
            .iter()
            .map(TraceEventSpec::from_iter_json_trusted)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(TraceSpec { base_idx, events })
    }
}

impl FromIterJsonTrusted for TemporalEventSpec {
    const TYPE_NAME: &'static str = "TemporalEventSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "TemporalEventSpec")?;
        let ts = RationalSpec::from_iter_json_trusted(obj_req(entries, "ts", "TemporalEventSpec")?)?;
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
}

impl FromIterJsonTrusted for TemporalTraceSpec {
    const TYPE_NAME: &'static str = "TemporalTraceSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "TemporalTraceSpec")?;
        let raw_events = parse_array(
            obj_req(entries, "events", "TemporalTraceSpec")?,
            "TemporalTraceSpec::events",
        )?;
        let events = raw_events
            .iter()
            .map(TemporalEventSpec::from_iter_json_trusted)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(TemporalTraceSpec { events })
    }
}

impl FromIterJsonTrusted for TimeUnitSpec {
    const TYPE_NAME: &'static str = "TimeUnitSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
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
}

impl FromIterJsonTrusted for WindowSpec {
    const TYPE_NAME: &'static str = "WindowSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "WindowSpec")?;
        let amount = parse_i64(obj_req(entries, "amount", "WindowSpec")?, "WindowSpec::amount")?;
        let unit = match obj_get(entries, "unit") {
            None => default_seconds(),
            Some(uv) => TimeUnitSpec::from_iter_json_trusted(uv)?,
        };
        Ok(WindowSpec { amount, unit })
    }
}

impl FromIterJsonTrusted for IdentitySpec {
    const TYPE_NAME: &'static str = "IdentitySpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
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
}

impl FromIterJsonTrusted for DogwoodValueSpec {
    const TYPE_NAME: &'static str = "DogwoodValueSpec";

    fn from_iter_json_trusted(root: &IterJsonValue) -> Result<Self, String> {
        eval_dw_val_postorder(root, |node, ops, vals| {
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
                    raw: obj_req_str(entries, "raw", "DogwoodValueSpec::Decimal")?.to_owned(),
                }),
                "str" => vals.push(DogwoodValueSpec::Str {
                    value: obj_req_str(entries, "value", "DogwoodValueSpec::Str")?.to_owned(),
                }),
                "entity" => vals.push(DogwoodValueSpec::Entity {
                    ty: obj_req_str(entries, "ty", "DogwoodValueSpec::Entity")?.to_owned(),
                    id: obj_req_str(entries, "id", "DogwoodValueSpec::Entity")?.to_owned(),
                }),
                "array" => {
                    let items = parse_array(
                        obj_req(entries, "items", "DogwoodValueSpec::Array")?,
                        "DogwoodValueSpec::Array::items",
                    )?;
                    ops.push(PostOrderOp::Build(DwValOp::Array(items.len())));
                    for it in items.iter().rev() {
                        ops.push(PostOrderOp::Enter(it));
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
                    ops.push(PostOrderOp::Build(DwValOp::Obj(keys)));
                    for val_v in child_vals.into_iter().rev() {
                        ops.push(PostOrderOp::Enter(val_v));
                    }
                }
                other => {
                    return Err(format!(
                        "unknown DogwoodValueSpec type `{}`",
                        format_bounded_snippet(other)
                    ));
                }
            }
            Ok(())
        })
    }
}

impl FromIterJsonTrusted for DogwoodArithSpec {
    const TYPE_NAME: &'static str = "DogwoodArithSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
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
}

impl FromIterJsonTrusted for DogwoodAggSpec {
    const TYPE_NAME: &'static str = "DogwoodAggSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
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
}

fn decode_dw_ast_iter(
    start: DwAstStep<
        '_,
        IterJsonValue,
        IterJsonValue,
        DogwoodArithSpec,
        DogwoodAggSpec,
        IdentitySpec,
        WindowSpec,
        CmpOpSpec,
    >,
) -> Result<(Option<DogwoodTermSpec>, Option<DogwoodFormulaSpec>), String> {
    eval_dw_ast_postorder::<IterJsonValue, IterJsonValue, DwSpecBuilder>(
        start,
        |tv, ops, term_vals| {
            let entries = obj_entries(tv, "DogwoodTermSpec")?;
            match obj_req_str(entries, "kind", "DogwoodTermSpec")? {
                "var" => term_vals.push(DogwoodTermSpec::Var {
                    name: obj_req_str(entries, "name", "DogwoodTermSpec::Var")?.to_owned(),
                }),
                "lit" => term_vals.push(DogwoodTermSpec::Lit {
                    value: DogwoodValueSpec::from_iter_json_trusted(obj_req(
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
                    ops.push(DwAstStep::Build(DwAstBuild::TermArray(items.len())));
                    for it in items.iter().rev() {
                        ops.push(DwAstStep::EnterTerm(it));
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
                    let aop = DogwoodArithSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "op",
                        "DogwoodTermSpec::Arith",
                    )?)?;
                    let lhs = obj_req(entries, "lhs", "DogwoodTermSpec::Arith")?;
                    let rhs = obj_req(entries, "rhs", "DogwoodTermSpec::Arith")?;
                    ops.push(DwAstStep::Build(DwAstBuild::TermArith(aop)));
                    ops.push(DwAstStep::EnterTerm(rhs));
                    ops.push(DwAstStep::EnterTerm(lhs));
                }
                "agg" => {
                    let agg = DogwoodAggSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "agg",
                        "DogwoodTermSpec::Agg",
                    )?)?;
                    let for_vars = match obj_get(entries, "for_vars") {
                        None => Vec::new(),
                        Some(fv) => parse_string_vec(fv, "DogwoodTermSpec::Agg::for_vars")?,
                    };
                    let body = obj_req(entries, "body", "DogwoodTermSpec::Agg")?;
                    ops.push(DwAstStep::Build(DwAstBuild::TermAgg(agg, for_vars)));
                    ops.push(DwAstStep::EnterFormula(body));
                }
                other => {
                    return Err(format!(
                        "unknown DogwoodTermSpec kind `{}`",
                        format_bounded_snippet(other)
                    ));
                }
            }
            Ok(())
        },
        |fv, ops, formula_vals| {
            let entries = obj_entries(fv, "DogwoodFormulaSpec")?;
            match obj_req_str(entries, "kind", "DogwoodFormulaSpec")? {
                "predicate" => {
                    let identity = IdentitySpec::from_iter_json_trusted(obj_req(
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
                            let (k_v, t_v) = parse_pair(pair_v, "DogwoodFormulaSpec::Predicate arg")?;
                            keys.push(parse_str(k_v, "DogwoodFormulaSpec::Predicate arg key")?.to_owned());
                            arg_terms.push(t_v);
                        }
                    }
                    ops.push(DwAstStep::Build(DwAstBuild::Pred(identity, keys)));
                    for t_v in arg_terms.into_iter().rev() {
                        ops.push(DwAstStep::EnterTerm(t_v));
                    }
                }
                "tp" => formula_vals.push(DogwoodFormulaSpec::Tp {
                    name: obj_req_str(entries, "name", "DogwoodFormulaSpec::Tp")?.to_owned(),
                }),
                kind @ ("and" | "or") => {
                    let (ctx, op) = if kind == "and" {
                        ("DogwoodFormulaSpec::And", DwAstBuild::And)
                    } else {
                        ("DogwoodFormulaSpec::Or", DwAstBuild::Or)
                    };
                    let lhs = obj_req(entries, "lhs", ctx)?;
                    let rhs = obj_req(entries, "rhs", ctx)?;
                    ops.push(DwAstStep::Build(op));
                    ops.push(DwAstStep::EnterFormula(rhs));
                    ops.push(DwAstStep::EnterFormula(lhs));
                }
                "not" => {
                    let inner = obj_req(entries, "inner", "DogwoodFormulaSpec::Not")?;
                    ops.push(DwAstStep::Build(DwAstBuild::Not));
                    ops.push(DwAstStep::EnterFormula(inner));
                }
                kind @ ("formerly" | "previous") => {
                    let ctx = if kind == "formerly" {
                        "DogwoodFormulaSpec::Formerly"
                    } else {
                        "DogwoodFormulaSpec::Previous"
                    };
                    let window = WindowSpec::from_iter_json_trusted(obj_req(entries, "window", ctx)?)?;
                    let inner = obj_req(entries, "inner", ctx)?;
                    let op = if kind == "formerly" {
                        DwAstBuild::Formerly(window)
                    } else {
                        DwAstBuild::Previous(window)
                    };
                    ops.push(DwAstStep::Build(op));
                    ops.push(DwAstStep::EnterFormula(inner));
                }
                "since" => {
                    let window = WindowSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "window",
                        "DogwoodFormulaSpec::Since",
                    )?)?;
                    let lhs = obj_req(entries, "lhs", "DogwoodFormulaSpec::Since")?;
                    let rhs = obj_req(entries, "rhs", "DogwoodFormulaSpec::Since")?;
                    ops.push(DwAstStep::Build(DwAstBuild::Since(window)));
                    ops.push(DwAstStep::EnterFormula(rhs));
                    ops.push(DwAstStep::EnterFormula(lhs));
                }
                "exists" => {
                    let var = obj_req_str(entries, "var", "DogwoodFormulaSpec::Exists")?.to_owned();
                    let inner = obj_req(entries, "inner", "DogwoodFormulaSpec::Exists")?;
                    ops.push(DwAstStep::Build(DwAstBuild::Exists(var)));
                    ops.push(DwAstStep::EnterFormula(inner));
                }
                "comparison" => {
                    let cop = CmpOpSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "op",
                        "DogwoodFormulaSpec::Comparison",
                    )?)?;
                    let lhs = obj_req(entries, "lhs", "DogwoodFormulaSpec::Comparison")?;
                    let rhs = obj_req(entries, "rhs", "DogwoodFormulaSpec::Comparison")?;
                    ops.push(DwAstStep::Build(DwAstBuild::Comparison(cop)));
                    ops.push(DwAstStep::EnterTerm(rhs));
                    ops.push(DwAstStep::EnterTerm(lhs));
                }
                other => {
                    return Err(format!(
                        "unknown DogwoodFormulaSpec kind `{}`",
                        format_bounded_snippet(other)
                    ));
                }
            }
            Ok(())
        },
    )
}

impl FromIterJsonTrusted for DogwoodTermSpec {
    const TYPE_NAME: &'static str = "DogwoodTermSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let (t, _) = decode_dw_ast_iter(DwAstStep::EnterTerm(v))?;
        t.ok_or_else(|| "empty DogwoodTermSpec decode output".to_string())
    }
}

impl FromIterJsonTrusted for DogwoodFormulaSpec {
    const TYPE_NAME: &'static str = "DogwoodFormulaSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let (_, f) = decode_dw_ast_iter(DwAstStep::EnterFormula(v))?;
        f.ok_or_else(|| "empty DogwoodFormulaSpec decode output".to_string())
    }
}

impl FromIterJsonTrusted for DogwoodLeafSpec {
    const TYPE_NAME: &'static str = "DogwoodLeafSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "DogwoodLeafSpec")?;
        let id = obj_req_str(entries, "id", "DogwoodLeafSpec")?.to_owned();
        let formula =
            DogwoodFormulaSpec::from_iter_json_trusted(obj_req(entries, "formula", "DogwoodLeafSpec")?)?;
        Ok(DogwoodLeafSpec { id, formula })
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
}

impl FromIterJsonTrusted for DogwoodPolicyFileSpec {
    const TYPE_NAME: &'static str = "DogwoodPolicyFileSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "DogwoodPolicyFileSpec")?;
        let partition_keys = match obj_get(entries, "partition_keys") {
            None => Vec::new(),
            Some(pv) => parse_array(pv, "DogwoodPolicyFileSpec::partition_keys")?
                .iter()
                .map(|item| parse_nonempty_string_vec(item, "DogwoodPolicyFileSpec::partition_keys item"))
                .collect::<Result<Vec<_>, _>>()?,
        };
        let leaves = parse_array(
            obj_req(entries, "leaves", "DogwoodPolicyFileSpec")?,
            "DogwoodPolicyFileSpec::leaves",
        )?
        .iter()
        .map(DogwoodLeafSpec::from_iter_json_trusted)
        .collect::<Result<Vec<_>, _>>()?;
        let spec = DogwoodPolicyFileSpec {
            partition_keys,
            leaves,
        };
        spec.validate_unique_leaf_ids()?;
        Ok(spec)
    }
}

fn parse_dw_val_kv_list<K>(
    entries: &[(String, IterJsonValue)],
    field: &str,
    ctx_item: &str,
    mut parse_key: impl FnMut(&IterJsonValue) -> Result<K, String>,
) -> Result<Vec<(K, DogwoodValueSpec)>, String> {
    match obj_get(entries, field) {
        None => Ok(Vec::new()),
        Some(v) => {
            let arr = parse_array(v, ctx_item)?;
            let mut out = Vec::with_capacity(arr.len());
            for pair_v in arr {
                let (k_v, val_v) = parse_pair(pair_v, ctx_item)?;
                out.push((parse_key(k_v)?, DogwoodValueSpec::from_iter_json_trusted(val_v)?));
            }
            Ok(out)
        }
    }
}

impl FromIterJsonTrusted for DogwoodEventSpec {
    const TYPE_NAME: &'static str = "DogwoodEventSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "DogwoodEventSpec")?;
        let ts = parse_i64(obj_req(entries, "ts", "DogwoodEventSpec")?, "DogwoodEventSpec::ts")?;
        let identity =
            IdentitySpec::from_iter_json_trusted(obj_req(entries, "identity", "DogwoodEventSpec")?)?;
        let fields = parse_dw_val_kv_list(entries, "fields", "DogwoodEventSpec::fields", |k| {
            parse_str(k, "DogwoodEventSpec::fields key").map(str::to_owned)
        })?;
        let context_values = parse_dw_val_kv_list(
            entries,
            "context_values",
            "DogwoodEventSpec::context_values",
            |k| parse_nonempty_string_vec(k, "DogwoodEventSpec::context_values path"),
        )?;
        let scope_values =
            parse_dw_val_kv_list(entries, "scope_values", "DogwoodEventSpec::scope_values", |k| {
                parse_nonempty_string_vec(k, "DogwoodEventSpec::scope_values path")
            })?;
        Ok(DogwoodEventSpec {
            ts,
            identity,
            fields,
            context_values,
            scope_values,
        })
    }
}

impl_from_iter_json!(
    RationalSpec,
    CmpOpSpec,
    IntervalSpec,
    PolySpec,
    CoreFormulaSpec,
    TraceEventSpec,
    TraceSpec,
    TemporalEventSpec,
    TemporalTraceSpec,
    TimeUnitSpec,
    WindowSpec,
    IdentitySpec,
    DogwoodValueSpec,
    DogwoodArithSpec,
    DogwoodAggSpec,
    DogwoodTermSpec,
    DogwoodFormulaSpec,
    DogwoodLeafSpec,
    DogwoodPolicyFileSpec,
    DogwoodEventSpec,
);

pub fn parse_core_formula_str(raw: &str) -> Result<CoreFormulaSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "CoreFormulaSpec")?;
    CoreFormulaSpec::from_iter_json_trusted(&val)
}

pub fn parse_interval_spec_str(raw: &str) -> Result<IntervalSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "IntervalSpec")?;
    IntervalSpec::from_iter_json_trusted(&val)
}

pub fn parse_env_specs_str(raw: &str) -> Result<Vec<RationalSpec>, String> {
    let val = IterJsonValue::parse_unique(raw, "--env")?;
    parse_array(&val, "--env")?
        .iter()
        .map(RationalSpec::from_iter_json_trusted)
        .collect()
}

pub fn parse_dogwood_policy_str(raw: &str) -> Result<DogwoodPolicyFileSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "DogwoodPolicyFileSpec")?;
    DogwoodPolicyFileSpec::from_iter_json_trusted(&val)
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
        let mut seen = BTreeSet::new();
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

pub(super) fn deserialize_via_bounded_seed<'de, T, D>(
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

pub(super) trait SerdeDepthGuard {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        let _ = max_depth;
        false
    }
}

impl SerdeDepthGuard for RationalSpec {}
impl SerdeDepthGuard for CmpOpSpec {}
impl SerdeDepthGuard for IntervalSpec {}
impl SerdeDepthGuard for TraceEventSpec {}
impl SerdeDepthGuard for TraceSpec {}
impl SerdeDepthGuard for TemporalEventSpec {}
impl SerdeDepthGuard for TemporalTraceSpec {}
impl SerdeDepthGuard for TimeUnitSpec {}
impl SerdeDepthGuard for WindowSpec {}
impl SerdeDepthGuard for IdentitySpec {}
impl SerdeDepthGuard for DogwoodArithSpec {}
impl SerdeDepthGuard for DogwoodAggSpec {}

impl SerdeDepthGuard for PolySpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        spec_depth_exceeds_limit(DepthRoot::Poly(self), max_depth)
    }
}
impl SerdeDepthGuard for CoreFormulaSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        spec_depth_exceeds_limit(DepthRoot::Core(self), max_depth)
    }
}
impl SerdeDepthGuard for DogwoodValueSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        spec_depth_exceeds_limit(DepthRoot::DwVal(self), max_depth)
    }
}
impl SerdeDepthGuard for DogwoodTermSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        spec_depth_exceeds_limit(DepthRoot::DwTerm(self), max_depth)
    }
}
impl SerdeDepthGuard for DogwoodFormulaSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        spec_depth_exceeds_limit(DepthRoot::DwFormula(self), max_depth)
    }
}
impl SerdeDepthGuard for DogwoodLeafSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        self.formula.exceeds_serde_depth(max_depth)
    }
}
impl SerdeDepthGuard for DogwoodPolicyFileSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        self.leaves.iter().any(|l| l.formula.exceeds_serde_depth(max_depth))
    }
}
impl SerdeDepthGuard for DogwoodEventSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        self.fields
            .iter()
            .map(|(_, v)| v)
            .chain(self.context_values.iter().map(|(_, v)| v))
            .chain(self.scope_values.iter().map(|(_, v)| v))
            .any(|v| v.exceeds_serde_depth(max_depth))
    }
}

macro_rules! impl_deserialize_spec {
    ($($ty:ty),* $(,)?) => {
        $(
            impl<'de> Deserialize<'de> for $ty {
                fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                    deserialize_via_bounded_seed(deserializer, |val| {
                        let spec = Self::from_iter_json_trusted(val)?;
                        if spec.exceeds_serde_depth(SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
                            return Err(SERDE_DEPTH_ERR.to_string());
                        }
                        Ok(spec)
                    })
                }
            }
        )*
    };
}

impl_deserialize_spec!(
    RationalSpec,
    CmpOpSpec,
    IntervalSpec,
    PolySpec,
    CoreFormulaSpec,
    TraceEventSpec,
    TraceSpec,
    TemporalEventSpec,
    TemporalTraceSpec,
    TimeUnitSpec,
    WindowSpec,
    IdentitySpec,
    DogwoodValueSpec,
    DogwoodTermSpec,
    DogwoodArithSpec,
    DogwoodAggSpec,
    DogwoodFormulaSpec,
    DogwoodLeafSpec,
    DogwoodPolicyFileSpec,
    DogwoodEventSpec,
);

// ---------------------------------------------------------------------------
// Iterative heap-backed JSON serialization & depth-guarded `serde::Serialize`
// ---------------------------------------------------------------------------

pub(super) const SAFE_SERDE_SERIALIZER_MAX_DEPTH: usize = 64;
pub(super) const SERDE_DEPTH_ERR: &str =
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

pub(super) struct Bounded<'a, T: ?Sized>(pub(super) &'a T);
struct BoundedPair<'a, V>(&'a str, &'a V);
struct BoundedPairs<'a, V>(&'a [(String, V)]);

macro_rules! ser_map {
    ($ser:expr, $n:expr $(, $k:expr => $v:expr)* $(,)?) => {{
        use serde::ser::SerializeMap;
        let mut map = $ser.serialize_map(Some($n))?;
        $(map.serialize_entry($k, $v)?;)*
        map.end()
    }};
}

impl<T> serde::Serialize for Bounded<'_, [T]>
where
    for<'a> Bounded<'a, T>: serde::Serialize,
{
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.0.len()))?;
        for item in self.0 {
            seq.serialize_element(&Bounded(item))?;
        }
        seq.end()
    }
}

impl<V> serde::Serialize for BoundedPair<'_, V>
where
    for<'a> Bounded<'a, V>: serde::Serialize,
{
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(2))?;
        seq.serialize_element(self.0)?;
        seq.serialize_element(&Bounded(self.1))?;
        seq.end()
    }
}

impl<V> serde::Serialize for BoundedPairs<'_, V>
where
    for<'a> Bounded<'a, V>: serde::Serialize,
{
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.0.len()))?;
        for (k, v) in self.0 {
            seq.serialize_element(&BoundedPair(k, v))?;
        }
        seq.end()
    }
}

impl serde::Serialize for Bounded<'_, PolySpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            PolySpec::Const { value } => ser_map!(s, 2, "kind" => "const", "value" => value),
            PolySpec::Var { id } => ser_map!(s, 2, "kind" => "var", "id" => id),
            PolySpec::Add { lhs, rhs } => ser_map!(s, 3, "kind" => "add", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            PolySpec::Sub { lhs, rhs } => ser_map!(s, 3, "kind" => "sub", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            PolySpec::Mul { lhs, rhs } => ser_map!(s, 3, "kind" => "mul", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
        }
    }
}

impl serde::Serialize for Bounded<'_, CoreFormulaSpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            CoreFormulaSpec::Atom { op, lhs, rhs } => {
                ser_map!(s, 4, "kind" => "atom", "op" => op, "lhs" => &Bounded(lhs), "rhs" => &Bounded(rhs))
            }
            CoreFormulaSpec::Rel { rel, args } => ser_map!(s, 3, "kind" => "rel", "rel" => rel, "args" => args),
            CoreFormulaSpec::Tp { var } => ser_map!(s, 2, "kind" => "tp", "var" => var),
            CoreFormulaSpec::Neg { inner } => ser_map!(s, 2, "kind" => "neg", "inner" => &Bounded(inner.as_ref())),
            CoreFormulaSpec::Conj { lhs, rhs } => ser_map!(s, 3, "kind" => "conj", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            CoreFormulaSpec::Disj { lhs, rhs } => ser_map!(s, 3, "kind" => "disj", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            CoreFormulaSpec::Prev { interval, inner } => ser_map!(s, 3, "kind" => "prev", "interval" => interval, "inner" => &Bounded(inner.as_ref())),
            CoreFormulaSpec::Once { interval, inner } => ser_map!(s, 3, "kind" => "once", "interval" => interval, "inner" => &Bounded(inner.as_ref())),
            CoreFormulaSpec::Since { interval, lhs, rhs } => ser_map!(s, 4, "kind" => "since", "interval" => interval, "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            CoreFormulaSpec::Next { interval, inner } => ser_map!(s, 3, "kind" => "next", "interval" => interval, "inner" => &Bounded(inner.as_ref())),
            CoreFormulaSpec::Eventually { interval, inner } => ser_map!(s, 3, "kind" => "eventually", "interval" => interval, "inner" => &Bounded(inner.as_ref())),
            CoreFormulaSpec::Until { interval, lhs, rhs } => ser_map!(s, 4, "kind" => "until", "interval" => interval, "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            CoreFormulaSpec::ExAdom { inner } => ser_map!(s, 2, "kind" => "ex_adom", "inner" => &Bounded(inner.as_ref())),
            CoreFormulaSpec::ExR { inner } => ser_map!(s, 2, "kind" => "ex_r", "inner" => &Bounded(inner.as_ref())),
        }
    }
}

impl serde::Serialize for Bounded<'_, DogwoodValueSpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            DogwoodValueSpec::Null => ser_map!(s, 1, "type" => "null"),
            DogwoodValueSpec::Bool { value } => ser_map!(s, 2, "type" => "bool", "value" => value),
            DogwoodValueSpec::Int { value } => ser_map!(s, 2, "type" => "int", "value" => value),
            DogwoodValueSpec::Decimal { raw } => ser_map!(s, 2, "type" => "decimal", "raw" => raw),
            DogwoodValueSpec::Str { value } => ser_map!(s, 2, "type" => "str", "value" => value),
            DogwoodValueSpec::Entity { ty, id } => ser_map!(s, 3, "type" => "entity", "ty" => ty, "id" => id),
            DogwoodValueSpec::Array { items } => ser_map!(s, 2, "type" => "array", "items" => &Bounded(items.as_slice())),
            DogwoodValueSpec::Obj { fields } => ser_map!(s, 2, "type" => "obj", "fields" => &BoundedPairs(fields)),
        }
    }
}

impl serde::Serialize for Bounded<'_, DogwoodTermSpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            DogwoodTermSpec::Var { name } => ser_map!(s, 2, "kind" => "var", "name" => name),
            DogwoodTermSpec::Lit { value } => ser_map!(s, 2, "kind" => "lit", "value" => &Bounded(value)),
            DogwoodTermSpec::Wildcard => ser_map!(s, 1, "kind" => "wildcard"),
            DogwoodTermSpec::Array { items } => ser_map!(s, 2, "kind" => "array", "items" => &Bounded(items.as_slice())),
            DogwoodTermSpec::ContextField { path } => ser_map!(s, 2, "kind" => "context_field", "path" => path),
            DogwoodTermSpec::ScopeField { path } => ser_map!(s, 2, "kind" => "scope_field", "path" => path),
            DogwoodTermSpec::Arith { op, lhs, rhs } => ser_map!(s, 4, "kind" => "arith", "op" => op, "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            DogwoodTermSpec::Agg { agg, for_vars, body } => ser_map!(s, 4, "kind" => "agg", "agg" => agg, "for_vars" => for_vars, "body" => &Bounded(body.as_ref())),
        }
    }
}

impl serde::Serialize for Bounded<'_, DogwoodFormulaSpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            DogwoodFormulaSpec::Predicate { identity, args } => ser_map!(s, 3, "kind" => "predicate", "identity" => identity, "args" => &BoundedPairs(args)),
            DogwoodFormulaSpec::Tp { name } => ser_map!(s, 2, "kind" => "tp", "name" => name),
            DogwoodFormulaSpec::And { lhs, rhs } => ser_map!(s, 3, "kind" => "and", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            DogwoodFormulaSpec::Or { lhs, rhs } => ser_map!(s, 3, "kind" => "or", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            DogwoodFormulaSpec::Not { inner } => ser_map!(s, 2, "kind" => "not", "inner" => &Bounded(inner.as_ref())),
            DogwoodFormulaSpec::Formerly { window, inner } => ser_map!(s, 3, "kind" => "formerly", "window" => window, "inner" => &Bounded(inner.as_ref())),
            DogwoodFormulaSpec::Previous { window, inner } => ser_map!(s, 3, "kind" => "previous", "window" => window, "inner" => &Bounded(inner.as_ref())),
            DogwoodFormulaSpec::Since { window, lhs, rhs } => ser_map!(s, 4, "kind" => "since", "window" => window, "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref())),
            DogwoodFormulaSpec::Exists { var, inner } => ser_map!(s, 3, "kind" => "exists", "var" => var, "inner" => &Bounded(inner.as_ref())),
            DogwoodFormulaSpec::Comparison { op, lhs, rhs } => ser_map!(s, 4, "kind" => "comparison", "op" => op, "lhs" => &Bounded(lhs), "rhs" => &Bounded(rhs)),
        }
    }
}

macro_rules! impl_bounded_serialize {
    ($($ty:ty),* $(,)?) => {
        $(
            impl serde::Serialize for $ty {
                fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                    if self.exceeds_serde_depth(SAFE_SERDE_SERIALIZER_MAX_DEPTH) {
                        return Err(serde::ser::Error::custom(SERDE_DEPTH_ERR));
                    }
                    Bounded(self).serialize(serializer)
                }
            }
        )*
    };
}

impl_bounded_serialize!(
    PolySpec,
    CoreFormulaSpec,
    DogwoodValueSpec,
    DogwoodTermSpec,
    DogwoodFormulaSpec,
);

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

fn push_slice<'a, T>(
    stack: &mut Vec<JsonSerTok<'a>>,
    items: &'a [T],
    wrap: fn(&'a T) -> JsonSerTok<'a>,
) {
    stack.push(JsonSerTok::Bytes(b"]"));
    for (idx, it) in items.iter().enumerate().rev() {
        stack.push(wrap(it));
        if idx > 0 {
            stack.push(JsonSerTok::Bytes(b","));
        }
    }
    stack.push(JsonSerTok::Bytes(b"["));
}

fn push_str_slice<'a>(stack: &mut Vec<JsonSerTok<'a>>, items: &'a [String]) {
    push_slice(stack, items, |s| JsonSerTok::Str(s.as_str()));
}

fn push_kv_slice<'a, V>(
    stack: &mut Vec<JsonSerTok<'a>>,
    items: &'a [(String, V)],
    wrap: fn(&'a V) -> JsonSerTok<'a>,
) {
    stack.push(JsonSerTok::Bytes(b"]"));
    for (idx, (k, v)) in items.iter().enumerate().rev() {
        stack.push(JsonSerTok::Bytes(b"]"));
        stack.push(wrap(v));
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

macro_rules! push_toks {
    ($stack:expr $(, $tok:expr)* $(,)?) => {{
        $( $stack.push($tok); )*
    }};
}

fn write_spec_toks<'a>(
    mut stack: Vec<JsonSerTok<'a>>,
    w: &mut impl std::io::Write,
) -> std::io::Result<()> {
    while let Some(tok) = stack.pop() {
        match tok {
            JsonSerTok::Bytes(bs) => w.write_all(bs)?,
            JsonSerTok::Str(s) => write_escaped_str(w, s)?,
            JsonSerTok::Usize(u) => write!(w, "{u}")?,
            JsonSerTok::I64(n) => write!(w, "{n}")?,
            JsonSerTok::Bool(b) => w.write_all(if b { b"true" } else { b"false" })?,
            JsonSerTok::Rat(r) => match r {
                RationalSpec::Int(n) => write!(w, "{n}")?,
                RationalSpec::Text(s) => write_escaped_str(w, s)?,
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
            JsonSerTok::Interval(iv) => push_toks!(
                stack,
                JsonSerTok::Bytes(b"}"),
                JsonSerTok::Bool(iv.right_open),
                JsonSerTok::Bytes(b",\"right_open\":"),
                JsonSerTok::Bool(iv.left_open),
                JsonSerTok::Bytes(b",\"left_open\":"),
                match &iv.right {
                    Some(r) => JsonSerTok::Rat(r),
                    None => JsonSerTok::Bytes(b"null"),
                },
                JsonSerTok::Bytes(b",\"right\":"),
                JsonSerTok::Rat(&iv.left),
                JsonSerTok::Bytes(b"{\"left\":")
            ),
            JsonSerTok::Poly(p) => match p {
                PolySpec::Const { value } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::Rat(value),
                    JsonSerTok::Bytes(b"{\"kind\":\"const\",\"value\":")
                ),
                PolySpec::Var { id } => write!(w, "{{\"kind\":\"var\",\"id\":{id}}}")?,
                PolySpec::Add { lhs, rhs } | PolySpec::Sub { lhs, rhs } | PolySpec::Mul { lhs, rhs } => {
                    let head: &'static [u8] = match p {
                        PolySpec::Add { .. } => b"{\"kind\":\"add\",\"lhs\":",
                        PolySpec::Sub { .. } => b"{\"kind\":\"sub\",\"lhs\":",
                        _ => b"{\"kind\":\"mul\",\"lhs\":",
                    };
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b"}"),
                        JsonSerTok::Poly(rhs),
                        JsonSerTok::Bytes(b",\"rhs\":"),
                        JsonSerTok::Poly(lhs),
                        JsonSerTok::Bytes(head)
                    );
                }
            },
            JsonSerTok::Core(c) => match c {
                CoreFormulaSpec::Atom { op, lhs, rhs } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::Poly(rhs),
                    JsonSerTok::Bytes(b",\"rhs\":"),
                    JsonSerTok::Poly(lhs),
                    JsonSerTok::Bytes(b",\"lhs\":"),
                    JsonSerTok::Cmp(*op),
                    JsonSerTok::Bytes(b"{\"kind\":\"atom\",\"op\":")
                ),
                CoreFormulaSpec::Rel { rel, args } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    push_slice(&mut stack, args, |v| JsonSerTok::Usize(*v));
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b",\"args\":"),
                        JsonSerTok::Str(rel),
                        JsonSerTok::Bytes(b"{\"kind\":\"rel\",\"rel\":")
                    );
                }
                CoreFormulaSpec::Tp { var } => write!(w, "{{\"kind\":\"tp\",\"var\":{var}}}")?,
                CoreFormulaSpec::Neg { inner }
                | CoreFormulaSpec::ExAdom { inner }
                | CoreFormulaSpec::ExR { inner } => {
                    let head: &'static [u8] = match c {
                        CoreFormulaSpec::Neg { .. } => b"{\"kind\":\"neg\",\"inner\":",
                        CoreFormulaSpec::ExAdom { .. } => b"{\"kind\":\"ex_adom\",\"inner\":",
                        _ => b"{\"kind\":\"ex_r\",\"inner\":",
                    };
                    push_toks!(stack, JsonSerTok::Bytes(b"}"), JsonSerTok::Core(inner), JsonSerTok::Bytes(head));
                }
                CoreFormulaSpec::Conj { lhs, rhs } | CoreFormulaSpec::Disj { lhs, rhs } => {
                    let head: &'static [u8] = if matches!(c, CoreFormulaSpec::Conj { .. }) {
                        b"{\"kind\":\"conj\",\"lhs\":"
                    } else {
                        b"{\"kind\":\"disj\",\"lhs\":"
                    };
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b"}"),
                        JsonSerTok::Core(rhs),
                        JsonSerTok::Bytes(b",\"rhs\":"),
                        JsonSerTok::Core(lhs),
                        JsonSerTok::Bytes(head)
                    );
                }
                CoreFormulaSpec::Prev { interval, inner }
                | CoreFormulaSpec::Once { interval, inner }
                | CoreFormulaSpec::Next { interval, inner }
                | CoreFormulaSpec::Eventually { interval, inner } => {
                    let head: &'static [u8] = match c {
                        CoreFormulaSpec::Prev { .. } => b"{\"kind\":\"prev\",\"interval\":",
                        CoreFormulaSpec::Once { .. } => b"{\"kind\":\"once\",\"interval\":",
                        CoreFormulaSpec::Next { .. } => b"{\"kind\":\"next\",\"interval\":",
                        _ => b"{\"kind\":\"eventually\",\"interval\":",
                    };
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b"}"),
                        JsonSerTok::Core(inner),
                        JsonSerTok::Bytes(b",\"inner\":"),
                        JsonSerTok::Interval(interval),
                        JsonSerTok::Bytes(head)
                    );
                }
                CoreFormulaSpec::Since { interval, lhs, rhs }
                | CoreFormulaSpec::Until { interval, lhs, rhs } => {
                    let head: &'static [u8] = if matches!(c, CoreFormulaSpec::Since { .. }) {
                        b"{\"kind\":\"since\",\"interval\":"
                    } else {
                        b"{\"kind\":\"until\",\"interval\":"
                    };
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b"}"),
                        JsonSerTok::Core(rhs),
                        JsonSerTok::Bytes(b",\"rhs\":"),
                        JsonSerTok::Core(lhs),
                        JsonSerTok::Bytes(b",\"lhs\":"),
                        JsonSerTok::Interval(interval),
                        JsonSerTok::Bytes(head)
                    );
                }
            },
            JsonSerTok::Ident(id) => {
                push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::Str(&id.kind),
                    JsonSerTok::Bytes(b",\"kind\":"),
                    JsonSerTok::Str(&id.action),
                    JsonSerTok::Bytes(b",\"action\":")
                );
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
                DogwoodAggSpec::Sum { column } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::Str(column),
                    JsonSerTok::Bytes(b"{\"kind\":\"sum\",\"column\":")
                ),
                DogwoodAggSpec::Count => w.write_all(b"{\"kind\":\"count\"}")?,
            },
            JsonSerTok::DwVal(v) => match v {
                DogwoodValueSpec::Null => w.write_all(b"{\"type\":\"null\"}")?,
                DogwoodValueSpec::Bool { value } => w.write_all(if *value {
                    b"{\"type\":\"bool\",\"value\":true}"
                } else {
                    b"{\"type\":\"bool\",\"value\":false}"
                })?,
                DogwoodValueSpec::Int { value } => write!(w, "{{\"type\":\"int\",\"value\":{value}}}")?,
                DogwoodValueSpec::Decimal { raw } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::Str(raw),
                    JsonSerTok::Bytes(b"{\"type\":\"decimal\",\"raw\":")
                ),
                DogwoodValueSpec::Str { value } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::Str(value),
                    JsonSerTok::Bytes(b"{\"type\":\"str\",\"value\":")
                ),
                DogwoodValueSpec::Entity { ty, id } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::Str(id),
                    JsonSerTok::Bytes(b",\"id\":"),
                    JsonSerTok::Str(ty),
                    JsonSerTok::Bytes(b"{\"type\":\"entity\",\"ty\":")
                ),
                DogwoodValueSpec::Array { items } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    push_slice(&mut stack, items, JsonSerTok::DwVal);
                    stack.push(JsonSerTok::Bytes(b"{\"type\":\"array\",\"items\":"));
                }
                DogwoodValueSpec::Obj { fields } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    push_kv_slice(&mut stack, fields, JsonSerTok::DwVal);
                    stack.push(JsonSerTok::Bytes(b"{\"type\":\"obj\",\"fields\":"));
                }
            },
            JsonSerTok::DwTerm(t) => match t {
                DogwoodTermSpec::Var { name } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::Str(name),
                    JsonSerTok::Bytes(b"{\"kind\":\"var\",\"name\":")
                ),
                DogwoodTermSpec::Lit { value } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::DwVal(value),
                    JsonSerTok::Bytes(b"{\"kind\":\"lit\",\"value\":")
                ),
                DogwoodTermSpec::Wildcard => w.write_all(b"{\"kind\":\"wildcard\"}")?,
                DogwoodTermSpec::Array { items } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    push_slice(&mut stack, items, JsonSerTok::DwTerm);
                    stack.push(JsonSerTok::Bytes(b"{\"kind\":\"array\",\"items\":"));
                }
                DogwoodTermSpec::ContextField { path } | DogwoodTermSpec::ScopeField { path } => {
                    let head: &'static [u8] = if matches!(t, DogwoodTermSpec::ContextField { .. }) {
                        b"{\"kind\":\"context_field\",\"path\":"
                    } else {
                        b"{\"kind\":\"scope_field\",\"path\":"
                    };
                    stack.push(JsonSerTok::Bytes(b"}"));
                    push_str_slice(&mut stack, path);
                    stack.push(JsonSerTok::Bytes(head));
                }
                DogwoodTermSpec::Arith { op, lhs, rhs } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::DwTerm(rhs),
                    JsonSerTok::Bytes(b",\"rhs\":"),
                    JsonSerTok::DwTerm(lhs),
                    JsonSerTok::Bytes(b",\"lhs\":"),
                    JsonSerTok::DwArith(*op),
                    JsonSerTok::Bytes(b"{\"kind\":\"arith\",\"op\":")
                ),
                DogwoodTermSpec::Agg { agg, for_vars, body } => {
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b"}"),
                        JsonSerTok::DwFormula(body),
                        JsonSerTok::Bytes(b",\"body\":")
                    );
                    push_str_slice(&mut stack, for_vars);
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b",\"for_vars\":"),
                        JsonSerTok::DwAgg(agg),
                        JsonSerTok::Bytes(b"{\"kind\":\"agg\",\"agg\":")
                    );
                }
            },
            JsonSerTok::DwFormula(f) => match f {
                DogwoodFormulaSpec::Predicate { identity, args } => {
                    stack.push(JsonSerTok::Bytes(b"}"));
                    push_kv_slice(&mut stack, args, JsonSerTok::DwTerm);
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b",\"args\":"),
                        JsonSerTok::Ident(identity),
                        JsonSerTok::Bytes(b"{\"kind\":\"predicate\",\"identity\":")
                    );
                }
                DogwoodFormulaSpec::Tp { name } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::Str(name),
                    JsonSerTok::Bytes(b"{\"kind\":\"tp\",\"name\":")
                ),
                DogwoodFormulaSpec::And { lhs, rhs } | DogwoodFormulaSpec::Or { lhs, rhs } => {
                    let head: &'static [u8] = if matches!(f, DogwoodFormulaSpec::And { .. }) {
                        b"{\"kind\":\"and\",\"lhs\":"
                    } else {
                        b"{\"kind\":\"or\",\"lhs\":"
                    };
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b"}"),
                        JsonSerTok::DwFormula(rhs),
                        JsonSerTok::Bytes(b",\"rhs\":"),
                        JsonSerTok::DwFormula(lhs),
                        JsonSerTok::Bytes(head)
                    );
                }
                DogwoodFormulaSpec::Not { inner } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::DwFormula(inner),
                    JsonSerTok::Bytes(b"{\"kind\":\"not\",\"inner\":")
                ),
                DogwoodFormulaSpec::Formerly { window, inner }
                | DogwoodFormulaSpec::Previous { window, inner } => {
                    let head: &'static [u8] = if matches!(f, DogwoodFormulaSpec::Formerly { .. }) {
                        b"{\"kind\":\"formerly\",\"window\":"
                    } else {
                        b"{\"kind\":\"previous\",\"window\":"
                    };
                    push_toks!(
                        stack,
                        JsonSerTok::Bytes(b"}"),
                        JsonSerTok::DwFormula(inner),
                        JsonSerTok::Bytes(b",\"inner\":"),
                        JsonSerTok::Window(window),
                        JsonSerTok::Bytes(head)
                    );
                }
                DogwoodFormulaSpec::Since { window, lhs, rhs } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::DwFormula(rhs),
                    JsonSerTok::Bytes(b",\"rhs\":"),
                    JsonSerTok::DwFormula(lhs),
                    JsonSerTok::Bytes(b",\"lhs\":"),
                    JsonSerTok::Window(window),
                    JsonSerTok::Bytes(b"{\"kind\":\"since\",\"window\":")
                ),
                DogwoodFormulaSpec::Exists { var, inner } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::DwFormula(inner),
                    JsonSerTok::Bytes(b",\"inner\":"),
                    JsonSerTok::Str(var),
                    JsonSerTok::Bytes(b"{\"kind\":\"exists\",\"var\":")
                ),
                DogwoodFormulaSpec::Comparison { op, lhs, rhs } => push_toks!(
                    stack,
                    JsonSerTok::Bytes(b"}"),
                    JsonSerTok::DwTerm(rhs),
                    JsonSerTok::Bytes(b",\"rhs\":"),
                    JsonSerTok::DwTerm(lhs),
                    JsonSerTok::Bytes(b",\"lhs\":"),
                    JsonSerTok::Cmp(*op),
                    JsonSerTok::Bytes(b"{\"kind\":\"comparison\",\"op\":")
                ),
            },
            JsonSerTok::DwLeaf(leaf) => push_toks!(
                stack,
                JsonSerTok::Bytes(b"}"),
                JsonSerTok::DwFormula(&leaf.formula),
                JsonSerTok::Bytes(b",\"formula\":"),
                JsonSerTok::Str(&leaf.id),
                JsonSerTok::Bytes(b"{\"id\":")
            ),
            JsonSerTok::DwPolicy(pol) => {
                stack.push(JsonSerTok::Bytes(b"}"));
                push_slice(&mut stack, &pol.leaves, JsonSerTok::DwLeaf);
                push_toks!(stack, JsonSerTok::Bytes(b",\"leaves\":"), JsonSerTok::Bytes(b"]"));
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
                push_kv_slice(&mut stack, &ev.fields, JsonSerTok::DwVal);
                push_toks!(
                    stack,
                    JsonSerTok::Bytes(b",\"fields\":"),
                    JsonSerTok::Ident(&ev.identity),
                    JsonSerTok::Bytes(b",\"identity\":"),
                    JsonSerTok::I64(ev.ts),
                    JsonSerTok::Bytes(b"{\"ts\":")
                );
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

macro_rules! impl_write_json {
    ($($ty:ty => $tok:path),* $(,)?) => {
        $(
            impl $ty {
                pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
                    write_spec_toks(vec![$tok(self)], w)
                }

                pub fn to_json_string(&self) -> String {
                    to_json_string_via($tok(self))
                }
            }
        )*
    };
}

impl_write_json!(
    PolySpec => JsonSerTok::Poly,
    CoreFormulaSpec => JsonSerTok::Core,
    DogwoodValueSpec => JsonSerTok::DwVal,
    DogwoodTermSpec => JsonSerTok::DwTerm,
    DogwoodFormulaSpec => JsonSerTok::DwFormula,
    DogwoodLeafSpec => JsonSerTok::DwLeaf,
    DogwoodPolicyFileSpec => JsonSerTok::DwPolicy,
    DogwoodEventSpec => JsonSerTok::DwEvent,
);

pub(super) use impl_bounded_serialize;
pub(super) use impl_deserialize_spec;
pub(super) use impl_from_iter_json;
pub(super) use push_toks;
pub(super) use ser_map;
pub use crate::schema_ext::*;
