//! Extended JSON schemas for Presburger LIA (`IntFormula`, `IntIndexedTrace`)
//! and Route-3 1D NRA certified interval filtering (`BoolNRA`, `NraFilterBatch`).

use std::collections::BTreeMap;

use crv_core::formula::VarId;
use crv_core::int_num::ExactInt;
use crv_core::interval::Interval;
use crv_core::iter_json::{IterJsonValue, write_escaped_str};
use crv_core::lia_compiler::{IntArithAtom, IntFormula, IntIndexedTrace, IntPoly, IntSnapshot};
use crv_core::nra_rqc::{BoolNRA, UniPolyRat};
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

use crate::schema::{
    Bounded, CmpOpSpec, FromIterJsonTrusted, IntervalSpec, IterDebugTok, IterDrop, IterEqPair,
    PostOrderOp, RationalSpec, SAFE_SERDE_SERIALIZER_MAX_DEPTH, SERDE_DEPTH_ERR, SerdeDepthGuard,
    TraceJsonLabels, deserialize_via_bounded_seed, fmt_iter_debug, format_bounded_snippet,
    impl_bounded_serialize, impl_deserialize_spec, impl_from_iter_json, iter_drop, iter_eq,
    obj_entries, obj_get, obj_req, obj_req_str, parse_array, parse_bool, parse_interval_raw,
    parse_json_or_jsonl_events, parse_usize, parse_var_id_vec, push_toks, ser_map, take_non_leaf,
};

// ---------------------------------------------------------------------------
// Exact integer scalar & LIA polynomial / atom specs
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(untagged)]
pub enum IntSpec {
    Int(i64),
    Text(String),
}

pub fn parse_exact_int_text(raw: &str) -> Result<ExactInt, String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("empty integer literal".to_string());
    }
    let unsigned = s.strip_prefix('-').or_else(|| s.strip_prefix('+')).unwrap_or(s);
    if unsigned.is_empty() || !unsigned.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!(
            "invalid integer literal `{}`",
            format_bounded_snippet(s)
        ));
    }
    let val = BigInt::parse_bytes(s.as_bytes(), 10).ok_or_else(|| {
        format!(
            "invalid integer literal `{}`",
            format_bounded_snippet(s)
        )
    })?;
    Ok(ExactInt::from_bigint(val))
}

impl IntSpec {
    pub fn to_exact_int(&self) -> Result<ExactInt, String> {
        match self {
            IntSpec::Int(n) => Ok(ExactInt::from_i64(*n)),
            IntSpec::Text(s) => parse_exact_int_text(s),
        }
    }
}

impl FromIterJsonTrusted for IntSpec {
    const TYPE_NAME: &'static str = "IntSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        match v {
            IterJsonValue::Number(raw) => {
                if let Some(n) = v.as_i64() {
                    return Ok(IntSpec::Int(n));
                }
                parse_exact_int_text(raw)?;
                Ok(IntSpec::Text(raw.clone()))
            }
            IterJsonValue::Str(s) => {
                parse_exact_int_text(s)?;
                Ok(IntSpec::Text(s.clone()))
            }
            _ => Err("expected integer or decimal integer string for IntSpec".to_string()),
        }
    }
}

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq, Serialize, Deserialize, write_json/to_json_string below.
pub enum IntPolySpec {
    Const { value: IntSpec },
    Var { id: VarId },
    Add { lhs: Box<IntPolySpec>, rhs: Box<IntPolySpec> },
    Sub { lhs: Box<IntPolySpec>, rhs: Box<IntPolySpec> },
    Mul { lhs: Box<IntPolySpec>, rhs: Box<IntPolySpec> },
}

#[derive(Clone, Copy)]
enum IntPolyBinOp {
    Add,
    Sub,
    Mul,
}

trait IntPolyAstBuilder: Sized {
    fn build_const(val: &IntSpec) -> Result<Self, String>;
    fn build_var(id: VarId) -> Self;
    fn build_bin(op: IntPolyBinOp, lhs: Box<Self>, rhs: Box<Self>) -> Self;
}

impl IntPolyAstBuilder for IntPolySpec {
    fn build_const(val: &IntSpec) -> Result<Self, String> {
        Ok(IntPolySpec::Const { value: val.clone() })
    }
    fn build_var(id: VarId) -> Self {
        IntPolySpec::Var { id }
    }
    fn build_bin(op: IntPolyBinOp, lhs: Box<Self>, rhs: Box<Self>) -> Self {
        match op {
            IntPolyBinOp::Add => IntPolySpec::Add { lhs, rhs },
            IntPolyBinOp::Sub => IntPolySpec::Sub { lhs, rhs },
            IntPolyBinOp::Mul => IntPolySpec::Mul { lhs, rhs },
        }
    }
}

impl IntPolyAstBuilder for IntPoly {
    fn build_const(val: &IntSpec) -> Result<Self, String> {
        Ok(IntPoly::Const(val.to_exact_int()?))
    }
    fn build_var(id: VarId) -> Self {
        IntPoly::Var(id)
    }
    fn build_bin(op: IntPolyBinOp, lhs: Box<Self>, rhs: Box<Self>) -> Self {
        match op {
            IntPolyBinOp::Add => IntPoly::Add(lhs, rhs),
            IntPolyBinOp::Sub => IntPoly::Sub(lhs, rhs),
            IntPolyBinOp::Mul => IntPoly::Mul(lhs, rhs),
        }
    }
}

fn eval_int_poly_postorder<'a, In: 'a, Out: IntPolyAstBuilder, E>(
    root: &'a In,
    mut enter: impl FnMut(
        &'a In,
        &mut Vec<PostOrderOp<'a, In, IntPolyBinOp>>,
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

fn eval_int_poly_from_spec<Out: IntPolyAstBuilder>(root: &IntPolySpec) -> Result<Out, String> {
    eval_int_poly_postorder(root, |node, ops, vals| {
        match node {
            IntPolySpec::Const { value } => vals.push(Out::build_const(value)?),
            IntPolySpec::Var { id } => vals.push(Out::build_var(*id)),
            IntPolySpec::Add { lhs, rhs }
            | IntPolySpec::Sub { lhs, rhs }
            | IntPolySpec::Mul { lhs, rhs } => {
                let b = match node {
                    IntPolySpec::Add { .. } => IntPolyBinOp::Add,
                    IntPolySpec::Sub { .. } => IntPolyBinOp::Sub,
                    _ => IntPolyBinOp::Mul,
                };
                ops.push(PostOrderOp::Build(b));
                ops.push(PostOrderOp::Enter(rhs));
                ops.push(PostOrderOp::Enter(lhs));
            }
        }
        Ok(())
    })
}

impl IterDrop for IntPolySpec {
    type Item = Self;

    #[inline]
    fn is_leaf(&self) -> bool {
        matches!(self, IntPolySpec::Const { .. } | IntPolySpec::Var { .. })
    }

    #[inline]
    fn drain_children(&mut self, stack: &mut Vec<Self>) {
        if let IntPolySpec::Add { lhs, rhs }
        | IntPolySpec::Sub { lhs, rhs }
        | IntPolySpec::Mul { lhs, rhs } = self
        {
            take_non_leaf(rhs.as_mut(), IntPolySpec::Var { id: 0 }, Self::is_leaf, |x| x, stack);
            take_non_leaf(lhs.as_mut(), IntPolySpec::Var { id: 0 }, Self::is_leaf, |x| x, stack);
        }
    }

    #[inline]
    fn drain_item(mut item: Self, stack: &mut Vec<Self>) {
        item.drain_children(stack);
    }
}

impl Drop for IntPolySpec {
    fn drop(&mut self) {
        iter_drop(self);
    }
}

impl Clone for IntPolySpec {
    fn clone(&self) -> Self {
        eval_int_poly_from_spec(self).unwrap()
    }
}

enum IntPolyDbgTok<'a> {
    Enter(&'a IntPolySpec),
    Str(&'static str),
}

impl<'a> IterDebugTok<'a> for IntPolyDbgTok<'a> {
    fn step(self, f: &mut core::fmt::Formatter<'_>, stack: &mut Vec<Self>) -> core::fmt::Result {
        match self {
            Self::Str(s) => f.write_str(s),
            Self::Enter(node) => match node {
                IntPolySpec::Const { value } => f.debug_struct("Const").field("value", value).finish(),
                IntPolySpec::Var { id } => f.debug_struct("Var").field("id", id).finish(),
                IntPolySpec::Add { lhs, rhs }
                | IntPolySpec::Sub { lhs, rhs }
                | IntPolySpec::Mul { lhs, rhs } => {
                    let name = match node {
                        IntPolySpec::Add { .. } => "Add",
                        IntPolySpec::Sub { .. } => "Sub",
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

impl core::fmt::Debug for IntPolySpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_iter_debug(IntPolyDbgTok::Enter(self), f)
    }
}

impl<'a> IterEqPair<'a> for (&'a IntPolySpec, &'a IntPolySpec) {
    #[inline]
    fn step(self, stack: &mut Vec<Self>) -> bool {
        match self {
            (IntPolySpec::Const { value: a }, IntPolySpec::Const { value: b }) => a == b,
            (IntPolySpec::Var { id: a }, IntPolySpec::Var { id: b }) => a == b,
            (IntPolySpec::Add { lhs: al, rhs: ar }, IntPolySpec::Add { lhs: bl, rhs: br })
            | (IntPolySpec::Sub { lhs: al, rhs: ar }, IntPolySpec::Sub { lhs: bl, rhs: br })
            | (IntPolySpec::Mul { lhs: al, rhs: ar }, IntPolySpec::Mul { lhs: bl, rhs: br }) => {
                stack.push((ar, br));
                stack.push((al, bl));
                true
            }
            _ => false,
        }
    }
}

impl PartialEq for IntPolySpec {
    fn eq(&self, other: &Self) -> bool {
        iter_eq((self, other))
    }
}

impl Eq for IntPolySpec {}

impl IntPolySpec {
    pub fn to_int_poly(&self) -> Result<IntPoly, String> {
        eval_int_poly_from_spec(self)
    }
}

impl FromIterJsonTrusted for IntPolySpec {
    const TYPE_NAME: &'static str = "IntPolySpec";

    fn from_iter_json_trusted(root: &IterJsonValue) -> Result<Self, String> {
        eval_int_poly_postorder(root, |node, ops, vals| {
            let entries = obj_entries(node, "IntPolySpec")?;
            match obj_req_str(entries, "kind", "IntPolySpec")? {
                "const" => {
                    let value = IntSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "value",
                        "IntPolySpec::Const",
                    )?)?;
                    vals.push(IntPolySpec::Const { value });
                }
                "var" => {
                    let id = parse_usize(
                        obj_req(entries, "id", "IntPolySpec::Var")?,
                        "IntPolySpec::Var::id",
                    )?;
                    vals.push(IntPolySpec::Var { id });
                }
                kind @ ("add" | "sub" | "mul") => {
                    let (ctx, op) = match kind {
                        "add" => ("IntPolySpec::Add", IntPolyBinOp::Add),
                        "sub" => ("IntPolySpec::Sub", IntPolyBinOp::Sub),
                        _ => ("IntPolySpec::Mul", IntPolyBinOp::Mul),
                    };
                    let lhs = obj_req(entries, "lhs", ctx)?;
                    let rhs = obj_req(entries, "rhs", ctx)?;
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(rhs));
                    ops.push(PostOrderOp::Enter(lhs));
                }
                other => {
                    return Err(format!(
                        "unknown IntPolySpec kind `{}`",
                        format_bounded_snippet(other)
                    ));
                }
            }
            Ok(())
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntArithAtomSpec {
    Cmp {
        op: CmpOpSpec,
        lhs: IntPolySpec,
        rhs: IntPolySpec,
    },
    Congr {
        expr: IntPolySpec,
        modulus: usize,
        rem: IntSpec,
    },
}

impl IntArithAtomSpec {
    pub fn to_int_arith_atom(&self) -> Result<IntArithAtom, String> {
        match self {
            IntArithAtomSpec::Cmp { op, lhs, rhs } => Ok(IntArithAtom::cmp(
                (*op).into(),
                lhs.to_int_poly()?,
                rhs.to_int_poly()?,
            )),
            IntArithAtomSpec::Congr { expr, modulus, rem } => Ok(IntArithAtom::congr(
                expr.to_int_poly()?,
                *modulus,
                rem.to_exact_int()?,
            )),
        }
    }
}

impl FromIterJsonTrusted for IntArithAtomSpec {
    const TYPE_NAME: &'static str = "IntArithAtomSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "IntArithAtomSpec")?;
        match obj_req_str(entries, "kind", "IntArithAtomSpec")? {
            "cmp" => {
                let op = CmpOpSpec::from_iter_json_trusted(obj_req(
                    entries,
                    "op",
                    "IntArithAtomSpec::Cmp",
                )?)?;
                let lhs = IntPolySpec::from_iter_json_trusted(obj_req(
                    entries,
                    "lhs",
                    "IntArithAtomSpec::Cmp",
                )?)?;
                let rhs = IntPolySpec::from_iter_json_trusted(obj_req(
                    entries,
                    "rhs",
                    "IntArithAtomSpec::Cmp",
                )?)?;
                Ok(IntArithAtomSpec::Cmp { op, lhs, rhs })
            }
            "congr" => {
                let expr = IntPolySpec::from_iter_json_trusted(obj_req(
                    entries,
                    "expr",
                    "IntArithAtomSpec::Congr",
                )?)?;
                let modulus = parse_usize(
                    obj_req(entries, "modulus", "IntArithAtomSpec::Congr")?,
                    "IntArithAtomSpec::Congr::modulus",
                )?;
                let rem = IntSpec::from_iter_json_trusted(obj_req(
                    entries,
                    "rem",
                    "IntArithAtomSpec::Congr",
                )?)?;
                Ok(IntArithAtomSpec::Congr { expr, modulus, rem })
            }
            other => Err(format!(
                "unknown IntArithAtomSpec kind `{}`",
                format_bounded_snippet(other)
            )),
        }
    }
}

// ---------------------------------------------------------------------------
// IntFormulaSpec (iterative Drop, Clone, Debug, PartialEq, Eq, to_int_formula)
// ---------------------------------------------------------------------------

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq, Serialize, Deserialize, write_json/to_json_string below.
pub enum IntFormulaSpec {
    Atom { atom: IntArithAtomSpec },
    Rel { rel: String, args: Vec<VarId> },
    Tp { var: VarId },
    Neg { inner: Box<IntFormulaSpec> },
    Conj { lhs: Box<IntFormulaSpec>, rhs: Box<IntFormulaSpec> },
    Disj { lhs: Box<IntFormulaSpec>, rhs: Box<IntFormulaSpec> },
    Prev { interval: IntervalSpec, inner: Box<IntFormulaSpec> },
    Once { interval: IntervalSpec, inner: Box<IntFormulaSpec> },
    Since { interval: IntervalSpec, lhs: Box<IntFormulaSpec>, rhs: Box<IntFormulaSpec> },
    Next { interval: IntervalSpec, inner: Box<IntFormulaSpec> },
    Eventually { interval: IntervalSpec, inner: Box<IntFormulaSpec> },
    Until { interval: IntervalSpec, lhs: Box<IntFormulaSpec>, rhs: Box<IntFormulaSpec> },
    ExAdom { inner: Box<IntFormulaSpec> },
    ExZ { inner: Box<IntFormulaSpec> },
}

enum IntFormulaOp<Iv> {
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
    ExZ,
}

trait IntAstBuilder: Sized {
    type Iv;
    fn build_atom(atom: &IntArithAtomSpec) -> Result<Self, String>;
    fn build_rel(rel: &str, args: &[VarId]) -> Self;
    fn build_tp(var: VarId) -> Self;
    fn conv_iv(iv: &IntervalSpec) -> Result<Self::Iv, String>;
    fn build_op(op: IntFormulaOp<Self::Iv>, vals: &mut Vec<Self>) -> Self;
}

impl IntAstBuilder for IntFormulaSpec {
    type Iv = IntervalSpec;

    fn build_atom(atom: &IntArithAtomSpec) -> Result<Self, String> {
        Ok(IntFormulaSpec::Atom { atom: atom.clone() })
    }
    fn build_rel(rel: &str, args: &[VarId]) -> Self {
        IntFormulaSpec::Rel {
            rel: rel.to_owned(),
            args: args.to_vec(),
        }
    }
    fn build_tp(var: VarId) -> Self {
        IntFormulaSpec::Tp { var }
    }
    fn conv_iv(iv: &IntervalSpec) -> Result<IntervalSpec, String> {
        Ok(iv.clone())
    }
    fn build_op(op: IntFormulaOp<IntervalSpec>, vals: &mut Vec<Self>) -> Self {
        let mut pop = || Box::new(vals.pop().unwrap());
        match op {
            IntFormulaOp::Neg => IntFormulaSpec::Neg { inner: pop() },
            IntFormulaOp::Conj => {
                let rhs = pop();
                IntFormulaSpec::Conj { lhs: pop(), rhs }
            }
            IntFormulaOp::Disj => {
                let rhs = pop();
                IntFormulaSpec::Disj { lhs: pop(), rhs }
            }
            IntFormulaOp::Prev(interval) => IntFormulaSpec::Prev { interval, inner: pop() },
            IntFormulaOp::Once(interval) => IntFormulaSpec::Once { interval, inner: pop() },
            IntFormulaOp::Since(interval) => {
                let rhs = pop();
                IntFormulaSpec::Since { interval, lhs: pop(), rhs }
            }
            IntFormulaOp::Next(interval) => IntFormulaSpec::Next { interval, inner: pop() },
            IntFormulaOp::Eventually(interval) => {
                IntFormulaSpec::Eventually { interval, inner: pop() }
            }
            IntFormulaOp::Until(interval) => {
                let rhs = pop();
                IntFormulaSpec::Until { interval, lhs: pop(), rhs }
            }
            IntFormulaOp::ExAdom => IntFormulaSpec::ExAdom { inner: pop() },
            IntFormulaOp::ExZ => IntFormulaSpec::ExZ { inner: pop() },
        }
    }
}

impl IntAstBuilder for IntFormula {
    type Iv = Interval;

    fn build_atom(atom: &IntArithAtomSpec) -> Result<Self, String> {
        Ok(IntFormula::Atom(atom.to_int_arith_atom()?))
    }
    fn build_rel(rel: &str, args: &[VarId]) -> Self {
        IntFormula::Rel {
            rel: rel.to_owned(),
            args: args.to_vec(),
        }
    }
    fn build_tp(var: VarId) -> Self {
        IntFormula::Tp(var)
    }
    fn conv_iv(iv: &IntervalSpec) -> Result<Interval, String> {
        parse_interval_raw(iv)
    }
    fn build_op(op: IntFormulaOp<Interval>, vals: &mut Vec<Self>) -> Self {
        let mut pop = || Box::new(vals.pop().unwrap());
        match op {
            IntFormulaOp::Neg => IntFormula::Neg(pop()),
            IntFormulaOp::Conj => {
                let rhs = pop();
                IntFormula::Conj(pop(), rhs)
            }
            IntFormulaOp::Disj => {
                let rhs = pop();
                IntFormula::Disj(pop(), rhs)
            }
            IntFormulaOp::Prev(iv) => IntFormula::Prev(iv, pop()),
            IntFormulaOp::Once(iv) => IntFormula::Once(iv, pop()),
            IntFormulaOp::Since(iv) => {
                let rhs = pop();
                IntFormula::Since(iv, pop(), rhs)
            }
            IntFormulaOp::Next(iv) => IntFormula::Next(iv, pop()),
            IntFormulaOp::Eventually(iv) => IntFormula::Eventually(iv, pop()),
            IntFormulaOp::Until(iv) => {
                let rhs = pop();
                IntFormula::Until(iv, pop(), rhs)
            }
            IntFormulaOp::ExAdom => IntFormula::ExAdom(pop()),
            IntFormulaOp::ExZ => IntFormula::ExZ(pop()),
        }
    }
}

fn eval_int_formula_postorder<'a, In: 'a, Out: IntAstBuilder, E>(
    root: &'a In,
    mut enter: impl FnMut(
        &'a In,
        &mut Vec<PostOrderOp<'a, In, IntFormulaOp<Out::Iv>>>,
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

fn eval_int_formula_from_spec<Out: IntAstBuilder>(root: &IntFormulaSpec) -> Result<Out, String> {
    eval_int_formula_postorder(root, |node, ops, vals| {
        match node {
            IntFormulaSpec::Atom { atom } => vals.push(Out::build_atom(atom)?),
            IntFormulaSpec::Rel { rel, args } => vals.push(Out::build_rel(rel, args)),
            IntFormulaSpec::Tp { var } => vals.push(Out::build_tp(*var)),
            IntFormulaSpec::Neg { inner }
            | IntFormulaSpec::ExAdom { inner }
            | IntFormulaSpec::ExZ { inner } => {
                let op = match node {
                    IntFormulaSpec::Neg { .. } => IntFormulaOp::Neg,
                    IntFormulaSpec::ExAdom { .. } => IntFormulaOp::ExAdom,
                    _ => IntFormulaOp::ExZ,
                };
                ops.push(PostOrderOp::Build(op));
                ops.push(PostOrderOp::Enter(inner));
            }
            IntFormulaSpec::Prev { interval, inner }
            | IntFormulaSpec::Once { interval, inner }
            | IntFormulaSpec::Next { interval, inner }
            | IntFormulaSpec::Eventually { interval, inner } => {
                let iv = Out::conv_iv(interval)?;
                let op = match node {
                    IntFormulaSpec::Prev { .. } => IntFormulaOp::Prev(iv),
                    IntFormulaSpec::Once { .. } => IntFormulaOp::Once(iv),
                    IntFormulaSpec::Next { .. } => IntFormulaOp::Next(iv),
                    _ => IntFormulaOp::Eventually(iv),
                };
                ops.push(PostOrderOp::Build(op));
                ops.push(PostOrderOp::Enter(inner));
            }
            IntFormulaSpec::Conj { lhs, rhs } | IntFormulaSpec::Disj { lhs, rhs } => {
                let op = if matches!(node, IntFormulaSpec::Conj { .. }) {
                    IntFormulaOp::Conj
                } else {
                    IntFormulaOp::Disj
                };
                ops.push(PostOrderOp::Build(op));
                ops.push(PostOrderOp::Enter(rhs));
                ops.push(PostOrderOp::Enter(lhs));
            }
            IntFormulaSpec::Since { interval, lhs, rhs }
            | IntFormulaSpec::Until { interval, lhs, rhs } => {
                let iv = Out::conv_iv(interval)?;
                let op = if matches!(node, IntFormulaSpec::Since { .. }) {
                    IntFormulaOp::Since(iv)
                } else {
                    IntFormulaOp::Until(iv)
                };
                ops.push(PostOrderOp::Build(op));
                ops.push(PostOrderOp::Enter(rhs));
                ops.push(PostOrderOp::Enter(lhs));
            }
        }
        Ok(())
    })
}

impl IterDrop for IntFormulaSpec {
    type Item = Self;

    #[inline]
    fn is_leaf(&self) -> bool {
        matches!(
            self,
            IntFormulaSpec::Atom { .. } | IntFormulaSpec::Rel { .. } | IntFormulaSpec::Tp { .. }
        )
    }

    #[inline]
    fn drain_children(&mut self, stack: &mut Vec<Self>) {
        match self {
            IntFormulaSpec::Atom { .. } | IntFormulaSpec::Rel { .. } | IntFormulaSpec::Tp { .. } => {}
            IntFormulaSpec::Neg { inner }
            | IntFormulaSpec::Prev { inner, .. }
            | IntFormulaSpec::Once { inner, .. }
            | IntFormulaSpec::Next { inner, .. }
            | IntFormulaSpec::Eventually { inner, .. }
            | IntFormulaSpec::ExAdom { inner }
            | IntFormulaSpec::ExZ { inner } => {
                take_non_leaf(inner.as_mut(), IntFormulaSpec::Tp { var: 0 }, Self::is_leaf, |x| x, stack);
            }
            IntFormulaSpec::Conj { lhs, rhs }
            | IntFormulaSpec::Disj { lhs, rhs }
            | IntFormulaSpec::Since { lhs, rhs, .. }
            | IntFormulaSpec::Until { lhs, rhs, .. } => {
                take_non_leaf(rhs.as_mut(), IntFormulaSpec::Tp { var: 0 }, Self::is_leaf, |x| x, stack);
                take_non_leaf(lhs.as_mut(), IntFormulaSpec::Tp { var: 0 }, Self::is_leaf, |x| x, stack);
            }
        }
    }

    #[inline]
    fn drain_item(mut item: Self, stack: &mut Vec<Self>) {
        item.drain_children(stack);
    }
}

impl Drop for IntFormulaSpec {
    fn drop(&mut self) {
        iter_drop(self);
    }
}

impl Clone for IntFormulaSpec {
    fn clone(&self) -> Self {
        eval_int_formula_from_spec(self).unwrap()
    }
}

enum IntFormulaDbgTok<'a> {
    Enter(&'a IntFormulaSpec),
    Iv(&'a IntervalSpec),
    Str(&'static str),
}

impl<'a> IterDebugTok<'a> for IntFormulaDbgTok<'a> {
    fn step(self, f: &mut core::fmt::Formatter<'_>, stack: &mut Vec<Self>) -> core::fmt::Result {
        match self {
            Self::Str(s) => f.write_str(s),
            Self::Iv(iv) => core::fmt::Debug::fmt(iv, f),
            Self::Enter(node) => match node {
                IntFormulaSpec::Atom { atom } => {
                    f.debug_struct("Atom").field("atom", atom).finish()
                }
                IntFormulaSpec::Rel { rel, args } => {
                    f.debug_struct("Rel").field("rel", rel).field("args", args).finish()
                }
                IntFormulaSpec::Tp { var } => f.debug_struct("Tp").field("var", var).finish(),
                IntFormulaSpec::Neg { inner }
                | IntFormulaSpec::ExAdom { inner }
                | IntFormulaSpec::ExZ { inner } => {
                    let name = match node {
                        IntFormulaSpec::Neg { .. } => "Neg",
                        IntFormulaSpec::ExAdom { .. } => "ExAdom",
                        _ => "ExZ",
                    };
                    f.write_str(name)?;
                    f.write_str(" { inner: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Enter(inner));
                    Ok(())
                }
                IntFormulaSpec::Prev { interval, inner }
                | IntFormulaSpec::Once { interval, inner }
                | IntFormulaSpec::Next { interval, inner }
                | IntFormulaSpec::Eventually { interval, inner } => {
                    let name = match node {
                        IntFormulaSpec::Prev { .. } => "Prev",
                        IntFormulaSpec::Once { .. } => "Once",
                        IntFormulaSpec::Next { .. } => "Next",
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
                IntFormulaSpec::Conj { lhs, rhs } | IntFormulaSpec::Disj { lhs, rhs } => {
                    let name = if matches!(node, IntFormulaSpec::Conj { .. }) {
                        "Conj"
                    } else {
                        "Disj"
                    };
                    f.write_str(name)?;
                    f.write_str(" { lhs: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Enter(rhs));
                    stack.push(Self::Str(", rhs: "));
                    stack.push(Self::Enter(lhs));
                    Ok(())
                }
                IntFormulaSpec::Since { interval, lhs, rhs }
                | IntFormulaSpec::Until { interval, lhs, rhs } => {
                    let name = if matches!(node, IntFormulaSpec::Since { .. }) {
                        "Since"
                    } else {
                        "Until"
                    };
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

impl core::fmt::Debug for IntFormulaSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_iter_debug(IntFormulaDbgTok::Enter(self), f)
    }
}

impl<'a> IterEqPair<'a> for (&'a IntFormulaSpec, &'a IntFormulaSpec) {
    #[inline]
    fn step(self, stack: &mut Vec<Self>) -> bool {
        match self {
            (IntFormulaSpec::Atom { atom: a }, IntFormulaSpec::Atom { atom: b }) => a == b,
            (
                IntFormulaSpec::Rel { rel: ra, args: aa },
                IntFormulaSpec::Rel { rel: rb, args: ab },
            ) => ra == rb && aa == ab,
            (IntFormulaSpec::Tp { var: a }, IntFormulaSpec::Tp { var: b }) => a == b,
            (IntFormulaSpec::Neg { inner: a }, IntFormulaSpec::Neg { inner: b })
            | (IntFormulaSpec::ExAdom { inner: a }, IntFormulaSpec::ExAdom { inner: b })
            | (IntFormulaSpec::ExZ { inner: a }, IntFormulaSpec::ExZ { inner: b }) => {
                stack.push((a, b));
                true
            }
            (
                IntFormulaSpec::Prev { interval: ia, inner: a },
                IntFormulaSpec::Prev { interval: ib, inner: b },
            )
            | (
                IntFormulaSpec::Once { interval: ia, inner: a },
                IntFormulaSpec::Once { interval: ib, inner: b },
            )
            | (
                IntFormulaSpec::Next { interval: ia, inner: a },
                IntFormulaSpec::Next { interval: ib, inner: b },
            )
            | (
                IntFormulaSpec::Eventually { interval: ia, inner: a },
                IntFormulaSpec::Eventually { interval: ib, inner: b },
            ) => {
                if ia != ib {
                    return false;
                }
                stack.push((a, b));
                true
            }
            (
                IntFormulaSpec::Conj { lhs: al, rhs: ar },
                IntFormulaSpec::Conj { lhs: bl, rhs: br },
            )
            | (
                IntFormulaSpec::Disj { lhs: al, rhs: ar },
                IntFormulaSpec::Disj { lhs: bl, rhs: br },
            ) => {
                stack.push((ar, br));
                stack.push((al, bl));
                true
            }
            (
                IntFormulaSpec::Since { interval: ia, lhs: al, rhs: ar },
                IntFormulaSpec::Since { interval: ib, lhs: bl, rhs: br },
            )
            | (
                IntFormulaSpec::Until { interval: ia, lhs: al, rhs: ar },
                IntFormulaSpec::Until { interval: ib, lhs: bl, rhs: br },
            ) => {
                if ia != ib {
                    return false;
                }
                stack.push((ar, br));
                stack.push((al, bl));
                true
            }
            _ => false,
        }
    }
}

impl PartialEq for IntFormulaSpec {
    fn eq(&self, other: &Self) -> bool {
        iter_eq((self, other))
    }
}

impl Eq for IntFormulaSpec {}

impl IntFormulaSpec {
    pub fn to_int_formula(&self) -> Result<IntFormula, String> {
        eval_int_formula_from_spec(self)
    }
}

pub fn try_to_int_formula(spec: &IntFormulaSpec) -> Result<IntFormula, String> {
    spec.to_int_formula()
}

impl FromIterJsonTrusted for IntFormulaSpec {
    const TYPE_NAME: &'static str = "IntFormulaSpec";

    fn from_iter_json_trusted(root: &IterJsonValue) -> Result<Self, String> {
        eval_int_formula_postorder(root, |node, ops, vals| {
            let entries = obj_entries(node, "IntFormulaSpec")?;
            match obj_req_str(entries, "kind", "IntFormulaSpec")? {
                "atom" => {
                    let atom = if let Some(atom_v) = obj_get(entries, "atom") {
                        IntArithAtomSpec::from_iter_json_trusted(atom_v)?
                    } else {
                        let op = CmpOpSpec::from_iter_json_trusted(obj_req(
                            entries,
                            "op",
                            "IntFormulaSpec::Atom",
                        )?)?;
                        let lhs = IntPolySpec::from_iter_json_trusted(obj_req(
                            entries,
                            "lhs",
                            "IntFormulaSpec::Atom",
                        )?)?;
                        let rhs = IntPolySpec::from_iter_json_trusted(obj_req(
                            entries,
                            "rhs",
                            "IntFormulaSpec::Atom",
                        )?)?;
                        IntArithAtomSpec::Cmp { op, lhs, rhs }
                    };
                    vals.push(IntFormulaSpec::Atom { atom });
                }
                "cmp" | "congr" => {
                    let atom = IntArithAtomSpec::from_iter_json_trusted(node)?;
                    vals.push(IntFormulaSpec::Atom { atom });
                }
                "rel" => {
                    let rel = obj_req_str(entries, "rel", "IntFormulaSpec::Rel")?.to_owned();
                    let args = match obj_get(entries, "args") {
                        None => Vec::new(),
                        Some(av) => parse_var_id_vec(av, "IntFormulaSpec::Rel::args")?,
                    };
                    vals.push(IntFormulaSpec::Rel { rel, args });
                }
                "tp" => {
                    let var = parse_usize(
                        obj_req(entries, "var", "IntFormulaSpec::Tp")?,
                        "IntFormulaSpec::Tp::var",
                    )?;
                    vals.push(IntFormulaSpec::Tp { var });
                }
                kind @ ("neg" | "ex_adom" | "ex_z") => {
                    let (ctx, op) = match kind {
                        "neg" => ("IntFormulaSpec::Neg", IntFormulaOp::Neg),
                        "ex_adom" => ("IntFormulaSpec::ExAdom", IntFormulaOp::ExAdom),
                        _ => ("IntFormulaSpec::ExZ", IntFormulaOp::ExZ),
                    };
                    let inner = obj_req(entries, "inner", ctx)?;
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(inner));
                }
                kind @ ("conj" | "disj") => {
                    let (ctx, op) = if kind == "conj" {
                        ("IntFormulaSpec::Conj", IntFormulaOp::Conj)
                    } else {
                        ("IntFormulaSpec::Disj", IntFormulaOp::Disj)
                    };
                    let lhs = obj_req(entries, "lhs", ctx)?;
                    let rhs = obj_req(entries, "rhs", ctx)?;
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(rhs));
                    ops.push(PostOrderOp::Enter(lhs));
                }
                kind @ ("prev" | "once" | "next" | "eventually") => {
                    let ctx = match kind {
                        "prev" => "IntFormulaSpec::Prev",
                        "once" => "IntFormulaSpec::Once",
                        "next" => "IntFormulaSpec::Next",
                        _ => "IntFormulaSpec::Eventually",
                    };
                    let iv = IntervalSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "interval",
                        ctx,
                    )?)?;
                    let inner = obj_req(entries, "inner", ctx)?;
                    let op = match kind {
                        "prev" => IntFormulaOp::Prev(iv),
                        "once" => IntFormulaOp::Once(iv),
                        "next" => IntFormulaOp::Next(iv),
                        _ => IntFormulaOp::Eventually(iv),
                    };
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(inner));
                }
                kind @ ("since" | "until") => {
                    let ctx = if kind == "since" {
                        "IntFormulaSpec::Since"
                    } else {
                        "IntFormulaSpec::Until"
                    };
                    let iv = IntervalSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "interval",
                        ctx,
                    )?)?;
                    let lhs = obj_req(entries, "lhs", ctx)?;
                    let rhs = obj_req(entries, "rhs", ctx)?;
                    let op = if kind == "since" {
                        IntFormulaOp::Since(iv)
                    } else {
                        IntFormulaOp::Until(iv)
                    };
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(rhs));
                    ops.push(PostOrderOp::Enter(lhs));
                }
                other => {
                    return Err(format!(
                        "unknown IntFormulaSpec kind `{}`",
                        format_bounded_snippet(other)
                    ));
                }
            }
            Ok(())
        })
    }
}

// ---------------------------------------------------------------------------
// LIA trace & env specs
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IntTraceEventSpec {
    pub ts: RationalSpec,
    pub relations: BTreeMap<String, Vec<Vec<IntSpec>>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IntTraceSpec {
    pub base_idx: usize,
    pub events: Vec<IntTraceEventSpec>,
}

impl FromIterJsonTrusted for IntTraceEventSpec {
    const TYPE_NAME: &'static str = "IntTraceEventSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "IntTraceEventSpec")?;
        let ts = RationalSpec::from_iter_json_trusted(obj_req(entries, "ts", "IntTraceEventSpec")?)?;
        let mut relations = BTreeMap::new();
        if let Some(rel_val) = obj_get(entries, "relations") {
            let rel_map = obj_entries(rel_val, "IntTraceEventSpec::relations")?;
            for (rel_name, tuples_val) in rel_map {
                let raw_tuples = parse_array(tuples_val, "IntTraceEventSpec::relations tuples")?;
                let mut conv_tuples = Vec::with_capacity(raw_tuples.len());
                for t_val in raw_tuples {
                    let raw_args = parse_array(t_val, "IntTraceEventSpec tuple")?;
                    let conv_args = raw_args
                        .iter()
                        .map(IntSpec::from_iter_json_trusted)
                        .collect::<Result<Vec<_>, _>>()?;
                    conv_tuples.push(conv_args);
                }
                relations.insert(rel_name.clone(), conv_tuples);
            }
        }
        Ok(IntTraceEventSpec { ts, relations })
    }
}

impl FromIterJsonTrusted for IntTraceSpec {
    const TYPE_NAME: &'static str = "IntTraceSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let entries = obj_entries(v, "IntTraceSpec")?;
        let base_idx = obj_get(entries, "base_idx")
            .map(|bv| parse_usize(bv, "IntTraceSpec::base_idx"))
            .transpose()?
            .unwrap_or(0);
        let raw_events =
            parse_array(obj_req(entries, "events", "IntTraceSpec")?, "IntTraceSpec::events")?;
        let events = raw_events
            .iter()
            .map(IntTraceEventSpec::from_iter_json_trusted)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(IntTraceSpec { base_idx, events })
    }
}

pub fn parse_int_formula_str(raw: &str) -> Result<IntFormulaSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "IntFormulaSpec")?;
    IntFormulaSpec::from_iter_json_trusted(&val)
}

pub fn parse_int_trace_str(raw: &str) -> Result<IntIndexedTrace, String> {
    const LABELS: TraceJsonLabels = TraceJsonLabels {
        empty_err: "empty integer trace input",
        array_ctx: "integer trace array",
        array_err_prefix: "invalid integer trace JSON array",
        obj_ctx: "integer trace",
        obj_validate_prefix: "invalid integer trace container JSON",
        non_container_err: "expected integer trace JSON container, array, or JSONL events",
        single_parse_prefix: "invalid integer trace JSON",
        jsonl_parse_prefix: "failed to parse integer JSONL event on line",
        jsonl_ctx_prefix: "integer JSONL line",
        jsonl_err_prefix: "invalid integer JSONL event on line",
        jsonl_container_err_prefix: "unexpected integer trace container object in JSONL on line",
    };
    let trace_spec = parse_json_or_jsonl_events(
        raw,
        &LABELS,
        IntTraceEventSpec::from_iter_json_trusted,
        |entries| obj_get(entries, "events").is_some() || obj_get(entries, "base_idx").is_some(),
        |val, entries| {
            if obj_get(entries, "events").is_some() || obj_get(entries, "base_idx").is_some() {
                IntTraceSpec::from_iter_json_trusted(val)
                    .map_err(|e| format!("invalid integer trace container JSON: {e}"))
            } else {
                let single = IntTraceEventSpec::from_iter_json_trusted(val)
                    .map_err(|e| format!("invalid single integer trace event JSON: {e}"))?;
                Ok(IntTraceSpec {
                    base_idx: 0,
                    events: vec![single],
                })
            }
        },
        |events| IntTraceSpec { base_idx: 0, events },
    )?;

    let mut ts = Vec::with_capacity(trace_spec.events.len());
    let mut snapshots = Vec::with_capacity(trace_spec.events.len());
    for ev in trace_spec.events {
        ts.push(ev.ts.to_exact_rat()?);
        let mut snap = IntSnapshot::new();
        for (rel, tuples) in ev.relations {
            let mut conv_tuples = Vec::with_capacity(tuples.len());
            for tuple in tuples {
                let mut conv_vals = Vec::with_capacity(tuple.len());
                for v in tuple {
                    conv_vals.push(v.to_exact_int()?);
                }
                conv_tuples.push(conv_vals);
            }
            snap.insert(rel, conv_tuples);
        }
        snapshots.push(snap);
    }
    IntIndexedTrace::try_new(ts, snapshots, trace_spec.base_idx).ok_or_else(|| {
        "invalid integer trace (empty, non-monotone/malformed timestamps, or base_idx overflow)"
            .to_string()
    })
}

pub fn parse_int_env_specs_str(raw: &str) -> Result<Vec<IntSpec>, String> {
    let val = IterJsonValue::parse_unique(raw, "--env")?;
    parse_array(&val, "--env")?
        .iter()
        .map(IntSpec::from_iter_json_trusted)
        .collect()
}

pub fn parse_int_env_str(raw: &str) -> Result<Vec<ExactInt>, String> {
    parse_int_env_specs_str(raw)?
        .into_iter()
        .map(|s| s.to_exact_int())
        .collect()
}

// ---------------------------------------------------------------------------
// Route-3 1D NRA filter specs: UniPolyRatSpec, BoolNraSpec, NraFilterBatchSpec
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UniPolyRatSpec {
    pub coeffs: Vec<RationalSpec>,
}

impl UniPolyRatSpec {
    pub fn to_uni_poly_rat(&self) -> Result<UniPolyRat, String> {
        let mut out = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            out.push(c.to_exact_rat()?);
        }
        Ok(UniPolyRat::from_coeffs(out))
    }
}

impl FromIterJsonTrusted for UniPolyRatSpec {
    const TYPE_NAME: &'static str = "UniPolyRatSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        let raw_coeffs = match v {
            IterJsonValue::Array(items) => items.as_slice(),
            IterJsonValue::Object(entries) => {
                parse_array(obj_req(entries, "coeffs", "UniPolyRatSpec")?, "UniPolyRatSpec::coeffs")?
            }
            _ => {
                return Err(
                    "expected {\"coeffs\": [...]} object or coefficient array for UniPolyRatSpec"
                        .to_string(),
                );
            }
        };
        let coeffs = raw_coeffs
            .iter()
            .map(RationalSpec::from_iter_json_trusted)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(UniPolyRatSpec { coeffs })
    }
}

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq, Serialize, Deserialize, write_json/to_json_string below.
pub enum BoolNraSpec {
    Guard { value: bool },
    Atom { poly: UniPolyRatSpec, op: CmpOpSpec },
    Neg { inner: Box<BoolNraSpec> },
    Conj { lhs: Box<BoolNraSpec>, rhs: Box<BoolNraSpec> },
    Disj { lhs: Box<BoolNraSpec>, rhs: Box<BoolNraSpec> },
}

#[derive(Clone, Copy)]
enum BoolNraOp {
    Neg,
    Conj,
    Disj,
}

trait BoolNraAstBuilder: Sized {
    fn build_guard(value: bool) -> Self;
    fn build_atom(poly: &UniPolyRatSpec, op: CmpOpSpec) -> Result<Self, String>;
    fn build_op(op: BoolNraOp, vals: &mut Vec<Self>) -> Self;
}

impl BoolNraAstBuilder for BoolNraSpec {
    fn build_guard(value: bool) -> Self {
        BoolNraSpec::Guard { value }
    }
    fn build_atom(poly: &UniPolyRatSpec, op: CmpOpSpec) -> Result<Self, String> {
        Ok(BoolNraSpec::Atom {
            poly: poly.clone(),
            op,
        })
    }
    fn build_op(op: BoolNraOp, vals: &mut Vec<Self>) -> Self {
        let mut pop = || Box::new(vals.pop().unwrap());
        match op {
            BoolNraOp::Neg => BoolNraSpec::Neg { inner: pop() },
            BoolNraOp::Conj => {
                let rhs = pop();
                BoolNraSpec::Conj { lhs: pop(), rhs }
            }
            BoolNraOp::Disj => {
                let rhs = pop();
                BoolNraSpec::Disj { lhs: pop(), rhs }
            }
        }
    }
}

impl BoolNraAstBuilder for BoolNRA {
    fn build_guard(value: bool) -> Self {
        BoolNRA::Guard(value)
    }
    fn build_atom(poly: &UniPolyRatSpec, op: CmpOpSpec) -> Result<Self, String> {
        Ok(BoolNRA::Atom {
            poly: poly.to_uni_poly_rat()?,
            op: op.into(),
        })
    }
    fn build_op(op: BoolNraOp, vals: &mut Vec<Self>) -> Self {
        let mut pop = || Box::new(vals.pop().unwrap());
        match op {
            BoolNraOp::Neg => BoolNRA::Neg(pop()),
            BoolNraOp::Conj => {
                let rhs = pop();
                BoolNRA::Conj(pop(), rhs)
            }
            BoolNraOp::Disj => {
                let rhs = pop();
                BoolNRA::Disj(pop(), rhs)
            }
        }
    }
}

fn eval_bool_nra_postorder<'a, In: 'a, Out: BoolNraAstBuilder, E>(
    root: &'a In,
    mut enter: impl FnMut(
        &'a In,
        &mut Vec<PostOrderOp<'a, In, BoolNraOp>>,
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

fn eval_bool_nra_from_spec<Out: BoolNraAstBuilder>(root: &BoolNraSpec) -> Result<Out, String> {
    eval_bool_nra_postorder(root, |node, ops, vals| {
        match node {
            BoolNraSpec::Guard { value } => vals.push(Out::build_guard(*value)),
            BoolNraSpec::Atom { poly, op } => vals.push(Out::build_atom(poly, *op)?),
            BoolNraSpec::Neg { inner } => {
                ops.push(PostOrderOp::Build(BoolNraOp::Neg));
                ops.push(PostOrderOp::Enter(inner));
            }
            BoolNraSpec::Conj { lhs, rhs } | BoolNraSpec::Disj { lhs, rhs } => {
                let op = if matches!(node, BoolNraSpec::Conj { .. }) {
                    BoolNraOp::Conj
                } else {
                    BoolNraOp::Disj
                };
                ops.push(PostOrderOp::Build(op));
                ops.push(PostOrderOp::Enter(rhs));
                ops.push(PostOrderOp::Enter(lhs));
            }
        }
        Ok(())
    })
}

impl IterDrop for BoolNraSpec {
    type Item = Self;

    #[inline]
    fn is_leaf(&self) -> bool {
        matches!(self, BoolNraSpec::Guard { .. } | BoolNraSpec::Atom { .. })
    }

    #[inline]
    fn drain_children(&mut self, stack: &mut Vec<Self>) {
        match self {
            BoolNraSpec::Guard { .. } | BoolNraSpec::Atom { .. } => {}
            BoolNraSpec::Neg { inner } => {
                take_non_leaf(inner.as_mut(), BoolNraSpec::Guard { value: false }, Self::is_leaf, |x| x, stack);
            }
            BoolNraSpec::Conj { lhs, rhs } | BoolNraSpec::Disj { lhs, rhs } => {
                take_non_leaf(rhs.as_mut(), BoolNraSpec::Guard { value: false }, Self::is_leaf, |x| x, stack);
                take_non_leaf(lhs.as_mut(), BoolNraSpec::Guard { value: false }, Self::is_leaf, |x| x, stack);
            }
        }
    }

    #[inline]
    fn drain_item(mut item: Self, stack: &mut Vec<Self>) {
        item.drain_children(stack);
    }
}

impl Drop for BoolNraSpec {
    fn drop(&mut self) {
        iter_drop(self);
    }
}

impl Clone for BoolNraSpec {
    fn clone(&self) -> Self {
        eval_bool_nra_from_spec(self).unwrap()
    }
}

enum BoolNraDbgTok<'a> {
    Enter(&'a BoolNraSpec),
    Str(&'static str),
}

impl<'a> IterDebugTok<'a> for BoolNraDbgTok<'a> {
    fn step(self, f: &mut core::fmt::Formatter<'_>, stack: &mut Vec<Self>) -> core::fmt::Result {
        match self {
            Self::Str(s) => f.write_str(s),
            Self::Enter(node) => match node {
                BoolNraSpec::Guard { value } => {
                    f.debug_struct("Guard").field("value", value).finish()
                }
                BoolNraSpec::Atom { poly, op } => {
                    f.debug_struct("Atom").field("poly", poly).field("op", op).finish()
                }
                BoolNraSpec::Neg { inner } => {
                    f.write_str("Neg { inner: ")?;
                    stack.push(Self::Str(" }"));
                    stack.push(Self::Enter(inner));
                    Ok(())
                }
                BoolNraSpec::Conj { lhs, rhs } | BoolNraSpec::Disj { lhs, rhs } => {
                    let name = if matches!(node, BoolNraSpec::Conj { .. }) {
                        "Conj"
                    } else {
                        "Disj"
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

impl core::fmt::Debug for BoolNraSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_iter_debug(BoolNraDbgTok::Enter(self), f)
    }
}

impl<'a> IterEqPair<'a> for (&'a BoolNraSpec, &'a BoolNraSpec) {
    #[inline]
    fn step(self, stack: &mut Vec<Self>) -> bool {
        match self {
            (BoolNraSpec::Guard { value: a }, BoolNraSpec::Guard { value: b }) => a == b,
            (
                BoolNraSpec::Atom { poly: pa, op: oa },
                BoolNraSpec::Atom { poly: pb, op: ob },
            ) => pa == pb && oa == ob,
            (BoolNraSpec::Neg { inner: a }, BoolNraSpec::Neg { inner: b }) => {
                stack.push((a, b));
                true
            }
            (BoolNraSpec::Conj { lhs: al, rhs: ar }, BoolNraSpec::Conj { lhs: bl, rhs: br })
            | (BoolNraSpec::Disj { lhs: al, rhs: ar }, BoolNraSpec::Disj { lhs: bl, rhs: br }) => {
                stack.push((ar, br));
                stack.push((al, bl));
                true
            }
            _ => false,
        }
    }
}

impl PartialEq for BoolNraSpec {
    fn eq(&self, other: &Self) -> bool {
        iter_eq((self, other))
    }
}

impl Eq for BoolNraSpec {}

impl BoolNraSpec {
    pub fn to_bool_nra(&self) -> Result<BoolNRA, String> {
        eval_bool_nra_from_spec(self)
    }
}

impl FromIterJsonTrusted for BoolNraSpec {
    const TYPE_NAME: &'static str = "BoolNraSpec";

    fn from_iter_json_trusted(root: &IterJsonValue) -> Result<Self, String> {
        eval_bool_nra_postorder(root, |node, ops, vals| {
            let entries = obj_entries(node, "BoolNraSpec")?;
            match obj_req_str(entries, "kind", "BoolNraSpec")? {
                "guard" => {
                    let value = parse_bool(
                        obj_req(entries, "value", "BoolNraSpec::Guard")?,
                        "BoolNraSpec::Guard::value",
                    )?;
                    vals.push(BoolNraSpec::Guard { value });
                }
                "atom" => {
                    let poly = UniPolyRatSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "poly",
                        "BoolNraSpec::Atom",
                    )?)?;
                    let op = CmpOpSpec::from_iter_json_trusted(obj_req(
                        entries,
                        "op",
                        "BoolNraSpec::Atom",
                    )?)?;
                    vals.push(BoolNraSpec::Atom { poly, op });
                }
                "neg" => {
                    let inner = obj_req(entries, "inner", "BoolNraSpec::Neg")?;
                    ops.push(PostOrderOp::Build(BoolNraOp::Neg));
                    ops.push(PostOrderOp::Enter(inner));
                }
                kind @ ("conj" | "disj") => {
                    let (ctx, op) = if kind == "conj" {
                        ("BoolNraSpec::Conj", BoolNraOp::Conj)
                    } else {
                        ("BoolNraSpec::Disj", BoolNraOp::Disj)
                    };
                    let lhs = obj_req(entries, "lhs", ctx)?;
                    let rhs = obj_req(entries, "rhs", ctx)?;
                    ops.push(PostOrderOp::Build(op));
                    ops.push(PostOrderOp::Enter(rhs));
                    ops.push(PostOrderOp::Enter(lhs));
                }
                other => {
                    return Err(format!(
                        "unknown BoolNraSpec kind `{}`",
                        format_bounded_snippet(other)
                    ));
                }
            }
            Ok(())
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NraFilterBatchSpec {
    pub grid_cells: Option<u32>,
    pub formulas: Vec<BoolNraSpec>,
}

impl NraFilterBatchSpec {
    pub fn to_bool_nras(&self) -> Result<Vec<BoolNRA>, String> {
        self.formulas.iter().map(BoolNraSpec::to_bool_nra).collect()
    }
}

impl FromIterJsonTrusted for NraFilterBatchSpec {
    const TYPE_NAME: &'static str = "NraFilterBatchSpec";

    fn from_iter_json_trusted(v: &IterJsonValue) -> Result<Self, String> {
        match v {
            IterJsonValue::Array(items) => {
                let formulas = items
                    .iter()
                    .map(BoolNraSpec::from_iter_json_trusted)
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(NraFilterBatchSpec {
                    grid_cells: None,
                    formulas,
                })
            }
            IterJsonValue::Object(entries) => {
                let grid_cells = match obj_get(entries, "grid_cells") {
                    None | Some(IterJsonValue::Null) => None,
                    Some(gv) => {
                        let raw_u64 = gv.as_u64().ok_or_else(|| {
                            "expected non-negative u32 for NraFilterBatchSpec::grid_cells"
                                .to_string()
                        })?;
                        let cells = u32::try_from(raw_u64).map_err(|_| {
                            format!("grid_cells `{raw_u64}` overflows u32 in NraFilterBatchSpec")
                        })?;
                        Some(cells)
                    }
                };
                let raw_formulas = parse_array(
                    obj_req(entries, "formulas", "NraFilterBatchSpec")?,
                    "NraFilterBatchSpec::formulas",
                )?;
                let formulas = raw_formulas
                    .iter()
                    .map(BoolNraSpec::from_iter_json_trusted)
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(NraFilterBatchSpec {
                    grid_cells,
                    formulas,
                })
            }
            _ => Err(
                "expected {\"formulas\": [...], ...} object or BoolNraSpec array for NraFilterBatchSpec"
                    .to_string(),
            ),
        }
    }
}

pub fn parse_bool_nra_str(raw: &str) -> Result<BoolNraSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "BoolNraSpec")?;
    BoolNraSpec::from_iter_json_trusted(&val)
}

pub fn parse_nra_filter_batch_str(raw: &str) -> Result<NraFilterBatchSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "NraFilterBatchSpec")?;
    NraFilterBatchSpec::from_iter_json_trusted(&val)
}

// ---------------------------------------------------------------------------
// Serde bounds, `from_iter_json`, and iterative `write_json` / `to_json_string`
// ---------------------------------------------------------------------------

impl_from_iter_json!(
    IntSpec,
    IntPolySpec,
    IntArithAtomSpec,
    IntFormulaSpec,
    IntTraceEventSpec,
    IntTraceSpec,
    UniPolyRatSpec,
    BoolNraSpec,
    NraFilterBatchSpec,
);

enum ExtDepthRoot<'a> {
    IntPoly(&'a IntPolySpec),
    IntAtom(&'a IntArithAtomSpec),
    IntFormula(&'a IntFormulaSpec),
    BoolNra(&'a BoolNraSpec),
}

fn ext_spec_depth_exceeds_limit(root: ExtDepthRoot<'_>, max_depth: usize) -> bool {
    let mut stack = vec![(root, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        if depth > max_depth {
            return true;
        }
        let next = depth + 1;
        match node {
            ExtDepthRoot::IntPoly(p) => match p {
                IntPolySpec::Const { .. } | IntPolySpec::Var { .. } => {}
                IntPolySpec::Add { lhs, rhs }
                | IntPolySpec::Sub { lhs, rhs }
                | IntPolySpec::Mul { lhs, rhs } => {
                    stack.push((ExtDepthRoot::IntPoly(rhs), next));
                    stack.push((ExtDepthRoot::IntPoly(lhs), next));
                }
            },
            ExtDepthRoot::IntAtom(atom) => match atom {
                IntArithAtomSpec::Cmp { lhs, rhs, .. } => {
                    stack.push((ExtDepthRoot::IntPoly(rhs), next));
                    stack.push((ExtDepthRoot::IntPoly(lhs), next));
                }
                IntArithAtomSpec::Congr { expr, .. } => {
                    stack.push((ExtDepthRoot::IntPoly(expr), next));
                }
            },
            ExtDepthRoot::IntFormula(f) => match f {
                IntFormulaSpec::Atom { atom } => {
                    stack.push((ExtDepthRoot::IntAtom(atom), next));
                }
                IntFormulaSpec::Rel { .. } | IntFormulaSpec::Tp { .. } => {}
                IntFormulaSpec::Neg { inner }
                | IntFormulaSpec::Prev { inner, .. }
                | IntFormulaSpec::Once { inner, .. }
                | IntFormulaSpec::Next { inner, .. }
                | IntFormulaSpec::Eventually { inner, .. }
                | IntFormulaSpec::ExAdom { inner }
                | IntFormulaSpec::ExZ { inner } => {
                    stack.push((ExtDepthRoot::IntFormula(inner), next));
                }
                IntFormulaSpec::Conj { lhs, rhs }
                | IntFormulaSpec::Disj { lhs, rhs }
                | IntFormulaSpec::Since { lhs, rhs, .. }
                | IntFormulaSpec::Until { lhs, rhs, .. } => {
                    stack.push((ExtDepthRoot::IntFormula(rhs), next));
                    stack.push((ExtDepthRoot::IntFormula(lhs), next));
                }
            },
            ExtDepthRoot::BoolNra(b) => match b {
                BoolNraSpec::Guard { .. } | BoolNraSpec::Atom { .. } => {}
                BoolNraSpec::Neg { inner } => {
                    stack.push((ExtDepthRoot::BoolNra(inner), next));
                }
                BoolNraSpec::Conj { lhs, rhs } | BoolNraSpec::Disj { lhs, rhs } => {
                    stack.push((ExtDepthRoot::BoolNra(rhs), next));
                    stack.push((ExtDepthRoot::BoolNra(lhs), next));
                }
            },
        }
    }
    false
}

impl SerdeDepthGuard for IntSpec {}
impl SerdeDepthGuard for IntTraceEventSpec {}
impl SerdeDepthGuard for IntTraceSpec {}
impl SerdeDepthGuard for UniPolyRatSpec {}

impl SerdeDepthGuard for IntPolySpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        ext_spec_depth_exceeds_limit(ExtDepthRoot::IntPoly(self), max_depth)
    }
}

impl SerdeDepthGuard for IntArithAtomSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        ext_spec_depth_exceeds_limit(ExtDepthRoot::IntAtom(self), max_depth)
    }
}

impl SerdeDepthGuard for IntFormulaSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        ext_spec_depth_exceeds_limit(ExtDepthRoot::IntFormula(self), max_depth)
    }
}

impl SerdeDepthGuard for BoolNraSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        ext_spec_depth_exceeds_limit(ExtDepthRoot::BoolNra(self), max_depth)
    }
}

impl SerdeDepthGuard for NraFilterBatchSpec {
    fn exceeds_serde_depth(&self, max_depth: usize) -> bool {
        self.formulas
            .iter()
            .any(|f| f.exceeds_serde_depth(max_depth))
    }
}

impl serde::Serialize for Bounded<'_, IntPolySpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            IntPolySpec::Const { value } => ser_map!(s, 2, "kind" => "const", "value" => value),
            IntPolySpec::Var { id } => ser_map!(s, 2, "kind" => "var", "id" => id),
            IntPolySpec::Add { lhs, rhs } => {
                ser_map!(s, 3, "kind" => "add", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref()))
            }
            IntPolySpec::Sub { lhs, rhs } => {
                ser_map!(s, 3, "kind" => "sub", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref()))
            }
            IntPolySpec::Mul { lhs, rhs } => {
                ser_map!(s, 3, "kind" => "mul", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref()))
            }
        }
    }
}

impl serde::Serialize for Bounded<'_, IntArithAtomSpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            IntArithAtomSpec::Cmp { op, lhs, rhs } => {
                ser_map!(s, 4, "kind" => "cmp", "op" => op, "lhs" => &Bounded(lhs), "rhs" => &Bounded(rhs))
            }
            IntArithAtomSpec::Congr { expr, modulus, rem } => {
                ser_map!(s, 4, "kind" => "congr", "expr" => &Bounded(expr), "modulus" => modulus, "rem" => rem)
            }
        }
    }
}

impl serde::Serialize for Bounded<'_, IntFormulaSpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            IntFormulaSpec::Atom { atom } => ser_map!(s, 2, "kind" => "atom", "atom" => &Bounded(atom)),
            IntFormulaSpec::Rel { rel, args } => ser_map!(s, 3, "kind" => "rel", "rel" => rel, "args" => args),
            IntFormulaSpec::Tp { var } => ser_map!(s, 2, "kind" => "tp", "var" => var),
            IntFormulaSpec::Neg { inner } => {
                ser_map!(s, 2, "kind" => "neg", "inner" => &Bounded(inner.as_ref()))
            }
            IntFormulaSpec::Conj { lhs, rhs } => {
                ser_map!(s, 3, "kind" => "conj", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref()))
            }
            IntFormulaSpec::Disj { lhs, rhs } => {
                ser_map!(s, 3, "kind" => "disj", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref()))
            }
            IntFormulaSpec::Prev { interval, inner } => {
                ser_map!(s, 3, "kind" => "prev", "interval" => interval, "inner" => &Bounded(inner.as_ref()))
            }
            IntFormulaSpec::Once { interval, inner } => {
                ser_map!(s, 3, "kind" => "once", "interval" => interval, "inner" => &Bounded(inner.as_ref()))
            }
            IntFormulaSpec::Since { interval, lhs, rhs } => {
                ser_map!(s, 4, "kind" => "since", "interval" => interval, "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref()))
            }
            IntFormulaSpec::Next { interval, inner } => {
                ser_map!(s, 3, "kind" => "next", "interval" => interval, "inner" => &Bounded(inner.as_ref()))
            }
            IntFormulaSpec::Eventually { interval, inner } => {
                ser_map!(s, 3, "kind" => "eventually", "interval" => interval, "inner" => &Bounded(inner.as_ref()))
            }
            IntFormulaSpec::Until { interval, lhs, rhs } => {
                ser_map!(s, 4, "kind" => "until", "interval" => interval, "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref()))
            }
            IntFormulaSpec::ExAdom { inner } => {
                ser_map!(s, 2, "kind" => "ex_adom", "inner" => &Bounded(inner.as_ref()))
            }
            IntFormulaSpec::ExZ { inner } => {
                ser_map!(s, 2, "kind" => "ex_z", "inner" => &Bounded(inner.as_ref()))
            }
        }
    }
}

impl serde::Serialize for Bounded<'_, BoolNraSpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            BoolNraSpec::Guard { value } => ser_map!(s, 2, "kind" => "guard", "value" => value),
            BoolNraSpec::Atom { poly, op } => ser_map!(s, 3, "kind" => "atom", "poly" => poly, "op" => op),
            BoolNraSpec::Neg { inner } => {
                ser_map!(s, 2, "kind" => "neg", "inner" => &Bounded(inner.as_ref()))
            }
            BoolNraSpec::Conj { lhs, rhs } => {
                ser_map!(s, 3, "kind" => "conj", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref()))
            }
            BoolNraSpec::Disj { lhs, rhs } => {
                ser_map!(s, 3, "kind" => "disj", "lhs" => &Bounded(lhs.as_ref()), "rhs" => &Bounded(rhs.as_ref()))
            }
        }
    }
}

impl serde::Serialize for Bounded<'_, NraFilterBatchSpec> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0.grid_cells {
            Some(gc) => ser_map!(
                s,
                2,
                "grid_cells" => &gc,
                "formulas" => &Bounded(self.0.formulas.as_slice())
            ),
            None => ser_map!(s, 1, "formulas" => &Bounded(self.0.formulas.as_slice())),
        }
    }
}

impl_bounded_serialize!(
    IntPolySpec,
    IntArithAtomSpec,
    IntFormulaSpec,
    BoolNraSpec,
    NraFilterBatchSpec,
);

impl_deserialize_spec!(
    IntSpec,
    IntPolySpec,
    IntArithAtomSpec,
    IntFormulaSpec,
    IntTraceEventSpec,
    IntTraceSpec,
    UniPolyRatSpec,
    BoolNraSpec,
    NraFilterBatchSpec,
);

enum ExtJsonSerTok<'a> {
    Bytes(&'static [u8]),
    Str(&'a str),
    Usize(usize),
    U32(u32),
    Bool(bool),
    Int(&'a IntSpec),
    Rat(&'a RationalSpec),
    Cmp(CmpOpSpec),
    Interval(&'a IntervalSpec),
    IntPoly(&'a IntPolySpec),
    IntAtom(&'a IntArithAtomSpec),
    IntFormula(&'a IntFormulaSpec),
    UniPoly(&'a UniPolyRatSpec),
    BoolNra(&'a BoolNraSpec),
    NraBatch(&'a NraFilterBatchSpec),
}

fn push_ext_slice<'a, T>(
    stack: &mut Vec<ExtJsonSerTok<'a>>,
    items: &'a [T],
    make: fn(&'a T) -> ExtJsonSerTok<'a>,
) {
    stack.push(ExtJsonSerTok::Bytes(b"]"));
    for (idx, it) in items.iter().enumerate().rev() {
        stack.push(make(it));
        if idx > 0 {
            stack.push(ExtJsonSerTok::Bytes(b","));
        }
    }
    stack.push(ExtJsonSerTok::Bytes(b"["));
}

fn write_ext_spec_toks<'a>(
    mut stack: Vec<ExtJsonSerTok<'a>>,
    w: &mut impl std::io::Write,
) -> std::io::Result<()> {
    while let Some(tok) = stack.pop() {
        match tok {
            ExtJsonSerTok::Bytes(bs) => w.write_all(bs)?,
            ExtJsonSerTok::Str(s) => write_escaped_str(w, s)?,
            ExtJsonSerTok::Usize(u) => write!(w, "{u}")?,
            ExtJsonSerTok::U32(u) => write!(w, "{u}")?,
            ExtJsonSerTok::Bool(b) => w.write_all(if b { b"true" } else { b"false" })?,
            ExtJsonSerTok::Int(v) => match v {
                IntSpec::Int(n) => write!(w, "{n}")?,
                IntSpec::Text(s) => write_escaped_str(w, s)?,
            },
            ExtJsonSerTok::Rat(r) => match r {
                RationalSpec::Int(n) => write!(w, "{n}")?,
                RationalSpec::Text(s) => write_escaped_str(w, s)?,
                RationalSpec::Pair { num, den } => write!(w, "{{\"num\":{num},\"den\":{den}}}")?,
            },
            ExtJsonSerTok::Cmp(c) => w.write_all(match c {
                CmpOpSpec::Eq => b"\"eq\"",
                CmpOpSpec::Ne => b"\"ne\"",
                CmpOpSpec::Lt => b"\"lt\"",
                CmpOpSpec::Le => b"\"le\"",
                CmpOpSpec::Gt => b"\"gt\"",
                CmpOpSpec::Ge => b"\"ge\"",
            })?,
            ExtJsonSerTok::Interval(iv) => push_toks!(
                stack,
                ExtJsonSerTok::Bytes(b"}"),
                ExtJsonSerTok::Bool(iv.right_open),
                ExtJsonSerTok::Bytes(b",\"right_open\":"),
                ExtJsonSerTok::Bool(iv.left_open),
                ExtJsonSerTok::Bytes(b",\"left_open\":"),
                match &iv.right {
                    Some(r) => ExtJsonSerTok::Rat(r),
                    None => ExtJsonSerTok::Bytes(b"null"),
                },
                ExtJsonSerTok::Bytes(b",\"right\":"),
                ExtJsonSerTok::Rat(&iv.left),
                ExtJsonSerTok::Bytes(b"{\"left\":")
            ),
            ExtJsonSerTok::IntPoly(p) => match p {
                IntPolySpec::Const { value } => push_toks!(
                    stack,
                    ExtJsonSerTok::Bytes(b"}"),
                    ExtJsonSerTok::Int(value),
                    ExtJsonSerTok::Bytes(b"{\"kind\":\"const\",\"value\":")
                ),
                IntPolySpec::Var { id } => write!(w, "{{\"kind\":\"var\",\"id\":{id}}}")?,
                IntPolySpec::Add { lhs, rhs }
                | IntPolySpec::Sub { lhs, rhs }
                | IntPolySpec::Mul { lhs, rhs } => {
                    let head: &'static [u8] = match p {
                        IntPolySpec::Add { .. } => b"{\"kind\":\"add\",\"lhs\":",
                        IntPolySpec::Sub { .. } => b"{\"kind\":\"sub\",\"lhs\":",
                        _ => b"{\"kind\":\"mul\",\"lhs\":",
                    };
                    push_toks!(
                        stack,
                        ExtJsonSerTok::Bytes(b"}"),
                        ExtJsonSerTok::IntPoly(rhs),
                        ExtJsonSerTok::Bytes(b",\"rhs\":"),
                        ExtJsonSerTok::IntPoly(lhs),
                        ExtJsonSerTok::Bytes(head)
                    );
                }
            },
            ExtJsonSerTok::IntAtom(a) => match a {
                IntArithAtomSpec::Cmp { op, lhs, rhs } => push_toks!(
                    stack,
                    ExtJsonSerTok::Bytes(b"}"),
                    ExtJsonSerTok::IntPoly(rhs),
                    ExtJsonSerTok::Bytes(b",\"rhs\":"),
                    ExtJsonSerTok::IntPoly(lhs),
                    ExtJsonSerTok::Bytes(b",\"lhs\":"),
                    ExtJsonSerTok::Cmp(*op),
                    ExtJsonSerTok::Bytes(b"{\"kind\":\"cmp\",\"op\":")
                ),
                IntArithAtomSpec::Congr { expr, modulus, rem } => push_toks!(
                    stack,
                    ExtJsonSerTok::Bytes(b"}"),
                    ExtJsonSerTok::Int(rem),
                    ExtJsonSerTok::Bytes(b",\"rem\":"),
                    ExtJsonSerTok::Usize(*modulus),
                    ExtJsonSerTok::Bytes(b",\"modulus\":"),
                    ExtJsonSerTok::IntPoly(expr),
                    ExtJsonSerTok::Bytes(b"{\"kind\":\"congr\",\"expr\":")
                ),
            },
            ExtJsonSerTok::IntFormula(f) => match f {
                IntFormulaSpec::Atom { atom } => push_toks!(
                    stack,
                    ExtJsonSerTok::Bytes(b"}"),
                    ExtJsonSerTok::IntAtom(atom),
                    ExtJsonSerTok::Bytes(b"{\"kind\":\"atom\",\"atom\":")
                ),
                IntFormulaSpec::Rel { rel, args } => {
                    stack.push(ExtJsonSerTok::Bytes(b"}"));
                    push_ext_slice(&mut stack, args, |v| ExtJsonSerTok::Usize(*v));
                    push_toks!(
                        stack,
                        ExtJsonSerTok::Bytes(b",\"args\":"),
                        ExtJsonSerTok::Str(rel),
                        ExtJsonSerTok::Bytes(b"{\"kind\":\"rel\",\"rel\":")
                    );
                }
                IntFormulaSpec::Tp { var } => write!(w, "{{\"kind\":\"tp\",\"var\":{var}}}")?,
                IntFormulaSpec::Neg { inner }
                | IntFormulaSpec::ExAdom { inner }
                | IntFormulaSpec::ExZ { inner } => {
                    let head: &'static [u8] = match f {
                        IntFormulaSpec::Neg { .. } => b"{\"kind\":\"neg\",\"inner\":",
                        IntFormulaSpec::ExAdom { .. } => b"{\"kind\":\"ex_adom\",\"inner\":",
                        _ => b"{\"kind\":\"ex_z\",\"inner\":",
                    };
                    push_toks!(
                        stack,
                        ExtJsonSerTok::Bytes(b"}"),
                        ExtJsonSerTok::IntFormula(inner),
                        ExtJsonSerTok::Bytes(head)
                    );
                }
                IntFormulaSpec::Conj { lhs, rhs } | IntFormulaSpec::Disj { lhs, rhs } => {
                    let head: &'static [u8] = if matches!(f, IntFormulaSpec::Conj { .. }) {
                        b"{\"kind\":\"conj\",\"lhs\":"
                    } else {
                        b"{\"kind\":\"disj\",\"lhs\":"
                    };
                    push_toks!(
                        stack,
                        ExtJsonSerTok::Bytes(b"}"),
                        ExtJsonSerTok::IntFormula(rhs),
                        ExtJsonSerTok::Bytes(b",\"rhs\":"),
                        ExtJsonSerTok::IntFormula(lhs),
                        ExtJsonSerTok::Bytes(head)
                    );
                }
                IntFormulaSpec::Prev { interval, inner }
                | IntFormulaSpec::Once { interval, inner }
                | IntFormulaSpec::Next { interval, inner }
                | IntFormulaSpec::Eventually { interval, inner } => {
                    let head: &'static [u8] = match f {
                        IntFormulaSpec::Prev { .. } => b"{\"kind\":\"prev\",\"interval\":",
                        IntFormulaSpec::Once { .. } => b"{\"kind\":\"once\",\"interval\":",
                        IntFormulaSpec::Next { .. } => b"{\"kind\":\"next\",\"interval\":",
                        _ => b"{\"kind\":\"eventually\",\"interval\":",
                    };
                    push_toks!(
                        stack,
                        ExtJsonSerTok::Bytes(b"}"),
                        ExtJsonSerTok::IntFormula(inner),
                        ExtJsonSerTok::Bytes(b",\"inner\":"),
                        ExtJsonSerTok::Interval(interval),
                        ExtJsonSerTok::Bytes(head)
                    );
                }
                IntFormulaSpec::Since { interval, lhs, rhs }
                | IntFormulaSpec::Until { interval, lhs, rhs } => {
                    let head: &'static [u8] = if matches!(f, IntFormulaSpec::Since { .. }) {
                        b"{\"kind\":\"since\",\"interval\":"
                    } else {
                        b"{\"kind\":\"until\",\"interval\":"
                    };
                    push_toks!(
                        stack,
                        ExtJsonSerTok::Bytes(b"}"),
                        ExtJsonSerTok::IntFormula(rhs),
                        ExtJsonSerTok::Bytes(b",\"rhs\":"),
                        ExtJsonSerTok::IntFormula(lhs),
                        ExtJsonSerTok::Bytes(b",\"lhs\":"),
                        ExtJsonSerTok::Interval(interval),
                        ExtJsonSerTok::Bytes(head)
                    );
                }
            },
            ExtJsonSerTok::UniPoly(u) => {
                stack.push(ExtJsonSerTok::Bytes(b"}"));
                push_ext_slice(&mut stack, &u.coeffs, |c| ExtJsonSerTok::Rat(c));
                stack.push(ExtJsonSerTok::Bytes(b"{\"coeffs\":"));
            }
            ExtJsonSerTok::BoolNra(b) => match b {
                BoolNraSpec::Guard { value } => push_toks!(
                    stack,
                    ExtJsonSerTok::Bytes(b"}"),
                    ExtJsonSerTok::Bool(*value),
                    ExtJsonSerTok::Bytes(b"{\"kind\":\"guard\",\"value\":")
                ),
                BoolNraSpec::Atom { poly, op } => push_toks!(
                    stack,
                    ExtJsonSerTok::Bytes(b"}"),
                    ExtJsonSerTok::Cmp(*op),
                    ExtJsonSerTok::Bytes(b",\"op\":"),
                    ExtJsonSerTok::UniPoly(poly),
                    ExtJsonSerTok::Bytes(b"{\"kind\":\"atom\",\"poly\":")
                ),
                BoolNraSpec::Neg { inner } => push_toks!(
                    stack,
                    ExtJsonSerTok::Bytes(b"}"),
                    ExtJsonSerTok::BoolNra(inner),
                    ExtJsonSerTok::Bytes(b"{\"kind\":\"neg\",\"inner\":")
                ),
                BoolNraSpec::Conj { lhs, rhs } | BoolNraSpec::Disj { lhs, rhs } => {
                    let head: &'static [u8] = if matches!(b, BoolNraSpec::Conj { .. }) {
                        b"{\"kind\":\"conj\",\"lhs\":"
                    } else {
                        b"{\"kind\":\"disj\",\"lhs\":"
                    };
                    push_toks!(
                        stack,
                        ExtJsonSerTok::Bytes(b"}"),
                        ExtJsonSerTok::BoolNra(rhs),
                        ExtJsonSerTok::Bytes(b",\"rhs\":"),
                        ExtJsonSerTok::BoolNra(lhs),
                        ExtJsonSerTok::Bytes(head)
                    );
                }
            },
            ExtJsonSerTok::NraBatch(batch) => {
                stack.push(ExtJsonSerTok::Bytes(b"}"));
                push_ext_slice(&mut stack, &batch.formulas, ExtJsonSerTok::BoolNra);
                if let Some(gc) = batch.grid_cells {
                    push_toks!(
                        stack,
                        ExtJsonSerTok::Bytes(b",\"formulas\":"),
                        ExtJsonSerTok::U32(gc),
                        ExtJsonSerTok::Bytes(b"{\"grid_cells\":")
                    );
                } else {
                    stack.push(ExtJsonSerTok::Bytes(b"{\"formulas\":"));
                }
            }
        }
    }
    Ok(())
}

fn to_ext_json_string_via(tok: ExtJsonSerTok<'_>) -> String {
    let mut buf = Vec::new();
    write_ext_spec_toks(vec![tok], &mut buf).expect("writing JSON into Vec<u8> cannot fail");
    String::from_utf8(buf).expect("serialized JSON is valid UTF-8")
}

macro_rules! impl_ext_write_json {
    ($($ty:ty => $tok:path),* $(,)?) => {
        $(
            impl $ty {
                pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
                    write_ext_spec_toks(vec![$tok(self)], w)
                }

                pub fn to_json_string(&self) -> String {
                    to_ext_json_string_via($tok(self))
                }
            }
        )*
    };
}

impl_ext_write_json!(
    IntPolySpec => ExtJsonSerTok::IntPoly,
    IntArithAtomSpec => ExtJsonSerTok::IntAtom,
    IntFormulaSpec => ExtJsonSerTok::IntFormula,
    UniPolyRatSpec => ExtJsonSerTok::UniPoly,
    BoolNraSpec => ExtJsonSerTok::BoolNra,
    NraFilterBatchSpec => ExtJsonSerTok::NraBatch,
);
