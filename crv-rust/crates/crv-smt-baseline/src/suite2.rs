use std::collections::{BTreeSet, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;

use crv_bench::generators::SplitMix64;
use crv_bench::provenance::try_alloc_vec;
use crv_bench::z3_oracle::{
    Z3Status, collect_smtlib_tokens, core_formula_to_smt_queries_batch, future_window_index_range,
    past_window_index_range, push_smt_term_fragment, run_z3_queries,
};
use crv_cli::schema::{CoreFormulaSpec, parse_core_trace_str, parse_rational_text};
use crv_core::iter_json::IterJsonValue;
use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Interval, Poly, RightBound, Snapshot, compile_lia,
    compile_lra, try_eval_lia_plan_trace, try_eval_plan_trace,
};
use crv_cuda::HellyEventInput;
use num_bigint::BigInt;
use num_rational::BigRational;
use serde::de::{DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde::ser::{Error as _, SerializeMap as _};
use serde::Serialize;

use crate::config::{Z3BaselineConfig, Z3Logic, Z3Mode};
use crate::monitor::IncrementalZ3Monitor;

// ============================================================================
// IntFormulaSpec JSON Schema (Aligned with Suite II LIA policies)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Suite2Logic {
    Lra,
    Lia,
}

impl Suite2Logic {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_uppercase().as_str() {
            "LRA" | "QF_LRA" => Ok(Suite2Logic::Lra),
            "LIA" | "QF_LIA" => Ok(Suite2Logic::Lia),
            other => {
                let preview = preview_bounded_str(other, 64);
                Err(format!(
                    "unsupported Suite II logic `{preview}`; expected `LRA`, `QF_LRA`, `LIA`, or `QF_LIA`"
                ))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LiaPolicyFileSpec {
    pub logic: String,
    pub formula: IntFormulaSpec,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IntPolySpec {
    pub constant: String,
    pub terms: Vec<(usize, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IntIntervalSpec {
    pub lower: String,
    pub left_open: bool,
    pub upper: Option<String>,
    pub right_open: bool,
}

pub enum IntFormulaSpec {
    IntCmp { poly: IntPolySpec, cmp: String },
    Congr {
        poly: IntPolySpec,
        modulus: String,
        remainder: String,
    },
    Rel { rel: usize, vars: Vec<usize> },
    Tp { var: usize },
    Neg { sub: Box<IntFormulaSpec> },
    Conj {
        lhs: Box<IntFormulaSpec>,
        rhs: Box<IntFormulaSpec>,
    },
    Disj {
        lhs: Box<IntFormulaSpec>,
        rhs: Box<IntFormulaSpec>,
    },
    Prev {
        interval: IntIntervalSpec,
        sub: Box<IntFormulaSpec>,
    },
    Once {
        interval: IntIntervalSpec,
        sub: Box<IntFormulaSpec>,
    },
    Since {
        interval: IntIntervalSpec,
        lhs: Box<IntFormulaSpec>,
        rhs: Box<IntFormulaSpec>,
    },
    ExAdom { body: Box<IntFormulaSpec> },
    ExZ { body: Box<IntFormulaSpec> },
}

fn write_json_escaped_str(w: &mut impl Write, s: &str) -> std::io::Result<()> {
    w.write_all(b"\"")?;
    let bytes = s.as_bytes();
    let mut start = 0usize;
    for (idx, &b) in bytes.iter().enumerate() {
        let esc: Option<&[u8]> = match b {
            b'"' => Some(b"\\\""),
            b'\\' => Some(b"\\\\"),
            b'\x08' => Some(b"\\b"),
            b'\x0c' => Some(b"\\f"),
            b'\n' => Some(b"\\n"),
            b'\r' => Some(b"\\r"),
            b'\t' => Some(b"\\t"),
            c if c < 0x20 => {
                if start < idx {
                    w.write_all(&bytes[start..idx])?;
                }
                write!(w, "\\u{:04x}", c)?;
                start = idx + 1;
                None
            }
            _ => None,
        };
        if let Some(seq) = esc {
            if start < idx {
                w.write_all(&bytes[start..idx])?;
            }
            w.write_all(seq)?;
            start = idx + 1;
        }
    }
    if start < bytes.len() {
        w.write_all(&bytes[start..])?;
    }
    w.write_all(b"\"")
}

fn write_int_poly_spec_json(w: &mut impl Write, p: &IntPolySpec) -> std::io::Result<()> {
    w.write_all(b"{\"constant\":")?;
    write_json_escaped_str(w, &p.constant)?;
    w.write_all(b",\"terms\":[")?;
    for (idx, (var, coeff)) in p.terms.iter().enumerate() {
        if idx > 0 {
            w.write_all(b",")?;
        }
        write!(w, "[{var},")?;
        write_json_escaped_str(w, coeff)?;
        w.write_all(b"]")?;
    }
    w.write_all(b"]}")
}

fn write_int_interval_spec_json(w: &mut impl Write, iv: &IntIntervalSpec) -> std::io::Result<()> {
    w.write_all(b"{\"lower\":")?;
    write_json_escaped_str(w, &iv.lower)?;
    write!(
        w,
        ",\"left_open\":{},\"upper\":",
        if iv.left_open { "true" } else { "false" }
    )?;
    match &iv.upper {
        None => w.write_all(b"null")?,
        Some(u) => write_json_escaped_str(w, u)?,
    }
    write!(
        w,
        ",\"right_open\":{}}}",
        if iv.right_open { "true" } else { "false" }
    )
}

const MAX_SAFE_SERDE_DEPTH: usize = 64;
const MAX_SERDE_CONTAINER_DEPTH: usize = 256;
const SERDE_SER_DEPTH_ERR: &str =
    "nesting depth exceeds safe recursive serde::Serializer limit; use write_json / to_json_string";
const SERDE_DE_DEPTH_ERR: &str =
    "nesting depth exceeds safe recursive serde limit; use parse_int_formula_spec_iter / parse_lia_policy_file_iter instead";

impl IntFormulaSpec {
    /// Checks whether 0-based edge nesting depth of `self` exceeds `max_depth`,
    /// stopping early as soon as any node reaches `d > max_depth` (aligned with `crv_cli::schema`).
    fn depth_exceeds_limit(&self, max_depth: usize) -> bool {
        let mut stack = vec![(self, 0usize)];
        while let Some((node, d)) = stack.pop() {
            if d > max_depth {
                return true;
            }
            let next = d + 1;
            match node {
                IntFormulaSpec::IntCmp { .. }
                | IntFormulaSpec::Congr { .. }
                | IntFormulaSpec::Rel { .. }
                | IntFormulaSpec::Tp { .. } => {}
                IntFormulaSpec::Neg { sub }
                | IntFormulaSpec::Prev { sub, .. }
                | IntFormulaSpec::Once { sub, .. } => stack.push((sub, next)),
                IntFormulaSpec::ExAdom { body } | IntFormulaSpec::ExZ { body } => {
                    stack.push((body, next));
                }
                IntFormulaSpec::Conj { lhs, rhs }
                | IntFormulaSpec::Disj { lhs, rhs }
                | IntFormulaSpec::Since { lhs, rhs, .. } => {
                    stack.push((rhs, next));
                    stack.push((lhs, next));
                }
            }
        }
        false
    }

    /// Iteratively serializes `self` as compact RFC 8259 JSON onto `w` with an explicit heap stack,
    /// supporting arbitrary nesting depth (`32,768+`) on a 2 MiB thread stack.
    pub fn write_json(&self, w: &mut impl Write) -> std::io::Result<()> {
        enum Op<'a> {
            Enter(&'a IntFormulaSpec),
            Raw(&'static str),
        }
        let mut ops = vec![Op::Enter(self)];
        while let Some(op) = ops.pop() {
            match op {
                Op::Raw(s) => w.write_all(s.as_bytes())?,
                Op::Enter(node) => match node {
                    IntFormulaSpec::IntCmp { poly, cmp } => {
                        w.write_all(b"{\"op\":\"IntCmp\",\"poly\":")?;
                        write_int_poly_spec_json(w, poly)?;
                        w.write_all(b",\"cmp\":")?;
                        write_json_escaped_str(w, cmp)?;
                        w.write_all(b"}")?;
                    }
                    IntFormulaSpec::Congr {
                        poly,
                        modulus,
                        remainder,
                    } => {
                        w.write_all(b"{\"op\":\"Congr\",\"poly\":")?;
                        write_int_poly_spec_json(w, poly)?;
                        w.write_all(b",\"modulus\":")?;
                        write_json_escaped_str(w, modulus)?;
                        w.write_all(b",\"remainder\":")?;
                        write_json_escaped_str(w, remainder)?;
                        w.write_all(b"}")?;
                    }
                    IntFormulaSpec::Rel { rel, vars } => {
                        write!(w, "{{\"op\":\"Rel\",\"rel\":{rel},\"vars\":[")?;
                        for (idx, v) in vars.iter().enumerate() {
                            if idx > 0 {
                                w.write_all(b",")?;
                            }
                            write!(w, "{v}")?;
                        }
                        w.write_all(b"]}")?;
                    }
                    IntFormulaSpec::Tp { var } => {
                        write!(w, "{{\"op\":\"Tp\",\"var\":{var}}}")?;
                    }
                    IntFormulaSpec::Neg { sub } => {
                        w.write_all(b"{\"op\":\"Neg\",\"sub\":")?;
                        ops.push(Op::Raw("}"));
                        ops.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Conj { lhs, rhs } => {
                        w.write_all(b"{\"op\":\"Conj\",\"lhs\":")?;
                        ops.push(Op::Raw("}"));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Raw(",\"rhs\":"));
                        ops.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::Disj { lhs, rhs } => {
                        w.write_all(b"{\"op\":\"Disj\",\"lhs\":")?;
                        ops.push(Op::Raw("}"));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Raw(",\"rhs\":"));
                        ops.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::Prev { interval, sub } => {
                        w.write_all(b"{\"op\":\"Prev\",\"interval\":")?;
                        write_int_interval_spec_json(w, interval)?;
                        w.write_all(b",\"sub\":")?;
                        ops.push(Op::Raw("}"));
                        ops.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Once { interval, sub } => {
                        w.write_all(b"{\"op\":\"Once\",\"interval\":")?;
                        write_int_interval_spec_json(w, interval)?;
                        w.write_all(b",\"sub\":")?;
                        ops.push(Op::Raw("}"));
                        ops.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Since { interval, lhs, rhs } => {
                        w.write_all(b"{\"op\":\"Since\",\"interval\":")?;
                        write_int_interval_spec_json(w, interval)?;
                        w.write_all(b",\"lhs\":")?;
                        ops.push(Op::Raw("}"));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Raw(",\"rhs\":"));
                        ops.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::ExAdom { body } => {
                        w.write_all(b"{\"op\":\"ExAdom\",\"body\":")?;
                        ops.push(Op::Raw("}"));
                        ops.push(Op::Enter(body));
                    }
                    IntFormulaSpec::ExZ { body } => {
                        w.write_all(b"{\"op\":\"ExZ\",\"body\":")?;
                        ops.push(Op::Raw("}"));
                        ops.push(Op::Enter(body));
                    }
                },
            }
        }
        Ok(())
    }

    pub fn to_json_string(&self) -> String {
        let mut buf = Vec::new();
        let _ = self.write_json(&mut buf);
        String::from_utf8(buf).expect("JSON output is valid UTF-8")
    }
}

impl LiaPolicyFileSpec {
    pub fn write_json(&self, w: &mut impl Write) -> std::io::Result<()> {
        w.write_all(b"{\"logic\":")?;
        write_json_escaped_str(w, &self.logic)?;
        w.write_all(b",\"formula\":")?;
        self.formula.write_json(w)?;
        w.write_all(b"}")
    }

    pub fn to_json_string(&self) -> String {
        let mut buf = Vec::new();
        let _ = self.write_json(&mut buf);
        String::from_utf8(buf).expect("JSON output is valid UTF-8")
    }
}

impl Serialize for IntFormulaSpec {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if self.depth_exceeds_limit(MAX_SAFE_SERDE_DEPTH) {
            return Err(S::Error::custom(SERDE_SER_DEPTH_ERR));
        }
        match self {
            IntFormulaSpec::IntCmp { poly, cmp } => {
                let mut m = serializer.serialize_map(Some(3))?;
                m.serialize_entry("op", "IntCmp")?;
                m.serialize_entry("poly", poly)?;
                m.serialize_entry("cmp", cmp)?;
                m.end()
            }
            IntFormulaSpec::Congr {
                poly,
                modulus,
                remainder,
            } => {
                let mut m = serializer.serialize_map(Some(4))?;
                m.serialize_entry("op", "Congr")?;
                m.serialize_entry("poly", poly)?;
                m.serialize_entry("modulus", modulus)?;
                m.serialize_entry("remainder", remainder)?;
                m.end()
            }
            IntFormulaSpec::Rel { rel, vars } => {
                let mut m = serializer.serialize_map(Some(3))?;
                m.serialize_entry("op", "Rel")?;
                m.serialize_entry("rel", rel)?;
                m.serialize_entry("vars", vars)?;
                m.end()
            }
            IntFormulaSpec::Tp { var } => {
                let mut m = serializer.serialize_map(Some(2))?;
                m.serialize_entry("op", "Tp")?;
                m.serialize_entry("var", var)?;
                m.end()
            }
            IntFormulaSpec::Neg { sub } => {
                let mut m = serializer.serialize_map(Some(2))?;
                m.serialize_entry("op", "Neg")?;
                m.serialize_entry("sub", sub)?;
                m.end()
            }
            IntFormulaSpec::Conj { lhs, rhs } => {
                let mut m = serializer.serialize_map(Some(3))?;
                m.serialize_entry("op", "Conj")?;
                m.serialize_entry("lhs", lhs)?;
                m.serialize_entry("rhs", rhs)?;
                m.end()
            }
            IntFormulaSpec::Disj { lhs, rhs } => {
                let mut m = serializer.serialize_map(Some(3))?;
                m.serialize_entry("op", "Disj")?;
                m.serialize_entry("lhs", lhs)?;
                m.serialize_entry("rhs", rhs)?;
                m.end()
            }
            IntFormulaSpec::Prev { interval, sub } => {
                let mut m = serializer.serialize_map(Some(3))?;
                m.serialize_entry("op", "Prev")?;
                m.serialize_entry("interval", interval)?;
                m.serialize_entry("sub", sub)?;
                m.end()
            }
            IntFormulaSpec::Once { interval, sub } => {
                let mut m = serializer.serialize_map(Some(3))?;
                m.serialize_entry("op", "Once")?;
                m.serialize_entry("interval", interval)?;
                m.serialize_entry("sub", sub)?;
                m.end()
            }
            IntFormulaSpec::Since { interval, lhs, rhs } => {
                let mut m = serializer.serialize_map(Some(4))?;
                m.serialize_entry("op", "Since")?;
                m.serialize_entry("interval", interval)?;
                m.serialize_entry("lhs", lhs)?;
                m.serialize_entry("rhs", rhs)?;
                m.end()
            }
            IntFormulaSpec::ExAdom { body } => {
                let mut m = serializer.serialize_map(Some(2))?;
                m.serialize_entry("op", "ExAdom")?;
                m.serialize_entry("body", body)?;
                m.end()
            }
            IntFormulaSpec::ExZ { body } => {
                let mut m = serializer.serialize_map(Some(2))?;
                m.serialize_entry("op", "ExZ")?;
                m.serialize_entry("body", body)?;
                m.end()
            }
        }
    }
}

impl Drop for IntFormulaSpec {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &IntFormulaSpec) -> bool {
            matches!(
                n,
                IntFormulaSpec::IntCmp { .. }
                    | IntFormulaSpec::Congr { .. }
                    | IntFormulaSpec::Rel { .. }
                    | IntFormulaSpec::Tp { .. }
            )
        }
        #[inline]
        fn drain(n: &mut IntFormulaSpec, stack: &mut Vec<IntFormulaSpec>) {
            match n {
                IntFormulaSpec::IntCmp { .. }
                | IntFormulaSpec::Congr { .. }
                | IntFormulaSpec::Rel { .. }
                | IntFormulaSpec::Tp { .. } => {}
                IntFormulaSpec::Neg { sub }
                | IntFormulaSpec::Prev { sub, .. }
                | IntFormulaSpec::Once { sub, .. } => {
                    if !is_leaf(sub) {
                        stack.push(std::mem::replace(sub.as_mut(), IntFormulaSpec::Tp { var: 0 }));
                    }
                }
                IntFormulaSpec::ExAdom { body } | IntFormulaSpec::ExZ { body } => {
                    if !is_leaf(body) {
                        stack.push(std::mem::replace(body.as_mut(), IntFormulaSpec::Tp { var: 0 }));
                    }
                }
                IntFormulaSpec::Conj { lhs, rhs }
                | IntFormulaSpec::Disj { lhs, rhs }
                | IntFormulaSpec::Since { lhs, rhs, .. } => {
                    if !is_leaf(rhs) {
                        stack.push(std::mem::replace(rhs.as_mut(), IntFormulaSpec::Tp { var: 0 }));
                    }
                    if !is_leaf(lhs) {
                        stack.push(std::mem::replace(lhs.as_mut(), IntFormulaSpec::Tp { var: 0 }));
                    }
                }
            }
        }
        let mut stack = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl Clone for IntFormulaSpec {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a IntFormulaSpec),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev(IntIntervalSpec),
            ExitOnce(IntIntervalSpec),
            ExitSince(IntIntervalSpec),
            ExitExAdom,
            ExitExZ,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<IntFormulaSpec> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntFormulaSpec::IntCmp { poly, cmp } => vals.push(IntFormulaSpec::IntCmp {
                        poly: poly.clone(),
                        cmp: cmp.clone(),
                    }),
                    IntFormulaSpec::Congr {
                        poly,
                        modulus,
                        remainder,
                    } => vals.push(IntFormulaSpec::Congr {
                        poly: poly.clone(),
                        modulus: modulus.clone(),
                        remainder: remainder.clone(),
                    }),
                    IntFormulaSpec::Rel { rel, vars } => vals.push(IntFormulaSpec::Rel {
                        rel: *rel,
                        vars: vars.clone(),
                    }),
                    IntFormulaSpec::Tp { var } => vals.push(IntFormulaSpec::Tp { var: *var }),
                    IntFormulaSpec::Neg { sub } => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Conj { lhs, rhs } => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::Disj { lhs, rhs } => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::Prev { interval, sub } => {
                        ops.push(Op::ExitPrev(interval.clone()));
                        ops.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Once { interval, sub } => {
                        ops.push(Op::ExitOnce(interval.clone()));
                        ops.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Since { interval, lhs, rhs } => {
                        ops.push(Op::ExitSince(interval.clone()));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::ExAdom { body } => {
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(body));
                    }
                    IntFormulaSpec::ExZ { body } => {
                        ops.push(Op::ExitExZ);
                        ops.push(Op::Enter(body));
                    }
                },
                Op::ExitNeg => {
                    let sub = Box::new(vals.pop().expect("ExitNeg"));
                    vals.push(IntFormulaSpec::Neg { sub });
                }
                Op::ExitConj => {
                    let rhs = Box::new(vals.pop().expect("ExitConj rhs"));
                    let lhs = Box::new(vals.pop().expect("ExitConj lhs"));
                    vals.push(IntFormulaSpec::Conj { lhs, rhs });
                }
                Op::ExitDisj => {
                    let rhs = Box::new(vals.pop().expect("ExitDisj rhs"));
                    let lhs = Box::new(vals.pop().expect("ExitDisj lhs"));
                    vals.push(IntFormulaSpec::Disj { lhs, rhs });
                }
                Op::ExitPrev(interval) => {
                    let sub = Box::new(vals.pop().expect("ExitPrev"));
                    vals.push(IntFormulaSpec::Prev { interval, sub });
                }
                Op::ExitOnce(interval) => {
                    let sub = Box::new(vals.pop().expect("ExitOnce"));
                    vals.push(IntFormulaSpec::Once { interval, sub });
                }
                Op::ExitSince(interval) => {
                    let rhs = Box::new(vals.pop().expect("ExitSince rhs"));
                    let lhs = Box::new(vals.pop().expect("ExitSince lhs"));
                    vals.push(IntFormulaSpec::Since { interval, lhs, rhs });
                }
                Op::ExitExAdom => {
                    let body = Box::new(vals.pop().expect("ExitExAdom"));
                    vals.push(IntFormulaSpec::ExAdom { body });
                }
                Op::ExitExZ => {
                    let body = Box::new(vals.pop().expect("ExitExZ"));
                    vals.push(IntFormulaSpec::ExZ { body });
                }
            }
        }
        vals.pop().expect("cloned IntFormulaSpec")
    }
}

impl std::fmt::Debug for IntFormulaSpec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use std::fmt::Write;
        enum Op<'a> {
            Enter(&'a IntFormulaSpec),
            Literal(&'static str),
        }
        let mut out = String::new();
        let mut stack = vec![Op::Enter(self)];
        while let Some(op) = stack.pop() {
            match op {
                Op::Literal(s) => out.push_str(s),
                Op::Enter(node) => match node {
                    IntFormulaSpec::IntCmp { poly, cmp } => {
                        write!(out, "IntCmp {{ poly: {poly:?}, cmp: {cmp:?} }}")?;
                    }
                    IntFormulaSpec::Congr {
                        poly,
                        modulus,
                        remainder,
                    } => {
                        write!(
                            out,
                            "Congr {{ poly: {poly:?}, modulus: {modulus:?}, remainder: {remainder:?} }}"
                        )?;
                    }
                    IntFormulaSpec::Rel { rel, vars } => {
                        write!(out, "Rel {{ rel: {rel:?}, vars: {vars:?} }}")?;
                    }
                    IntFormulaSpec::Tp { var } => {
                        write!(out, "Tp {{ var: {var:?} }}")?;
                    }
                    IntFormulaSpec::Neg { sub } => {
                        out.push_str("Neg { sub: ");
                        stack.push(Op::Literal(" }"));
                        stack.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Conj { lhs, rhs } => {
                        out.push_str("Conj { lhs: ");
                        stack.push(Op::Literal(" }"));
                        stack.push(Op::Enter(rhs));
                        stack.push(Op::Literal(", rhs: "));
                        stack.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::Disj { lhs, rhs } => {
                        out.push_str("Disj { lhs: ");
                        stack.push(Op::Literal(" }"));
                        stack.push(Op::Enter(rhs));
                        stack.push(Op::Literal(", rhs: "));
                        stack.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::Prev { interval, sub } => {
                        write!(out, "Prev {{ interval: {interval:?}, sub: ")?;
                        stack.push(Op::Literal(" }"));
                        stack.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Once { interval, sub } => {
                        write!(out, "Once {{ interval: {interval:?}, sub: ")?;
                        stack.push(Op::Literal(" }"));
                        stack.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Since { interval, lhs, rhs } => {
                        write!(out, "Since {{ interval: {interval:?}, lhs: ")?;
                        stack.push(Op::Literal(" }"));
                        stack.push(Op::Enter(rhs));
                        stack.push(Op::Literal(", rhs: "));
                        stack.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::ExAdom { body } => {
                        out.push_str("ExAdom { body: ");
                        stack.push(Op::Literal(" }"));
                        stack.push(Op::Enter(body));
                    }
                    IntFormulaSpec::ExZ { body } => {
                        out.push_str("ExZ { body: ");
                        stack.push(Op::Literal(" }"));
                        stack.push(Op::Enter(body));
                    }
                },
            }
        }
        f.write_str(&out)
    }
}

impl PartialEq for IntFormulaSpec {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (
                    IntFormulaSpec::IntCmp { poly: ap, cmp: ac },
                    IntFormulaSpec::IntCmp { poly: bp, cmp: bc },
                ) => {
                    if ap != bp || ac != bc {
                        return false;
                    }
                }
                (
                    IntFormulaSpec::Congr {
                        poly: ap,
                        modulus: am,
                        remainder: ar,
                    },
                    IntFormulaSpec::Congr {
                        poly: bp,
                        modulus: bm,
                        remainder: br,
                    },
                ) => {
                    if ap != bp || am != bm || ar != br {
                        return false;
                    }
                }
                (
                    IntFormulaSpec::Rel { rel: ar, vars: av },
                    IntFormulaSpec::Rel { rel: br, vars: bv },
                ) => {
                    if ar != br || av != bv {
                        return false;
                    }
                }
                (IntFormulaSpec::Tp { var: a }, IntFormulaSpec::Tp { var: b }) => {
                    if a != b {
                        return false;
                    }
                }
                (IntFormulaSpec::Neg { sub: a }, IntFormulaSpec::Neg { sub: b })
                | (IntFormulaSpec::ExAdom { body: a }, IntFormulaSpec::ExAdom { body: b })
                | (IntFormulaSpec::ExZ { body: a }, IntFormulaSpec::ExZ { body: b }) => {
                    stack.push((a, b));
                }
                (
                    IntFormulaSpec::Prev {
                        interval: ai,
                        sub: asub,
                    },
                    IntFormulaSpec::Prev {
                        interval: bi,
                        sub: bsub,
                    },
                )
                | (
                    IntFormulaSpec::Once {
                        interval: ai,
                        sub: asub,
                    },
                    IntFormulaSpec::Once {
                        interval: bi,
                        sub: bsub,
                    },
                ) => {
                    if ai != bi {
                        return false;
                    }
                    stack.push((asub, bsub));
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
                }
                (
                    IntFormulaSpec::Since {
                        interval: ai,
                        lhs: al,
                        rhs: ar,
                    },
                    IntFormulaSpec::Since {
                        interval: bi,
                        lhs: bl,
                        rhs: br,
                    },
                ) => {
                    if ai != bi {
                        return false;
                    }
                    stack.push((ar, br));
                    stack.push((al, bl));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for IntFormulaSpec {}

fn preview_bounded_str(raw: &str, max_chars: usize) -> String {
    let mut chars = raw.chars();
    let prefix: String = chars.by_ref().take(max_chars).collect();
    if chars.next().is_some() {
        format!("{prefix}... ({} bytes total)", raw.len())
    } else {
        prefix
    }
}

fn parse_exact_int(raw: &str) -> Result<ExactInt, String> {
    let s = raw.trim();
    if let Ok(v) = s.parse::<i128>() {
        return Ok(ExactInt::from_i128(v));
    }
    let bi = BigInt::from_str(s).map_err(|e| {
        let preview = preview_bounded_str(raw, 64);
        format!("invalid integer `{preview}`: {e}")
    })?;
    Ok(ExactInt::from_bigint(bi))
}

fn parse_cmp_op(raw: &str) -> Result<CmpOp, String> {
    match raw.to_ascii_lowercase().as_str() {
        "eq" | "=" | "==" => Ok(CmpOp::Eq),
        "ne" | "!=" => Ok(CmpOp::Ne),
        "lt" | "<" => Ok(CmpOp::Lt),
        "le" | "<=" => Ok(CmpOp::Le),
        "gt" | ">" => Ok(CmpOp::Gt),
        "ge" | ">=" => Ok(CmpOp::Ge),
        _ => {
            let preview = preview_bounded_str(raw, 64);
            Err(format!("unknown comparison operator `{preview}`"))
        }
    }
}

impl IntPolySpec {
    pub fn to_int_poly(&self) -> Result<IntPoly, String> {
        let c = parse_exact_int(&self.constant)?;
        let mut acc = IntPoly::constant(c);
        let mut first_nonzero = !matches!(acc, IntPoly::Const(ref v) if v.eq_int(&ExactInt::zero()));
        if self.terms.is_empty() {
            return Ok(acc);
        }
        if !first_nonzero {
            acc = IntPoly::constant(ExactInt::zero());
        }
        for (idx, (var, coeff_str)) in self.terms.iter().enumerate() {
            let coeff = parse_exact_int(coeff_str)?;
            let term = if coeff.eq_int(&ExactInt::one()) {
                IntPoly::var(*var)
            } else {
                IntPoly::Mul(
                    Box::new(IntPoly::constant(coeff)),
                    Box::new(IntPoly::var(*var)),
                )
            };
            if idx == 0 && !first_nonzero {
                acc = term;
                first_nonzero = true;
            } else {
                acc = IntPoly::Add(Box::new(acc), Box::new(term));
            }
        }
        Ok(acc)
    }
}

impl IntIntervalSpec {
    pub fn to_interval(&self) -> Result<Interval, String> {
        let left = parse_rational_text(&self.lower)?;
        let right = match &self.upper {
            Some(u) => RightBound::Finite(parse_rational_text(u)?),
            None => RightBound::Infinite,
        };
        Ok(Interval {
            left,
            right,
            left_open: self.left_open,
            right_open: self.right_open,
        })
    }
}

impl IntFormulaSpec {
    pub fn to_int_formula(&self) -> Result<IntFormula, String> {
        enum Op<'a> {
            Enter(&'a IntFormulaSpec),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev(Interval),
            ExitOnce(Interval),
            ExitSince(Interval),
            ExitExAdom,
            ExitExZ,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<IntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntFormulaSpec::IntCmp { poly, cmp } => {
                        vals.push(IntFormula::Atom(IntArithAtom::Cmp {
                            op: parse_cmp_op(cmp)?,
                            lhs: poly.to_int_poly()?,
                            rhs: IntPoly::constant(ExactInt::zero()),
                        }));
                    }
                    IntFormulaSpec::Congr {
                        poly,
                        modulus,
                        remainder,
                    } => {
                        let m = modulus.trim().parse::<usize>().map_err(|e| {
                            let preview = preview_bounded_str(modulus, 64);
                            format!("invalid modulus `{preview}`: {e}")
                        })?;
                        let rem = parse_exact_int(remainder)?;
                        vals.push(IntFormula::Atom(IntArithAtom::Congr {
                            expr: poly.to_int_poly()?,
                            modulus: m,
                            rem,
                        }));
                    }
                    IntFormulaSpec::Rel { rel, vars } => vals.push(IntFormula::Rel {
                        rel: rel.to_string(),
                        args: vars.clone(),
                    }),
                    IntFormulaSpec::Tp { var } => vals.push(IntFormula::Tp(*var)),
                    IntFormulaSpec::Neg { sub } => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Conj { lhs, rhs } => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::Disj { lhs, rhs } => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::Prev { interval, sub } => {
                        ops.push(Op::ExitPrev(interval.to_interval()?));
                        ops.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Once { interval, sub } => {
                        ops.push(Op::ExitOnce(interval.to_interval()?));
                        ops.push(Op::Enter(sub));
                    }
                    IntFormulaSpec::Since { interval, lhs, rhs } => {
                        ops.push(Op::ExitSince(interval.to_interval()?));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    IntFormulaSpec::ExAdom { body } => {
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(body));
                    }
                    IntFormulaSpec::ExZ { body } => {
                        ops.push(Op::ExitExZ);
                        ops.push(Op::Enter(body));
                    }
                },
                Op::ExitNeg => {
                    let sub = vals.pop().ok_or_else(|| "internal error: ExitNeg".to_string())?;
                    vals.push(IntFormula::Neg(Box::new(sub)));
                }
                Op::ExitConj => {
                    let rhs = vals.pop().ok_or_else(|| "internal error: ExitConj rhs".to_string())?;
                    let lhs = vals.pop().ok_or_else(|| "internal error: ExitConj lhs".to_string())?;
                    vals.push(IntFormula::Conj(Box::new(lhs), Box::new(rhs)));
                }
                Op::ExitDisj => {
                    let rhs = vals.pop().ok_or_else(|| "internal error: ExitDisj rhs".to_string())?;
                    let lhs = vals.pop().ok_or_else(|| "internal error: ExitDisj lhs".to_string())?;
                    vals.push(IntFormula::Disj(Box::new(lhs), Box::new(rhs)));
                }
                Op::ExitPrev(iv) => {
                    let sub = vals.pop().ok_or_else(|| "internal error: ExitPrev".to_string())?;
                    vals.push(IntFormula::Prev(iv, Box::new(sub)));
                }
                Op::ExitOnce(iv) => {
                    let sub = vals.pop().ok_or_else(|| "internal error: ExitOnce".to_string())?;
                    vals.push(IntFormula::Once(iv, Box::new(sub)));
                }
                Op::ExitSince(iv) => {
                    let rhs = vals.pop().ok_or_else(|| "internal error: ExitSince rhs".to_string())?;
                    let lhs = vals.pop().ok_or_else(|| "internal error: ExitSince lhs".to_string())?;
                    vals.push(IntFormula::Since(iv, Box::new(lhs), Box::new(rhs)));
                }
                Op::ExitExAdom => {
                    let body = vals.pop().ok_or_else(|| "internal error: ExitExAdom".to_string())?;
                    vals.push(IntFormula::ExAdom(Box::new(body)));
                }
                Op::ExitExZ => {
                    let body = vals.pop().ok_or_else(|| "internal error: ExitExZ".to_string())?;
                    vals.push(IntFormula::ExZ(Box::new(body)));
                }
            }
        }
        vals.pop()
            .ok_or_else(|| "internal error: empty IntFormulaSpec conversion stack".to_string())
    }
}

/// Parses a JSONL LIA trace into `IntIndexedTrace` iteratively with duplicate-key rejection.
pub fn parse_int_trace_str(raw: &str) -> Result<IntIndexedTrace, String> {
    let mut ts = Vec::new();
    let mut snapshots = Vec::new();
    for (line_no, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val = IterJsonValue::parse_unique(
            trimmed,
            &format!("IntTraceEventLine line {}", line_no + 1),
        )?;
        let ts_raw = suite2_str(&val, "ts", "IntTraceEventLine")
            .map_err(|e| format!("invalid LIA trace line {}: {e}", line_no + 1))?;
        let t_rat = parse_rational_text(&ts_raw).or_else(|_| {
            BigInt::from_str(ts_raw.trim())
                .map(|bi| ExactRat::from_big_rational(BigRational::from_integer(bi)))
                .map_err(|e| {
                    let preview = preview_bounded_str(&ts_raw, 64);
                    format!("invalid ts `{preview}`: {e}")
                })
        })?;
        let mut snap = IntSnapshot::new();
        if let Some(rels_val) = val.get("relations") {
            let rel_entries = rels_val
                .as_unique_object("IntTraceEventLine.relations")
                .map_err(|e| format!("invalid LIA trace line {}: {e}", line_no + 1))?;
            for (rel_name, tuples_val) in rel_entries {
                let tuples_arr = tuples_val.as_array().ok_or_else(|| {
                    let rel_preview = preview_bounded_str(rel_name, 64);
                    format!(
                        "invalid LIA trace line {}: expected array for relation `{rel_preview}`",
                        line_no + 1
                    )
                })?;
                let mut tuples = Vec::with_capacity(tuples_arr.len());
                for tup_val in tuples_arr {
                    let cells = tup_val.as_array().ok_or_else(|| {
                        let rel_preview = preview_bounded_str(rel_name, 64);
                        format!(
                            "invalid LIA trace line {}: expected tuple array in `{rel_preview}`",
                            line_no + 1
                        )
                    })?;
                    let mut row = Vec::with_capacity(cells.len());
                    for cell in cells {
                        let s = cell.as_str().ok_or_else(|| {
                            let rel_preview = preview_bounded_str(rel_name, 64);
                            format!(
                                "invalid LIA trace line {}: expected string cell in `{rel_preview}`",
                                line_no + 1
                            )
                        })?;
                        row.push(parse_exact_int(s)?);
                    }
                    tuples.push(row);
                }
                snap.insert(rel_name.clone(), tuples);
            }
        }
        ts.push(t_rat);
        snapshots.push(snap);
    }
    IntIndexedTrace::try_new(ts, snapshots, 0)
        .ok_or_else(|| "invalid or empty IntIndexedTrace".to_string())
}

// ============================================================================
// Suite II Manifest & 3-Way Parity Gate
// ============================================================================

#[derive(Debug)]
pub struct Suite2Manifest {
    pub policies: Vec<Suite2PolicyEntry>,
}

#[derive(Debug)]
pub struct Suite2PolicyEntry {
    pub id: String,
    pub name: String,
    pub logic: Suite2Logic,
    pub policy_file: String,
    pub traces: Vec<Suite2TraceEntry>,
}

#[derive(Debug)]
pub struct Suite2TraceEntry {
    pub name: String,
    pub trace_file: String,
    pub expected_verdicts: Option<Vec<bool>>,
}

fn resolve_suite2_path(manifest_path: &Path, rel: &str) -> PathBuf {
    let p = Path::new(rel);
    if p.is_absolute() && p.exists() {
        return p.to_path_buf();
    }
    let abs_manifest = fs::canonicalize(manifest_path).unwrap_or_else(|_| manifest_path.to_path_buf());
    for anc in abs_manifest.ancestors() {
        let cand = anc.join(rel);
        if cand.exists() {
            return cand;
        }
    }
    PathBuf::from(rel)
}

fn has_nested_or_negated_ex_r(f: &CoreFormula) -> bool {
    fn has_ex_r(root: &CoreFormula) -> bool {
        let mut stack = vec![root];
        while let Some(f) = stack.pop() {
            match f {
                CoreFormula::ExR(_) => return true,
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
                CoreFormula::Neg(p)
                | CoreFormula::Prev(_, p)
                | CoreFormula::Once(_, p)
                | CoreFormula::Next(_, p)
                | CoreFormula::Eventually(_, p)
                | CoreFormula::ExAdom(p) => stack.push(p),
                CoreFormula::Conj(p, q)
                | CoreFormula::Disj(p, q)
                | CoreFormula::Since(_, p, q)
                | CoreFormula::Until(_, p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        false
    }
    fn has_neg_or_temp(root: &CoreFormula) -> bool {
        let mut stack = vec![root];
        while let Some(f) = stack.pop() {
            match f {
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
                CoreFormula::Neg(_)
                | CoreFormula::Prev(_, _)
                | CoreFormula::Once(_, _)
                | CoreFormula::Since(_, _, _)
                | CoreFormula::Next(_, _)
                | CoreFormula::Eventually(_, _)
                | CoreFormula::Until(_, _, _) => return true,
                CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => stack.push(p),
            }
        }
        false
    }
    match f {
        CoreFormula::ExR(inner) => has_ex_r(inner) || has_neg_or_temp(inner),
        other => has_ex_r(other),
    }
}

fn suite2_req<'a>(obj: &'a IterJsonValue, key: &str, ctx: &str) -> Result<&'a IterJsonValue, String> {
    obj.get(key)
        .ok_or_else(|| format!("missing field `{key}` in {ctx}"))
}

fn suite2_str(obj: &IterJsonValue, key: &str, ctx: &str) -> Result<String, String> {
    suite2_req(obj, key, ctx)?
        .as_str()
        .map(str::to_string)
        .ok_or_else(|| format!("expected string `{key}` in {ctx}"))
}

fn suite2_bool(obj: &IterJsonValue, key: &str, ctx: &str) -> Result<bool, String> {
    suite2_req(obj, key, ctx)?
        .as_bool()
        .ok_or_else(|| format!("expected bool `{key}` in {ctx}"))
}

fn suite2_usize(v: &IterJsonValue, ctx: &str) -> Result<usize, String> {
    v.as_u64()
        .and_then(|u| usize::try_from(u).ok())
        .ok_or_else(|| format!("expected unsigned integer in {ctx}"))
}

#[cold]
#[inline(never)]
fn serde_container_depth_err<E: serde::de::Error>(max_depth: usize) -> E {
    E::custom(format!(
        "JSON nesting depth exceeds safe serde limit ({max_depth}); use parse_*_iter"
    ))
}

#[cold]
#[inline(never)]
fn serde_duplicate_key_err<E: serde::de::Error>(key: &str) -> E {
    E::custom(format!(
        "duplicate JSON key `{}`",
        preview_bounded_str(key, 64)
    ))
}

#[derive(Clone, Copy)]
struct BoundedIterJsonSeed {
    depth: usize,
    max_depth: usize,
}

impl<'de> DeserializeSeed<'de> for BoundedIterJsonSeed {
    type Value = IterJsonValue;

    fn deserialize<D: serde::Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for BoundedIterJsonSeed {
    type Value = IterJsonValue;

    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("a bounded-depth JSON value")
    }

    fn visit_bool<E: serde::de::Error>(self, v: bool) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Bool(v))
    }

    fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Number(v.to_string()))
    }

    fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Number(v.to_string()))
    }

    fn visit_i128<E: serde::de::Error>(self, v: i128) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Number(v.to_string()))
    }

    fn visit_u128<E: serde::de::Error>(self, v: u128) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Number(v.to_string()))
    }

    fn visit_f64<E: serde::de::Error>(self, v: f64) -> Result<Self::Value, E> {
        if !v.is_finite() {
            return Err(E::custom("non-finite float in JSON input"));
        }
        let s = v.to_string();
        let norm = if s.contains('.') || s.contains('e') || s.contains('E') {
            s
        } else {
            format!("{s}.0")
        };
        Ok(IterJsonValue::Number(norm))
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

    fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
        Ok(IterJsonValue::Null)
    }

    fn visit_some<D: serde::Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        if self.depth >= self.max_depth {
            return Err(serde_container_depth_err(self.max_depth));
        }
        deserializer.deserialize_any(BoundedIterJsonSeed {
            depth: self.depth + 1,
            max_depth: self.max_depth,
        })
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
        if self.depth >= self.max_depth {
            return Err(serde_container_depth_err(self.max_depth));
        }
        let child_seed = BoundedIterJsonSeed {
            depth: self.depth + 1,
            max_depth: self.max_depth,
        };
        let mut items = Vec::with_capacity(seq.size_hint().unwrap_or(0).min(1024));
        while let Some(elem) = seq.next_element_seed(child_seed)? {
            items.push(elem);
        }
        Ok(IterJsonValue::Array(items))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        if self.depth >= self.max_depth {
            return Err(serde_container_depth_err(self.max_depth));
        }
        let child_seed = BoundedIterJsonSeed {
            depth: self.depth + 1,
            max_depth: self.max_depth,
        };
        let mut seen = BTreeSet::new();
        let mut entries = Vec::with_capacity(map.size_hint().unwrap_or(0).min(1024));
        while let Some(key) = map.next_key::<String>()? {
            if !seen.insert(key.clone()) {
                return Err(serde_duplicate_key_err(&key));
            }
            let val = map.next_value_seed(child_seed)?;
            entries.push((key, val));
        }
        Ok(IterJsonValue::Object(entries))
    }
}

impl<'de> serde::Deserialize<'de> for IntPolySpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let val = BoundedIterJsonSeed {
            depth: 0,
            max_depth: MAX_SERDE_CONTAINER_DEPTH,
        }
        .deserialize(deserializer)?;
        decode_int_poly_spec_trusted(&val).map_err(serde::de::Error::custom)
    }
}

impl<'de> serde::Deserialize<'de> for IntIntervalSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let val = BoundedIterJsonSeed {
            depth: 0,
            max_depth: MAX_SERDE_CONTAINER_DEPTH,
        }
        .deserialize(deserializer)?;
        decode_int_interval_spec_trusted(&val).map_err(serde::de::Error::custom)
    }
}

impl<'de> serde::Deserialize<'de> for IntFormulaSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let val = BoundedIterJsonSeed {
            depth: 0,
            max_depth: MAX_SERDE_CONTAINER_DEPTH,
        }
        .deserialize(deserializer)?;
        let spec = decode_int_formula_spec_value_trusted(&val).map_err(serde::de::Error::custom)?;
        if spec.depth_exceeds_limit(MAX_SAFE_SERDE_DEPTH) {
            return Err(serde::de::Error::custom(SERDE_DE_DEPTH_ERR));
        }
        Ok(spec)
    }
}

impl<'de> serde::Deserialize<'de> for LiaPolicyFileSpec {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let val = BoundedIterJsonSeed {
            depth: 0,
            max_depth: MAX_SERDE_CONTAINER_DEPTH,
        }
        .deserialize(deserializer)?;
        let spec = decode_lia_policy_file_value_trusted(&val).map_err(serde::de::Error::custom)?;
        if spec.formula.depth_exceeds_limit(MAX_SAFE_SERDE_DEPTH) {
            return Err(serde::de::Error::custom(SERDE_DE_DEPTH_ERR));
        }
        Ok(spec)
    }
}

/// Decodes an `IntPolySpec` from an `IterJsonValue` after verifying unique keys across the full subtree.
pub fn decode_int_poly_spec(v: &IterJsonValue) -> Result<IntPolySpec, String> {
    v.validate_all_unique_keys("IntPolySpec")?;
    decode_int_poly_spec_trusted(v)
}

fn decode_int_poly_spec_trusted(v: &IterJsonValue) -> Result<IntPolySpec, String> {
    if v.as_object().is_none() {
        return Err("expected JSON object in IntPolySpec".to_string());
    }
    let constant = suite2_str(v, "constant", "IntPolySpec")?;
    let terms = match v.get("terms") {
        None => Vec::new(),
        Some(t_val) => {
            let arr = t_val
                .as_array()
                .ok_or_else(|| "expected array `terms` in IntPolySpec".to_string())?;
            let mut out = Vec::with_capacity(arr.len());
            for pair in arr {
                let items = pair
                    .as_array()
                    .ok_or_else(|| "expected 2-tuple array in IntPolySpec.terms".to_string())?;
                if items.len() != 2 {
                    return Err("expected [var, coeff] pair in IntPolySpec.terms".to_string());
                }
                let var = suite2_usize(&items[0], "IntPolySpec.terms[0]")?;
                let coeff = items[1]
                    .as_str()
                    .ok_or_else(|| "expected string coeff in IntPolySpec.terms[1]".to_string())?
                    .to_string();
                out.push((var, coeff));
            }
            out
        }
    };
    Ok(IntPolySpec { constant, terms })
}

/// Decodes an `IntIntervalSpec` from an `IterJsonValue` after verifying unique keys across the full subtree.
pub fn decode_int_interval_spec(v: &IterJsonValue) -> Result<IntIntervalSpec, String> {
    v.validate_all_unique_keys("IntIntervalSpec")?;
    decode_int_interval_spec_trusted(v)
}

fn decode_int_interval_spec_trusted(v: &IterJsonValue) -> Result<IntIntervalSpec, String> {
    if v.as_object().is_none() {
        return Err("expected JSON object in IntIntervalSpec".to_string());
    }
    let lower = suite2_str(v, "lower", "IntIntervalSpec")?;
    let left_open = suite2_bool(v, "left_open", "IntIntervalSpec")?;
    let upper = match v.get("upper") {
        None => None,
        Some(u) if u.is_null() => None,
        Some(u) => Some(
            u.as_str()
                .ok_or_else(|| "expected string `upper` in IntIntervalSpec".to_string())?
                .to_string(),
        ),
    };
    let right_open = suite2_bool(v, "right_open", "IntIntervalSpec")?;
    Ok(IntIntervalSpec {
        lower,
        left_open,
        upper,
        right_open,
    })
}

/// Decodes an `IntFormulaSpec` from an already-parsed `IterJsonValue` using an explicit heap stack,
/// checking unique object keys across the entire subtree.
pub fn decode_int_formula_spec_value(root: &IterJsonValue) -> Result<IntFormulaSpec, String> {
    root.validate_all_unique_keys("IntFormulaSpec")?;
    decode_int_formula_spec_value_trusted(root)
}

fn decode_int_formula_spec_value_trusted(root: &IterJsonValue) -> Result<IntFormulaSpec, String> {
    enum Op<'a> {
        Enter(&'a IterJsonValue),
        ExitNeg,
        ExitConj,
        ExitDisj,
        ExitPrev(IntIntervalSpec),
        ExitOnce(IntIntervalSpec),
        ExitSince(IntIntervalSpec),
        ExitExAdom,
        ExitExZ,
    }
    let mut ops = vec![Op::Enter(root)];
    let mut vals: Vec<IntFormulaSpec> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => {
                if node.as_object().is_none() {
                    return Err("expected JSON object in IntFormulaSpec".to_string());
                }
                let tag = suite2_str(node, "op", "IntFormulaSpec")?;
                match tag.as_str() {
                    "IntCmp" => {
                        let poly = decode_int_poly_spec_trusted(suite2_req(
                            node,
                            "poly",
                            "IntFormulaSpec::IntCmp",
                        )?)?;
                        let cmp = suite2_str(node, "cmp", "IntFormulaSpec::IntCmp")?;
                        vals.push(IntFormulaSpec::IntCmp { poly, cmp });
                    }
                    "Congr" => {
                        let poly = decode_int_poly_spec_trusted(suite2_req(
                            node,
                            "poly",
                            "IntFormulaSpec::Congr",
                        )?)?;
                        let modulus = suite2_str(node, "modulus", "IntFormulaSpec::Congr")?;
                        let remainder = suite2_str(node, "remainder", "IntFormulaSpec::Congr")?;
                        vals.push(IntFormulaSpec::Congr {
                            poly,
                            modulus,
                            remainder,
                        });
                    }
                    "Rel" => {
                        let rel = suite2_usize(suite2_req(node, "rel", "IntFormulaSpec::Rel")?, "IntFormulaSpec::Rel.rel")?;
                        let vars_arr = suite2_req(node, "vars", "IntFormulaSpec::Rel")?
                            .as_array()
                            .ok_or_else(|| "expected array `vars` in IntFormulaSpec::Rel".to_string())?;
                        let mut vars = Vec::with_capacity(vars_arr.len());
                        for item in vars_arr {
                            vars.push(suite2_usize(item, "IntFormulaSpec::Rel.vars")?);
                        }
                        vals.push(IntFormulaSpec::Rel { rel, vars });
                    }
                    "Tp" => {
                        let var = suite2_usize(suite2_req(node, "var", "IntFormulaSpec::Tp")?, "IntFormulaSpec::Tp.var")?;
                        vals.push(IntFormulaSpec::Tp { var });
                    }
                    "Neg" => {
                        let sub = suite2_req(node, "sub", "IntFormulaSpec::Neg")?;
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(sub));
                    }
                    "Conj" => {
                        let lhs = suite2_req(node, "lhs", "IntFormulaSpec::Conj")?;
                        let rhs = suite2_req(node, "rhs", "IntFormulaSpec::Conj")?;
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    "Disj" => {
                        let lhs = suite2_req(node, "lhs", "IntFormulaSpec::Disj")?;
                        let rhs = suite2_req(node, "rhs", "IntFormulaSpec::Disj")?;
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    "Prev" => {
                        let interval = decode_int_interval_spec_trusted(suite2_req(
                            node,
                            "interval",
                            "IntFormulaSpec::Prev",
                        )?)?;
                        let sub = suite2_req(node, "sub", "IntFormulaSpec::Prev")?;
                        ops.push(Op::ExitPrev(interval));
                        ops.push(Op::Enter(sub));
                    }
                    "Once" => {
                        let interval = decode_int_interval_spec_trusted(suite2_req(
                            node,
                            "interval",
                            "IntFormulaSpec::Once",
                        )?)?;
                        let sub = suite2_req(node, "sub", "IntFormulaSpec::Once")?;
                        ops.push(Op::ExitOnce(interval));
                        ops.push(Op::Enter(sub));
                    }
                    "Since" => {
                        let interval = decode_int_interval_spec_trusted(suite2_req(
                            node,
                            "interval",
                            "IntFormulaSpec::Since",
                        )?)?;
                        let lhs = suite2_req(node, "lhs", "IntFormulaSpec::Since")?;
                        let rhs = suite2_req(node, "rhs", "IntFormulaSpec::Since")?;
                        ops.push(Op::ExitSince(interval));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    "ExAdom" => {
                        let body = suite2_req(node, "body", "IntFormulaSpec::ExAdom")?;
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(body));
                    }
                    "ExZ" => {
                        let body = suite2_req(node, "body", "IntFormulaSpec::ExZ")?;
                        ops.push(Op::ExitExZ);
                        ops.push(Op::Enter(body));
                    }
                    other => {
                        let preview = preview_bounded_str(other, 64);
                        return Err(format!("unknown IntFormulaSpec op `{preview}`"));
                    }
                }
            }
            Op::ExitNeg => {
                let sub = Box::new(vals.pop().ok_or("internal error: ExitNeg")?);
                vals.push(IntFormulaSpec::Neg { sub });
            }
            Op::ExitConj => {
                let rhs = Box::new(vals.pop().ok_or("internal error: ExitConj rhs")?);
                let lhs = Box::new(vals.pop().ok_or("internal error: ExitConj lhs")?);
                vals.push(IntFormulaSpec::Conj { lhs, rhs });
            }
            Op::ExitDisj => {
                let rhs = Box::new(vals.pop().ok_or("internal error: ExitDisj rhs")?);
                let lhs = Box::new(vals.pop().ok_or("internal error: ExitDisj lhs")?);
                vals.push(IntFormulaSpec::Disj { lhs, rhs });
            }
            Op::ExitPrev(interval) => {
                let sub = Box::new(vals.pop().ok_or("internal error: ExitPrev")?);
                vals.push(IntFormulaSpec::Prev { interval, sub });
            }
            Op::ExitOnce(interval) => {
                let sub = Box::new(vals.pop().ok_or("internal error: ExitOnce")?);
                vals.push(IntFormulaSpec::Once { interval, sub });
            }
            Op::ExitSince(interval) => {
                let rhs = Box::new(vals.pop().ok_or("internal error: ExitSince rhs")?);
                let lhs = Box::new(vals.pop().ok_or("internal error: ExitSince lhs")?);
                vals.push(IntFormulaSpec::Since { interval, lhs, rhs });
            }
            Op::ExitExAdom => {
                let body = Box::new(vals.pop().ok_or("internal error: ExitExAdom")?);
                vals.push(IntFormulaSpec::ExAdom { body });
            }
            Op::ExitExZ => {
                let body = Box::new(vals.pop().ok_or("internal error: ExitExZ")?);
                vals.push(IntFormulaSpec::ExZ { body });
            }
        }
    }
    vals.pop()
        .ok_or_else(|| "internal error: empty decode_int_formula_spec_value stack".to_string())
}

/// Decodes a `LiaPolicyFileSpec` from an already-parsed `IterJsonValue` iteratively,
/// rejecting duplicate keys across the entire subtree.
pub fn decode_lia_policy_file_value(val: &IterJsonValue) -> Result<LiaPolicyFileSpec, String> {
    val.validate_all_unique_keys("LiaPolicyFileSpec")?;
    decode_lia_policy_file_value_trusted(val)
}

fn decode_lia_policy_file_value_trusted(val: &IterJsonValue) -> Result<LiaPolicyFileSpec, String> {
    if val.as_object().is_none() {
        return Err("expected JSON object in LiaPolicyFileSpec".to_string());
    }
    let logic = suite2_str(val, "logic", "LiaPolicyFileSpec")?;
    if Suite2Logic::parse(&logic)? != Suite2Logic::Lia {
        let preview = preview_bounded_str(&logic, 64);
        return Err(format!(
            "expected LIA logic in LiaPolicyFileSpec, got `{preview}`"
        ));
    }
    let formula = decode_int_formula_spec_value_trusted(suite2_req(
        val,
        "formula",
        "LiaPolicyFileSpec",
    )?)?;
    Ok(LiaPolicyFileSpec { logic, formula })
}

/// Parses an `IntFormulaSpec` JSON document iteratively with no recursion depth limit.
pub fn parse_int_formula_spec_iter(raw: &str) -> Result<IntFormulaSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "IntFormulaSpec")?;
    decode_int_formula_spec_value_trusted(&val)
}

/// Parses a `LiaPolicyFileSpec` JSON document iteratively with no recursion depth limit.
pub fn parse_lia_policy_file_iter(raw: &str) -> Result<LiaPolicyFileSpec, String> {
    let val = IterJsonValue::parse_unique(raw, "LiaPolicyFileSpec")?;
    decode_lia_policy_file_value_trusted(&val)
}

fn parse_suite2_manifest_iter(raw: &str) -> Result<Suite2Manifest, String> {
    let val = IterJsonValue::parse_unique(raw, "Suite2Manifest")?;
    let policies_arr = suite2_req(&val, "policies", "Suite2Manifest")?
        .as_array()
        .ok_or_else(|| "expected array `policies` in Suite2Manifest".to_string())?;
    let mut policies = Vec::with_capacity(policies_arr.len());
    for p in policies_arr {
        let id = suite2_str(p, "id", "Suite2PolicyEntry")?;
        let name = suite2_str(p, "name", "Suite2PolicyEntry")?;
        let logic_raw = suite2_str(p, "logic", "Suite2PolicyEntry")?;
        let logic = Suite2Logic::parse(&logic_raw)?;
        let policy_file = suite2_str(p, "policy_file", "Suite2PolicyEntry")?;
        let traces_arr = suite2_req(p, "traces", "Suite2PolicyEntry")?
            .as_array()
            .ok_or_else(|| "expected array `traces` in Suite2PolicyEntry".to_string())?;
        let mut traces = Vec::with_capacity(traces_arr.len());
        for t in traces_arr {
            let _ = t.as_unique_object("Suite2TraceEntry")?;
            let t_name = suite2_str(t, "name", "Suite2TraceEntry")?;
            let trace_file = suite2_str(t, "trace_file", "Suite2TraceEntry")?;
            let expected_verdicts = match t.get("expected_verdicts") {
                None => None,
                Some(ev) if ev.is_null() => None,
                Some(ev) => {
                    let arr = ev
                        .as_array()
                        .ok_or_else(|| "expected array `expected_verdicts`".to_string())?;
                    let mut out = Vec::with_capacity(arr.len());
                    for item in arr {
                        out.push(
                            item.as_bool()
                                .ok_or_else(|| "expected bool in expected_verdicts".to_string())?,
                        );
                    }
                    Some(out)
                }
            };
            traces.push(Suite2TraceEntry {
                name: t_name,
                trace_file,
                expected_verdicts,
            });
        }
        policies.push(Suite2PolicyEntry {
            id,
            name,
            logic,
            policy_file,
            traces,
        });
    }
    Ok(Suite2Manifest { policies })
}

fn smt_env_lookup(env: &[String], idx: usize, rev: bool) -> Result<&str, String> {
    let opt = if rev {
        idx.checked_add(1)
            .and_then(|k| env.len().checked_sub(k))
            .and_then(|pos| env.get(pos))
    } else {
        env.get(idx)
    };
    opt.map(String::as_str)
        .ok_or_else(|| format!("SMT variable index {idx} out of bounds for env len {}", env.len()))
}

fn mint_fresh_int_binder(
    prefix: &str,
    seq: &mut u128,
    base_avoid: &HashSet<String>,
    local_avoid: &mut HashSet<String>,
) -> String {
    loop {
        let id = *seq;
        *seq += 1;
        let cand = format!("{prefix}{id}");
        if !base_avoid.contains(&cand) && local_avoid.insert(cand.clone()) {
            return cand;
        }
    }
}

fn strip_even_negs_int(mut cur: &IntFormula) -> &IntFormula {
    while let IntFormula::Neg(inner) = cur {
        if let IntFormula::Neg(inner2) = inner.as_ref() {
            cur = inner2;
        } else {
            break;
        }
    }
    cur
}

fn int_poly_smt_write(
    p: &IntPoly,
    env: &[String],
    rev: bool,
    out: &mut String,
) -> Result<(), String> {
    enum Op<'a> {
        Enter(&'a IntPoly),
        Text(&'static str),
    }
    let mut ops = vec![Op::Enter(p)];
    while let Some(op) = ops.pop() {
        match op {
            Op::Text(s) => out.push_str(s),
            Op::Enter(node) => match node {
                IntPoly::Const(c) => out.push_str(&c.to_smtlib_int()),
                IntPoly::Var(v) => push_smt_term_fragment(out, smt_env_lookup(env, *v, rev)?),
                IntPoly::Add(_, _) => {
                    let mut pending = vec![node];
                    let mut terms = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let IntPoly::Add(a, b) = cur {
                            pending.push(b);
                            pending.push(a);
                        } else {
                            terms.push(cur);
                        }
                    }
                    out.push_str("(+ ");
                    ops.push(Op::Text(")"));
                    for (idx, t) in terms.into_iter().enumerate().rev() {
                        ops.push(Op::Enter(t));
                        if idx > 0 {
                            ops.push(Op::Text(" "));
                        }
                    }
                }
                IntPoly::Mul(_, _) => {
                    let mut pending = vec![node];
                    let mut factors = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let IntPoly::Mul(a, b) = cur {
                            pending.push(b);
                            pending.push(a);
                        } else {
                            factors.push(cur);
                        }
                    }
                    out.push_str("(* ");
                    ops.push(Op::Text(")"));
                    for (idx, fac) in factors.into_iter().enumerate().rev() {
                        ops.push(Op::Enter(fac));
                        if idx > 0 {
                            ops.push(Op::Text(" "));
                        }
                    }
                }
                IntPoly::Sub(_, _) => {
                    let mut sub_rhs = Vec::new();
                    let mut head = node;
                    while let IntPoly::Sub(l, r) = head {
                        sub_rhs.push(r);
                        head = l;
                    }
                    sub_rhs.reverse();
                    if sub_rhs.len() == 1 {
                        out.push_str("(- ");
                        ops.push(Op::Text(")"));
                        ops.push(Op::Enter(sub_rhs[0]));
                        ops.push(Op::Text(" "));
                        ops.push(Op::Enter(head));
                    } else {
                        out.push_str("(+ ");
                        ops.push(Op::Text(")"));
                        for r in sub_rhs.into_iter().rev() {
                            ops.push(Op::Text(")"));
                            ops.push(Op::Enter(r));
                            ops.push(Op::Text(" (- "));
                        }
                        ops.push(Op::Enter(head));
                    }
                }
            },
        }
    }
    Ok(())
}

fn validate_int_translation_inputs(f: &IntFormula, env_len: usize) -> Result<(), String> {
    if !f.all_intervals_well_formed() {
        return Err("non-well-formed metric interval in IntFormula".to_string());
    }
    if !f.all_moduli_valid() {
        return Err("zero modulus in IntFormula".to_string());
    }
    if f.min_env_len() > env_len {
        return Err(format!(
            "IntFormula requires env len >= {}, got {env_len}",
            f.min_env_len()
        ));
    }
    Ok(())
}

fn int_formula_smt_prevalidated(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[String],
    depth: &mut usize,
    base_avoid: &HashSet<String>,
) -> Result<String, String> {
    enum EmitOp<'a> {
        Enter { node: &'a IntFormula, idx: usize },
        Text(&'static str),
        PushEnv(String),
        PopEnv(usize),
    }

    let mut env_stack: Vec<String> = env.iter().rev().cloned().collect();
    let mut seq: u128 = *depth as u128;
    let mut local_avoid: HashSet<String> = HashSet::new();
    let mut ops = vec![EmitOp::Enter { node: f, idx: i }];
    let mut out = String::new();

    while let Some(op) = ops.pop() {
        match op {
            EmitOp::Text(s) => out.push_str(s),
            EmitOp::PushEnv(s) => env_stack.push(s),
            EmitOp::PopEnv(n) => {
                let new_len = env_stack.len().saturating_sub(n);
                env_stack.truncate(new_len);
            }
            EmitOp::Enter { mut node, idx } => {
                let mut neg_parity = false;
                while let IntFormula::Neg(p) = node {
                    neg_parity = !neg_parity;
                    node = p;
                }
                if neg_parity {
                    out.push_str("(not ");
                    ops.push(EmitOp::Text(")"));
                }
                match node {
                    IntFormula::Neg(_) => unreachable!("stripped above"),
                    IntFormula::Atom(IntArithAtom::Cmp { op, lhs, rhs }) => {
                        let (prefix, suffix) = match op {
                            CmpOp::Eq => ("(= ", ")"),
                            CmpOp::Ne => ("(not (= ", "))"),
                            CmpOp::Lt => ("(< ", ")"),
                            CmpOp::Le => ("(<= ", ")"),
                            CmpOp::Gt => ("(> ", ")"),
                            CmpOp::Ge => ("(>= ", ")"),
                        };
                        out.push_str(prefix);
                        int_poly_smt_write(lhs, &env_stack, true, &mut out)?;
                        out.push(' ');
                        int_poly_smt_write(rhs, &env_stack, true, &mut out)?;
                        out.push_str(suffix);
                    }
                    IntFormula::Atom(IntArithAtom::Congr {
                        expr,
                        modulus,
                        rem,
                    }) => {
                        if *modulus == 0 {
                            return Err("zero modulus in int_formula_smt".to_string());
                        }
                        out.push_str("(= (mod (- ");
                        int_poly_smt_write(expr, &env_stack, true, &mut out)?;
                        let _ = write!(out, " {}) {modulus}) 0)", rem.to_smtlib_int());
                    }
                    IntFormula::Rel { rel, args } => {
                        let mut arg_names = Vec::with_capacity(args.len());
                        for &v in args {
                            arg_names.push(smt_env_lookup(&env_stack, v, true)?.to_string());
                        }
                        let tuples = trace.snapshots()[idx].tuples_for(rel);
                        let matching: Vec<&[ExactInt]> = tuples
                            .iter()
                            .filter(|t| t.len() == arg_names.len())
                            .map(Vec::as_slice)
                            .collect();
                        if matching.is_empty() {
                            out.push_str("false");
                        } else {
                            if matching.len() > 1 {
                                out.push_str("(or ");
                            }
                            for (t_idx, t) in matching.iter().enumerate() {
                                if t_idx > 0 {
                                    out.push(' ');
                                }
                                if arg_names.is_empty() {
                                    out.push_str("true");
                                } else if arg_names.len() == 1 {
                                    out.push_str("(= ");
                                    push_smt_term_fragment(&mut out, &arg_names[0]);
                                    let _ = write!(out, " {})", t[0].to_smtlib_int());
                                } else {
                                    out.push_str("(and");
                                    for (vname, val) in arg_names.iter().zip(t.iter()) {
                                        out.push_str(" (= ");
                                        push_smt_term_fragment(&mut out, vname);
                                        let _ = write!(out, " {})", val.to_smtlib_int());
                                    }
                                    out.push(')');
                                }
                            }
                            if matching.len() > 1 {
                                out.push(')');
                            }
                        }
                    }
                    IntFormula::Tp(v) => {
                        let var_name = smt_env_lookup(&env_stack, *v, true)?;
                        let global_i = (trace.base_idx() as u128)
                            .checked_add(idx as u128)
                            .ok_or_else(|| "trace index overflow in IntFormula::Tp".to_string())?;
                        out.push_str("(= ");
                        push_smt_term_fragment(&mut out, var_name);
                        let _ = write!(out, " {global_i})");
                    }
                    IntFormula::Conj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_int(cur);
                            if let IntFormula::Conj(p, q) = stripped {
                                pending.push(q);
                                pending.push(p);
                            } else {
                                leaves.push(stripped);
                            }
                        }
                        if leaves.len() == 1 {
                            ops.push(EmitOp::Enter { node: leaves[0], idx });
                        } else {
                            out.push_str("(and ");
                            ops.push(EmitOp::Text(")"));
                            for (pos, leaf) in leaves.into_iter().enumerate().rev() {
                                ops.push(EmitOp::Enter { node: leaf, idx });
                                if pos > 0 {
                                    ops.push(EmitOp::Text(" "));
                                }
                            }
                        }
                    }
                    IntFormula::Disj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_int(cur);
                            if let IntFormula::Disj(p, q) = stripped {
                                pending.push(q);
                                pending.push(p);
                            } else {
                                leaves.push(stripped);
                            }
                        }
                        if leaves.len() == 1 {
                            ops.push(EmitOp::Enter { node: leaves[0], idx });
                        } else {
                            out.push_str("(or ");
                            ops.push(EmitOp::Text(")"));
                            for (pos, leaf) in leaves.into_iter().enumerate().rev() {
                                ops.push(EmitOp::Enter { node: leaf, idx });
                                if pos > 0 {
                                    ops.push(EmitOp::Text(" "));
                                }
                            }
                        }
                    }
                    IntFormula::Prev(iv, p) => {
                        if idx > 0 && iv.contains(&trace.ts()[idx].sub(&trace.ts()[idx - 1])) {
                            ops.push(EmitOp::Enter {
                                node: p,
                                idx: idx - 1,
                            });
                        } else {
                            out.push_str("false");
                        }
                    }
                    IntFormula::Next(iv, p) => {
                        if idx + 1 < trace.ts().len()
                            && iv.contains(&trace.ts()[idx + 1].sub(&trace.ts()[idx]))
                        {
                            ops.push(EmitOp::Enter {
                                node: p,
                                idx: idx + 1,
                            });
                        } else {
                            out.push_str("false");
                        }
                    }
                    IntFormula::Once(iv, p) => {
                        let range = past_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            out.push_str("false");
                        } else if range.len() == 1 {
                            ops.push(EmitOp::Enter {
                                node: p,
                                idx: range.start,
                            });
                        } else {
                            out.push_str("(or ");
                            ops.push(EmitOp::Text(")"));
                            for (pos, j) in range.enumerate().rev() {
                                ops.push(EmitOp::Enter { node: p, idx: j });
                                if pos > 0 {
                                    ops.push(EmitOp::Text(" "));
                                }
                            }
                        }
                    }
                    IntFormula::Eventually(iv, p) => {
                        let range = future_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            out.push_str("false");
                        } else if range.len() == 1 {
                            ops.push(EmitOp::Enter {
                                node: p,
                                idx: range.start,
                            });
                        } else {
                            out.push_str("(or ");
                            ops.push(EmitOp::Text(")"));
                            for (pos, j) in range.enumerate().rev() {
                                ops.push(EmitOp::Enter { node: p, idx: j });
                                if pos > 0 {
                                    ops.push(EmitOp::Text(" "));
                                }
                            }
                        }
                    }
                    IntFormula::Since(iv, p, q) => {
                        let range = past_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            out.push_str("false");
                        } else {
                            if range.len() > 1 {
                                out.push_str("(or ");
                                ops.push(EmitOp::Text(")"));
                            }
                            for (pos, j) in range.enumerate().rev() {
                                let p_count = idx - j;
                                if p_count == 0 {
                                    ops.push(EmitOp::Enter { node: q, idx: j });
                                } else {
                                    ops.push(EmitOp::Text(")"));
                                    for k in ((j + 1)..=idx).rev() {
                                        ops.push(EmitOp::Enter { node: p, idx: k });
                                        ops.push(EmitOp::Text(" "));
                                    }
                                    ops.push(EmitOp::Enter { node: q, idx: j });
                                    ops.push(EmitOp::Text("(and "));
                                }
                                if pos > 0 {
                                    ops.push(EmitOp::Text(" "));
                                }
                            }
                        }
                    }
                    IntFormula::Until(iv, p, q) => {
                        let range = future_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            out.push_str("false");
                        } else {
                            if range.len() > 1 {
                                out.push_str("(or ");
                                ops.push(EmitOp::Text(")"));
                            }
                            for (pos, j) in range.enumerate().rev() {
                                let p_count = j - idx;
                                if p_count == 0 {
                                    ops.push(EmitOp::Enter { node: q, idx: j });
                                } else {
                                    ops.push(EmitOp::Text(")"));
                                    for k in (idx..j).rev() {
                                        ops.push(EmitOp::Enter { node: p, idx: k });
                                        ops.push(EmitOp::Text(" "));
                                    }
                                    ops.push(EmitOp::Enter { node: q, idx: j });
                                    ops.push(EmitOp::Text("(and "));
                                }
                                if pos > 0 {
                                    ops.push(EmitOp::Text(" "));
                                }
                            }
                        }
                    }
                    IntFormula::ExAdom(p) => {
                        let adom_vals = trace.active_domain_values();
                        if adom_vals.is_empty() {
                            out.push_str("false");
                        } else {
                            if adom_vals.len() > 1 {
                                out.push_str("(or ");
                                ops.push(EmitOp::Text(")"));
                            }
                            for (pos, v) in adom_vals.iter().enumerate().rev() {
                                ops.push(EmitOp::PopEnv(1));
                                ops.push(EmitOp::Enter { node: p, idx });
                                ops.push(EmitOp::PushEnv(v.to_smtlib_int()));
                                if pos > 0 {
                                    ops.push(EmitOp::Text(" "));
                                }
                            }
                        }
                    }
                    IntFormula::ExZ(_) => {
                        let mut binders = Vec::new();
                        let mut body = node;
                        while let IntFormula::ExZ(inner) = body {
                            let var =
                                mint_fresh_int_binder("iz_", &mut seq, base_avoid, &mut local_avoid);
                            binders.push(var);
                            body = inner;
                        }
                        out.push_str("(exists (");
                        for (b_idx, v) in binders.iter().enumerate() {
                            if b_idx > 0 {
                                out.push(' ');
                            }
                            let _ = write!(out, "({v} Int)");
                        }
                        out.push_str(") ");
                        let count = binders.len();
                        env_stack.extend(binders);
                        ops.push(EmitOp::PopEnv(count));
                        ops.push(EmitOp::Text(")"));
                        ops.push(EmitOp::Enter { node: body, idx });
                    }
                }
            }
        }
    }

    *depth = seq.min(usize::MAX as u128) as usize;
    Ok(out)
}

/// Checked iterative translator for `IntFormula` -> SMT-LIB2 string starting at `depth = 0`,
/// with capture-free binder minting and upfront trace/formula validation.
pub fn try_int_formula_smt(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[String],
) -> Result<String, String> {
    let mut depth = 0usize;
    try_int_formula_smt_with_depth(f, trace, i, env, &mut depth)
}

/// Checked iterative translator for `IntFormula` -> SMT-LIB2 string accepting an explicit
/// initial `*depth` counter (with overflow-safe `u128` binder numbering).
pub fn try_int_formula_smt_with_depth(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[String],
    depth: &mut usize,
) -> Result<String, String> {
    if !trace.is_wf() || i >= trace.ts().len() || i >= trace.snapshots().len() {
        return Err(format!("invalid trace anchor {i} in int_formula_smt"));
    }
    validate_int_translation_inputs(f, env.len())?;
    let mut base_avoid = HashSet::new();
    for item in env {
        collect_smtlib_tokens(item, &mut base_avoid);
    }
    int_formula_smt_prevalidated(f, trace, i, env, depth, &base_avoid)
}

/// Batch-translates an `IntFormula` across all anchors `0..trace.ts().len()`,
/// validating `trace.is_wf()`, formula well-formedness, and `env` tokens ONCE upfront.
pub fn int_formula_smt_batch(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    env: &[String],
) -> Result<Vec<String>, String> {
    if !trace.is_wf() || trace.ts().len() != trace.snapshots().len() {
        return Err("invalid or non-well-formed IntIndexedTrace in int_formula_smt_batch".to_string());
    }
    validate_int_translation_inputs(f, env.len())?;
    let mut base_avoid = HashSet::new();
    for item in env {
        collect_smtlib_tokens(item, &mut base_avoid);
    }
    let n = trace.ts().len();
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let mut depth = 0usize;
        out.push(int_formula_smt_prevalidated(
            f,
            trace,
            i,
            env,
            &mut depth,
            &base_avoid,
        )?);
    }
    Ok(out)
}

/// Evaluates raw SMT-LIB2 `(assert <expr>) (check-sat)` queries under `(set-logic LIA)`
/// using concurrent stdin/stdout/stderr pipe streaming to prevent bidirectional pipe deadlocks.
pub fn run_z3_lia_raw_assertions(assertions: &[String], timeout_ms: u32) -> Result<Vec<bool>, String> {
    if assertions.is_empty() {
        return Ok(Vec::new());
    }
    let mut script = format!("(set-logic LIA)\n(set-option :timeout {timeout_ms})\n");
    for assertion in assertions {
        script.push_str("(push 1)\n(assert ");
        push_smt_term_fragment(&mut script, assertion);
        script.push_str(")\n(check-sat)\n(pop 1)\n");
    }
    let mut child = Command::new("/usr/bin/z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn z3: {e}"))?;

    let mut stdin = child.stdin.take().ok_or("z3 stdin")?;
    let mut stdout_pipe = child.stdout.take().ok_or("z3 stdout")?;
    let mut stderr_pipe = child.stderr.take().ok_or("z3 stderr")?;

    let mut stdout_str = String::new();
    let (write_res, read_err_res, read_out_res) = std::thread::scope(|s| {
        let writer = s.spawn(move || -> Result<(), String> {
            stdin
                .write_all(script.as_bytes())
                .map_err(|e| format!("write z3 stdin: {e}"))?;
            drop(stdin);
            Ok(())
        });
        let err_reader = s.spawn(move || -> Result<Vec<u8>, String> {
            let mut buf = Vec::new();
            stderr_pipe
                .read_to_end(&mut buf)
                .map_err(|e| format!("read z3 stderr: {e}"))?;
            Ok(buf)
        });
        let out_res = stdout_pipe
            .read_to_string(&mut stdout_str)
            .map_err(|e| format!("read z3 stdout: {e}"));
        let w_res = writer
            .join()
            .map_err(|_| "z3 stdin writer panicked".to_string())
            .and_then(|r| r);
        let e_res = err_reader
            .join()
            .map_err(|_| "z3 stderr reader panicked".to_string())
            .and_then(|r| r);
        (w_res, e_res, out_res)
    });

    let status = child.wait().map_err(|e| format!("wait z3: {e}"))?;
    write_res?;
    let stderr_bytes = read_err_res?;
    read_out_res?;

    let res: Vec<bool> = stdout_str
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| match l {
            "sat" => Ok(true),
            "unsat" => Ok(false),
            other => {
                let preview = preview_bounded_str(other, 64);
                Err(format!("unexpected z3 LIA output `{preview}`"))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    if !status.success() || res.len() != assertions.len() {
        let stderr = String::from_utf8_lossy(&stderr_bytes);
        return Err(format!(
            "z3 LIA mismatch/error (exit={}, expected {}, got {}): stderr=`{}`",
            status,
            assertions.len(),
            res.len(),
            stderr.trim()
        ));
    }
    Ok(res)
}

pub fn run_z3_lia_oracle(f: &IntFormula, trace: &IntIndexedTrace, timeout_ms: u32) -> Result<Vec<bool>, String> {
    let assertions = int_formula_smt_batch(f, trace, &[])?;
    run_z3_lia_raw_assertions(&assertions, timeout_ms)
}

pub fn run_suite2_parity(manifest_path: &Path) -> Result<(usize, usize, usize), String> {
    let raw = fs::read_to_string(manifest_path)
        .map_err(|e| format!("read `{}`: {e}", manifest_path.display()))?;
    let manifest: Suite2Manifest = parse_suite2_manifest_iter(&raw)?;
    if manifest.policies.is_empty() {
        return Err("suite2 parity manifest contains empty `policies` array".to_string());
    }

    let mut cases = 0usize;
    let mut points = 0usize;
    let mut mismatches = 0usize;

    for pol in &manifest.policies {
        if pol.traces.is_empty() {
            return Err(format!("suite2 policy `{}` contains empty `traces` array", pol.id));
        }
        let p_path = resolve_suite2_path(manifest_path, &pol.policy_file);
        let p_raw = fs::read_to_string(&p_path)
            .map_err(|e| format!("read `{}`: {e}", p_path.display()))?;

        match pol.logic {
            Suite2Logic::Lia => {
                let spec: LiaPolicyFileSpec = parse_lia_policy_file_iter(&p_raw)
                    .map_err(|e| format!("parse LIA policy `{}`: {e}", p_path.display()))?;
                if Suite2Logic::parse(&spec.logic)? != pol.logic {
                    let logic_preview = preview_bounded_str(&spec.logic, 64);
                    return Err(format!(
                        "policy `{}` logic mismatch: manifest specifies LIA, file specifies `{logic_preview}`",
                        pol.id
                    ));
                }
                let formula = spec.formula.to_int_formula()?;
            let plan = compile_lia(&formula)
                .map_err(|e| format!("compile_lia `{}`: {e:?}", pol.id))?;
            for tr in &pol.traces {
                let t_path = resolve_suite2_path(manifest_path, &tr.trace_file);
                let t_raw = fs::read_to_string(&t_path)
                    .map_err(|e| format!("read `{}`: {e}", t_path.display()))?;
                let trace = parse_int_trace_str(&t_raw)?;
                let oracle = run_z3_lia_oracle(&formula, &trace, 2000)?;
                let mut mon = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_lia());
                let lia_vs = try_eval_lia_plan_trace(&plan, &trace, &[])
                    .map_err(|e| format!("suite2 LIA `{}`: {e:?}", pol.id))?;
                if lia_vs.is_empty() {
                    return Err(format!("suite2 LIA `{}` / `{}` trace is empty", pol.id, tr.name));
                }
                let inc_vs = mon.try_eval_int_trace(&formula, &trace, &[])?;
                if oracle.len() != lia_vs.len() || inc_vs.len() != lia_vs.len() {
                    return Err(format!(
                        "verdict count mismatch on {} / {}: lia={}, inc={}, oracle={}",
                        pol.id,
                        tr.name,
                        lia_vs.len(),
                        inc_vs.len(),
                        oracle.len()
                    ));
                }
                if let Some(exp) = &tr.expected_verdicts {
                    if exp.len() != lia_vs.len() {
                        return Err(format!(
                            "expected_verdicts length mismatch on {} / {}: expected {}, got {}",
                            pol.id,
                            tr.name,
                            exp.len(),
                            lia_vs.len()
                        ));
                    }
                }
                for i in 0..lia_vs.len() {
                    let lia_v = lia_vs[i];
                    let inc_v = inc_vs[i].as_bool();
                    points += 1;
                    if inc_v != Some(lia_v) || oracle[i] != lia_v {
                        mismatches += 1;
                        eprintln!(
                            "SUITE2 LIA MISMATCH {} / {} @ {i}: lia={lia_v} inc={inc_v:?} oracle={}",
                            pol.id, tr.name, oracle[i]
                        );
                    }
                    if let Some(exp) = &tr.expected_verdicts {
                        if lia_v != exp[i] {
                            mismatches += 1;
                        }
                    }
                }
                cases += 1;
            }
            }
            Suite2Logic::Lra => {
                let val = IterJsonValue::parse_unique(&p_raw, "LraPolicyFile")
                    .map_err(|e| format!("parse LRA policy `{}`: {e}", p_path.display()))?;
                let entries = val
                    .as_unique_object("LraPolicyFile")
                    .map_err(|e| format!("parse LRA policy `{}`: {e}", p_path.display()))?;
                let spec = if let Some((_, logic_val)) = entries.iter().find(|(k, _)| k == "logic") {
                    let logic_raw = logic_val.as_str().ok_or_else(|| {
                        format!(
                            "parse LRA policy `{}`: expected string `logic` field",
                            p_path.display()
                        )
                    })?;
                    let file_logic = Suite2Logic::parse(logic_raw)
                        .map_err(|e| format!("parse LRA policy `{}`: {e}", p_path.display()))?;
                    if file_logic != Suite2Logic::Lra {
                        let logic_preview = preview_bounded_str(logic_raw, 64);
                        return Err(format!(
                            "policy `{}` logic mismatch: manifest specifies LRA, file specifies `{logic_preview}`",
                            pol.id
                        ));
                    }
                    let has_formula = entries.iter().any(|(k, _)| k == "formula");
                    let has_kind = entries.iter().any(|(k, _)| k == "kind");
                    if has_formula && !has_kind {
                        let f_val = entries
                            .iter()
                            .find(|(k, _)| k == "formula")
                            .map(|(_, v)| v)
                            .expect("has_formula");
                        CoreFormulaSpec::from_iter_json(f_val)
                            .map_err(|e| format!("parse LRA policy `{}`: {e}", p_path.display()))?
                    } else if has_kind {
                        let stripped_entries: Vec<(String, IterJsonValue)> = entries
                            .iter()
                            .filter(|(k, _)| k != "logic")
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect();
                        let stripped = IterJsonValue::Object(stripped_entries);
                        CoreFormulaSpec::from_iter_json(&stripped)
                            .map_err(|e| format!("parse LRA policy `{}`: {e}", p_path.display()))?
                    } else {
                        return Err(format!(
                            "parse LRA policy `{}`: missing `kind` or `formula` in LRA policy object",
                            p_path.display()
                        ));
                    }
                } else {
                    CoreFormulaSpec::from_iter_json(&val)
                        .map_err(|e| format!("parse LRA policy `{}`: {e}", p_path.display()))?
                };
            let formula = spec.to_core_formula()?;
            let plan = compile_lra(&formula)
                .map_err(|e| format!("compile_lra `{}`: {e:?}", pol.id))?;
            let mode = if has_nested_or_negated_ex_r(&formula) {
                Z3Mode::IncQe
            } else {
                Z3Mode::IncQf
            };
            let cfg = Z3BaselineConfig {
                mode,
                logic: if mode == Z3Mode::IncQf {
                    Z3Logic::QfLra
                } else {
                    Z3Logic::Lra
                },
                rebuild_factor: 2,
                min_rebuild_cap: 64,
                timeout_ms: 2000,
            };
            for tr in &pol.traces {
                let t_path = resolve_suite2_path(manifest_path, &tr.trace_file);
                let t_raw = fs::read_to_string(&t_path)
                    .map_err(|e| format!("read `{}`: {e}", t_path.display()))?;
                let trace = parse_core_trace_str(&t_raw)?;
                let queries = core_formula_to_smt_queries_batch(&formula, &trace, &[])?;
                let oracle = run_z3_queries(&queries, 2000)?;
                let mut mon = IncrementalZ3Monitor::new(cfg);
                let core_vs = try_eval_plan_trace(&plan, &trace, &[])
                    .map_err(|e| format!("suite2 LRA `{}`: {e:?}", pol.id))?;
                if core_vs.is_empty() {
                    return Err(format!("suite2 LRA `{}` / `{}` trace is empty", pol.id, tr.name));
                }
                let inc_vs = mon.try_eval_core_trace(&formula, &trace, &[])?;
                if oracle.len() != core_vs.len() || inc_vs.len() != core_vs.len() {
                    return Err(format!(
                        "verdict count mismatch on {} / {}: core={}, inc={}, oracle={}",
                        pol.id,
                        tr.name,
                        core_vs.len(),
                        inc_vs.len(),
                        oracle.len()
                    ));
                }
                if let Some(exp) = &tr.expected_verdicts {
                    if exp.len() != core_vs.len() {
                        return Err(format!(
                            "expected_verdicts length mismatch on {} / {}: expected {}, got {}",
                            pol.id,
                            tr.name,
                            exp.len(),
                            core_vs.len()
                        ));
                    }
                }
                for i in 0..core_vs.len() {
                    let core_v = core_vs[i];
                    let inc_v = inc_vs[i].as_bool();
                    let oracle_v = match oracle[i] {
                        Z3Status::Sat => Some(true),
                        Z3Status::Unsat => Some(false),
                        _ => None,
                    };
                    points += 1;
                    if inc_v != Some(core_v) || oracle_v != Some(core_v) {
                        mismatches += 1;
                        eprintln!(
                            "SUITE2 LRA MISMATCH {} / {} @ {i}: core={core_v} inc={inc_v:?} oracle={oracle_v:?}",
                            pol.id, tr.name
                        );
                    }
                    if let Some(exp) = &tr.expected_verdicts {
                        if core_v != exp[i] {
                            mismatches += 1;
                        }
                    }
                }
                cases += 1;
            }
        }
        }
    }

    if cases == 0 || points == 0 {
        return Err(format!(
            "suite2 parity gate found no runnable cases/points (cases={cases}, points={points})"
        ));
    }

    Ok((cases, points, mismatches))
}

// ============================================================================
// Suite II Deterministic Seeded Generators (Q-FX, Q-SPLIT, Q-CROSS, Q-CALIB)
// ============================================================================

pub fn try_gen_q_fx_helly(
    seed: u64,
    n: usize,
    window_size: usize,
) -> Result<Vec<(ExactRat, HellyEventInput)>, String> {
    let mut rng = SplitMix64(seed);
    let mut out = try_alloc_vec(n, "gen_q_fx_helly.out")?;
    let w_u128 = window_size.max(1) as u128;
    let cycle_len = w_u128 + 4;
    for i in 0..n {
        let ts = ExactRat::from_i128(i as i128);
        let cycle = (i as u128) % cycle_len;
        // Tight center around 100, occasional spread violation and stale exclusion
        let lo_num = 100 * 4 + rng.gen_range_i64(-2, 1);
        let hi_num = 100 * 4 + rng.gen_range_i64(0, 3);
        let excl = if cycle == w_u128 + 2 {
            vec![ExactRat::new(lo_num as i128, 4)]
        } else {
            vec![ExactRat::new(999, 4)]
        };
        out.push((
            ts,
            HellyEventInput {
                guard_ok: true,
                lowers: vec![LowerBound::Finite {
                    val: ExactRat::new(lo_num as i128, 4),
                    strict: false,
                }],
                uppers: vec![UpperBound::Finite {
                    val: ExactRat::new(hi_num as i128, 4),
                    strict: false,
                }],
                excluded: excl,
            },
        ));
    }
    Ok(out)
}

/// `Q-FX`: 1D Helly slippage intervals + stale-rate point exclusion (`r != r_stale`).
pub fn gen_q_fx_helly(
    seed: u64,
    n: usize,
    window_size: usize,
) -> Vec<(ExactRat, HellyEventInput)> {
    try_gen_q_fx_helly(seed, n, window_size)
        .expect("gen_q_fx_helly allocation within 2 GiB safety limit")
}

pub fn try_gen_q_calib_helly(
    seed: u64,
    n: usize,
    window_size: usize,
) -> Result<Vec<(ExactRat, HellyEventInput)>, String> {
    let mut rng = SplitMix64(seed ^ 0xCA11_B000);
    let mut out = try_alloc_vec(n, "gen_q_calib_helly.out")?;
    let w_u128 = window_size.max(1) as u128;
    let cycle_len = w_u128 + 8;
    for i in 0..n {
        let ts = ExactRat::from_i128(i as i128);
        let drift = if (i as u128) % cycle_len == w_u128 + 5 { 2 } else { 0 };
        let diff = ExactRat::new((rng.gen_range_i64(-1, 1) + drift * 4) as i128, 8);
        let tol = ExactRat::new(1, 4);
        out.push((
            ts,
            HellyEventInput {
                guard_ok: true,
                lowers: vec![LowerBound::Finite {
                    val: diff.sub(&tol),
                    strict: false,
                }],
                uppers: vec![UpperBound::Finite {
                    val: diff.add(&tol),
                    strict: false,
                }],
                excluded: vec![],
            },
        ));
    }
    Ok(out)
}

/// `Q-CALIB`: IMU/LiDAR sensor drift envelope `|y - x - delta| <= 1/4` as 1D Helly intervals.
pub fn gen_q_calib_helly(
    seed: u64,
    n: usize,
    window_size: usize,
) -> Vec<(ExactRat, HellyEventInput)> {
    try_gen_q_calib_helly(seed, n, window_size)
        .expect("gen_q_calib_helly allocation within 2 GiB safety limit")
}

pub fn try_gen_q_split_lia(
    seed: u64,
    n: usize,
    window_size: usize,
) -> Result<(IntFormula, IntIndexedTrace), String> {
    let mut rng = SplitMix64(seed ^ 0x5917);
    let n = n.max(1);
    let w = ExactRat::from_i128(window_size.saturating_sub(1) as i128);
    // ∃z ∈ ℤ. (z ≡ 0 (mod 2) ∧ ¬Once_[0, W-1](∃lo ∈ adom. ∃hi ∈ adom. R0(lo, hi) ∧ ¬(lo ≤ z ∧ z ≤ hi)))
    // Matches `benchmarks/policies/suite2/q_split_lia.json` and routes to `LiaHellyWindow`.
    let f = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Congr {
            expr: IntPoly::var(0),
            modulus: 2,
            rem: ExactInt::zero(),
        })),
        Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
            Interval {
                left: ExactRat::zero(),
                right: RightBound::Finite(w),
                left_open: false,
                right_open: false,
            },
            Box::new(IntFormula::ExAdom(Box::new(IntFormula::ExAdom(Box::new(
                IntFormula::Conj(
                    Box::new(IntFormula::Rel {
                        rel: "0".to_string(),
                        args: vec![1, 0],
                    }),
                    Box::new(IntFormula::Neg(Box::new(IntFormula::Conj(
                        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                            op: CmpOp::Le,
                            lhs: IntPoly::var(1),
                            rhs: IntPoly::var(2),
                        })),
                        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                            op: CmpOp::Le,
                            lhs: IntPoly::var(2),
                            rhs: IntPoly::var(0),
                        })),
                    )))),
                ),
            ))))),
        )))),
    )));

    let mut ts = try_alloc_vec(n, "gen_q_split_lia.ts")?;
    let mut snaps = try_alloc_vec(n, "gen_q_split_lia.snaps")?;
    let cycle: u128 = if window_size <= 1 {
        4
    } else {
        (window_size as u128) + 4
    };
    let mut base_even: i64 = 2;
    for i in 0..n {
        ts.push(ExactRat::from_i128(i as i128));
        let phase = (i as u128) % cycle;
        if phase == 0 {
            base_even = 2 * rng.gen_range_i64(1, 3);
        }
        let (lo, hi) = if window_size <= 1 {
            if phase == 2 {
                (base_even + 1, base_even + 1)
            } else {
                (base_even, base_even + 2)
            }
        } else {
            match phase {
                0 => (base_even, base_even + 4),
                1 => (base_even, base_even + 2),
                2 => (base_even + 1, base_even + 3),
                3 => (base_even - 1, base_even + 1),
                _ => (base_even, base_even + 4),
            }
        };
        let mut s = IntSnapshot::new();
        s.insert(
            "0",
            vec![vec![ExactInt::from_i64(lo), ExactInt::from_i64(hi)]],
        );
        snaps.push(s);
    }
    let trace = IntIndexedTrace::try_new(ts, snaps, 0)
        .ok_or_else(|| "invalid Q-SPLIT trace".to_string())?;
    Ok((f, trace))
}

/// `Q-SPLIT`: Presburger LIA sliding-window Helly policy + trace exhibiting
/// LRA-SAT / LIA-UNSAT parity splits (`[b+1, b+1]` with `z ≡ 0 (mod 2)`) that alternate
/// between satisfiable and unsatisfiable integer intervals as window anchors expire.
pub fn gen_q_split_lia(
    seed: u64,
    n: usize,
    window_size: usize,
) -> (IntFormula, IntIndexedTrace) {
    try_gen_q_split_lia(seed, n, window_size)
        .expect("valid Q-SPLIT allocation/trace")
}

pub fn try_gen_q_cross_since(
    seed: u64,
    n: usize,
    window_size: usize,
) -> Result<(Interval, CoreFormula, CoreFormula, IndexedTrace), String> {
    let mut rng = SplitMix64(seed ^ 0xC405);
    let n = n.max(1);
    let iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i128(window_size.saturating_sub(1) as i128)),
        left_open: false,
        right_open: false,
    };
    let lhs = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "A".to_string(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(1),
            rhs: Poly::var(0),
        })),
    )));
    let rhs = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "B".to_string(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(1),
            rhs: Poly::var(0),
        })),
    )));

    let mut ts = try_alloc_vec(n, "gen_q_cross_since.ts")?;
    let mut snaps = try_alloc_vec(n, "gen_q_cross_since.snaps")?;
    let mut cur_token = 1i64;
    let period = (window_size.max(2) as u128) / 2 + 1;
    for i in 0..n {
        ts.push(ExactRat::from_i128(i as i128));
        let mut s = Snapshot::new();
        if (i as u128) % period == 0 {
            cur_token = rng.gen_range_i64(1, 10);
            s.insert("B", vec![vec![ExactRat::from_i64(cur_token)]]);
        } else {
            let a_val = if rng.gen_bool(1, 12) {
                cur_token + 100
            } else {
                cur_token
            };
            s.insert("A", vec![vec![ExactRat::from_i64(a_val)]]);
        }
        snaps.push(s);
    }
    let trace = IndexedTrace::try_new(ts, snaps, 0)
        .ok_or_else(|| "invalid Q-CROSS trace".to_string())?;
    Ok((iv, lhs, rhs, trace))
}

/// `Q-CROSS`: `∃x. (A(x) S_[0, W-1] B(x))` shared-witness trace.
pub fn gen_q_cross_since(
    seed: u64,
    n: usize,
    window_size: usize,
) -> (Interval, CoreFormula, CoreFormula, IndexedTrace) {
    try_gen_q_cross_since(seed, n, window_size)
        .expect("valid Q-CROSS allocation/trace")
}

/// Writes deterministic Suite II JSONL datasets (`q_fx.jsonl`, `q_split.jsonl`, `q_cross.jsonl`, `q_calib.jsonl`)
/// matching `benchmarks/policies/suite2/q_*.json` 100% verbatim.
pub fn cmd_gen_dataset(out_dir: &Path, seed: u64, n: usize) -> Result<(), String> {
    if n == 0 {
        return Err("gen-dataset: `n` must be > 0".to_string());
    }
    let _guard = try_alloc_vec::<u8>(
        n.checked_mul(128)
            .ok_or_else(|| format!("gen-dataset: n={n} byte size overflow"))?,
        "gen-dataset.output_buffer",
    )?;
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("create_dir_all `{}`: {e}", out_dir.display()))?;

    let mut rng = SplitMix64(seed);

    // 1. q_fx.jsonl -> Q(rate, tol), Stale(rate) matching q_fx_slippage.json
    let mut fx_lines = String::new();
    for i in 0..n {
        let rate = ExactRat::new((400 + rng.gen_range_i64(-1, 1)) as i128, 4);
        let tol = ExactRat::new(2, 4);
        let stale = if i % 10 == 7 {
            rate.clone()
        } else {
            ExactRat::new(999, 4)
        };
        fx_lines.push_str(&format!(
            "{{\"ts\": \"{i}\", \"relations\": {{\"Q\": [[\"{rate}\", \"{tol}\"]], \"Stale\": [[\"{stale}\"]]}}}}\n"
        ));
    }
    fs::write(out_dir.join("q_fx.jsonl"), fx_lines).map_err(|e| e.to_string())?;

    // 2. q_calib.jsonl -> Reading(measured, baseline, tol) matching q_calib_drift.json
    let mut calib_lines = String::new();
    for i in 0..n {
        let baseline = ExactRat::from_i64(10);
        let drift = if i % 16 == 13 {
            ExactRat::from_i64(2)
        } else {
            ExactRat::new(rng.gen_range_i64(-1, 1) as i128, 4)
        };
        let measured = baseline.add(&drift);
        let tol = ExactRat::new(1, 2);
        calib_lines.push_str(&format!(
            "{{\"ts\": \"{i}\", \"relations\": {{\"Reading\": [[\"{measured}\", \"{baseline}\", \"{tol}\"]]}}}}\n"
        ));
    }
    fs::write(out_dir.join("q_calib.jsonl"), calib_lines).map_err(|e| e.to_string())?;

    // 3. q_split.jsonl -> LIA 0(lo, hi) matching q_split_lia.json (includes LRA-SAT / LIA-UNSAT traps)
    let mut split_lines = String::new();
    for i in 0..n {
        let (lo, hi) = if i % 6 == 4 {
            // Odd singleton [3, 3]: LRA relaxation SAT (z=3), LIA z≡0 (mod 2) UNSAT
            (3, 3)
        } else {
            let base = rng.gen_range_i64(0, 10) * 2;
            (base, base + 2)
        };
        split_lines.push_str(&format!(
            "{{\"ts\": \"{i}\", \"relations\": {{\"0\": [[\"{lo}\", \"{hi}\"]]}}}}\n"
        ));
    }
    fs::write(out_dir.join("q_split.jsonl"), split_lines).map_err(|e| e.to_string())?;

    // 4. q_cross.jsonl -> Auth(lo, hi), Action(x) matching q_cross_since.json
    let mut cross_lines = String::new();
    let mut cur_lo = 10i64;
    let mut cur_hi = 20i64;
    for i in 0..n {
        if i % 5 == 0 {
            cur_lo = rng.gen_range_i64(1, 5) * 10;
            cur_hi = cur_lo + 10;
            cross_lines.push_str(&format!(
                "{{\"ts\": \"{i}\", \"relations\": {{\"Auth\": [[\"{cur_lo}\", \"{cur_hi}\"]]}}}}\n"
            ));
        } else {
            // Occasional split-trap (x > cur_hi) vs valid shared witness (x <= cur_hi)
            let act = if i % 9 == 7 {
                cur_hi + 5
            } else {
                cur_lo + rng.gen_range_i64(0, 5)
            };
            cross_lines.push_str(&format!(
                "{{\"ts\": \"{i}\", \"relations\": {{\"Action\": [[\"{act}\"]]}}}}\n"
            ));
        }
    }
    fs::write(out_dir.join("q_cross.jsonl"), cross_lines).map_err(|e| e.to_string())?;

    Ok(())
}
