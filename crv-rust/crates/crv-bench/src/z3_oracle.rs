use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;
use std::io::{Read, Write};
use std::process::{Command, Stdio};

use crv_cli::schema::CoreFormulaSpec;
use crv_core::iter_json::IterJsonValue;
use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{CmpOp, CoreFormula, ExactRat, IndexedTrace, Interval, Poly, RightBound};
use crv_cuda::{HellyEventInput, HellyWindowQuery};
use crv_parallel::PartitionTuple;
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Z3Status {
    Sat,
    Unsat,
    Unknown,
    Timeout,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Z3Summary {
    pub total_queries: usize,
    pub matched: usize,
    pub false_positives: usize,
    pub false_negatives: usize,
    pub z3_unknown: usize,
    pub z3_timeout: usize,
}

impl Z3Summary {
    pub fn record(&mut self, got: bool, z3_res: Z3Status) {
        self.total_queries += 1;
        match z3_res {
            Z3Status::Sat => {
                if got {
                    self.matched += 1;
                } else {
                    self.false_negatives += 1;
                }
            }
            Z3Status::Unsat => {
                if !got {
                    self.matched += 1;
                } else {
                    self.false_positives += 1;
                }
            }
            Z3Status::Unknown => self.z3_unknown += 1,
            Z3Status::Timeout => self.z3_timeout += 1,
        }
    }

    pub fn merge(&mut self, other: &Z3Summary) {
        self.total_queries += other.total_queries;
        self.matched += other.matched;
        self.false_positives += other.false_positives;
        self.false_negatives += other.false_negatives;
        self.z3_unknown += other.z3_unknown;
        self.z3_timeout += other.z3_timeout;
    }

    pub fn is_clean(&self) -> bool {
        self.false_positives == 0 && self.false_negatives == 0 && self.z3_unknown == 0 && self.z3_timeout == 0
    }
}

/// Collects SMT-LIB2 symbol tokens via a two-pass scan:
/// 1. Strict SMT-LIB 2.6 §3.1 lexical scan (`""` as the sole string quote escape, `\` is not
///    an escape inside `"..."`, while keeping Z3-compatible `\|` inside `|...|` symbols).
/// 2. Conservative dialect-agnostic identifier/symbol pass across the raw source (ignoring
///    quotes, pipes, and comments) so outer variables cannot be shadowed under any Z3/SMT quirk.
pub fn collect_smtlib_tokens(src: &str, out: &mut HashSet<String>) {
    let mut chars = src.char_indices().peekable();
    while let Some((idx, ch)) = chars.next() {
        match ch {
            c if c.is_whitespace() || c == '(' || c == ')' => {}
            ';' => {
                while let Some(&(_, c)) = chars.peek() {
                    chars.next();
                    if c == '\n' {
                        break;
                    }
                }
            }
            '"' => {
                while let Some((_, c)) = chars.next() {
                    if c == '"' {
                        if let Some(&(_, '"')) = chars.peek() {
                            chars.next();
                        } else {
                            break;
                        }
                    }
                }
            }
            '|' => {
                let start = idx + ch.len_utf8();
                let mut end = src.len();
                let mut unescaped = String::new();
                while let Some((i, c)) = chars.next() {
                    if c == '\\' {
                        if let Some((_, esc)) = chars.next() {
                            unescaped.push(esc);
                        } else {
                            unescaped.push('\\');
                        }
                    } else if c == '|' {
                        end = i;
                        break;
                    } else {
                        unescaped.push(c);
                    }
                }
                if start <= end {
                    out.insert(src[start..end].to_string());
                }
                out.insert(unescaped);
            }
            _ => {
                let start = idx;
                let mut end = src.len();
                while let Some(&(i, c)) = chars.peek() {
                    if c.is_whitespace() || matches!(c, '(' | ')' | '|' | '"' | ';') {
                        end = i;
                        break;
                    }
                    chars.next();
                }
                out.insert(src[start..end].to_string());
            }
        }
    }

    // Conservative pass 2: capture contiguous identifier/symbol fragments regardless of quoting
    // or comment markers so dialect differences never allow outer binder capture.
    let bytes = src.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.insert(src[start..i].to_string());
        } else {
            i += 1;
        }
    }
    let mut chars2 = src.char_indices().peekable();
    while let Some((idx, c)) = chars2.next() {
        if c.is_whitespace() || matches!(c, '(' | ')' | '|' | '"' | ';' | '\\') {
            continue;
        }
        let start = idx;
        let mut end = src.len();
        while let Some(&(j, nc)) = chars2.peek() {
            if nc.is_whitespace() || matches!(nc, '(' | ')' | '|' | '"' | ';' | '\\') {
                end = j;
                break;
            }
            chars2.next();
        }
        out.insert(src[start..end].to_string());
    }
}

/// Appends an SMT-LIB2 term fragment, breaking onto a new line afterward if the fragment
/// contains `;` and does not already end with `\n` so trailing line comments cannot swallow
/// subsequent closing parentheses or sibling S-expressions.
#[inline]
pub fn push_smt_term_fragment(out: &mut String, term: &str) {
    out.push_str(term);
    if term.contains(';') && !term.ends_with('\n') {
        out.push('\n');
    }
}

/// Binary-searches the monotonic timestamp slice `ts[..=idx]` for all indices `j`
/// satisfying `iv.contains(&(ts[idx] - ts[j]))`.
pub fn past_window_index_range(
    ts: &[ExactRat],
    idx: usize,
    iv: &Interval,
) -> std::ops::Range<usize> {
    if ts.is_empty() || idx >= ts.len() {
        return 0..0;
    }
    let prefix = &ts[..=idx];
    let anchor = &ts[idx];
    let hi_excl = prefix.partition_point(|t_j| {
        let dt = anchor.sub(t_j);
        if iv.left_open {
            iv.left.lt_rat(&dt)
        } else {
            iv.left.le_rat(&dt)
        }
    });
    let lo = match &iv.right {
        RightBound::Infinite => 0,
        RightBound::Finite(u) => prefix.partition_point(|t_j| {
            let dt = anchor.sub(t_j);
            if iv.right_open {
                !dt.lt_rat(u)
            } else {
                !dt.le_rat(u)
            }
        }),
    };
    if lo >= hi_excl {
        lo..lo
    } else {
        lo..hi_excl
    }
}

/// Binary-searches the monotonic timestamp slice `ts[idx..]` for all indices `j`
/// satisfying `iv.contains(&(ts[j] - ts[idx]))`.
pub fn future_window_index_range(
    ts: &[ExactRat],
    idx: usize,
    iv: &Interval,
) -> std::ops::Range<usize> {
    if ts.is_empty() || idx >= ts.len() {
        return 0..0;
    }
    let suffix = &ts[idx..];
    let anchor = &ts[idx];
    let lo_rel = suffix.partition_point(|t_j| {
        let dt = t_j.sub(anchor);
        if iv.left_open {
            !iv.left.lt_rat(&dt)
        } else {
            !iv.left.le_rat(&dt)
        }
    });
    let hi_excl_rel = match &iv.right {
        RightBound::Infinite => suffix.len(),
        RightBound::Finite(u) => suffix.partition_point(|t_j| {
            let dt = t_j.sub(anchor);
            if iv.right_open {
                dt.lt_rat(u)
            } else {
                dt.le_rat(u)
            }
        }),
    };
    let lo = idx + lo_rel;
    let hi_excl = idx + hi_excl_rel;
    if lo >= hi_excl {
        lo..lo
    } else {
        lo..hi_excl
    }
}

fn mint_fresh_binder(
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

enum EnvSlice<'a, T> {
    Forward(&'a [T]),
    Reversed(&'a [T]),
}

impl<T> Clone for EnvSlice<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for EnvSlice<'_, T> {}

impl<'a, T> EnvSlice<'a, T> {
    fn len(self) -> usize {
        match self {
            EnvSlice::Forward(s) | EnvSlice::Reversed(s) => s.len(),
        }
    }

    fn get(self, idx: usize) -> Result<&'a T, String> {
        let len = self.len();
        let opt = match self {
            EnvSlice::Forward(s) => s.get(idx),
            EnvSlice::Reversed(s) => idx
                .checked_add(1)
                .and_then(|k| len.checked_sub(k))
                .and_then(|pos| s.get(pos)),
        };
        opt.ok_or_else(|| format!("SMT variable index {idx} out of bounds for env len {len}"))
    }
}

fn exact_rat_is_wf(r: &ExactRat) -> bool {
    match r {
        ExactRat::Small { den, .. } => *den > 0,
        ExactRat::Big(big) => big.den_bigint() > &BigInt::from(0),
    }
}

fn strip_even_negs_core(mut cur: &CoreFormula) -> &CoreFormula {
    while let CoreFormula::Neg(inner) = cur {
        if let CoreFormula::Neg(inner2) = inner.as_ref() {
            cur = inner2;
        } else {
            break;
        }
    }
    cur
}

pub fn poly_to_smt(p: &Poly, env_smt: &[String]) -> Result<String, String> {
    if !p.all_rats_wf() {
        return Err("non-well-formed rational constant in Poly".to_string());
    }
    if p.min_env_len() > env_smt.len() {
        return Err(format!(
            "Poly variable requires env len >= {}, got {}",
            p.min_env_len(),
            env_smt.len()
        ));
    }
    let mut out = String::new();
    poly_to_smt_write(p, EnvSlice::Forward(env_smt), &mut out)?;
    Ok(out)
}

fn poly_to_smt_write(
    p: &Poly,
    env_smt: EnvSlice<'_, String>,
    out: &mut String,
) -> Result<(), String> {
    enum Op<'a> {
        Enter(&'a Poly),
        Text(&'static str),
    }
    let mut ops = vec![Op::Enter(p)];
    while let Some(op) = ops.pop() {
        match op {
            Op::Text(s) => out.push_str(s),
            Op::Enter(node) => match node {
                Poly::Const(q) => {
                    if !exact_rat_is_wf(q) {
                        return Err("non-well-formed rational constant in Poly".to_string());
                    }
                    out.push_str(&q.to_smtlib_real());
                }
                Poly::Var(v) => push_smt_term_fragment(out, env_smt.get(*v)?),
                Poly::Add(_, _) => {
                    let mut pending = vec![node];
                    let mut terms = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let Poly::Add(a, b) = cur {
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
                Poly::Mul(_, _) => {
                    let mut pending = vec![node];
                    let mut factors = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let Poly::Mul(a, b) = cur {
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
                Poly::Sub(_, _) => {
                    let mut sub_rhs = Vec::new();
                    let mut head = node;
                    while let Poly::Sub(l, r) = head {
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

fn and_smt(items: Vec<String>) -> String {
    match items.len() {
        0 => "true".to_string(),
        1 => items.into_iter().next().unwrap(),
        _ => format!("(and {})", items.join(" ")),
    }
}

fn validate_core_formula_and_env(
    f: &CoreFormula,
    env_len: usize,
) -> Result<(), String> {
    if !f.all_intervals_well_formed() {
        return Err("non-well-formed metric interval in CoreFormula".to_string());
    }
    if !f.all_rats_wf() {
        return Err("non-well-formed rational constant in CoreFormula".to_string());
    }
    if f.min_env_len() > env_len {
        return Err(format!(
            "CoreFormula requires env len >= {}, got {env_len}",
            f.min_env_len()
        ));
    }
    Ok(())
}

/// Independent source-level iterative translation of `(CoreFormula, unsliced IndexedTrace, i, env)`
/// into SMT-LIB2 `(set-logic LRA)` using a single output buffer, capture-free binder minting,
/// and upfront validation of the entire formula and trace.
pub fn translate_formula_smt(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env_smt: &[String],
    depth: &mut usize,
) -> Result<String, String> {
    if !trace.is_wf() || i >= trace.ts().len() || i >= trace.snapshots().len() {
        return Err(format!(
            "invalid or out-of-range trace anchor {i} in translate_formula_smt"
        ));
    }
    validate_core_formula_and_env(f, env_smt.len())?;
    let mut base_avoid = HashSet::new();
    for item in env_smt {
        collect_smtlib_tokens(item, &mut base_avoid);
    }
    translate_formula_smt_prevalidated(f, trace, i, env_smt, depth, &base_avoid)
}

fn translate_formula_smt_prevalidated(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env_smt: &[String],
    depth: &mut usize,
    base_avoid: &HashSet<String>,
) -> Result<String, String> {
    enum EmitOp<'a> {
        Enter { node: &'a CoreFormula, idx: usize },
        Text(&'static str),
        PushEnv(String),
        PopEnv(usize),
    }

    let mut env_stack: Vec<String> = env_smt.iter().rev().cloned().collect();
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
                while let CoreFormula::Neg(p) = node {
                    neg_parity = !neg_parity;
                    node = p;
                }
                if neg_parity {
                    out.push_str("(not ");
                    ops.push(EmitOp::Text(")"));
                }
                match node {
                    CoreFormula::Neg(_) => unreachable!("stripped above"),
                    CoreFormula::Atom(a) => {
                        let env_view = EnvSlice::Reversed(&env_stack);
                        let (prefix, suffix) = match a.op {
                            CmpOp::Eq => ("(= ", ")"),
                            CmpOp::Ne => ("(not (= ", "))"),
                            CmpOp::Lt => ("(< ", ")"),
                            CmpOp::Le => ("(<= ", ")"),
                            CmpOp::Gt => ("(> ", ")"),
                            CmpOp::Ge => ("(>= ", ")"),
                        };
                        out.push_str(prefix);
                        poly_to_smt_write(&a.lhs, env_view, &mut out)?;
                        out.push(' ');
                        poly_to_smt_write(&a.rhs, env_view, &mut out)?;
                        out.push_str(suffix);
                    }
                    CoreFormula::Rel { rel, args } => {
                        let env_view = EnvSlice::Reversed(&env_stack);
                        let mut arg_vars = Vec::with_capacity(args.len());
                        for &v in args {
                            arg_vars.push(env_view.get(v)?.as_str());
                        }
                        let tuples = trace.snapshots()[idx].tuples_for(rel);
                        let mut matching: Vec<&[ExactRat]> = Vec::new();
                        for t in tuples {
                            if t.len() == arg_vars.len() {
                                for val in t {
                                    if !exact_rat_is_wf(val) {
                                        return Err("non-well-formed rational in snapshot".to_string());
                                    }
                                }
                                matching.push(t.as_slice());
                            }
                        }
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
                                if arg_vars.is_empty() {
                                    out.push_str("true");
                                } else if arg_vars.len() == 1 {
                                    out.push_str("(= ");
                                    push_smt_term_fragment(&mut out, arg_vars[0]);
                                    let _ = write!(out, " {})", t[0].to_smtlib_real());
                                } else {
                                    out.push_str("(and");
                                    for (var_s, val) in arg_vars.iter().zip(t.iter()) {
                                        out.push_str(" (= ");
                                        push_smt_term_fragment(&mut out, var_s);
                                        let _ = write!(out, " {})", val.to_smtlib_real());
                                    }
                                    out.push(')');
                                }
                            }
                            if matching.len() > 1 {
                                out.push(')');
                            }
                        }
                    }
                    CoreFormula::Tp(v) => {
                        let var_s = EnvSlice::Reversed(&env_stack).get(*v)?;
                        let global_i = (trace.base_idx() as u128)
                            .checked_add(idx as u128)
                            .ok_or_else(|| "trace index overflow in Tp".to_string())?;
                        out.push_str("(= ");
                        push_smt_term_fragment(&mut out, var_s);
                        let _ = write!(out, " {global_i}.0)");
                    }
                    CoreFormula::Conj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_core(cur);
                            if let CoreFormula::Conj(p, q) = stripped {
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
                    CoreFormula::Disj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_core(cur);
                            if let CoreFormula::Disj(p, q) = stripped {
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
                    CoreFormula::Prev(iv, p) => {
                        if idx > 0 && iv.contains(&trace.ts()[idx].sub(&trace.ts()[idx - 1])) {
                            ops.push(EmitOp::Enter {
                                node: p,
                                idx: idx - 1,
                            });
                        } else {
                            out.push_str("false");
                        }
                    }
                    CoreFormula::Next(iv, p) => {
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
                    CoreFormula::Once(iv, p) => {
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
                    CoreFormula::Eventually(iv, p) => {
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
                    CoreFormula::Since(iv, p, q) => {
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
                    CoreFormula::Until(iv, p, q) => {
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
                    CoreFormula::ExAdom(p) => {
                        let adom_vals = trace.active_domain_values();
                        if !adom_vals.iter().all(exact_rat_is_wf) {
                            return Err("non-well-formed rational in active domain".to_string());
                        }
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
                                ops.push(EmitOp::PushEnv(v.to_smtlib_real()));
                                if pos > 0 {
                                    ops.push(EmitOp::Text(" "));
                                }
                            }
                        }
                    }
                    CoreFormula::ExR(_) => {
                        let mut binders = Vec::new();
                        let mut body = node;
                        while let CoreFormula::ExR(inner) = body {
                            let var = mint_fresh_binder("z_", &mut seq, base_avoid, &mut local_avoid);
                            binders.push(var);
                            body = inner;
                        }
                        out.push_str("(exists (");
                        for (b_idx, v) in binders.iter().enumerate() {
                            if b_idx > 0 {
                                out.push(' ');
                            }
                            let _ = write!(out, "({v} Real)");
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

#[derive(Debug, Clone)]
pub struct SmtQuery {
    pub skolem_vars: Vec<String>,
    pub assertion: String,
}

struct PreparedSmtTemplate<'a> {
    body: &'a CoreFormula,
    skolem_vars: Vec<String>,
    combined_env: Vec<String>,
    base_avoid: HashSet<String>,
    init_depth: usize,
}

fn prepare_core_smt_template<'a>(
    f: &'a CoreFormula,
    env: &[ExactRat],
) -> PreparedSmtTemplate<'a> {
    let env_smt: Vec<String> = env.iter().map(ExactRat::to_smtlib_real).collect();
    let mut base_avoid = HashSet::new();
    for s in &env_smt {
        collect_smtlib_tokens(s, &mut base_avoid);
    }
    let mut skolem_vars = Vec::new();
    let mut cur = f;
    let mut seq = 0u128;
    while let CoreFormula::ExR(inner) = cur {
        let var = loop {
            let id = seq;
            seq += 1;
            let cand = format!("sk_{id}");
            if base_avoid.insert(cand.clone()) {
                break cand;
            }
        };
        skolem_vars.push(var);
        cur = inner;
    }
    let combined_env = if skolem_vars.is_empty() {
        env_smt
    } else {
        let mut combined = Vec::with_capacity(skolem_vars.len() + env_smt.len());
        combined.extend(skolem_vars.iter().rev().cloned());
        combined.extend(env_smt);
        combined
    };
    PreparedSmtTemplate {
        body: cur,
        skolem_vars,
        combined_env,
        base_avoid,
        init_depth: seq.min(usize::MAX as u128) as usize,
    }
}

/// Skolemizes ONLY strictly consecutive positive outermost `ExR` quantifiers via `declare-const`;
/// any quantifier under `Neg`, `Disj`, `Conj`, or temporal operators stays scoped with `(exists ...)`.
/// Validates the trace and formula ONCE upfront (zero duplicate `trace.is_wf()`).
pub fn core_formula_to_smt_query(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env: &[ExactRat],
) -> Result<SmtQuery, String> {
    if !trace.is_wf() || i >= trace.ts().len() || i >= trace.snapshots().len() {
        return Err(format!(
            "invalid or out-of-range trace anchor {i} in core_formula_to_smt_query"
        ));
    }
    if !env.iter().all(exact_rat_is_wf) {
        return Err("non-well-formed rational in env".to_string());
    }
    validate_core_formula_and_env(f, env.len())?;

    let tpl = prepare_core_smt_template(f, env);
    let mut depth = tpl.init_depth;
    let assertion = translate_formula_smt_prevalidated(
        tpl.body,
        trace,
        i,
        &tpl.combined_env,
        &mut depth,
        &tpl.base_avoid,
    )?;
    Ok(SmtQuery {
        skolem_vars: tpl.skolem_vars,
        assertion,
    })
}

/// Batch-translates `(f, trace, i, env)` for every `i in 0..trace.ts().len()`,
/// running `trace.is_wf()` and formula/env validation ONCE upfront to prevent $\Theta(n^2)$ overhead.
pub fn core_formula_to_smt_queries_batch(
    f: &CoreFormula,
    trace: &IndexedTrace,
    env: &[ExactRat],
) -> Result<Vec<SmtQuery>, String> {
    if !trace.is_wf() || trace.ts().len() != trace.snapshots().len() {
        return Err("invalid or non-well-formed IndexedTrace in core_formula_to_smt_queries_batch".to_string());
    }
    if !env.iter().all(exact_rat_is_wf) {
        return Err("non-well-formed rational in env".to_string());
    }
    validate_core_formula_and_env(f, env.len())?;

    let tpl = prepare_core_smt_template(f, env);
    let n = trace.ts().len();
    let mut queries = Vec::with_capacity(n);
    for i in 0..n {
        let mut depth = tpl.init_depth;
        let assertion = translate_formula_smt_prevalidated(
            tpl.body,
            trace,
            i,
            &tpl.combined_env,
            &mut depth,
            &tpl.base_avoid,
        )?;
        queries.push(SmtQuery {
            skolem_vars: tpl.skolem_vars.clone(),
            assertion,
        });
    }
    Ok(queries)
}

pub fn run_z3_queries(queries: &[SmtQuery], timeout_ms: u32) -> Result<Vec<Z3Status>, String> {
    if queries.is_empty() {
        return Ok(Vec::new());
    }
    let mut script = format!("(set-logic LRA)\n(set-option :timeout {timeout_ms})\n");
    for q in queries {
        script.push_str("(push 1)\n");
        for v in &q.skolem_vars {
            script.push_str(&format!("(declare-const {v} Real)\n"));
        }
        script.push_str("(assert ");
        push_smt_term_fragment(&mut script, &q.assertion);
        script.push_str(")\n(check-sat)\n(pop 1)\n");
    }

    let mut child = Command::new("/usr/bin/z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn /usr/bin/z3: {e}"))?;

    let mut stdin = child.stdin.take().ok_or("failed to open z3 stdin")?;
    let mut stdout_pipe = child.stdout.take().ok_or("failed to open z3 stdout")?;
    let mut stderr_pipe = child.stderr.take().ok_or("failed to open z3 stderr")?;

    let mut stdout_str = String::new();
    let (write_res, read_err_res, read_out_res) = std::thread::scope(|s| {
        let writer = s.spawn(move || -> Result<(), String> {
            stdin
                .write_all(script.as_bytes())
                .map_err(|e| format!("write to z3: {e}"))?;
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
            .map_err(|_| "z3 stdin writer thread panicked".to_string())
            .and_then(|r| r);
        let e_res = err_reader
            .join()
            .map_err(|_| "z3 stderr reader thread panicked".to_string())
            .and_then(|r| r);
        (w_res, e_res, out_res)
    });

    let status = child.wait().map_err(|e| format!("wait on z3: {e}"))?;
    write_res?;
    let stderr_bytes = read_err_res?;
    read_out_res?;

    let stderr = String::from_utf8_lossy(&stderr_bytes);
    let statuses: Vec<Z3Status> = stdout_str
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| match l {
            "sat" => Z3Status::Sat,
            "unsat" => Z3Status::Unsat,
            "unknown" => Z3Status::Unknown,
            other if other.contains("timeout") => Z3Status::Timeout,
            other if other.starts_with("(error") => Z3Status::Unknown,
            _ => Z3Status::Unknown,
        })
        .collect();
    if !status.success() || statuses.len() != queries.len() {
        return Err(format!(
            "z3 mismatch/error (exit={}, expected {}, got {}): stderr=`{}`",
            status,
            queries.len(),
            statuses.len(),
            stderr.trim()
        ));
    }
    Ok(statuses)
}

/// Decodes an already-parsed `IterJsonValue` into a `CoreFormulaSpec`, delegating
/// to `crv_cli::schema::CoreFormulaSpec::from_iter_json` for identical validation rules.
pub fn decode_core_formula_spec_value(root: &IterJsonValue) -> Result<CoreFormulaSpec, String> {
    CoreFormulaSpec::from_iter_json(root)
}

/// Parses a `CoreFormulaSpec` JSON string iteratively with no recursion depth limit.
pub fn parse_core_formula_spec_iter(raw: &str) -> Result<CoreFormulaSpec, String> {
    let val = IterJsonValue::parse(raw).map_err(|e| format!("parse JSON: {e}"))?;
    decode_core_formula_spec_value(&val)
}

pub fn helly_query_to_smt(events: &[HellyEventInput], q: HellyWindowQuery) -> SmtQuery {
    let mut conj = Vec::new();
    if !q.query_guard_ok {
        conj.push("false".to_string());
    }
    for ev in &events[q.lo_idx..q.stop_idx] {
        if !ev.guard_ok {
            conj.push("false".to_string());
        }
        for lb in &ev.lowers {
            if let LowerBound::Finite { val, strict } = lb {
                let op = if *strict { ">" } else { ">=" };
                conj.push(format!("({op} z {})", val.to_smtlib_real()));
            }
        }
        for ub in &ev.uppers {
            if let UpperBound::Finite { val, strict } = ub {
                let op = if *strict { "<" } else { "<=" };
                conj.push(format!("({op} z {})", val.to_smtlib_real()));
            }
        }
        for ex in &ev.excluded {
            conj.push(format!("(not (= z {}))", ex.to_smtlib_real()));
        }
    }
    SmtQuery {
        skolem_vars: vec!["z".to_string()],
        assertion: and_smt(conj),
    }
}

fn interval_contains_rat(iv: &Interval, d: &ExactRat) -> bool {
    let lo_ok = if iv.left_open {
        iv.left.lt_rat(d)
    } else {
        iv.left.le_rat(d)
    };
    let hi_ok = match &iv.right {
        RightBound::Infinite => true,
        RightBound::Finite(u) => {
            if iv.right_open {
                d.lt_rat(u)
            } else {
                d.le_rat(u)
            }
        }
    };
    lo_ok && hi_ok
}

pub fn direct_since_ref(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    let n = ts.len();
    let mut out = vec![false; n];
    for i in 0..n {
        for j in 0..=i {
            let dt = ts[i].sub(&ts[j]);
            if eta[j] && interval_contains_rat(iv, &dt) && ((j + 1)..=i).all(|k| theta[k]) {
                out[i] = true;
                break;
            }
        }
    }
    out
}

pub fn direct_until_ref(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    let n = ts.len();
    let mut out = vec![false; n];
    for i in 0..n {
        for j in i..n {
            let dt = ts[j].sub(&ts[i]);
            if eta[j] && interval_contains_rat(iv, &dt) && (i..j).all(|k| theta[k]) {
                out[i] = true;
                break;
            }
        }
    }
    out
}

pub fn direct_partitioned_ref(
    keys: &[PartitionTuple],
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    iv: &Interval,
    is_until: bool,
) -> Vec<bool> {
    let n = ts.len();
    let mut groups: BTreeMap<&PartitionTuple, Vec<usize>> = BTreeMap::new();
    for (i, k) in keys.iter().enumerate() {
        groups.entry(k).or_default().push(i);
    }
    let mut out = vec![false; n];
    for indices in groups.into_values() {
        let sub_ts: Vec<ExactRat> = indices.iter().map(|&i| ts[i].clone()).collect();
        let sub_theta: Vec<bool> = indices.iter().map(|&i| theta[i]).collect();
        let sub_eta: Vec<bool> = indices.iter().map(|&i| eta[i]).collect();
        let sub_v = if is_until {
            direct_until_ref(&sub_ts, &sub_theta, &sub_eta, iv)
        } else {
            direct_since_ref(&sub_ts, &sub_theta, &sub_eta, iv)
        };
        for (idx, val) in indices.into_iter().zip(sub_v) {
            out[idx] = val;
        }
    }
    out
}
