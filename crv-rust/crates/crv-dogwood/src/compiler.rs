//! SafeFragment static certification (`check_closed`, `row_flow` in `.bool` and `.rows` modes)
//! and lowering into separately typed `(BoolPlan, RowsPlan)` plans.
//!
//! Extracted from `crv-lean/CrvBlock1/DogwoodBridge.lean:550-715`.

use std::collections::BTreeSet;
use vstd::prelude::*;

use crate::eval::{
    DogwoodEvent, DogwoodFormula, NumericAudit, Predicate, Term, bare_var, direct_predicate,
    eval_bool_with_audit, eval_rows_with_audit, validate_formula_field_paths,
};
use crate::value::{Env, Row};
#[cfg(verus_keep_ghost)]
use crate::value::DogwoodValue;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Bool,
    Rows,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoolPlan {
    pub(crate) formula: DogwoodFormula,
}

impl BoolPlan {
    pub fn formula(&self) -> &DogwoodFormula {
        &self.formula
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowsPlan {
    pub(crate) formula: DogwoodFormula,
}

impl RowsPlan {
    pub fn formula(&self) -> &DogwoodFormula {
        &self.formula
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SafeFragment {
    pub(crate) formula: DogwoodFormula,
}

impl SafeFragment {
    pub fn formula(&self) -> &DogwoodFormula {
        &self.formula
    }
}

pub(crate) fn free_vars_collect<'a>(
    init_term: Option<&'a Term>,
    init_formula: Option<&'a DogwoodFormula>,
    out: &mut Vec<String>,
) {
    enum FvOp<'a> {
        Term(&'a Term),
        Formula(&'a DogwoodFormula),
        FilterAdded { start: usize, bound: &'a [String] },
    }
    let mut ops = Vec::new();
    if let Some(t) = init_term {
        ops.push(FvOp::Term(t));
    }
    if let Some(f) = init_formula {
        ops.push(FvOp::Formula(f));
    }
    while let Some(op) = ops.pop() {
        match op {
            FvOp::Term(t) => match t {
                Term::Var(x) => out.push(x.clone()),
                Term::Lit(_) | Term::Wildcard | Term::ContextField(_) | Term::ScopeField(_) => {}
                Term::Array(items) => {
                    for item in items.iter().rev() {
                        ops.push(FvOp::Term(item));
                    }
                }
                Term::Arith { left, right, .. } => {
                    ops.push(FvOp::Term(right));
                    ops.push(FvOp::Term(left));
                }
                Term::Agg { for_vars, body, .. } => {
                    ops.push(FvOp::FilterAdded {
                        start: out.len(),
                        bound: for_vars,
                    });
                    ops.push(FvOp::Formula(body));
                }
            },
            FvOp::Formula(f) => match f {
                DogwoodFormula::Predicate(p) => {
                    for (_, term) in p.args.iter().rev() {
                        ops.push(FvOp::Term(term));
                    }
                }
                DogwoodFormula::Tp(x) => out.push(x.clone()),
                DogwoodFormula::And(l, r)
                | DogwoodFormula::Or(l, r)
                | DogwoodFormula::Since(_, l, r) => {
                    ops.push(FvOp::Formula(r));
                    ops.push(FvOp::Formula(l));
                }
                DogwoodFormula::Not(inner)
                | DogwoodFormula::Formerly(_, inner)
                | DogwoodFormula::Previous(_, inner) => ops.push(FvOp::Formula(inner)),
                DogwoodFormula::Exists(x, body) => {
                    ops.push(FvOp::FilterAdded {
                        start: out.len(),
                        bound: std::slice::from_ref(x),
                    });
                    ops.push(FvOp::Formula(body));
                }
                DogwoodFormula::Comparison { left, right, .. } => {
                    ops.push(FvOp::Term(right));
                    ops.push(FvOp::Term(left));
                }
            },
            FvOp::FilterAdded { start, bound } => {
                let tail = out.split_off(start);
                for v in tail {
                    if !bound.contains(&v) {
                        out.push(v);
                    }
                }
            }
        }
    }
}

pub fn is_closed(f: &DogwoodFormula) -> bool {
    let mut free = Vec::new();
    free_vars_collect(None, Some(f), &mut free);
    free.is_empty()
}

fn pred_bound_vars(p: &Predicate) -> Vec<String> {
    p.args
        .iter()
        .filter_map(|(_, term)| bare_var(term).map(str::to_string))
        .collect()
}

fn exports_in(mode: Mode, vars: Vec<String>) -> Vec<String> {
    if mode == Mode::Rows { vars } else { Vec::new() }
}

pub fn row_flow(mode: Mode, bound: &[String], f: &DogwoodFormula) -> Option<Vec<String>> {
    validate_formula_field_paths(f).ok()?;
    row_flow_unchecked(mode, bound, f)
}

fn row_flow_unchecked(mode: Mode, bound: &[String], f: &DogwoodFormula) -> Option<Vec<String>> {
    enum BoundSlot<'a> {
        Borrowed(&'a [String]),
        Owned(Vec<String>),
    }
    impl<'a> BoundSlot<'a> {
        #[inline]
        fn as_slice(&self) -> &[String] {
            match self {
                BoundSlot::Borrowed(b) => b,
                BoundSlot::Owned(b) => b,
            }
        }
    }
    enum RfRet {
        Cols(Option<Vec<String>>),
        Scoped(bool),
    }
    enum RfFrame<'a> {
        RowFlow {
            mode: Mode,
            bound_id: usize,
            f: &'a DogwoodFormula,
        },
        TermScoped {
            bound_id: usize,
            t: &'a Term,
        },
        AndWaitL {
            mode: Mode,
            bound_id: usize,
            l: &'a DogwoodFormula,
            r: &'a DogwoodFormula,
        },
        AndWaitR {
            ls: Vec<String>,
        },
        OrWaitL {
            mode: Mode,
            bound_id: usize,
            r: &'a DogwoodFormula,
        },
        OrWaitR {
            ls: Vec<String>,
        },
        NotWait,
        SinceWaitR {
            bound_id: usize,
            l: &'a DogwoodFormula,
        },
        SinceWaitL {
            rs: Vec<String>,
        },
        ExistsWait {
            mode: Mode,
            var: &'a str,
        },
        CmpEqBindWait {
            var: &'a str,
        },
        CmpWaitLeft {
            bound_id: usize,
            right: &'a Term,
        },
        CmpWaitRight,
        TermArrayLoop {
            bound_id: usize,
            items: &'a [Term],
            idx: usize,
        },
        TermArrayWaitItem {
            bound_id: usize,
            items: &'a [Term],
            idx: usize,
        },
        TermArithWaitLeft {
            bound_id: usize,
            right: &'a Term,
        },
        TermArithWaitRight,
        TermAggWait {
            kind: &'a crate::eval::Agg,
            for_vars: &'a [String],
        },
    }

    let mut bounds: Vec<BoundSlot<'_>> = vec![BoundSlot::Borrowed(bound)];
    let mut frames = vec![RfFrame::RowFlow {
        mode,
        bound_id: 0,
        f,
    }];
    let mut ret: Option<RfRet> = None;

    loop {
        match ret.take() {
            None => {
                let Some(frame) = frames.pop() else {
                    unreachable!();
                };
                match frame {
                    RfFrame::TermScoped { bound_id, t } => match t {
                        Term::Var(x) => {
                            ret = Some(RfRet::Scoped(bounds[bound_id].as_slice().contains(x)));
                        }
                        Term::Lit(_) | Term::ContextField(_) | Term::ScopeField(_) => {
                            ret = Some(RfRet::Scoped(true));
                        }
                        Term::Wildcard => ret = Some(RfRet::Scoped(false)),
                        Term::Array(items) => {
                            frames.push(RfFrame::TermArrayLoop {
                                bound_id,
                                items,
                                idx: 0,
                            });
                        }
                        Term::Arith { left, right, .. } => {
                            frames.push(RfFrame::TermArithWaitLeft { bound_id, right });
                            frames.push(RfFrame::TermScoped { bound_id, t: left });
                        }
                        Term::Agg {
                            kind,
                            for_vars,
                            body,
                        } => {
                            let sub_id = if for_vars.is_empty()
                                || bounds[bound_id].as_slice().is_empty()
                            {
                                bound_id
                            } else {
                                let sub_bound: Vec<String> = bounds[bound_id]
                                    .as_slice()
                                    .iter()
                                    .filter(|x| !for_vars.contains(x))
                                    .cloned()
                                    .collect();
                                let id = bounds.len();
                                bounds.push(BoundSlot::Owned(sub_bound));
                                id
                            };
                            frames.push(RfFrame::TermAggWait { kind, for_vars });
                            frames.push(RfFrame::RowFlow {
                                mode: Mode::Rows,
                                bound_id: sub_id,
                                f: body,
                            });
                        }
                    },
                    RfFrame::TermArrayLoop {
                        bound_id,
                        items,
                        idx,
                    } => {
                        if idx < items.len() {
                            frames.push(RfFrame::TermArrayWaitItem {
                                bound_id,
                                items,
                                idx,
                            });
                            frames.push(RfFrame::TermScoped {
                                bound_id,
                                t: &items[idx],
                            });
                        } else {
                            ret = Some(RfRet::Scoped(true));
                        }
                    }
                    RfFrame::RowFlow { mode, bound_id, f } => match f {
                        DogwoodFormula::Predicate(p) => {
                            let valid_args = p.args.iter().all(|(_, term)| {
                                matches!(
                                    term,
                                    Term::Var(_)
                                        | Term::Lit(_)
                                        | Term::Wildcard
                                        | Term::ContextField(_)
                                        | Term::ScopeField(_)
                                )
                            });
                            ret = Some(RfRet::Cols(if valid_args {
                                Some(exports_in(mode, pred_bound_vars(p)))
                            } else {
                                None
                            }));
                        }
                        DogwoodFormula::Tp(x) => {
                            ret = Some(RfRet::Cols(Some(exports_in(mode, vec![x.clone()]))));
                        }
                        DogwoodFormula::And(l, r) => {
                            frames.push(RfFrame::AndWaitL {
                                mode,
                                bound_id,
                                l,
                                r,
                            });
                            frames.push(RfFrame::RowFlow {
                                mode,
                                bound_id,
                                f: l,
                            });
                        }
                        DogwoodFormula::Or(l, r) => {
                            frames.push(RfFrame::OrWaitL {
                                mode,
                                bound_id,
                                r,
                            });
                            frames.push(RfFrame::RowFlow {
                                mode,
                                bound_id,
                                f: l,
                            });
                        }
                        DogwoodFormula::Not(inner) => {
                            frames.push(RfFrame::NotWait);
                            frames.push(RfFrame::RowFlow {
                                mode: Mode::Bool,
                                bound_id,
                                f: inner,
                            });
                        }
                        DogwoodFormula::Formerly(_, body) | DogwoodFormula::Previous(_, body) => {
                            frames.push(RfFrame::RowFlow {
                                mode,
                                bound_id,
                                f: body,
                            });
                        }
                        DogwoodFormula::Since(_, l, r) => {
                            frames.push(RfFrame::SinceWaitR { bound_id, l });
                            frames.push(RfFrame::RowFlow {
                                mode,
                                bound_id,
                                f: r,
                            });
                        }
                        DogwoodFormula::Exists(x, body) => {
                            let sub_id = if bounds[bound_id].as_slice().is_empty() {
                                bound_id
                            } else {
                                let sub_bound: Vec<String> = bounds[bound_id]
                                    .as_slice()
                                    .iter()
                                    .filter(|v| *v != x)
                                    .cloned()
                                    .collect();
                                let id = bounds.len();
                                bounds.push(BoundSlot::Owned(sub_bound));
                                id
                            };
                            frames.push(RfFrame::ExistsWait { mode, var: x });
                            frames.push(RfFrame::RowFlow {
                                mode: Mode::Rows,
                                bound_id: sub_id,
                                f: body,
                            });
                        }
                        DogwoodFormula::Comparison { op, left, right } => {
                            let b_slice = bounds[bound_id].as_slice();
                            if mode == Mode::Rows && *op == crate::eval::Cmp::Eq {
                                let ux = bare_var(left).filter(|x| !b_slice.iter().any(|b| b == x));
                                let uy = bare_var(right).filter(|y| !b_slice.iter().any(|b| b == y));
                                match (ux, uy) {
                                    (Some(x), None) => {
                                        frames.push(RfFrame::CmpEqBindWait { var: x });
                                        frames.push(RfFrame::TermScoped { bound_id, t: right });
                                        continue;
                                    }
                                    (None, Some(y)) => {
                                        frames.push(RfFrame::CmpEqBindWait { var: y });
                                        frames.push(RfFrame::TermScoped { bound_id, t: left });
                                        continue;
                                    }
                                    _ => {}
                                }
                            }
                            frames.push(RfFrame::CmpWaitLeft { bound_id, right });
                            frames.push(RfFrame::TermScoped { bound_id, t: left });
                        }
                    },
                    _ => unreachable!(),
                }
            }
            Some(val) => {
                let Some(cont) = frames.pop() else {
                    match val {
                        RfRet::Cols(cols) => return cols,
                        _ => unreachable!(),
                    }
                };
                match (cont, val) {
                    (RfFrame::TermArrayWaitItem { bound_id, items, idx }, RfRet::Scoped(ok)) => {
                        if ok {
                            frames.push(RfFrame::TermArrayLoop {
                                bound_id,
                                items,
                                idx: idx + 1,
                            });
                        } else {
                            ret = Some(RfRet::Scoped(false));
                        }
                    }
                    (RfFrame::TermArithWaitLeft { bound_id, right }, RfRet::Scoped(ok)) => {
                        if ok {
                            frames.push(RfFrame::TermArithWaitRight);
                            frames.push(RfFrame::TermScoped { bound_id, t: right });
                        } else {
                            ret = Some(RfRet::Scoped(false));
                        }
                    }
                    (RfFrame::TermArithWaitRight, RfRet::Scoped(ok)) => {
                        ret = Some(RfRet::Scoped(ok));
                    }
                    (RfFrame::TermAggWait { kind, for_vars }, RfRet::Cols(opt_cols)) => {
                        let Some(cols) = opt_cols else {
                            ret = Some(RfRet::Scoped(false));
                            continue;
                        };
                        let all_cols = for_vars.iter().all(|v| cols.contains(v));
                        let agg_ok = match kind {
                            crate::eval::Agg::Sum(col) => for_vars.contains(col),
                            crate::eval::Agg::Count => true,
                        };
                        ret = Some(RfRet::Scoped(all_cols && agg_ok));
                    }
                    (RfFrame::AndWaitL { mode, bound_id, l, r }, RfRet::Cols(opt_ls)) => {
                        let Some(ls) = opt_ls else {
                            ret = Some(RfRet::Cols(None));
                            continue;
                        };
                        let extra: Vec<String> = if let Some(p) = direct_predicate(l) {
                            pred_bound_vars(p)
                        } else {
                            ls.clone()
                        };
                        let next_id = if extra.is_empty() {
                            bound_id
                        } else {
                            let mut scope = bounds[bound_id].as_slice().to_vec();
                            scope.extend(extra);
                            let id = bounds.len();
                            bounds.push(BoundSlot::Owned(scope));
                            id
                        };
                        frames.push(RfFrame::AndWaitR { ls });
                        frames.push(RfFrame::RowFlow {
                            mode,
                            bound_id: next_id,
                            f: r,
                        });
                    }
                    (RfFrame::AndWaitR { mut ls }, RfRet::Cols(opt_rs)) => {
                        ret = Some(RfRet::Cols(opt_rs.map(|rs| {
                            ls.extend(rs);
                            ls
                        })));
                    }
                    (RfFrame::OrWaitL { mode, bound_id, r }, RfRet::Cols(opt_ls)) => {
                        let Some(ls) = opt_ls else {
                            ret = Some(RfRet::Cols(None));
                            continue;
                        };
                        frames.push(RfFrame::OrWaitR { ls });
                        frames.push(RfFrame::RowFlow {
                            mode,
                            bound_id,
                            f: r,
                        });
                    }
                    (RfFrame::OrWaitR { ls }, RfRet::Cols(opt_rs)) => {
                        ret = Some(RfRet::Cols(opt_rs.map(|rs| {
                            let mut set: BTreeSet<String> = ls.into_iter().collect();
                            for v in rs {
                                set.insert(v);
                            }
                            set.into_iter().collect()
                        })));
                    }
                    (RfFrame::NotWait, RfRet::Cols(opt)) => {
                        ret = Some(RfRet::Cols(opt.map(|_| Vec::new())));
                    }
                    (RfFrame::SinceWaitR { bound_id, l }, RfRet::Cols(opt_rs)) => {
                        let Some(rs) = opt_rs else {
                            ret = Some(RfRet::Cols(None));
                            continue;
                        };
                        let next_id = if rs.is_empty() {
                            bound_id
                        } else {
                            let mut scope = bounds[bound_id].as_slice().to_vec();
                            scope.extend(rs.iter().cloned());
                            let id = bounds.len();
                            bounds.push(BoundSlot::Owned(scope));
                            id
                        };
                        frames.push(RfFrame::SinceWaitL { rs });
                        frames.push(RfFrame::RowFlow {
                            mode: Mode::Bool,
                            bound_id: next_id,
                            f: l,
                        });
                    }
                    (RfFrame::SinceWaitL { rs }, RfRet::Cols(opt)) => {
                        ret = Some(RfRet::Cols(opt.map(|_| rs)));
                    }
                    (RfFrame::ExistsWait { mode, var }, RfRet::Cols(opt_cols)) => {
                        let Some(cols) = opt_cols else {
                            ret = Some(RfRet::Cols(None));
                            continue;
                        };
                        if cols.iter().any(|c| c == var) {
                            let remaining: Vec<String> =
                                cols.into_iter().filter(|v| v != var).collect();
                            ret = Some(RfRet::Cols(Some(exports_in(mode, remaining))));
                        } else {
                            ret = Some(RfRet::Cols(None));
                        }
                    }
                    (RfFrame::CmpEqBindWait { var }, RfRet::Scoped(ok)) => {
                        ret = Some(RfRet::Cols(if ok { Some(vec![var.to_string()]) } else { None }));
                    }
                    (RfFrame::CmpWaitLeft { bound_id, right }, RfRet::Scoped(ok)) => {
                        if ok {
                            frames.push(RfFrame::CmpWaitRight);
                            frames.push(RfFrame::TermScoped { bound_id, t: right });
                        } else {
                            ret = Some(RfRet::Cols(None));
                        }
                    }
                    (RfFrame::CmpWaitRight, RfRet::Scoped(ok)) => {
                        ret = Some(RfRet::Cols(if ok { Some(Vec::new()) } else { None }));
                    }
                    _ => unreachable!(),
                }
            }
        }
    }
}

pub fn certify_safe_fragment(f: &DogwoodFormula) -> Option<SafeFragment> {
    if validate_formula_field_paths(f).is_ok()
        && is_closed(f)
        && row_flow_unchecked(Mode::Bool, &[], f).is_some()
        && row_flow_unchecked(Mode::Rows, &[], f).is_some()
    {
        Some(SafeFragment { formula: f.clone() })
    } else {
        None
    }
}

pub fn try_to_core_plan(safe: &SafeFragment) -> Result<(BoolPlan, RowsPlan), String> {
    validate_formula_field_paths(&safe.formula)?;
    Ok(to_core_plan(safe))
}

verus! {

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSafeFragment(SafeFragment);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBoolPlan(BoolPlan);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRowsPlan(RowsPlan);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDogwoodEvent(DogwoodEvent);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDogwoodFormula(DogwoodFormula);

pub uninterp spec fn safe_fragment_formula_spec(s: SafeFragment) -> DogwoodFormula;

pub uninterp spec fn dogwood_bool_spec(
    trace: Seq<DogwoodEvent>,
    i: usize,
    env: Seq<(String, DogwoodValue)>,
    f: DogwoodFormula,
) -> bool;
pub uninterp spec fn plan_bool_spec(
    plan: BoolPlan,
    trace: Seq<DogwoodEvent>,
    i: usize,
    env: Seq<(String, DogwoodValue)>,
) -> bool;

/// Compile a certified `SafeFragment` into separate Boolean and relational core plans
/// (`CRV.Dogwood.toCorePlan`, `CRV.Dogwood.dogwood_safe_fragment_sound`).
#[verifier::external_body]
pub fn to_core_plan(safe: &SafeFragment) -> (res: (BoolPlan, RowsPlan))
    ensures
        forall|trace: Seq<DogwoodEvent>, i: usize, env: Seq<(String, DogwoodValue)>|
            i < trace.len()
            ==> #[trigger] plan_bool_spec(res.0, trace, i, env)
                == dogwood_bool_spec(trace, i, env, safe_fragment_formula_spec(*safe)),
{
    (
        BoolPlan {
            formula: safe.formula.clone(),
        },
        RowsPlan {
            formula: safe.formula.clone(),
        },
    )
}

#[verifier::external_body]
pub fn eval_checked_bool(
    plan: &BoolPlan,
    trace: &[DogwoodEvent],
    i: usize,
    env: &Env,
) -> (res: Option<bool>)
    requires
        i < trace@.len(),
    ensures
        match res {
            Some(v) => v == plan_bool_spec(*plan, trace@, i, env@),
            None => true,
        },
{
    let (v, audit) = eval_bool_with_audit(trace, i, env, &plan.formula);
    if audit.is_non_overflowing() {
        Some(v)
    } else {
        None
    }
}

} // verus!

pub fn eval_checked_rows(
    plan: &RowsPlan,
    trace: &[DogwoodEvent],
    i: usize,
    env: &Env,
) -> Option<(Vec<Row>, NumericAudit)> {
    let (rows, audit) = eval_rows_with_audit(trace, i, env, &plan.formula);
    if audit.is_non_overflowing() {
        Some((rows, audit))
    } else {
        None
    }
}
