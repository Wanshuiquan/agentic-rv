//! SafeFragment static certification (`check_closed`, `row_flow` in `.bool` and `.rows` modes)
//! and lowering into separately typed `(BoolPlan, RowsPlan)` plans.
//!
//! Extracted from `crv-lean/CrvBlock1/DogwoodBridge.lean:550-715`.

use std::collections::BTreeSet;
use vstd::prelude::*;

use crate::eval::{
    DogwoodEvent, DogwoodFormula, NumericAudit, Predicate, Term, bare_var, direct_predicate,
    eval_bool_with_audit, eval_rows_with_audit,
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
    pub formula: DogwoodFormula,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowsPlan {
    pub formula: DogwoodFormula,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SafeFragment {
    pub formula: DogwoodFormula,
}

fn free_vars_term(t: &Term, out: &mut Vec<String>) {
    match t {
        Term::Var(x) => out.push(x.clone()),
        Term::Lit(_) | Term::Wildcard | Term::ContextField(_) | Term::ScopeField(_) => {}
        Term::Array(items) => {
            for item in items {
                free_vars_term(item, out);
            }
        }
        Term::Arith { left, right, .. } => {
            free_vars_term(left, out);
            free_vars_term(right, out);
        }
        Term::Agg { for_vars, body, .. } => {
            let mut inner = Vec::new();
            free_vars_formula(body, &mut inner);
            for v in inner {
                if !for_vars.contains(&v) {
                    out.push(v);
                }
            }
        }
    }
}

fn free_vars_formula(f: &DogwoodFormula, out: &mut Vec<String>) {
    match f {
        DogwoodFormula::Predicate(p) => {
            for (_, term) in &p.args {
                free_vars_term(term, out);
            }
        }
        DogwoodFormula::Tp(x) => out.push(x.clone()),
        DogwoodFormula::And(l, r) | DogwoodFormula::Or(l, r) | DogwoodFormula::Since(_, l, r) => {
            free_vars_formula(l, out);
            free_vars_formula(r, out);
        }
        DogwoodFormula::Not(inner)
        | DogwoodFormula::Formerly(_, inner)
        | DogwoodFormula::Previous(_, inner) => free_vars_formula(inner, out),
        DogwoodFormula::Exists(x, body) => {
            let mut inner = Vec::new();
            free_vars_formula(body, &mut inner);
            for v in inner {
                if v != *x {
                    out.push(v);
                }
            }
        }
        DogwoodFormula::Comparison { left, right, .. } => {
            free_vars_term(left, out);
            free_vars_term(right, out);
        }
    }
}

pub fn is_closed(f: &DogwoodFormula) -> bool {
    let mut free = Vec::new();
    free_vars_formula(f, &mut free);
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

fn term_scoped(bound: &[String], t: &Term) -> bool {
    match t {
        Term::Var(x) => bound.contains(x),
        Term::Lit(_) | Term::ContextField(_) | Term::ScopeField(_) => true,
        Term::Wildcard => false,
        Term::Array(items) => items.iter().all(|it| term_scoped(bound, it)),
        Term::Arith { left, right, .. } => term_scoped(bound, left) && term_scoped(bound, right),
        Term::Agg {
            kind,
            for_vars,
            body,
        } => {
            let sub_bound: Vec<String> = bound
                .iter()
                .filter(|x| !for_vars.contains(x))
                .cloned()
                .collect();
            let Some(cols) = row_flow(Mode::Rows, &sub_bound, body) else {
                return false;
            };
            let all_cols = for_vars.iter().all(|v| cols.contains(v));
            let agg_ok = match kind {
                crate::eval::Agg::Sum(col) => for_vars.contains(col),
                crate::eval::Agg::Count => true,
            };
            all_cols && agg_ok
        }
    }
}

pub fn row_flow(mode: Mode, bound: &[String], f: &DogwoodFormula) -> Option<Vec<String>> {
    match f {
        DogwoodFormula::Predicate(p) => {
            let valid_args = p.args.iter().all(|(_, term)| match term {
                Term::Var(_) | Term::Lit(_) | Term::Wildcard | Term::ContextField(_) | Term::ScopeField(_) => true,
                _ => false,
            });
            if valid_args {
                Some(exports_in(mode, pred_bound_vars(p)))
            } else {
                None
            }
        }
        DogwoodFormula::Tp(x) => Some(exports_in(mode, vec![x.clone()])),
        DogwoodFormula::And(l, r) => {
            let ls = row_flow(mode, bound, l)?;
            let mut scope = bound.to_vec();
            if let Some(p) = direct_predicate(l) {
                scope.extend(pred_bound_vars(p));
            } else {
                scope.extend(ls.iter().cloned());
            }
            let rs = row_flow(mode, &scope, r)?;
            let mut combined = ls;
            combined.extend(rs);
            Some(combined)
        }
        DogwoodFormula::Or(l, r) => {
            let ls = row_flow(mode, bound, l)?;
            let rs = row_flow(mode, bound, r)?;
            let mut set: BTreeSet<String> = ls.into_iter().collect();
            for v in rs {
                set.insert(v);
            }
            Some(set.into_iter().collect())
        }
        DogwoodFormula::Not(inner) => {
            let _ = row_flow(Mode::Bool, bound, inner)?;
            Some(Vec::new())
        }
        DogwoodFormula::Formerly(_, body) | DogwoodFormula::Previous(_, body) => {
            row_flow(mode, bound, body)
        }
        DogwoodFormula::Since(_, l, r) => {
            let rs = row_flow(mode, bound, r)?;
            let mut scope = bound.to_vec();
            scope.extend(rs.iter().cloned());
            let _ = row_flow(Mode::Bool, &scope, l)?;
            Some(rs)
        }
        DogwoodFormula::Exists(x, body) => {
            let sub_bound: Vec<String> =
                bound.iter().filter(|v| *v != x).cloned().collect();
            let cols = row_flow(Mode::Rows, &sub_bound, body)?;
            if cols.contains(x) {
                let remaining: Vec<String> =
                    cols.into_iter().filter(|v| v != x).collect();
                Some(exports_in(mode, remaining))
            } else {
                None
            }
        }
        DogwoodFormula::Comparison { op, left, right } => {
            if mode == Mode::Rows && *op == crate::eval::Cmp::Eq {
                let ux = bare_var(left).filter(|x| !bound.iter().any(|b| b == x));
                let uy = bare_var(right).filter(|y| !bound.iter().any(|b| b == y));
                match (ux, uy) {
                    (Some(x), None) => {
                        return if term_scoped(bound, right) {
                            Some(vec![x.to_string()])
                        } else {
                            None
                        };
                    }
                    (None, Some(y)) => {
                        return if term_scoped(bound, left) {
                            Some(vec![y.to_string()])
                        } else {
                            None
                        };
                    }
                    _ => {}
                }
            }
            if term_scoped(bound, left) && term_scoped(bound, right) {
                Some(Vec::new())
            } else {
                None
            }
        }
    }
}

pub fn certify_safe_fragment(f: &DogwoodFormula) -> Option<SafeFragment> {
    if is_closed(f)
        && row_flow(Mode::Bool, &[], f).is_some()
        && row_flow(Mode::Rows, &[], f).is_some()
    {
        Some(SafeFragment { formula: f.clone() })
    } else {
        None
    }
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
