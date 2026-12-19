//! CrvBlock7 compilation entrypoints (`compile_real`, `compile_int`, `lra_sql`, `nra_sql`, `lia_sql`)
//! and iterative lowering to DuckDB SQL CTE plans in `Reference` and `Optimized` modes.

use std::collections::HashMap;

use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IntArithAtom, IntFormula, IntPoly,
    Interval, Poly, RightBound, has_linear_ex_r_targets, has_no_bound_ex_z_tp,
    has_no_bound_real_lra_tp, has_no_bound_real_tp, is_linear_in_ex_z, is_no_ex_r, is_no_ex_z,
    rqc_collapse_core, rqc_collapse_core_with, rqc_collapse_lia_philly, rqc_collapse_lra_philly,
    separate_db_with,
};
use num_bigint::BigInt;
use num_rational::BigRational;

use crate::arith::{
    IntArithPlan, OptTraceStats, RealArithPlan, exact_rat_is_wf, hugeint_lit_big, plan_int_arith,
    plan_real_arith, render_int_atom, render_int_atom_with, render_int_tp, render_int_tp_with,
    render_int_var, render_real_atom, render_real_atom_with, render_real_tp, render_real_tp_with,
    render_real_var, render_within, scale_rat_exact,
};
use crate::ra::{RelSymbolTable, ctx_col_names, ctx_eq, plain_cols, qualified_cols};
use crate::{SqlCompileError, SqlPlanMode};

/// Compiled real-valued SQL program (`CRV.Relational.lraSQL` / `nraSQL`).
#[derive(Debug, Clone)]
pub struct RealSqlProgram {
    backend_kind: &'static str,
    sep_tp: bool,
    orig: CoreFormula,
    collapsed: CoreFormula,
    env: Vec<ExactRat>,
    rel_table: RelSymbolTable,
    intervals: Vec<Interval>,
    orig_past_horizon: Option<ExactRat>,
    orig_future_horizon: Option<ExactRat>,
    orig_is_past_only: bool,
    orig_event_guarded_adom: bool,
    orig_all_wf: bool,
}

/// Compiled integer-valued SQL program (`CRV.Relational.liaSQL`).
#[derive(Debug, Clone)]
pub struct IntSqlProgram {
    sep_tp: bool,
    orig: IntFormula,
    collapsed: IntFormula,
    env: Vec<ExactInt>,
    rel_table: RelSymbolTable,
    intervals: Vec<Interval>,
    orig_past_horizon: Option<ExactRat>,
    orig_future_horizon: Option<ExactRat>,
    orig_is_past_only: bool,
    orig_event_guarded_adom: bool,
    orig_all_wf: bool,
}

impl RealSqlProgram {
    pub fn backend_kind(&self) -> &'static str {
        self.backend_kind
    }

    pub fn sep_tp(&self) -> bool {
        self.sep_tp
    }

    pub fn collapsed_formula(&self) -> &CoreFormula {
        &self.collapsed
    }

    pub fn past_horizon(&self) -> Option<ExactRat> {
        self.orig_past_horizon.clone()
    }

    pub fn future_horizon(&self) -> Option<ExactRat> {
        self.orig_future_horizon.clone()
    }

    pub fn is_past_only(&self) -> bool {
        self.orig_is_past_only
    }

    pub fn event_guarded_adom(&self) -> bool {
        self.orig_event_guarded_adom
    }

    pub fn preview_sql(&self, mode: SqlPlanMode) -> String {
        let plan = plan_real_arith(&self.collapsed, &self.env, None, None);
        self.render_query(&plan, mode, None)
    }

    pub(crate) fn orig(&self) -> &CoreFormula {
        &self.orig
    }

    pub(crate) fn env(&self) -> &[ExactRat] {
        &self.env
    }

    pub(crate) fn rel_table(&self) -> &RelSymbolTable {
        &self.rel_table
    }

    pub(crate) fn intervals(&self) -> &[Interval] {
        &self.intervals
    }

    pub(crate) fn orig_all_wf(&self) -> bool {
        self.orig_all_wf
    }

    pub(crate) fn render_query(
        &self,
        arith_plan: &RealArithPlan,
        mode: SqlPlanMode,
        trace_stats: Option<&OptTraceStats>,
    ) -> String {
        let (ctes, root_cte) = self.render_steps(arith_plan, mode, trace_stats);
        let defs = ctes
            .into_iter()
            .map(|(n, q)| format!("{n} AS (\n  {q}\n)"))
            .collect::<Vec<_>>()
            .join(",\n");
        format!("WITH\n{defs}\nSELECT DISTINCT pos FROM {root_cte} ORDER BY pos")
    }

    pub(crate) fn render_steps(
        &self,
        arith_plan: &RealArithPlan,
        mode: SqlPlanMode,
        trace_stats: Option<&OptTraceStats>,
    ) -> (Vec<(String, String)>, String) {
        if matches!(mode, SqlPlanMode::Optimized) {
            if let Some(opt) = crate::opt_plan::try_emit_real_opt_plan(
                &self.orig,
                arith_plan,
                &self.rel_table,
                &self.intervals,
                trace_stats,
            ) {
                return opt;
            }
        }
        let s_ts_opt = match arith_plan {
            RealArithPlan::ScaledHugeInt { s_ts, .. } => Some(*s_ts),
            RealArithPlan::ExactBigArith { .. } => None,
        };
        let mut ctx = SqlEmitter::new(mode, s_ts_opt, &self.rel_table, &self.intervals);
        let root_cte = ctx.emit_real(&self.collapsed, arith_plan);
        (ctx.ctes, root_cte)
    }
}

impl IntSqlProgram {
    pub fn sep_tp(&self) -> bool {
        self.sep_tp
    }

    pub fn collapsed_formula(&self) -> &IntFormula {
        &self.collapsed
    }

    pub fn past_horizon(&self) -> Option<ExactRat> {
        self.orig_past_horizon.clone()
    }

    pub fn future_horizon(&self) -> Option<ExactRat> {
        self.orig_future_horizon.clone()
    }

    pub fn is_past_only(&self) -> bool {
        self.orig_is_past_only
    }

    pub fn event_guarded_adom(&self) -> bool {
        self.orig_event_guarded_adom
    }

    pub fn preview_sql(&self, mode: SqlPlanMode) -> String {
        let plan = plan_int_arith(&self.collapsed, &self.env, None, None);
        self.render_query(&plan, mode, None)
    }

    pub(crate) fn orig(&self) -> &IntFormula {
        &self.orig
    }

    pub(crate) fn env(&self) -> &[ExactInt] {
        &self.env
    }

    pub(crate) fn rel_table(&self) -> &RelSymbolTable {
        &self.rel_table
    }

    pub(crate) fn intervals(&self) -> &[Interval] {
        &self.intervals
    }

    pub(crate) fn orig_all_wf(&self) -> bool {
        self.orig_all_wf
    }

    pub(crate) fn render_query(
        &self,
        arith_plan: &IntArithPlan,
        mode: SqlPlanMode,
        trace_stats: Option<&OptTraceStats>,
    ) -> String {
        let (ctes, root_cte) = self.render_steps(arith_plan, mode, trace_stats);
        let defs = ctes
            .into_iter()
            .map(|(n, q)| format!("{n} AS (\n  {q}\n)"))
            .collect::<Vec<_>>()
            .join(",\n");
        format!("WITH\n{defs}\nSELECT DISTINCT pos FROM {root_cte} ORDER BY pos")
    }

    pub(crate) fn render_steps(
        &self,
        arith_plan: &IntArithPlan,
        mode: SqlPlanMode,
        trace_stats: Option<&OptTraceStats>,
    ) -> (Vec<(String, String)>, String) {
        if matches!(mode, SqlPlanMode::Optimized) {
            if let Some(opt) = crate::opt_plan::try_emit_int_opt_plan(
                &self.orig,
                arith_plan,
                &self.rel_table,
                &self.intervals,
                trace_stats,
            ) {
                return opt;
            }
        }
        let s_ts_opt = match arith_plan {
            IntArithPlan::ScaledHugeInt { s_ts, .. } => Some(*s_ts),
            IntArithPlan::ExactBigArith { .. } => None,
        };
        let mut ctx = SqlEmitter::new(mode, s_ts_opt, &self.rel_table, &self.intervals);
        let root_cte = ctx.emit_int(&self.collapsed, arith_plan);
        (ctx.ctes, root_cte)
    }
}

fn validate_core_inputs(p: &CoreFormula, env: &[ExactRat]) -> Result<(), SqlCompileError> {
    if !p.all_intervals_well_formed() || !p.all_rats_wf() {
        return Err(SqlCompileError::MalformedFormula(
            "interval or rational constant is not well-formed".to_owned(),
        ));
    }
    if env.iter().any(|e| !exact_rat_is_wf(e)) {
        return Err(SqlCompileError::MalformedEnv(
            "environment contains non-well-formed rational (den <= 0)".to_owned(),
        ));
    }
    let required = p.min_env_len();
    if env.len() < required {
        return Err(SqlCompileError::ShortEnv {
            required,
            provided: env.len(),
        });
    }
    Ok(())
}

fn validate_int_inputs(p: &IntFormula, env: &[ExactInt]) -> Result<(), SqlCompileError> {
    if !p.all_intervals_well_formed() {
        return Err(SqlCompileError::MalformedFormula(
            "interval is not well-formed".to_owned(),
        ));
    }
    if !p.all_moduli_valid() {
        return Err(SqlCompileError::MalformedFormula(
            "congruence modulus must be strictly positive".to_owned(),
        ));
    }
    let required = p.min_env_len();
    if env.len() < required {
        return Err(SqlCompileError::ShortEnv {
            required,
            provided: env.len(),
        });
    }
    Ok(())
}

/// Checked default-mode real compiler (`CRV.Relational.compileReal`).
/// Returns `Ok(None)` when outside the accepted default-mode fragment, NEVER `false`.
pub fn compile_real(
    p: &CoreFormula,
    env: &[ExactRat],
) -> Result<Option<RealSqlProgram>, SqlCompileError> {
    validate_core_inputs(p, env)?;
    if has_linear_ex_r_targets(p) && has_no_bound_real_lra_tp(p) {
        lra_sql(false, p, env).map(Some)
    } else if has_no_bound_real_tp(p) {
        nra_sql(false, p, env).map(Some)
    } else {
        Ok(None)
    }
}

/// Checked default-mode integer compiler (`CRV.Relational.compileInt`).
/// Returns `Ok(None)` when outside the accepted default-mode fragment, NEVER `false`.
pub fn compile_int(
    p: &IntFormula,
    env: &[ExactInt],
) -> Result<Option<IntSqlProgram>, SqlCompileError> {
    validate_int_inputs(p, env)?;
    if is_linear_in_ex_z(p) && has_no_bound_ex_z_tp(p) {
        lia_sql(false, p, env).map(Some)
    } else {
        Ok(None)
    }
}

/// Explicit LRA Philly RQC SQL compiler (`CRV.Relational.lraSQL`).
pub fn lra_sql(
    sep_tp: bool,
    p: &CoreFormula,
    env: &[ExactRat],
) -> Result<RealSqlProgram, SqlCompileError> {
    validate_core_inputs(p, env)?;
    let collapsed = rqc_collapse_lra_philly(sep_tp, p)
        .map_err(|e| SqlCompileError::CollapseError(e.to_string()))?;
    if !is_no_ex_r(&collapsed) {
        return Err(SqlCompileError::CollapseError(
            "LRA collapse left residual ExR quantifier".to_owned(),
        ));
    }
    build_real_program("lra", sep_tp, p, collapsed, env)
}

/// Explicit NRA RQC SQL compiler (`CRV.Relational.nraSQL`).
pub fn nra_sql(
    sep_tp: bool,
    p: &CoreFormula,
    env: &[ExactRat],
) -> Result<RealSqlProgram, SqlCompileError> {
    validate_core_inputs(p, env)?;
    let collapsed = if !sep_tp || has_no_bound_real_tp(p) {
        rqc_collapse_core_with(sep_tp, p, None)
            .map_err(|e| SqlCompileError::CollapseError(e.to_string()))?
            .try_into_formula()
            .map_err(|e| SqlCompileError::CollapseError(e.to_string()))?
    } else {
        // Trace-independent `sep_tp = true` NRA collapse: separate `Tp(target_var)`
        // into `ExAdom(0 = target + 1 ∧ Tp(0))` before invoking `rqc_collapse_core`
        // bottom-up, matching `elim_one_exr(true, body)` in `crv-core`. Execution
        // still enforces `trace_times_in_data_domain(trace)` because `prog.sep_tp == true`.
        collapse_nra_sep_tp_bottom_up(p)?
    };
    if !is_no_ex_r(&collapsed) {
        return Err(SqlCompileError::CollapseError(
            "NRA collapse left residual ExR quantifier".to_owned(),
        ));
    }
    build_real_program("nra", sep_tp, p, collapsed, env)
}

fn collapse_nra_sep_tp_bottom_up(f: &CoreFormula) -> Result<CoreFormula, SqlCompileError> {
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitNeg,
        ExitConj,
        ExitDisj,
        ExitPrev(Interval),
        ExitOnce(Interval),
        ExitSince(Interval),
        ExitNext(Interval),
        ExitEventually(Interval),
        ExitUntil(Interval),
        ExitExAdom,
        ExitExR,
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<CoreFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                CoreFormula::Atom(a) => vals.push(CoreFormula::Atom(a.clone())),
                CoreFormula::Rel { rel, args } => vals.push(CoreFormula::Rel {
                    rel: rel.clone(),
                    args: args.clone(),
                }),
                CoreFormula::Tp(v) => vals.push(CoreFormula::Tp(*v)),
                CoreFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Prev(i, p) => {
                    ops.push(Op::ExitPrev(i.clone()));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Once(i, p) => {
                    ops.push(Op::ExitOnce(i.clone()));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Since(i, p, q) => {
                    ops.push(Op::ExitSince(i.clone()));
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Next(i, p) => {
                    ops.push(Op::ExitNext(i.clone()));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Eventually(i, p) => {
                    ops.push(Op::ExitEventually(i.clone()));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Until(i, p, q) => {
                    ops.push(Op::ExitUntil(i.clone()));
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::ExAdom(p) => {
                    ops.push(Op::ExitExAdom);
                    ops.push(Op::Enter(p));
                }
                CoreFormula::ExR(p) => {
                    ops.push(Op::ExitExR);
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Neg(Box::new(p)));
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Conj(Box::new(p), Box::new(q)));
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Disj(Box::new(p), Box::new(q)));
            }
            Op::ExitPrev(i) => {
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Prev(i, Box::new(p)));
            }
            Op::ExitOnce(i) => {
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Once(i, Box::new(p)));
            }
            Op::ExitSince(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Since(i, Box::new(p), Box::new(q)));
            }
            Op::ExitNext(i) => {
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Next(i, Box::new(p)));
            }
            Op::ExitEventually(i) => {
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Eventually(i, Box::new(p)));
            }
            Op::ExitUntil(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Until(i, Box::new(p), Box::new(q)));
            }
            Op::ExitExAdom => {
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::ExAdom(Box::new(p)));
            }
            Op::ExitExR => {
                let body = vals.pop().unwrap();
                let separated = separate_db_with(true, 0, &body)
                    .map_err(|e| SqlCompileError::CollapseError(e.to_string()))?;
                let wrapped = CoreFormula::ExR(Box::new(separated));
                let collapsed = rqc_collapse_core(&wrapped)
                    .map_err(|e| SqlCompileError::CollapseError(e.to_string()))?
                    .try_into_formula()
                    .map_err(|e| SqlCompileError::CollapseError(e.to_string()))?;
                vals.push(collapsed);
            }
        }
    }
    Ok(vals.pop().unwrap())
}

/// Explicit LIA Philly RQC SQL compiler (`CRV.Relational.liaSQL`).
pub fn lia_sql(
    sep_tp: bool,
    p: &IntFormula,
    env: &[ExactInt],
) -> Result<IntSqlProgram, SqlCompileError> {
    validate_int_inputs(p, env)?;
    let collapsed = rqc_collapse_lia_philly(sep_tp, p)
        .map_err(|e| SqlCompileError::CollapseError(e.to_string()))?;
    if !is_no_ex_z(&collapsed) {
        return Err(SqlCompileError::CollapseError(
            "LIA collapse left residual ExZ quantifier".to_owned(),
        ));
    }
    let simplified = simplify_int_constants(&collapsed);
    let h = p.horizon();
    let mut rel_table = RelSymbolTable::from_int_formula(&simplified);
    rel_table.extend_from_int_formula(p);
    let mut intervals = collect_int_intervals(&simplified);
    for iv in collect_int_intervals(p) {
        push_unique_interval(&mut intervals, &iv);
    }
    Ok(IntSqlProgram {
        sep_tp,
        orig: p.clone(),
        collapsed: simplified,
        env: env.to_vec(),
        rel_table,
        intervals,
        orig_past_horizon: h.past,
        orig_future_horizon: h.future,
        orig_is_past_only: p.is_past_only(),
        orig_event_guarded_adom: p.event_guarded_adom(),
        orig_all_wf: p.all_intervals_well_formed(),
    })
}

fn build_real_program(
    backend_kind: &'static str,
    sep_tp: bool,
    orig: &CoreFormula,
    collapsed: CoreFormula,
    env: &[ExactRat],
) -> Result<RealSqlProgram, SqlCompileError> {
    let simplified = simplify_real_constants(&collapsed);
    let h = orig.horizon();
    let mut rel_table = RelSymbolTable::from_core_formula(&simplified);
    rel_table.extend_from_core_formula(orig);
    let mut intervals = collect_real_intervals(&simplified);
    for iv in collect_real_intervals(orig) {
        push_unique_interval(&mut intervals, &iv);
    }
    Ok(RealSqlProgram {
        backend_kind,
        sep_tp,
        orig: orig.clone(),
        collapsed: simplified,
        env: env.to_vec(),
        rel_table,
        intervals,
        orig_past_horizon: h.past,
        orig_future_horizon: h.future,
        orig_is_past_only: orig.is_past_only(),
        orig_event_guarded_adom: orig.event_guarded_adom(),
        orig_all_wf: orig.all_intervals_well_formed() && orig.all_rats_wf(),
    })
}

fn eval_const_real_poly(poly: &Poly) -> Option<BigRational> {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd,
        ExitSub,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(poly)];
    let mut vals: Vec<BigRational> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(q) => vals.push(q.to_big_rational()),
                Poly::Var(_) => return None,
                Poly::Add(a, b) => {
                    ops.push(Op::ExitAdd);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Sub(a, b) => {
                    ops.push(Op::ExitSub);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Mul(a, b) => {
                    ops.push(Op::ExitMul);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitAdd => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a + b);
            }
            Op::ExitSub => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a - b);
            }
            Op::ExitMul => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a * b);
            }
        }
    }
    vals.pop()
}

fn eval_const_real_atom(atom: &ArithAtom) -> Option<bool> {
    let lhs = eval_const_real_poly(&atom.lhs)?;
    let rhs = eval_const_real_poly(&atom.rhs)?;
    Some(crate::arith::eval_cmp_op(atom.op, &lhs, &rhs))
}

fn eval_const_int_poly(poly: &IntPoly) -> Option<BigInt> {
    enum Op<'a> {
        Enter(&'a IntPoly),
        ExitAdd,
        ExitSub,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(poly)];
    let mut vals: Vec<BigInt> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntPoly::Const(c) => vals.push(c.to_bigint()),
                IntPoly::Var(_) => return None,
                IntPoly::Add(a, b) => {
                    ops.push(Op::ExitAdd);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Sub(a, b) => {
                    ops.push(Op::ExitSub);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntPoly::Mul(a, b) => {
                    ops.push(Op::ExitMul);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitAdd => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a + b);
            }
            Op::ExitSub => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a - b);
            }
            Op::ExitMul => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(a * b);
            }
        }
    }
    vals.pop()
}

fn eval_const_int_atom(atom: &IntArithAtom) -> Option<bool> {
    match atom {
        IntArithAtom::Cmp { op, lhs, rhs } => {
            let l = eval_const_int_poly(lhs)?;
            let r = eval_const_int_poly(rhs)?;
            Some(crate::arith::eval_cmp_op_int(*op, &l, &r))
        }
        IntArithAtom::Congr { expr, modulus, rem } => {
            if *modulus == 0 {
                return None;
            }
            let e = eval_const_int_poly(expr)?;
            let m = BigInt::from(*modulus);
            let mut r1 = e % &m;
            if r1 < BigInt::from(0) {
                r1 += &m;
            }
            let mut r2 = rem.to_bigint() % &m;
            if r2 < BigInt::from(0) {
                r2 += &m;
            }
            Some(r1 == r2)
        }
    }
}

fn real_const_formula(b: bool) -> CoreFormula {
    CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Const(ExactRat::zero()),
        Poly::Const(if b { ExactRat::zero() } else { ExactRat::one() }),
    ))
}

fn int_const_formula(b: bool) -> IntFormula {
    IntFormula::Atom(IntArithAtom::cmp(
        CmpOp::Eq,
        IntPoly::Const(ExactInt::zero()),
        IntPoly::Const(if b { ExactInt::zero() } else { ExactInt::one() }),
    ))
}

fn real_as_const(f: &CoreFormula) -> Option<bool> {
    match f {
        CoreFormula::Atom(a) => eval_const_real_atom(a),
        _ => None,
    }
}

fn int_as_const(f: &IntFormula) -> Option<bool> {
    match f {
        IntFormula::Atom(a) => eval_const_int_atom(a),
        _ => None,
    }
}

/// Sound iterative boolean-constant folding of synthetic `0 = 1` / `1 = 1` branches
/// emitted by upstream RQC collapse. Never folds `ExAdom(True)` (unsound on empty `adom`).
fn simplify_real_constants(f: &CoreFormula) -> CoreFormula {
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitNeg,
        ExitConj,
        ExitDisj,
        ExitPrev(&'a Interval),
        ExitNext(&'a Interval),
        ExitOnce(&'a Interval),
        ExitEventually(&'a Interval),
        ExitSince(&'a Interval),
        ExitUntil(&'a Interval),
        ExitExAdom,
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<CoreFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                CoreFormula::Atom(a) => match eval_const_real_atom(a) {
                    Some(b) => vals.push(real_const_formula(b)),
                    None => vals.push(CoreFormula::Atom(a.clone())),
                },
                CoreFormula::Rel { rel, args } => vals.push(CoreFormula::Rel {
                    rel: rel.clone(),
                    args: args.clone(),
                }),
                CoreFormula::Tp(v) => vals.push(CoreFormula::Tp(*v)),
                CoreFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Prev(i, p) => {
                    ops.push(Op::ExitPrev(i));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Next(i, p) => {
                    ops.push(Op::ExitNext(i));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Once(i, p) => {
                    ops.push(Op::ExitOnce(i));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Eventually(i, p) => {
                    ops.push(Op::ExitEventually(i));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Since(i, p, q) => {
                    ops.push(Op::ExitSince(i));
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Until(i, p, q) => {
                    ops.push(Op::ExitUntil(i));
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::ExAdom(p) => {
                    ops.push(Op::ExitExAdom);
                    ops.push(Op::Enter(p));
                }
                CoreFormula::ExR(p) => vals.push(CoreFormula::ExR(p.clone())),
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                match real_as_const(&p) {
                    Some(b) => vals.push(real_const_formula(!b)),
                    None => vals.push(CoreFormula::Neg(Box::new(p))),
                }
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                match (real_as_const(&p), real_as_const(&q)) {
                    (Some(false), _) | (_, Some(false)) => vals.push(real_const_formula(false)),
                    (Some(true), _) => vals.push(q),
                    (_, Some(true)) => vals.push(p),
                    _ => vals.push(CoreFormula::Conj(Box::new(p), Box::new(q))),
                }
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                match (real_as_const(&p), real_as_const(&q)) {
                    (Some(true), _) | (_, Some(true)) => vals.push(real_const_formula(true)),
                    (Some(false), _) => vals.push(q),
                    (_, Some(false)) => vals.push(p),
                    _ => vals.push(CoreFormula::Disj(Box::new(p), Box::new(q))),
                }
            }
            Op::ExitPrev(i) => {
                let p = vals.pop().unwrap();
                if real_as_const(&p) == Some(false) {
                    vals.push(real_const_formula(false));
                } else {
                    vals.push(CoreFormula::Prev(i.clone(), Box::new(p)));
                }
            }
            Op::ExitNext(i) => {
                let p = vals.pop().unwrap();
                if real_as_const(&p) == Some(false) {
                    vals.push(real_const_formula(false));
                } else {
                    vals.push(CoreFormula::Next(i.clone(), Box::new(p)));
                }
            }
            Op::ExitOnce(i) => {
                let p = vals.pop().unwrap();
                if real_as_const(&p) == Some(false) {
                    vals.push(real_const_formula(false));
                } else {
                    vals.push(CoreFormula::Once(i.clone(), Box::new(p)));
                }
            }
            Op::ExitEventually(i) => {
                let p = vals.pop().unwrap();
                if real_as_const(&p) == Some(false) {
                    vals.push(real_const_formula(false));
                } else {
                    vals.push(CoreFormula::Eventually(i.clone(), Box::new(p)));
                }
            }
            Op::ExitSince(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                if real_as_const(&q) == Some(false) {
                    vals.push(real_const_formula(false));
                } else {
                    vals.push(CoreFormula::Since(i.clone(), Box::new(p), Box::new(q)));
                }
            }
            Op::ExitUntil(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                if real_as_const(&q) == Some(false) {
                    vals.push(real_const_formula(false));
                } else {
                    vals.push(CoreFormula::Until(i.clone(), Box::new(p), Box::new(q)));
                }
            }
            Op::ExitExAdom => {
                let p = vals.pop().unwrap();
                if real_as_const(&p) == Some(false) {
                    vals.push(real_const_formula(false));
                } else {
                    vals.push(CoreFormula::ExAdom(Box::new(p)));
                }
            }
        }
    }
    vals.pop().unwrap()
}

fn simplify_int_constants(f: &IntFormula) -> IntFormula {
    enum Op<'a> {
        Enter(&'a IntFormula),
        ExitNeg,
        ExitConj,
        ExitDisj,
        ExitPrev(&'a Interval),
        ExitNext(&'a Interval),
        ExitOnce(&'a Interval),
        ExitEventually(&'a Interval),
        ExitSince(&'a Interval),
        ExitUntil(&'a Interval),
        ExitExAdom,
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<IntFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntFormula::Atom(a) => match eval_const_int_atom(a) {
                    Some(b) => vals.push(int_const_formula(b)),
                    None => vals.push(IntFormula::Atom(a.clone())),
                },
                IntFormula::Rel { rel, args } => vals.push(IntFormula::Rel {
                    rel: rel.clone(),
                    args: args.clone(),
                }),
                IntFormula::Tp(v) => vals.push(IntFormula::Tp(*v)),
                IntFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                IntFormula::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Prev(i, p) => {
                    ops.push(Op::ExitPrev(i));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Next(i, p) => {
                    ops.push(Op::ExitNext(i));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Once(i, p) => {
                    ops.push(Op::ExitOnce(i));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Eventually(i, p) => {
                    ops.push(Op::ExitEventually(i));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Since(i, p, q) => {
                    ops.push(Op::ExitSince(i));
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Until(i, p, q) => {
                    ops.push(Op::ExitUntil(i));
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                IntFormula::ExAdom(p) => {
                    ops.push(Op::ExitExAdom);
                    ops.push(Op::Enter(p));
                }
                IntFormula::ExZ(p) => vals.push(IntFormula::ExZ(p.clone())),
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                match int_as_const(&p) {
                    Some(b) => vals.push(int_const_formula(!b)),
                    None => vals.push(IntFormula::Neg(Box::new(p))),
                }
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                match (int_as_const(&p), int_as_const(&q)) {
                    (Some(false), _) | (_, Some(false)) => vals.push(int_const_formula(false)),
                    (Some(true), _) => vals.push(q),
                    (_, Some(true)) => vals.push(p),
                    _ => vals.push(IntFormula::Conj(Box::new(p), Box::new(q))),
                }
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                match (int_as_const(&p), int_as_const(&q)) {
                    (Some(true), _) | (_, Some(true)) => vals.push(int_const_formula(true)),
                    (Some(false), _) => vals.push(q),
                    (_, Some(false)) => vals.push(p),
                    _ => vals.push(IntFormula::Disj(Box::new(p), Box::new(q))),
                }
            }
            Op::ExitPrev(i) => {
                let p = vals.pop().unwrap();
                if int_as_const(&p) == Some(false) {
                    vals.push(int_const_formula(false));
                } else {
                    vals.push(IntFormula::Prev(i.clone(), Box::new(p)));
                }
            }
            Op::ExitNext(i) => {
                let p = vals.pop().unwrap();
                if int_as_const(&p) == Some(false) {
                    vals.push(int_const_formula(false));
                } else {
                    vals.push(IntFormula::Next(i.clone(), Box::new(p)));
                }
            }
            Op::ExitOnce(i) => {
                let p = vals.pop().unwrap();
                if int_as_const(&p) == Some(false) {
                    vals.push(int_const_formula(false));
                } else {
                    vals.push(IntFormula::Once(i.clone(), Box::new(p)));
                }
            }
            Op::ExitEventually(i) => {
                let p = vals.pop().unwrap();
                if int_as_const(&p) == Some(false) {
                    vals.push(int_const_formula(false));
                } else {
                    vals.push(IntFormula::Eventually(i.clone(), Box::new(p)));
                }
            }
            Op::ExitSince(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                if int_as_const(&q) == Some(false) {
                    vals.push(int_const_formula(false));
                } else {
                    vals.push(IntFormula::Since(i.clone(), Box::new(p), Box::new(q)));
                }
            }
            Op::ExitUntil(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                if int_as_const(&q) == Some(false) {
                    vals.push(int_const_formula(false));
                } else {
                    vals.push(IntFormula::Until(i.clone(), Box::new(p), Box::new(q)));
                }
            }
            Op::ExitExAdom => {
                let p = vals.pop().unwrap();
                if int_as_const(&p) == Some(false) {
                    vals.push(int_const_formula(false));
                } else {
                    vals.push(IntFormula::ExAdom(Box::new(p)));
                }
            }
        }
    }
    vals.pop().unwrap()
}

fn push_unique_interval(out: &mut Vec<Interval>, i: &Interval) {
    if !out.iter().any(|existing| existing == i) {
        out.push(i.clone());
    }
}

fn collect_real_intervals(f: &CoreFormula) -> Vec<Interval> {
    let mut out = Vec::new();
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => stack.push(p),
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            CoreFormula::Prev(i, p)
            | CoreFormula::Once(i, p)
            | CoreFormula::Next(i, p)
            | CoreFormula::Eventually(i, p) => {
                push_unique_interval(&mut out, i);
                stack.push(p);
            }
            CoreFormula::Since(i, p, q) | CoreFormula::Until(i, p, q) => {
                push_unique_interval(&mut out, i);
                stack.push(q);
                stack.push(p);
            }
        }
    }
    out
}

fn collect_int_intervals(f: &IntFormula) -> Vec<Interval> {
    let mut out = Vec::new();
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
            IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => stack.push(p),
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            IntFormula::Prev(i, p)
            | IntFormula::Once(i, p)
            | IntFormula::Next(i, p)
            | IntFormula::Eventually(i, p) => {
                push_unique_interval(&mut out, i);
                stack.push(p);
            }
            IntFormula::Since(i, p, q) | IntFormula::Until(i, p, q) => {
                push_unique_interval(&mut out, i);
                stack.push(q);
                stack.push(p);
            }
        }
    }
    out
}

enum AtomRef<'a> {
    Real(&'a ArithAtom, &'a RealArithPlan),
    Int(&'a IntArithAtom, &'a IntArithPlan),
}

enum TpRef<'a> {
    Real(usize, &'a RealArithPlan),
    Int(usize, &'a IntArithPlan),
}

enum VarRef<'a> {
    Real(usize, &'a RealArithPlan),
    Int(usize, &'a IntArithPlan),
}

struct SqlEmitter<'a> {
    mode: SqlPlanMode,
    s_ts_opt: Option<i128>,
    rel_table: &'a RelSymbolTable,
    intervals: &'a [Interval],
    ctes: Vec<(String, String)>,
    ctx_by_depth: HashMap<usize, String>,
    ticks_bounds_emitted: HashMap<usize, String>,
    ticks_lo_emitted: bool,
    ticks_hi_emitted: bool,
    next_id: usize,
}

impl<'a> SqlEmitter<'a> {
    fn new(
        mode: SqlPlanMode,
        s_ts_opt: Option<i128>,
        rel_table: &'a RelSymbolTable,
        intervals: &'a [Interval],
    ) -> Self {
        let mut ctx_by_depth = HashMap::new();
        let root_ctx = "ctx_0".to_owned();
        ctx_by_depth.insert(0, root_ctx.clone());
        let ctes = vec![(root_ctx, "SELECT _seed FROM seed".to_owned())];
        Self {
            mode,
            s_ts_opt,
            rel_table,
            intervals,
            ctes,
            ctx_by_depth,
            ticks_bounds_emitted: HashMap::new(),
            ticks_lo_emitted: false,
            ticks_hi_emitted: false,
            next_id: 0,
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("{prefix}_{id}")
    }

    fn push_cte(&mut self, name: String, sql: String) -> String {
        self.ctes.push((name.clone(), sql));
        name
    }

    fn interval_id(&self, interval: &Interval) -> usize {
        self.intervals
            .iter()
            .position(|existing| existing == interval)
            .expect("interval collected during compilation")
    }

    fn ensure_ctx(&mut self, depth: usize) -> String {
        if let Some(name) = self.ctx_by_depth.get(&depth) {
            return name.clone();
        }
        let parent = self.ensure_ctx(depth - 1);
        let pcols = ctx_col_names(depth - 1);
        let select_cols = qualified_cols("p", &pcols);
        let name = format!("ctx_{depth}");
        let sql = format!(
            "SELECT DISTINCT {select_cols}, a.val AS c_{} FROM {parent} p CROSS JOIN adom a",
            depth - 1
        );
        self.ctx_by_depth.insert(depth, name.clone());
        self.push_cte(name, sql)
    }

    fn ensure_ticks_lo(&mut self) -> &'static str {
        if !self.ticks_lo_emitted {
            self.ticks_lo_emitted = true;
            self.ctes.push((
                "ticks_lo".to_owned(),
                "SELECT ts, MIN(pos) AS min_pos FROM ticks GROUP BY ts".to_owned(),
            ));
        }
        "ticks_lo"
    }

    fn ensure_ticks_hi(&mut self) -> &'static str {
        if !self.ticks_hi_emitted {
            self.ticks_hi_emitted = true;
            self.ctes.push((
                "ticks_hi".to_owned(),
                "SELECT ts, MAX(pos) AS max_pos FROM ticks GROUP BY ts".to_owned(),
            ));
        }
        "ticks_hi"
    }

    /// Ensure a tick-level window-bound CTE `tb_<iid>(pos, s_lo, s_hi, u_lo, u_hi)` exists
    /// for `Optimized` mode. In `ScaledHugeInt`, builds pure-SQL `ASOF JOIN` over `ticks`;
    /// in `ExactBigArith`, reads the preloaded clock-only table `win_<iid>`.
    fn ensure_tick_bounds(&mut self, interval: &Interval) -> String {
        let iid = self.interval_id(interval);
        if let Some(name) = self.ticks_bounds_emitted.get(&iid) {
            return name.clone();
        }
        let Some(s_ts) = self.s_ts_opt else {
            let name = format!("win_{iid}");
            self.ticks_bounds_emitted.insert(iid, name.clone());
            return name;
        };

        let s_big = BigInt::from(s_ts);
        let l_scaled = scale_rat_exact(&interval.left, &s_big).expect("certified s_ts");
        let left_zero_closed = interval.left.is_zero() && !interval.left_open;

        let mut joins = String::new();
        let s_lo_expr = if left_zero_closed {
            "tj.pos".to_owned()
        } else {
            let tlo = self.ensure_ticks_lo();
            let op = if interval.left_open { "<" } else { "<=" };
            joins.push_str(&format!(
                " ASOF LEFT JOIN {tlo} slo ON (tj.ts + {}) {op} slo.ts",
                hugeint_lit_big(&l_scaled)
            ));
            "COALESCE(slo.min_pos, -1)".to_owned()
        };

        let s_hi_expr = match &interval.right {
            RightBound::Infinite => "(SELECT MAX(pos) FROM ticks)".to_owned(),
            RightBound::Finite(u) => {
                let u_scaled = scale_rat_exact(u, &s_big).expect("certified s_ts");
                let thi = self.ensure_ticks_hi();
                let op = if interval.right_open { ">" } else { ">=" };
                joins.push_str(&format!(
                    " ASOF LEFT JOIN {thi} shi ON (tj.ts + {}) {op} shi.ts",
                    hugeint_lit_big(&u_scaled)
                ));
                "COALESCE(shi.max_pos, -1)".to_owned()
            }
        };

        let u_hi_expr = if left_zero_closed {
            "tj.pos".to_owned()
        } else {
            let thi = self.ensure_ticks_hi();
            let op = if interval.left_open { ">" } else { ">=" };
            joins.push_str(&format!(
                " ASOF LEFT JOIN {thi} uhi ON (tj.ts - {}) {op} uhi.ts",
                hugeint_lit_big(&l_scaled)
            ));
            "COALESCE(uhi.max_pos, -1)".to_owned()
        };

        let u_lo_expr = match &interval.right {
            RightBound::Infinite => "(SELECT MIN(pos) FROM ticks)".to_owned(),
            RightBound::Finite(u) => {
                let u_scaled = scale_rat_exact(u, &s_big).expect("certified s_ts");
                let tlo = self.ensure_ticks_lo();
                let op = if interval.right_open { "<" } else { "<=" };
                joins.push_str(&format!(
                    " ASOF LEFT JOIN {tlo} ulo ON (tj.ts - {}) {op} ulo.ts",
                    hugeint_lit_big(&u_scaled)
                ));
                "COALESCE(ulo.min_pos, -1)".to_owned()
            }
        };

        let name = format!("tb_{iid}");
        let sql = format!(
            "SELECT tj.pos AS pos, {s_lo_expr} AS s_lo, {s_hi_expr} AS s_hi, \
             {u_lo_expr} AS u_lo, {u_hi_expr} AS u_hi FROM ticks tj{joins}"
        );
        self.ticks_bounds_emitted.insert(iid, name.clone());
        self.push_cte(name, sql)
    }

    fn emit_atom(&mut self, depth: usize, atom: AtomRef<'_>) -> String {
        let ctx = self.ensure_ctx(depth);
        let cols = ctx_col_names(depth);
        let sel = qualified_cols("c", &cols);
        let pred = match atom {
            AtomRef::Real(a, plan) => render_real_atom(a, plan, "c", depth),
            AtomRef::Int(a, plan) => render_int_atom(a, plan, "c", depth),
        };
        let name = self.fresh("h");
        self.push_cte(
            name,
            format!("SELECT DISTINCT {sel}, t.pos FROM {ctx} c CROSS JOIN ticks t WHERE {pred}"),
        )
    }

    fn emit_tp(&mut self, depth: usize, tp: TpRef<'_>) -> String {
        let ctx = self.ensure_ctx(depth);
        let cols = ctx_col_names(depth);
        let sel = qualified_cols("c", &cols);
        let pred = match tp {
            TpRef::Real(v, plan) => render_real_tp(v, plan, "c", "t", depth),
            TpRef::Int(v, plan) => render_int_tp(v, plan, "c", "t", depth),
        };
        let name = self.fresh("h");
        self.push_cte(
            name,
            format!("SELECT DISTINCT {sel}, t.pos FROM {ctx} c CROSS JOIN ticks t WHERE {pred}"),
        )
    }

    fn emit_rel(&mut self, depth: usize, rel: &str, args: Vec<VarRef<'_>>) -> String {
        let ctx = self.ensure_ctx(depth);
        let cols = ctx_col_names(depth);
        let sel = qualified_cols("c", &cols);
        let tid = self
            .rel_table
            .id_of(rel, args.len())
            .expect("relation interned");
        let tbl = RelSymbolTable::table_name(tid);
        let mut conds = Vec::with_capacity(args.len());
        for (k, vr) in args.into_iter().enumerate() {
            let rhs = match vr {
                VarRef::Real(v, plan) => crate::arith::render_real_var(plan, "c", v, depth),
                VarRef::Int(v, plan) => crate::arith::render_int_var(plan, "c", v, depth),
            };
            conds.push(format!("f.a_{k} = {rhs}"));
        }
        let sql = if conds.is_empty() {
            format!("SELECT DISTINCT {sel}, f.pos FROM {ctx} c CROSS JOIN {tbl} f")
        } else {
            format!(
                "SELECT DISTINCT {sel}, f.pos FROM {ctx} c JOIN {tbl} f ON {}",
                conds.join(" AND ")
            )
        };
        let name = self.fresh("h");
        self.push_cte(name, sql)
    }

    fn emit_neg(&mut self, depth: usize, p_cte: &str) -> String {
        let ctx = self.ensure_ctx(depth);
        let cols = ctx_col_names(depth);
        let sel_c = qualified_cols("c", &cols);
        let sel_p = plain_cols(&cols);
        let name = self.fresh("h");
        self.push_cte(
            name,
            format!(
                "SELECT {sel_c}, t.pos FROM {ctx} c CROSS JOIN ticks t \
                 EXCEPT SELECT {sel_p}, pos FROM {p_cte}"
            ),
        )
    }

    fn emit_conj(&mut self, depth: usize, p_cte: &str, q_cte: &str) -> String {
        let cols = ctx_col_names(depth);
        let sel = plain_cols(&cols);
        let name = self.fresh("h");
        self.push_cte(
            name,
            format!(
                "SELECT {sel}, pos FROM {p_cte} INTERSECT SELECT {sel}, pos FROM {q_cte}"
            ),
        )
    }

    fn emit_disj(&mut self, depth: usize, p_cte: &str, q_cte: &str) -> String {
        let cols = ctx_col_names(depth);
        let sel = plain_cols(&cols);
        let name = self.fresh("h");
        self.push_cte(
            name,
            format!("SELECT {sel}, pos FROM {p_cte} UNION SELECT {sel}, pos FROM {q_cte}"),
        )
    }

    fn emit_ex_adom(&mut self, parent_depth: usize, inner_cte: &str) -> String {
        let cols = ctx_col_names(parent_depth);
        let sel = plain_cols(&cols);
        let name = self.fresh("h");
        self.push_cte(name, format!("SELECT DISTINCT {sel}, pos FROM {inner_cte}"))
    }

    fn emit_prev(&mut self, depth: usize, interval: &Interval, p_cte: &str) -> String {
        let cols = ctx_col_names(depth);
        let sel = qualified_cols("h", &cols);
        let within = render_within(interval, "ti.ts", "tj.ts", self.s_ts_opt);
        let name = self.fresh("h");
        match self.mode {
            SqlPlanMode::Reference => self.push_cte(
                name,
                format!(
                    "SELECT DISTINCT {sel}, ti.pos FROM {p_cte} h \
                     JOIN ticks tj ON tj.pos = h.pos \
                     JOIN ticks ti ON tj.pos + 1 = ti.pos AND {within}"
                ),
            ),
            SqlPlanMode::Optimized => self.push_cte(
                name,
                format!(
                    "SELECT {sel}, ti.pos FROM {p_cte} h \
                     JOIN ticks tj ON tj.pos = h.pos \
                     JOIN ticks ti ON ti.pos = h.pos + 1 AND {within}"
                ),
            ),
        }
    }

    fn emit_next(&mut self, depth: usize, interval: &Interval, p_cte: &str) -> String {
        let cols = ctx_col_names(depth);
        let sel = qualified_cols("h", &cols);
        let within = render_within(interval, "tj.ts", "ti.ts", self.s_ts_opt);
        let name = self.fresh("h");
        match self.mode {
            SqlPlanMode::Reference => self.push_cte(
                name,
                format!(
                    "SELECT DISTINCT {sel}, ti.pos FROM {p_cte} h \
                     JOIN ticks tj ON tj.pos = h.pos \
                     JOIN ticks ti ON ti.pos + 1 = tj.pos AND {within}"
                ),
            ),
            SqlPlanMode::Optimized => self.push_cte(
                name,
                format!(
                    "SELECT {sel}, ti.pos FROM {p_cte} h \
                     JOIN ticks tj ON tj.pos = h.pos \
                     JOIN ticks ti ON ti.pos = h.pos - 1 AND {within}"
                ),
            ),
        }
    }

    fn emit_once(&mut self, depth: usize, interval: &Interval, p_cte: &str) -> String {
        let cols = ctx_col_names(depth);
        let sel_h = qualified_cols("h", &cols);
        match self.mode {
            SqlPlanMode::Reference => {
                let within = render_within(interval, "ti.ts", "tj.ts", self.s_ts_opt);
                let name = self.fresh("h");
                self.push_cte(
                    name,
                    format!(
                        "SELECT DISTINCT {sel_h}, ti.pos FROM {p_cte} h \
                         JOIN ticks tj ON tj.pos = h.pos \
                         JOIN ticks ti ON tj.pos <= ti.pos AND {within}"
                    ),
                )
            }
            SqlPlanMode::Optimized => {
                let tb = self.ensure_tick_bounds(interval);
                let iv = self.fresh("iv");
                let sel_p = plain_cols(&cols);
                self.push_cte(
                    iv.clone(),
                    format!(
                        "SELECT {sel_h}, w.s_lo AS eff_lo, w.s_hi AS eff_hi \
                         FROM {p_cte} h JOIN {tb} w ON w.pos = h.pos \
                         WHERE w.s_lo >= 0 AND w.s_hi >= 0 AND w.s_lo <= w.s_hi"
                    ),
                );
                self.emit_disjoint_union(depth, &iv, &sel_p)
            }
        }
    }

    fn emit_eventually(&mut self, depth: usize, interval: &Interval, p_cte: &str) -> String {
        let cols = ctx_col_names(depth);
        let sel_h = qualified_cols("h", &cols);
        match self.mode {
            SqlPlanMode::Reference => {
                let within = render_within(interval, "tj.ts", "ti.ts", self.s_ts_opt);
                let name = self.fresh("h");
                self.push_cte(
                    name,
                    format!(
                        "SELECT DISTINCT {sel_h}, ti.pos FROM {p_cte} h \
                         JOIN ticks tj ON tj.pos = h.pos \
                         JOIN ticks ti ON ti.pos <= tj.pos AND {within}"
                    ),
                )
            }
            SqlPlanMode::Optimized => {
                let tb = self.ensure_tick_bounds(interval);
                let iv = self.fresh("iv");
                let sel_p = plain_cols(&cols);
                self.push_cte(
                    iv.clone(),
                    format!(
                        "SELECT {sel_h}, w.u_lo AS eff_lo, w.u_hi AS eff_hi \
                         FROM {p_cte} h JOIN {tb} w ON w.pos = h.pos \
                         WHERE w.u_lo >= 0 AND w.u_hi >= 0 AND w.u_lo <= w.u_hi"
                    ),
                );
                self.emit_disjoint_union(depth, &iv, &sel_p)
            }
        }
    }

    fn emit_since(
        &mut self,
        depth: usize,
        interval: &Interval,
        p_cte: &str,
        q_cte: &str,
    ) -> String {
        let cols = ctx_col_names(depth);
        let sel_p = plain_cols(&cols);
        let sel_c = qualified_cols("c", &cols);
        let sel_h = qualified_cols("h", &cols);
        match self.mode {
            SqlPlanMode::Reference => {
                let within = render_within(interval, "ti.ts", "tj.ts", self.s_ts_opt);
                let ctx = self.ensure_ctx(depth);
                let missing = self.fresh("miss");
                self.push_cte(
                    missing.clone(),
                    format!(
                        "SELECT {sel_c}, t.pos FROM {ctx} c CROSS JOIN ticks t \
                         EXCEPT SELECT {sel_p}, pos FROM {p_cte}"
                    ),
                );
                let anchors = self.fresh("anc");
                self.push_cte(
                    anchors.clone(),
                    format!(
                        "SELECT DISTINCT {sel_h}, ti.pos AS target, tj.pos AS witness \
                         FROM {q_cte} h \
                         JOIN ticks tj ON tj.pos = h.pos \
                         JOIN ticks ti ON tj.pos <= ti.pos AND {within}"
                    ),
                );
                let sel_m = qualified_cols("m", &cols);
                let bad = self.fresh("bad");
                self.push_cte(
                    bad.clone(),
                    format!(
                        "SELECT DISTINCT {sel_m}, ti.pos AS target, tj.pos AS witness \
                         FROM {missing} m \
                         JOIN ticks ti ON m.pos <= ti.pos \
                         JOIN ticks tj ON tj.pos < m.pos"
                    ),
                );
                let live = self.fresh("live");
                self.push_cte(
                    live.clone(),
                    format!(
                        "SELECT {sel_p}, target, witness FROM {anchors} \
                         EXCEPT SELECT {sel_p}, target, witness FROM {bad}"
                    ),
                );
                let name = self.fresh("h");
                self.push_cte(name, format!("SELECT DISTINCT {sel_p}, target AS pos FROM {live}"))
            }
            SqlPlanMode::Optimized => {
                // Gaps-and-islands on h_p -> ASOF lookup of contiguous p-run starting at j+1
                // -> intersect with [s_lo(j), s_hi(j)] -> disjoint interval merge -> generate_series.
                let runs = self.emit_p_runs(depth, p_cte, &sel_p);
                let tb = self.ensure_tick_bounds(interval);
                let ceq = ctx_eq("h", "pr", depth);
                let iv = self.fresh("iv");
                self.push_cte(
                    iv.clone(),
                    format!(
                        "SELECT {sel_h}, w.s_lo AS eff_lo, \
                         LEAST(w.s_hi, CASE WHEN pr.run_hi IS NOT NULL AND h.pos + 1 <= pr.run_hi THEN pr.run_hi ELSE h.pos END) AS eff_hi \
                         FROM {q_cte} h \
                         JOIN {tb} w ON w.pos = h.pos \
                         ASOF LEFT JOIN {runs} pr ON {ceq} AND h.pos + 1 >= pr.run_lo \
                         WHERE w.s_lo >= 0 AND w.s_hi >= 0 \
                         AND w.s_lo <= LEAST(w.s_hi, CASE WHEN pr.run_hi IS NOT NULL AND h.pos + 1 <= pr.run_hi THEN pr.run_hi ELSE h.pos END)"
                    ),
                );
                self.emit_disjoint_union(depth, &iv, &sel_p)
            }
        }
    }

    fn emit_until(
        &mut self,
        depth: usize,
        interval: &Interval,
        p_cte: &str,
        q_cte: &str,
    ) -> String {
        let cols = ctx_col_names(depth);
        let sel_p = plain_cols(&cols);
        let sel_c = qualified_cols("c", &cols);
        let sel_h = qualified_cols("h", &cols);
        match self.mode {
            SqlPlanMode::Reference => {
                let within = render_within(interval, "tj.ts", "ti.ts", self.s_ts_opt);
                let ctx = self.ensure_ctx(depth);
                let missing = self.fresh("miss");
                self.push_cte(
                    missing.clone(),
                    format!(
                        "SELECT {sel_c}, t.pos FROM {ctx} c CROSS JOIN ticks t \
                         EXCEPT SELECT {sel_p}, pos FROM {p_cte}"
                    ),
                );
                let anchors = self.fresh("anc");
                self.push_cte(
                    anchors.clone(),
                    format!(
                        "SELECT DISTINCT {sel_h}, ti.pos AS target, tj.pos AS witness \
                         FROM {q_cte} h \
                         JOIN ticks tj ON tj.pos = h.pos \
                         JOIN ticks ti ON ti.pos <= tj.pos AND {within}"
                    ),
                );
                let sel_m = qualified_cols("m", &cols);
                let bad = self.fresh("bad");
                self.push_cte(
                    bad.clone(),
                    format!(
                        "SELECT DISTINCT {sel_m}, ti.pos AS target, tj.pos AS witness \
                         FROM {missing} m \
                         JOIN ticks ti ON ti.pos <= m.pos \
                         JOIN ticks tj ON m.pos < tj.pos"
                    ),
                );
                let live = self.fresh("live");
                self.push_cte(
                    live.clone(),
                    format!(
                        "SELECT {sel_p}, target, witness FROM {anchors} \
                         EXCEPT SELECT {sel_p}, target, witness FROM {bad}"
                    ),
                );
                let name = self.fresh("h");
                self.push_cte(name, format!("SELECT DISTINCT {sel_p}, target AS pos FROM {live}"))
            }
            SqlPlanMode::Optimized => {
                let runs = self.emit_p_runs(depth, p_cte, &sel_p);
                let tb = self.ensure_tick_bounds(interval);
                let ceq = ctx_eq("h", "pr", depth);
                let iv = self.fresh("iv");
                self.push_cte(
                    iv.clone(),
                    format!(
                        "SELECT {sel_h}, \
                         GREATEST(w.u_lo, CASE WHEN pr.run_lo IS NOT NULL AND h.pos - 1 >= pr.run_lo THEN pr.run_lo ELSE h.pos END) AS eff_lo, \
                         w.u_hi AS eff_hi \
                         FROM {q_cte} h \
                         JOIN {tb} w ON w.pos = h.pos \
                         ASOF LEFT JOIN {runs} pr ON {ceq} AND h.pos - 1 <= pr.run_hi \
                         WHERE w.u_lo >= 0 AND w.u_hi >= 0 \
                         AND GREATEST(w.u_lo, CASE WHEN pr.run_lo IS NOT NULL AND h.pos - 1 >= pr.run_lo THEN pr.run_lo ELSE h.pos END) <= w.u_hi"
                    ),
                );
                self.emit_disjoint_union(depth, &iv, &sel_p)
            }
        }
    }

    fn emit_p_runs(&mut self, _depth: usize, p_cte: &str, sel_p: &str) -> String {
        let name = self.fresh("runs");
        self.push_cte(
            name,
            format!(
                "SELECT {sel_p}, MIN(pos) AS run_lo, MAX(pos) AS run_hi \
                 FROM (SELECT {sel_p}, pos, pos - CAST(ROW_NUMBER() OVER (PARTITION BY {sel_p} ORDER BY pos) AS BIGINT) AS grp FROM {p_cte}) \
                 GROUP BY {sel_p}, grp"
            ),
        )
    }

    /// Given intervals `(ctx..., eff_lo, eff_hi)` with `eff_lo <= eff_hi`, clip overlapping starts
    /// against the running maximum `eff_hi` ordered by `(eff_lo ASC, eff_hi DESC)` so emitted
    /// intervals are pairwise disjoint and their union equals the input union exactly.
    fn emit_disjoint_union(&mut self, _depth: usize, iv_cte: &str, sel_p: &str) -> String {
        let clipped = self.fresh("clip");
        self.push_cte(
            clipped.clone(),
            format!(
                "SELECT {sel_p}, \
                 GREATEST(eff_lo, COALESCE(prev_max_hi + 1, eff_lo)) AS clip_lo, \
                 eff_hi AS clip_hi \
                 FROM (SELECT {sel_p}, eff_lo, eff_hi, \
                       MAX(eff_hi) OVER (PARTITION BY {sel_p} ORDER BY eff_lo ASC, eff_hi DESC ROWS BETWEEN UNBOUNDED PRECEDING AND 1 PRECEDING) AS prev_max_hi \
                       FROM {iv_cte}) \
                 WHERE GREATEST(eff_lo, COALESCE(prev_max_hi + 1, eff_lo)) <= eff_hi"
            ),
        );
        let name = self.fresh("h");
        self.push_cte(
            name,
            format!("SELECT {sel_p}, UNNEST(generate_series(clip_lo, clip_hi)) AS pos FROM {clipped}"),
        )
    }

    fn emit_real(&mut self, f: &CoreFormula, arith_plan: &RealArithPlan) -> String {
        enum Op<'b> {
            Enter(&'b CoreFormula, usize),
            ExitNeg(usize),
            ExitConj(usize),
            ExitDisj(usize),
            ExitPrev(usize, &'b Interval),
            ExitNext(usize, &'b Interval),
            ExitOnce(usize, &'b Interval),
            ExitEventually(usize, &'b Interval),
            ExitSince(usize, &'b Interval),
            ExitUntil(usize, &'b Interval),
            ExitExAdom(usize),
            ExitFusedOther {
                outer_depth: usize,
                inner_depth: usize,
                remaining_count: usize,
                saved_ctx: Option<String>,
            },
        }
        let mut ops = vec![Op::Enter(f, 0)];
        let mut vals: Vec<String> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, depth) => {
                    // Layer 1 (Optimized only): fuse pure booleans & relation-guarded ExAdom^k / Conj.
                    if matches!(self.mode, SqlPlanMode::Optimized) {
                        if let Some(cte) = self.try_emit_real_pure_bool_cte(depth, node, arith_plan) {
                            vals.push(cte);
                            continue;
                        }
                        if let Some(fused) = self.try_prepare_real_guarded_fusion(depth, node, arith_plan) {
                            match fused {
                                FusedPrepare::Complete(cte) => {
                                    vals.push(cte);
                                    continue;
                                }
                                FusedPrepare::WithOther {
                                    guard_full_cte,
                                    guard_ctx_cte,
                                    inner_depth,
                                    other_core,
                                } => {
                                    let saved_ctx = self.ctx_by_depth.insert(inner_depth, guard_ctx_cte);
                                    let remaining_count = other_core.len();
                                    vals.push(guard_full_cte);
                                    ops.push(Op::ExitFusedOther {
                                        outer_depth: depth,
                                        inner_depth,
                                        remaining_count,
                                        saved_ctx,
                                    });
                                    for c in other_core.into_iter().rev() {
                                        ops.push(Op::Enter(c, inner_depth));
                                    }
                                    continue;
                                }
                            }
                        }
                    }
                    match node {
                    CoreFormula::Atom(a) => vals.push(self.emit_atom(depth, AtomRef::Real(a, arith_plan))),
                    CoreFormula::Tp(v) => vals.push(self.emit_tp(depth, TpRef::Real(*v, arith_plan))),
                    CoreFormula::Rel { rel, args } => {
                        let refs = args.iter().map(|&v| VarRef::Real(v, arith_plan)).collect();
                        vals.push(self.emit_rel(depth, rel, refs));
                    }
                    CoreFormula::Neg(p) => {
                        ops.push(Op::ExitNeg(depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj(depth));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj(depth));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(depth, i));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(depth, i));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(depth, i));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(depth, i));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(depth, i));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(depth, i));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::ExAdom(p) => {
                        ops.push(Op::ExitExAdom(depth));
                        ops.push(Op::Enter(p, depth + 1));
                    }
                    CoreFormula::ExR(_) => unreachable!("ExR eliminated before SQL lowering"),
                    }
                }
                Op::ExitNeg(depth) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_neg(depth, &p));
                }
                Op::ExitConj(depth) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_conj(depth, &p, &q));
                }
                Op::ExitDisj(depth) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_disj(depth, &p, &q));
                }
                Op::ExitPrev(depth, i) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_prev(depth, i, &p));
                }
                Op::ExitNext(depth, i) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_next(depth, i, &p));
                }
                Op::ExitOnce(depth, i) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_once(depth, i, &p));
                }
                Op::ExitEventually(depth, i) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_eventually(depth, i, &p));
                }
                Op::ExitSince(depth, i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_since(depth, i, &p, &q));
                }
                Op::ExitUntil(depth, i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_until(depth, i, &p, &q));
                }
                Op::ExitExAdom(parent_depth) => {
                    let inner = vals.pop().unwrap();
                    vals.push(self.emit_ex_adom(parent_depth, &inner));
                }
                Op::ExitFusedOther {
                    outer_depth,
                    inner_depth,
                    remaining_count,
                    saved_ctx,
                } => {
                    match saved_ctx {
                        Some(prev) => {
                            self.ctx_by_depth.insert(inner_depth, prev);
                        }
                        None => {
                            self.ctx_by_depth.remove(&inner_depth);
                        }
                    }
                    let mut parts = Vec::with_capacity(remaining_count + 1);
                    for _ in 0..remaining_count {
                        parts.push(vals.pop().unwrap());
                    }
                    parts.push(vals.pop().unwrap()); // guard_full_cte
                    let ic = ctx_col_names(inner_depth);
                    let isel = plain_cols(&ic);
                    let inter_sql = parts
                        .into_iter()
                        .map(|n| format!("SELECT {isel}, pos FROM {n}"))
                        .collect::<Vec<_>>()
                        .join(" INTERSECT ");
                    let joined = self.fresh("h");
                    self.push_cte(joined.clone(), inter_sql);
                    if inner_depth > outer_depth {
                        let oc = ctx_col_names(outer_depth);
                        let osel = plain_cols(&oc);
                        let proj = self.fresh("h");
                        self.push_cte(
                            proj.clone(),
                            format!("SELECT DISTINCT {osel}, pos FROM {joined}"),
                        );
                        vals.push(proj);
                    } else {
                        vals.push(joined);
                    }
                }
            }
        }
        vals.pop().unwrap()
    }

    fn emit_int(&mut self, f: &IntFormula, arith_plan: &IntArithPlan) -> String {
        enum Op<'b> {
            Enter(&'b IntFormula, usize),
            ExitNeg(usize),
            ExitConj(usize),
            ExitDisj(usize),
            ExitPrev(usize, &'b Interval),
            ExitNext(usize, &'b Interval),
            ExitOnce(usize, &'b Interval),
            ExitEventually(usize, &'b Interval),
            ExitSince(usize, &'b Interval),
            ExitUntil(usize, &'b Interval),
            ExitExAdom(usize),
            ExitFusedOther {
                outer_depth: usize,
                inner_depth: usize,
                remaining_count: usize,
                saved_ctx: Option<String>,
            },
        }
        let mut ops = vec![Op::Enter(f, 0)];
        let mut vals: Vec<String> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, depth) => {
                    if matches!(self.mode, SqlPlanMode::Optimized) {
                        if let Some(cte) = self.try_emit_int_pure_bool_cte(depth, node, arith_plan) {
                            vals.push(cte);
                            continue;
                        }
                        if let Some(fused) = self.try_prepare_int_guarded_fusion(depth, node, arith_plan) {
                            match fused {
                                FusedPrepare::Complete(cte) => {
                                    vals.push(cte);
                                    continue;
                                }
                                FusedPrepare::WithOther {
                                    guard_full_cte,
                                    guard_ctx_cte,
                                    inner_depth,
                                    other_core: other_int,
                                } => {
                                    let saved_ctx = self.ctx_by_depth.insert(inner_depth, guard_ctx_cte);
                                    let remaining_count = other_int.len();
                                    vals.push(guard_full_cte);
                                    ops.push(Op::ExitFusedOther {
                                        outer_depth: depth,
                                        inner_depth,
                                        remaining_count,
                                        saved_ctx,
                                    });
                                    for c in other_int.into_iter().rev() {
                                        ops.push(Op::Enter(c, inner_depth));
                                    }
                                    continue;
                                }
                            }
                        }
                    }
                    match node {
                    IntFormula::Atom(a) => vals.push(self.emit_atom(depth, AtomRef::Int(a, arith_plan))),
                    IntFormula::Tp(v) => vals.push(self.emit_tp(depth, TpRef::Int(*v, arith_plan))),
                    IntFormula::Rel { rel, args } => {
                        let refs = args.iter().map(|&v| VarRef::Int(v, arith_plan)).collect();
                        vals.push(self.emit_rel(depth, rel, refs));
                    }
                    IntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg(depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj(depth));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj(depth));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(depth, i));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(depth, i));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(depth, i));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(depth, i));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(depth, i));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(depth, i));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::ExAdom(p) => {
                        ops.push(Op::ExitExAdom(depth));
                        ops.push(Op::Enter(p, depth + 1));
                    }
                    IntFormula::ExZ(_) => unreachable!("ExZ eliminated before SQL lowering"),
                    }
                }
                Op::ExitNeg(depth) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_neg(depth, &p));
                }
                Op::ExitConj(depth) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_conj(depth, &p, &q));
                }
                Op::ExitDisj(depth) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_disj(depth, &p, &q));
                }
                Op::ExitPrev(depth, i) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_prev(depth, i, &p));
                }
                Op::ExitNext(depth, i) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_next(depth, i, &p));
                }
                Op::ExitOnce(depth, i) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_once(depth, i, &p));
                }
                Op::ExitEventually(depth, i) => {
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_eventually(depth, i, &p));
                }
                Op::ExitSince(depth, i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_since(depth, i, &p, &q));
                }
                Op::ExitUntil(depth, i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(self.emit_until(depth, i, &p, &q));
                }
                Op::ExitExAdom(parent_depth) => {
                    let inner = vals.pop().unwrap();
                    vals.push(self.emit_ex_adom(parent_depth, &inner));
                }
                Op::ExitFusedOther {
                    outer_depth,
                    inner_depth,
                    remaining_count,
                    saved_ctx,
                } => {
                    match saved_ctx {
                        Some(prev) => {
                            self.ctx_by_depth.insert(inner_depth, prev);
                        }
                        None => {
                            self.ctx_by_depth.remove(&inner_depth);
                        }
                    }
                    let mut parts = Vec::with_capacity(remaining_count + 1);
                    for _ in 0..remaining_count {
                        parts.push(vals.pop().unwrap());
                    }
                    parts.push(vals.pop().unwrap());
                    let ic = ctx_col_names(inner_depth);
                    let isel = plain_cols(&ic);
                    let inter_sql = parts
                        .into_iter()
                        .map(|n| format!("SELECT {isel}, pos FROM {n}"))
                        .collect::<Vec<_>>()
                        .join(" INTERSECT ");
                    let joined = self.fresh("h");
                    self.push_cte(joined.clone(), inter_sql);
                    if inner_depth > outer_depth {
                        let oc = ctx_col_names(outer_depth);
                        let osel = plain_cols(&oc);
                        let proj = self.fresh("h");
                        self.push_cte(
                            proj.clone(),
                            format!("SELECT DISTINCT {osel}, pos FROM {joined}"),
                        );
                        vals.push(proj);
                    } else {
                        vals.push(joined);
                    }
                }
            }
        }
        vals.pop().unwrap()
    }

    fn try_emit_real_pure_bool_cte(
        &mut self,
        depth: usize,
        node: &CoreFormula,
        arith_plan: &RealArithPlan,
    ) -> Option<String> {
        if matches!(node, CoreFormula::Atom(_) | CoreFormula::Tp(_)) {
            return None;
        }
        if !is_real_pure_bool(node) {
            return None;
        }
        let ctx = self.ensure_ctx(depth);
        let cols = ctx_col_names(depth);
        let sel = qualified_cols("c", &cols);
        let pred = render_real_pure_bool(node, arith_plan, "t", &|v| {
            render_real_var(arith_plan, "c", v, depth)
        });
        let name = self.fresh("h");
        Some(self.push_cte(
            name,
            format!("SELECT DISTINCT {sel}, t.pos FROM {ctx} c CROSS JOIN ticks t WHERE {pred}"),
        ))
    }

    fn try_emit_int_pure_bool_cte(
        &mut self,
        depth: usize,
        node: &IntFormula,
        arith_plan: &IntArithPlan,
    ) -> Option<String> {
        if matches!(node, IntFormula::Atom(_) | IntFormula::Tp(_)) {
            return None;
        }
        if !is_int_pure_bool(node) {
            return None;
        }
        let ctx = self.ensure_ctx(depth);
        let cols = ctx_col_names(depth);
        let sel = qualified_cols("c", &cols);
        let pred = render_int_pure_bool(node, arith_plan, "t", &|v| {
            render_int_var(arith_plan, "c", v, depth)
        });
        let name = self.fresh("h");
        Some(self.push_cte(
            name,
            format!("SELECT DISTINCT {sel}, t.pos FROM {ctx} c CROSS JOIN ticks t WHERE {pred}"),
        ))
    }

    fn try_prepare_real_guarded_fusion<'b>(
        &mut self,
        outer_depth: usize,
        node: &'b CoreFormula,
        arith_plan: &RealArithPlan,
    ) -> Option<FusedPrepare<'b, CoreFormula>> {
        let mut k = 0usize;
        let mut body = node;
        while let CoreFormula::ExAdom(inner) = body {
            k += 1;
            body = inner;
        }
        if k == 0 && !matches!(body, CoreFormula::Conj(_, _)) {
            return None;
        }
        let mut conjs = Vec::new();
        let mut stack = vec![body];
        while let Some(cur) = stack.pop() {
            if let CoreFormula::Conj(a, b) = cur {
                stack.push(b);
                stack.push(a);
            } else {
                conjs.push(cur);
            }
        }
        let mut rel_guards: Vec<(&str, &[usize])> = Vec::new();
        let mut pure_preds: Vec<&CoreFormula> = Vec::new();
        let mut other: Vec<&CoreFormula> = Vec::new();
        for c in conjs {
            match c {
                CoreFormula::Rel { rel, args } => rel_guards.push((rel.as_str(), args.as_slice())),
                p if is_real_pure_bool(p) => pure_preds.push(p),
                o => other.push(o),
            }
        }
        if rel_guards.is_empty() {
            return None;
        }
        if k == 0 && pure_preds.is_empty() && other.is_empty() && rel_guards.len() <= 1 {
            return None;
        }
        // Check all new variables 0..k are bound by rel_guards.
        let mut bound_cols: HashMap<usize, String> = HashMap::new();
        let mut join_sql = String::new();
        for (gi, (rel, args)) in rel_guards.iter().enumerate() {
            let tid = self.rel_table.id_of(rel, args.len())?;
            let tbl = RelSymbolTable::table_name(tid);
            let alias = format!("f{gi}");
            let mut on_conds = Vec::new();
            if gi > 0 {
                on_conds.push(format!("{alias}.pos = f0.pos"));
            }
            for (col_idx, &v) in args.iter().enumerate() {
                let col_expr = format!("{alias}.a_{col_idx}");
                if v < k {
                    if let Some(prev) = bound_cols.get(&v) {
                        on_conds.push(format!("{col_expr} = {prev}"));
                    } else {
                        bound_cols.insert(v, col_expr);
                    }
                } else {
                    let outer_expr = render_real_var(arith_plan, "c", v - k, outer_depth);
                    on_conds.push(format!("{col_expr} = {outer_expr}"));
                }
            }
            if on_conds.is_empty() {
                join_sql.push_str(&format!(" CROSS JOIN {tbl} {alias}"));
            } else {
                join_sql.push_str(&format!(" JOIN {tbl} {alias} ON {}", on_conds.join(" AND ")));
            }
        }
        if (0..k).any(|v| !bound_cols.contains_key(&v)) {
            return None;
        }

        let needs_ticks = pure_preds.iter().any(|p| real_pure_mentions_tp(p));
        if needs_ticks {
            join_sql.push_str(" JOIN ticks t ON t.pos = f0.pos");
        }
        let where_sql = if pure_preds.is_empty() {
            String::new()
        } else {
            let preds = pure_preds
                .iter()
                .map(|p| {
                    render_real_pure_bool(p, arith_plan, "t", &|v| {
                        if v < k {
                            bound_cols[&v].clone()
                        } else {
                            render_real_var(arith_plan, "c", v - k, outer_depth)
                        }
                    })
                })
                .collect::<Vec<_>>()
                .join(" AND ");
            format!(" WHERE {preds}")
        };

        let ctx = self.ensure_ctx(outer_depth);
        let ocols = ctx_col_names(outer_depth);
        let osel = qualified_cols("c", &ocols);
        if other.is_empty() {
            let name = self.fresh("h");
            let sql = format!("SELECT DISTINCT {osel}, f0.pos FROM {ctx} c{join_sql}{where_sql}");
            return Some(FusedPrepare::Complete(self.push_cte(name, sql)));
        }

        // Materialize (outer_cols, c_{outer_depth..outer_depth+k}, pos) for remaining conjuncts.
        let mut new_col_defs = Vec::with_capacity(k);
        for ci in 0..k {
            // de Bruijn: c_{outer_depth + ci} corresponds to v = k - 1 - ci.
            let v = k - 1 - ci;
            new_col_defs.push(format!("{} AS c_{}", bound_cols[&v], outer_depth + ci));
        }
        let inner_depth = outer_depth + k;
        let ic = ctx_col_names(inner_depth);
        let isel = plain_cols(&ic);
        let guard_full_cols = if new_col_defs.is_empty() {
            osel
        } else {
            format!("{osel}, {}", new_col_defs.join(", "))
        };
        let guard_full = self.fresh("gf");
        self.push_cte(
            guard_full.clone(),
            format!("SELECT DISTINCT {guard_full_cols}, f0.pos FROM {ctx} c{join_sql}{where_sql}"),
        );
        let guard_ctx = self.fresh("gctx");
        self.push_cte(
            guard_ctx.clone(),
            format!("SELECT DISTINCT {isel} FROM {guard_full}"),
        );
        Some(FusedPrepare::WithOther {
            guard_full_cte: guard_full,
            guard_ctx_cte: guard_ctx,
            inner_depth,
            other_core: other,
        })
    }

    fn try_prepare_int_guarded_fusion<'b>(
        &mut self,
        outer_depth: usize,
        node: &'b IntFormula,
        arith_plan: &IntArithPlan,
    ) -> Option<FusedPrepare<'b, IntFormula>> {
        let mut k = 0usize;
        let mut body = node;
        while let IntFormula::ExAdom(inner) = body {
            k += 1;
            body = inner;
        }
        if k == 0 && !matches!(body, IntFormula::Conj(_, _)) {
            return None;
        }
        let mut conjs = Vec::new();
        let mut stack = vec![body];
        while let Some(cur) = stack.pop() {
            if let IntFormula::Conj(a, b) = cur {
                stack.push(b);
                stack.push(a);
            } else {
                conjs.push(cur);
            }
        }
        let mut rel_guards: Vec<(&str, &[usize])> = Vec::new();
        let mut pure_preds: Vec<&IntFormula> = Vec::new();
        let mut other: Vec<&IntFormula> = Vec::new();
        for c in conjs {
            match c {
                IntFormula::Rel { rel, args } => rel_guards.push((rel.as_str(), args.as_slice())),
                p if is_int_pure_bool(p) => pure_preds.push(p),
                o => other.push(o),
            }
        }
        if rel_guards.is_empty() {
            return None;
        }
        if k == 0 && pure_preds.is_empty() && other.is_empty() && rel_guards.len() <= 1 {
            return None;
        }
        let mut bound_cols: HashMap<usize, String> = HashMap::new();
        let mut join_sql = String::new();
        for (gi, (rel, args)) in rel_guards.iter().enumerate() {
            let tid = self.rel_table.id_of(rel, args.len())?;
            let tbl = RelSymbolTable::table_name(tid);
            let alias = format!("f{gi}");
            let mut on_conds = Vec::new();
            if gi > 0 {
                on_conds.push(format!("{alias}.pos = f0.pos"));
            }
            for (col_idx, &v) in args.iter().enumerate() {
                let col_expr = format!("{alias}.a_{col_idx}");
                if v < k {
                    if let Some(prev) = bound_cols.get(&v) {
                        on_conds.push(format!("{col_expr} = {prev}"));
                    } else {
                        bound_cols.insert(v, col_expr);
                    }
                } else {
                    let outer_expr = render_int_var(arith_plan, "c", v - k, outer_depth);
                    on_conds.push(format!("{col_expr} = {outer_expr}"));
                }
            }
            if on_conds.is_empty() {
                join_sql.push_str(&format!(" CROSS JOIN {tbl} {alias}"));
            } else {
                join_sql.push_str(&format!(" JOIN {tbl} {alias} ON {}", on_conds.join(" AND ")));
            }
        }
        if (0..k).any(|v| !bound_cols.contains_key(&v)) {
            return None;
        }

        let needs_ticks = pure_preds.iter().any(|p| int_pure_mentions_tp(p));
        if needs_ticks {
            join_sql.push_str(" JOIN ticks t ON t.pos = f0.pos");
        }
        let where_sql = if pure_preds.is_empty() {
            String::new()
        } else {
            let preds = pure_preds
                .iter()
                .map(|p| {
                    render_int_pure_bool(p, arith_plan, "t", &|v| {
                        if v < k {
                            bound_cols[&v].clone()
                        } else {
                            render_int_var(arith_plan, "c", v - k, outer_depth)
                        }
                    })
                })
                .collect::<Vec<_>>()
                .join(" AND ");
            format!(" WHERE {preds}")
        };

        let ctx = self.ensure_ctx(outer_depth);
        let ocols = ctx_col_names(outer_depth);
        let osel = qualified_cols("c", &ocols);
        if other.is_empty() {
            let name = self.fresh("h");
            let sql = format!("SELECT DISTINCT {osel}, f0.pos FROM {ctx} c{join_sql}{where_sql}");
            return Some(FusedPrepare::Complete(self.push_cte(name, sql)));
        }

        let mut new_col_defs = Vec::with_capacity(k);
        for ci in 0..k {
            let v = k - 1 - ci;
            new_col_defs.push(format!("{} AS c_{}", bound_cols[&v], outer_depth + ci));
        }
        let inner_depth = outer_depth + k;
        let ic = ctx_col_names(inner_depth);
        let isel = plain_cols(&ic);
        let guard_full_cols = if new_col_defs.is_empty() {
            osel
        } else {
            format!("{osel}, {}", new_col_defs.join(", "))
        };
        let guard_full = self.fresh("gf");
        self.push_cte(
            guard_full.clone(),
            format!("SELECT DISTINCT {guard_full_cols}, f0.pos FROM {ctx} c{join_sql}{where_sql}"),
        );
        let guard_ctx = self.fresh("gctx");
        self.push_cte(
            guard_ctx.clone(),
            format!("SELECT DISTINCT {isel} FROM {guard_full}"),
        );
        Some(FusedPrepare::WithOther {
            guard_full_cte: guard_full,
            guard_ctx_cte: guard_ctx,
            inner_depth,
            other_core: other,
        })
    }
}

enum FusedPrepare<'b, F> {
    Complete(String),
    WithOther {
        guard_full_cte: String,
        guard_ctx_cte: String,
        inner_depth: usize,
        other_core: Vec<&'b F>,
    },
}

fn is_real_pure_bool(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(n) = stack.pop() {
        match n {
            CoreFormula::Atom(_) | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p) => stack.push(p),
            CoreFormula::Conj(a, b) | CoreFormula::Disj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            _ => return false,
        }
    }
    true
}

fn real_pure_mentions_tp(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(n) = stack.pop() {
        match n {
            CoreFormula::Tp(_) => return true,
            CoreFormula::Atom(_) => {}
            CoreFormula::Neg(p) => stack.push(p),
            CoreFormula::Conj(a, b) | CoreFormula::Disj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            _ => {}
        }
    }
    false
}

fn render_real_pure_bool(
    f: &CoreFormula,
    plan: &RealArithPlan,
    tick_alias: &str,
    var_sql: &dyn Fn(usize) -> String,
) -> String {
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitNot,
        ExitBin(&'static str),
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<String> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(n) => match n {
                CoreFormula::Atom(a) => vals.push(format!("({})", render_real_atom_with(a, plan, var_sql))),
                CoreFormula::Tp(v) => vals.push(format!("({})", render_real_tp_with(plan, tick_alias, var_sql(*v)))),
                CoreFormula::Neg(p) => {
                    ops.push(Op::ExitNot);
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Conj(a, b) => {
                    ops.push(Op::ExitBin("AND"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                CoreFormula::Disj(a, b) => {
                    ops.push(Op::ExitBin("OR"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                _ => unreachable!("is_real_pure_bool"),
            },
            Op::ExitNot => {
                let p = vals.pop().unwrap();
                vals.push(format!("(NOT {p})"));
            }
            Op::ExitBin(kw) => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(format!("({a} {kw} {b})"));
            }
        }
    }
    vals.pop().unwrap()
}

fn is_int_pure_bool(f: &IntFormula) -> bool {
    let mut stack = vec![f];
    while let Some(n) = stack.pop() {
        match n {
            IntFormula::Atom(_) | IntFormula::Tp(_) => {}
            IntFormula::Neg(p) => stack.push(p),
            IntFormula::Conj(a, b) | IntFormula::Disj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            _ => return false,
        }
    }
    true
}

fn int_pure_mentions_tp(f: &IntFormula) -> bool {
    let mut stack = vec![f];
    while let Some(n) = stack.pop() {
        match n {
            IntFormula::Tp(_) => return true,
            IntFormula::Atom(_) => {}
            IntFormula::Neg(p) => stack.push(p),
            IntFormula::Conj(a, b) | IntFormula::Disj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            _ => {}
        }
    }
    false
}

fn render_int_pure_bool(
    f: &IntFormula,
    plan: &IntArithPlan,
    tick_alias: &str,
    var_sql: &dyn Fn(usize) -> String,
) -> String {
    enum Op<'a> {
        Enter(&'a IntFormula),
        ExitNot,
        ExitBin(&'static str),
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<String> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(n) => match n {
                IntFormula::Atom(a) => vals.push(format!("({})", render_int_atom_with(a, plan, var_sql))),
                IntFormula::Tp(v) => vals.push(format!("({})", render_int_tp_with(plan, tick_alias, var_sql(*v)))),
                IntFormula::Neg(p) => {
                    ops.push(Op::ExitNot);
                    ops.push(Op::Enter(p));
                }
                IntFormula::Conj(a, b) => {
                    ops.push(Op::ExitBin("AND"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                IntFormula::Disj(a, b) => {
                    ops.push(Op::ExitBin("OR"));
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                _ => unreachable!("is_int_pure_bool"),
            },
            Op::ExitNot => {
                let p = vals.pop().unwrap();
                vals.push(format!("(NOT {p})"));
            }
            Op::ExitBin(kw) => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(format!("({a} {kw} {b})"));
            }
        }
    }
    vals.pop().unwrap()
}
