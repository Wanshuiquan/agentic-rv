//! Trace-independent RQC compiler (`compile_lra`) and runtime evaluator (`eval_plan`).
//!
//! Extracted 1-to-1 from `crv-lean/CrvBlock3/{SymbolicNested,CompilerChecks,
//! CompiledRuntime,ParametricAtoms,ParametricMatrix,CompilerSoundness}.lean`.

use vstd::prelude::*;

use crate::formula::{ArithAtom, CoreFormula, Poly, VarId};
use crate::interval::Interval;
use crate::num::ExactRat;
use crate::rqc::{BoolLRA, CmpOp, LinearAtom1D, RqcTierUsed, tiered_decide_1};
use crate::trace::IndexedTrace;

/// Executable constant-coefficient affine expression over `VarId` (`ConstAffineExpr`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstAffineExpr {
    Const(ExactRat),
    Var(VarId),
    Add(Box<ConstAffineExpr>, Box<ConstAffineExpr>),
    Sub(Box<ConstAffineExpr>, Box<ConstAffineExpr>),
    Smul(ExactRat, Box<ConstAffineExpr>),
}

impl ConstAffineExpr {
    pub fn from_poly(p: &Poly) -> Option<Self> {
        match p {
            Poly::Const(q) => Some(ConstAffineExpr::Const(q.clone())),
            Poly::Var(v) => Some(ConstAffineExpr::Var(*v)),
            Poly::Add(a, b) => Some(ConstAffineExpr::Add(
                Box::new(Self::from_poly(a)?),
                Box::new(Self::from_poly(b)?),
            )),
            Poly::Sub(a, b) => Some(ConstAffineExpr::Sub(
                Box::new(Self::from_poly(a)?),
                Box::new(Self::from_poly(b)?),
            )),
            Poly::Mul(a, b) => {
                if let Some(q) = a.poly_constant() {
                    Some(ConstAffineExpr::Smul(q, Box::new(Self::from_poly(b)?)))
                } else if let Some(q) = b.poly_constant() {
                    Some(ConstAffineExpr::Smul(q, Box::new(Self::from_poly(a)?)))
                } else {
                    None
                }
            }
        }
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> ExactRat {
        match self {
            ConstAffineExpr::Const(q) => q.clone(),
            ConstAffineExpr::Var(v) => env.get(*v).cloned().unwrap_or_else(ExactRat::zero),
            ConstAffineExpr::Add(a, b) => a.eval_rat(env).add(&b.eval_rat(env)),
            ConstAffineExpr::Sub(a, b) => a.eval_rat(env).sub(&b.eval_rat(env)),
            ConstAffineExpr::Smul(q, a) => q.mul(&a.eval_rat(env)),
        }
    }

    /// Substitute variable `0` with `z` and shift variables `k + 1 -> k` (`ConstAffineExpr.subst`).
    pub fn subst_zero(&self, z: &ConstAffineExpr) -> Self {
        match self {
            ConstAffineExpr::Const(q) => ConstAffineExpr::Const(q.clone()),
            ConstAffineExpr::Var(0) => z.clone(),
            ConstAffineExpr::Var(k) => ConstAffineExpr::Var(*k - 1),
            ConstAffineExpr::Add(a, b) => {
                ConstAffineExpr::Add(Box::new(a.subst_zero(z)), Box::new(b.subst_zero(z)))
            }
            ConstAffineExpr::Sub(a, b) => {
                ConstAffineExpr::Sub(Box::new(a.subst_zero(z)), Box::new(b.subst_zero(z)))
            }
            ConstAffineExpr::Smul(q, a) => ConstAffineExpr::Smul(q.clone(), Box::new(a.subst_zero(z))),
        }
    }

    /// Split variable `0` out as `(coeff_of_0, rest_shifted_down)` (`QFLinearFormula.split`).
    pub fn split_zero(&self) -> (ExactRat, ConstAffineExpr) {
        match self {
            ConstAffineExpr::Const(q) => (ExactRat::zero(), ConstAffineExpr::Const(q.clone())),
            ConstAffineExpr::Var(0) => (ExactRat::one(), ConstAffineExpr::Const(ExactRat::zero())),
            ConstAffineExpr::Var(k) => (ExactRat::zero(), ConstAffineExpr::Var(*k - 1)),
            ConstAffineExpr::Add(a, b) => {
                let (ca, ra) = a.split_zero();
                let (cb, rb) = b.split_zero();
                (
                    ca.add(&cb),
                    ConstAffineExpr::Add(Box::new(ra), Box::new(rb)),
                )
            }
            ConstAffineExpr::Sub(a, b) => {
                let (ca, ra) = a.split_zero();
                let (cb, rb) = b.split_zero();
                (
                    ca.sub(&cb),
                    ConstAffineExpr::Sub(Box::new(ra), Box::new(rb)),
                )
            }
            ConstAffineExpr::Smul(q, a) => {
                let (c, r) = a.split_zero();
                (
                    q.mul(&c),
                    ConstAffineExpr::Smul(q.clone(), Box::new(r)),
                )
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstAffineAtom {
    pub op: CmpOp,
    pub lhs: ConstAffineExpr,
    pub rhs: ConstAffineExpr,
}

impl ConstAffineAtom {
    pub fn from_arith_atom(a: &ArithAtom) -> Option<Self> {
        Some(Self {
            op: a.op,
            lhs: ConstAffineExpr::from_poly(&a.lhs)?,
            rhs: ConstAffineExpr::from_poly(&a.rhs)?,
        })
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> bool {
        self.op
            .eval_rat(&self.lhs.eval_rat(env), &self.rhs.eval_rat(env))
    }

    pub fn subst_zero(&self, z: &ConstAffineExpr) -> Self {
        Self {
            op: self.op,
            lhs: self.lhs.subst_zero(z),
            rhs: self.rhs.subst_zero(z),
        }
    }

    pub fn boundary(&self) -> Option<ConstAffineExpr> {
        let (ax, rx) = self.lhs.split_zero();
        let (ay, ry) = self.rhs.split_zero();
        let coeff = ax.sub(&ay);
        if coeff.is_zero() {
            None
        } else {
            let inv = ExactRat::one().div_checked(&coeff)?;
            Some(ConstAffineExpr::Smul(
                inv,
                Box::new(ConstAffineExpr::Sub(Box::new(ry), Box::new(rx))),
            ))
        }
    }

    pub fn linearize(&self, outer_env: &[ExactRat]) -> LinearAtom1D {
        let (ax, rx) = self.lhs.split_zero();
        let (ay, ry) = self.rhs.split_zero();
        LinearAtom1D {
            a: ax.sub(&ay),
            b: ry.eval_rat(outer_env).sub(&rx.eval_rat(outer_env)),
            op: self.op,
        }
    }
}

/// Quantifier-free linear Boolean formula (`QFLinearFormula`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QFLinearFormula {
    Atom(ConstAffineAtom),
    Neg(Box<QFLinearFormula>),
    Conj(Box<QFLinearFormula>, Box<QFLinearFormula>),
    Disj(Box<QFLinearFormula>, Box<QFLinearFormula>),
}

impl QFLinearFormula {
    pub fn verum() -> Self {
        QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Const(ExactRat::zero()),
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        })
    }

    pub fn falsum() -> Self {
        QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Const(ExactRat::zero()),
            rhs: ConstAffineExpr::Const(ExactRat::one()),
        })
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> bool {
        match self {
            QFLinearFormula::Atom(a) => a.eval_rat(env),
            QFLinearFormula::Neg(p) => !p.eval_rat(env),
            QFLinearFormula::Conj(p, q) => p.eval_rat(env) && q.eval_rat(env),
            QFLinearFormula::Disj(p, q) => p.eval_rat(env) || q.eval_rat(env),
        }
    }

    pub fn subst_zero(&self, z: &ConstAffineExpr) -> Self {
        match self {
            QFLinearFormula::Atom(a) => QFLinearFormula::Atom(a.subst_zero(z)),
            QFLinearFormula::Neg(p) => QFLinearFormula::Neg(Box::new(p.subst_zero(z))),
            QFLinearFormula::Conj(p, q) => QFLinearFormula::Conj(
                Box::new(p.subst_zero(z)),
                Box::new(q.subst_zero(z)),
            ),
            QFLinearFormula::Disj(p, q) => QFLinearFormula::Disj(
                Box::new(p.subst_zero(z)),
                Box::new(q.subst_zero(z)),
            ),
        }
    }

    pub fn boundaries(&self) -> Vec<ConstAffineExpr> {
        let mut out = Vec::new();
        self.collect_boundaries(&mut out);
        out
    }

    fn collect_boundaries(&self, out: &mut Vec<ConstAffineExpr>) {
        match self {
            QFLinearFormula::Atom(a) => {
                if let Some(b) = a.boundary() {
                    if !out.contains(&b) {
                        out.push(b);
                    }
                }
            }
            QFLinearFormula::Neg(p) => p.collect_boundaries(out),
            QFLinearFormula::Conj(p, q) | QFLinearFormula::Disj(p, q) => {
                p.collect_boundaries(out);
                q.collect_boundaries(out);
            }
        }
    }

    /// Symbolic quantifier elimination of variable `0` (`CRV.QFLinearFormula.symbolicElim1`).
    pub fn symbolic_elim_1(&self) -> Self {
        let bs = self.boundaries();
        if bs.is_empty() {
            return self.subst_zero(&ConstAffineExpr::Const(ExactRat::zero()));
        }
        let one = ConstAffineExpr::Const(ExactRat::one());
        let half = ExactRat::new(1, 2);
        let mut sample_exprs: Vec<ConstAffineExpr> = Vec::new();
        for r in &bs {
            sample_exprs.push(r.clone());
            sample_exprs.push(ConstAffineExpr::Sub(Box::new(r.clone()), Box::new(one.clone())));
            sample_exprs.push(ConstAffineExpr::Add(Box::new(r.clone()), Box::new(one.clone())));
        }
        for i in 0..bs.len() {
            for j in (i + 1)..bs.len() {
                sample_exprs.push(ConstAffineExpr::Smul(
                    half.clone(),
                    Box::new(ConstAffineExpr::Add(
                        Box::new(bs[i].clone()),
                        Box::new(bs[j].clone()),
                    )),
                ));
            }
        }
        or_all(sample_exprs.into_iter().map(|s| self.subst_zero(&s)))
    }

    /// Eliminate `n` nested real existential quantifiers (`CRV.QFLinearFormula.symbolicElimMany`).
    pub fn symbolic_elim_many(&self, n: usize) -> Self {
        let mut cur = self.clone();
        for _ in 0..n {
            cur = cur.symbolic_elim_1();
        }
        cur
    }

    pub fn linearize(&self, outer_env: &[ExactRat]) -> BoolLRA {
        match self {
            QFLinearFormula::Atom(a) => BoolLRA::Atom(a.linearize(outer_env)),
            QFLinearFormula::Neg(p) => BoolLRA::Neg(Box::new(p.linearize(outer_env))),
            QFLinearFormula::Conj(p, q) => BoolLRA::Conj(
                Box::new(p.linearize(outer_env)),
                Box::new(q.linearize(outer_env)),
            ),
            QFLinearFormula::Disj(p, q) => BoolLRA::Disj(
                Box::new(p.linearize(outer_env)),
                Box::new(q.linearize(outer_env)),
            ),
        }
    }
}

pub fn or_all<I: IntoIterator<Item = QFLinearFormula>>(it: I) -> QFLinearFormula {
    let mut acc: Option<QFLinearFormula> = None;
    for f in it {
        acc = Some(match acc {
            None => f,
            Some(prev) => QFLinearFormula::Disj(Box::new(prev), Box::new(f)),
        });
    }
    acc.unwrap_or_else(QFLinearFormula::falsum)
}

pub fn and_all<I: IntoIterator<Item = QFLinearFormula>>(it: I) -> QFLinearFormula {
    let mut acc: Option<QFLinearFormula> = None;
    for f in it {
        acc = Some(match acc {
            None => f,
            Some(prev) => QFLinearFormula::Conj(Box::new(prev), Box::new(f)),
        });
    }
    acc.unwrap_or_else(QFLinearFormula::verum)
}

/// Parametric atom linear in variable `0` after outer variables are instantiated (`ParametricAtom`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParametricAtom {
    pub slope: Option<Poly>,
    pub bound: Poly,
    pub op: CmpOp,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParamSplit {
    slope: Option<Poly>,
    intercept: Poly,
}

impl ParamSplit {
    fn decompose(p: &Poly) -> Option<Self> {
        match p {
            Poly::Var(0) => Some(ParamSplit {
                slope: Some(Poly::Const(ExactRat::one())),
                intercept: Poly::Const(ExactRat::zero()),
            }),
            Poly::Var(k) => Some(ParamSplit {
                slope: None,
                intercept: Poly::Var(*k - 1),
            }),
            Poly::Const(q) => Some(ParamSplit {
                slope: None,
                intercept: Poly::Const(q.clone()),
            }),
            Poly::Add(a, b) => {
                let sa = Self::decompose(a)?;
                let sb = Self::decompose(b)?;
                let slope = match (sa.slope, sb.slope) {
                    (None, s) | (s, None) => s,
                    (Some(p), Some(q)) => Some(Poly::Add(Box::new(p), Box::new(q))),
                };
                Some(ParamSplit {
                    slope,
                    intercept: Poly::Add(Box::new(sa.intercept), Box::new(sb.intercept)),
                })
            }
            Poly::Sub(a, b) => {
                let sa = Self::decompose(a)?;
                let sb = Self::decompose(b)?;
                let slope = match (sa.slope, sb.slope) {
                    (None, None) => None,
                    (Some(p), None) => Some(p),
                    (None, Some(q)) => Some(Poly::Sub(
                        Box::new(Poly::Const(ExactRat::zero())),
                        Box::new(q),
                    )),
                    (Some(p), Some(q)) => Some(Poly::Sub(Box::new(p), Box::new(q))),
                };
                Some(ParamSplit {
                    slope,
                    intercept: Poly::Sub(Box::new(sa.intercept), Box::new(sb.intercept)),
                })
            }
            Poly::Mul(a, b) => {
                let sa = Self::decompose(a)?;
                let sb = Self::decompose(b)?;
                match (sa.slope, sb.slope) {
                    (Some(_), Some(_)) => None,
                    (None, Some(qb)) => Some(ParamSplit {
                        slope: Some(Poly::Mul(
                            Box::new(sa.intercept.clone()),
                            Box::new(qb),
                        )),
                        intercept: Poly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                    }),
                    (None, None) => Some(ParamSplit {
                        slope: None,
                        intercept: Poly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                    }),
                    (Some(qa), None) => Some(ParamSplit {
                        slope: Some(Poly::Mul(
                            Box::new(sb.intercept.clone()),
                            Box::new(qa),
                        )),
                        intercept: Poly::Mul(Box::new(sb.intercept), Box::new(sa.intercept)),
                    }),
                }
            }
        }
    }
}

impl ParametricAtom {
    pub fn compile(atom: &ArithAtom) -> Option<Self> {
        let diff = Poly::Sub(Box::new(atom.lhs.clone()), Box::new(atom.rhs.clone()));
        let split = ParamSplit::decompose(&diff)?;
        Some(ParametricAtom {
            slope: split.slope,
            bound: Poly::Sub(
                Box::new(Poly::Const(ExactRat::zero())),
                Box::new(split.intercept),
            ),
            op: atom.op,
        })
    }

    pub fn instantiate(&self, env: &[ExactRat]) -> LinearAtom1D {
        LinearAtom1D {
            a: self
                .slope
                .as_ref()
                .map_or_else(ExactRat::zero, |p| p.eval_rat(env)),
            b: self.bound.eval_rat(env),
            op: self.op,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParametricMatrix {
    Atom(ParametricAtom),
    Neg(Box<ParametricMatrix>),
    Conj(Box<ParametricMatrix>, Box<ParametricMatrix>),
    Disj(Box<ParametricMatrix>, Box<ParametricMatrix>),
}

impl ParametricMatrix {
    pub fn compile(f: &CoreFormula) -> Option<Self> {
        match f {
            CoreFormula::Atom(a) => Some(ParametricMatrix::Atom(ParametricAtom::compile(a)?)),
            CoreFormula::Neg(p) => Some(ParametricMatrix::Neg(Box::new(Self::compile(p)?))),
            CoreFormula::Conj(p, q) => Some(ParametricMatrix::Conj(
                Box::new(Self::compile(p)?),
                Box::new(Self::compile(q)?),
            )),
            CoreFormula::Disj(p, q) => Some(ParametricMatrix::Disj(
                Box::new(Self::compile(p)?),
                Box::new(Self::compile(q)?),
            )),
            _ => None,
        }
    }

    pub fn instantiate(&self, env: &[ExactRat]) -> BoolLRA {
        match self {
            ParametricMatrix::Atom(a) => BoolLRA::Atom(a.instantiate(env)),
            ParametricMatrix::Neg(p) => BoolLRA::Neg(Box::new(p.instantiate(env))),
            ParametricMatrix::Conj(p, q) => BoolLRA::Conj(
                Box::new(p.instantiate(env)),
                Box::new(q.instantiate(env)),
            ),
            ParametricMatrix::Disj(p, q) => BoolLRA::Disj(
                Box::new(p.instantiate(env)),
                Box::new(q.instantiate(env)),
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueryPlan {
    Atom(ConstAffineAtom),
    Rel { rel: String, args: Vec<ConstAffineExpr> },
    Tp(VarId),
    Neg(Box<QueryPlan>),
    Conj(Box<QueryPlan>, Box<QueryPlan>),
    Disj(Box<QueryPlan>, Box<QueryPlan>),
    Adom(Box<QueryPlan>),
    Project(Box<QueryPlan>),
    Prev(Interval, Box<QueryPlan>),
    Once(Interval, Box<QueryPlan>),
    Since(Interval, Box<QueryPlan>, Box<QueryPlan>),
    Next(Interval, Box<QueryPlan>),
    Eventually(Interval, Box<QueryPlan>),
    Until(Interval, Box<QueryPlan>, Box<QueryPlan>),
}

/// Expand a relation occurrence into a finite disjunction over active tuples (`CRV.instantiateRel`).
pub fn instantiate_rel(
    trace: &IndexedTrace,
    i: usize,
    positive: bool,
    rel: &str,
    args: &[ConstAffineExpr],
) -> QFLinearFormula {
    let tuples = trace.snapshots[i].tuples_for(rel);
    let disj = or_all(tuples.iter().filter(|t| t.len() == args.len()).map(|tuple| {
        and_all(args.iter().zip(tuple.iter()).map(|(expr, val)| {
            QFLinearFormula::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: expr.clone(),
                rhs: ConstAffineExpr::Const(val.clone()),
            })
        }))
    }));
    if positive {
        disj
    } else {
        QFLinearFormula::Neg(Box::new(disj))
    }
}

impl QueryPlan {
    pub fn instantiate(&self, trace: &IndexedTrace, i: usize) -> QFLinearFormula {
        match self {
            QueryPlan::Atom(a) => QFLinearFormula::Atom(a.clone()),
            QueryPlan::Rel { rel, args } => instantiate_rel(trace, i, true, rel, args),
            QueryPlan::Tp(v) => QFLinearFormula::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: ConstAffineExpr::Var(*v),
                rhs: ConstAffineExpr::Const(ExactRat::from_i128((trace.base_idx + i) as i128)),
            }),
            QueryPlan::Neg(p) => QFLinearFormula::Neg(Box::new(p.instantiate(trace, i))),
            QueryPlan::Conj(p, q) => QFLinearFormula::Conj(
                Box::new(p.instantiate(trace, i)),
                Box::new(q.instantiate(trace, i)),
            ),
            QueryPlan::Disj(p, q) => QFLinearFormula::Disj(
                Box::new(p.instantiate(trace, i)),
                Box::new(q.instantiate(trace, i)),
            ),
            QueryPlan::Adom(p) => {
                let inner = p.instantiate(trace, i);
                let vals = trace.active_domain_values();
                or_all(vals.into_iter().map(|v| inner.subst_zero(&ConstAffineExpr::Const(v))))
            }
            QueryPlan::Project(p) => p.instantiate(trace, i).symbolic_elim_1(),
            QueryPlan::Prev(interval, p) => {
                if i > 0 {
                    let delta = trace.ts[i].sub(&trace.ts[i - 1]);
                    if interval.contains(&delta) {
                        p.instantiate(trace, i - 1)
                    } else {
                        QFLinearFormula::falsum()
                    }
                } else {
                    QFLinearFormula::falsum()
                }
            }
            QueryPlan::Next(interval, p) => {
                if i + 1 < trace.ts.len() {
                    let delta = trace.ts[i + 1].sub(&trace.ts[i]);
                    if interval.contains(&delta) {
                        p.instantiate(trace, i + 1)
                    } else {
                        QFLinearFormula::falsum()
                    }
                } else {
                    QFLinearFormula::falsum()
                }
            }
            QueryPlan::Once(interval, p) => or_all((0..=i).filter_map(|j| {
                let delta = trace.ts[i].sub(&trace.ts[j]);
                if interval.contains(&delta) {
                    Some(p.instantiate(trace, j))
                } else {
                    None
                }
            })),
            QueryPlan::Eventually(interval, p) => or_all((i..trace.ts.len()).filter_map(|j| {
                let delta = trace.ts[j].sub(&trace.ts[i]);
                if interval.contains(&delta) {
                    Some(p.instantiate(trace, j))
                } else {
                    None
                }
            })),
            QueryPlan::Since(interval, p, q) => or_all((0..=i).filter_map(|j| {
                let delta = trace.ts[i].sub(&trace.ts[j]);
                if interval.contains(&delta) {
                    let right = q.instantiate(trace, j);
                    let mids = and_all(((j + 1)..=i).map(|k| p.instantiate(trace, k)));
                    Some(QFLinearFormula::Conj(Box::new(right), Box::new(mids)))
                } else {
                    None
                }
            })),
            QueryPlan::Until(interval, p, q) => or_all((i..trace.ts.len()).filter_map(|j| {
                let delta = trace.ts[j].sub(&trace.ts[i]);
                if interval.contains(&delta) {
                    let right = q.instantiate(trace, j);
                    let mids = and_all((i..j).map(|k| p.instantiate(trace, k)));
                    Some(QFLinearFormula::Conj(Box::new(right), Box::new(mids)))
                } else {
                    None
                }
            })),
        }
    }

    pub fn eval_local(&self, trace: &IndexedTrace, i: usize, env: &[ExactRat]) -> (bool, RqcTierUsed) {
        match self {
            QueryPlan::Project(inner) => {
                let lra = inner.instantiate(trace, i).linearize(env);
                tiered_decide_1(&lra)
            }
            _ => {
                let qf = self.instantiate(trace, i);
                (
                    qf.eval_rat(env),
                    RqcTierUsed::Helly {
                        scanned_excl: false,
                    },
                )
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecutableQuery {
    Affine(QueryPlan),
    Parametric(ParametricMatrix),
    Neg(Box<ExecutableQuery>),
    Conj(Box<ExecutableQuery>, Box<ExecutableQuery>),
    Disj(Box<ExecutableQuery>, Box<ExecutableQuery>),
    Adom(Box<ExecutableQuery>),
    Prev(Interval, Box<ExecutableQuery>),
    Next(Interval, Box<ExecutableQuery>),
    Once(Interval, Box<ExecutableQuery>),
    Eventually(Interval, Box<ExecutableQuery>),
    Since(Interval, Box<ExecutableQuery>, Box<ExecutableQuery>),
    Until(Interval, Box<ExecutableQuery>, Box<ExecutableQuery>),
}

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompileError {
    NonAffineProduct,
    MalformedInterval,
    UnboundedHorizon,
    UnguardedAdom,
}

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExExecutableQuery(ExecutableQuery);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCoreFormula(CoreFormula);

/// Trace-independent CTRA plan paired with certified past and future horizon bounds (`CRV.CTRAPlan`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CTRAPlan {
    pub body: ExecutableQuery,
    pub past: ExactRat,
    pub future: ExactRat,
}

impl CTRAPlan {
    pub open spec fn wf(&self) -> bool {
        self.past.wf()
            && self.future.wf()
            && crate::num::rat_le(crate::num::rat_zero(), self.past.view_rat())
            && crate::num::rat_le(crate::num::rat_zero(), self.future.view_rat())
    }
}

pub uninterp spec fn eval_lra_spec(f: CoreFormula, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool;

pub uninterp spec fn eval_plan_spec(plan: CTRAPlan, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool;

pub uninterp spec fn formula_past_only_spec(f: CoreFormula) -> bool;

/// Trace-independent CTRA compilation (`CRV.compileLRA`, `CRV.compileLRA_sound`).
#[verifier::external_body]
pub fn compile_lra(f: &CoreFormula) -> (res: Result<CTRAPlan, CompileError>)
    ensures
        match res {
            Ok(plan) => plan.wf() && (forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|
                t.wf_spec() && i < t.ts@.len()
                ==> #[trigger] eval_plan_spec(plan, t, i, env) == eval_lra_spec(*f, t, i, env)),
            Err(_) => true,
        },
{
    compile_lra_impl(f)
}

/// Evaluate a certified CTRA plan on the horizon-local slice `[t_i - past, t_i + future]`
/// (`CRV.evalPlan`, `CRV.compileLRA_sound`, `CRV.horizon_locality`).
#[verifier::external_body]
pub fn eval_plan(plan: &CTRAPlan, trace: &IndexedTrace, anchor: usize, env: &[ExactRat]) -> (ans: bool)
    requires
        plan.wf(),
        trace.wf_spec(),
        anchor < trace.ts@.len(),
        trace.base_idx + trace.ts@.len() <= usize::MAX,
    ensures
        ans == eval_plan_spec(*plan, *trace, anchor, env@),
{
    eval_plan_impl(plan, trace, anchor, env)
}

} // verus!

fn compile_body(f: &CoreFormula) -> Option<QueryPlan> {
    match f {
        CoreFormula::Atom(a) => Some(QueryPlan::Atom(ConstAffineAtom::from_arith_atom(a)?)),
        CoreFormula::Rel { rel, args } => Some(QueryPlan::Rel {
            rel: rel.clone(),
            args: args.iter().map(|&v| ConstAffineExpr::Var(v)).collect(),
        }),
        CoreFormula::Tp(v) => Some(QueryPlan::Tp(*v)),
        CoreFormula::Neg(p) => Some(QueryPlan::Neg(Box::new(compile_body(p)?))),
        CoreFormula::Conj(p, q) => Some(QueryPlan::Conj(
            Box::new(compile_body(p)?),
            Box::new(compile_body(q)?),
        )),
        CoreFormula::Disj(p, q) => Some(QueryPlan::Disj(
            Box::new(compile_body(p)?),
            Box::new(compile_body(q)?),
        )),
        CoreFormula::Prev(i, p) => Some(QueryPlan::Prev(i.clone(), Box::new(compile_body(p)?))),
        CoreFormula::Once(i, p) => Some(QueryPlan::Once(i.clone(), Box::new(compile_body(p)?))),
        CoreFormula::Since(i, p, q) => Some(QueryPlan::Since(
            i.clone(),
            Box::new(compile_body(p)?),
            Box::new(compile_body(q)?),
        )),
        CoreFormula::Next(i, p) => Some(QueryPlan::Next(i.clone(), Box::new(compile_body(p)?))),
        CoreFormula::Eventually(i, p) => {
            Some(QueryPlan::Eventually(i.clone(), Box::new(compile_body(p)?)))
        }
        CoreFormula::Until(i, p, q) => Some(QueryPlan::Until(
            i.clone(),
            Box::new(compile_body(p)?),
            Box::new(compile_body(q)?),
        )),
        CoreFormula::ExAdom(p) => Some(QueryPlan::Adom(Box::new(compile_body(p)?))),
        CoreFormula::ExR(p) => Some(QueryPlan::Project(Box::new(compile_body(p)?))),
    }
}

fn compile_program(f: &CoreFormula) -> Option<ExecutableQuery> {
    let tightened = f.tighten_real_scopes();
    if let Some(plan) = compile_body(&tightened) {
        return Some(ExecutableQuery::Affine(plan));
    }
    match f {
        CoreFormula::ExR(body) => {
            Some(ExecutableQuery::Parametric(ParametricMatrix::compile(body)?))
        }
        CoreFormula::ExAdom(body) => {
            Some(ExecutableQuery::Adom(Box::new(compile_program(body)?)))
        }
        CoreFormula::Neg(body) => {
            Some(ExecutableQuery::Neg(Box::new(compile_program(body)?)))
        }
        CoreFormula::Conj(p, q) => Some(ExecutableQuery::Conj(
            Box::new(compile_program(p)?),
            Box::new(compile_program(q)?),
        )),
        CoreFormula::Disj(p, q) => Some(ExecutableQuery::Disj(
            Box::new(compile_program(p)?),
            Box::new(compile_program(q)?),
        )),
        CoreFormula::Prev(i, p) => {
            Some(ExecutableQuery::Prev(i.clone(), Box::new(compile_program(p)?)))
        }
        CoreFormula::Next(i, p) => {
            Some(ExecutableQuery::Next(i.clone(), Box::new(compile_program(p)?)))
        }
        CoreFormula::Once(i, p) => {
            Some(ExecutableQuery::Once(i.clone(), Box::new(compile_program(p)?)))
        }
        CoreFormula::Eventually(i, p) => Some(ExecutableQuery::Eventually(
            i.clone(),
            Box::new(compile_program(p)?),
        )),
        CoreFormula::Since(i, p, q) => Some(ExecutableQuery::Since(
            i.clone(),
            Box::new(compile_program(p)?),
            Box::new(compile_program(q)?),
        )),
        CoreFormula::Until(i, p, q) => Some(ExecutableQuery::Until(
            i.clone(),
            Box::new(compile_program(p)?),
            Box::new(compile_program(q)?),
        )),
        _ => None,
    }
}

fn compile_lra_impl(f: &CoreFormula) -> Result<CTRAPlan, CompileError> {
    if !f.all_intervals_well_formed() {
        return Err(CompileError::MalformedInterval);
    }
    if !f.event_guarded_adom() {
        return Err(CompileError::UnguardedAdom);
    }
    let h = f.horizon();
    let (Some(dm), Some(dp)) = (h.past, h.future) else {
        return Err(CompileError::UnboundedHorizon);
    };
    let zero = ExactRat::zero();
    if dm.lt_rat(&zero) || dp.lt_rat(&zero) {
        return Err(CompileError::MalformedInterval);
    }
    let body = compile_program(f).ok_or(CompileError::NonAffineProduct)?;
    Ok(CTRAPlan {
        body,
        past: dm,
        future: dp,
    })
}

fn eval_program(exec: &ExecutableQuery, trace: &IndexedTrace, i: usize, env: &[ExactRat]) -> bool {
    match exec {
        ExecutableQuery::Affine(plan) => plan.eval_local(trace, i, env).0,
        ExecutableQuery::Parametric(matrix) => tiered_decide_1(&matrix.instantiate(env)).0,
        ExecutableQuery::Neg(p) => !eval_program(p, trace, i, env),
        ExecutableQuery::Conj(p, q) => {
            eval_program(p, trace, i, env) && eval_program(q, trace, i, env)
        }
        ExecutableQuery::Disj(p, q) => {
            eval_program(p, trace, i, env) || eval_program(q, trace, i, env)
        }
        ExecutableQuery::Adom(p) => {
            let vals = trace.active_domain_values();
            vals.into_iter().any(|v| {
                let mut extended = Vec::with_capacity(env.len() + 1);
                extended.push(v);
                extended.extend_from_slice(env);
                eval_program(p, trace, i, &extended)
            })
        }
        ExecutableQuery::Prev(interval, p) => {
            if i > 0 {
                let delta = trace.ts[i].sub(&trace.ts[i - 1]);
                interval.contains(&delta) && eval_program(p, trace, i - 1, env)
            } else {
                false
            }
        }
        ExecutableQuery::Next(interval, p) => {
            if i + 1 < trace.ts.len() {
                let delta = trace.ts[i + 1].sub(&trace.ts[i]);
                interval.contains(&delta) && eval_program(p, trace, i + 1, env)
            } else {
                false
            }
        }
        ExecutableQuery::Once(interval, p) => (0..=i).any(|j| {
            let delta = trace.ts[i].sub(&trace.ts[j]);
            interval.contains(&delta) && eval_program(p, trace, j, env)
        }),
        ExecutableQuery::Eventually(interval, p) => (i..trace.ts.len()).any(|j| {
            let delta = trace.ts[j].sub(&trace.ts[i]);
            interval.contains(&delta) && eval_program(p, trace, j, env)
        }),
        ExecutableQuery::Since(interval, p, q) => (0..=i).any(|j| {
            let delta = trace.ts[i].sub(&trace.ts[j]);
            interval.contains(&delta)
                && eval_program(q, trace, j, env)
                && ((j + 1)..=i).all(|k| eval_program(p, trace, k, env))
        }),
        ExecutableQuery::Until(interval, p, q) => (i..trace.ts.len()).any(|j| {
            let delta = trace.ts[j].sub(&trace.ts[i]);
            interval.contains(&delta)
                && eval_program(q, trace, j, env)
                && (i..j).all(|k| eval_program(p, trace, k, env))
        }),
    }
}

fn eval_plan_impl(plan: &CTRAPlan, trace: &IndexedTrace, anchor: usize, env: &[ExactRat]) -> bool {
    let (window, local_idx) = trace.slice_trace(anchor, &plan.past, &plan.future);
    eval_program(&plan.body, &window, local_idx, env)
}
