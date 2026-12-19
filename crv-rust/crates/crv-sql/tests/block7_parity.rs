use std::collections::HashSet;

use crv_core::num::BigRat;
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Interval, Poly, RightBound, Snapshot,
    eval_core_no_ex_r, rqc_collapse_core_with, rqc_collapse_lia_philly, rqc_collapse_lra_philly,
};
use crv_sql::{
    DuckDbEngine, DuckDbIntStreamMonitor, DuckDbRealStreamMonitor, SqlArithTier, SqlExecError,
    SqlPlanMode, compile_int, compile_real, lia_sql, lra_sql, nra_sql,
};
use num_bigint::BigInt;
use num_rational::BigRational;

/// Simple deterministic PRNG (xorshift64*) for reproducible tests.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn range(&mut self, lo: usize, hi_incl: usize) -> usize {
        lo + (self.next_u64() as usize % (hi_incl - lo + 1))
    }
    fn chance_one_third(&mut self) -> bool {
        (self.next_u64() % 3) == 0
    }
}

fn r(n: i64) -> ExactRat {
    ExactRat::from_i64(n)
}

fn rq(n: i64, d: i64) -> ExactRat {
    ExactRat::new(n as i128, d as i128)
}

fn iv_closed(a: i64, b: i64) -> Interval {
    Interval::closed(r(a), r(b))
}

fn iv_open_closed(a: i64, b: i64) -> Interval {
    Interval {
        left: r(a),
        right: RightBound::Finite(r(b)),
        left_open: true,
        right_open: false,
    }
}

fn iv_closed_open(a: i64, b: i64) -> Interval {
    Interval {
        left: r(a),
        right: RightBound::Finite(r(b)),
        left_open: false,
        right_open: true,
    }
}

fn iv_open_open(a: i64, b: i64) -> Interval {
    Interval {
        left: r(a),
        right: RightBound::Finite(r(b)),
        left_open: true,
        right_open: true,
    }
}

fn iv_unbounded(a: i64, left_open: bool) -> Interval {
    Interval::unbounded(r(a), left_open)
}

fn iv_closed_rat(a: ExactRat, b: ExactRat) -> Interval {
    Interval::closed(a, b)
}

fn eval_real_oracle(f: &CoreFormula, trace: &IndexedTrace, env: &[ExactRat]) -> Vec<bool> {
    let collapsed = rqc_collapse_lra_philly(false, f)
        .or_else(|_| {
            rqc_collapse_core_with(false, f, None)
                .and_then(|c| c.try_into_formula())
                .map_err(|e| e.to_string())
        })
        .expect("oracle collapse");
    (0..trace.ts().len())
        .map(|i| eval_core_no_ex_r(&collapsed, trace, i, env).expect("oracle eval"))
        .collect()
}

fn eval_int_oracle(f: &IntFormula, trace: &IntIndexedTrace, env: &[ExactInt]) -> Vec<bool> {
    let collapsed = rqc_collapse_lia_philly(false, f).expect("oracle lia collapse");
    let plan = crv_core::compile_lia(&collapsed).ok();
    if let Some(p) = plan {
        return (0..trace.ts().len())
            .map(|i| crv_core::try_eval_lia_plan(&p, trace, i, env).expect("lia plan eval"))
            .collect();
    }
    // Direct recursive ground-truth evaluator for `NoExZ` formulas (supports unguarded/unbounded too).
    fn eval_at(f: &IntFormula, tr: &IntIndexedTrace, i: usize, env: &[ExactInt]) -> bool {
        match f {
            IntFormula::Atom(a) => a.eval_int(env).expect("atom eval"),
            IntFormula::Rel { rel, args } => {
                let tup: Vec<ExactInt> = args.iter().map(|&v| env[v].clone()).collect();
                tr.snapshots()[i].holds(rel, &tup)
            }
            IntFormula::Tp(v) => env[*v].eq_int(&ExactInt::from_usize(tr.base_idx() + i)),
            IntFormula::Neg(p) => !eval_at(p, tr, i, env),
            IntFormula::Conj(p, q) => eval_at(p, tr, i, env) && eval_at(q, tr, i, env),
            IntFormula::Disj(p, q) => eval_at(p, tr, i, env) || eval_at(q, tr, i, env),
            IntFormula::Prev(iv, p) => {
                i > 0 && iv.contains(&tr.ts()[i].sub(&tr.ts()[i - 1])) && eval_at(p, tr, i - 1, env)
            }
            IntFormula::Next(iv, p) => {
                i + 1 < tr.ts().len()
                    && iv.contains(&tr.ts()[i + 1].sub(&tr.ts()[i]))
                    && eval_at(p, tr, i + 1, env)
            }
            IntFormula::Once(iv, p) => (0..=i)
                .any(|j| iv.contains(&tr.ts()[i].sub(&tr.ts()[j])) && eval_at(p, tr, j, env)),
            IntFormula::Eventually(iv, p) => (i..tr.ts().len())
                .any(|j| iv.contains(&tr.ts()[j].sub(&tr.ts()[i])) && eval_at(p, tr, j, env)),
            IntFormula::Since(iv, p, q) => (0..=i).any(|j| {
                iv.contains(&tr.ts()[i].sub(&tr.ts()[j]))
                    && eval_at(q, tr, j, env)
                    && ((j + 1)..=i).all(|k| eval_at(p, tr, k, env))
            }),
            IntFormula::Until(iv, p, q) => (i..tr.ts().len()).any(|j| {
                iv.contains(&tr.ts()[j].sub(&tr.ts()[i]))
                    && eval_at(q, tr, j, env)
                    && (i..j).all(|k| eval_at(p, tr, k, env))
            }),
            IntFormula::ExAdom(p) => {
                let mut dom = Vec::new();
                for s in tr.snapshots() {
                    for v in s.active_domain_values() {
                        if !dom.iter().any(|x: &ExactInt| x.eq_int(&v)) {
                            dom.push(v);
                        }
                    }
                }
                dom.into_iter().any(|d| {
                    let mut ext = Vec::with_capacity(env.len() + 1);
                    ext.push(d);
                    ext.extend_from_slice(env);
                    eval_at(p, tr, i, &ext)
                })
            }
            IntFormula::ExZ(_) => unreachable!("collapsed"),
        }
    }
    (0..trace.ts().len())
        .map(|i| eval_at(&collapsed, trace, i, env))
        .collect()
}

fn assert_real_4way(
    eng: &mut DuckDbEngine,
    prog: &crv_sql::RealSqlProgram,
    trace: &IndexedTrace,
    expected: &[bool],
    label: &str,
) {
    let (v_ref, _) = eng
        .eval_real_trace(prog, trace, SqlPlanMode::Reference)
        .unwrap_or_else(|e| panic!("{label} Reference failed: {e}"));
    let (v_opt, _) = eng
        .eval_real_trace(prog, trace, SqlPlanMode::Optimized)
        .unwrap_or_else(|e| panic!("{label} Optimized failed: {e}"));
    let (v_big_ref, s_br) = eng
        .eval_real_trace_with_tier(prog, trace, SqlPlanMode::Reference, Some(SqlArithTier::ExactBigArith))
        .unwrap_or_else(|e| panic!("{label} ExactBigArith Reference failed: {e}"));
    let (v_big_opt, s_bo) = eng
        .eval_real_trace_with_tier(prog, trace, SqlPlanMode::Optimized, Some(SqlArithTier::ExactBigArith))
        .unwrap_or_else(|e| panic!("{label} ExactBigArith Optimized failed: {e}"));
    assert_eq!(s_br.arith_tier, SqlArithTier::ExactBigArith);
    assert_eq!(s_bo.arith_tier, SqlArithTier::ExactBigArith);
    assert_eq!(v_ref, expected, "{label}: Reference mismatch");
    assert_eq!(v_opt, expected, "{label}: Optimized mismatch");
    assert_eq!(v_big_ref, expected, "{label}: ExactBigArith Reference mismatch");
    assert_eq!(v_big_opt, expected, "{label}: ExactBigArith Optimized mismatch");
}

fn assert_int_4way(
    eng: &mut DuckDbEngine,
    prog: &crv_sql::IntSqlProgram,
    trace: &IntIndexedTrace,
    expected: &[bool],
    label: &str,
) {
    let (v_ref, _) = eng
        .eval_int_trace(prog, trace, SqlPlanMode::Reference)
        .unwrap_or_else(|e| panic!("{label} Reference failed: {e}"));
    let (v_opt, _) = eng
        .eval_int_trace(prog, trace, SqlPlanMode::Optimized)
        .unwrap_or_else(|e| panic!("{label} Optimized failed: {e}"));
    let (v_big_ref, s_br) = eng
        .eval_int_trace_with_tier(prog, trace, SqlPlanMode::Reference, Some(SqlArithTier::ExactBigArith))
        .unwrap_or_else(|e| panic!("{label} ExactBigArith Reference failed: {e}"));
    let (v_big_opt, s_bo) = eng
        .eval_int_trace_with_tier(prog, trace, SqlPlanMode::Optimized, Some(SqlArithTier::ExactBigArith))
        .unwrap_or_else(|e| panic!("{label} ExactBigArith Optimized failed: {e}"));
    assert_eq!(s_br.arith_tier, SqlArithTier::ExactBigArith);
    assert_eq!(s_bo.arith_tier, SqlArithTier::ExactBigArith);
    assert_eq!(v_ref, expected, "{label}: Reference mismatch");
    assert_eq!(v_opt, expected, "{label}: Optimized mismatch");
    assert_eq!(v_big_ref, expected, "{label}: ExactBigArith Reference mismatch");
    assert_eq!(v_big_opt, expected, "{label}: ExactBigArith Optimized mismatch");
}

#[test]
fn section5_random_100_traces_exact_reproduction() {
    // ∃_adom u. ∃z ∈ ℝ. z = u + 1 ∧ z > 0 ∧ (P(u) S_[0,2] Q(u))
    let f = CoreFormula::ExAdom(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Var(0),
            Poly::Add(Box::new(Poly::Var(1)), Box::new(Poly::Const(r(1)))),
        ))),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Gt,
                Poly::Var(0),
                Poly::Const(r(0)),
            ))),
            Box::new(CoreFormula::Since(
                iv_closed(0, 2),
                Box::new(CoreFormula::Rel {
                    rel: "P".into(),
                    args: vec![1],
                }),
                Box::new(CoreFormula::Rel {
                    rel: "Q".into(),
                    args: vec![1],
                }),
            )),
        )),
    )))));

    let prog = compile_real(&f, &[])
        .expect("compile_real ok")
        .expect("accepted by compile_real");
    assert_eq!(prog.backend_kind(), "lra");

    let mut eng = DuckDbEngine::new_in_memory(1).expect("engine");
    let mut rng = Rng::new(920);
    let mut total_positions = 0usize;

    for t_idx in 0..100 {
        let len = rng.range(1, 10);
        let mut ts_vals: Vec<i64> = (0..len).map(|_| rng.range(0, 5) as i64).collect();
        ts_vals.sort();
        let ts: Vec<ExactRat> = ts_vals.iter().copied().map(r).collect();

        let mut snaps = Vec::with_capacity(len);
        for i in 0..len {
            let mut s = Snapshot::new();
            if t_idx == 0 || (t_idx % 10 == 0 && i == 0) {
                snaps.push(s);
                continue;
            }
            let mut p_tups = Vec::new();
            let mut q_tups = Vec::new();
            for u in -2i64..=2 {
                if rng.chance_one_third() {
                    // Duplicate each fact twice per §5.
                    p_tups.push(vec![r(u)]);
                    p_tups.push(vec![r(u)]);
                }
                if rng.chance_one_third() {
                    q_tups.push(vec![r(u)]);
                    q_tups.push(vec![r(u)]);
                }
            }
            if !p_tups.is_empty() {
                s.insert("P", p_tups);
            }
            if !q_tups.is_empty() {
                s.insert("Q", q_tups);
            }
            snaps.push(s);
        }

        let trace = IndexedTrace::try_new(ts.clone(), snaps.clone(), 0).expect("trace wf");
        // Independent brute-force anchor+guard enumeration.
        let mut adom: HashSet<i64> = HashSet::new();
        for s in &snaps {
            for rel in ["P", "Q"] {
                for tup in s.tuples_for(rel) {
                    if let ExactRat::Small { num, den: 1 } = tup[0] {
                        adom.insert(num as i64);
                    }
                }
            }
        }
        let mut brute = vec![false; len];
        for i in 0..len {
            brute[i] = adom.iter().any(|&u| {
                u + 1 > 0
                    && (0..=i).any(|j| {
                        ts_vals[i] - ts_vals[j] <= 2
                            && snaps[j].holds("Q", &[r(u)])
                            && ((j + 1)..=i).all(|k| snaps[k].holds("P", &[r(u)]))
                    })
            });
        }
        let oracle = eval_real_oracle(&f, &trace, &[]);
        assert_eq!(brute, oracle, "brute vs crv-core mismatch on trace {t_idx}");
        assert_real_4way(&mut eng, &prog, &trace, &brute, &format!("s5_trace_{t_idx}"));
        total_positions += len;
    }
    assert!(total_positions >= 100);
}

#[test]
fn equal_timestamp_ties_all_six_temporal_ops() {
    // ts = [5, 5, 5, 6]
    let ts = vec![r(5), r(5), r(5), r(6)];
    let mk_snap = |p: bool, q: bool| {
        let mut s = Snapshot::new();
        if p {
            s.insert("P", vec![vec![r(1)]]);
        }
        if q {
            s.insert("Q", vec![vec![r(1)]]);
        }
        s
    };
    let snaps = vec![
        mk_snap(false, false), // 0
        mk_snap(true, false),  // 1
        mk_snap(false, true),  // 2
        mk_snap(true, false),  // 3
    ];
    let trace = IndexedTrace::try_new(ts, snaps, 0).unwrap();
    let p_atom = CoreFormula::Rel {
        rel: "P".into(),
        args: vec![0],
    };
    let q_atom = CoreFormula::Rel {
        rel: "Q".into(),
        args: vec![0],
    };
    let env = vec![r(1)];
    let mut eng = DuckDbEngine::new_in_memory(2).unwrap();

    let cases = vec![
        ("prev_0_0", CoreFormula::Prev(iv_closed(0, 0), Box::new(p_atom.clone())), vec![false, false, true, false]),
        ("next_0_0", CoreFormula::Next(iv_closed(0, 0), Box::new(p_atom.clone())), vec![true, false, false, false]),
        ("once_0_0", CoreFormula::Once(iv_closed(0, 0), Box::new(p_atom.clone())), vec![false, true, true, true]),
        ("eventually_0_0", CoreFormula::Eventually(iv_closed(0, 0), Box::new(p_atom.clone())), vec![true, true, false, true]),
        ("since_open_0_2", CoreFormula::Since(iv_open_closed(0, 2), Box::new(p_atom.clone()), Box::new(q_atom.clone())), vec![false, false, false, true]),
        ("until_0_0", CoreFormula::Until(iv_closed(0, 0), Box::new(p_atom.clone()), Box::new(q_atom.clone())), vec![false, true, true, false]),
        // j = i empty guard: q holds at 2, p fails at 2 -> Since_[0,0] and Until_[0,0] both true at 2!
        ("since_0_0_empty_guard", CoreFormula::Since(iv_closed(0, 0), Box::new(p_atom.clone()), Box::new(q_atom.clone())), vec![false, false, true, false]),
        // Open intervals (0,2), [0,2), (0,∞)
        ("once_open_open", CoreFormula::Once(iv_open_open(0, 2), Box::new(p_atom.clone())), vec![false, false, false, true]),
        ("eventually_closed_open", CoreFormula::Eventually(iv_closed_open(0, 1), Box::new(q_atom.clone())), vec![true, true, true, false]),
        ("once_unbounded_open", CoreFormula::Once(iv_unbounded(0, true), Box::new(q_atom.clone())), vec![false, false, false, true]),
        ("eventually_unbounded_closed", CoreFormula::Eventually(iv_unbounded(1, false), Box::new(p_atom)), vec![true, true, true, false]),
    ];

    for (name, f, expected) in cases {
        let prog = compile_real(&f, &env).unwrap().unwrap();
        assert_real_4way(&mut eng, &prog, &trace, &expected, name);
    }
}

#[test]
fn shared_witness_split_witness_trap() {
    // ∃_adom z. (Since_[0,2](P(z), Q(z)) ∧ z > 0) vs split witnesses:
    // At pos 0: Q(0), Q(1); at pos 1: P(0) only; at pos 2: P(1) only.
    // Wait: at pos 2, neither 0 nor 1 satisfies (P(z) S_[0,2] Q(z))!
    let ts = vec![r(0), r(1), r(2)];
    let mut s0 = Snapshot::new();
    s0.insert("Q", vec![vec![r(1)], vec![r(2)]]);
    let mut s1 = Snapshot::new();
    s1.insert("P", vec![vec![r(1)]]);
    let mut s2 = Snapshot::new();
    s2.insert("P", vec![vec![r(2)]]);
    let trace = IndexedTrace::try_new(ts, vec![s0, s1, s2], 0).unwrap();

    let f = CoreFormula::ExAdom(Box::new(CoreFormula::Since(
        iv_closed(0, 2),
        Box::new(CoreFormula::Rel {
            rel: "P".into(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Rel {
            rel: "Q".into(),
            args: vec![0],
        }),
    )));
    let prog = compile_real(&f, &[]).unwrap().unwrap();
    let expected = vec![true, true, false];
    let oracle = eval_real_oracle(&f, &trace, &[]);
    assert_eq!(expected, oracle);
    let mut eng = DuckDbEngine::new_in_memory(1).unwrap();
    assert_real_4way(&mut eng, &prog, &trace, &expected, "shared_witness");
}

#[test]
fn nra_mixed_degree_and_homogenization() {
    // ∃_adom x. ∃_adom y. x^2 + y^2 <= r^2 + 1 ∧ P(x) ∧ Q(y) with fractional r = 3/2 and data 1/2, 1/3, 5/6
    let f = CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Le,
            Poly::Add(
                Box::new(Poly::Mul(Box::new(Poly::Var(1)), Box::new(Poly::Var(1)))),
                Box::new(Poly::Mul(Box::new(Poly::Var(0)), Box::new(Poly::Var(0)))),
            ),
            Poly::Add(
                Box::new(Poly::Mul(Box::new(Poly::Var(2)), Box::new(Poly::Var(2)))),
                Box::new(Poly::Const(rq(1, 2))),
            ),
        ))),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "P".into(),
                args: vec![1],
            }),
            Box::new(CoreFormula::Rel {
                rel: "Q".into(),
                args: vec![0],
            }),
        )),
    )))));
    let env = vec![rq(3, 2)]; // r^2 + 1/2 = 9/4 + 1/2 = 11/4 = 2.75
    let ts = vec![rq(0, 1), rq(1, 3), rq(5, 6)];
    let mut s0 = Snapshot::new();
    s0.insert("P", vec![vec![rq(1, 1)], vec![rq(2, 1)]]);
    s0.insert("Q", vec![vec![rq(1, 1)], vec![rq(1, 2)]]); // 1 + 1 = 2 <= 2.75
    let mut s1 = Snapshot::new();
    s1.insert("P", vec![vec![rq(3, 2)]]); // 9/4 = 2.25
    s1.insert("Q", vec![vec![rq(1, 1)]]); // 2.25 + 1 = 3.25 > 2.75
    let mut s2 = Snapshot::new();
    s2.insert("P", vec![vec![rq(3, 2)]]);
    s2.insert("Q", vec![vec![rq(1, 2)]]); // 2.25 + 0.25 = 2.50 <= 2.75
    let trace = IndexedTrace::try_new(ts, vec![s0, s1, s2], 0).unwrap();

    let prog = nra_sql(false, &f, &env).unwrap();
    assert_eq!(prog.backend_kind(), "nra");
    let expected = vec![true, false, true];
    let mut eng = DuckDbEngine::new_in_memory(1).unwrap();
    assert_real_4way(&mut eng, &prog, &trace, &expected, "nra_circle_mixed_deg");

    // Also test nonlinear ExR target via compile_real (routes to nraSQL!).
    let f_exr = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Mul(Box::new(Poly::Var(0)), Box::new(Poly::Var(0))),
            Poly::Const(r(4)),
        ))),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Gt,
            Poly::Var(0),
            Poly::Const(r(0)),
        ))),
    )));
    let prog_exr = compile_real(&f_exr, &[]).unwrap().unwrap();
    assert_eq!(prog_exr.backend_kind(), "nra");
    let tr_one = IndexedTrace::try_new(vec![r(0)], vec![Snapshot::new()], 0).unwrap();
    assert_real_4way(&mut eng, &prog_exr, &tr_one, &[true], "nra_exr_sqrt4");
}

#[test]
fn lia_negative_values_and_congruences() {
    // ∃_adom u. P(u) ∧ (u ≡ -1 (mod 5)) ∧ (u - 7 ≡ -3 (mod 4))
    // Note: u ≡ 4 (mod 5) and u ≡ 0 (mod 4) => u ∈ {-16, 4, 24, ...}
    let f = IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Rel {
            rel: "P".into(),
            args: vec![0],
        }),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::congr(
                IntPoly::Var(0),
                5,
                ExactInt::from_i64(-1),
            ))),
            Box::new(IntFormula::Atom(IntArithAtom::congr(
                IntPoly::Sub(Box::new(IntPoly::Var(0)), Box::new(IntPoly::Const(ExactInt::from_i64(7)))),
                4,
                ExactInt::from_i64(-3),
            ))),
        )),
    )));
    let prog = compile_int(&f, &[]).unwrap().unwrap();
    let ts = vec![r(-10), r(-5), r(-5), r(0), r(2)];
    let mk = |vals: &[i64]| {
        let mut s = IntSnapshot::new();
        s.insert(
            "P",
            vals.iter().map(|&v| vec![ExactInt::from_i64(v)]).collect(),
        );
        s
    };
    let snaps = vec![
        mk(&[-1]),   // -1 ≡ 4 (5), -1 ≡ 3 (4) -> false
        mk(&[-16]),  // -16 ≡ 4 (5), -16 ≡ 0 (4) -> true
        mk(&[-6]),   // -6 ≡ 4 (5), -6 ≡ 2 (4) -> false
        mk(&[4]),    // true
        mk(&[-20]),  // 0 (5), 0 (4) -> false
    ];
    let trace = IntIndexedTrace::try_new(ts, snaps, 0).unwrap();
    let expected = eval_int_oracle(&f, &trace, &[]);
    assert_eq!(expected, vec![false, true, false, true, false]);
    let mut eng = DuckDbEngine::new_in_memory(1).unwrap();
    assert_int_4way(&mut eng, &prog, &trace, &expected, "lia_neg_congr");

    // Also test ExZ LIA collapse with negative congruence and temporal Since.
    let f_exz = IntFormula::ExAdom(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::Var(0),
            IntPoly::Add(Box::new(IntPoly::Var(1)), Box::new(IntPoly::Const(ExactInt::from_i64(-3)))),
        ))),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::congr(
                IntPoly::Var(0),
                3,
                ExactInt::from_i64(-2),
            ))),
            Box::new(IntFormula::Since(
                iv_closed(0, 5),
                Box::new(IntFormula::Rel {
                    rel: "P".into(),
                    args: vec![1],
                }),
                Box::new(IntFormula::Rel {
                    rel: "P".into(),
                    args: vec![1],
                }),
            )),
        )),
    )))));
    let prog_exz = lia_sql(false, &f_exz, &[]).unwrap();
    let exp_exz = eval_int_oracle(&f_exz, &trace, &[]);
    assert_int_4way(&mut eng, &prog_exz, &trace, &exp_exz, "lia_exz_neg");
}

#[test]
fn overflow_gt_128bit_triggers_exact_big_arith() {
    let huge_num: BigInt = BigInt::from(1i128) << 150u32;
    let huge_rat = ExactRat::Big(BigRat(BigRational::new(huge_num.clone(), BigInt::from(3))));
    let huge_rat_plus1 = ExactRat::Big(BigRat(BigRational::new(huge_num.clone() + 3, BigInt::from(3))));

    let f = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "P".into(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Gt,
            Poly::Var(0),
            Poly::Var(1),
        ))),
    )));
    let prog = compile_real(&f, &[huge_rat.clone()]).unwrap().unwrap();
    let mut s0 = Snapshot::new();
    s0.insert("P", vec![vec![huge_rat.clone()]]);
    let mut s1 = Snapshot::new();
    s1.insert("P", vec![vec![huge_rat_plus1]]);
    let trace = IndexedTrace::try_new(vec![r(0), r(1)], vec![s0, s1], 0).unwrap();

    let mut eng = DuckDbEngine::new_in_memory(1).unwrap();
    let (v_ref, s_ref) = eng.eval_real_trace(&prog, &trace, SqlPlanMode::Reference).unwrap();
    let (v_opt, s_opt) = eng.eval_real_trace(&prog, &trace, SqlPlanMode::Optimized).unwrap();
    assert_eq!(s_ref.arith_tier, SqlArithTier::ExactBigArith);
    assert_eq!(s_opt.arith_tier, SqlArithTier::ExactBigArith);
    assert_eq!(v_ref, vec![false, true]);
    assert_eq!(v_opt, vec![false, true]);

    // Int > 128-bit overflow fallback.
    let big_i = ExactInt::from_bigint(BigInt::from(1i128) << 140u32);
    let big_i_p1 = ExactInt::from_bigint((BigInt::from(1i128) << 140u32) + 1);
    let fi = IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Rel {
            rel: "P".into(),
            args: vec![0],
        }),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Gt,
            IntPoly::Var(0),
            IntPoly::Var(1),
        ))),
    )));
    let progi = compile_int(&fi, &[big_i.clone()]).unwrap().unwrap();
    let mut is0 = IntSnapshot::new();
    is0.insert("P", vec![vec![big_i]]);
    let mut is1 = IntSnapshot::new();
    is1.insert("P", vec![vec![big_i_p1]]);
    let itrace = IntIndexedTrace::try_new(vec![r(0), r(1)], vec![is0, is1], 0).unwrap();
    let (iv, is) = eng.eval_int_trace(&progi, &itrace, SqlPlanMode::Optimized).unwrap();
    assert_eq!(is.arith_tier, SqlArithTier::ExactBigArith);
    assert_eq!(iv, vec![false, true]);
}

#[test]
fn unaccepted_fragments_return_none_never_false() {
    // Real: Tp bound by ExR
    let f_real_bad = CoreFormula::ExR(Box::new(CoreFormula::Tp(0)));
    assert!(compile_real(&f_real_bad, &[]).unwrap().is_none());

    // Int: Tp bound by ExZ
    let f_int_tp = IntFormula::ExZ(Box::new(IntFormula::Tp(0)));
    assert!(compile_int(&f_int_tp, &[]).unwrap().is_none());

    // Int: nonlinear ExZ
    let f_int_nl = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::cmp(
        CmpOp::Eq,
        IntPoly::Mul(Box::new(IntPoly::Var(0)), Box::new(IntPoly::Var(0))),
        IntPoly::Const(ExactInt::from_i64(4)),
    ))));
    assert!(compile_int(&f_int_nl, &[]).unwrap().is_none());
}

#[test]
fn window_locality_and_past_and_watermark_stability() {
    // Real two-sided guarded formula: Once_[0,2] P(u) ∧ Eventually_[0,1] Q(u)
    let f = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Once(
            iv_closed(0, 2),
            Box::new(CoreFormula::Rel {
                rel: "P".into(),
                args: vec![0],
            }),
        )),
        Box::new(CoreFormula::Eventually(
            iv_closed(0, 1),
            Box::new(CoreFormula::Rel {
                rel: "Q".into(),
                args: vec![0],
            }),
        )),
    )));
    let prog = compile_real(&f, &[]).unwrap().unwrap();
    assert!(prog.event_guarded_adom());
    assert!(!prog.is_past_only());
    let ts: Vec<ExactRat> = vec![0, 1, 1, 2, 4, 5].into_iter().map(r).collect();
    let snaps: Vec<Snapshot> = (0..6)
        .map(|i| {
            let mut s = Snapshot::new();
            if i == 1 || i == 4 {
                s.insert("P", vec![vec![r(7)]]);
            }
            if i == 2 || i == 5 {
                s.insert("Q", vec![vec![r(7)]]);
            }
            s
        })
        .collect();
    let trace = IndexedTrace::try_new(ts, snaps, 10).unwrap();
    let mut eng = DuckDbEngine::new_in_memory(1).unwrap();
    let (full, _) = eng.eval_real_trace(&prog, &trace, SqlPlanMode::Optimized).unwrap();
    for a in 0..trace.ts().len() {
        let win = eng.eval_real_window(&prog, &trace, a, SqlPlanMode::Optimized).unwrap();
        assert_eq!(win, full[a], "real window mismatch at anchor {a}");
    }

    // Int two-sided window locality
    let fi = IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Rel {
            rel: "P".into(),
            args: vec![0],
        }),
        Box::new(IntFormula::Eventually(
            iv_closed(0, 2),
            Box::new(IntFormula::Rel {
                rel: "Q".into(),
                args: vec![0],
            }),
        )),
    )));
    let progi = compile_int(&fi, &[]).unwrap().unwrap();
    let its = vec![r(0), r(1), r(3), r(4)];
    let isnaps = vec![
        {
            let mut s = IntSnapshot::new();
            s.insert("P", vec![vec![ExactInt::from_i64(3)]]);
            s
        },
        IntSnapshot::new(),
        {
            let mut s = IntSnapshot::new();
            s.insert("Q", vec![vec![ExactInt::from_i64(3)]]);
            s
        },
        IntSnapshot::new(),
    ];
    let itrace = IntIndexedTrace::try_new(its, isnaps, 5).unwrap();
    let (ifull, _) = eng.eval_int_trace(&progi, &itrace, SqlPlanMode::Optimized).unwrap();
    for a in 0..itrace.ts().len() {
        let win = eng.eval_int_window(&progi, &itrace, a, SqlPlanMode::Optimized).unwrap();
        assert_eq!(win, ifull[a], "int window mismatch at anchor {a}");
    }

    // past_stable prefix extension
    let fp = CoreFormula::ExAdom(Box::new(CoreFormula::Since(
        iv_closed(0, 2),
        Box::new(CoreFormula::Rel {
            rel: "P".into(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Rel {
            rel: "Q".into(),
            args: vec![0],
        }),
    )));
    let progp = compile_real(&fp, &[]).unwrap().unwrap();
    let pref = IndexedTrace::try_new(
        trace.ts()[..3].to_vec(),
        trace.snapshots()[..3].to_vec(),
        0,
    )
    .unwrap();
    let ext = IndexedTrace::try_new(trace.ts().to_vec(), trace.snapshots().to_vec(), 0).unwrap();
    let (vp, _) = eng.eval_real_trace(&progp, &pref, SqlPlanMode::Optimized).unwrap();
    let (ve, _) = eng.eval_real_trace(&progp, &ext, SqlPlanMode::Optimized).unwrap();
    assert_eq!(vp, ve[..3]);

    // watermark_stable strict `>` vs non-strict `=` counterexample with Next_[0,0]
    let fnx = CoreFormula::Next(
        iv_closed(0, 0),
        Box::new(CoreFormula::Rel {
            rel: "P".into(),
            args: vec![0],
        }),
    );
    let prognx = compile_real(&fnx, &[r(1)]).unwrap().unwrap();
    let base_tr = IndexedTrace::try_new(vec![r(5)], vec![Snapshot::new()], 0).unwrap();
    let mut s_p = Snapshot::new();
    s_p.insert("P", vec![vec![r(1)]]);
    // Equal timestamp extension (= 5 + 0): verdict FLIPS from false to true!
    let eq_ext = IndexedTrace::try_new(vec![r(5), r(5)], vec![Snapshot::new(), s_p.clone()], 0).unwrap();
    // Strictly greater timestamp extension (> 5 + 0): verdict STAYS false!
    let gt_ext = IndexedTrace::try_new(vec![r(5), r(6)], vec![Snapshot::new(), s_p], 0).unwrap();
    let (vb, _) = eng.eval_real_trace(&prognx, &base_tr, SqlPlanMode::Optimized).unwrap();
    let (veq, _) = eng.eval_real_trace(&prognx, &eq_ext, SqlPlanMode::Optimized).unwrap();
    let (vgt, _) = eng.eval_real_trace(&prognx, &gt_ext, SqlPlanMode::Optimized).unwrap();
    assert_eq!(vb[0], false);
    assert_eq!(veq[0], true, "equal timestamp breaks non-strict watermark");
    assert_eq!(vgt[0], false, "strict '>' watermark preserves verdict");
}

#[test]
fn streaming_monitors_microbatch_parity_and_rejections() {
    // Real streaming monitor B ∈ {1, 7, 32}
    let fp = CoreFormula::ExAdom(Box::new(CoreFormula::Since(
        iv_closed(0, 3),
        Box::new(CoreFormula::Rel {
            rel: "P".into(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Rel {
            rel: "Q".into(),
            args: vec![0],
        }),
    )));
    let prog = compile_real(&fp, &[]).unwrap().unwrap();

    // Reject non-PastOnly, unbounded, and unguarded.
    let f_future = CoreFormula::Eventually(iv_closed(0, 1), Box::new(CoreFormula::Rel { rel: "P".into(), args: vec![0] }));
    assert!(DuckDbRealStreamMonitor::try_new(compile_real(&f_future, &[r(1)]).unwrap().unwrap(), 1).is_err());
    let f_unbounded = CoreFormula::Once(iv_unbounded(0, false), Box::new(CoreFormula::Rel { rel: "P".into(), args: vec![0] }));
    assert!(DuckDbRealStreamMonitor::try_new(compile_real(&f_unbounded, &[r(1)]).unwrap().unwrap(), 1).is_err());
    let f_unguarded = CoreFormula::ExAdom(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Gt,
        Poly::Var(0),
        Poly::Const(r(0)),
    ))));
    assert!(DuckDbRealStreamMonitor::try_new(compile_real(&f_unguarded, &[]).unwrap().unwrap(), 1).is_err());

    let mut rng = Rng::new(42);
    let n = 80usize;
    let mut ts_acc = 0i64;
    let mut events = Vec::with_capacity(n);
    for _ in 0..n {
        ts_acc += rng.range(0, 2) as i64;
        let mut s = Snapshot::new();
        let mut ps = Vec::new();
        let mut qs = Vec::new();
        for u in 0..4i64 {
            if rng.next_u64() % 2 == 0 {
                ps.push(vec![r(u)]);
            }
            if rng.next_u64() % 4 == 0 {
                qs.push(vec![r(u)]);
            }
        }
        if !ps.is_empty() {
            s.insert("P", ps);
        }
        if !qs.is_empty() {
            s.insert("Q", qs);
        }
        events.push((r(ts_acc), s));
    }
    let full_trace = IndexedTrace::try_new(
        events.iter().map(|(t, _)| t.clone()).collect(),
        events.iter().map(|(_, s)| s.clone()).collect(),
        0,
    )
    .unwrap();
    let mut eng = DuckDbEngine::new_in_memory(1).unwrap();
    let (expected, _) = eng.eval_real_trace(&prog, &full_trace, SqlPlanMode::Optimized).unwrap();

    for batch_size in [1usize, 7, 32] {
        let mut mon = DuckDbRealStreamMonitor::try_new(prog.clone(), 1).unwrap();
        let mut got = Vec::new();
        for chunk in events.chunks(batch_size) {
            let (out, _ns) = mon.step_batch(chunk).unwrap();
            got.extend(out);
        }
        assert_eq!(got, expected, "real stream mismatch for B={batch_size}");
    }

    // Int streaming monitor B ∈ {1, 7, 32}
    let fi = IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Once(
            iv_closed(0, 3),
            Box::new(IntFormula::Rel {
                rel: "P".into(),
                args: vec![0],
            }),
        )),
        Box::new(IntFormula::Atom(IntArithAtom::congr(
            IntPoly::Var(0),
            3,
            ExactInt::from_i64(-1),
        ))),
    )));
    let progi = compile_int(&fi, &[]).unwrap().unwrap();
    let mut ievents = Vec::with_capacity(n);
    for (t, s) in &events {
        let mut is = IntSnapshot::new();
        let tups = s
            .tuples_for("P")
            .iter()
            .map(|row| {
                row.iter()
                    .map(|q| match q {
                        ExactRat::Small { num, .. } => ExactInt::from_i128(*num),
                        _ => unreachable!(),
                    })
                    .collect()
            })
            .collect::<Vec<_>>();
        if !tups.is_empty() {
            is.insert("P", tups);
        }
        ievents.push((t.clone(), is));
    }
    let full_itrace = IntIndexedTrace::try_new(
        ievents.iter().map(|(t, _)| t.clone()).collect(),
        ievents.iter().map(|(_, s)| s.clone()).collect(),
        0,
    )
    .unwrap();
    let (iexpected, _) = eng.eval_int_trace(&progi, &full_itrace, SqlPlanMode::Optimized).unwrap();
    for batch_size in [1usize, 7, 32] {
        let mut mon = DuckDbIntStreamMonitor::try_new(progi.clone(), 1).unwrap();
        let mut got = Vec::new();
        for chunk in ievents.chunks(batch_size) {
            let (out, _ns) = mon.step_batch(chunk).unwrap();
            got.extend(out);
        }
        assert_eq!(got, iexpected, "int stream mismatch for B={batch_size}");
    }
}

#[test]
fn sep_tp_validation_and_adom_isolation() {
    let mut eng = DuckDbEngine::new_in_memory(1).unwrap();

    // sep_tp = true real LRA & NRA must reject trace missing global timepoints in adom.
    let f_real_tp = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Tp(0)),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Var(0),
            Poly::Const(r(1)),
        ))),
    )));
    let prog_lra = lra_sql(true, &f_real_tp, &[]).unwrap();
    let prog_nra = nra_sql(true, &f_real_tp, &[]).unwrap();
    let bad_tr = IndexedTrace::try_new(vec![r(0), r(1)], vec![Snapshot::new(), Snapshot::new()], 0).unwrap();
    assert!(matches!(
        eng.eval_real_trace(&prog_lra, &bad_tr, SqlPlanMode::Optimized),
        Err(SqlExecError::TimesNotInDataDomain)
    ));
    assert!(matches!(
        eng.eval_real_trace(&prog_nra, &bad_tr, SqlPlanMode::Optimized),
        Err(SqlExecError::TimesNotInDataDomain)
    ));
    let mut sg = Snapshot::new();
    sg.insert("G", vec![vec![r(0)], vec![r(1)]]);
    let ok_tr = IndexedTrace::try_new(vec![r(10), r(20)], vec![sg, Snapshot::new()], 0).unwrap();
    assert_real_4way(&mut eng, &prog_lra, &ok_tr, &[false, true], "lra_sep_tp_ok");
    assert_real_4way(&mut eng, &prog_nra, &ok_tr, &[false, true], "nra_sep_tp_ok");

    // sep_tp = true int LIA
    let f_int_tp = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Tp(0)),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::Var(0),
            IntPoly::Const(ExactInt::from_i64(6)),
        ))),
    )));
    let prog_lia = lia_sql(true, &f_int_tp, &[]).unwrap();
    let bad_itr = IntIndexedTrace::try_new(vec![r(0)], vec![IntSnapshot::new()], 5).unwrap();
    assert!(matches!(
        eng.eval_int_trace(&prog_lia, &bad_itr, SqlPlanMode::Optimized),
        Err(SqlExecError::TimesNotInDataDomain)
    ));
    let mut isg = IntSnapshot::new();
    isg.insert("G", vec![vec![ExactInt::from_i64(5)], vec![ExactInt::from_i64(6)]]);
    let ok_itr = IntIndexedTrace::try_new(vec![r(0), r(1)], vec![isg, IntSnapshot::new()], 5).unwrap();
    assert_int_4way(&mut eng, &prog_lia, &ok_itr, &[false, true], "lia_sep_tp_ok");

    // adom isolation:
    // - unmentioned relation `U` contributes `42` to adom
    // - timestamps (`99`), pos (`0`), global_pos (`7`) do NOT enter adom
    // - absent relation `Missing` creates empty table without error
    let f_adom = CoreFormula::ExAdom(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Var(0),
        Poly::Const(r(42)),
    ))));
    let f_ts_excl = CoreFormula::ExAdom(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Var(0),
        Poly::Const(r(99)),
    ))));
    let f_gpos_excl = CoreFormula::ExAdom(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Var(0),
        Poly::Const(r(7)),
    ))));
    let f_absent = CoreFormula::Rel {
        rel: "Missing".into(),
        args: vec![0],
    };
    let mut s_u = Snapshot::new();
    s_u.insert("U", vec![vec![r(42)]]);
    let iso_tr = IndexedTrace::try_new(vec![r(99)], vec![s_u], 7).unwrap();
    assert_real_4way(&mut eng, &compile_real(&f_adom, &[]).unwrap().unwrap(), &iso_tr, &[true], "adom_unmentioned_in");
    assert_real_4way(&mut eng, &compile_real(&f_ts_excl, &[]).unwrap().unwrap(), &iso_tr, &[false], "adom_ts_excl");
    assert_real_4way(&mut eng, &compile_real(&f_gpos_excl, &[]).unwrap().unwrap(), &iso_tr, &[false], "adom_gpos_excl");
    assert_real_4way(&mut eng, &compile_real(&f_absent, &[r(42)]).unwrap().unwrap(), &iso_tr, &[false], "absent_rel");
}

#[test]
fn alternating_runs_since_until_and_helpers_smoke() {
    // Stress ASOF LEFT JOIN on p_runs with alternating T/F pattern and fractional timestamps.
    let n = 64usize;
    let ts: Vec<ExactRat> = (0..n).map(|i| rq(i as i64, 3)).collect();
    let snaps: Vec<Snapshot> = (0..n)
        .map(|i| {
            let mut s = Snapshot::new();
            if i % 2 == 0 {
                s.insert("P", vec![vec![r(1)]]);
            }
            if i % 3 == 0 {
                s.insert("Q", vec![vec![r(1)]]);
            }
            s
        })
        .collect();
    let trace = IndexedTrace::try_new(ts, snaps, 0).unwrap();
    let mut eng = DuckDbEngine::new_in_memory(2).unwrap();
    for f in [
        CoreFormula::Since(
            iv_closed_rat(rq(1, 3), rq(5, 3)),
            Box::new(CoreFormula::Rel { rel: "P".into(), args: vec![0] }),
            Box::new(CoreFormula::Rel { rel: "Q".into(), args: vec![0] }),
        ),
        CoreFormula::Until(
            iv_closed_rat(rq(0, 1), rq(4, 3)),
            Box::new(CoreFormula::Rel { rel: "P".into(), args: vec![0] }),
            Box::new(CoreFormula::Rel { rel: "Q".into(), args: vec![0] }),
        ),
    ] {
        let prog = compile_real(&f, &[r(1)]).unwrap().unwrap();
        let exp = eval_real_oracle(&f, &trace, &[r(1)]);
        assert_real_4way(&mut eng, &prog, &trace, &exp, "alternating_runs");
    }

    // Smoke-test DuckDbEngine safe SQL helpers and version.
    let ver = eng.duckdb_version().unwrap();
    assert!(!ver.is_empty());
    eng.exec_sql("CREATE TABLE helper_t (ts BIGINT, id BIGINT, u VARCHAR, ok BOOLEAN);").unwrap();
    eng.append_rows_ts_id_str_bool("helper_t", &[(1, 10, "alice", true), (2, 11, "bob", false)]).unwrap();
    let bools = eng.query_bools("SELECT ok FROM helper_t ORDER BY ts").unwrap();
    assert_eq!(bools, vec![true, false]);
}

#[test]
fn opt_layer2_layer3_suite2_and_suite3_parity() {
    let mut eng = DuckDbEngine::new_in_memory(2).unwrap();

    // 1. Q-CALIB (strictly monotone AND tied [5,5] timestamps, plus fractional data)
    let q_calib = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Ge, Poly::Var(0), Poly::Const(r(-1))))),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Le, Poly::Var(0), Poly::Const(r(1))))),
        )),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_closed(0, 10),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
                CoreFormula::Conj(
                    Box::new(CoreFormula::Rel { rel: "Reading".into(), args: vec![2, 1, 0] }),
                    Box::new(CoreFormula::Neg(Box::new(CoreFormula::Conj(
                        Box::new(CoreFormula::Atom(ArithAtom::new(
                            CmpOp::Le,
                            Poly::Sub(Box::new(Poly::Sub(Box::new(Poly::Var(2)), Box::new(Poly::Var(3)))), Box::new(Poly::Var(1))),
                            Poly::Var(0),
                        ))),
                        Box::new(CoreFormula::Atom(ArithAtom::new(
                            CmpOp::Le,
                            Poly::Sub(Box::new(Poly::Var(1)), Box::new(Poly::Sub(Box::new(Poly::Var(2)), Box::new(Poly::Var(3))))),
                            Poly::Var(0),
                        ))),
                    )))),
                ),
            ))))))),
        )))),
    )));
    let p_calib = compile_real(&q_calib, &[]).unwrap().unwrap();
    let mk_calib_snap = |x: i64, y: i64, t: i64| {
        let mut s = Snapshot::new();
        s.insert("Reading", vec![vec![rq(x, 10), rq(y, 10), rq(t, 10)]]);
        s
    };
    let calib_mono = IndexedTrace::try_new(
        vec![r(0), r(1), r(12)],
        vec![mk_calib_snap(15, 10, 2), mk_calib_snap(9, 10, 1), mk_calib_snap(15, 10, 2)],
        0,
    ).unwrap();
    // Tick 0: [0.3, 0.7] ∩ [-1,1] => true
    // Tick 1: [0.3, 0.7] ∩ [-0.2, 0.0] => false
    // Tick 2: expired, [0.3, 0.7] => true
    assert_real_4way(&mut eng, &p_calib, &calib_mono, &[true, false, true], "q_calib_mono");
    // Tied timestamps [5, 5, 16]: pos 0 must NOT see pos 1!
    let calib_tied = IndexedTrace::try_new(
        vec![r(5), r(5), r(16)],
        vec![mk_calib_snap(15, 10, 2), mk_calib_snap(9, 10, 1), Snapshot::new()],
        0,
    ).unwrap();
    let (vc_ref, _) = eng.eval_real_trace(&p_calib, &calib_tied, SqlPlanMode::Reference).unwrap();
    let (vc_opt, _) = eng.eval_real_trace(&p_calib, &calib_tied, SqlPlanMode::Optimized).unwrap();
    assert_eq!(vc_ref, vec![true, false, true]);
    assert_eq!(vc_opt, vec![true, false, true]);

    // 2. Q-FX (singleton punctured by Stale, recovery, plus tied timestamps)
    let q_fx = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_closed(0, 10),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
                CoreFormula::Conj(
                    Box::new(CoreFormula::Rel { rel: "Q".into(), args: vec![1, 0] }),
                    Box::new(CoreFormula::Neg(Box::new(CoreFormula::Conj(
                        Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Le, Poly::Sub(Box::new(Poly::Var(2)), Box::new(Poly::Var(1))), Poly::Var(0)))),
                        Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Le, Poly::Sub(Box::new(Poly::Var(1)), Box::new(Poly::Var(2))), Poly::Var(0)))),
                    )))),
                ),
            ))))),
        )))),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_closed(0, 10),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Rel { rel: "Stale".into(), args: vec![0] }),
                Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Eq, Poly::Var(1), Poly::Var(0)))),
            )))),
        )))),
    )));
    let p_fx = compile_real(&q_fx, &[]).unwrap().unwrap();
    let mut fx_s0 = Snapshot::new();
    fx_s0.insert("Q", vec![vec![r(101), r(0)]]);
    let mut fx_s1 = Snapshot::new();
    fx_s1.insert("Stale", vec![vec![r(101)]]);
    let fx_tr = IndexedTrace::try_new(vec![r(0), r(1), r(12)], vec![fx_s0.clone(), fx_s1.clone(), Snapshot::new()], 0).unwrap();
    assert_real_4way(&mut eng, &p_fx, &fx_tr, &[true, false, true], "q_fx_mono");
    let fx_tied = IndexedTrace::try_new(vec![r(5), r(5), r(16)], vec![fx_s0, fx_s1, Snapshot::new()], 0).unwrap();
    let (vf_ref, _) = eng.eval_real_trace(&p_fx, &fx_tied, SqlPlanMode::Reference).unwrap();
    let (vf_opt, _) = eng.eval_real_trace(&p_fx, &fx_tied, SqlPlanMode::Optimized).unwrap();
    assert_eq!(vf_ref, vec![true, false, true]);
    assert_eq!(vf_opt, vec![true, false, true]);

    // 3. Q-SPLIT (LIA with z ≡ 0 mod 2)
    let q_split = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::congr(IntPoly::Var(0), 2, ExactInt::zero()))),
        Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
            iv_closed(0, 10),
            Box::new(IntFormula::ExAdom(Box::new(IntFormula::ExAdom(Box::new(
                IntFormula::Conj(
                    Box::new(IntFormula::Rel { rel: "Order".into(), args: vec![1, 0] }),
                    Box::new(IntFormula::Neg(Box::new(IntFormula::Conj(
                        Box::new(IntFormula::Atom(IntArithAtom::cmp(CmpOp::Le, IntPoly::Var(1), IntPoly::Var(2)))),
                        Box::new(IntFormula::Atom(IntArithAtom::cmp(CmpOp::Le, IntPoly::Var(2), IntPoly::Var(0)))),
                    )))),
                ),
            ))))),
        )))),
    )));
    let p_split = compile_int(&q_split, &[]).unwrap().unwrap();
    let mut sp0 = IntSnapshot::new();
    sp0.insert("Order", vec![vec![ExactInt::from_i64(2), ExactInt::from_i64(4)]]);
    let mut sp1 = IntSnapshot::new();
    sp1.insert("Order", vec![vec![ExactInt::from_i64(3), ExactInt::from_i64(3)]]);
    let sp_tr = IntIndexedTrace::try_new(vec![r(0), r(1), r(12)], vec![sp0.clone(), sp1.clone(), IntSnapshot::new()], 0).unwrap();
    assert_int_4way(&mut eng, &p_split, &sp_tr, &[true, false, true], "q_split_lia");
    // Tied timestamps [5, 5, 16]: pos 0 must NOT see pos 1!
    let sp_tied = IntIndexedTrace::try_new(vec![r(5), r(5), r(16)], vec![sp0, sp1, IntSnapshot::new()], 0).unwrap();
    let (vsp_ref, _) = eng.eval_int_trace(&p_split, &sp_tied, SqlPlanMode::Reference).unwrap();
    let (vsp_opt, s_sp) = eng.eval_int_trace(&p_split, &sp_tied, SqlPlanMode::Optimized).unwrap();
    assert_eq!(s_sp.arith_tier, SqlArithTier::ScaledHugeInt);
    assert_eq!(vsp_ref, vec![true, false, true]);
    assert_eq!(vsp_opt, vec![true, false, true]);

    // 4. Q-CROSS (half-line Since, shared witness + j=i empty guard + empty Action gap)
    let q_cross = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv_closed(0, 10),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "Action".into(), args: vec![0] }),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Ge, Poly::Var(1), Poly::Var(0)))),
        )))),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "Auth".into(), args: vec![1, 0] }),
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Ge, Poly::Var(2), Poly::Var(1)))),
                Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Le, Poly::Var(2), Poly::Var(0)))),
            )),
        )))))),
    )));
    let p_cross = compile_real(&q_cross, &[]).unwrap().unwrap();
    let mut cr0 = Snapshot::new();
    cr0.insert("Auth", vec![vec![r(2), r(4)]]);
    let mut cr1 = Snapshot::new();
    cr1.insert("Action", vec![vec![r(3)]]);
    let mut cr2 = Snapshot::new();
    cr2.insert("Action", vec![vec![r(6)]]);
    let mut cr3 = Snapshot::new();
    cr3.insert("Auth", vec![vec![r(1), r(5)]]);
    let cr_tr = IndexedTrace::try_new(vec![r(0), r(1), r(2), r(3)], vec![cr0, cr1, cr2, cr3], 0).unwrap();
    assert_real_4way(&mut eng, &p_cross, &cr_tr, &[true, true, false, true], "q_cross_since");

    // 5. Q-ENERGY & Q-CIRCLE (even-square bijection `w = r^2`)
    let q_energy = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Gt, Poly::Var(0), Poly::Const(r(0))))),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Le, Poly::Var(0), Poly::Const(r(10))))),
        )),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_closed(0, 10),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
                CoreFormula::Conj(
                    Box::new(CoreFormula::Rel { rel: "Vel".into(), args: vec![1, 0] }),
                    Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Le,
                        Poly::Add(
                            Box::new(Poly::Mul(Box::new(Poly::Var(1)), Box::new(Poly::Var(1)))),
                            Box::new(Poly::Mul(Box::new(Poly::Var(0)), Box::new(Poly::Var(0)))),
                        ),
                        Poly::Mul(Box::new(Poly::Var(2)), Box::new(Poly::Var(2))),
                    ))))),
                ),
            ))))),
        )))),
    )));
    let p_energy = compile_real(&q_energy, &[]).unwrap().unwrap();
    let mut en0 = Snapshot::new();
    en0.insert("Vel", vec![vec![r(6), r(8)]]); // 36+64 = 100 <= 10^2
    let mut en1 = Snapshot::new();
    en1.insert("Vel", vec![vec![r(7), r(8)]]); // 49+64 = 113 > 10^2
    let en_tr = IndexedTrace::try_new(vec![r(0), r(1), r(12)], vec![en0, en1, Snapshot::new()], 0).unwrap();
    let (ve_opt, s_en) = eng.eval_real_trace(&p_energy, &en_tr, SqlPlanMode::Optimized).unwrap();
    assert_eq!(s_en.arith_tier, SqlArithTier::ScaledHugeInt, "Q-ENERGY should hit ScaledHugeInt via orig Layer 2");
    assert_eq!(ve_opt, vec![true, false, true]);
    assert_eq!(ve_opt, eval_real_oracle(&q_energy, &en_tr, &[]));

    let q_circle = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Ge, Poly::Var(0), Poly::Const(r(1))))),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Le, Poly::Var(0), Poly::Const(r(5))))),
        )),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_closed(0, 10),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
                CoreFormula::Conj(
                    Box::new(CoreFormula::Rel { rel: "Pos".into(), args: vec![1, 0] }),
                    Box::new(CoreFormula::Neg(Box::new(CoreFormula::Conj(
                        Box::new(CoreFormula::Atom(ArithAtom::new(
                            CmpOp::Le,
                            Poly::Sub(Box::new(Poly::Mul(Box::new(Poly::Var(2)), Box::new(Poly::Var(2)))), Box::new(Poly::Const(r(1)))),
                            Poly::Add(Box::new(Poly::Mul(Box::new(Poly::Var(1)), Box::new(Poly::Var(1)))), Box::new(Poly::Mul(Box::new(Poly::Var(0)), Box::new(Poly::Var(0))))),
                        ))),
                        Box::new(CoreFormula::Atom(ArithAtom::new(
                            CmpOp::Le,
                            Poly::Add(Box::new(Poly::Mul(Box::new(Poly::Var(1)), Box::new(Poly::Var(1)))), Box::new(Poly::Mul(Box::new(Poly::Var(0)), Box::new(Poly::Var(0))))),
                            Poly::Add(Box::new(Poly::Mul(Box::new(Poly::Var(2)), Box::new(Poly::Var(2)))), Box::new(Poly::Const(r(1)))),
                        ))),
                    )))),
                ),
            ))))),
        )))),
    )));
    let p_circle = compile_real(&q_circle, &[]).unwrap().unwrap();
    let mut ci0 = Snapshot::new();
    ci0.insert("Pos", vec![vec![r(3), r(0)]]); // d^2 = 9 => r^2 in [8, 10]
    let mut ci1 = Snapshot::new();
    ci1.insert("Pos", vec![vec![r(4), r(0)]]); // d^2 = 16 => r^2 in [15, 17] -> empty
    let ci_tr = IndexedTrace::try_new(vec![r(0), r(1), r(12)], vec![ci0, ci1, Snapshot::new()], 0).unwrap();
    let (vci_opt, s_ci) = eng.eval_real_trace(&p_circle, &ci_tr, SqlPlanMode::Optimized).unwrap();
    assert_eq!(s_ci.arith_tier, SqlArithTier::ScaledHugeInt, "Q-CIRCLE should hit ScaledHugeInt via orig Layer 2");
    assert_eq!(vci_opt, vec![true, false, true]);
    assert_eq!(vci_opt, eval_real_oracle(&q_circle, &ci_tr, &[]));

    // 6. Verify `st_lo = -i128::MAX` with congruence `z ≡ 1 (mod 5)` falls back cleanly without overflow.
    let q_edge = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::Var(0),
            IntPoly::Const(ExactInt::from_i128(-i128::MAX)),
        ))),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::congr(
                IntPoly::Var(0),
                5,
                ExactInt::from_i64(1),
            ))),
            Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
                iv_closed(0, 10),
                Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                    Box::new(IntFormula::Rel { rel: "B".into(), args: vec![0] }),
                    Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(IntArithAtom::cmp(
                        CmpOp::Le,
                        IntPoly::Var(1),
                        IntPoly::Var(0),
                    ))))),
                )))),
            )))),
        )),
    )));
    let p_edge = compile_int(&q_edge, &[]).unwrap().unwrap();
    let mut eb_unsat = IntSnapshot::new();
    // -i128::MAX ≡ 3 (mod 5), so [-i128::MAX, -i128::MAX+2] has residues {3,4,0} -> no z ≡ 1 (mod 5).
    eb_unsat.insert("B", vec![vec![ExactInt::from_i128(-i128::MAX + 2)]]);
    let etr_unsat = IntIndexedTrace::try_new(vec![r(0)], vec![eb_unsat], 0).unwrap();
    let (ve_u, s_u) = eng.eval_int_trace(&p_edge, &etr_unsat, SqlPlanMode::Optimized).unwrap();
    assert_eq!(s_u.arith_tier, SqlArithTier::ExactBigArith);
    assert_eq!(ve_u, vec![false]);
    let mut eb_sat = IntSnapshot::new();
    // -i128::MAX + 3 ≡ 1 (mod 5) lies inside [-i128::MAX, -i128::MAX + 3].
    eb_sat.insert("B", vec![vec![ExactInt::from_i128(-i128::MAX + 3)]]);
    let etr_sat = IntIndexedTrace::try_new(vec![r(0)], vec![eb_sat], 0).unwrap();
    let (ve_s, s_s) = eng.eval_int_trace(&p_edge, &etr_sat, SqlPlanMode::Optimized).unwrap();
    assert_eq!(s_s.arith_tier, SqlArithTier::ExactBigArith);
    assert_eq!(ve_s, vec![true]);
}
