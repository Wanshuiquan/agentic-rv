use std::fs;
use std::path::PathBuf;

use crv_bench::z3_oracle::{
    Z3Status, core_formula_to_smt_query, parse_core_formula_spec_iter, run_z3_queries,
};
use crv_cli::schema::parse_core_trace_str;
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactRat, IndexedTrace, Interval, Poly, RightBound, Snapshot,
    compile_lra, eval_plan,
};
use crv_smt_baseline::{IncrementalZ3Monitor, Z3BaselineConfig, Z3Logic, Z3Mode};

fn bench_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../benchmarks")
}

fn load_p3_3e_formula() -> CoreFormula {
    let p_raw = fs::read_to_string(bench_root().join("policies/p3_3e_since_shared_witness.json"))
        .expect("read p3_3e policy");
    let spec = parse_core_formula_spec_iter(&p_raw).expect("parse p3_3e policy");
    spec.to_core_formula().expect("to_core_formula")
}

fn check_since_shared_parity(
    iv: &Interval,
    lhs: &CoreFormula,
    rhs: &CoreFormula,
    full_formula: &CoreFormula,
    trace: &IndexedTrace,
    rebuild_factor: usize,
    min_rebuild_cap: usize,
) {
    let plan = compile_lra(full_formula).expect("compile_lra");
    let queries: Vec<_> = (0..trace.ts().len())
        .map(|i| core_formula_to_smt_query(full_formula, trace, i, &[]))
        .collect::<Result<Vec<_>, _>>()
        .expect("core_formula_to_smt_query");
    let oracle = run_z3_queries(&queries, 2000).expect("z3_oracle");

    let adom = trace.active_domain_values();
    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut monitor = IncrementalZ3Monitor::new(Z3BaselineConfig {
            mode,
            logic: if mode == Z3Mode::IncQf {
                Z3Logic::QfLra
            } else {
                Z3Logic::Lra
            },
            rebuild_factor,
            min_rebuild_cap,
            timeout_ms: 2000,
        });

        for i in 0..trace.ts().len() {
            let core_v = eval_plan(&plan, trace, i, &[]);
            let inc_v = monitor
                .step_since_shared(
                    trace.ts()[i].clone(),
                    iv,
                    lhs,
                    rhs,
                    &trace.snapshots()[i],
                    &adom,
                    &[],
                )
                .expect("step_since_shared")
                .as_bool();
            let oracle_v = match oracle[i] {
                Z3Status::Sat => Some(true),
                Z3Status::Unsat => Some(false),
                Z3Status::Unknown | Z3Status::Timeout => None,
            };
            assert_eq!(
                inc_v,
                Some(core_v),
                "inc ({mode:?}) vs core mismatch at step {i}"
            );
            assert_eq!(oracle_v, Some(core_v), "oracle vs core mismatch at step {i}");
        }
        if trace.ts().len() > min_rebuild_cap * rebuild_factor {
            assert!(
                monitor.rebuild_count() > 0,
                "expected rebuilds for {mode:?} (retired={}, active={})",
                monitor.retired_count(),
                monitor.active_len()
            );
        }
    }
}

#[test]
fn p3_3e_split_trap_and_shared_ok_parity() {
    let formula = load_p3_3e_formula();
    let CoreFormula::ExR(inner) = &formula else {
        panic!("expected outer ExR");
    };
    let CoreFormula::Since(iv, lhs, rhs) = inner.as_ref() else {
        panic!("expected Since");
    };

    for (trace_rel, expected) in [
        ("traces/micro/p3_3e_since_split_trap.jsonl", vec![true, false]),
        ("traces/micro/p3_3e_since_shared_ok.jsonl", vec![true, true]),
    ] {
        let t_raw = fs::read_to_string(bench_root().join(trace_rel)).expect("read trace");
        let trace = parse_core_trace_str(&t_raw).expect("parse trace");
        check_since_shared_parity(iv, lhs, rhs, &formula, &trace, 2, 1);

        let plan = compile_lra(&formula).expect("compile");
        for (i, &exp) in expected.iter().enumerate() {
            assert_eq!(eval_plan(&plan, &trace, i, &[]), exp);
        }
    }
}

#[test]
fn since_shared_witness_ties_delayed_activation_and_rebuilds() {
    // ∃x. (ExAdom(A(v0) && x = v0) S_(1, 3] ExAdom(B(v0) && x = v0))
    let iv = Interval {
        left: ExactRat::from_i64(1),
        right: RightBound::Finite(ExactRat::from_i64(3)),
        left_open: true,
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
    let full = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv.clone(),
        Box::new(lhs.clone()),
        Box::new(rhs.clone()),
    )));

    // Simultaneous ties at ts=0,0,1,1,2,3,4,5 + witness switching + delayed activation (0 ∉ (1,3])
    let timestamps = [0, 0, 1, 1, 2, 3, 4, 5, 6];
    let mut snaps = Vec::new();
    for (idx, _t) in timestamps.iter().enumerate() {
        let mut s = Snapshot::new();
        match idx {
            0 => s.insert("B", vec![vec![ExactRat::from_i64(42)]]),
            1 => {
                s.insert("A", vec![vec![ExactRat::from_i64(42)]]);
                s.insert("B", vec![vec![ExactRat::from_i64(99)]]);
            }
            2 | 3 | 4 => s.insert("A", vec![vec![ExactRat::from_i64(42)]]),
            5 => {
                s.insert("A", vec![vec![ExactRat::from_i64(42)]]);
                s.insert("B", vec![vec![ExactRat::from_i64(7)]]);
            }
            6 => s.insert("A", vec![vec![ExactRat::from_i64(7)]]),
            7 => s.insert("A", vec![vec![ExactRat::from_i64(7)]]),
            _ => s.insert("A", vec![vec![ExactRat::from_i64(123)]]),
        }
        snaps.push(s);
    }

    let trace = IndexedTrace::try_new(
        timestamps.iter().map(|&t| ExactRat::from_i64(t)).collect(),
        snaps,
        0,
    )
    .expect("valid trace");

    // Force multiple periodic rebuilds with rebuild_factor=1, min_rebuild_cap=2
    check_since_shared_parity(&iv, &lhs, &rhs, &full, &trace, 1, 2);
}

#[test]
fn since_shared_witness_right_open_expiration() {
    // ∃x. (A(x) S_[0, 2) B(x)): at ts=2, anchor at ts=0 has dt=2 which is excluded by right_open=true.
    let iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(2)),
        left_open: false,
        right_open: true,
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
    let full = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv.clone(),
        Box::new(lhs.clone()),
        Box::new(rhs.clone()),
    )));

    let mut s0 = Snapshot::new();
    s0.insert("B", vec![vec![ExactRat::from_i64(5)]]);
    let mut s1 = Snapshot::new();
    s1.insert("A", vec![vec![ExactRat::from_i64(5)]]);
    let mut s2 = Snapshot::new();
    s2.insert("A", vec![vec![ExactRat::from_i64(5)]]);

    let trace = IndexedTrace::try_new(
        vec![
            ExactRat::from_i64(0),
            ExactRat::from_i64(1),
            ExactRat::from_i64(2),
        ],
        vec![s0, s1, s2],
        0,
    )
    .expect("valid trace");

    check_since_shared_parity(&iv, &lhs, &rhs, &full, &trace, 2, 4);
}
