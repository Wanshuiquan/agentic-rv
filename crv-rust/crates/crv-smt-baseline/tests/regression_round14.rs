#![forbid(unsafe_code)]

use std::time::Instant;

use crv_bench::z3_oracle::{
    SmtQuery, Z3Status, core_formula_to_smt_query, parse_core_formula_spec_iter, run_z3_queries,
};
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Interval, Poly, RightBound, Snapshot,
};
use crv_smt_baseline::suite2::{
    parse_int_formula_spec_iter, parse_lia_policy_file_iter, run_z3_lia_oracle,
    run_z3_lia_raw_assertions, try_int_formula_smt,
};

const DEEP_CHAIN: usize = 32_768;

fn run_on_2mib_stack<F: FnOnce() + Send + 'static>(name: &str, f: F) {
    std::thread::Builder::new()
        .name(name.to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(f)
        .expect("spawn 2 MiB thread")
        .join()
        .expect("2 MiB thread panicked");
}

fn iv_zero_zero() -> Interval {
    Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::zero()),
        left_open: false,
        right_open: false,
    }
}

fn build_deep_core_neg_json(depth: usize) -> String {
    let prefix = "{\"kind\":\"neg\",\"inner\":".repeat(depth);
    let leaf = "{\"kind\":\"atom\",\"op\":\"eq\",\"lhs\":{\"kind\":\"const\",\"value\":0},\"rhs\":{\"kind\":\"const\",\"value\":0}}";
    let suffix = "}".repeat(depth);
    let mut s = String::with_capacity(prefix.len() + leaf.len() + suffix.len());
    s.push_str(&prefix);
    s.push_str(leaf);
    s.push_str(&suffix);
    s
}

fn build_deep_lia_policy_json(depth: usize) -> String {
    let head = "{\"logic\":\"LIA\",\"formula\":";
    let prefix = "{\"op\":\"Neg\",\"sub\":".repeat(depth);
    let leaf = "{\"op\":\"IntCmp\",\"poly\":{\"constant\":\"0\",\"terms\":[]},\"cmp\":\"eq\"}";
    let suffix = "}".repeat(depth);
    let tail = "}";
    let mut s = String::with_capacity(
        head.len() + prefix.len() + leaf.len() + suffix.len() + tail.len(),
    );
    s.push_str(head);
    s.push_str(&prefix);
    s.push_str(leaf);
    s.push_str(&suffix);
    s.push_str(tail);
    s
}

fn build_deep_int_spec_json(depth: usize) -> String {
    let prefix = "{\"op\":\"Neg\",\"sub\":".repeat(depth);
    let leaf = "{\"op\":\"IntCmp\",\"poly\":{\"constant\":\"0\",\"terms\":[]},\"cmp\":\"eq\"}";
    let suffix = "}".repeat(depth);
    let mut s = String::with_capacity(prefix.len() + leaf.len() + suffix.len());
    s.push_str(&prefix);
    s.push_str(leaf);
    s.push_str(&suffix);
    s
}

#[test]
fn round14_m2_2mib_stack_core_and_lia_deep_chains_and_json() {
    run_on_2mib_stack("round14_m2_deep", || {
        let core_trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");
        let int_trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                .expect("int trace");
        let iv = iv_zero_zero();

        // CoreFormula Neg^32768(Prev_[0,0](0=0)) & ExR^32768(0=0)
        let core_zero_eq = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::constant(ExactRat::zero()),
            rhs: Poly::constant(ExactRat::zero()),
        });
        let mut core_neg_even =
            CoreFormula::Prev(iv.clone(), Box::new(core_zero_eq.clone()));
        for _ in 0..DEEP_CHAIN {
            core_neg_even = CoreFormula::Neg(Box::new(core_neg_even));
        }
        let q_core = core_formula_to_smt_query(&core_neg_even, &core_trace, 0, &[])
            .expect("core Neg^32768");
        assert_eq!(q_core.assertion, "false");
        assert_eq!(
            run_z3_queries(&[q_core], 5000).expect("z3 core Neg^32768"),
            vec![Z3Status::Unsat]
        );

        let mut core_ex = core_zero_eq;
        for _ in 0..DEEP_CHAIN {
            core_ex = CoreFormula::ExR(Box::new(core_ex));
        }
        let t0 = Instant::now();
        let q_ex = core_formula_to_smt_query(&core_ex, &core_trace, 0, &[])
            .expect("core ExR^32768");
        let elapsed = t0.elapsed();
        assert_eq!(q_ex.skolem_vars.len(), DEEP_CHAIN);
        assert!(
            elapsed.as_secs_f64() < 0.2,
            "core_formula_to_smt_query ExR^{DEEP_CHAIN} took {elapsed:?} (>= 0.2s)"
        );

        // IntFormula Neg^32768(Prev_[0,0](0=0)) & Neg^32767(Prev_[0,0](0=0))
        let int_zero_eq = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::constant(ExactInt::zero()),
            rhs: IntPoly::constant(ExactInt::zero()),
        });
        let mut int_neg_even = IntFormula::Prev(iv.clone(), Box::new(int_zero_eq.clone()));
        let mut int_neg_odd = IntFormula::Prev(iv, Box::new(int_zero_eq.clone()));
        for _ in 0..DEEP_CHAIN {
            int_neg_even = IntFormula::Neg(Box::new(int_neg_even));
        }
        for _ in 0..(DEEP_CHAIN - 1) {
            int_neg_odd = IntFormula::Neg(Box::new(int_neg_odd));
        }
        let smt_even = try_int_formula_smt(&int_neg_even, &int_trace, 0, &[])
            .expect("int Neg^32768");
        let smt_odd = try_int_formula_smt(&int_neg_odd, &int_trace, 0, &[])
            .expect("int Neg^32767");
        assert_eq!(smt_even, "false");
        assert_eq!(smt_odd, "(not false)");
        assert_eq!(
            run_z3_lia_raw_assertions(&[smt_even, smt_odd], 5000).expect("z3 lia neg"),
            vec![false, true]
        );

        // IntFormula Conj^32768 / Disj^32768 / Add^32768 / ExZ^1024 on 2 MiB stack
        let mut int_add_lhs = IntPoly::constant(ExactInt::zero());
        for _ in 0..DEEP_CHAIN {
            int_add_lhs =
                IntPoly::Add(Box::new(int_add_lhs), Box::new(IntPoly::constant(ExactInt::zero())));
        }
        let int_deep_add = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: int_add_lhs,
            rhs: IntPoly::constant(ExactInt::zero()),
        });
        let smt_add =
            try_int_formula_smt(&int_deep_add, &int_trace, 0, &[]).expect("int Add^32768");
        assert_eq!(
            run_z3_lia_raw_assertions(&[smt_add], 5000).expect("z3 lia add"),
            vec![true]
        );

        let mut int_conj = int_zero_eq.clone();
        let mut int_disj = int_zero_eq.clone();
        for _ in 1..DEEP_CHAIN {
            int_conj = IntFormula::Conj(Box::new(int_conj), Box::new(int_zero_eq.clone()));
            int_disj = IntFormula::Disj(Box::new(int_disj), Box::new(int_zero_eq.clone()));
        }
        let smt_conj =
            try_int_formula_smt(&int_conj, &int_trace, 0, &[]).expect("int Conj^32768");
        let smt_disj =
            try_int_formula_smt(&int_disj, &int_trace, 0, &[]).expect("int Disj^32768");
        assert_eq!(
            run_z3_lia_raw_assertions(&[smt_conj, smt_disj], 5000).expect("z3 lia conj/disj"),
            vec![true, true]
        );

        let mut int_ex = int_zero_eq;
        for _ in 0..1_024 {
            int_ex = IntFormula::ExZ(Box::new(int_ex));
        }
        assert!(try_int_formula_smt(&int_ex, &int_trace, 0, &[]).is_ok());

        // Deep JSON parsing (> 128 serde cap) for both CoreFormulaSpec and LiaPolicyFileSpec/IntFormulaSpec
        let core_spec = parse_core_formula_spec_iter(&build_deep_core_neg_json(DEEP_CHAIN))
            .expect("parse deep CoreFormulaSpec");
        let core_f = core_spec.to_core_formula().expect("to_core_formula");
        let q_core_json =
            core_formula_to_smt_query(&core_f, &core_trace, 0, &[]).expect("smt core json");
        assert_eq!(
            run_z3_queries(&[q_core_json], 5000).expect("z3 core json"),
            vec![Z3Status::Sat]
        );

        let lia_policy = parse_lia_policy_file_iter(&build_deep_lia_policy_json(DEEP_CHAIN))
            .expect("parse deep LiaPolicyFileSpec");
        assert_eq!(lia_policy.logic, "LIA");
        let lia_f = lia_policy.formula.to_int_formula().expect("to_int_formula");
        let smt_lia_json =
            try_int_formula_smt(&lia_f, &int_trace, 0, &[]).expect("smt lia json");
        assert_eq!(
            run_z3_lia_raw_assertions(&[smt_lia_json], 5000).expect("z3 lia json"),
            vec![true]
        );

        let int_spec = parse_int_formula_spec_iter(&build_deep_int_spec_json(DEEP_CHAIN))
            .expect("parse deep IntFormulaSpec");
        let _ = int_spec.to_int_formula().expect("to_int_formula spec");
    });
}

#[test]
fn round14_m3_rejects_oob_tp_and_dead_branches_cleanly() {
    run_on_2mib_stack("round14_m3_oob_errors", || {
        let core_trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");
        let int_trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                .expect("int trace");
        let iv = iv_zero_zero();

        // CoreFormula errors: Tp(1) with env=[], Prev_[0,0](Tp(1)) at i=0, Tp(usize::MAX)
        assert!(core_formula_to_smt_query(&CoreFormula::Tp(1), &core_trace, 0, &[]).is_err());
        assert!(
            core_formula_to_smt_query(
                &CoreFormula::Prev(iv.clone(), Box::new(CoreFormula::Tp(1))),
                &core_trace,
                0,
                &[],
            )
            .is_err()
        );
        assert!(
            core_formula_to_smt_query(
                &CoreFormula::Tp(usize::MAX),
                &core_trace,
                0,
                &[ExactRat::zero()],
            )
            .is_err()
        );

        // IntFormula errors: Tp(1) with env=[], Prev_[0,0](Tp(1)) at i=0, ExAdom(Tp(1)) on empty adom,
        // Tp(usize::MAX) with env=["x"], Prev_[0,0](zero-modulus), deep Neg^32768(Prev_[0,0](Tp(1)))
        assert!(try_int_formula_smt(&IntFormula::Tp(1), &int_trace, 0, &[]).is_err());
        assert!(
            try_int_formula_smt(
                &IntFormula::Prev(iv.clone(), Box::new(IntFormula::Tp(1))),
                &int_trace,
                0,
                &[],
            )
            .is_err()
        );
        assert!(
            try_int_formula_smt(
                &IntFormula::ExAdom(Box::new(IntFormula::Tp(1))),
                &int_trace,
                0,
                &[],
            )
            .is_err()
        );
        assert!(
            try_int_formula_smt(
                &IntFormula::Tp(usize::MAX),
                &int_trace,
                0,
                &["x".to_string()],
            )
            .is_err()
        );
        let bad_congr = IntFormula::Atom(IntArithAtom::Congr {
            expr: IntPoly::constant(ExactInt::zero()),
            modulus: 0,
            rem: ExactInt::zero(),
        });
        assert!(
            try_int_formula_smt(
                &IntFormula::Prev(iv.clone(), Box::new(bad_congr)),
                &int_trace,
                0,
                &[],
            )
            .is_err()
        );
        let mut deep_bad_int = IntFormula::Prev(iv, Box::new(IntFormula::Tp(1)));
        for _ in 0..DEEP_CHAIN {
            deep_bad_int = IntFormula::Neg(Box::new(deep_bad_int));
        }
        assert!(try_int_formula_smt(&deep_bad_int, &int_trace, 0, &[]).is_err());
    });
}

#[test]
fn round14_m3_pipe_deadlock_25000_queries_core_and_lia() {
    let core_queries: Vec<SmtQuery> = (0..25_000)
        .map(|_| SmtQuery {
            skolem_vars: Vec::new(),
            assertion: "true".to_string(),
        })
        .collect();
    let core_statuses =
        run_z3_queries(&core_queries, 30_000).expect("25k run_z3_queries must not deadlock");
    assert_eq!(core_statuses.len(), 25_000);
    assert!(core_statuses.iter().all(|s| *s == Z3Status::Sat));

    let lia_raw = vec!["true".to_string(); 25_000];
    let lia_raw_res = run_z3_lia_raw_assertions(&lia_raw, 30_000)
        .expect("25k run_z3_lia_raw_assertions must not deadlock");
    assert_eq!(lia_raw_res.len(), 25_000);
    assert!(lia_raw_res.iter().all(|&b| b));

    let ts: Vec<ExactRat> = (0..25_000).map(|i| ExactRat::from_i64(i as i64)).collect();
    let snaps: Vec<IntSnapshot> = (0..25_000).map(|_| IntSnapshot::new()).collect();
    let int_trace = IntIndexedTrace::try_new(ts, snaps, 0).expect("25k int_trace");
    let int_true = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::constant(ExactInt::zero()),
        rhs: IntPoly::constant(ExactInt::zero()),
    });
    let lia_oracle_res =
        run_z3_lia_oracle(&int_true, &int_trace, 30_000).expect("25k run_z3_lia_oracle");
    assert_eq!(lia_oracle_res.len(), 25_000);
    assert!(lia_oracle_res.iter().all(|&b| b));
}
