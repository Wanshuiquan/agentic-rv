#![forbid(unsafe_code)]

use std::process::Command;

use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Interval, Poly, Snapshot,
};
use crv_cuda::HellyEventInput;
use crv_smt_baseline::paper_eval::{
    Rq4Config, run_bench_rq4_with_bin, run_rq2_mem_cell, run_rq4_rss_cell,
};
use crv_smt_baseline::{IncrementalZ3Monitor, Z3BaselineConfig};

#[test]
fn round22_m01_z3_config_validate_checked_mul_and_atomic_overflow_rejection() {
    assert!(Z3BaselineConfig::default().validate(1_000).is_ok());

    let zero_rf = Z3BaselineConfig {
        rebuild_factor: 0,
        ..Z3BaselineConfig::default()
    };
    assert!(zero_rf.validate(100).is_err());

    let zero_cap = Z3BaselineConfig {
        min_rebuild_cap: 0,
        ..Z3BaselineConfig::default()
    };
    assert!(zero_cap.validate(100).is_err());

    let overflow_cfg = Z3BaselineConfig {
        rebuild_factor: usize::MAX,
        min_rebuild_cap: 64,
        ..Z3BaselineConfig::default()
    };
    assert!(overflow_cfg.validate(10).is_err());
    assert!(
        IncrementalZ3Monitor::try_new(overflow_cfg).is_err(),
        "try_new must reject overflowing rebuild threshold config"
    );

    // Constructing via `new` with overflowing rebuild_factor must still fail atomically at step time
    // with ZERO state mutation (M-11) and zero panic/wrap.
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let true_core = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let core_tr = IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
    let true_int = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::constant(ExactInt::zero()),
        rhs: IntPoly::constant(ExactInt::zero()),
    });
    let int_tr =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0).unwrap();
    let helly_in = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![],
    };

    let mut mon_h = IncrementalZ3Monitor::new(overflow_cfg);
    assert!(mon_h.step_helly_event(ExactRat::zero(), &iv, &helly_in).is_err());
    assert_eq!(mon_h.next_event_id(), 0);
    assert_eq!(mon_h.active_len(), 0);

    let mut mon_s = IncrementalZ3Monitor::new(overflow_cfg);
    assert!(
        mon_s
            .step_since_shared(
                ExactRat::zero(),
                &iv,
                &true_core,
                &true_core,
                &Snapshot::new(),
                &[],
                &[]
            )
            .is_err()
    );
    assert_eq!(mon_s.next_event_id(), 0);
    assert_eq!(mon_s.active_len(), 0);

    let mut mon_c = IncrementalZ3Monitor::new(overflow_cfg);
    assert!(mon_c.try_step_core_at(&true_core, &core_tr, 0, &[]).is_err());
    assert_eq!(mon_c.next_event_id(), 0);
    assert_eq!(mon_c.active_len(), 0);

    let mut mon_i = IncrementalZ3Monitor::new(overflow_cfg);
    assert!(mon_i.try_step_int_at(&true_int, &int_tr, 0, &[]).is_err());
    assert_eq!(mon_i.next_event_id(), 0);
    assert_eq!(mon_i.active_len(), 0);
}

#[test]
fn round22_m01_rss_checkpoints_bounds_and_cli_rebuild_overflow_rejected() {
    // Library rejections without `.max(1)` silent clamping
    assert!(run_rq4_rss_cell("window_buffer_evict", 10, 0).is_err());
    assert!(run_rq4_rss_cell("window_buffer_evict", 10, 11).is_err());
    assert!(run_rq4_rss_cell("no_evict_baseline", 10, 11).is_err());
    assert!(run_rq4_rss_cell("no_evict_baseline", 600_000, 500_001).is_err());

    // Zero events / out-of-range rebuild_factor in run_rq2_mem_cell
    assert!(run_rq2_mem_cell("Q-FX", "agentic-rv", 10, 100, 100, usize::MAX).is_err());

    let out_dir = std::env::temp_dir().join(format!(
        "crv_r22_smt_m01_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let bin = env!("CARGO_BIN_EXE_crv-smt-baseline");
    assert!(
        run_bench_rq4_with_bin(
            &Rq4Config {
                events: 100,
                rss_events: 10,
                rss_checkpoints: 11,
            },
            &out_dir,
            Some(std::path::Path::new(bin)),
        )
        .is_err()
    );

    let umax = usize::MAX.to_string();
    let bad_cli_cases: &[Vec<&str>] = &[
        vec![
            "bench-rq4",
            "--events",
            "100",
            "--rss-events",
            "10",
            "--rss-checkpoints",
            "11",
        ],
        vec![
            "rq4-rss-cell",
            "--variant",
            "window_buffer_evict",
            "--rss-events",
            "10",
            "--rss-checkpoints",
            "11",
        ],
        vec![
            "rq4-rss-cell",
            "--variant",
            "no_evict_baseline",
            "--rss-events",
            "600000",
            "--rss-checkpoints",
            "500001",
        ],
        vec![
            "bench-window",
            "--window",
            "10",
            "--events",
            "100",
            "--rebuild-factor",
            &umax,
        ],
        vec![
            "bench-multitenant",
            "--tenants",
            "2",
            "--events",
            "100",
            "--window",
            "10",
            "--rebuild-factor",
            &umax,
        ],
        vec![
            "bench-rq2",
            "--windows",
            "10",
            "--events",
            "100",
            "--tail-events",
            "100",
            "--rebuild-factor",
            &umax,
        ],
        vec![
            "rq2-mem-cell",
            "--workload",
            "Q-FX",
            "--engine",
            "agentic-rv",
            "--window",
            "10",
            "--events",
            "100",
            "--rebuild-factor",
            &umax,
        ],
    ];
    for args in bad_cli_cases {
        let out = Command::new(bin)
            .args(args)
            .output()
            .expect("spawn crv-smt-baseline");
        assert!(
            !out.status.success(),
            "expected non-zero exit for `{}`",
            args.join(" ")
        );
    }
    let _ = std::fs::remove_dir_all(&out_dir);
}
