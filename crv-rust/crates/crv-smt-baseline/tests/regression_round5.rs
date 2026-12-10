use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{ExactRat, Interval, RightBound};
use crv_cuda::HellyEventInput;
use crv_smt_baseline::paper_eval::{
    count_bool_parity_mismatches, count_online_vs_ref_and_z3, count_z3_parity_mismatches,
    eval_naive_event_stream_rescan, eval_naive_ts_event_stream_rescan, run_helly_agentic,
};
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig, Z3Logic, Z3Mode};

fn mode_cfg(mode: Z3Mode) -> Z3BaselineConfig {
    Z3BaselineConfig {
        mode,
        logic: if mode == Z3Mode::IncQf {
            Z3Logic::QfLra
        } else {
            Z3Logic::Lra
        },
        rebuild_factor: 2,
        min_rebuild_cap: 4,
        timeout_ms: 2000,
    }
}

#[test]
fn round5_single_event_multi_exclusion_event_level_naive_parity_zero_mismatch() {
    // Exact Round-5 Finding #7 reproduction:
    // Single event: x >= 0 && x <= 0 && excluded = [0, 1].
    // Previously `eval_naive_window_rescan(helly_stream_to_contribs(..))` yielded [true, false] (len 2),
    // causing `count_online_vs_ref_and_z3` to report a false mismatch=1 against [false].
    let ev = HellyEventInput {
        guard_ok: true,
        lowers: vec![LowerBound::Finite {
            val: ExactRat::zero(),
            strict: false,
        }],
        uppers: vec![UpperBound::Finite {
            val: ExactRat::zero(),
            strict: false,
        }],
        excluded: vec![ExactRat::zero(), ExactRat::one()],
    };
    let ts_stream = vec![(ExactRat::zero(), ev.clone())];
    let raw_stream = vec![ev];
    let window_size = 4usize;
    let horizon = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64((window_size - 1) as i64)),
        left_open: false,
        right_open: false,
    };

    let (_, agentic) = run_helly_agentic(&ts_stream, window_size);
    let naive = eval_naive_event_stream_rescan(&raw_stream, window_size);
    let ts_naive = eval_naive_ts_event_stream_rescan(&ts_stream, window_size);
    assert_eq!(agentic, vec![false]);
    assert_eq!(naive, vec![false]);
    assert_eq!(ts_naive, vec![false]);

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut z3 = IncrementalZ3Monitor::new(mode_cfg(mode));
        let zv = z3
            .step_helly_event(ExactRat::zero(), &horizon, &ts_stream[0].1)
            .expect("step_helly_event");
        assert_eq!(zv, StepVerdict::Unsat);
        let z3_verdicts = vec![zv];
        assert_eq!(count_bool_parity_mismatches(&agentic, &naive), 0);
        assert_eq!(count_z3_parity_mismatches(&z3_verdicts, &naive, true), 0);
        assert_eq!(
            count_online_vs_ref_and_z3(&agentic, &naive, &z3_verdicts, true),
            0,
            "Round-5 event-level parity ({mode:?}) must report 0 mismatch"
        );
    }
}

#[test]
fn event_level_naive_rescan_matches_agentic_and_z3_across_multi_event_multi_exclusion_window() {
    let raw_stream = vec![
        // ts=0: [0, 2] \ {0, 1} => (0, 1) U (1, 2] => true
        HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::zero(),
                strict: false,
            }],
            uppers: vec![UpperBound::Finite {
                val: ExactRat::from_i64(2),
                strict: false,
            }],
            excluded: vec![ExactRat::zero(), ExactRat::one()],
        },
        // ts=1: [0, 0] with excluded=[2, 3], window overlaps ts=0 (`excluded 0`) => false!
        HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::zero(),
                strict: false,
            }],
            uppers: vec![UpperBound::Finite {
                val: ExactRat::zero(),
                strict: false,
            }],
            excluded: vec![ExactRat::from_i64(2), ExactRat::from_i64(3)],
        },
        // ts=2: [2, 2] with window_size=2 (only ts=1 & ts=2 active: [0, 0] && [2, 2]) => false!
        HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::from_i64(2),
                strict: false,
            }],
            uppers: vec![UpperBound::Finite {
                val: ExactRat::from_i64(2),
                strict: false,
            }],
            excluded: vec![ExactRat::zero(), ExactRat::one()],
        },
        // ts=3: [3, 4] with window_size=2 (ts=2 `[2, 2]` & ts=3 `[3, 4]`) => false!
        HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::from_i64(3),
                strict: false,
            }],
            uppers: vec![UpperBound::Finite {
                val: ExactRat::from_i64(4),
                strict: false,
            }],
            excluded: vec![ExactRat::zero()],
        },
        // ts=4: [3, 4] \ {3} with ts=3 `[3, 4]` => (3, 4] => true!
        HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::from_i64(3),
                strict: false,
            }],
            uppers: vec![UpperBound::Finite {
                val: ExactRat::from_i64(4),
                strict: false,
            }],
            excluded: vec![ExactRat::from_i64(3), ExactRat::from_i64(5)],
        },
    ];
    let ts_stream: Vec<(ExactRat, HellyEventInput)> = raw_stream
        .iter()
        .enumerate()
        .map(|(i, ev)| (ExactRat::from_i64(i as i64), ev.clone()))
        .collect();
    let window_size = 2usize;
    let horizon = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(1)),
        left_open: false,
        right_open: false,
    };

    let (_, agentic) = run_helly_agentic(&ts_stream, window_size);
    let naive = eval_naive_event_stream_rescan(&raw_stream, window_size);
    let ts_naive = eval_naive_ts_event_stream_rescan(&ts_stream, window_size);
    assert_eq!(agentic, vec![true, false, false, false, true]);
    assert_eq!(naive, agentic);
    assert_eq!(ts_naive, agentic);

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut z3 = IncrementalZ3Monitor::new(mode_cfg(mode));
        let mut z3_verdicts = Vec::with_capacity(ts_stream.len());
        for (ts, ev) in &ts_stream {
            z3_verdicts.push(
                z3.step_helly_event(ts.clone(), &horizon, ev)
                    .expect("step_helly_event"),
            );
        }
        assert_eq!(count_online_vs_ref_and_z3(&agentic, &naive, &z3_verdicts, true), 0);
    }
}
