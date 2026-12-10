use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{
    CoreFormula, ExactRat, Interval, RightBound, compile_lia, compile_lra, try_eval_lia_plan,
    try_eval_plan,
};
use crv_cuda::HellyEventInput;
use crv_parallel::{HellyDeque, OnlineLiaRoute, compile_online_lia};
use crv_smt_baseline::paper_eval::{
    eval_naive_window_rescan, helly_stream_to_contribs, run_helly_agentic,
};
use crv_smt_baseline::suite2::{
    gen_q_calib_helly, gen_q_cross_since, gen_q_fx_helly, gen_q_split_lia,
};
use crv_smt_baseline::{IncrementalZ3Monitor, Z3BaselineConfig, Z3Logic, Z3Mode};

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
fn helly_multi_bounds_and_strict_tie_breaking_match_z3() {
    let window_size = 4usize;
    let horizon = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64((window_size - 1) as i64)),
        left_open: false,
        right_open: false,
    };

    let stream = vec![
        // Multi-lower [z >= 0, z >= 1] && upper [z <= 0] => false!
        // `.first()` alone would wrongly take z >= 0 && z <= 0 => true.
        (
            ExactRat::from_i64(0),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![
                    LowerBound::Finite {
                        val: ExactRat::from_i64(0),
                        strict: false,
                    },
                    LowerBound::Finite {
                        val: ExactRat::from_i64(1),
                        strict: false,
                    },
                ],
                uppers: vec![UpperBound::Finite {
                    val: ExactRat::from_i64(0),
                    strict: false,
                }],
                excluded: vec![],
            },
        ),
        // After step 0 expires at ts=10: equal lower bounds with strict tie `[z >= 0, z > 0]` + `[z <= 0]` => false!
        (
            ExactRat::from_i64(10),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![
                    LowerBound::Finite {
                        val: ExactRat::from_i64(0),
                        strict: false,
                    },
                    LowerBound::Finite {
                        val: ExactRat::from_i64(0),
                        strict: true,
                    },
                ],
                uppers: vec![UpperBound::Finite {
                    val: ExactRat::from_i64(0),
                    strict: false,
                }],
                excluded: vec![],
            },
        ),
        // After step 1 expires at ts=20: `[z >= 2, z >= 4]` and `[z <= 6, z <= 5]` => `[4, 5]` => true!
        (
            ExactRat::from_i64(20),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![
                    LowerBound::Finite {
                        val: ExactRat::from_i64(2),
                        strict: false,
                    },
                    LowerBound::Finite {
                        val: ExactRat::from_i64(4),
                        strict: false,
                    },
                ],
                uppers: vec![
                    UpperBound::Finite {
                        val: ExactRat::from_i64(6),
                        strict: false,
                    },
                    UpperBound::Finite {
                        val: ExactRat::from_i64(5),
                        strict: false,
                    },
                ],
                excluded: vec![],
            },
        ),
        // Within window of ts=20: equal uppers `[z <= 5, z < 4]` conflicting with ts=20 lower `z >= 4` => false!
        (
            ExactRat::from_i64(21),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![],
                uppers: vec![
                    UpperBound::Finite {
                        val: ExactRat::from_i64(5),
                        strict: false,
                    },
                    UpperBound::Finite {
                        val: ExactRat::from_i64(4),
                        strict: true,
                    },
                ],
                excluded: vec![],
            },
        ),
    ];

    let (lats, agentic_verdicts) = run_helly_agentic(&stream, window_size);
    assert_eq!(lats.len(), stream.len());
    assert_eq!(agentic_verdicts, vec![false, false, true, false]);

    let contribs = helly_stream_to_contribs(&stream);
    assert_eq!(contribs.len(), stream.len());
    let (naive_verdicts, _) = eval_naive_window_rescan(&contribs, window_size);
    assert_eq!(naive_verdicts, agentic_verdicts);

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut z3 = IncrementalZ3Monitor::new(mode_cfg(mode));
        for (i, (ts, ev)) in stream.iter().enumerate() {
            let zv = z3
                .step_helly_event(ts.clone(), &horizon, ev)
                .expect("step_helly_event")
                .as_bool()
                .expect("sat/unsat");
            assert_eq!(
                zv, agentic_verdicts[i],
                "multi-bound mismatch ({mode:?}) at event {i}"
            );
        }
    }
}

#[test]
fn helly_multi_excluded_and_usize_max_window_match_z3_and_naive() {
    let window_size = 3usize;
    let horizon = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64((window_size - 1) as i64)),
        left_open: false,
        right_open: false,
    };

    let stream = vec![
        // ts=0: [0, 1] excluding BOTH 0 and 1 -> (0, 1) -> true (Sat)
        (
            ExactRat::from_i64(0),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![LowerBound::Finite {
                    val: ExactRat::from_i64(0),
                    strict: false,
                }],
                uppers: vec![UpperBound::Finite {
                    val: ExactRat::from_i64(1),
                    strict: false,
                }],
                excluded: vec![
                    ExactRat::from_i64(0),
                    ExactRat::new(0, 2), // duplicate of 0 -> deduplicated
                    ExactRat::from_i64(1),
                ],
            },
        ),
        // ts=1: [1, 1] collides with ts=0's second excluded point `1` -> false!
        (
            ExactRat::from_i64(1),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![LowerBound::Finite {
                    val: ExactRat::from_i64(1),
                    strict: false,
                }],
                uppers: vec![UpperBound::Finite {
                    val: ExactRat::from_i64(1),
                    strict: false,
                }],
                excluded: vec![],
            },
        ),
        // ts=3: ts=0 expired (3 > 2), only ts=1 `[1, 1]` active -> true!
        (
            ExactRat::from_i64(3),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![],
                uppers: vec![],
                excluded: vec![],
            },
        ),
        // ts=10: singleton [5, 5] with multiple exclusions [4, 5] -> final sub-step detects `5` excluded -> false!
        (
            ExactRat::from_i64(10),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![LowerBound::Finite {
                    val: ExactRat::from_i64(5),
                    strict: false,
                }],
                uppers: vec![UpperBound::Finite {
                    val: ExactRat::from_i64(5),
                    strict: false,
                }],
                excluded: vec![ExactRat::from_i64(4), ExactRat::from_i64(5)],
            },
        ),
        // ts=20: false guard with multiple excluded values -> 1 step, false!
        (
            ExactRat::from_i64(20),
            HellyEventInput {
                guard_ok: false,
                lowers: vec![],
                uppers: vec![],
                excluded: vec![ExactRat::from_i64(7), ExactRat::from_i64(8)],
            },
        ),
        // ts=30: ts=20 expired -> true!
        (
            ExactRat::from_i64(30),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![],
                uppers: vec![],
                excluded: vec![],
            },
        ),
    ];

    let (_, agentic_verdicts) = run_helly_agentic(&stream, window_size);
    assert_eq!(agentic_verdicts, vec![true, false, true, false, false, true]);

    // Verify expanded contributions: event 0 -> 2 unique excl, event 3 -> 2 unique excl, event 4 -> 1 false-guard
    let contribs = helly_stream_to_contribs(&stream);
    assert_eq!(contribs.len(), 2 + 1 + 1 + 2 + 1 + 1);
    let (naive_verdicts, _) = eval_naive_window_rescan(&contribs, window_size);
    let mut dq = HellyDeque::new(ExactRat::from_i64((window_size - 1) as i64));
    for (sub_i, c) in contribs.iter().enumerate() {
        assert_eq!(
            dq.step_in_place(c),
            naive_verdicts[sub_i],
            "sub-step {sub_i} naive vs HellyDeque mismatch"
        );
    }
    // Last sub-step of each event matches Z3 joint verdict identically
    let end_indices = [1usize, 2, 3, 5, 6, 7];
    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut z3 = IncrementalZ3Monitor::new(mode_cfg(mode));
        for (ev_i, (ts, ev)) in stream.iter().enumerate() {
            let zv = z3
                .step_helly_event(ts.clone(), &horizon, ev)
                .expect("step_helly_event")
                .as_bool()
                .expect("sat/unsat");
            assert_eq!(zv, agentic_verdicts[ev_i]);
            assert_eq!(zv, naive_verdicts[end_indices[ev_i]]);
        }
    }

    // Check `window_size = usize::MAX` does NOT silently wrap `as i64` to `-1` in `run_helly_agentic`
    let max_stream = vec![
        (
            ExactRat::from_i64(0),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![LowerBound::Finite {
                    val: ExactRat::from_i64(10),
                    strict: false,
                }],
                uppers: vec![],
                excluded: vec![],
            },
        ),
        (
            ExactRat::from_i64(5),
            HellyEventInput {
                guard_ok: true,
                lowers: vec![],
                uppers: vec![UpperBound::Finite {
                    val: ExactRat::from_i64(5),
                    strict: false,
                }],
                excluded: vec![],
            },
        ),
    ];
    let (_, max_verdicts) = run_helly_agentic(&max_stream, usize::MAX);
    assert_eq!(max_verdicts, vec![true, false]);
}

#[test]
fn suite2_generators_handle_zero_events_and_usize_max_window_without_panic() {
    // 1. gen_q_split_lia(1, 1, usize::MAX): no overflow, well-formed interval, LiaHellyWindow parity
    let (f_max, t_max) = gen_q_split_lia(1, 1, usize::MAX);
    assert!(f_max.all_intervals_well_formed());
    assert_eq!(t_max.len(), 1);
    let mut online_max = compile_online_lia(&f_max).expect("compile_online_lia max");
    assert_eq!(online_max.initial_route(), OnlineLiaRoute::LiaHellyWindow);
    let plan_max = compile_lia(&f_max).expect("compile_lia max");
    let on_v = online_max
        .step(t_max.ts()[0].clone(), t_max.snapshots()[0].clone())
        .expect("step max");
    assert_eq!(
        Ok(on_v),
        try_eval_lia_plan(&plan_max, &t_max, 0, &[])
    );

    // 2. gen_q_split_lia(1, 0, 1): safely produces non-empty well-formed trace instead of panicking
    let (f_zero, t_zero) = gen_q_split_lia(1, 0, 1);
    assert!(f_zero.all_intervals_well_formed());
    assert!(!t_zero.ts().is_empty());
    let plan_zero = compile_lia(&f_zero).expect("compile_lia zero");
    let mut online_zero = compile_online_lia(&f_zero).expect("compile_online_lia zero");
    let on_z = online_zero
        .step(t_zero.ts()[0].clone(), t_zero.snapshots()[0].clone())
        .expect("step zero");
    assert_eq!(
        Ok(on_z),
        try_eval_lia_plan(&plan_zero, &t_zero, 0, &[])
    );

    // 3. Companion suite2 generators with n=0 and window_size=usize::MAX
    let (iv_cross_max, lhs_cross, rhs_cross, tr_cross_max) = gen_q_cross_since(1, 1, usize::MAX);
    assert!(iv_cross_max.is_well_formed());
    assert_eq!(tr_cross_max.ts().len(), 1);
    let cross_plan = compile_lra(&CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv_cross_max,
        Box::new(lhs_cross),
        Box::new(rhs_cross),
    ))))
    .expect("compile_lra cross max");
    assert!(try_eval_plan(&cross_plan, &tr_cross_max, 0, &[]).is_ok());
    let (iv_cross_zero, _, _, tr_cross_zero) = gen_q_cross_since(1, 0, 1);
    assert!(iv_cross_zero.is_well_formed());
    assert!(!tr_cross_zero.ts().is_empty());

    assert!(gen_q_fx_helly(1, 0, usize::MAX).is_empty());
    assert_eq!(gen_q_fx_helly(1, 5, usize::MAX).len(), 5);
    assert!(gen_q_calib_helly(1, 0, usize::MAX).is_empty());
    assert_eq!(gen_q_calib_helly(1, 5, usize::MAX).len(), 5);
}
