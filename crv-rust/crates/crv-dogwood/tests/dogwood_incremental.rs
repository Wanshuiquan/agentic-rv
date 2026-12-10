use crv_core::int_num::{BigIntVal, ExactInt};
use crv_dogwood::{
    AdapterRejection, Agg, Arith, Cmp, DedupCountWindow, DedupKey, DedupSumWindow, DogwoodEvent,
    DogwoodFormula, DogwoodValue, ExactSumWindow, Identity, Predicate, PrevSlot, TemporalAdapter,
    Term, TimeUnit, Window, certify_safe_fragment, clamp_exact_int_to_i64, eval_bool,
    eval_checked_bool, is_incrementally_supported,
};

fn test_id(action: &str) -> Identity {
    Identity {
        namespace: vec!["App".into(), "Action".into()],
        action: action.into(),
        kind: "request".into(),
    }
}

fn ev_amount(ts: i64, action: &str, amount: i64) -> DogwoodEvent {
    DogwoodEvent::new(
        ts,
        test_id(action),
        vec![("amount".into(), DogwoodValue::Int(amount))],
    )
}

fn ev_user_amount(ts: i64, action: &str, user: &str, amount: i64) -> DogwoodEvent {
    DogwoodEvent::new(
        ts,
        test_id(action),
        vec![
            ("user".into(), DogwoodValue::Str(user.into())),
            ("amount".into(), DogwoodValue::Int(amount)),
        ],
    )
}

fn assert_adapter_matches_reference(
    adapter: &TemporalAdapter,
    leaves: &[(String, DogwoodFormula)],
    step_label: &str,
) {
    let trace = adapter.active_trace().expect("active trace");
    let idx = trace.len() - 1;
    let empty_env = Vec::new();
    let verdicts = adapter.evaluate().expect("adapter evaluate");
    assert_eq!(verdicts.len(), leaves.len(), "{step_label}: leaf count");
    for (id, formula) in leaves {
        let got = verdicts.get(id).copied().expect("leaf verdict present");
        let expected_eval_bool = eval_bool(trace, idx, &empty_env, formula);
        assert_eq!(
            got, expected_eval_bool,
            "{step_label}: mismatch vs eval_bool for leaf `{id}` at idx={idx} (ts={})",
            trace[idx].ts
        );
        if let Some(safe) = certify_safe_fragment(formula) {
            let (bool_plan, _) = crv_dogwood::to_core_plan(&safe);
            if let Some(checked) = eval_checked_bool(&bool_plan, trace, idx, &empty_env) {
                assert_eq!(
                    got, checked,
                    "{step_label}: mismatch vs eval_checked_bool for leaf `{id}` at idx={idx}"
                );
            }
        }
    }
}

#[test]
fn clamp_exact_int_and_prev_slot_unit_contracts() {
    assert_eq!(clamp_exact_int_to_i64(&ExactInt::from_i64(i64::MIN)), i64::MIN);
    assert_eq!(clamp_exact_int_to_i64(&ExactInt::from_i64(i64::MAX)), i64::MAX);
    assert_eq!(clamp_exact_int_to_i64(&ExactInt::from_i128((i64::MIN as i128) - 1)), i64::MIN);
    assert_eq!(clamp_exact_int_to_i64(&ExactInt::from_i128((i64::MAX as i128) + 1)), i64::MAX);
    assert_eq!(clamp_exact_int_to_i64(&ExactInt::from_i128(i128::MAX)), i64::MAX);
    assert_eq!(clamp_exact_int_to_i64(&ExactInt::from_i128(i128::MIN)), i64::MIN);

    // Exercise the cold `ExactInt::Big` path for both out-of-range and in-range BigInt values.
    let big_pos = ExactInt::from_i128(i128::MAX).add(&ExactInt::from_i64(42));
    let big_neg = ExactInt::from_i128(i128::MIN).sub(&ExactInt::from_i64(42));
    let unnorm_mid = ExactInt::Big(BigIntVal::from_i128(1_234_567_890_123));
    let unnorm_neg = ExactInt::Big(BigIntVal::from_i128((i64::MIN as i128) + 99));
    assert_eq!(clamp_exact_int_to_i64(&big_pos), i64::MAX);
    assert_eq!(clamp_exact_int_to_i64(&big_neg), i64::MIN);
    assert_eq!(clamp_exact_int_to_i64(&unnorm_mid), 1_234_567_890_123);
    assert_eq!(clamp_exact_int_to_i64(&unnorm_neg), i64::MIN + 99);

    let mut slot = PrevSlot::new();
    assert_eq!(slot.prev_ts(), None);
    assert!(!slot.prev_val());
    assert!(!slot.step_verified(10, true, 5));
    assert!(slot.step_verified(15, false, 5)); // delta = 5 <= 5, prev_val = true
    assert!(!slot.step_verified(16, true, 5)); // prev_val was false
    assert!(!slot.step_verified(25, true, 5)); // delta = 9 > 5
    assert!(slot.step_verified(25, true, 5)); // same timestamp delta = 0 <= 5
    assert!(!slot.step_verified(25, true, -1)); // negative window never matches
    assert_eq!(slot.prev_ts(), Some(25));
    assert!(slot.prev_val());
}

#[test]
fn m8_saturation_recovery_and_exact_sum_window() {
    // Direct ExactSumWindow [M-8] check: internal running_sum stays exact above i64::MAX.
    let mut win = ExactSumWindow::new(1).unwrap();
    assert_eq!(win.window_secs(), 1);
    assert_eq!(win.step(0, Some(ExactInt::from_i64(i64::MAX - 5))), i64::MAX - 5);
    assert_eq!(win.step(1, Some(ExactInt::from_i64(100))), i64::MAX);
    assert_eq!(*win.running_sum(), ExactInt::from_i128((i64::MAX as i128) + 95));
    // At ts=2, (0, i64::MAX - 5) expires (< 2 - 1 = 1); remaining sum is 100 + 50 = 150.
    assert_eq!(win.step(2, Some(ExactInt::from_i64(50))), 150);
    assert_eq!(*win.running_sum(), ExactInt::from_i64(150));

    // Negative underflow recovery as well.
    let mut neg_win = ExactSumWindow::new(1).unwrap();
    assert_eq!(neg_win.step(0, Some(ExactInt::from_i64(i64::MIN + 5))), i64::MIN + 5);
    assert_eq!(neg_win.step(1, Some(ExactInt::from_i64(-100))), i64::MIN);
    assert_eq!(neg_win.step(2, Some(ExactInt::from_i64(-50))), -150);

    // End-to-end TemporalAdapter [M-8] parity against eval_bool.
    let sum_body = Box::new(DogwoodFormula::Formerly(
        Window {
            amount: 5,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::And(
            Box::new(DogwoodFormula::Predicate(Predicate {
                identity: test_id("Charge"),
                args: vec![("amount".into(), Term::Var("a".into()))],
            })),
            Box::new(DogwoodFormula::Tp("t".into())),
        )),
    ));
    let sum_agg = Term::Agg {
        kind: Agg::Sum("a".into()),
        for_vars: vec!["a".into(), "t".into()],
        body: sum_body,
    };
    let leaves = vec![
        (
            "sum_eq_max".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: sum_agg.clone(),
                right: Term::Lit(DogwoodValue::Int(i64::MAX)),
            },
        ),
        (
            "sum_eq_150".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: sum_agg.clone(),
                right: Term::Lit(DogwoodValue::Int(150)),
            },
        ),
        (
            "sum_le_200".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Le,
                left: sum_agg,
                right: Term::Lit(DogwoodValue::Int(200)),
            },
        ),
    ];
    for (_, f) in &leaves {
        assert!(is_incrementally_supported(f));
    }

    let mut adapter = TemporalAdapter::new(false);
    adapter.prepare(leaves.clone()).unwrap();
    assert_eq!(adapter.incremental_leaf_count(), leaves.len());

    let events = vec![
        ev_amount(0, "Charge", i64::MAX - 5), // sum = i64::MAX - 5
        ev_amount(1, "Charge", 100),          // sum clamped = i64::MAX (true == i64::MAX, false <= 200)
        ev_amount(6, "Charge", 50),           // ts=0 (< 6-5=1) expires -> sum = 150!
        ev_amount(7, "Ping", 999_999),        // non-matching event still expires ts=1 -> sum = 50
    ];
    for (idx, ev) in events.into_iter().enumerate() {
        adapter.try_observe(ev).unwrap();
        assert_adapter_matches_reference(&adapter, &leaves, &format!("m8_step_{idx}"));
    }
    let final_v = adapter.evaluate().unwrap();
    assert_eq!(final_v.get("sum_le_200"), Some(&true));
    assert_eq!(final_v.get("sum_eq_150"), Some(&false));

    // Verify step 2 explicitly yielded 150.
    let mut step2_adapter = TemporalAdapter::new(false);
    step2_adapter.prepare(leaves).unwrap();
    step2_adapter.try_observe(ev_amount(0, "Charge", i64::MAX - 5)).unwrap();
    step2_adapter.try_observe(ev_amount(1, "Charge", 100)).unwrap();
    assert_eq!(step2_adapter.evaluate().unwrap().get("sum_eq_max"), Some(&true));
    step2_adapter.try_observe(ev_amount(6, "Charge", 50)).unwrap();
    let v2 = step2_adapter.evaluate().unwrap();
    assert_eq!(v2.get("sum_eq_150"), Some(&true));
    assert_eq!(v2.get("sum_le_200"), Some(&true));
}

#[test]
fn pinned_vs_unpinned_dedup_count_and_dedup_sum_with_ties_and_canonical_decimals() {
    // Direct unit checks for DedupCountWindow & DedupSumWindow.
    let mut dcnt = DedupCountWindow::new(10).unwrap();
    let mut dsum = DedupSumWindow::new(10).unwrap();
    assert_eq!(dcnt.window_secs(), 10);
    assert_eq!(dsum.window_secs(), 10);
    let k5 = DedupKey::from_projected_row(
        &["a".into()],
        &vec![("a".into(), DogwoodValue::Int(5))],
    );
    let k7 = DedupKey::from_projected_row(
        &["a".into()],
        &vec![("a".into(), DogwoodValue::Int(7))],
    );
    assert_eq!(dcnt.step(10, Some(k5.clone())), 1);
    assert_eq!(dcnt.step(10, Some(k5.clone())), 1); // duplicate key at tied timestamp
    assert_eq!(dsum.step(10, Some((k5.clone(), ExactInt::from_i64(5)))), 5);
    assert_eq!(dsum.step(12, Some((k5.clone(), ExactInt::from_i64(5)))), 5);
    assert_eq!(dsum.step(15, Some((k7.clone(), ExactInt::from_i64(7)))), 12);
    // At ts=21, both ts=10 expire, leaving (12, k5) and (15, k7): count=2, sum=12.
    assert_eq!(dsum.step(21, None), 12);
    assert_eq!(dsum.distinct_count(), 2);
    // At ts=23, (12, k5) expires (< 13), leaving only k7=7.
    assert_eq!(dsum.step(23, None), 7);
    assert_eq!(dsum.distinct_count(), 1);

    // End-to-end TemporalAdapter parity across pinned (a, t) and unpinned (a) / decimal / missing-col.
    let unpinned_fee = Box::new(DogwoodFormula::Formerly(
        Window {
            amount: 100,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::Predicate(Predicate {
            identity: test_id("SmallFee"),
            args: vec![("amount".into(), Term::Var("a".into()))],
        })),
    ));
    let pinned_fee = Box::new(DogwoodFormula::Formerly(
        Window {
            amount: 100,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::And(
            Box::new(DogwoodFormula::Predicate(Predicate {
                identity: test_id("SmallFee"),
                args: vec![("amount".into(), Term::Var("a".into()))],
            })),
            Box::new(DogwoodFormula::Tp("t".into())),
        )),
    ));
    let pinned_charge = Box::new(DogwoodFormula::Formerly(
        Window {
            amount: 100,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::And(
            Box::new(DogwoodFormula::Predicate(Predicate {
                identity: test_id("Charge"),
                args: vec![("amount".into(), Term::Var("a".into()))],
            })),
            Box::new(DogwoodFormula::Tp("t".into())),
        )),
    ));
    let unpinned_charge_sum = Term::Agg {
        kind: Agg::Sum("a".into()),
        for_vars: vec!["a".into()],
        body: Box::new(DogwoodFormula::Formerly(
            Window {
                amount: 100,
                unit: TimeUnit::Seconds,
            },
            Box::new(DogwoodFormula::Predicate(Predicate {
                identity: test_id("Charge"),
                args: vec![("amount".into(), Term::Var("a".into()))],
            })),
        )),
    };
    let dec_count = Term::Agg {
        kind: Agg::Count,
        for_vars: vec!["d".into()],
        body: Box::new(DogwoodFormula::Formerly(
            Window {
                amount: 50,
                unit: TimeUnit::Seconds,
            },
            Box::new(DogwoodFormula::Predicate(Predicate {
                identity: test_id("FeeDec"),
                args: vec![("dec".into(), Term::Var("d".into()))],
            })),
        )),
    };
    // Invalid Agg::Sum where col is NOT in for_vars must cleanly fall back and preserve parity.
    let col_not_in_vars = Term::Agg {
        kind: Agg::Sum("a".into()),
        for_vars: vec!["other".into()],
        body: Box::new(DogwoodFormula::Formerly(
            Window {
                amount: 100,
                unit: TimeUnit::Seconds,
            },
            Box::new(DogwoodFormula::Predicate(Predicate {
                identity: test_id("Charge"),
                args: vec![("amount".into(), Term::Var("a".into()))],
            })),
        )),
    };

    let leaves = vec![
        (
            "unpinned_count_eq_1".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: Term::Agg {
                    kind: Agg::Count,
                    for_vars: vec!["a".into()],
                    body: unpinned_fee,
                },
                right: Term::Lit(DogwoodValue::Int(1)),
            },
        ),
        (
            "pinned_count_eq_2".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: Term::Agg {
                    kind: Agg::Count,
                    for_vars: vec!["a".into(), "t".into()],
                    body: pinned_fee,
                },
                right: Term::Lit(DogwoodValue::Int(2)),
            },
        ),
        (
            "pinned_sum_le".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Le,
                left: Term::Agg {
                    kind: Agg::Sum("a".into()),
                    for_vars: vec!["a".into(), "t".into()],
                    body: pinned_charge,
                },
                right: Term::Lit(DogwoodValue::Int(i64::MAX - 50)),
            },
        ),
        (
            "unpinned_sum_eq_150".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: unpinned_charge_sum,
                right: Term::Lit(DogwoodValue::Int(150)),
            },
        ),
        (
            "dec_dedup_eq_1".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: dec_count,
                right: Term::Lit(DogwoodValue::Int(1)),
            },
        ),
        (
            "col_not_in_vars_eq_0".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: col_not_in_vars,
                right: Term::Lit(DogwoodValue::Int(0)),
            },
        ),
    ];

    let mut adapter = TemporalAdapter::new(false);
    adapter.prepare(leaves.clone()).unwrap();
    assert_eq!(adapter.incremental_leaf_count(), 5);
    assert!(!adapter.is_active_leaf_incremental(5));

    let events = vec![
        ev_amount(10, "SmallFee", 5),
        ev_amount(10, "SmallFee", 5),
        ev_amount(12, "Charge", i64::MAX),
        ev_amount(13, "Charge", 100),
        ev_amount(14, "Charge", -150),
        DogwoodEvent::new(
            15,
            test_id("FeeDec"),
            vec![("dec".into(), DogwoodValue::decimal_from_raw("02.5"))],
        ),
        DogwoodEvent::new(
            20,
            test_id("FeeDec"),
            vec![("dec".into(), DogwoodValue::decimal_from_raw("2.5000"))],
        ),
        ev_amount(111, "Charge", 50), // expires ts=10 SmallFee events (cutoff 11)
        ev_amount(115, "Charge", 100), // duplicate 100 while ts=13 expired -> unpinned dedup sum = 50+100 = 150
    ];
    for (idx, ev) in events.into_iter().enumerate() {
        adapter.try_observe(ev).unwrap();
        assert_adapter_matches_reference(&adapter, &leaves, &format!("dedup_step_{idx}"));
    }
}

#[test]
fn multi_partition_isolation_and_atomic_rejection() {
    let leaves = vec![
        (
            "formerly_auth".into(),
            DogwoodFormula::Formerly(
                Window {
                    amount: 30,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![("amount".into(), Term::Lit(DogwoodValue::Int(1)))],
                })),
            ),
        ),
        (
            "prev_auth".into(),
            DogwoodFormula::Previous(
                Window {
                    amount: 15,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![],
                })),
            ),
        ),
        (
            "since_ok".into(),
            DogwoodFormula::Since(
                Window {
                    amount: 25,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Not(Box::new(DogwoodFormula::Predicate(
                    Predicate {
                        identity: test_id("Revoke"),
                        args: vec![],
                    },
                )))),
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![],
                })),
            ),
        ),
        (
            "sum_user".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Ge,
                left: Term::Agg {
                    kind: Agg::Sum("a".into()),
                    for_vars: vec!["a".into(), "t".into()],
                    body: Box::new(DogwoodFormula::Formerly(
                        Window {
                            amount: 20,
                            unit: TimeUnit::Seconds,
                        },
                        Box::new(DogwoodFormula::And(
                            Box::new(DogwoodFormula::Predicate(Predicate {
                                identity: test_id("Spend"),
                                args: vec![("amount".into(), Term::Var("a".into()))],
                            })),
                            Box::new(DogwoodFormula::Tp("t".into())),
                        )),
                    )),
                },
                right: Term::Lit(DogwoodValue::Int(50)),
            },
        ),
    ];

    let mut adapter = TemporalAdapter::new(true);
    adapter
        .set_partition_keys(vec![vec!["user".into()]])
        .expect("set partition keys");
    adapter.prepare(leaves.clone()).unwrap();
    assert_eq!(adapter.incremental_leaf_count(), leaves.len());

    // Alice observes Auth at t=10 and Spend(30) at t=20.
    adapter.try_observe(ev_user_amount(10, "Auth", "alice", 1)).unwrap();
    assert_adapter_matches_reference(&adapter, &leaves, "alice_0");
    adapter.try_observe(ev_user_amount(20, "Spend", "alice", 30)).unwrap();
    assert_adapter_matches_reference(&adapter, &leaves, "alice_1");

    // Bob observes Spend(60) at t=15 (strictly isolated from Alice's Auth!).
    adapter.try_observe(ev_user_amount(15, "Spend", "bob", 60)).unwrap();
    assert_adapter_matches_reference(&adapter, &leaves, "bob_0");
    let bob_v = adapter.evaluate().unwrap();
    assert_eq!(bob_v.get("formerly_auth"), Some(&false));
    assert_eq!(bob_v.get("sum_user"), Some(&true));

    // Reject out-of-order for Alice (18 < 20): must leave Alice AND Bob completely uncorrupted!
    let ooo = ev_user_amount(18, "Revoke", "alice", 0);
    assert!(matches!(
        adapter.try_observe(ooo),
        Err(AdapterRejection::Nonconforming { .. })
    ));
    // Active partition must STILL be Bob after rejected Alice event!
    assert_eq!(adapter.active_trace_len(), 1);
    assert_adapter_matches_reference(&adapter, &leaves, "bob_after_alice_ooo");

    // Reject missing and null partition keys without mutating anything.
    assert!(matches!(
        adapter.try_observe(ev_amount(25, "Auth", 1)),
        Err(AdapterRejection::Nonconforming { .. })
    ));
    assert!(matches!(
        adapter.try_observe(DogwoodEvent::new(
            25,
            test_id("Auth"),
            vec![("user".into(), DogwoodValue::Null)],
        )),
        Err(AdapterRejection::Nonconforming { .. })
    ));
    assert_eq!(adapter.active_trace_len(), 1);

    // Valid Alice Spend(25) at t=25 sees Alice's Auth (at 10), Spend(30) (at 20), no Revoke!
    adapter.try_observe(ev_user_amount(25, "Spend", "alice", 25)).unwrap();
    assert_eq!(adapter.active_trace_len(), 3);
    assert_adapter_matches_reference(&adapter, &leaves, "alice_2");
    let alice_v = adapter.evaluate().unwrap();
    assert_eq!(alice_v.get("formerly_auth"), Some(&true));
    assert_eq!(alice_v.get("since_ok"), Some(&true));
    assert_eq!(alice_v.get("sum_user"), Some(&true));
}

#[test]
fn fallback_parity_nested_combinators_and_runtime_ts_overflow() {
    let ctx_leaf = DogwoodFormula::Formerly(
        Window {
            amount: 30,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::Predicate(Predicate {
            identity: test_id("Auth"),
            args: vec![("user".into(), Term::ContextField(vec!["user".into()]))],
        })),
    );
    let scope_leaf = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::ScopeField(vec!["tier".into()]),
        right: Term::Lit(DogwoodValue::Str("gold".into())),
    };
    let exists_leaf = DogwoodFormula::Exists(
        "x".into(),
        Box::new(DogwoodFormula::Formerly(
            Window {
                amount: 20,
                unit: TimeUnit::Seconds,
            },
            Box::new(DogwoodFormula::Predicate(Predicate {
                identity: test_id("Auth"),
                args: vec![("amount".into(), Term::Var("x".into()))],
            })),
        )),
    );
    let overflow_win_leaf = DogwoodFormula::Formerly(
        Window {
            amount: i64::MAX,
            unit: TimeUnit::Days,
        },
        Box::new(DogwoodFormula::Predicate(Predicate {
            identity: test_id("Auth"),
            args: vec![],
        })),
    );
    let nested_inc_leaf = DogwoodFormula::And(
        Box::new(DogwoodFormula::Previous(
            Window {
                amount: 10,
                unit: TimeUnit::Seconds,
            },
            Box::new(DogwoodFormula::Formerly(
                Window {
                    amount: 15,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![],
                })),
            )),
        )),
        Box::new(DogwoodFormula::Or(
            Box::new(DogwoodFormula::Since(
                Window {
                    amount: 20,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Not(Box::new(DogwoodFormula::Predicate(
                    Predicate {
                        identity: test_id("Block"),
                        args: vec![],
                    },
                )))),
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Grant"),
                    args: vec![],
                })),
            )),
            Box::new(DogwoodFormula::Previous(
                Window {
                    amount: 5,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Override"),
                    args: vec![],
                })),
            )),
        )),
    );
    let max_win_leaf = DogwoodFormula::Formerly(
        Window {
            amount: i64::MAX,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::Predicate(Predicate {
            identity: test_id("Ping"),
            args: vec![],
        })),
    );

    assert!(!is_incrementally_supported(&ctx_leaf));
    assert!(!is_incrementally_supported(&scope_leaf));
    assert!(!is_incrementally_supported(&exists_leaf));
    assert!(!is_incrementally_supported(&overflow_win_leaf));
    assert!(is_incrementally_supported(&nested_inc_leaf));
    assert!(is_incrementally_supported(&max_win_leaf));

    let leaves = vec![
        ("ctx".into(), ctx_leaf),
        ("scope".into(), scope_leaf),
        ("exists".into(), exists_leaf),
        ("overflow_win".into(), overflow_win_leaf),
        ("nested_inc".into(), nested_inc_leaf),
        ("max_win".into(), max_win_leaf),
    ];

    let mut adapter = TemporalAdapter::new(false);
    adapter.prepare(leaves.clone()).unwrap();
    assert_eq!(adapter.incremental_leaf_count(), 2);

    let mut ev0 = DogwoodEvent::new(
        -100,
        test_id("Auth"),
        vec![
            ("user".into(), DogwoodValue::Str("alice".into())),
            ("amount".into(), DogwoodValue::Int(42)),
        ],
    );
    ev0.context_values.push((vec!["user".into()], DogwoodValue::Str("alice".into())));
    ev0.scope_values.push((vec!["tier".into()], DogwoodValue::Str("gold".into())));

    let mut ev1 = DogwoodEvent::new(-95, test_id("Grant"), vec![]);
    ev1.context_values.push((vec!["user".into()], DogwoodValue::Str("bob".into())));
    ev1.scope_values.push((vec!["tier".into()], DogwoodValue::Str("silver".into())));

    let mut ev2 = DogwoodEvent::new(-92, test_id("Block"), vec![]);
    ev2.context_values.push((vec!["user".into()], DogwoodValue::Str("alice".into())));

    let mut ev3 = DogwoodEvent::new(-90, test_id("Override"), vec![]);
    ev3.context_values.push((vec!["user".into()], DogwoodValue::Str("alice".into())));

    let mut ev4 = DogwoodEvent::new(-88, test_id("Ping"), vec![]);
    ev4.context_values.push((vec!["user".into()], DogwoodValue::Str("alice".into())));

    // Step 5: huge timestamp jump triggering runtime `now.ts - first_ts` i64 overflow fallback!
    let mut ev5 = DogwoodEvent::new(i64::MAX, test_id("Check"), vec![]);
    ev5.context_values.push((vec!["user".into()], DogwoodValue::Str("alice".into())));

    let events = vec![ev0, ev1, ev2, ev3, ev4, ev5];
    for (idx, ev) in events.into_iter().enumerate() {
        adapter.try_observe(ev).unwrap();
        if idx < 5 {
            assert!(adapter.is_active_leaf_incremental(4));
            assert!(adapter.is_active_leaf_incremental(5));
        } else {
            // Span exceeds i64::MAX -> gracefully falls back and matches eval_bool saturation!
            assert!(!adapter.is_active_leaf_incremental(4));
            assert!(!adapter.is_active_leaf_incremental(5));
        }
        assert_adapter_matches_reference(&adapter, &leaves, &format!("fallback_step_{idx}"));
    }
}

#[test]
fn streaming_10000_event_differential_parity() {
    let leaves = vec![
        (
            "formerly_auth".into(),
            DogwoodFormula::Formerly(
                Window {
                    amount: 25,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![("amount".into(), Term::Wildcard)],
                })),
            ),
        ),
        (
            "prev_formerly".into(),
            DogwoodFormula::Previous(
                Window {
                    amount: 8,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Formerly(
                    Window {
                        amount: 12,
                        unit: TimeUnit::Seconds,
                    },
                    Box::new(DogwoodFormula::Predicate(Predicate {
                        identity: test_id("Auth"),
                        args: vec![],
                    })),
                )),
            ),
        ),
        (
            "since_session".into(),
            DogwoodFormula::Since(
                Window {
                    amount: 30,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Not(Box::new(DogwoodFormula::Predicate(
                    Predicate {
                        identity: test_id("Logout"),
                        args: vec![],
                    },
                )))),
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![],
                })),
            ),
        ),
        (
            "dedup_count_ge_3".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Ge,
                left: Term::Agg {
                    kind: Agg::Count,
                    for_vars: vec!["a".into()],
                    body: Box::new(DogwoodFormula::Formerly(
                        Window {
                            amount: 20,
                            unit: TimeUnit::Seconds,
                        },
                        Box::new(DogwoodFormula::Predicate(Predicate {
                            identity: test_id("Tx"),
                            args: vec![("amount".into(), Term::Var("a".into()))],
                        })),
                    )),
                },
                right: Term::Lit(DogwoodValue::Int(3)),
            },
        ),
        (
            "pinned_count_ge_4".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Ge,
                left: Term::Agg {
                    kind: Agg::Count,
                    for_vars: vec!["a".into(), "t".into()],
                    body: Box::new(DogwoodFormula::Formerly(
                        Window {
                            amount: 20,
                            unit: TimeUnit::Seconds,
                        },
                        Box::new(DogwoodFormula::And(
                            Box::new(DogwoodFormula::Predicate(Predicate {
                                identity: test_id("Tx"),
                                args: vec![("amount".into(), Term::Var("a".into()))],
                            })),
                            Box::new(DogwoodFormula::Tp("t".into())),
                        )),
                    )),
                },
                right: Term::Lit(DogwoodValue::Int(4)),
            },
        ),
        (
            "unpinned_dedup_sum_gt_15".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Gt,
                left: Term::Agg {
                    kind: Agg::Sum("a".into()),
                    for_vars: vec!["a".into()],
                    body: Box::new(DogwoodFormula::Formerly(
                        Window {
                            amount: 20,
                            unit: TimeUnit::Seconds,
                        },
                        Box::new(DogwoodFormula::Predicate(Predicate {
                            identity: test_id("Tx"),
                            args: vec![("amount".into(), Term::Var("a".into()))],
                        })),
                    )),
                },
                right: Term::Lit(DogwoodValue::Int(15)),
            },
        ),
        (
            "pinned_sum_le_cap".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Le,
                left: Term::Agg {
                    kind: Agg::Sum("a".into()),
                    for_vars: vec!["a".into(), "t".into()],
                    body: Box::new(DogwoodFormula::Formerly(
                        Window {
                            amount: 15,
                            unit: TimeUnit::Seconds,
                        },
                        Box::new(DogwoodFormula::And(
                            Box::new(DogwoodFormula::Predicate(Predicate {
                                identity: test_id("BigTx"),
                                args: vec![("amount".into(), Term::Var("a".into()))],
                            })),
                            Box::new(DogwoodFormula::Tp("t".into())),
                        )),
                    )),
                },
                right: Term::Lit(DogwoodValue::Int(i64::MAX - 10)),
            },
        ),
        (
            "arith_since_agg".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Gt,
                left: Term::Arith {
                    op: Arith::Add,
                    left: Box::new(Term::Agg {
                        kind: Agg::Sum("a".into()),
                        for_vars: vec!["a".into()],
                        body: Box::new(DogwoodFormula::Since(
                            Window {
                                amount: 25,
                                unit: TimeUnit::Seconds,
                            },
                            Box::new(DogwoodFormula::Not(Box::new(DogwoodFormula::Predicate(
                                Predicate {
                                    identity: test_id("Logout"),
                                    args: vec![],
                                },
                            )))),
                            Box::new(DogwoodFormula::Predicate(Predicate {
                                identity: test_id("Tx"),
                                args: vec![("amount".into(), Term::Var("a".into()))],
                            })),
                        )),
                    }),
                    right: Box::new(Term::Lit(DogwoodValue::Int(1))),
                },
                right: Term::Lit(DogwoodValue::Int(10)),
            },
        ),
    ];

    let mut adapter = TemporalAdapter::new(false);
    adapter.prepare(leaves.clone()).unwrap();
    assert_eq!(adapter.incremental_leaf_count(), leaves.len());

    // Deterministic SplitMix64 generator producing 10,000 monotone events (with ties & bursts).
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };

    let mut ts: i64 = 0;
    let mut true_counts = vec![0usize; leaves.len()];
    let n = 10_000usize;
    for step in 0..n {
        let r = next_u64();
        let dt = match r % 10 {
            0..=3 => 0,  // frequent same-timestamp ties
            4..=7 => 3,
            8 => 7,
            _ => 18,     // periodic expiry jumps
        };
        ts += dt;
        let kind_sel = (r >> 8) % 10;
        let ev = match kind_sel {
            0..=1 => ev_amount(ts, "Auth", ((r >> 16) % 7) as i64),
            2 => ev_amount(ts, "Logout", 0),
            3..=6 => ev_amount(ts, "Tx", (((r >> 20) % 6) as i64) * 2),
            7..=8 => {
                let amt = if (r >> 28) % 3 == 0 {
                    i64::MAX - 5
                } else if (r >> 28) % 3 == 1 {
                    100
                } else {
                    -20
                };
                ev_amount(ts, "BigTx", amt)
            }
            _ => ev_amount(ts, "Noise", 1),
        };
        adapter.try_observe(ev).unwrap();

        let trace = adapter.active_trace().unwrap();
        let verdicts = adapter.evaluate().unwrap();
        let empty_env = Vec::new();
        for (leaf_idx, (id, formula)) in leaves.iter().enumerate() {
            let got = verdicts.get(id).copied().unwrap();
            let expected = eval_bool(trace, step, &empty_env, formula);
            assert_eq!(
                got, expected,
                "10k differential mismatch at step={step} ts={ts} leaf={id}"
            );
            if got {
                true_counts[leaf_idx] += 1;
            }
        }
    }

    // Ensure every leaf was genuinely non-vacuous (saw both true and false across 10,000 steps).
    for (leaf_idx, (id, _)) in leaves.iter().enumerate() {
        assert!(
            true_counts[leaf_idx] > 0 && true_counts[leaf_idx] < n,
            "leaf `{id}` vacuous: true_count={} / {n}",
            true_counts[leaf_idx]
        );
    }
}

#[test]
fn agg_since_simultaneous_clear_and_anchor_on_same_event() {
    let tx_reset_pred = DogwoodFormula::Predicate(Predicate {
        identity: test_id("Tx"),
        args: vec![("reset".into(), Term::Lit(DogwoodValue::Bool(true)))],
    });
    let lhs = Box::new(DogwoodFormula::Not(Box::new(tx_reset_pred)));
    let rhs = Box::new(DogwoodFormula::Predicate(Predicate {
        identity: test_id("Tx"),
        args: vec![("amount".into(), Term::Var("a".into()))],
    }));
    let since_body = Box::new(DogwoodFormula::Since(
        Window {
            amount: 30,
            unit: TimeUnit::Seconds,
        },
        lhs,
        rhs,
    ));

    let leaves = vec![
        (
            "since_count_eq_1".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: Term::Agg {
                    kind: Agg::Count,
                    for_vars: vec!["a".into()],
                    body: since_body.clone(),
                },
                right: Term::Lit(DogwoodValue::Int(1)),
            },
        ),
        (
            "since_sum_eq_5".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: Term::Agg {
                    kind: Agg::Sum("a".into()),
                    for_vars: vec!["a".into()],
                    body: since_body.clone(),
                },
                right: Term::Lit(DogwoodValue::Int(5)),
            },
        ),
        (
            "since_sum_eq_15".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: Term::Agg {
                    kind: Agg::Sum("a".into()),
                    for_vars: vec!["a".into()],
                    body: since_body,
                },
                right: Term::Lit(DogwoodValue::Int(15)),
            },
        ),
    ];

    let mut adapter = TemporalAdapter::new(false);
    adapter.prepare(leaves.clone()).unwrap();
    assert_eq!(adapter.incremental_leaf_count(), leaves.len());

    let tx = |ts: i64, amount: i64, reset: bool| {
        DogwoodEvent::new(
            ts,
            test_id("Tx"),
            vec![
                ("amount".into(), DogwoodValue::Int(amount)),
                ("reset".into(), DogwoodValue::Bool(reset)),
            ],
        )
    };

    let steps = vec![
        tx(10, 10, false),
        tx(12, 20, false),
        tx(15, 5, true), // clears j<i ([10, 20]) while j=i adds 5
        tx(18, 10, false),
        tx(20, 5, true), // clears [5, 10] while j=i adds 5 again
        ev_amount(51, "Other", 0),
    ];

    for (idx, ev) in steps.into_iter().enumerate() {
        adapter.try_observe(ev).unwrap();
        assert_adapter_matches_reference(&adapter, &leaves, &format!("since_clear_anchor_{idx}"));
        let v = adapter.evaluate().unwrap();
        if idx == 2 || idx == 4 {
            assert_eq!(v.get("since_count_eq_1"), Some(&true));
            assert_eq!(v.get("since_sum_eq_5"), Some(&true));
        } else if idx == 3 {
            assert_eq!(v.get("since_sum_eq_15"), Some(&true));
        }
    }
}

#[test]
fn prepare_after_events_observed_replays_cleanly_in_global_and_partitioned_modes() {
    let leaves_v1 = vec![
        (
            "formerly_auth".into(),
            DogwoodFormula::Formerly(
                Window {
                    amount: 20,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![],
                })),
            ),
        ),
        (
            "prev_auth".into(),
            DogwoodFormula::Previous(
                Window {
                    amount: 10,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![],
                })),
            ),
        ),
        (
            "sum_ge_50".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Ge,
                left: Term::Agg {
                    kind: Agg::Sum("a".into()),
                    for_vars: vec!["a".into(), "t".into()],
                    body: Box::new(DogwoodFormula::Formerly(
                        Window {
                            amount: 20,
                            unit: TimeUnit::Seconds,
                        },
                        Box::new(DogwoodFormula::And(
                            Box::new(DogwoodFormula::Predicate(Predicate {
                                identity: test_id("Charge"),
                                args: vec![("amount".into(), Term::Var("a".into()))],
                            })),
                            Box::new(DogwoodFormula::Tp("t".into())),
                        )),
                    )),
                },
                right: Term::Lit(DogwoodValue::Int(50)),
            },
        ),
    ];

    let leaves_v2 = vec![
        (
            "dedup_sum_eq_30".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: Term::Agg {
                    kind: Agg::Sum("a".into()),
                    for_vars: vec!["a".into()],
                    body: Box::new(DogwoodFormula::Formerly(
                        Window {
                            amount: 25,
                            unit: TimeUnit::Seconds,
                        },
                        Box::new(DogwoodFormula::Predicate(Predicate {
                            identity: test_id("Charge"),
                            args: vec![("amount".into(), Term::Var("a".into()))],
                        })),
                    )),
                },
                right: Term::Lit(DogwoodValue::Int(30)),
            },
        ),
        (
            "prev_charge".into(),
            DogwoodFormula::Previous(
                Window {
                    amount: 10,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Charge"),
                    args: vec![],
                })),
            ),
        ),
    ];

    // Global mode: observe first, then prepare, then observe more, then re-prepare.
    let mut global_adapter = TemporalAdapter::new(false);
    global_adapter.try_observe(ev_amount(10, "Auth", 0)).unwrap();
    global_adapter.try_observe(ev_amount(15, "Charge", 30)).unwrap();
    global_adapter.try_observe(ev_amount(25, "Charge", 30)).unwrap();

    global_adapter.prepare(leaves_v1.clone()).unwrap();
    assert_eq!(global_adapter.incremental_leaf_count(), leaves_v1.len());
    assert_adapter_matches_reference(&global_adapter, &leaves_v1, "global_after_late_prepare");

    global_adapter.try_observe(ev_amount(30, "Ping", 0)).unwrap();
    assert_adapter_matches_reference(&global_adapter, &leaves_v1, "global_post_prepare_step3");

    // Re-prepare on existing 4-event trace with different leaves.
    global_adapter.prepare(leaves_v2.clone()).unwrap();
    assert_eq!(global_adapter.incremental_leaf_count(), leaves_v2.len());
    assert_adapter_matches_reference(&global_adapter, &leaves_v2, "global_after_reprepare");
    global_adapter.try_observe(ev_amount(41, "Charge", 10)).unwrap();
    assert_adapter_matches_reference(&global_adapter, &leaves_v2, "global_post_reprepare_step4");

    // Partitioned mode: observe multi-tenant events first, then prepare, then observe more.
    let mut part_adapter = TemporalAdapter::new(true);
    part_adapter
        .set_partition_keys(vec![vec!["user".into()]])
        .expect("set partition keys");
    part_adapter.try_observe(ev_user_amount(10, "Auth", "alice", 0)).unwrap();
    part_adapter.try_observe(ev_user_amount(12, "Charge", "bob", 60)).unwrap();
    part_adapter.try_observe(ev_user_amount(16, "Charge", "alice", 55)).unwrap();

    part_adapter.prepare(leaves_v1.clone()).unwrap();
    assert_adapter_matches_reference(&part_adapter, &leaves_v1, "part_after_late_prepare_alice");
    part_adapter.try_observe(ev_user_amount(20, "Ping", "bob", 0)).unwrap();
    assert_adapter_matches_reference(&part_adapter, &leaves_v1, "part_post_prepare_bob");
}

#[test]
fn global_mode_atomic_out_of_order_rejection() {
    let leaves = vec![
        (
            "since_not_logout".into(),
            DogwoodFormula::Since(
                Window {
                    amount: 20,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Not(Box::new(DogwoodFormula::Predicate(
                    Predicate {
                        identity: test_id("Logout"),
                        args: vec![],
                    },
                )))),
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![],
                })),
            ),
        ),
        (
            "prev_tx".into(),
            DogwoodFormula::Previous(
                Window {
                    amount: 5,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Tx"),
                    args: vec![],
                })),
            ),
        ),
        (
            "tx_sum_eq_10".into(),
            DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: Term::Agg {
                    kind: Agg::Sum("a".into()),
                    for_vars: vec!["a".into(), "t".into()],
                    body: Box::new(DogwoodFormula::Formerly(
                        Window {
                            amount: 20,
                            unit: TimeUnit::Seconds,
                        },
                        Box::new(DogwoodFormula::And(
                            Box::new(DogwoodFormula::Predicate(Predicate {
                                identity: test_id("Tx"),
                                args: vec![("amount".into(), Term::Var("a".into()))],
                            })),
                            Box::new(DogwoodFormula::Tp("t".into())),
                        )),
                    )),
                },
                right: Term::Lit(DogwoodValue::Int(10)),
            },
        ),
    ];

    let mut adapter = TemporalAdapter::new(false);
    adapter.prepare(leaves.clone()).unwrap();
    assert_eq!(adapter.incremental_leaf_count(), leaves.len());

    adapter.try_observe(ev_amount(10, "Auth", 0)).unwrap();
    adapter.try_observe(ev_amount(20, "Tx", 10)).unwrap();
    let before = adapter.evaluate().unwrap();
    assert_adapter_matches_reference(&adapter, &leaves, "global_before_ooo");

    // Out-of-order Logout/Tx event (19 < 20) must be rejected atomically without altering trace or incremental state.
    let err = adapter.try_observe(ev_amount(19, "Logout", 999)).unwrap_err();
    assert!(matches!(err, AdapterRejection::Nonconforming { .. }));
    assert_eq!(adapter.active_trace_len(), 2);
    assert_eq!(adapter.evaluate().unwrap(), before);
    assert_adapter_matches_reference(&adapter, &leaves, "global_after_ooo");

    // Next valid event at t=22 still sees t=20 Tx (prev_tx == true) and unbroken since_not_logout.
    adapter.try_observe(ev_amount(22, "Ping", 0)).unwrap();
    assert_eq!(adapter.active_trace_len(), 3);
    assert_adapter_matches_reference(&adapter, &leaves, "global_after_valid_followup");
    let after = adapter.evaluate().unwrap();
    assert_eq!(after.get("since_not_logout"), Some(&true));
    assert_eq!(after.get("prev_tx"), Some(&true));
    assert_eq!(after.get("tx_sum_eq_10"), Some(&true));
}

#[test]
fn dogwood_deep_ast_32768_on_2mib_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const DEPTH: usize = 32_768;

            // 1. Deep DogwoodValue (Array + Obj nesting): canonicalize, Clone, Debug, Eq, Drop.
            let mut deep_val = DogwoodValue::Int(42);
            for d in 0..DEPTH {
                if d % 2 == 0 {
                    deep_val = DogwoodValue::Array(vec![deep_val]);
                } else {
                    deep_val = DogwoodValue::Obj(vec![("k".into(), deep_val)]);
                }
            }
            let val_clone = deep_val.clone();
            assert_eq!(deep_val, val_clone);
            assert_eq!(deep_val.canonicalize(), val_clone.canonicalize());
            let val_dbg = format!("{deep_val:?}");
            assert!(!val_dbg.is_empty());
            drop(val_clone);
            drop(deep_val);

            // 2. Deep Term (Arith nesting) inside IncrementalTermPlan + IncrementalTermNode.
            let mut deep_term = Term::Lit(DogwoodValue::Int(1));
            for _ in 0..DEPTH {
                deep_term = Term::Arith {
                    op: Arith::Add,
                    left: Box::new(deep_term),
                    right: Box::new(Term::Lit(DogwoodValue::Int(0))),
                };
            }
            let term_clone = deep_term.clone();
            assert_eq!(deep_term, term_clone);
            let term_dbg = format!("{deep_term:?}");
            assert!(!term_dbg.is_empty());

            // 3. Deep DogwoodFormula (even Not chain over Comparison(deep_term == 1) + Formerly) ->
            //    certify_safe_fragment, eval_bool, eval_rows, compile_incremental_plan, IncrementalPlan,
            //    DogwoodIncrementalNode, IncrementalTermPlan, PartitionLeafEngine, Clone, Debug, Eq, Drop.
            let mut deep_temporal = DogwoodFormula::Formerly(
                Window {
                    amount: 10,
                    unit: TimeUnit::Seconds,
                },
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Auth"),
                    args: vec![],
                })),
            );
            for _ in 0..DEPTH {
                deep_temporal = DogwoodFormula::Not(Box::new(deep_temporal));
            }
            let deep_instant_cmp = DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: term_clone,
                right: Term::Lit(DogwoodValue::Int(1)),
            };
            let mut deep_cmp_not = deep_instant_cmp;
            for _ in 0..DEPTH {
                deep_cmp_not = DogwoodFormula::Not(Box::new(deep_cmp_not));
            }
            let combined = DogwoodFormula::And(Box::new(deep_temporal), Box::new(deep_cmp_not));
            let combined_clone = combined.clone();
            assert_eq!(combined, combined_clone);
            let f_dbg = format!("{combined:?}");
            assert!(!f_dbg.is_empty());

            let safe = crv_dogwood::certify_safe_fragment(&combined).expect("safe fragment");
            assert_eq!(safe.formula(), &combined);

            let plan = crv_dogwood::compile_incremental_plan(&combined).expect("incremental plan");
            let plan_clone = plan.clone();
            assert_eq!(plan, plan_clone);
            let plan_dbg = format!("{plan:?}");
            assert!(!plan_dbg.is_empty());

            let mut node =
                crv_dogwood::DogwoodIncrementalNode::from_plan(&plan).expect("incremental node");
            let node_clone = node.clone();
            let node_dbg = format!("{node_clone:?}");
            assert!(!node_dbg.is_empty());
            drop(node_clone);

            let mut leaf_engine =
                crv_dogwood::PartitionLeafEngine::from_plan(&plan).expect("leaf engine");
            let trace = vec![
                ev_amount(10, "Auth", 1),
                ev_amount(15, "Ping", 1),
            ];
            let empty_env = Vec::new();
            for i in 0..trace.len() {
                let inc_v = node.step(&trace[i], i);
                assert!(leaf_engine.step(&trace[i]));
                let b_v = eval_bool(&trace, i, &empty_env, &combined);
                let r_v = !crv_dogwood::eval_rows(&trace, i, &empty_env, &combined).is_empty();
                assert_eq!(inc_v, b_v);
                assert_eq!(leaf_engine.verdict(), b_v);
                assert_eq!(r_v, b_v);
                assert!(b_v, "even Not^32768 must preserve true at step {i}");
            }

            // Explicit deep IncrementalTermPlan / IncrementalTermNode check via public compile_incremental_term_plan.
            let agg_leaf = Term::Agg {
                kind: Agg::Count,
                for_vars: vec!["t".into()],
                body: Box::new(DogwoodFormula::Formerly(
                    Window {
                        amount: 10,
                        unit: TimeUnit::Seconds,
                    },
                    Box::new(DogwoodFormula::Tp("t".into())),
                )),
            };
            let mut deep_term = Term::Arith {
                op: Arith::Mul,
                left: Box::new(agg_leaf),
                right: Box::new(Term::Lit(DogwoodValue::Int(0))),
            };
            for _ in 1..DEPTH {
                deep_term = Term::Arith {
                    op: Arith::Add,
                    left: Box::new(deep_term),
                    right: Box::new(Term::Lit(DogwoodValue::Int(0))),
                };
            }
            let deep_term_plan = crv_dogwood::compile_incremental_term_plan(&deep_term)
                .expect("deep closed Agg-based term must compile to IncrementalTermPlan");
            assert_eq!(deep_term_plan.kind_name(), "Arith");
            assert_eq!(
                crv_dogwood::compile_incremental_term_plan(&Term::Lit(DogwoodValue::Int(0)))
                    .expect("pure lit term compiles")
                    .kind_name(),
                "Pure"
            );
            assert!(
                crv_dogwood::compile_incremental_term_plan(&Term::ContextField(vec!["".into()]))
                    .is_none()
            );
            assert!(crv_dogwood::compile_incremental_term_plan(&Term::Var("x".into())).is_none());
            let tp_clone = deep_term_plan.clone();
            assert_eq!(deep_term_plan, tp_clone);
            assert!(!format!("{deep_term_plan:?}").is_empty());
            let mut term_node =
                crv_dogwood::IncrementalTermNode::from_plan(&deep_term_plan).expect("term node");
            let tn_clone = term_node.clone();
            assert!(!format!("{tn_clone:?}").is_empty());
            assert_eq!(term_node.eval_step(&trace[0], 0), Some(DogwoodValue::Int(0)));
        })
        .expect("spawn 2 MiB stack thread");
    handle.join().expect("dogwood 32768 depth test must not overflow 2 MiB stack");
}

#[test]
fn partition_key_encode_field_path_avoids_dotted_segment_collision() {
    use crv_dogwood::encode_field_path;

    let single_dotted = vec!["a.b".to_string()];
    let split_dotted = vec!["a".to_string(), "b".to_string()];
    let k_single = encode_field_path(&single_dotted);
    let k_split = encode_field_path(&split_dotted);
    assert_eq!(k_single, r"a\.b");
    assert_eq!(k_split, "a.b");
    assert_ne!(k_single, k_split);
    assert_eq!(
        encode_field_path(&["a\\b".to_string(), "c".to_string()]),
        r"a\\b.c"
    );

    let mut adapter = TemporalAdapter::new(true);
    adapter
        .set_partition_keys(vec![single_dotted.clone(), split_dotted.clone()])
        .expect("set partition keys");

    let leaf_match = DogwoodFormula::Formerly(
        Window {
            amount: 60,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::Predicate(Predicate {
            identity: test_id("Read"),
            args: vec![
                (k_single.clone(), Term::Lit(DogwoodValue::Int(1))),
                (k_split.clone(), Term::Lit(DogwoodValue::Int(2))),
            ],
        })),
    );
    adapter
        .prepare(vec![("leaf".to_string(), leaf_match)])
        .expect("prepare adapter");

    // Partition [Int(1), Int(2)] at ts=20
    let ev_match = DogwoodEvent::new(
        20,
        test_id("Read"),
        vec![
            (k_single.clone(), DogwoodValue::Int(1)),
            (k_split.clone(), DogwoodValue::Int(2)),
        ],
    );
    adapter.try_observe(ev_match).expect("observe [1, 2]");
    assert_eq!(adapter.evaluate().unwrap().get("leaf"), Some(&true));
    let tr1 = adapter.active_trace().unwrap();
    assert_eq!(tr1.len(), 1);
    assert_eq!(tr1[0].fields.len(), 2);

    // Swapped partition [Int(2), Int(1)] at earlier ts=10 must route to its own partition
    let ev_swap = DogwoodEvent::new(
        10,
        test_id("Read"),
        vec![
            (k_single.clone(), DogwoodValue::Int(2)),
            (k_split.clone(), DogwoodValue::Int(1)),
        ],
    );
    adapter
        .try_observe(ev_swap)
        .expect("observe [2, 1] in distinct partition");
    assert_eq!(adapter.evaluate().unwrap().get("leaf"), Some(&false));
    let tr2 = adapter.active_trace().unwrap();
    assert_eq!(tr2.len(), 1);

    // Return to partition [Int(1), Int(2)] at ts=25 -> history len 2
    let ev_match_2 = DogwoodEvent::new(
        25,
        test_id("Read"),
        vec![
            (k_single.clone(), DogwoodValue::Int(1)),
            (k_split.clone(), DogwoodValue::Int(2)),
        ],
    );
    adapter
        .try_observe(ev_match_2)
        .expect("observe [1, 2] again");
    assert_eq!(adapter.evaluate().unwrap().get("leaf"), Some(&true));
    let tr3 = adapter.active_trace().unwrap();
    assert_eq!(tr3.len(), 2);
}

#[test]
fn canonical_unicode_scalar_len_and_zero_segment_path_rejected_while_single_empty_allowed() {
    use crv_dogwood::{encode_field_path, try_encode_field_path, value::frame_str};

    // Minor 2: frame_str uses Unicode scalar count (`s.chars().count()`), matching Lean `String.length`.
    assert_eq!(frame_str("é"), "1:é");
    assert_eq!(DogwoodValue::Str("é".into()).canonicalize(), "S1:é");
    assert_eq!(DogwoodValue::Str("aé🚀".into()).canonicalize(), "S3:aé🚀");
    assert_eq!(
        DogwoodValue::Entity {
            ty: "User".into(),
            id: "é".into(),
        }
        .canonicalize(),
        "E4:User1:é"
    );
    assert_eq!(
        DogwoodValue::decimal_from_raw("badé").canonicalize(),
        "U4:badé"
    );

    // Minor 1: zero-segment `&[]` is rejected while single empty-segment `[""]` is preserved.
    assert_eq!(try_encode_field_path(&[]), None);
    assert_eq!(try_encode_field_path(&["".to_string()]), Some(String::new()));
    assert!(std::panic::catch_unwind(|| encode_field_path(&[])).is_err());
    assert_eq!(encode_field_path(&["".to_string()]), "");

    let mut ev_lookup = DogwoodEvent::new(10, test_id("Read"), vec![]);
    ev_lookup.context_values = vec![
        (vec![], DogwoodValue::Int(99)),
        (vec!["".to_string()], DogwoodValue::Int(31)),
    ];
    ev_lookup.scope_values = vec![
        (vec![], DogwoodValue::Int(77)),
        (vec!["".to_string()], DogwoodValue::Int(31)),
    ];
    assert_eq!(ev_lookup.lookup_context(&[]), None);
    assert_eq!(ev_lookup.lookup_scope(&[]), None);
    assert_eq!(
        ev_lookup.lookup_context(&["".to_string()]),
        Some(DogwoodValue::Int(31))
    );
    assert_eq!(
        ev_lookup.lookup_scope(&["".to_string()]),
        Some(DogwoodValue::Int(31))
    );

    let empty_env = Vec::new();
    assert!(!eval_bool(
        std::slice::from_ref(&ev_lookup),
        0,
        &empty_env,
        &DogwoodFormula::Comparison {
            op: Cmp::Eq,
            left: Term::ContextField(vec![]),
            right: Term::Lit(DogwoodValue::Int(99)),
        },
    ));
    assert!(eval_bool(
        std::slice::from_ref(&ev_lookup),
        0,
        &empty_env,
        &DogwoodFormula::Comparison {
            op: Cmp::Eq,
            left: Term::ContextField(vec!["".to_string()]),
            right: Term::Lit(DogwoodValue::Int(31)),
        },
    ));
    assert!(!eval_bool(
        std::slice::from_ref(&ev_lookup),
        0,
        &empty_env,
        &DogwoodFormula::Comparison {
            op: Cmp::Eq,
            left: Term::ScopeField(vec![]),
            right: Term::Lit(DogwoodValue::Int(77)),
        },
    ));
    assert!(eval_bool(
        std::slice::from_ref(&ev_lookup),
        0,
        &empty_env,
        &DogwoodFormula::Comparison {
            op: Cmp::Eq,
            left: Term::ScopeField(vec!["".to_string()]),
            right: Term::Lit(DogwoodValue::Int(31)),
        },
    ));

    let mut adapter = TemporalAdapter::new(true);
    adapter
        .set_partition_keys(vec![vec!["".to_string()]])
        .expect("single empty segment `[\"\"]` is valid");
    assert!(
        adapter.set_partition_keys(vec![vec![]]).is_err(),
        "zero-segment `&[]` partition key must return Err"
    );

    let leaf = DogwoodFormula::Formerly(
        Window {
            amount: 60,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::Predicate(Predicate {
            identity: test_id("Read"),
            args: vec![("".to_string(), Term::Lit(DogwoodValue::Int(31)))],
        })),
    );
    adapter
        .prepare(vec![("leaf".to_string(), leaf)])
        .expect("prepare adapter");

    adapter
        .try_observe(DogwoodEvent::new(
            20,
            test_id("Read"),
            vec![("".to_string(), DogwoodValue::Int(31))],
        ))
        .expect("observe [Int(31)] in empty-named single-segment partition");
    assert_eq!(adapter.evaluate().unwrap().get("leaf"), Some(&true));

    adapter
        .try_observe(DogwoodEvent::new(
            5,
            test_id("Read"),
            vec![("".to_string(), DogwoodValue::Int(99))],
        ))
        .expect("observe [Int(99)] in isolated partition");
    assert_eq!(adapter.evaluate().unwrap().get("leaf"), Some(&false));
}

#[test]
fn round17_major1_rejects_rekey_after_observe_preserves_state_and_minor3_rejects_empty_ast_paths() {
    use crv_dogwood::{
        Mode, row_flow, try_to_core_plan, validate_formula_field_paths, validate_term_field_paths,
    };

    // 1. Round-17 Major 1: Partitioned temporal monitor rejects re-keying once events are observed
    //    without mutating partition_keys, traces, or incremental state, while same-key is idempotent.
    let flag_leaf = DogwoodFormula::Formerly(
        Window {
            amount: 10,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::Predicate(Predicate {
            identity: test_id("Act"),
            args: vec![("flag".into(), Term::Lit(DogwoodValue::Int(1)))],
        })),
    );
    let mut adapter = TemporalAdapter::new(true);
    adapter
        .set_partition_keys(vec![vec!["a".into()]])
        .expect("initial partition key [a]");
    adapter
        .prepare(vec![("leaf".into(), flag_leaf.clone())])
        .expect("prepare leaf");

    // Pre-observation rekey succeeds and cleanly resets empty incremental caches.
    adapter
        .set_partition_keys(vec![vec!["b".into()]])
        .expect("pre-observation rekey to [b] allowed");
    adapter
        .set_partition_keys(vec![vec!["a".into()]])
        .expect("pre-observation rekey back to [a] allowed");

    let mk_ev = |ts: i64, a: i64, b: i64, flag: i64| {
        DogwoodEvent::new(
            ts,
            test_id("Act"),
            vec![
                ("a".into(), DogwoodValue::Int(a)),
                ("b".into(), DogwoodValue::Int(b)),
                ("flag".into(), DogwoodValue::Int(flag)),
            ],
        )
    };
    adapter.try_observe(mk_ev(0, 7, 9, 1)).expect("observe t=0");
    assert!(adapter.has_observed());
    assert_eq!(adapter.evaluate().unwrap().get("leaf"), Some(&true));

    // Rekeying to ["b"] after observation must fail and keep ["a"] intact.
    let err = adapter
        .set_partition_keys(vec![vec!["b".into()]])
        .expect_err("rekey after observation must return Err");
    assert!(err.contains("after event observation"), "got: {err}");
    assert_eq!(adapter.partition_keys(), &[vec!["a".to_string()]]);
    assert_eq!(adapter.active_trace_len(), 1);
    assert_eq!(adapter.evaluate().unwrap().get("leaf"), Some(&true));

    // Re-applying identical partition keys ["a"] remains idempotent Ok(()).
    adapter
        .set_partition_keys(vec![vec!["a".into()]])
        .expect("same partition keys must remain idempotent");
    // Rejected empty key path must also fail without clobbering existing keys/state.
    assert!(adapter.set_partition_keys(vec![vec![]]).is_err());
    assert_eq!(adapter.partition_keys(), &[vec!["a".to_string()]]);

    // Step t=1 on ["a"] with (a=8, b=7, flag=0): active partition a=8 has only this 1 event => false.
    adapter.try_observe(mk_ev(1, 8, 7, 0)).expect("observe t=1 on [a]");
    assert_eq!(adapter.active_trace_len(), 1);
    assert_eq!(adapter.evaluate().unwrap().get("leaf"), Some(&false));

    // Replay the exact same 2 events on a fresh adapter configured with ["b"]:
    // t=0: (a=7, b=9, flag=1) -> b=9; t=1: (a=8, b=7, flag=0) -> active partition b=7 has 1 event => Once_[0,10](flag=1) is false.
    let mut fresh_b = TemporalAdapter::new(true);
    fresh_b
        .set_partition_keys(vec![vec!["b".into()]])
        .expect("fresh [b]");
    fresh_b
        .prepare(vec![("leaf".into(), flag_leaf)])
        .expect("prepare fresh_b");
    fresh_b.try_observe(mk_ev(0, 7, 9, 1)).expect("t=0 b=9");
    fresh_b.try_observe(mk_ev(1, 8, 7, 0)).expect("t=1 b=7");
    assert_eq!(fresh_b.active_trace_len(), 1);
    assert_eq!(fresh_b.evaluate().unwrap().get("leaf"), Some(&false));

    // 2. Round-17 Minor 3: reject zero-segment [] paths directly on constructed Rust ASTs
    //    while preserving single empty-segment [""].
    let bad_ctx_formula = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::ContextField(vec![]),
        right: Term::Lit(DogwoodValue::Int(31)),
    };
    let bad_scope_formula = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::ScopeField(vec![]),
        right: Term::Lit(DogwoodValue::Int(31)),
    };
    let bad_nested_pred = DogwoodFormula::Predicate(Predicate {
        identity: test_id("Act"),
        args: vec![(
            "ctx".into(),
            Term::Arith {
                op: Arith::Add,
                left: Box::new(Term::ContextField(vec![])),
                right: Box::new(Term::Lit(DogwoodValue::Int(1))),
            },
        )],
    });
    let ok_single_empty_ctx = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::ContextField(vec!["".into()]),
        right: Term::Lit(DogwoodValue::Int(31)),
    };
    let ok_single_empty_scope = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::ScopeField(vec!["".into()]),
        right: Term::Lit(DogwoodValue::Int(31)),
    };

    assert!(validate_term_field_paths(&Term::ContextField(vec![])).is_err());
    assert!(validate_term_field_paths(&Term::ScopeField(vec![])).is_err());
    assert!(validate_term_field_paths(&Term::ContextField(vec!["".into()])).is_ok());
    assert!(validate_term_field_paths(&Term::ScopeField(vec!["".into()])).is_ok());

    for bad in [&bad_ctx_formula, &bad_scope_formula, &bad_nested_pred] {
        assert!(validate_formula_field_paths(bad).is_err());
        assert!(certify_safe_fragment(bad).is_none());
        assert!(row_flow(Mode::Bool, &[], bad).is_none());
        assert!(row_flow(Mode::Rows, &[], bad).is_none());
        assert!(is_incrementally_supported(bad) == false);
    }
    for ok_empty in [&ok_single_empty_ctx, &ok_single_empty_scope] {
        assert!(validate_formula_field_paths(ok_empty).is_ok());
        let safe = certify_safe_fragment(ok_empty).expect("[\"\"] must certify SafeFragment");
        assert!(try_to_core_plan(&safe).is_ok());
        assert!(row_flow(Mode::Bool, &[], ok_empty).is_some());
        assert!(row_flow(Mode::Rows, &[], ok_empty).is_some());
    }

    // TemporalAdapter::prepare must atomically reject bad formulas without clobbering prior state.
    assert!(
        fresh_b
            .prepare(vec![
                ("ok".into(), ok_single_empty_ctx.clone()),
                ("bad".into(), bad_ctx_formula.clone()),
            ])
            .is_err()
    );
    assert!(fresh_b.prepare(vec![("bad".into(), bad_scope_formula)]).is_err());
    // Prior prepared leaves & observed trace on fresh_b remain untouched after failed prepare.
    assert_eq!(fresh_b.evaluate().unwrap().get("leaf"), Some(&false));

    let mut clean_empty = TemporalAdapter::new(false);
    clean_empty
        .prepare(vec![
            ("ctx_empty".into(), ok_single_empty_ctx),
            ("scope_empty".into(), ok_single_empty_scope),
        ])
        .expect("single empty-segment [\"\"] succeeds in prepare");
    let mut ev_e = DogwoodEvent::new(1, test_id("Act"), vec![]);
    ev_e.context_values = vec![(vec!["".into()], DogwoodValue::Int(31))];
    ev_e.scope_values = vec![(vec!["".into()], DogwoodValue::Int(31))];
    clean_empty.try_observe(ev_e).expect("observe");
    let verdicts = clean_empty.evaluate().unwrap();
    assert_eq!(verdicts.get("ctx_empty"), Some(&true));
    assert_eq!(verdicts.get("scope_empty"), Some(&true));
}

#[test]
fn compile_incremental_plan_opaque_plan_and_rejects_context_field() {
    use crv_dogwood::{DogwoodIncrementalNode, compile_incremental_plan};

    let f_formerly = DogwoodFormula::Formerly(
        Window {
            amount: 10,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::Predicate(Predicate {
            identity: test_id("a"),
            args: Vec::new(),
        })),
    );
    let plan = compile_incremental_plan(&f_formerly)
        .expect("Formerly_[0,10](action = a) must compile incrementally");
    assert_eq!(plan.kind_name(), "Formerly");
    let mut node = DogwoodIncrementalNode::from_plan(&plan).expect("node from opaque plan");
    let ev0 = DogwoodEvent::new(0, test_id("a"), Vec::new());
    let ev1 = DogwoodEvent::new(1, test_id("b"), Vec::new());
    assert!(node.step(&ev0, 0));
    assert!(node.step(&ev1, 1));

    let bad_ctx_empty = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::ContextField(vec![]),
        right: Term::Lit(DogwoodValue::Int(1)),
    };
    assert!(compile_incremental_plan(&bad_ctx_empty).is_none());

    let bad_ctx_nonempty = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::ContextField(vec!["x".into()]),
        right: Term::Lit(DogwoodValue::Int(1)),
    };
    assert!(compile_incremental_plan(&bad_ctx_nonempty).is_none());
}

#[test]
fn temporal_adapter_prepare_rejects_duplicate_leaf_ids_atomically() {
    let mut adapter = TemporalAdapter::new(false);
    let f_ok = DogwoodFormula::Predicate(Predicate {
        identity: test_id("a"),
        args: Vec::new(),
    });
    adapter
        .prepare(vec![("ok".into(), f_ok)])
        .expect("initial prepare succeeds");
    adapter
        .try_observe(DogwoodEvent::new(0, test_id("a"), Vec::new()))
        .expect("observe a@0 succeeds");
    assert_eq!(adapter.evaluate().unwrap().get("ok"), Some(&true));

    let f_false = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::Lit(DogwoodValue::Int(1)),
        right: Term::Lit(DogwoodValue::Int(0)),
    };
    let f_true = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::Lit(DogwoodValue::Int(1)),
        right: Term::Lit(DogwoodValue::Int(1)),
    };
    let err = adapter
        .prepare(vec![("p".into(), f_false), ("p".into(), f_true.clone())])
        .unwrap_err();
    assert!(
        err.contains("duplicate leaf id")
            && err.contains("`p`")
            && err.contains("0")
            && err.contains("1"),
        "unexpected duplicate leaf id error: {err}"
    );
    // Prior leaves and observed verdicts must remain completely intact after rejected prepare.
    assert_eq!(adapter.evaluate().unwrap().get("ok"), Some(&true));

    // Long UTF-8 leaf IDs (> 64 chars) are bounded at char boundaries without panic.
    let long_id = "é".repeat(100);
    let err_long = adapter
        .prepare(vec![
            (long_id.clone(), f_true.clone()),
            (long_id, f_true.clone()),
        ])
        .unwrap_err();
    assert!(
        err_long.contains("duplicate leaf id") && err_long.contains("len=200"),
        "unexpected bounded long leaf id error: {err_long}"
    );
    assert_eq!(adapter.evaluate().unwrap().get("ok"), Some(&true));

    // Distinct leaf replacement on a subsequent valid prepare succeeds cleanly.
    adapter
        .prepare(vec![("fresh".into(), f_true)])
        .expect("distinct leaf batch succeeds");
    assert_eq!(adapter.evaluate().unwrap().get("fresh"), Some(&true));
}
