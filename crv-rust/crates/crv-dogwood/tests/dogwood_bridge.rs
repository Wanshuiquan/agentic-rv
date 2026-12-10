use crv_dogwood::{
    AdapterRejection, Agg, Arith, Cmp, DogwoodEvent, DogwoodFormula, DogwoodValue, Identity,
    Predicate, TemporalAdapter, Term, TimeUnit, Window, arith_saturate_i64, certify_safe_fragment,
    distinct_rows, eval_bool, eval_checked_bool, eval_checked_rows, eval_comparison, eval_rows,
    project_dedup, sum_clamp_i64, to_core_plan,
};

fn test_id(action: &str) -> Identity {
    Identity {
        namespace: vec!["App".into(), "Action".into()],
        action: action.into(),
        kind: "request".into(),
    }
}

#[test]
fn open_tp_modes_diverge_and_exists_tp_modes_agree() {
    // Open formula: tp("t") && t == 0
    let open_formula = DogwoodFormula::And(
        Box::new(DogwoodFormula::Tp("t".into())),
        Box::new(DogwoodFormula::Comparison {
            op: Cmp::Eq,
            left: Term::Var("t".into()),
            right: Term::Lit(DogwoodValue::Int(0)),
        }),
    );
    let closed_formula = DogwoodFormula::Exists("t".into(), Box::new(open_formula.clone()));

    let trace = vec![DogwoodEvent::new(100, test_id("Ping"), vec![])];
    let env = vec![];

    // CRV.Dogwood.open_tp_modes_diverge: evalBool returns false, evalRows returns 1 row!
    assert!(!eval_bool(&trace, 0, &env, &open_formula));
    assert_eq!(eval_rows(&trace, 0, &env, &open_formula).len(), 1);

    // CRV.Dogwood.exists_tp_modes_agree: exists binds "t" via evalRows, so both agree!
    assert!(eval_bool(&trace, 0, &env, &closed_formula));
    assert_eq!(eval_rows(&trace, 0, &env, &closed_formula).len(), 1);
}

#[test]
fn unresolved_not_equal_returns_false_never_negation_of_eq() {
    let formula = DogwoodFormula::Comparison {
        op: Cmp::Ne,
        left: Term::Var("unbound_x".into()),
        right: Term::Lit(DogwoodValue::Int(5)),
    };
    let trace = vec![DogwoodEvent::new(0, test_id("Ping"), vec![])];
    assert!(!eval_bool(&trace, 0, &vec![], &formula));
    assert!(!eval_comparison(Cmp::Ne, None, Some(&DogwoodValue::Int(5))));
}

#[test]
fn canonical_decimal_null_stripping_and_set_arrays() {
    let d1 = DogwoodValue::decimal_from_raw("02.5");
    let d2 = DogwoodValue::decimal_from_raw("2.5000");
    assert!(d1.dom_eq(&d2));

    let neg_zero = DogwoodValue::decimal_from_raw("-0.0");
    let pos_zero = DogwoodValue::decimal_from_raw("0.000");
    assert!(neg_zero.dom_eq(&pos_zero));

    let arr1 = DogwoodValue::Array(vec![
        DogwoodValue::Str("b".into()),
        DogwoodValue::Null,
        DogwoodValue::Str("a".into()),
        DogwoodValue::Str("b".into()),
    ]);
    let arr2 = DogwoodValue::Array(vec![
        DogwoodValue::Str("a".into()),
        DogwoodValue::Str("b".into()),
    ]);
    assert!(arr1.dom_eq(&arr2));

    let obj1 = DogwoodValue::Obj(vec![
        ("a".into(), DogwoodValue::Int(1)),
        ("b".into(), DogwoodValue::Null),
    ]);
    let obj2 = DogwoodValue::Obj(vec![("a".into(), DogwoodValue::Int(1))]);
    assert!(obj1.dom_eq(&obj2));
}

#[test]
fn sum_i128_accumulate_single_clamp_and_arith_saturating() {
    // Intermediate sum exceeds i64::MAX, then subtracts back inside i64 range!
    let rows = vec![
        vec![("v".into(), DogwoodValue::Int(i64::MAX))],
        vec![("v".into(), DogwoodValue::Int(100))],
        vec![("v".into(), DogwoodValue::Int(-150))],
    ];
    let (sum_val, fits) = sum_clamp_i64(&rows, "v");
    assert!(fits);
    assert_eq!(sum_val, i64::MAX - 50);

    // Overflowing sum clamps once
    let big_rows = vec![
        vec![("v".into(), DogwoodValue::Int(i64::MAX))],
        vec![("v".into(), DogwoodValue::Int(10))],
    ];
    let (clamped, big_fits) = sum_clamp_i64(&big_rows, "v");
    assert!(!big_fits);
    assert_eq!(clamped, i64::MAX);

    // Per-node Term::Arith saturates
    assert_eq!(arith_saturate_i64(i64::MAX, 1, 0), i64::MAX);

    // End-to-end Term::Agg(Count / Sum) over eval_bool
    let agg_trace = vec![
        DogwoodEvent::new(1, test_id("Tx"), vec![("amt".into(), DogwoodValue::Int(10))]),
        DogwoodEvent::new(2, test_id("Tx"), vec![("amt".into(), DogwoodValue::Int(25))]),
    ];
    let agg_body = Box::new(DogwoodFormula::Formerly(
        Window {
            amount: 10,
            unit: TimeUnit::Seconds,
        },
        Box::new(DogwoodFormula::Predicate(Predicate {
            identity: test_id("Tx"),
            args: vec![("amt".into(), Term::Var("a".into()))],
        })),
    ));
    let sum_eq_35 = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::Agg {
            kind: Agg::Sum("a".into()),
            for_vars: vec!["a".into()],
            body: agg_body.clone(),
        },
        right: Term::Lit(DogwoodValue::Int(35)),
    };
    let count_eq_2 = DogwoodFormula::Comparison {
        op: Cmp::Eq,
        left: Term::Agg {
            kind: Agg::Count,
            for_vars: vec!["a".into()],
            body: agg_body,
        },
        right: Term::Lit(DogwoodValue::Int(2)),
    };
    assert!(eval_bool(&agg_trace, 1, &vec![], &sum_eq_35));
    assert!(eval_bool(&agg_trace, 1, &vec![], &count_eq_2));

    // project_dedup preserves missing-column singleton empty row on non-empty input
    let proj = project_dedup(&["missing".into()], &[vec![("other".into(), DogwoodValue::Int(1))]]);
    assert_eq!(proj.len(), 1);
    assert!(proj[0].is_empty());
    assert!(project_dedup(&["missing".into()], &[]).is_empty());
    assert_eq!(distinct_rows(vec![vec![], vec![]]).len(), 1);
}

#[test]
fn safe_fragment_dual_plan_and_temporal_adapter_lifecycle() {
    // exists (x: Long). formerly within 10s (Read{ user: x } && x == "alice")
    let leaf_formula = DogwoodFormula::Exists(
        "x".into(),
        Box::new(DogwoodFormula::Formerly(
            Window {
                amount: 10,
                unit: TimeUnit::Seconds,
            },
            Box::new(DogwoodFormula::And(
                Box::new(DogwoodFormula::Predicate(Predicate {
                    identity: test_id("Read"),
                    args: vec![("input.user".into(), Term::Var("x".into()))],
                })),
                Box::new(DogwoodFormula::Comparison {
                    op: Cmp::Eq,
                    left: Term::Var("x".into()),
                    right: Term::Lit(DogwoodValue::Str("alice".into())),
                }),
            )),
        )),
    );
    // Notice SafeFragment requires Left-Predicate direct propagation OR exists-rows join;
    // since And joins in rows mode and Formerly checks predicate binding, certify succeeds!
    let safe = certify_safe_fragment(&leaf_formula).expect("safe fragment");
    let (bool_plan, rows_plan) = to_core_plan(&safe);

    let mut adapter = TemporalAdapter::new(false);
    adapter.set_generation(1);
    assert!(!adapter.supports_policy_update());
    adapter.prepare(vec![("leaf_0".into(), leaf_formula.clone())]).unwrap();

    // Evaluating before any event returns explicit error
    assert!(adapter.evaluate().is_err());

    let ev0 = DogwoodEvent::new(
        10,
        test_id("Read"),
        vec![("input.user".into(), DogwoodValue::Str("alice".into()))],
    );
    adapter.try_observe(ev0.clone()).unwrap();

    // Out-of-order event rejected before mutating history!
    let bad_ev = DogwoodEvent::new(5, test_id("Read"), vec![]);
    let err = adapter.try_observe(bad_ev).unwrap_err();
    assert!(matches!(err, AdapterRejection::Nonconforming { .. }));
    assert_eq!(adapter.active_trace_len(), 1);

    let verdicts = adapter.evaluate().unwrap();
    assert_eq!(verdicts.get("leaf_0"), Some(&true));

    // Check dual plans agree with direct eval
    let ev1 = DogwoodEvent::new(25, test_id("Write"), vec![]);
    let tr = vec![ev0, ev1];
    assert_eq!(
        eval_checked_bool(&bool_plan, &tr, 1, &vec![]),
        Some(false) // 25 - 10 = 15 > 10s!
    );
    assert_eq!(
        eval_checked_rows(&rows_plan, &tr, 0, &vec![]).map(|(r, _)| r.len()),
        Some(1)
    );
    let _ = (Arith::Add, Term::Wildcard);
}

#[cfg(feature = "dogwood-upstream")]
#[test]
fn dogwood_upstream_authorizer_end_to_end() {
    use crv_dogwood::DogwoodTemporalEngine;
    use dogwood_language::{
        Authorizer, Decision, Event, InMemoryTemporalEngine, ParsedPolicySet, PolicySchema,
        Rejection, ServiceSchema, UNPINNED_EVENT_SCHEMA, Value,
    };

    let action_schema = PolicySchema::from_cedarschema_str(
        r#"
namespace App {
  entity User;
  action Read appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { user: String, amount: Long } }
  };
  action Write appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { user: String, amount: Long } }
  };
}
"#,
    )
    .expect("action schema");

    let unpinned_service = ServiceSchema::builder()
        .event_schema_str(UNPINNED_EVENT_SCHEMA)
        .build()
        .expect("unpinned service schema");

    let policy_src = r#"
permit(
  principal is App::User,
  action == App::Action::"Write",
  resource
) when {
  temporal {
    formerly within 60s
      App::Action::"Read"::request{ input.user: context.input.user }
  } &&
  temporal {
    previous within 60s
      App::Action::"Read"::request{ input.user: context.input.user }
  } &&
  temporal {
    (App::Action::"Write"::request{ input.user: context.input.user })
      since within 60s
      (App::Action::"Read"::request{ input.user: context.input.user })
  } &&
  temporal {
    exists (u: String).
      (formerly within 60s App::Action::"Read"::request{ input.user: u } && u == context.input.user) &&
    ((sum a for (a: Long), (u2: String).
        where formerly within 60s
          App::Action::"Read"::request{ input.user: u2, input.amount: a }) >= 10) &&
    ((count for (u3: String).
        where formerly within 60s
          App::Action::"Read"::request{ input.user: u3 }) >= 1)
  }
};
"#;
    let parsed = ParsedPolicySet::parse_with(policy_src, &unpinned_service, &Default::default())
        .expect("parse policy");
    let lowered = parsed.lower(&action_schema).expect("lower policy");

    let mut ref_auth = Authorizer::builder(lowered.clone())
        .temporal_engine(InMemoryTemporalEngine::new())
        .build()
        .expect("build reference authorizer");
    let mut crv_auth = Authorizer::builder(lowered)
        .temporal_engine(DogwoodTemporalEngine::new(false))
        .build()
        .expect("build authorizer with DogwoodTemporalEngine");

    let read_ev = Event::builder("App::Action::Read", "request")
        .timestamp(100)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .request_context("input", "user", Value::String("alice".into()))
        .request_context("input", "amount", Value::Int(15))
        .field("input", "user", Value::String("alice".into()))
        .field("input", "amount", Value::Int(15))
        .build();
    let ref_r0 = ref_auth.submit(&read_ev).unwrap().expect("ref read decision");
    let crv_r0 = crv_auth.submit(&read_ev).unwrap().expect("crv read decision");
    assert_eq!(ref_r0.decision(), Decision::Deny);
    assert_eq!(crv_r0.decision(), Decision::Deny);

    // Out-of-order history event must be rejected with Rejection::Nonconforming without corrupting history
    let bad_ev = Event::builder("App::Action::Read", "response")
        .timestamp(50)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .field("input", "user", Value::String("alice".into()))
        .field("input", "amount", Value::Int(99))
        .build();
    let rej = crv_auth.submit(&bad_ev).unwrap_err();
    assert!(matches!(rej, Rejection::Nonconforming { .. }));

    // Next valid decision event at t=120 still sees read_ev cleanly and agrees with InMemoryTemporalEngine
    let write_ev = Event::builder("App::Action::Write", "request")
        .timestamp(120)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .request_context("input", "user", Value::String("alice".into()))
        .request_context("input", "amount", Value::Int(0))
        .field("input", "user", Value::String("alice".into()))
        .field("input", "amount", Value::Int(0))
        .build();
    let ref_r1 = ref_auth.submit(&write_ev).unwrap().expect("ref write decision");
    let crv_r1 = crv_auth.submit(&write_ev).unwrap().expect("crv write decision");
    assert_eq!(ref_r1.decision(), Decision::Allow, "ref_r1 = {ref_r1:?}");
    assert_eq!(crv_r1.decision(), Decision::Allow, "crv_r1 = {crv_r1:?}");

    // Also test default pinned ServiceSchema with partitioned evaluation enabled
    let pinned_service = ServiceSchema::defaults();
    let pinned_policy = r#"
permit(
  principal is App::User,
  action == App::Action::"Write",
  resource
) when {
  temporal {
    formerly within 60s
      App::Action::"Read"::request{ input.user: context.input.user }
  }
};
"#;
    let parsed_p = ParsedPolicySet::parse_with(pinned_policy, &pinned_service, &Default::default())
        .expect("parse pinned policy");
    let lowered_p = parsed_p.lower(&action_schema).expect("lower pinned policy");
    let mut ref_part = Authorizer::builder(lowered_p.clone())
        .partition_temporal()
        .build()
        .expect("ref partitioned authorizer");
    let mut crv_part = Authorizer::builder(lowered_p)
        .partition_temporal()
        .temporal_engine(DogwoodTemporalEngine::new(true))
        .build()
        .expect("crv partitioned authorizer");

    let ev_alice = Event::builder("App::Action::Read", "request")
        .timestamp(10)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .request_context("input", "user", Value::String("alice".into()))
        .request_context("input", "amount", Value::Int(1))
        .field("input", "user", Value::String("alice".into()))
        .field("input", "amount", Value::Int(1))
        .build();
    ref_part.submit(&ev_alice).unwrap();
    crv_part.submit(&ev_alice).unwrap();

    let write_alice = Event::builder("App::Action::Write", "request")
        .timestamp(20)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .request_context("input", "user", Value::String("alice".into()))
        .request_context("input", "amount", Value::Int(0))
        .field("input", "user", Value::String("alice".into()))
        .field("input", "amount", Value::Int(0))
        .build();
    assert_eq!(
        ref_part.submit(&write_alice).unwrap().unwrap().decision(),
        Decision::Allow
    );
    assert_eq!(
        crv_part.submit(&write_alice).unwrap().unwrap().decision(),
        Decision::Allow
    );

    // Partition isolation check: Bob has not Read in his own partition even when matching Alice's user field
    let write_bob = Event::builder("App::Action::Write", "request")
        .timestamp(25)
        .principal("App::User::\"bob\"")
        .resource("App::User::\"doc\"")
        .request_context("input", "user", Value::String("alice".into()))
        .request_context("input", "amount", Value::Int(0))
        .field("input", "user", Value::String("alice".into()))
        .field("input", "amount", Value::Int(0))
        .build();
    assert_eq!(
        ref_part.submit(&write_bob).unwrap().unwrap().decision(),
        Decision::Deny
    );
    assert_eq!(
        crv_part.submit(&write_bob).unwrap().unwrap().decision(),
        Decision::Deny
    );
}

#[cfg(feature = "dogwood-upstream")]
#[test]
fn dogwood_upstream_prepare_deep_ast_32768_on_2mib_stack() {
    use crv_dogwood::DogwoodTemporalEngine;
    use dogwood_language::temporal_ast::{Condition, ConditionKind};
    use dogwood_language::{
        Event, ParsedPolicySet, PolicySchema, ServiceSchema, TemporalEngine, Value,
    };

    let handle = std::thread::Builder::new()
        .name("dogwood-upstream-prepare-32768".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let action_schema = PolicySchema::from_cedarschema_str(
                r#"
namespace App {
  entity User;
  action Read appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { user: String } }
  };
  action Write appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { user: String } }
  };
}
"#,
            )
            .expect("action schema");
            let service = ServiceSchema::defaults();
            let policy_src = r#"
permit(
  principal is App::User,
  action == App::Action::"Write",
  resource
) when {
  temporal {
    formerly within 60s
      App::Action::"Read"::request{ input.user: context.input.user }
  }
};
"#;
            let parsed = ParsedPolicySet::parse_with(policy_src, &service, &Default::default())
                .expect("parse policy");
            let lowered = parsed.lower(&action_schema).expect("lower policy");
            let mut leaf = lowered
                .temporal_fields()
                .next()
                .expect("at least one temporal leaf")
                .clone();
            let span = leaf.condition.span.clone();
            let base = leaf.condition.condition.clone();

            // Wrap the lowered condition with 32,768 `Not` layers (even parity -> identical semantics)
            let mut deep = base;
            for _ in 0..32_768usize {
                deep = Condition {
                    span: span.clone(),
                    kind: ConditionKind::Not {
                        inner: Box::new(deep),
                    },
                };
            }
            leaf.condition.condition = deep;

            let mut engine = DogwoodTemporalEngine::new(false);
            engine
                .prepare(&[leaf], lowered.cedar_schema(), &[])
                .expect("prepare depth-32768 condition cleanly on 2 MiB stack");

            // Also check `try_observe` with nested `Value::Array`/`Object` (convert_value)
            let mut nested_val = Value::String("alice".into());
            for i in 0..512usize {
                if i % 2 == 0 {
                    nested_val = Value::Array(vec![nested_val]);
                } else {
                    let mut m = std::collections::BTreeMap::new();
                    m.insert("v".to_string(), nested_val);
                    nested_val = Value::Object(m);
                }
            }
            let ev_read = Event::builder("App::Action::Read", "request")
                .timestamp(10)
                .principal("App::User::\"alice\"")
                .resource("App::User::\"doc\"")
                .request_context("input", "user", Value::String("alice".into()))
                .field("input", "user", Value::String("alice".into()))
                .field("extra", "deep", nested_val)
                .build();
            engine.try_observe(&ev_read).expect("try_observe read");

            let ev_write = Event::builder("App::Action::Write", "request")
                .timestamp(20)
                .principal("App::User::\"alice\"")
                .resource("App::User::\"doc\"")
                .request_context("input", "user", Value::String("alice".into()))
                .field("input", "user", Value::String("alice".into()))
                .build();
            engine.try_observe(&ev_write).expect("try_observe write");

            let bindings = engine.evaluate().expect("evaluate deep leaf");
            assert_eq!(bindings.values().copied().collect::<Vec<_>>(), vec![true]);
        })
        .expect("spawn 2 MiB thread");
    handle
        .join()
        .expect("dogwood_upstream_prepare_deep_ast_32768_on_2mib_stack finished cleanly");
}

#[cfg(feature = "dogwood-upstream")]
#[test]
fn dogwood_upstream_scope_attr_deep_value_32768_on_2mib_stack() {
    use crv_dogwood::DogwoodTemporalEngine;
    use dogwood_language::temporal_ast::{
        CmpOp as DwCmpOp, Condition, ConditionKind, Interval as DwInterval, Term as DwTerm,
        TimeUnit as DwTimeUnit, WithinSpec,
    };
    use dogwood_language::{
        Event, ParsedPolicySet, PolicySchema, ServiceSchema, TemporalEngine, Value,
    };
    use std::collections::BTreeMap;

    fn dispose_upstream_events_safely(events: Vec<Event>) {
        // `dogwood_language::Event` keeps its entity map private (`pub(crate)`) and upstream
        // `dogwood_language::Value` derives recursive `Drop`; move live test events to a
        // dedicated disposal stack only after 2 MiB engine checks complete.
        std::thread::Builder::new()
            .name("dispose-upstream-events".to_string())
            .stack_size(32 * 1024 * 1024)
            .spawn(move || drop(events))
            .expect("spawn disposal thread")
            .join()
            .expect("disposal thread finished");
    }

    let handle = std::thread::Builder::new()
        .name("dogwood-upstream-scope-attr-32768".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let action_schema = PolicySchema::from_cedarschema_str(
                r#"
namespace App {
  entity User;
  action Read appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { user: String } }
  };
}
"#,
            )
            .expect("action schema");
            let service = ServiceSchema::defaults();
            let policy_src = r#"
permit(
  principal is App::User,
  action == App::Action::"Read",
  resource
) when {
  temporal {
    formerly within 60s
      App::Action::"Read"::request{ input.user: context.input.user }
  }
};
"#;
            let parsed = ParsedPolicySet::parse_with(policy_src, &service, &Default::default())
                .expect("parse policy");
            let lowered = parsed.lower(&action_schema).expect("lower policy");
            let mut leaf_p = lowered
                .temporal_fields()
                .next()
                .expect("at least one temporal leaf")
                .clone();
            let leaf_p_id = leaf_p.id.clone();
            let span = leaf_p.condition.span.clone();
            let mut leaf_r = leaf_p.clone();
            let leaf_r_id = "__temporal_resource_payload".to_string();
            leaf_r.id = leaf_r_id.clone();

            leaf_p.condition.condition = Condition {
                span: span.clone(),
                kind: ConditionKind::Formerly {
                    within: WithinSpec::Concrete(DwInterval {
                        amount: 60,
                        unit: DwTimeUnit::Seconds,
                    }),
                    body: Box::new(Condition {
                        span: span.clone(),
                        kind: ConditionKind::Comparison {
                            op: DwCmpOp::Gt,
                            left: DwTerm::ScopeField(vec![
                                "principal".to_string(),
                                "payload".to_string(),
                            ]),
                            right: DwTerm::Integer(0),
                        },
                    }),
                },
            };
            leaf_r.condition.condition = Condition {
                span: span.clone(),
                kind: ConditionKind::Formerly {
                    within: WithinSpec::Concrete(DwInterval {
                        amount: 60,
                        unit: DwTimeUnit::Seconds,
                    }),
                    body: Box::new(Condition {
                        span: span.clone(),
                        kind: ConditionKind::Comparison {
                            op: DwCmpOp::Gt,
                            left: DwTerm::ScopeField(vec![
                                "resource".to_string(),
                                "payload".to_string(),
                            ]),
                            right: DwTerm::Integer(0),
                        },
                    }),
                },
            };

            let mut engine = DogwoodTemporalEngine::new(false);
            engine
                .prepare(&[leaf_p, leaf_r], lowered.cedar_schema(), &[])
                .expect("prepare principal.payload / resource.payload leaves");

            // Event 1: `principal.payload = Array^32768(Int(1))` and `resource.payload = Object^32768(Int(1))`.
            // Keep `ev1` alive across BOTH `try_observe` and `evaluate` on the 2 MiB thread stack!
            let mut payload_arr = Value::Int(1);
            for _ in 0..32_768usize {
                payload_arr = Value::Array(vec![payload_arr]);
            }
            let mut payload_obj = Value::Int(1);
            for _ in 0..32_768usize {
                let mut m = BTreeMap::new();
                m.insert("n".to_string(), payload_obj);
                payload_obj = Value::Object(m);
            }
            let ev1 = Event::builder("App::Action::Read", "request")
                .timestamp(10)
                .principal("App::User::\"alice\"")
                .resource("App::User::\"doc\"")
                .entity("App::User::\"alice\"", [("payload", payload_arr)])
                .entity("App::User::\"doc\"", [("payload", payload_obj)])
                .request_context("input", "user", Value::String("alice".into()))
                .field("input", "user", Value::String("alice".into()))
                .build();

            engine
                .try_observe(&ev1)
                .expect("try_observe Array^32768 & Object^32768 scope attrs on 2 MiB stack");
            let b1 = engine
                .evaluate()
                .expect("evaluate with deep scope attrs on 2 MiB stack");
            assert_eq!(b1.get(&leaf_p_id), Some(&false));
            assert_eq!(b1.get(&leaf_r_id), Some(&false));

            // Event 2 while keeping `ev1` live: scalar `payload = 42` proves accurate positive evaluation.
            let ev2 = Event::builder("App::Action::Read", "request")
                .timestamp(20)
                .principal("App::User::\"alice\"")
                .resource("App::User::\"doc\"")
                .entity("App::User::\"alice\"", [("payload", Value::Int(42))])
                .entity("App::User::\"doc\"", [("payload", Value::Int(99))])
                .request_context("input", "user", Value::String("alice".into()))
                .field("input", "user", Value::String("alice".into()))
                .build();
            engine.try_observe(&ev2).expect("try_observe scalar payload");
            let b2 = engine.evaluate().expect("evaluate scalar payload");
            assert_eq!(b2.get(&leaf_p_id), Some(&true));
            assert_eq!(b2.get(&leaf_r_id), Some(&true));

            dispose_upstream_events_safely(vec![ev1, ev2]);
        })
        .expect("spawn 2 MiB thread");
    handle
        .join()
        .expect("dogwood_upstream_scope_attr_deep_value_32768_on_2mib_stack finished cleanly");
}

#[cfg(feature = "dogwood-upstream")]
#[test]
fn dogwood_upstream_logged_deep_object_avoids_logged_leaves_on_2mib_stack() {
    use crv_dogwood::DogwoodTemporalEngine;
    use dogwood_language::temporal_ast::{
        CmpOp as DwCmpOp, Condition, ConditionKind, Interval as DwInterval, NamedArg,
        Predicate as DwPred, Term as DwTerm, TimeUnit as DwTimeUnit, WithinSpec,
    };
    use dogwood_language::{
        Event, EventPinRoot, ParsedPolicySet, PartitionKey, PolicySchema, ServiceSchema,
        TemporalEngine, Value,
    };
    use std::collections::BTreeMap;

    fn dispose_upstream_events_safely(events: Vec<Event>) {
        std::thread::Builder::new()
            .name("dispose-upstream-logged-events".to_string())
            .stack_size(32 * 1024 * 1024)
            .spawn(move || drop(events))
            .expect("spawn disposal thread")
            .join()
            .expect("disposal thread finished");
    }

    let handle = std::thread::Builder::new()
        .name("dogwood-upstream-logged-32768".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let action_schema = PolicySchema::from_cedarschema_str(
                r#"
namespace App {
  entity User = {
    payload: Long,
  };
  action Read appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { user: String } }
  };
}
"#,
            )
            .expect("action schema");
            let service = ServiceSchema::defaults();
            let policy_src = r#"
permit(
  principal is App::User,
  action == App::Action::"Read",
  resource
) when {
  temporal {
    formerly within 60s
      App::Action::"Read"::request{ input.user: context.input.user }
  }
};
"#;
            let parsed = ParsedPolicySet::parse_with(policy_src, &service, &Default::default())
                .expect("parse policy");
            let lowered = parsed.lower(&action_schema).expect("lower policy");
            let base_leaf = lowered
                .temporal_fields()
                .next()
                .expect("at least one temporal leaf")
                .clone();
            let span = base_leaf.condition.span.clone();

            let mut leaf_scope = base_leaf.clone();
            let leaf_scope_id = "__temporal_scope_only".to_string();
            leaf_scope.id = leaf_scope_id.clone();
            leaf_scope.condition.condition = Condition {
                span: span.clone(),
                kind: ConditionKind::Formerly {
                    within: WithinSpec::Concrete(DwInterval {
                        amount: 60,
                        unit: DwTimeUnit::Seconds,
                    }),
                    body: Box::new(Condition {
                        span: span.clone(),
                        kind: ConditionKind::Comparison {
                            op: DwCmpOp::Gt,
                            left: DwTerm::ScopeField(vec![
                                "principal".to_string(),
                                "payload".to_string(),
                            ]),
                            right: DwTerm::Integer(0),
                        },
                    }),
                },
            };

            let mut leaf_meta = base_leaf.clone();
            let leaf_meta_id = "__temporal_meta_score".to_string();
            leaf_meta.id = leaf_meta_id.clone();
            leaf_meta.condition.condition = Condition {
                span: span.clone(),
                kind: ConditionKind::Formerly {
                    within: WithinSpec::Concrete(DwInterval {
                        amount: 60,
                        unit: DwTimeUnit::Seconds,
                    }),
                    body: Box::new(Condition {
                        span: span.clone(),
                        kind: ConditionKind::Predicate(DwPred {
                            span: span.clone(),
                            namespace: vec!["App".to_string(), "Action".to_string()],
                            action: "Read".to_string(),
                            kind: "request".to_string(),
                            args: vec![NamedArg {
                                name: "meta.score".to_string(),
                                value: DwTerm::Integer(42),
                            }],
                        }),
                    }),
                },
            };

            let build_deep_obj = || {
                let mut obj = Value::Int(1);
                for _ in 0..32_768usize {
                    let mut m = BTreeMap::new();
                    m.insert("n".to_string(), obj);
                    obj = Value::Object(m);
                }
                obj
            };

            // Both an unreferenced top-level deep object `huge` and an unreferenced grouped deep
            // object `huge_grp.nested` sit in `event.logged`, alongside `meta.score` & `sessionId`.
            let ev_miss = Event::builder("App::Action::Read", "request")
                .timestamp(10)
                .principal("App::User::\"alice\"")
                .resource("App::User::\"doc\"")
                .entity("App::User::\"alice\"", [("payload", Value::Int(-5))])
                .request_context("input", "user", Value::String("alice".into()))
                .logged_field("huge", build_deep_obj())
                .logged_field("sessionId", Value::String("s1".into()))
                .field("huge_grp", "nested", build_deep_obj())
                .field("meta", "score", Value::Int(7))
                .build();

            let ev_hit = Event::builder("App::Action::Read", "request")
                .timestamp(20)
                .principal("App::User::\"alice\"")
                .resource("App::User::\"doc\"")
                .entity("App::User::\"alice\"", [("payload", Value::Int(99))])
                .request_context("input", "user", Value::String("alice".into()))
                .logged_field("huge", build_deep_obj())
                .logged_field("sessionId", Value::String("s1".into()))
                .field("huge_grp", "nested", build_deep_obj())
                .field("meta", "score", Value::Int(42))
                .build();

            // 1. Scope-only policy (no predicates, no partition keys -> zero `event.logged` reads)
            let mut scope_engine = DogwoodTemporalEngine::new(false);
            scope_engine
                .prepare(&[leaf_scope.clone()], lowered.cedar_schema(), &[])
                .expect("prepare scope-only leaf");
            scope_engine
                .try_observe(&ev_miss)
                .expect("scope-only try_observe ignores deep unreferenced logged object");
            let r_scope_1 = scope_engine.evaluate().expect("scope evaluate 1");
            assert_eq!(r_scope_1.get(&leaf_scope_id), Some(&false));
            scope_engine
                .try_observe(&ev_hit)
                .expect("scope-only try_observe 2");
            let r_scope_2 = scope_engine.evaluate().expect("scope evaluate 2");
            assert_eq!(r_scope_2.get(&leaf_scope_id), Some(&true));

            // 2. Partitioned engine extracting ONLY shallow `meta.score` and `sessionId` via `field_path`
            let mut mixed_engine = DogwoodTemporalEngine::new(true);
            mixed_engine.set_partition_keys(&[PartitionKey {
                field_path: vec!["sessionId".to_string()],
                root: EventPinRoot::Context,
                context_path: vec!["sessionId".to_string()],
            }]);
            mixed_engine
                .prepare(&[leaf_scope, leaf_meta], lowered.cedar_schema(), &[])
                .expect("prepare mixed scope + meta.score leaves");
            mixed_engine
                .try_observe(&ev_miss)
                .expect("mixed try_observe extracts meta.score & sessionId without logged_leaves");
            let r_mix_1 = mixed_engine.evaluate().expect("mixed evaluate 1");
            assert_eq!(r_mix_1.get(&leaf_scope_id), Some(&false));
            assert_eq!(r_mix_1.get(&leaf_meta_id), Some(&false));

            mixed_engine
                .try_observe(&ev_hit)
                .expect("mixed try_observe 2");
            let r_mix_2 = mixed_engine.evaluate().expect("mixed evaluate 2");
            assert_eq!(r_mix_2.get(&leaf_scope_id), Some(&true));
            assert_eq!(r_mix_2.get(&leaf_meta_id), Some(&true));

            dispose_upstream_events_safely(vec![ev_miss, ev_hit]);
        })
        .expect("spawn 2 MiB thread");
    handle
        .join()
        .expect("dogwood_upstream_logged_deep_object_avoids_logged_leaves_on_2mib_stack finished cleanly");
}

#[cfg(feature = "dogwood-upstream")]
#[test]
fn dogwood_upstream_partition_key_dotted_segment_no_collision() {
    use crv_dogwood::{DogwoodTemporalEngine, DogwoodValue};
    use dogwood_language::temporal_ast::{
        Condition, ConditionKind, Interval as DwInterval, NamedArg, Predicate as DwPred,
        Term as DwTerm, TimeUnit as DwTimeUnit, WithinSpec,
    };
    use dogwood_language::{
        Event, EventPinRoot, ParsedPolicySet, PartitionKey, PolicySchema, ServiceSchema,
        TemporalEngine, Value,
    };

    let action_schema = PolicySchema::from_cedarschema_str(
        r#"
namespace App {
  entity User;
  action Read appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { user: String } }
  };
}
"#,
    )
    .expect("action schema");
    let service = ServiceSchema::defaults();
    let policy_src = r#"
permit(
  principal is App::User,
  action == App::Action::"Read",
  resource
) when {
  temporal {
    formerly within 60s
      App::Action::"Read"::request{ input.user: context.input.user }
  }
};
"#;
    let parsed =
        ParsedPolicySet::parse_with(policy_src, &service, &Default::default()).expect("parse");
    let lowered = parsed.lower(&action_schema).expect("lower");
    let mut leaf = lowered
        .temporal_fields()
        .next()
        .expect("temporal leaf")
        .clone();
    let leaf_id = leaf.id.clone();
    let span = leaf.condition.span.clone();
    leaf.condition.condition = Condition {
        span: span.clone(),
        kind: ConditionKind::Formerly {
            within: WithinSpec::Concrete(DwInterval {
                amount: 60,
                unit: DwTimeUnit::Seconds,
            }),
            body: Box::new(Condition {
                span: span.clone(),
                kind: ConditionKind::Predicate(DwPred {
                    span: span.clone(),
                    namespace: vec!["App".to_string(), "Action".to_string()],
                    action: "Read".to_string(),
                    kind: "request".to_string(),
                    args: vec![
                        NamedArg {
                            name: r"a\.b".to_string(),
                            value: DwTerm::Integer(1),
                        },
                        NamedArg {
                            name: "a.b".to_string(),
                            value: DwTerm::Integer(2),
                        },
                    ],
                }),
            }),
        },
    };

    let mut engine = DogwoodTemporalEngine::new(true);
    engine.set_partition_keys(&[
        PartitionKey {
            field_path: vec!["a.b".to_string()],
            root: EventPinRoot::Context,
            context_path: vec!["a.b".to_string()],
        },
        PartitionKey {
            field_path: vec!["a".to_string(), "b".to_string()],
            root: EventPinRoot::Context,
            context_path: vec!["a".to_string(), "b".to_string()],
        },
    ]);
    engine
        .prepare(&[leaf], lowered.cedar_schema(), &[])
        .expect("prepare dotted partition key leaf");

    // Partition tuple [Int(1), Int(2)] at ts=20
    let ev1 = Event::builder("App::Action::Read", "request")
        .timestamp(20)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .logged_field("a.b", Value::Int(1))
        .field("a", "b", Value::Int(2))
        .build();
    engine.try_observe(&ev1).expect("observe [1, 2]");
    assert_eq!(engine.evaluate().unwrap().get(&leaf_id), Some(&true));
    let tr1 = engine.adapter().active_trace().unwrap();
    assert_eq!(tr1.len(), 1);
    assert_eq!(
        tr1[0].fields,
        vec![
            ("a.b".to_string(), DogwoodValue::Int(2)),
            (r"a\.b".to_string(), DogwoodValue::Int(1)),
        ]
    );

    // Swapped tuple [Int(2), Int(1)] at earlier ts=10 must stay isolated without overwriting fields
    let ev2 = Event::builder("App::Action::Read", "request")
        .timestamp(10)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .logged_field("a.b", Value::Int(2))
        .field("a", "b", Value::Int(1))
        .build();
    engine.try_observe(&ev2).expect("observe [2, 1]");
    assert_eq!(engine.evaluate().unwrap().get(&leaf_id), Some(&false));
    let tr2 = engine.adapter().active_trace().unwrap();
    assert_eq!(tr2.len(), 1);
    assert_eq!(
        tr2[0].fields,
        vec![
            ("a.b".to_string(), DogwoodValue::Int(1)),
            (r"a\.b".to_string(), DogwoodValue::Int(2)),
        ]
    );

    // Back to [Int(1), Int(2)] at ts=25 -> history length grows to 2
    let ev3 = Event::builder("App::Action::Read", "request")
        .timestamp(25)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .logged_field("a.b", Value::Int(1))
        .field("a", "b", Value::Int(2))
        .build();
    engine.try_observe(&ev3).expect("observe [1, 2] again");
    assert_eq!(engine.evaluate().unwrap().get(&leaf_id), Some(&true));
    assert_eq!(engine.adapter().active_trace().unwrap().len(), 2);
}

#[cfg(feature = "dogwood-upstream")]
#[test]
fn dogwood_upstream_rejects_zero_segment_paths_and_supports_single_empty_segment() {
    use crv_dogwood::{DogwoodTemporalEngine, DogwoodValue};
    use dogwood_language::temporal_ast::{
        CmpOp as DwCmpOp, Condition, ConditionKind, Interval as DwInterval, NamedArg,
        Predicate as DwPred, Term as DwTerm, TimeUnit as DwTimeUnit, WithinSpec,
    };
    use dogwood_language::{
        Event, EventPinRoot, ParsedPolicySet, PartitionKey, PolicySchema, ServiceSchema,
        TemporalEngine, Value,
    };

    let action_schema = PolicySchema::from_cedarschema_str(
        r#"
namespace App {
  entity User;
  action Read appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { user: String } }
  };
}
"#,
    )
    .expect("action schema");
    let service = ServiceSchema::defaults();
    let policy_src = r#"
permit(
  principal is App::User,
  action == App::Action::"Read",
  resource
) when {
  temporal {
    formerly within 60s
      App::Action::"Read"::request{ input.user: context.input.user }
  }
};
"#;
    let parsed =
        ParsedPolicySet::parse_with(policy_src, &service, &Default::default()).expect("parse");
    let lowered = parsed.lower(&action_schema).expect("lower");
    let base_leaf = lowered
        .temporal_fields()
        .next()
        .expect("temporal leaf")
        .clone();
    let span = base_leaf.condition.span.clone();

    // 1. Both ContextField([]) and ScopeField([]) are rejected at prepare/convert_ast.
    let mut bad_ctx_leaf = base_leaf.clone();
    bad_ctx_leaf.condition.condition = Condition {
        span: span.clone(),
        kind: ConditionKind::Comparison {
            op: DwCmpOp::Eq,
            left: DwTerm::ContextField(vec![]),
            right: DwTerm::Integer(1),
        },
    };
    let mut bad_engine = DogwoodTemporalEngine::new(false);
    assert!(
        bad_engine
            .prepare(&[bad_ctx_leaf], lowered.cedar_schema(), &[])
            .is_err(),
        "zero-segment DwTerm::ContextField([]) must be rejected"
    );

    let mut bad_scope_leaf = base_leaf.clone();
    bad_scope_leaf.condition.condition = Condition {
        span: span.clone(),
        kind: ConditionKind::Comparison {
            op: DwCmpOp::Eq,
            left: DwTerm::ScopeField(vec![]),
            right: DwTerm::Integer(1),
        },
    };
    assert!(
        bad_engine
            .prepare(&[bad_scope_leaf], lowered.cedar_schema(), &[])
            .is_err(),
        "zero-segment DwTerm::ScopeField([]) must be rejected"
    );

    // 2. PartitionKey with zero-segment field_path([]) is rejected via try_set_partition_keys and fails closed via trait set_partition_keys.
    let zero_seg_key = PartitionKey {
        field_path: vec![],
        root: EventPinRoot::Context,
        context_path: vec![],
    };
    let mut pk_engine = DogwoodTemporalEngine::new(true);
    assert!(pk_engine.try_set_partition_keys(&[zero_seg_key.clone()]).is_err());

    let ev_single_empty = Event::builder("App::Action::Read", "request")
        .timestamp(20)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .logged_field("", Value::Int(31))
        .build();
    assert_eq!(ev_single_empty.field_path(&["".to_string()]), Some(&Value::Int(31)));
    assert_eq!(ev_single_empty.field_path(&[]), None);

    pk_engine.set_partition_keys(&[zero_seg_key]);
    assert!(
        pk_engine
            .prepare(&[base_leaf.clone()], lowered.cedar_schema(), &[])
            .is_err(),
        "trait set_partition_keys([]) must fail closed on prepare"
    );
    assert!(pk_engine.try_observe(&ev_single_empty).is_err());
    assert!(pk_engine.evaluate().is_err());

    // 3. Single-segment empty field `[""]` succeeds cleanly in upstream engine and adapter.
    let mut single_empty_leaf = base_leaf;
    let leaf_id = single_empty_leaf.id.clone();
    single_empty_leaf.condition.condition = Condition {
        span: span.clone(),
        kind: ConditionKind::Formerly {
            within: WithinSpec::Concrete(DwInterval {
                amount: 60,
                unit: DwTimeUnit::Seconds,
            }),
            body: Box::new(Condition {
                span: span.clone(),
                kind: ConditionKind::Predicate(DwPred {
                    span: span.clone(),
                    namespace: vec!["App".to_string(), "Action".to_string()],
                    action: "Read".to_string(),
                    kind: "request".to_string(),
                    args: vec![NamedArg {
                        name: String::new(),
                        value: DwTerm::Integer(31),
                    }],
                }),
            }),
        },
    };
    let single_empty_key = PartitionKey {
        field_path: vec!["".to_string()],
        root: EventPinRoot::Context,
        context_path: vec!["".to_string()],
    };
    let mut ok_engine = DogwoodTemporalEngine::new(true);
    ok_engine
        .try_set_partition_keys(&[single_empty_key])
        .expect("single empty segment `[\"\"]` must be accepted");
    ok_engine
        .prepare(&[single_empty_leaf], lowered.cedar_schema(), &[])
        .expect("prepare single empty segment leaf");
    ok_engine
        .try_observe(&ev_single_empty)
        .expect("observe field_path([\"\"]) == Int(31)");
    assert_eq!(ok_engine.evaluate().unwrap().get(&leaf_id), Some(&true));
    assert_eq!(
        ok_engine.adapter().active_trace().unwrap()[0].fields,
        vec![(String::new(), DogwoodValue::Int(31))]
    );

    let ev_other = Event::builder("App::Action::Read", "request")
        .timestamp(10)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .logged_field("", Value::Int(99))
        .build();
    ok_engine
        .try_observe(&ev_other)
        .expect("observe distinct [Int(99)] partition on `[\"\"]`");
    assert_eq!(ok_engine.evaluate().unwrap().get(&leaf_id), Some(&false));

    // Also confirm Minor 2 UTF-8 scalar framing ("é" -> "S1:é") on converted upstream Value::String.
    let ev_utf8 = Event::builder("App::Action::Read", "request")
        .timestamp(30)
        .principal("App::User::\"alice\"")
        .resource("App::User::\"doc\"")
        .logged_field("", Value::String("é".to_string()))
        .build();
    ok_engine
        .try_observe(&ev_utf8)
        .expect("observe field_path([\"\"]) == String(\"é\")");
    let fields_utf8 = &ok_engine.adapter().active_trace().unwrap()[0].fields;
    assert_eq!(fields_utf8[0].1.canonicalize(), "S1:é");
}

#[cfg(feature = "dogwood-upstream")]
#[test]
fn dogwood_upstream_round17_major1_rejects_rekey_after_observe_without_clobbering_adapter() {
    use crv_dogwood::DogwoodTemporalEngine;
    use dogwood_language::{
        Event, EventPinRoot, ParsedPolicySet, PartitionKey, PolicySchema, ServiceSchema,
        TemporalEngine, Value,
    };

    let action_schema = PolicySchema::from_cedarschema_str(
        r#"
namespace App {
  entity User;
  action Act appliesTo {
    principal: [User],
    resource: [User],
    context: { a: Long, b: Long, flag: Long }
  };
}
"#,
    )
    .expect("action schema");
    let service = ServiceSchema::defaults();
    let policy_src = r#"
permit(
  principal is App::User,
  action == App::Action::"Act",
  resource
) when {
  temporal {
    formerly within 10s
      App::Action::"Act"::request{ flag: 1 }
  }
};
"#;
    let parsed =
        ParsedPolicySet::parse_with(policy_src, &service, &Default::default()).expect("parse");
    let lowered = parsed.lower(&action_schema).expect("lower");
    let leaves: Vec<_> = lowered.temporal_fields().cloned().collect();
    assert_eq!(leaves.len(), 1);
    let leaf_id = leaves[0].id.clone();

    let key_a = PartitionKey {
        field_path: vec!["a".to_string()],
        root: EventPinRoot::Context,
        context_path: vec!["a".to_string()],
    };
    let key_b = PartitionKey {
        field_path: vec!["b".to_string()],
        root: EventPinRoot::Context,
        context_path: vec!["b".to_string()],
    };

    let mk_ev = |ts: i64, a: i64, b: i64, flag: i64| {
        Event::builder("App::Action::Act", "request")
            .timestamp(ts)
            .principal("App::User::\"alice\"")
            .resource("App::User::\"doc\"")
            .logged_field("a", Value::Int(a))
            .logged_field("b", Value::Int(b))
            .logged_field("flag", Value::Int(flag))
            .build()
    };

    // 1. Engine configured with ["a"] observes t=0: (a=7, b=9, flag=1).
    let mut engine = DogwoodTemporalEngine::new(true);
    engine
        .try_set_partition_keys(std::slice::from_ref(&key_a))
        .expect("set initial key [a]");
    engine
        .prepare(&leaves, lowered.cedar_schema(), &[])
        .expect("prepare");
    engine
        .try_observe(&mk_ev(0, 7, 9, 1))
        .expect("observe t=0");
    assert_eq!(engine.evaluate().unwrap().get(&leaf_id), Some(&true));

    // try_set_partition_keys([b]) after observation returns Err and preserves adapter ["a"] state.
    assert!(engine.try_set_partition_keys(std::slice::from_ref(&key_b)).is_err());
    assert_eq!(engine.adapter().partition_keys(), &[vec!["a".to_string()]]);
    assert_eq!(engine.adapter().active_trace_len(), 1);
    assert_eq!(engine.evaluate().unwrap().get(&leaf_id), Some(&true));

    // Trait set_partition_keys([b]) latches partition_key_error (fail-closed) WITHOUT clobbering adapter.
    engine.set_partition_keys(std::slice::from_ref(&key_b));
    assert_eq!(engine.adapter().partition_keys(), &[vec!["a".to_string()]]);
    assert_eq!(engine.adapter().active_trace_len(), 1);
    assert!(engine.prepare(&leaves, lowered.cedar_schema(), &[]).is_err());
    assert!(engine.try_observe(&mk_ev(1, 8, 7, 0)).is_err());
    assert!(engine.evaluate().is_err());
    assert_eq!(engine.adapter().active_trace_len(), 1);

    // Idempotent same-key reset restores normal operation.
    engine
        .try_set_partition_keys(std::slice::from_ref(&key_a))
        .expect("idempotent same key [a]");
    assert_eq!(engine.evaluate().unwrap().get(&leaf_id), Some(&true));

    // 2. Fresh engine configured with ["b"] replaying t=0 (7,9,1), t=1 (8,7,0):
    //    Once_[0,10](flag=1) evaluates to false and partition b=7 has length 1.
    let mut engine_b = DogwoodTemporalEngine::new(true);
    engine_b
        .try_set_partition_keys(&[key_b])
        .expect("set initial key [b]");
    engine_b
        .prepare(&leaves, lowered.cedar_schema(), &[])
        .expect("prepare b");
    engine_b
        .try_observe(&mk_ev(0, 7, 9, 1))
        .expect("observe t=0");
    engine_b
        .try_observe(&mk_ev(1, 8, 7, 0))
        .expect("observe t=1");
    assert_eq!(engine_b.adapter().active_trace_len(), 1);
    assert_eq!(engine_b.evaluate().unwrap().get(&leaf_id), Some(&false));

    // Wave 20 Major 1: failed prepare (duplicate leaf ID) must preserve needed_logged_paths & adapter state.
    let alt_policy_src = r#"
permit(
  principal is App::User,
  action == App::Action::"Act",
  resource
) when {
  temporal {
    formerly within 10s
      App::Action::"Act"::request{ a: 8 }
  }
};
"#;
    let alt_parsed =
        ParsedPolicySet::parse_with(alt_policy_src, &service, &Default::default()).expect("alt parse");
    let alt_lowered = alt_parsed.lower(&action_schema).expect("alt lower");
    let alt_leaf = alt_lowered.temporal_fields().next().expect("alt leaf").clone();
    assert!(
        engine_b
            .prepare(&[alt_leaf.clone(), alt_leaf], lowered.cedar_schema(), &[])
            .is_err()
    );
    // If needed_logged_paths had been overwritten with {a} before adapter.prepare rejected duplicates,
    // `flag` would no longer be extracted and Once_[0,10](flag=1) at t=2 would stay false.
    engine_b
        .try_observe(&mk_ev(2, 8, 7, 1))
        .expect("observe t=2");
    assert_eq!(engine_b.evaluate().unwrap().get(&leaf_id), Some(&true));
}
