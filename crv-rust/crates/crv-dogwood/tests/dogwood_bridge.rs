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
