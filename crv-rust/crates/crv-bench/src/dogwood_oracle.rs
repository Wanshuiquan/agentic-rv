use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DogwoodDiffCase {
    pub id: String,
    pub description: String,
    pub partition_enabled: bool,
    pub steps_checked: usize,
    pub matched: usize,
    pub mismatches: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DogwoodUpstreamReport {
    pub enabled: bool,
    pub cases: Vec<DogwoodDiffCase>,
    pub total_checks: usize,
    pub total_matched: usize,
    pub total_mismatches: usize,
}

#[cfg(not(feature = "dogwood-upstream"))]
pub fn run_upstream_dogwood_differential() -> Result<DogwoodUpstreamReport, String> {
    Ok(DogwoodUpstreamReport {
        enabled: false,
        cases: Vec::new(),
        total_checks: 0,
        total_matched: 0,
        total_mismatches: 0,
    })
}

#[cfg(feature = "dogwood-upstream")]
pub(crate) mod fixtures {
    use dogwood_language::{
        Authorizer, Decision, Event, LoweredPolicySet, PolicySchema, ServiceSchema, TemporalEngine,
        UNPINNED_EVENT_SCHEMA, Value,
    };

    pub(crate) struct P1Fixture {
        pub lowered: LoweredPolicySet,
        pub partition_enabled: bool,
        pub events: Vec<Event>,
        pub expected: Vec<Decision>,
    }

    pub(crate) fn lower_policy(
        policy_src: &str,
        action_schema_src: &str,
        pinned: bool,
    ) -> Result<LoweredPolicySet, String> {
        let action_schema = PolicySchema::from_cedarschema_str(action_schema_src)
            .map_err(|e| format!("action schema: {e:?}"))?;
        let service = if pinned {
            ServiceSchema::defaults()
        } else {
            ServiceSchema::builder()
                .event_schema_str(UNPINNED_EVENT_SCHEMA)
                .build()
                .map_err(|e| format!("unpinned service schema: {e:?}"))?
        };
        LoweredPolicySet::from_str(policy_src, &service, &action_schema)
            .map_err(|e| format!("lower policy: {e:?}"))
    }

    pub(crate) fn build_authorizer<E: TemporalEngine + 'static>(
        lowered: LoweredPolicySet,
        partitioned: bool,
        engine: E,
    ) -> Result<Authorizer, String> {
        let mut builder = Authorizer::builder(lowered);
        if partitioned {
            builder = builder.partition_temporal();
        }
        builder
            .temporal_engine(engine)
            .build()
            .map_err(|e| format!("authorizer build: {e:?}"))
    }

    pub(crate) fn p1_1_fixture(bob_ts: i64) -> Result<P1Fixture, String> {
        let action_schema = r#"
namespace App {
  entity User;
  action Auth appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { caller: String } }
  };
  action Tool appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { caller: String } }
  };
}
"#;
        let policy_src = r#"
permit(
  principal is App::User,
  action == App::Action::"Tool",
  resource
) when {
  temporal {
    formerly within 60s App::Action::"Auth"::request{ input.caller: context.input.caller }
  } &&
  temporal {
    previous within 30s App::Action::"Auth"::request{ input.caller: context.input.caller }
  }
};
"#;
        let lowered = lower_policy(policy_src, action_schema, true)?;
        let mk = |action: &str, ts: i64, user: &str| {
            Event::builder(action, "request")
                .timestamp(ts)
                .principal(&format!("App::User::\"{user}\""))
                .resource("App::User::\"doc\"")
                .request_context("input", "caller", Value::String("alice".into()))
                .field("input", "caller", Value::String("alice".into()))
                .build()
        };
        Ok(P1Fixture {
            lowered,
            partition_enabled: true,
            events: vec![
                mk("App::Action::Auth", 10, "alice"),
                mk("App::Action::Tool", 35, "alice"),
                mk("App::Action::Tool", bob_ts, "bob"),
            ],
            expected: vec![Decision::Deny, Decision::Allow, Decision::Deny],
        })
    }

    pub(crate) fn p1_2_fixture() -> Result<P1Fixture, String> {
        let action_schema = r#"
namespace Fin {
  entity User;
  action SmallFee appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { amount: Long } }
  };
  action Charge appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { amount: Long } }
  };
}
"#;
        let policy_src = r#"
permit(
  principal is Fin::User,
  action == Fin::Action::"Charge",
  resource
) when {
  temporal {
    ((count for (a: Long).
      where formerly within 100s Fin::Action::"SmallFee"::request{ input.amount: a }) == 1) &&
    ((count for (a: Long), (t: Timepoint).
      where formerly within 100s (Fin::Action::"SmallFee"::request{ input.amount: a } && tp(t))) == 2) &&
    ((sum a for (a: Long), (t: Timepoint).
      where formerly within 100s (Fin::Action::"Charge"::request{ input.amount: a } && tp(t))) <= 9223372036854775757)
  }
};
"#;
        let lowered = lower_policy(policy_src, action_schema, false)?;
        let mk = |action: &str, ts: i64, amt: i64| {
            Event::builder(action, "request")
                .timestamp(ts)
                .principal("Fin::User::\"u1\"")
                .resource("Fin::User::\"acct\"")
                .request_context("input", "amount", Value::Int(amt))
                .field("input", "amount", Value::Int(amt))
                .build()
        };
        Ok(P1Fixture {
            lowered,
            partition_enabled: false,
            events: vec![
                mk("Fin::Action::SmallFee", 10, 5),
                mk("Fin::Action::SmallFee", 10, 5),
                mk("Fin::Action::Charge", 12, i64::MAX),
                mk("Fin::Action::Charge", 13, 100),
                mk("Fin::Action::Charge", 14, -150),
            ],
            expected: vec![
                Decision::Deny,
                Decision::Deny,
                Decision::Deny,
                Decision::Deny,
                Decision::Allow,
            ],
        })
    }

    pub(crate) fn p1_3_fixture() -> Result<P1Fixture, String> {
        let action_schema = r#"
namespace Retail {
  entity User;
  action UserConfirm appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { orderId: String, fee: decimal } }
  };
  action GetOrder appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { orderId: String } }
  };
  action RefundOrder appliesTo {
    principal: [User],
    resource: [User],
    context: { input: { orderId: String } }
  };
}
"#;
        let policy_src = r#"
permit(
  principal is Retail::User,
  action == Retail::Action::"RefundOrder",
  resource
) when {
  temporal {
    formerly within 300s
      Retail::Action::"UserConfirm"::request{ input.orderId: context.input.orderId, input.fee: decimal("2.50") }
  } &&
  temporal {
    formerly within 300s
      Retail::Action::"GetOrder"::response{ input.orderId: context.input.orderId }
  }
};
"#;
        let lowered = lower_policy(policy_src, action_schema, false)?;
        let ev0 = Event::builder("Retail::Action::UserConfirm", "request")
            .timestamp(100)
            .principal("Retail::User::\"cust1\"")
            .resource("Retail::User::\"ord42\"")
            .request_context("input", "orderId", Value::String("ord-42".into()))
            .request_context("input", "fee", Value::Decimal("02.5".into()))
            .field("input", "orderId", Value::String("ord-42".into()))
            .field("input", "fee", Value::Decimal("02.5".into()))
            .build();
        let ev1 = Event::builder("Retail::Action::GetOrder", "response")
            .timestamp(120)
            .principal("Retail::User::\"cust1\"")
            .resource("Retail::User::\"ord42\"")
            .field("input", "orderId", Value::String("ord-42".into()))
            .build();
        let mk_refund = |ts: i64, res: &str, oid: &str| {
            Event::builder("Retail::Action::RefundOrder", "request")
                .timestamp(ts)
                .principal("Retail::User::\"cust1\"")
                .resource(&format!("Retail::User::\"{res}\""))
                .request_context("input", "orderId", Value::String(oid.into()))
                .field("input", "orderId", Value::String(oid.into()))
                .build()
        };
        Ok(P1Fixture {
            lowered,
            partition_enabled: false,
            events: vec![
                ev0,
                ev1,
                mk_refund(150, "ord42", "ord-42"),
                mk_refund(160, "ord99", "ord-99"),
            ],
            expected: vec![Decision::Deny, Decision::Deny, Decision::Allow, Decision::Deny],
        })
    }
}

#[cfg(feature = "dogwood-upstream")]
pub fn run_upstream_dogwood_differential() -> Result<DogwoodUpstreamReport, String> {
    use crv_dogwood::DogwoodTemporalEngine;
    use dogwood_language::{Authorizer, Decision, Event, InMemoryTemporalEngine, Rejection};
    use fixtures::{build_authorizer, lower_policy, p1_1_fixture, p1_2_fixture, p1_3_fixture};

    let submit_dec = |auth: &mut Authorizer, ev: &Event, ctx: &str| -> Result<Decision, String> {
        Ok(auth
            .submit(ev)
            .map_err(|e| format!("{ctx}: {e:?}"))?
            .map(|r| r.decision())
            .unwrap_or(Decision::Deny))
    };

    let mut cases = Vec::new();

    for (id, description, fix) in [
        (
            "P1.1-upstream",
            "Pinned multi-principal Auth -> Tool ordering with cross-tenant Bob isolation",
            p1_1_fixture(20)?,
        ),
        (
            "P1.2-upstream",
            "Unpinned i128 sum clamp and (amount) vs (amount, tp) dedup counts",
            p1_2_fixture()?,
        ),
        (
            "P1.3-upstream",
            "tau-bench retail confirmation, GetOrder response, and 02.5 == 2.50 decimal canonicalization",
            p1_3_fixture()?,
        ),
    ] {
        let mut ref_auth = build_authorizer(
            fix.lowered.clone(),
            fix.partition_enabled,
            InMemoryTemporalEngine::new(),
        )?;
        let mut crv_auth = build_authorizer(
            fix.lowered,
            fix.partition_enabled,
            DogwoodTemporalEngine::new(fix.partition_enabled),
        )?;
        let mut matched = 0usize;
        let mut mismatches = 0usize;
        for (ev, exp) in fix.events.iter().zip(fix.expected.iter()) {
            let r_ref = submit_dec(&mut ref_auth, ev, id)?;
            let r_crv = submit_dec(&mut crv_auth, ev, id)?;
            if r_ref == r_crv && r_crv == *exp {
                matched += 1;
            } else {
                mismatches += 1;
            }
        }
        cases.push(DogwoodDiffCase {
            id: id.to_string(),
            description: description.to_string(),
            partition_enabled: fix.partition_enabled,
            steps_checked: fix.events.len(),
            matched,
            mismatches,
        });
    }

    // Case 4: P1.4 Partitioned ABA intra-partition tp & out-of-order Nonconforming pre-mutation rejection
    {
        let action_schema = r#"
namespace Part {
  entity User;
  action Auth appliesTo { principal: [User], resource: [User] };
  action Tool appliesTo { principal: [User], resource: [User] };
}
"#;
        let policy_src = r#"
permit(
  principal is Part::User,
  action == Part::Action::"Tool",
  resource
) when {
  temporal {
    previous within 10s Part::Action::"Auth"::request{}
  } &&
  temporal {
    exists (t: Long). (tp(t) && t == 1)
  }
};
"#;
        let lowered = lower_policy(policy_src, action_schema, true)?;
        let mut ref_auth = build_authorizer(lowered.clone(), true, InMemoryTemporalEngine::new())?;
        let mut crv_auth = build_authorizer(lowered, true, DogwoodTemporalEngine::new(true))?;

        let mk = |action: &str, kind: &str, ts: i64, user: &str| {
            Event::builder(action, kind)
                .timestamp(ts)
                .principal(&format!("Part::User::\"{user}\""))
                .resource("Part::User::\"doc\"")
                .build()
        };
        let e_alice_0 = mk("Part::Action::Auth", "request", 10, "alice");
        let e_bob_0 = mk("Part::Action::Auth", "request", 12, "bob");
        let e_alice_bad_hist = mk("Part::Action::Auth", "response", 5, "alice");
        let e_alice_bad_dec = mk("Part::Action::Tool", "request", 5, "alice");
        let e_alice_1 = mk("Part::Action::Tool", "request", 15, "alice");

        let mut matched = 0usize;
        let mut mismatches = 0usize;

        for ev in [&e_alice_0, &e_bob_0] {
            let r_ref = submit_dec(&mut ref_auth, ev, "P1.4 ref")?;
            let r_crv = submit_dec(&mut crv_auth, ev, "P1.4 crv")?;
            if r_ref == r_crv && r_crv == Decision::Deny {
                matched += 1;
            } else {
                mismatches += 1;
            }
        }
        // Out-of-order history event returns Err(Rejection::Nonconforming) without mutating Alice's partition.
        if matches!(crv_auth.submit(&e_alice_bad_hist), Err(Rejection::Nonconforming { .. })) {
            matched += 1;
        } else {
            mismatches += 1;
        }
        // Out-of-order decision event fails closed (Decision::Deny) without mutating Alice's partition.
        if submit_dec(&mut crv_auth, &e_alice_bad_dec, "P1.4 bad decision")? == Decision::Deny {
            matched += 1;
        } else {
            mismatches += 1;
        }
        let r_ref_final = submit_dec(&mut ref_auth, &e_alice_1, "P1.4 ref final")?;
        let r_crv_final = submit_dec(&mut crv_auth, &e_alice_1, "P1.4 crv final")?;
        if r_ref_final == r_crv_final && r_crv_final == Decision::Allow {
            matched += 1;
        } else {
            mismatches += 1;
        }

        cases.push(DogwoodDiffCase {
            id: "P1.4-upstream".to_string(),
            description: "Partitioned ABA intra-partition tp==1 and Nonconforming pre-mutation rejection".to_string(),
            partition_enabled: true,
            steps_checked: 5,
            matched,
            mismatches,
        });
    }

    let total_checks = cases.iter().map(|c| c.steps_checked).sum();
    let total_matched = cases.iter().map(|c| c.matched).sum();
    let total_mismatches = cases.iter().map(|c| c.mismatches).sum();
    Ok(DogwoodUpstreamReport {
        enabled: true,
        cases,
        total_checks,
        total_matched,
        total_mismatches,
    })
}
