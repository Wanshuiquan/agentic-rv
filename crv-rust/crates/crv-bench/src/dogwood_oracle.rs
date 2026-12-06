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
pub fn run_upstream_dogwood_differential() -> Result<DogwoodUpstreamReport, String> {
    use crv_dogwood::DogwoodTemporalEngine;
    use dogwood_language::{
        Authorizer, Decision, Event, InMemoryTemporalEngine, ParsedPolicySet, PolicySchema,
        Rejection, ServiceSchema, UNPINNED_EVENT_SCHEMA, Value,
    };

    let mut cases = Vec::new();

    // Case 1: P1.1 Pinned multi-principal tool-call ordering (formerly + previous, Alice vs Bob)
    {
        let action_schema = PolicySchema::from_cedarschema_str(
            r#"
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
"#,
        )
        .map_err(|e| format!("P1.1 schema: {e:?}"))?;
        let pinned_service = ServiceSchema::defaults();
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
        let parsed = ParsedPolicySet::parse_with(policy_src, &pinned_service, &Default::default())
            .map_err(|e| format!("P1.1 parse: {e:?}"))?;
        let lowered = parsed.lower(&action_schema).map_err(|e| format!("P1.1 lower: {e:?}"))?;
        let mut ref_auth = Authorizer::builder(lowered.clone())
            .partition_temporal()
            .temporal_engine(InMemoryTemporalEngine::new())
            .build()
            .map_err(|e| format!("P1.1 ref build: {e:?}"))?;
        let mut crv_auth = Authorizer::builder(lowered)
            .partition_temporal()
            .temporal_engine(DogwoodTemporalEngine::new(true))
            .build()
            .map_err(|e| format!("P1.1 crv build: {e:?}"))?;

        let events = vec![
            Event::builder("App::Action::Auth", "request")
                .timestamp(10)
                .principal("App::User::\"alice\"")
                .resource("App::User::\"doc\"")
                .request_context("input", "caller", Value::String("alice".into()))
                .field("input", "caller", Value::String("alice".into()))
                .build(),
            Event::builder("App::Action::Tool", "request")
                .timestamp(35)
                .principal("App::User::\"alice\"")
                .resource("App::User::\"doc\"")
                .request_context("input", "caller", Value::String("alice".into()))
                .field("input", "caller", Value::String("alice".into()))
                .build(),
            Event::builder("App::Action::Tool", "request")
                .timestamp(20)
                .principal("App::User::\"bob\"")
                .resource("App::User::\"doc\"")
                .request_context("input", "caller", Value::String("alice".into()))
                .field("input", "caller", Value::String("alice".into()))
                .build(),
        ];
        let expected_decisions = [Decision::Deny, Decision::Allow, Decision::Deny];
        let mut matched = 0usize;
        let mut mismatches = 0usize;
        for (ev, exp) in events.iter().zip(expected_decisions.iter()) {
            let r_ref = ref_auth
                .submit(ev)
                .map_err(|e| format!("P1.1 ref submit: {e:?}"))?
                .unwrap()
                .decision();
            let r_crv = crv_auth
                .submit(ev)
                .map_err(|e| format!("P1.1 crv submit: {e:?}"))?
                .unwrap()
                .decision();
            if r_ref == r_crv && r_crv == *exp {
                matched += 1;
            } else {
                mismatches += 1;
            }
        }
        cases.push(DogwoodDiffCase {
            id: "P1.1-upstream".to_string(),
            description: "Pinned multi-principal Auth -> Tool ordering with cross-tenant Bob isolation".to_string(),
            partition_enabled: true,
            steps_checked: events.len(),
            matched,
            mismatches,
        });
    }

    // Case 2: P1.2 Unpinned spending cap (sum i128 clamp + dedup with/without tp)
    {
        let action_schema = PolicySchema::from_cedarschema_str(
            r#"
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
"#,
        )
        .map_err(|e| format!("P1.2 schema: {e:?}"))?;
        let unpinned = ServiceSchema::builder()
            .event_schema_str(UNPINNED_EVENT_SCHEMA)
            .build()
            .map_err(|e| format!("P1.2 service: {e:?}"))?;
        let policy_src = r#"
permit(
  principal is Fin::User,
  action == Fin::Action::"Charge",
  resource
) when {
  temporal {
    ((count for (a: Long).
      where formerly within 100s Fin::Action::"SmallFee"::request{ input.amount: a }) == 1) &&
    ((count for (a: Long), (t: Long).
      where formerly within 100s (Fin::Action::"SmallFee"::request{ input.amount: a } && tp(t))) == 2) &&
    ((sum a for (a: Long), (t: Long).
      where formerly within 100s (Fin::Action::"Charge"::request{ input.amount: a } && tp(t))) <= 9223372036854775757)
  }
};
"#;
        let parsed = ParsedPolicySet::parse_with(policy_src, &unpinned, &Default::default())
            .map_err(|e| format!("P1.2 parse: {e:?}"))?;
        let lowered = parsed.lower(&action_schema).map_err(|e| format!("P1.2 lower: {e:?}"))?;
        let mut ref_auth = Authorizer::builder(lowered.clone())
            .temporal_engine(InMemoryTemporalEngine::new())
            .build()
            .map_err(|e| format!("P1.2 ref build: {e:?}"))?;
        let mut crv_auth = Authorizer::builder(lowered)
            .temporal_engine(DogwoodTemporalEngine::new(false))
            .build()
            .map_err(|e| format!("P1.2 crv build: {e:?}"))?;

        let events = vec![
            Event::builder("Fin::Action::SmallFee", "request")
                .timestamp(10)
                .principal("Fin::User::\"u1\"")
                .resource("Fin::User::\"acct\"")
                .request_context("input", "amount", Value::Int(5))
                .field("input", "amount", Value::Int(5))
                .build(),
            Event::builder("Fin::Action::SmallFee", "request")
                .timestamp(10)
                .principal("Fin::User::\"u1\"")
                .resource("Fin::User::\"acct\"")
                .request_context("input", "amount", Value::Int(5))
                .field("input", "amount", Value::Int(5))
                .build(),
            Event::builder("Fin::Action::Charge", "request")
                .timestamp(12)
                .principal("Fin::User::\"u1\"")
                .resource("Fin::User::\"acct\"")
                .request_context("input", "amount", Value::Int(i64::MAX))
                .field("input", "amount", Value::Int(i64::MAX))
                .build(),
            Event::builder("Fin::Action::Charge", "request")
                .timestamp(13)
                .principal("Fin::User::\"u1\"")
                .resource("Fin::User::\"acct\"")
                .request_context("input", "amount", Value::Int(100))
                .field("input", "amount", Value::Int(100))
                .build(),
            Event::builder("Fin::Action::Charge", "request")
                .timestamp(14)
                .principal("Fin::User::\"u1\"")
                .resource("Fin::User::\"acct\"")
                .request_context("input", "amount", Value::Int(-150))
                .field("input", "amount", Value::Int(-150))
                .build(),
        ];
        let expected = [
            Decision::Deny,
            Decision::Deny,
            Decision::Deny,
            Decision::Deny,
            Decision::Allow,
        ];
        let mut matched = 0usize;
        let mut mismatches = 0usize;
        for (ev, exp) in events.iter().zip(expected.iter()) {
            let r_ref = ref_auth
                .submit(ev)
                .map_err(|e| format!("P1.2 ref submit: {e:?}"))?
                .unwrap()
                .decision();
            let r_crv = crv_auth
                .submit(ev)
                .map_err(|e| format!("P1.2 crv submit: {e:?}"))?
                .unwrap()
                .decision();
            if r_ref == r_crv && r_crv == *exp {
                matched += 1;
            } else {
                mismatches += 1;
            }
        }
        cases.push(DogwoodDiffCase {
            id: "P1.2-upstream".to_string(),
            description: "Unpinned i128 sum clamp and (amount) vs (amount, tp) dedup counts".to_string(),
            partition_enabled: false,
            steps_checked: events.len(),
            matched,
            mismatches,
        });
    }

    // Case 3: P1.3 tau-bench retail request/response correlation + Cedar decimal canonicalization + Null stripping
    {
        let action_schema = PolicySchema::from_cedarschema_str(
            r#"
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
"#,
        )
        .map_err(|e| format!("P1.3 schema: {e:?}"))?;
        let unpinned = ServiceSchema::builder()
            .event_schema_str(UNPINNED_EVENT_SCHEMA)
            .build()
            .map_err(|e| format!("P1.3 service: {e:?}"))?;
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
        let parsed = ParsedPolicySet::parse_with(policy_src, &unpinned, &Default::default())
            .map_err(|e| format!("P1.3 parse: {e:?}"))?;
        let lowered = parsed.lower(&action_schema).map_err(|e| format!("P1.3 lower: {e:?}"))?;
        let mut ref_auth = Authorizer::builder(lowered.clone())
            .temporal_engine(InMemoryTemporalEngine::new())
            .build()
            .map_err(|e| format!("P1.3 ref build: {e:?}"))?;
        let mut crv_auth = Authorizer::builder(lowered)
            .temporal_engine(DogwoodTemporalEngine::new(false))
            .build()
            .map_err(|e| format!("P1.3 crv build: {e:?}"))?;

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
        let ev2 = Event::builder("Retail::Action::RefundOrder", "request")
            .timestamp(150)
            .principal("Retail::User::\"cust1\"")
            .resource("Retail::User::\"ord42\"")
            .request_context("input", "orderId", Value::String("ord-42".into()))
            .field("input", "orderId", Value::String("ord-42".into()))
            .build();
        let ev3 = Event::builder("Retail::Action::RefundOrder", "request")
            .timestamp(160)
            .principal("Retail::User::\"cust1\"")
            .resource("Retail::User::\"ord99\"")
            .request_context("input", "orderId", Value::String("ord-99".into()))
            .field("input", "orderId", Value::String("ord-99".into()))
            .build();

        let events = [ev0, ev1, ev2, ev3];
        let expected = [Decision::Deny, Decision::Deny, Decision::Allow, Decision::Deny];
        let mut matched = 0usize;
        let mut mismatches = 0usize;
        for (ev, exp) in events.iter().zip(expected.iter()) {
            let r_ref = ref_auth
                .submit(ev)
                .map_err(|e| format!("P1.3 ref: {e:?}"))?
                .map(|r| r.decision())
                .unwrap_or(Decision::Deny);
            let r_crv = crv_auth
                .submit(ev)
                .map_err(|e| format!("P1.3 crv: {e:?}"))?
                .map(|r| r.decision())
                .unwrap_or(Decision::Deny);
            if r_ref == r_crv && r_crv == *exp {
                matched += 1;
            } else {
                mismatches += 1;
            }
        }
        cases.push(DogwoodDiffCase {
            id: "P1.3-upstream".to_string(),
            description: "tau-bench retail confirmation, GetOrder response, and 02.5 == 2.50 decimal canonicalization".to_string(),
            partition_enabled: false,
            steps_checked: events.len(),
            matched,
            mismatches,
        });
    }

    // Case 4: P1.4 Partitioned ABA intra-partition tp & out-of-order Nonconforming pre-mutation rejection
    {
        let action_schema = PolicySchema::from_cedarschema_str(
            r#"
namespace Part {
  entity User;
  action Auth appliesTo { principal: [User], resource: [User] };
  action Tool appliesTo { principal: [User], resource: [User] };
}
"#,
        )
        .map_err(|e| format!("P1.4 schema: {e:?}"))?;
        let pinned_service = ServiceSchema::defaults();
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
        let parsed = ParsedPolicySet::parse_with(policy_src, &pinned_service, &Default::default())
            .map_err(|e| format!("P1.4 parse: {e:?}"))?;
        let lowered = parsed.lower(&action_schema).map_err(|e| format!("P1.4 lower: {e:?}"))?;
        let mut ref_auth = Authorizer::builder(lowered.clone())
            .partition_temporal()
            .temporal_engine(InMemoryTemporalEngine::new())
            .build()
            .map_err(|e| format!("P1.4 ref build: {e:?}"))?;
        let mut crv_auth = Authorizer::builder(lowered)
            .partition_temporal()
            .temporal_engine(DogwoodTemporalEngine::new(true))
            .build()
            .map_err(|e| format!("P1.4 crv build: {e:?}"))?;

        let e_alice_0 = Event::builder("Part::Action::Auth", "request")
            .timestamp(10)
            .principal("Part::User::\"alice\"")
            .resource("Part::User::\"doc\"")
            .build();
        let e_bob_0 = Event::builder("Part::Action::Auth", "request")
            .timestamp(12)
            .principal("Part::User::\"bob\"")
            .resource("Part::User::\"doc\"")
            .build();
        let e_alice_bad_hist = Event::builder("Part::Action::Auth", "response")
            .timestamp(5)
            .principal("Part::User::\"alice\"")
            .resource("Part::User::\"doc\"")
            .build();
        let e_alice_bad_dec = Event::builder("Part::Action::Tool", "request")
            .timestamp(5)
            .principal("Part::User::\"alice\"")
            .resource("Part::User::\"doc\"")
            .build();
        let e_alice_1 = Event::builder("Part::Action::Tool", "request")
            .timestamp(15)
            .principal("Part::User::\"alice\"")
            .resource("Part::User::\"doc\"")
            .build();

        let mut matched = 0usize;
        let mut mismatches = 0usize;

        for ev in [&e_alice_0, &e_bob_0] {
            let r_ref = ref_auth
                .submit(ev)
                .map_err(|e| format!("P1.4 step: {e:?}"))?
                .unwrap()
                .decision();
            let r_crv = crv_auth
                .submit(ev)
                .map_err(|e| format!("P1.4 crv: {e:?}"))?
                .unwrap()
                .decision();
            if r_ref == r_crv && r_crv == Decision::Deny {
                matched += 1;
            } else {
                mismatches += 1;
            }
        }
        // Out-of-order history event returns Err(Rejection::Nonconforming) without mutating Alice's partition.
        let rej_hist = crv_auth.submit(&e_alice_bad_hist);
        if matches!(rej_hist, Err(Rejection::Nonconforming { .. })) {
            matched += 1;
        } else {
            mismatches += 1;
        }
        // Out-of-order decision event fails closed (Decision::Deny) without mutating Alice's partition.
        let rej_dec = crv_auth
            .submit(&e_alice_bad_dec)
            .map_err(|e| format!("P1.4 bad decision submit: {e:?}"))?
            .unwrap()
            .decision();
        if rej_dec == Decision::Deny {
            matched += 1;
        } else {
            mismatches += 1;
        }
        let r_ref_final = ref_auth
            .submit(&e_alice_1)
            .map_err(|e| format!("P1.4 ref final: {e:?}"))?
            .unwrap()
            .decision();
        let r_crv_final = crv_auth
            .submit(&e_alice_1)
            .map_err(|e| format!("P1.4 crv final: {e:?}"))?
            .unwrap()
            .decision();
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
