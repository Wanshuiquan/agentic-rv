use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::provenance::Provenance;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParityCompareRow {
    pub id: String,
    pub description: String,
    pub partition_enabled: bool,
    pub steps_checked: usize,
    pub in_memory_vs_local_matched: usize,
    pub in_memory_vs_crv_matched: usize,
    pub local_incremental_leaves: usize,
    pub all_matched: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StreamingCompareRow {
    pub workload: String,
    pub k_partitions: usize,
    pub n: usize,
    pub engine: String,
    pub layer: String,
    pub observe_median_ms: f64,
    pub evaluate_median_ms: f64,
    pub median_ms: f64,
    pub iqr_ms: f64,
    pub min_ms: f64,
    pub max_ms: f64,
    pub events_per_sec: f64,
    pub decision_count: usize,
    pub true_count: usize,
    pub p50_us: f64,
    pub p99_us: f64,
    pub max_us: f64,
    pub incremental_leaves: Option<usize>,
    pub agg_memo_hits: Option<u64>,
    pub agg_memo_misses: Option<u64>,
    pub parity_ok: bool,
    pub note: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CorrelatedCompareRow {
    pub workload: String,
    pub k_keys: usize,
    pub n: usize,
    pub engine: String,
    pub observe_median_ms: f64,
    pub evaluate_median_ms: f64,
    pub median_ms: f64,
    pub iqr_ms: f64,
    pub events_per_sec: f64,
    pub decision_count: usize,
    pub true_count: usize,
    pub p50_us: f64,
    pub p99_us: f64,
    pub max_us: f64,
    pub incremental_leaves: Option<usize>,
    pub agg_memo_hits: Option<u64>,
    pub agg_memo_misses: Option<u64>,
    pub parity_ok: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DurableCompareRow {
    pub workload: String,
    pub n: usize,
    pub engine: String,
    pub durability_mode: String,
    pub median_ms: f64,
    pub iqr_ms: f64,
    pub min_ms: f64,
    pub max_ms: f64,
    pub events_per_sec: f64,
    pub decision_count: usize,
    pub true_count: usize,
    pub p50_us: f64,
    pub p99_us: f64,
    pub max_us: f64,
    pub parity_ok: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DogwoodRssWorkerResult {
    pub engine: String,
    pub n: usize,
    pub window: i64,
    pub elapsed_ms: f64,
    pub decision_count: usize,
    pub true_count: usize,
    pub vm_rss_kib: u64,
    pub vm_hwm_kib: u64,
    pub parity_ok: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DogwoodCompareReport {
    pub provenance: Provenance,
    pub dogwood_language_version: String,
    pub dogwood_local_engine_version: String,
    pub dogwood_local_engine_git_rev: String,
    pub parity_rows: Vec<ParityCompareRow>,
    pub streaming_rows: Vec<StreamingCompareRow>,
    pub authorizer_rows: Vec<StreamingCompareRow>,
    pub correlated_rows: Vec<CorrelatedCompareRow>,
    pub durable_rows: Vec<DurableCompareRow>,
    pub rss_rows: Vec<DogwoodRssWorkerResult>,
    pub all_passed: bool,
}

#[cfg(not(feature = "dogwood-local"))]
pub fn run_dogwood_compare(
    _repo_root: &Path,
    _out_dir: &Path,
    _provenance: &Provenance,
    _seed: u64,
) -> Result<DogwoodCompareReport, String> {
    Err("crv-bench must be built with `--features dogwood-local` to run `dogwood-compare`".to_string())
}

#[cfg(not(feature = "dogwood-local"))]
pub fn run_dogwood_rss_worker(
    _engine: &str,
    n: usize,
    window: i64,
) -> Result<DogwoodRssWorkerResult, String> {
    if n == 0 {
        return Err("dogwood-rss-worker: `n` must be > 0".to_string());
    }
    if window <= 0 {
        return Err("dogwood-rss-worker: `window` must be > 0".to_string());
    }
    i64::try_from(n).map_err(|_| format!("dogwood-rss-worker: `n={n}` overflows i64 bounds"))?;
    Err("crv-bench must be built with `--features dogwood-local` to run `dogwood-rss-worker`".to_string())
}

#[cfg(feature = "dogwood-local")]
mod enabled {
    use std::collections::{HashMap, VecDeque};
    use std::path::Path;
    use std::process::Command;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicI64, Ordering};
    use std::time::{Duration, Instant};

    use crv_core::{ExactRat, Interval};
    use crv_dogwood::DogwoodTemporalEngine;
    use crv_parallel::{
        PartitionTuple, PartitionedTrace, ScanMode, SinceQueue, SingleAnchor, WindowBuffer,
        parallel_partitioned_temporal, parallel_since_with_mode,
    };
    use dogwood_language::{
        Authorizer, Decision, Event, EventBuilder, InMemoryTemporalEngine, LoweredPolicySet,
        ParsedPolicySet, PolicySchema, Rejection, ServiceSchema, TemporalBindings, TemporalEngine,
        UNPINNED_EVENT_SCHEMA, Validator, Value,
    };
    use dogwood_local_engine::{
        Clock, Durability, DurableConfig, DurableTemporalEngine, LocalTemporalEngine, Outcome,
    };

    use super::{
        CorrelatedCompareRow, DogwoodCompareReport, DogwoodRssWorkerResult, DurableCompareRow,
        ParityCompareRow, StreamingCompareRow,
    };
    use crate::generators::SplitMix64;
    use crate::provenance::{
        Provenance, TimingStats, compute_latency_tails, compute_timing_stats,
        read_proc_status_kib, write_csv_with_provenance, write_json_pretty,
    };

    const ACTION_SCHEMA_BENCH: &str = r#"
namespace Test {
  type LoginInput = { user: String };
  type LoginOutput = { result: Bool };
  type LogoutInput = { user: String };
  type LogoutOutput = { result: Bool };
  type TransferInput = { user: String, amount: Long };
  type TransferOutput = { result: Bool };
  type RefundInput = { user: String };
  type RefundOutput = { result: Bool };
  type ReadInput = { user: String };
  entity Gateway;
  entity User;
  action "Login" appliesTo {
    principal: [User], resource: [Gateway],
    context: { input: LoginInput, output: LoginOutput }
  };
  action "Logout" appliesTo {
    principal: [User], resource: [Gateway],
    context: { input: LogoutInput, output: LogoutOutput }
  };
  action "Transfer" appliesTo {
    principal: [User], resource: [Gateway],
    context: { input: TransferInput, output: TransferOutput }
  };
  action "Refund" appliesTo {
    principal: [User], resource: [Gateway],
    context: { input: RefundInput, output: RefundOutput }
  };
  action "Read" appliesTo {
    principal: [User], resource: [Gateway],
    context: { input: ReadInput }
  };
}
"#;

    const FORMERLY_UNPINNED_POLICY: &str = r#"
permit (principal, action == Test::Action::"Read", resource)
when temporal {
    formerly within 100s
        Test::Action::"Login"::response{ output.result: true }
};
"#;

    const SINCE_UNPINNED_POLICY: &str = r#"
permit (principal, action == Test::Action::"Read", resource)
when temporal {
    !Test::Action::"Logout"::response{ output.result: true }
    since within 100s
    Test::Action::"Login"::response{ output.result: true }
};
"#;

    const FORMERLY_PINNED_POLICY: &str = r#"
permit (principal, action == Test::Action::"Read", resource)
when temporal {
    formerly within 100s
        Test::Action::"Login"::response{ output.result: true }
};
"#;

    const FORMERLY_CTX_CORR_POLICY: &str = r#"
permit (principal, action == Test::Action::"Read", resource)
when temporal {
    formerly within 100s
        Test::Action::"Login"::response{ input.user: context.input.user, output.result: true }
};
"#;

    const COUNT_FORMERLY_AGG_POLICY: &str = r#"
permit (principal, action == Test::Action::"Read", resource)
when temporal {
    exists (c: Long). (
        (count for (u: String). where
            formerly within 100s
                Test::Action::"Login"::response{ input.user: u, output.result: true }
        ) == c && c >= 10
    )
};
"#;

    const SUM_SINCE_AGG_POLICY: &str = r#"
permit (principal, action == Test::Action::"Read", resource)
when temporal {
    exists (total: Long). (
        (sum a for (a: Long), (t: Timepoint). where (
            (!Test::Action::"Refund"::response{ input.user: context.input.user, output.result: true }
             since within 100s
             Test::Action::"Transfer"::response{ input.user: context.input.user, input.amount: a, output.result: true })
            && tp(t)
        )) == total && total >= 100
    )
};
"#;

    fn lower_validated(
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
        let lowered = LoweredPolicySet::from_str(policy_src, &service, &action_schema)
            .map_err(|e| format!("lower policy: {e:?}"))?;
        let validation = Validator::new().validate(&lowered);
        if !validation.validation_passed() {
            let errs: Vec<_> = validation
                .validation_errors()
                .map(|e| format!("{e:?}"))
                .collect();
            return Err(format!("validation failed: {}", errs.join("; ")));
        }
        Ok(lowered)
    }

    fn ev_login(ts: i64, user: &str, ok: bool) -> Event {
        Event::builder("Test::Action::Login", "response")
            .timestamp(ts)
            .principal(&format!("Test::User::\"{user}\""))
            .resource("Test::Gateway::\"gw\"")
            .field("input", "user", Value::String(user.to_string()))
            .field("output", "result", Value::Bool(ok))
            .request_context("input", "user", Value::String(user.to_string()))
            .build()
    }

    fn ev_logout(ts: i64, user: &str, ok: bool) -> Event {
        Event::builder("Test::Action::Logout", "response")
            .timestamp(ts)
            .principal(&format!("Test::User::\"{user}\""))
            .resource("Test::Gateway::\"gw\"")
            .field("input", "user", Value::String(user.to_string()))
            .field("output", "result", Value::Bool(ok))
            .request_context("input", "user", Value::String(user.to_string()))
            .build()
    }

    fn ev_transfer(ts: i64, user: &str, amount: i64) -> Event {
        Event::builder("Test::Action::Transfer", "response")
            .timestamp(ts)
            .principal(&format!("Test::User::\"{user}\""))
            .resource("Test::Gateway::\"gw\"")
            .field("input", "user", Value::String(user.to_string()))
            .field("input", "amount", Value::Int(amount))
            .field("output", "result", Value::Bool(true))
            .request_context("input", "user", Value::String(user.to_string()))
            .build()
    }

    fn ev_refund(ts: i64, user: &str) -> Event {
        Event::builder("Test::Action::Refund", "response")
            .timestamp(ts)
            .principal(&format!("Test::User::\"{user}\""))
            .resource("Test::Gateway::\"gw\"")
            .field("input", "user", Value::String(user.to_string()))
            .field("output", "result", Value::Bool(true))
            .request_context("input", "user", Value::String(user.to_string()))
            .build()
    }

    fn ev_read(ts: i64, user: &str) -> Event {
        Event::builder("Test::Action::Read", "request")
            .timestamp(ts)
            .principal(&format!("Test::User::\"{user}\""))
            .resource("Test::Gateway::\"gw\"")
            .field("input", "user", Value::String(user.to_string()))
            .request_context("input", "user", Value::String(user.to_string()))
            .build()
    }

    fn is_read_decision(ev: &Event) -> bool {
        ev.action() == "Read" && ev.kind() == "request"
    }

    fn single_leaf_verdict(bindings: &TemporalBindings) -> Result<bool, String> {
        if bindings.len() != 1 {
            return Err(format!("expected 1 leaf binding, got {}", bindings.len()));
        }
        Ok(bindings.values().copied().next().unwrap_or(false))
    }

    fn prepare_temporal_engine<E: TemporalEngine>(
        engine: &mut E,
        lowered: &LoweredPolicySet,
        partitioned: bool,
    ) -> Result<(), String> {
        let leaves: Vec<_> = if partitioned {
            engine.set_partition_keys(lowered.partition_keys());
            lowered.nonrelativized_temporal_fields().cloned().collect()
        } else {
            lowered.temporal_fields().cloned().collect()
        };
        if leaves.len() != 1 {
            return Err(format!("expected 1 temporal leaf, got {}", leaves.len()));
        }
        let sigs: Vec<_> = lowered.event_signatures().collect();
        engine
            .prepare(&leaves, lowered.cedar_schema(), &sigs)
            .map_err(|e| format!("prepare: {e:?}"))
    }

    fn assert_non_vacuous(name: &str, verdicts: &[bool]) -> Result<(usize, usize), String> {
        let total = verdicts.len();
        let trues = verdicts.iter().filter(|&&b| b).count();
        if trues == 0 || trues == total {
            return Err(format!(
                "vacuity check failed for `{name}`: true_count={trues} out of {total} decisions"
            ));
        }
        Ok((trues, total))
    }

    fn gen_formerly_stream(seed: u64, n: usize, k_parts: usize) -> Vec<Event> {
        let mut rng = SplitMix64(seed);
        let mut events = Vec::with_capacity(n);
        for i in 0..n {
            let ts = (i + 1) as i64;
            if k_parts <= 1 {
                // Active logins in [10, 48] per 220s cycle: yields true in [12, 148] and false in [0, 9] U [149, 219].
                let cycle = i % 220;
                if (10..50).contains(&cycle) && i % 4 == 0 {
                    events.push(ev_login(ts, "u_0", rng.gen_bool(9, 10)));
                } else {
                    events.push(ev_read(ts, "u_0"));
                }
            } else if k_parts <= 32 {
                // Rotate through all K partitions in [0, K), then probe in [K, 100) (active) and [K+101, 220+K) (expired).
                let period = k_parts + 200;
                let pos = i % period;
                if pos < k_parts {
                    events.push(ev_login(ts, &format!("u_{pos}"), true));
                } else {
                    let uid = format!("u_{}", pos % k_parts);
                    events.push(ev_read(ts, &uid));
                }
            } else {
                // Large K (e.g. K=256): cohort of 16 keys per 64-event block so cohort keys repeat well within 100s,
                // while opposite half `(b*16 + k_parts/2 + s) % k_parts` has aged out (>500s).
                let b = i / 64;
                let pos = i % 64;
                if pos < 16 {
                    let uid = format!("u_{}", (b * 16 + pos) % k_parts);
                    events.push(ev_login(ts, &uid, rng.gen_bool(9, 10)));
                } else if pos % 2 == 0 {
                    let uid = format!("u_{}", (b * 16 + (pos / 2) % 16) % k_parts);
                    events.push(ev_read(ts, &uid));
                } else {
                    let uid = format!("u_{}", (b * 16 + k_parts / 2 + (pos / 2) % 16) % k_parts);
                    events.push(ev_read(ts, &uid));
                }
            }
        }
        events
    }

    fn gen_since_stream(seed: u64, n: usize) -> Vec<Event> {
        let mut rng = SplitMix64(seed);
        let mut events = Vec::with_capacity(n);
        for i in 0..n {
            let ts = (i + 1) as i64;
            let cycle = i % 120;
            if cycle == 0 || (cycle < 55 && rng.gen_bool(1, 7)) {
                events.push(ev_login(ts, "u_0", rng.gen_bool(9, 10)));
            } else if cycle == 55 || (cycle > 55 && rng.gen_bool(1, 10)) {
                events.push(ev_logout(ts, "u_0", rng.gen_bool(9, 10)));
            } else {
                events.push(ev_read(ts, "u_0"));
            }
        }
        events
    }

    fn gen_ctx_corr_stream(seed: u64, n: usize, k_keys: usize) -> Vec<Event> {
        let mut rng = SplitMix64(seed);
        let mut events = Vec::with_capacity(n);
        for i in 0..n {
            let ts = (i + 1) as i64;
            let uid = format!("u_{}", rng.next_usize(k_keys));
            if i % 3 == 0 {
                events.push(ev_login(ts, &uid, rng.gen_bool(4, 5)));
            } else {
                events.push(ev_read(ts, &uid));
            }
        }
        events
    }

    fn gen_count_agg_stream(_seed: u64, n: usize, k_keys: usize) -> Vec<Event> {
        let mut events = Vec::with_capacity(n);
        for i in 0..n {
            let ts = (i + 1) as i64;
            let cycle = i % 240;
            if cycle < 100 {
                if cycle % 3 == 2 {
                    events.push(ev_read(ts, "u_0"));
                } else {
                    let uid = format!("u_{}", i % k_keys);
                    events.push(ev_login(ts, &uid, true));
                }
            } else if cycle % 4 == 0 {
                events.push(ev_login(ts, "u_0", true));
            } else if cycle % 4 == 1 {
                events.push(ev_read(ts, "u_0"));
            } else {
                events.push(ev_login(ts, "u_1", false));
            }
        }
        events
    }

    fn gen_sum_agg_stream(seed: u64, n: usize, k_keys: usize) -> Vec<Event> {
        let mut rng = SplitMix64(seed);
        let mut events = Vec::with_capacity(n);
        for i in 0..n {
            let ts = (i + 1) as i64;
            let uid = format!("u_{}", i % k_keys);
            let r = i % 7;
            if r == 0 || r == 1 || r == 2 {
                let amt = 30 + ((rng.next_usize(6)) as i64) * 20;
                events.push(ev_transfer(ts, &uid, amt));
            } else if r == 3 && rng.gen_bool(1, 2) {
                events.push(ev_refund(ts, &uid));
            } else {
                events.push(ev_read(ts, &uid));
            }
        }
        events
    }

    struct BenchRunMeta {
        verdicts: Vec<bool>,
        observe_ms: f64,
        evaluate_ms: f64,
        p50_us: f64,
        p99_us: f64,
        max_us: f64,
        inc_leaves: Option<usize>,
        memo_hits: Option<u64>,
        memo_misses: Option<u64>,
    }

    fn run_temporal_once<E: TemporalEngine, F: FnMut() -> E>(
        mut mk_engine: F,
        lowered: &LoweredPolicySet,
        partitioned: bool,
        events: &[Event],
    ) -> Result<Vec<bool>, String> {
        let mut engine = mk_engine();
        prepare_temporal_engine(&mut engine, lowered, partitioned)?;
        let mut verdicts = Vec::with_capacity(events.len());
        for ev in events {
            engine.observe(ev);
            if is_read_decision(ev) {
                let b = engine.evaluate().map_err(|e| format!("eval: {e}"))?;
                verdicts.push(single_leaf_verdict(&b)?);
            }
        }
        Ok(verdicts)
    }

    fn measure_temporal_engine<E: TemporalEngine, F: FnMut() -> E, M: FnMut(&E) -> (Option<usize>, Option<u64>, Option<u64>)>(
        warmup: usize,
        timed: usize,
        mut mk_engine: F,
        mut inspect_meta: M,
        lowered: &LoweredPolicySet,
        partitioned: bool,
        events: &[Event],
    ) -> Result<(TimingStats, BenchRunMeta), String> {
        let mut baseline_verdicts: Option<Vec<bool>> = None;
        for _ in 0..warmup {
            let v = std::hint::black_box(run_temporal_once(&mut mk_engine, lowered, partitioned, events)?);
            match &baseline_verdicts {
                Some(exp) if &v != exp => {
                    return Err("measure_temporal_engine warmup iteration verdict drift".to_string());
                }
                None => baseline_verdicts = Some(v),
                _ => {}
            }
        }
        let mut samples = Vec::with_capacity(timed);
        let mut last_verdicts = Vec::new();
        for _ in 0..timed {
            let mut engine = mk_engine();
            prepare_temporal_engine(&mut engine, lowered, partitioned)?;
            let t0 = Instant::now();
            let mut verdicts = Vec::with_capacity(events.len());
            for ev in events {
                engine.observe(ev);
                if is_read_decision(ev) {
                    let b = engine.evaluate().map_err(|e| format!("eval: {e}"))?;
                    verdicts.push(single_leaf_verdict(&b)?);
                }
            }
            samples.push(t0.elapsed().as_nanos());
            match &baseline_verdicts {
                Some(exp) if &verdicts != exp => {
                    return Err("measure_temporal_engine timed iteration verdict drift".to_string());
                }
                None => baseline_verdicts = Some(verdicts.clone()),
                _ => {}
            }
            last_verdicts = verdicts;
        }
        let stats = compute_timing_stats(warmup, &samples);

        // Single dedicated pass for observe vs evaluate split and decision tails.
        let mut engine = mk_engine();
        prepare_temporal_engine(&mut engine, lowered, partitioned)?;
        let mut obs_ns = 0u128;
        let mut eval_ns = 0u128;
        let mut dec_ns = Vec::with_capacity(last_verdicts.len());
        let mut tail_verdicts = Vec::with_capacity(last_verdicts.len());
        for ev in events {
            let t0 = Instant::now();
            engine.observe(ev);
            let d_obs = t0.elapsed().as_nanos();
            obs_ns += d_obs;
            if is_read_decision(ev) {
                let t1 = Instant::now();
                let b = engine.evaluate().map_err(|e| format!("eval: {e}"))?;
                let d_ev = t1.elapsed().as_nanos();
                eval_ns += d_ev;
                dec_ns.push(d_obs + d_ev);
                tail_verdicts.push(single_leaf_verdict(&b)?);
            }
        }
        if tail_verdicts != last_verdicts {
            return Err("measure_temporal_engine tail pass verdict drift".to_string());
        }
        let tails = compute_latency_tails(&dec_ns);
        let (inc_leaves, memo_hits, memo_misses) = inspect_meta(&engine);
        Ok((
            stats,
            BenchRunMeta {
                verdicts: last_verdicts,
                observe_ms: (obs_ns as f64) / 1e6,
                evaluate_ms: (eval_ns as f64) / 1e6,
                p50_us: tails.p50_ns / 1e3,
                p99_us: tails.p99_ns / 1e3,
                max_us: tails.max_ns / 1e3,
                inc_leaves,
                memo_hits,
                memo_misses,
            },
        ))
    }

    fn measure_authorizer<E: TemporalEngine + 'static, F: FnMut() -> E>(
        warmup: usize,
        timed: usize,
        mut mk_engine: F,
        lowered: &LoweredPolicySet,
        partitioned: bool,
        events: &[Event],
    ) -> Result<(TimingStats, Vec<bool>, f64, f64, f64), String> {
        let run_once = |engine: E| -> Result<(Vec<bool>, Vec<u128>, u128), String> {
            let mut builder = Authorizer::builder(lowered.clone());
            if partitioned {
                builder = builder.partition_temporal();
            }
            let mut auth = builder
                .temporal_engine(engine)
                .build()
                .map_err(|e| format!("auth build: {e:?}"))?;
            let mut verdicts = Vec::with_capacity(events.len());
            let mut dec_ns = Vec::with_capacity(events.len());
            let t0 = Instant::now();
            for ev in events {
                let ti = Instant::now();
                if let Some(resp) = auth.submit(ev).map_err(|e| format!("submit: {e:?}"))? {
                    let dt = ti.elapsed().as_nanos();
                    verdicts.push(resp.decision() == Decision::Allow);
                    dec_ns.push(dt);
                }
            }
            Ok((verdicts, dec_ns, t0.elapsed().as_nanos()))
        };

        let mut baseline_verdicts: Option<Vec<bool>> = None;
        for _ in 0..warmup {
            let (v, dns, _) = std::hint::black_box(run_once(mk_engine())?);
            match &baseline_verdicts {
                Some(exp) if &v != exp => {
                    return Err("measure_authorizer warmup iteration verdict drift".to_string());
                }
                None => baseline_verdicts = Some(v),
                _ => {}
            }
            std::hint::black_box(dns);
        }
        let mut samples = Vec::with_capacity(timed);
        let mut last_verdicts = Vec::new();
        let mut last_dec_ns = Vec::new();
        for _ in 0..timed {
            let (v, dns, elapsed) = run_once(mk_engine())?;
            samples.push(elapsed);
            match &baseline_verdicts {
                Some(exp) if &v != exp => {
                    return Err("measure_authorizer timed iteration verdict drift".to_string());
                }
                None => baseline_verdicts = Some(v.clone()),
                _ => {}
            }
            last_verdicts = v;
            last_dec_ns = dns;
        }
        let tails = compute_latency_tails(&last_dec_ns);
        Ok((
            compute_timing_stats(warmup, &samples),
            last_verdicts,
            tails.p50_ns / 1e3,
            tails.p99_ns / 1e3,
            tails.max_ns / 1e3,
        ))
    }

    fn bool_output_true(ev: &Event) -> bool {
        ev.field("output", "result") == Some(&Value::Bool(true))
    }

    fn extract_core_trace(
        events: &[Event],
        is_since: bool,
        partitioned: bool,
    ) -> (
        Vec<ExactRat>,
        Vec<bool>,
        Vec<bool>,
        Vec<usize>,
        Vec<PartitionTuple>,
        Vec<usize>,
    ) {
        let mut ts = Vec::with_capacity(events.len());
        let mut theta = Vec::with_capacity(events.len());
        let mut eta = Vec::with_capacity(events.len());
        let mut decision_indices = Vec::new();
        let mut keys = Vec::new();
        let mut key_map: HashMap<String, usize> = HashMap::new();
        let mut key_ids = Vec::with_capacity(events.len());

        for (idx, ev) in events.iter().enumerate() {
            ts.push(ExactRat::from_i64(ev.timestamp()));
            let is_login = ev.action() == "Login" && ev.kind() == "response" && bool_output_true(ev);
            let is_logout_block =
                is_since && ev.action() == "Logout" && ev.kind() == "response" && bool_output_true(ev);
            theta.push(!is_logout_block);
            eta.push(is_login);
            if is_read_decision(ev) {
                decision_indices.push(idx);
            }
            if partitioned {
                let p = ev.principal().unwrap_or_default();
                let next_id = key_map.len();
                let pid = *key_map.entry(p.clone()).or_insert(next_id);
                key_ids.push(pid);
                keys.push(PartitionTuple(vec![p]));
            }
        }
        (ts, theta, eta, decision_indices, keys, key_ids)
    }

    fn run_suite_a_parity() -> Result<Vec<ParityCompareRow>, String> {
        let mut rows = Vec::new();

        // P1.1 Pinned multi-principal (monotonic timestamps 10, 35, 40 for LocalTemporalEngine partitioned mode)
        {
            let schema = PolicySchema::from_cedarschema_str(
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
            let service = ServiceSchema::defaults();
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
            let parsed = ParsedPolicySet::parse_with(policy_src, &service, &Default::default())
                .map_err(|e| format!("P1.1 parse: {e:?}"))?;
            let lowered = parsed.lower(&schema).map_err(|e| format!("P1.1 lower: {e:?}"))?;
            let mut a_mem = Authorizer::builder(lowered.clone())
                .partition_temporal()
                .temporal_engine(InMemoryTemporalEngine::new())
                .build()
                .map_err(|e| format!("P1.1 mem: {e:?}"))?;
            let mut a_loc = Authorizer::builder(lowered.clone())
                .partition_temporal()
                .temporal_engine(LocalTemporalEngine::new())
                .build()
                .map_err(|e| format!("P1.1 local: {e:?}"))?;
            let mut a_crv = Authorizer::builder(lowered.clone())
                .partition_temporal()
                .temporal_engine(DogwoodTemporalEngine::new(true))
                .build()
                .map_err(|e| format!("P1.1 crv: {e:?}"))?;

            // Count incremental leaves directly via prepare
            let mut diag_loc = LocalTemporalEngine::new();
            diag_loc.set_partition_keys(lowered.partition_keys());
            let nr_leaves: Vec<_> = lowered.nonrelativized_temporal_fields().cloned().collect();
            let sigs: Vec<_> = lowered.event_signatures().collect();
            diag_loc
                .prepare(&nr_leaves, lowered.cedar_schema(), &sigs)
                .map_err(|e| format!("P1.1 diag prepare: {e:?}"))?;
            let inc_leaves = diag_loc.incremental_leaf_count();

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
                    .timestamp(40)
                    .principal("App::User::\"bob\"")
                    .resource("App::User::\"doc\"")
                    .request_context("input", "caller", Value::String("alice".into()))
                    .field("input", "caller", Value::String("alice".into()))
                    .build(),
            ];
            let expected = [Decision::Deny, Decision::Allow, Decision::Deny];
            let mut m_loc = 0usize;
            let mut m_crv = 0usize;
            for (ev, exp) in events.iter().zip(expected.iter()) {
                let d_mem = a_mem.submit(ev).map_err(|e| format!("{e:?}"))?.unwrap().decision();
                let d_loc = a_loc.submit(ev).map_err(|e| format!("{e:?}"))?.unwrap().decision();
                let d_crv = a_crv.submit(ev).map_err(|e| format!("{e:?}"))?.unwrap().decision();
                if d_mem == *exp && d_loc == d_mem {
                    m_loc += 1;
                }
                if d_mem == *exp && d_crv == d_mem {
                    m_crv += 1;
                }
            }
            let n = events.len();
            rows.push(ParityCompareRow {
                id: "P1.1-pinned".to_string(),
                description: "Pinned multi-principal Auth -> Tool (formerly + previous, Bob isolated)".to_string(),
                partition_enabled: true,
                steps_checked: n,
                in_memory_vs_local_matched: m_loc,
                in_memory_vs_crv_matched: m_crv,
                local_incremental_leaves: inc_leaves,
                all_matched: m_loc == n && m_crv == n,
            });
        }

        // P1.2 Unpinned spending cap (count with/without tp + sum i128 clamp)
        {
            let schema = PolicySchema::from_cedarschema_str(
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
                .map_err(|e| format!("P1.2 svc: {e:?}"))?;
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
            let parsed = ParsedPolicySet::parse_with(policy_src, &unpinned, &Default::default())
                .map_err(|e| format!("P1.2 parse: {e:?}"))?;
            let lowered = parsed.lower(&schema).map_err(|e| format!("P1.2 lower: {e:?}"))?;

            let mut diag_loc = LocalTemporalEngine::new();
            let leaves: Vec<_> = lowered.temporal_fields().cloned().collect();
            let sigs: Vec<_> = lowered.event_signatures().collect();
            diag_loc
                .prepare(&leaves, lowered.cedar_schema(), &sigs)
                .map_err(|e| format!("P1.2 diag: {e:?}"))?;
            let inc_leaves = diag_loc.incremental_leaf_count();

            let mut a_mem = Authorizer::builder(lowered.clone())
                .temporal_engine(InMemoryTemporalEngine::new())
                .build()
                .map_err(|e| format!("P1.2 mem: {e:?}"))?;
            let mut a_loc = Authorizer::builder(lowered.clone())
                .temporal_engine(LocalTemporalEngine::new())
                .build()
                .map_err(|e| format!("P1.2 local: {e:?}"))?;
            let mut a_crv = Authorizer::builder(lowered)
                .temporal_engine(DogwoodTemporalEngine::new(false))
                .build()
                .map_err(|e| format!("P1.2 crv: {e:?}"))?;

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
            let mut m_loc = 0usize;
            let mut m_crv = 0usize;
            for (ev, exp) in events.iter().zip(expected.iter()) {
                let d_mem = a_mem.submit(ev).map_err(|e| format!("{e:?}"))?.unwrap().decision();
                let d_loc = a_loc.submit(ev).map_err(|e| format!("{e:?}"))?.unwrap().decision();
                let d_crv = a_crv.submit(ev).map_err(|e| format!("{e:?}"))?.unwrap().decision();
                if d_mem == *exp && d_loc == d_mem {
                    m_loc += 1;
                }
                if d_mem == *exp && d_crv == d_mem {
                    m_crv += 1;
                }
            }
            let n = events.len();
            rows.push(ParityCompareRow {
                id: "P1.2-unpinned-agg".to_string(),
                description: "Unpinned i128 sum clamp and (amount) vs (amount, tp) dedup counts".to_string(),
                partition_enabled: false,
                steps_checked: n,
                in_memory_vs_local_matched: m_loc,
                in_memory_vs_crv_matched: m_crv,
                local_incremental_leaves: inc_leaves,
                all_matched: m_loc == n && m_crv == n,
            });
        }

        // P1.3 Retail correlation + decimal canonicalization
        {
            let schema = PolicySchema::from_cedarschema_str(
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
                .map_err(|e| format!("P1.3 svc: {e:?}"))?;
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
            let lowered = parsed.lower(&schema).map_err(|e| format!("P1.3 lower: {e:?}"))?;

            let mut diag_loc = LocalTemporalEngine::new();
            let leaves: Vec<_> = lowered.temporal_fields().cloned().collect();
            let sigs: Vec<_> = lowered.event_signatures().collect();
            diag_loc
                .prepare(&leaves, lowered.cedar_schema(), &sigs)
                .map_err(|e| format!("P1.3 diag: {e:?}"))?;
            let inc_leaves = diag_loc.incremental_leaf_count();

            let mut a_mem = Authorizer::builder(lowered.clone())
                .temporal_engine(InMemoryTemporalEngine::new())
                .build()
                .map_err(|e| format!("P1.3 mem: {e:?}"))?;
            let mut a_loc = Authorizer::builder(lowered.clone())
                .temporal_engine(LocalTemporalEngine::new())
                .build()
                .map_err(|e| format!("P1.3 local: {e:?}"))?;
            let mut a_crv = Authorizer::builder(lowered)
                .temporal_engine(DogwoodTemporalEngine::new(false))
                .build()
                .map_err(|e| format!("P1.3 crv: {e:?}"))?;

            let events = vec![
                Event::builder("Retail::Action::UserConfirm", "request")
                    .timestamp(100)
                    .principal("Retail::User::\"cust1\"")
                    .resource("Retail::User::\"ord42\"")
                    .request_context("input", "orderId", Value::String("ord-42".into()))
                    .request_context("input", "fee", Value::Decimal("02.5".into()))
                    .field("input", "orderId", Value::String("ord-42".into()))
                    .field("input", "fee", Value::Decimal("02.5".into()))
                    .build(),
                Event::builder("Retail::Action::GetOrder", "response")
                    .timestamp(120)
                    .principal("Retail::User::\"cust1\"")
                    .resource("Retail::User::\"ord42\"")
                    .field("input", "orderId", Value::String("ord-42".into()))
                    .build(),
                Event::builder("Retail::Action::RefundOrder", "request")
                    .timestamp(150)
                    .principal("Retail::User::\"cust1\"")
                    .resource("Retail::User::\"ord42\"")
                    .request_context("input", "orderId", Value::String("ord-42".into()))
                    .field("input", "orderId", Value::String("ord-42".into()))
                    .build(),
                Event::builder("Retail::Action::RefundOrder", "request")
                    .timestamp(160)
                    .principal("Retail::User::\"cust1\"")
                    .resource("Retail::User::\"ord99\"")
                    .request_context("input", "orderId", Value::String("ord-99".into()))
                    .field("input", "orderId", Value::String("ord-99".into()))
                    .build(),
            ];
            let expected = [Decision::Deny, Decision::Deny, Decision::Allow, Decision::Deny];
            let mut m_loc = 0usize;
            let mut m_crv = 0usize;
            for (ev, exp) in events.iter().zip(expected.iter()) {
                let d_mem = a_mem.submit(ev).map_err(|e| format!("{e:?}"))?.map(|r| r.decision()).unwrap_or(Decision::Deny);
                let d_loc = a_loc.submit(ev).map_err(|e| format!("{e:?}"))?.map(|r| r.decision()).unwrap_or(Decision::Deny);
                let d_crv = a_crv.submit(ev).map_err(|e| format!("{e:?}"))?.map(|r| r.decision()).unwrap_or(Decision::Deny);
                if d_mem == *exp && d_loc == d_mem {
                    m_loc += 1;
                }
                if d_mem == *exp && d_crv == d_mem {
                    m_crv += 1;
                }
            }
            let n = events.len();
            rows.push(ParityCompareRow {
                id: "P1.3-retail".to_string(),
                description: "tau-bench retail confirmation + response correlation + decimal canonicalization".to_string(),
                partition_enabled: false,
                steps_checked: n,
                in_memory_vs_local_matched: m_loc,
                in_memory_vs_crv_matched: m_crv,
                local_incremental_leaves: inc_leaves,
                all_matched: m_loc == n && m_crv == n,
            });
        }

        // P1.4 Unpinned since boundary + rejection semantics
        {
            let policy_src = r#"
permit(
  principal is Test::User,
  action == Test::Action::"Read",
  resource
) when {
  temporal {
    !Test::Action::"Logout"::response{ output.result: true }
    since within 60s
    Test::Action::"Login"::response{ output.result: true }
  } &&
  temporal {
    formerly within 60s
    Test::Action::"Login"::response{ output.result: true }
  }
};
"#;
            let lowered = lower_validated(policy_src, ACTION_SCHEMA_BENCH, false)?;
            let mut diag_loc = LocalTemporalEngine::new();
            let leaves: Vec<_> = lowered.temporal_fields().cloned().collect();
            let sigs: Vec<_> = lowered.event_signatures().collect();
            diag_loc
                .prepare(&leaves, lowered.cedar_schema(), &sigs)
                .map_err(|e| format!("P1.4 diag: {e:?}"))?;
            let inc_leaves = diag_loc.incremental_leaf_count();

            let mut a_mem = Authorizer::builder(lowered.clone())
                .temporal_engine(InMemoryTemporalEngine::new())
                .build()
                .map_err(|e| format!("P1.4 mem: {e:?}"))?;
            let mut a_loc = Authorizer::builder(lowered.clone())
                .temporal_engine(LocalTemporalEngine::new())
                .build()
                .map_err(|e| format!("P1.4 local: {e:?}"))?;
            let mut a_crv = Authorizer::builder(lowered)
                .temporal_engine(DogwoodTemporalEngine::new(false))
                .build()
                .map_err(|e| format!("P1.4 crv: {e:?}"))?;

            let events = vec![
                ev_read(5, "u_0"),              // Deny (no login)
                ev_login(10, "u_0", true),      // None (history)
                ev_read(70, "u_0"),             // Allow (dt = 60 inclusive)
                ev_read(71, "u_0"),             // Deny (dt = 61 expired)
                ev_login(80, "u_0", true),      // None
                ev_logout(85, "u_0", true),     // None (clears since)
                ev_read(90, "u_0"),             // Deny (since cleared by logout, even though formerly holds)
                ev_login(95, "u_0", true),      // None
                ev_read(110, "u_0"),            // Allow (re-anchored at 95, dt = 15)
            ];
            let expected = [
                Some(Decision::Deny),
                None,
                Some(Decision::Allow),
                Some(Decision::Deny),
                None,
                None,
                Some(Decision::Deny),
                None,
                Some(Decision::Allow),
            ];
            let mut m_loc = 0usize;
            let mut m_crv = 0usize;
            for (ev, exp) in events.iter().zip(expected.iter()) {
                let d_mem = a_mem.submit(ev).map_err(|e| format!("{e:?}"))?.map(|r| r.decision());
                let d_loc = a_loc.submit(ev).map_err(|e| format!("{e:?}"))?.map(|r| r.decision());
                let d_crv = a_crv.submit(ev).map_err(|e| format!("{e:?}"))?.map(|r| r.decision());
                if d_mem == *exp && d_loc == d_mem {
                    m_loc += 1;
                }
                if d_mem == *exp && d_crv == d_mem {
                    m_crv += 1;
                }
            }
            // Out-of-order rejection check on crv_dogwood (Nonconforming history fails before mutation)
            let ooo_hist = ev_login(50, "u_0", true);
            let rej_crv = a_crv.submit(&ooo_hist);
            let crv_ooo_rejected = matches!(rej_crv, Err(Rejection::Nonconforming { .. }));
            let total = events.len();
            rows.push(ParityCompareRow {
                id: "P1.4-since-boundary".to_string(),
                description: "Closed [0,60s] boundary + Logout guard reset + CRV out-of-order rejection".to_string(),
                partition_enabled: false,
                steps_checked: total,
                in_memory_vs_local_matched: m_loc,
                in_memory_vs_crv_matched: m_crv,
                local_incremental_leaves: inc_leaves,
                all_matched: m_loc == total && m_crv == total && crv_ooo_rejected,
            });
        }

        Ok(rows)
    }

    fn run_crv_event_adapter(
        events: &[Event],
        iv: &Interval,
        is_since: bool,
        partitioned: bool,
    ) -> Vec<bool> {
        let mut verdicts = Vec::new();
        if partitioned {
            let mut map: HashMap<String, SingleAnchor> = HashMap::new();
            for ev in events {
                let p = ev.principal().unwrap_or_default();
                let mon = map
                    .entry(p)
                    .or_insert_with(|| SingleAnchor::new(iv.clone()).unwrap());
                let ts = ExactRat::from_i64(ev.timestamp());
                let eta = ev.action() == "Login" && ev.kind() == "response" && bool_output_true(ev);
                let theta = !(is_since
                    && ev.action() == "Logout"
                    && ev.kind() == "response"
                    && bool_output_true(ev));
                let ans = mon.step(ts, theta, eta);
                if is_read_decision(ev) {
                    verdicts.push(ans);
                }
            }
        } else {
            let mut mon = SingleAnchor::new(iv.clone()).unwrap();
            for ev in events {
                let ts = ExactRat::from_i64(ev.timestamp());
                let eta = ev.action() == "Login" && ev.kind() == "response" && bool_output_true(ev);
                let theta = !(is_since
                    && ev.action() == "Logout"
                    && ev.kind() == "response"
                    && bool_output_true(ev));
                let ans = mon.step(ts, theta, eta);
                if is_read_decision(ev) {
                    verdicts.push(ans);
                }
            }
        }
        verdicts
    }

    fn measure_simple_fn<R: PartialEq, F: FnMut() -> R>(
        warmup: usize,
        timed: usize,
        mut f: F,
    ) -> Result<(R, TimingStats), String> {
        let mut first: Option<R> = None;
        for _ in 0..warmup {
            let res = std::hint::black_box(f());
            match &first {
                Some(exp) if &res != exp => {
                    return Err("measure_simple_fn warmup iteration output drift".to_string());
                }
                None => first = Some(res),
                _ => {}
            }
        }
        let mut samples = Vec::with_capacity(timed);
        let mut last = None;
        for _ in 0..timed {
            let t0 = Instant::now();
            let res = f();
            samples.push(t0.elapsed().as_nanos());
            match &first {
                Some(exp) if &res != exp => {
                    return Err("measure_simple_fn timed iteration output drift".to_string());
                }
                None => first = Some(res),
                _ => {
                    last = Some(res);
                }
            }
        }
        let out = last
            .or(first)
            .ok_or_else(|| "measure_simple_fn requires timed > 0".to_string())?;
        Ok((out, compute_timing_stats(warmup, &samples)))
    }

    #[allow(clippy::too_many_arguments)]
    fn push_streaming_crv_rows(
        rows: &mut Vec<StreamingCompareRow>,
        workload: &str,
        k_parts: usize,
        n: usize,
        warmup: usize,
        timed: usize,
        events: &[Event],
        is_since: bool,
        partitioned: bool,
        ref_verdicts: &[bool],
        iv: &Interval,
        pool16: &rayon::ThreadPool,
    ) -> Result<(), String> {
        let dec_count = ref_verdicts.len();
        let true_count = ref_verdicts.iter().filter(|&&b| b).count();

        // 1. CRV SingleAnchor directly over Event slice
        let (out_ev, st_ev) = measure_simple_fn(warmup, timed, || {
            run_crv_event_adapter(events, iv, is_since, partitioned)
        })?;
        let mut dec_ns_ev = Vec::with_capacity(dec_count);
        {
            let mut map: HashMap<String, SingleAnchor> = HashMap::new();
            let mut single = SingleAnchor::new(iv.clone()).unwrap();
            for ev in events {
                let t0 = Instant::now();
                let ts = ExactRat::from_i64(ev.timestamp());
                let eta = ev.action() == "Login" && ev.kind() == "response" && bool_output_true(ev);
                let theta = !(is_since
                    && ev.action() == "Logout"
                    && ev.kind() == "response"
                    && bool_output_true(ev));
                let ans = if partitioned {
                    let p = ev.principal().unwrap_or_default();
                    map.entry(p)
                        .or_insert_with(|| SingleAnchor::new(iv.clone()).unwrap())
                        .step(ts, theta, eta)
                } else {
                    single.step(ts, theta, eta)
                };
                let dt = t0.elapsed().as_nanos();
                if is_read_decision(ev) {
                    dec_ns_ev.push(dt);
                }
                std::hint::black_box(ans);
            }
        }
        let tails_ev = compute_latency_tails(&dec_ns_ev);
        let parity_ev = out_ev == ref_verdicts;
        if !parity_ev {
            return Err(format!("parity mismatch on `{workload}` K={k_parts} n={n} for crv_single_anchor_on_events"));
        }
        rows.push(StreamingCompareRow {
            workload: workload.to_string(),
            k_partitions: k_parts,
            n,
            engine: "crv_single_anchor_on_events".to_string(),
            layer: "crv_parallel_events".to_string(),
            observe_median_ms: st_ev.median_ms,
            evaluate_median_ms: 0.0,
            median_ms: st_ev.median_ms,
            iqr_ms: st_ev.iqr_ms,
            min_ms: st_ev.min_ms,
            max_ms: st_ev.max_ms,
            events_per_sec: (n as f64) / (st_ev.median_ms / 1e3),
            decision_count: dec_count,
            true_count,
            p50_us: tails_ev.p50_ns / 1e3,
            p99_us: tails_ev.p99_ns / 1e3,
            max_us: tails_ev.max_ns / 1e3,
            incremental_leaves: None,
            agg_memo_hits: None,
            agg_memo_misses: None,
            parity_ok: parity_ev,
            note: "Steps verified SingleAnchor directly on Event stream".to_string(),
        });

        let (ts, theta, eta, dec_idx, part_keys, part_ids) =
            extract_core_trace(events, is_since, partitioned);

        // 2. CRV SinceQueue core (online)
        let (out_sq, st_sq) = measure_simple_fn(warmup, timed, || {
            let mut out = Vec::with_capacity(dec_count);
            if partitioned {
                let mut qs = vec![SinceQueue::new(iv.clone()); k_parts];
                for i in 0..n {
                    let v = qs[part_ids[i]].step_in_place(ts[i].clone(), theta[i], eta[i]);
                    if is_read_decision(&events[i]) {
                        out.push(v);
                    }
                }
            } else {
                let mut q = SinceQueue::new(iv.clone());
                for i in 0..n {
                    let v = q.step_in_place(ts[i].clone(), theta[i], eta[i]);
                    if is_read_decision(&events[i]) {
                        out.push(v);
                    }
                }
            }
            out
        })?;
        let mut dec_ns_sq = Vec::with_capacity(dec_count);
        {
            let mut qs = vec![SinceQueue::new(iv.clone()); if partitioned { k_parts } else { 1 }];
            for i in 0..n {
                let t0 = Instant::now();
                let pid = if partitioned { part_ids[i] } else { 0 };
                let v = qs[pid].step_in_place(ts[i].clone(), theta[i], eta[i]);
                let dt = t0.elapsed().as_nanos();
                if is_read_decision(&events[i]) {
                    dec_ns_sq.push(dt);
                }
                std::hint::black_box(v);
            }
        }
        let tails_sq = compute_latency_tails(&dec_ns_sq);
        let parity_sq = out_sq == ref_verdicts;
        if !parity_sq {
            return Err(format!("parity mismatch on `{workload}` K={k_parts} n={n} for crv_since_queue_core"));
        }
        rows.push(StreamingCompareRow {
            workload: workload.to_string(),
            k_partitions: k_parts,
            n,
            engine: "crv_since_queue_core".to_string(),
            layer: "crv_parallel_core".to_string(),
            observe_median_ms: st_sq.median_ms,
            evaluate_median_ms: 0.0,
            median_ms: st_sq.median_ms,
            iqr_ms: st_sq.iqr_ms,
            min_ms: st_sq.min_ms,
            max_ms: st_sq.max_ms,
            events_per_sec: (n as f64) / (st_sq.median_ms / 1e3),
            decision_count: dec_count,
            true_count,
            p50_us: tails_sq.p50_ns / 1e3,
            p99_us: tails_sq.p99_ns / 1e3,
            max_us: tails_sq.max_ns / 1e3,
            incremental_leaves: None,
            agg_memo_hits: None,
            agg_memo_misses: None,
            parity_ok: parity_sq,
            note: "Core SinceQueue::step_in_place on extracted (ts, theta, eta)".to_string(),
        });

        // 3. CRV SingleAnchor core (online)
        let (out_sa, st_sa) = measure_simple_fn(warmup, timed, || {
            let mut out = Vec::with_capacity(dec_count);
            if partitioned {
                let mut sas = vec![SingleAnchor::new(iv.clone()).unwrap(); k_parts];
                for i in 0..n {
                    let v = sas[part_ids[i]].step(ts[i].clone(), theta[i], eta[i]);
                    if is_read_decision(&events[i]) {
                        out.push(v);
                    }
                }
            } else {
                let mut sa = SingleAnchor::new(iv.clone()).unwrap();
                for i in 0..n {
                    let v = sa.step(ts[i].clone(), theta[i], eta[i]);
                    if is_read_decision(&events[i]) {
                        out.push(v);
                    }
                }
            }
            out
        })?;
        let mut dec_ns_sa = Vec::with_capacity(dec_count);
        {
            let mut sas = vec![SingleAnchor::new(iv.clone()).unwrap(); if partitioned { k_parts } else { 1 }];
            for i in 0..n {
                let t0 = Instant::now();
                let pid = if partitioned { part_ids[i] } else { 0 };
                let v = sas[pid].step(ts[i].clone(), theta[i], eta[i]);
                let dt = t0.elapsed().as_nanos();
                if is_read_decision(&events[i]) {
                    dec_ns_sa.push(dt);
                }
                std::hint::black_box(v);
            }
        }
        let tails_sa = compute_latency_tails(&dec_ns_sa);
        let parity_sa = out_sa == ref_verdicts;
        if !parity_sa {
            return Err(format!("parity mismatch on `{workload}` K={k_parts} n={n} for crv_single_anchor_core"));
        }
        rows.push(StreamingCompareRow {
            workload: workload.to_string(),
            k_partitions: k_parts,
            n,
            engine: "crv_single_anchor_core".to_string(),
            layer: "crv_parallel_core".to_string(),
            observe_median_ms: st_sa.median_ms,
            evaluate_median_ms: 0.0,
            median_ms: st_sa.median_ms,
            iqr_ms: st_sa.iqr_ms,
            min_ms: st_sa.min_ms,
            max_ms: st_sa.max_ms,
            events_per_sec: (n as f64) / (st_sa.median_ms / 1e3),
            decision_count: dec_count,
            true_count,
            p50_us: tails_sa.p50_ns / 1e3,
            p99_us: tails_sa.p99_ns / 1e3,
            max_us: tails_sa.max_ns / 1e3,
            incremental_leaves: None,
            agg_memo_hits: None,
            agg_memo_misses: None,
            parity_ok: parity_sa,
            note: "Core SingleAnchor::step on extracted (ts, theta, eta)".to_string(),
        });

        // 4. CRV Parallel Since 16T offline batch
        let part_trace = if partitioned {
            Some(PartitionedTrace {
                keys: part_keys,
                ts: ts.clone(),
                theta: theta.clone(),
                eta: eta.clone(),
            })
        } else {
            None
        };
        let (out_par, st_par) = pool16.install(|| {
            measure_simple_fn(warmup, timed, || {
                let full = match &part_trace {
                    Some(pt) => parallel_partitioned_temporal(pt, iv, false, ScanMode::MergeRank),
                    None => parallel_since_with_mode(&ts, &theta, &eta, iv, ScanMode::MergeRank),
                };
                dec_idx.iter().map(|&idx| full[idx]).collect::<Vec<bool>>()
            })
        })?;
        let parity_par = out_par == ref_verdicts;
        if !parity_par {
            return Err(format!("parity mismatch on `{workload}` K={k_parts} n={n} for crv_parallel_since_16t"));
        }
        rows.push(StreamingCompareRow {
            workload: workload.to_string(),
            k_partitions: k_parts,
            n,
            engine: "crv_parallel_since_16t".to_string(),
            layer: "crv_parallel_core".to_string(),
            observe_median_ms: st_par.median_ms,
            evaluate_median_ms: 0.0,
            median_ms: st_par.median_ms,
            iqr_ms: st_par.iqr_ms,
            min_ms: st_par.min_ms,
            max_ms: st_par.max_ms,
            events_per_sec: (n as f64) / (st_par.median_ms / 1e3),
            decision_count: dec_count,
            true_count,
            p50_us: 0.0,
            p99_us: 0.0,
            max_us: 0.0,
            incremental_leaves: None,
            agg_memo_hits: None,
            agg_memo_misses: None,
            parity_ok: parity_par,
            note: "Offline 16T parallel MergeRank / partitioned dual scan".to_string(),
        });

        Ok(())
    }

    fn run_suite_b_streaming(
        seed: u64,
        pool16: &rayon::ThreadPool,
    ) -> Result<(Vec<StreamingCompareRow>, Vec<StreamingCompareRow>), String> {
        let warmup = 3usize;
        let timed = 7usize;
        let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(100));
        let mut rows = Vec::new();
        let mut auth_rows = Vec::new();

        let configs: Vec<(&str, &str, bool, bool, usize, Vec<usize>)> = vec![
            ("formerly_unpinned", FORMERLY_UNPINNED_POLICY, false, false, 1, vec![1_000, 5_000, 10_000, 50_000]),
            ("since_unpinned", SINCE_UNPINNED_POLICY, true, false, 1, vec![1_000, 5_000, 10_000, 50_000]),
            ("formerly_pinned_K1", FORMERLY_PINNED_POLICY, false, true, 1, vec![1_000, 5_000, 10_000, 50_000]),
            ("formerly_pinned_K16", FORMERLY_PINNED_POLICY, false, true, 16, vec![1_000, 5_000, 10_000, 50_000]),
            ("formerly_pinned_K256", FORMERLY_PINNED_POLICY, false, true, 256, vec![1_000, 5_000, 10_000, 50_000]),
        ];

        for (idx_cfg, (workload, policy_src, is_since, partitioned, k_parts, ns)) in configs.iter().enumerate() {
            let lowered = lower_validated(policy_src, ACTION_SCHEMA_BENCH, *partitioned)?;
            for &n in ns {
                let events = if *is_since {
                    gen_since_stream(seed ^ (n as u64) ^ ((idx_cfg as u64) << 8), n)
                } else {
                    gen_formerly_stream(seed ^ (n as u64) ^ ((idx_cfg as u64) << 8), n, *k_parts)
                };

                // LocalTemporalEngine (incremental monitor) always runs up to n = 50_000
                let (st_loc, meta_loc) = measure_temporal_engine(
                    warmup,
                    timed,
                    LocalTemporalEngine::new,
                    |e| {
                        let (h, m) = e.agg_memo_stats();
                        (Some(e.incremental_leaf_count()), Some(h), Some(m))
                    },
                    &lowered,
                    *partitioned,
                    &events,
                )?;
                let (true_count, dec_count) = assert_non_vacuous(
                    &format!("{workload}_n{n}"),
                    &meta_loc.verdicts,
                )?;

                // Run InMemoryTemporalEngine & DogwoodTemporalEngine when O(n^2/K) stays fast
                // (all n <= 10_000, plus n = 50_000 when K = 256 so per-partition size is ~195).
                let run_quad = n <= 10_000 || *k_parts >= 256;
                let mut ref_verdicts = meta_loc.verdicts.clone();

                if run_quad {
                    let (w_q, t_q) = if n >= 10_000 { (1, 3) } else { (warmup, timed) };
                    let (st_mem, meta_mem) = measure_temporal_engine(
                        w_q,
                        t_q,
                        InMemoryTemporalEngine::new,
                        |_| (None, None, None),
                        &lowered,
                        *partitioned,
                        &events,
                    )?;
                    ref_verdicts = meta_mem.verdicts.clone();
                    if meta_loc.verdicts != ref_verdicts {
                        return Err(format!("parity mismatch InMemory vs Local on {workload} n={n}"));
                    }
                    rows.push(StreamingCompareRow {
                        workload: (*workload).to_string(),
                        k_partitions: *k_parts,
                        n,
                        engine: "in_memory_engine".to_string(),
                        layer: "temporal_engine".to_string(),
                        observe_median_ms: meta_mem.observe_ms,
                        evaluate_median_ms: meta_mem.evaluate_ms,
                        median_ms: st_mem.median_ms,
                        iqr_ms: st_mem.iqr_ms,
                        min_ms: st_mem.min_ms,
                        max_ms: st_mem.max_ms,
                        events_per_sec: (n as f64) / (st_mem.median_ms / 1e3),
                        decision_count: dec_count,
                        true_count,
                        p50_us: meta_mem.p50_us,
                        p99_us: meta_mem.p99_us,
                        max_us: meta_mem.max_us,
                        incremental_leaves: None,
                        agg_memo_hits: None,
                        agg_memo_misses: None,
                        parity_ok: true,
                        note: "Upstream dogwood_language::InMemoryTemporalEngine".to_string(),
                    });

                    let (st_crv, meta_crv) = measure_temporal_engine(
                        w_q,
                        t_q,
                        || DogwoodTemporalEngine::new(*partitioned),
                        |_| (None, None, None),
                        &lowered,
                        *partitioned,
                        &events,
                    )?;
                    let parity_crv = meta_crv.verdicts == ref_verdicts;
                    if !parity_crv {
                        return Err(format!("parity mismatch InMemory vs DogwoodTemporalEngine on {workload} n={n}"));
                    }
                    rows.push(StreamingCompareRow {
                        workload: (*workload).to_string(),
                        k_partitions: *k_parts,
                        n,
                        engine: "crv_dogwood_engine".to_string(),
                        layer: "temporal_engine".to_string(),
                        observe_median_ms: meta_crv.observe_ms,
                        evaluate_median_ms: meta_crv.evaluate_ms,
                        median_ms: st_crv.median_ms,
                        iqr_ms: st_crv.iqr_ms,
                        min_ms: st_crv.min_ms,
                        max_ms: st_crv.max_ms,
                        events_per_sec: (n as f64) / (st_crv.median_ms / 1e3),
                        decision_count: dec_count,
                        true_count,
                        p50_us: meta_crv.p50_us,
                        p99_us: meta_crv.p99_us,
                        max_us: meta_crv.max_us,
                        incremental_leaves: None,
                        agg_memo_hits: None,
                        agg_memo_misses: None,
                        parity_ok: parity_crv,
                        note: "crv_dogwood::DogwoodTemporalEngine (reference reverse scan)".to_string(),
                    });
                }

                rows.push(StreamingCompareRow {
                    workload: (*workload).to_string(),
                    k_partitions: *k_parts,
                    n,
                    engine: "local_engine".to_string(),
                    layer: "temporal_engine".to_string(),
                    observe_median_ms: meta_loc.observe_ms,
                    evaluate_median_ms: meta_loc.evaluate_ms,
                    median_ms: st_loc.median_ms,
                    iqr_ms: st_loc.iqr_ms,
                    min_ms: st_loc.min_ms,
                    max_ms: st_loc.max_ms,
                    events_per_sec: (n as f64) / (st_loc.median_ms / 1e3),
                    decision_count: dec_count,
                    true_count,
                    p50_us: meta_loc.p50_us,
                    p99_us: meta_loc.p99_us,
                    max_us: meta_loc.max_us,
                    incremental_leaves: meta_loc.inc_leaves,
                    agg_memo_hits: meta_loc.memo_hits,
                    agg_memo_misses: meta_loc.memo_misses,
                    parity_ok: true,
                    note: "Upstream dogwood_local_engine::LocalTemporalEngine".to_string(),
                });

                push_streaming_crv_rows(
                    &mut rows,
                    workload,
                    *k_parts,
                    n,
                    warmup,
                    timed,
                    &events,
                    *is_since,
                    *partitioned,
                    &ref_verdicts,
                    &iv,
                    pool16,
                )?;

                // End-to-end Authorizer::submit comparison at n = 5_000 for 3 representative workloads
                if n == 5_000 && matches!(*workload, "formerly_unpinned" | "since_unpinned" | "formerly_pinned_K16") {
                    for (eng_name, kind) in [
                        ("in_memory_authorizer", 0u8),
                        ("local_authorizer", 1u8),
                        ("crv_dogwood_authorizer", 2u8),
                    ] {
                        let (st_a, v_a, p50, p99, max_us) = match kind {
                            0 => measure_authorizer(warmup, timed, InMemoryTemporalEngine::new, &lowered, *partitioned, &events)?,
                            1 => measure_authorizer(warmup, timed, LocalTemporalEngine::new, &lowered, *partitioned, &events)?,
                            _ => measure_authorizer(warmup, timed, || DogwoodTemporalEngine::new(*partitioned), &lowered, *partitioned, &events)?,
                        };
                        let parity = v_a == ref_verdicts;
                        if !parity {
                            return Err(format!("authorizer parity mismatch on {workload} for {eng_name}"));
                        }
                        auth_rows.push(StreamingCompareRow {
                            workload: (*workload).to_string(),
                            k_partitions: *k_parts,
                            n,
                            engine: eng_name.to_string(),
                            layer: "authorizer".to_string(),
                            observe_median_ms: 0.0,
                            evaluate_median_ms: 0.0,
                            median_ms: st_a.median_ms,
                            iqr_ms: st_a.iqr_ms,
                            min_ms: st_a.min_ms,
                            max_ms: st_a.max_ms,
                            events_per_sec: (n as f64) / (st_a.median_ms / 1e3),
                            decision_count: dec_count,
                            true_count,
                            p50_us: p50,
                            p99_us: p99,
                            max_us,
                            incremental_leaves: None,
                            agg_memo_hits: None,
                            agg_memo_misses: None,
                            parity_ok: parity,
                            note: "End-to-end Authorizer::submit (Cedar + TemporalEngine)".to_string(),
                        });
                    }
                }
            }
        }

        Ok((rows, auth_rows))
    }

    fn run_suite_c_correlated(seed: u64) -> Result<Vec<CorrelatedCompareRow>, String> {
        let warmup = 2usize;
        let timed = 5usize;
        let k_keys = 64usize;
        let mut rows = Vec::new();

        let specs: Vec<(&str, &str, Vec<usize>)> = vec![
            ("formerly_ctx_correlated", FORMERLY_CTX_CORR_POLICY, vec![1_000, 5_000, 10_000]),
            ("count_formerly_agg", COUNT_FORMERLY_AGG_POLICY, vec![1_000, 5_000]),
            ("sum_since_agg", SUM_SINCE_AGG_POLICY, vec![1_000, 5_000]),
        ];

        for (cfg_idx, (workload, policy_src, ns)) in specs.iter().enumerate() {
            let lowered = lower_validated(policy_src, ACTION_SCHEMA_BENCH, false)?;
            for &n in ns {
                let events = match *workload {
                    "formerly_ctx_correlated" => gen_ctx_corr_stream(seed ^ (n as u64) ^ 0xC001, n, k_keys),
                    "count_formerly_agg" => gen_count_agg_stream(seed ^ (n as u64) ^ 0xC002, n, k_keys),
                    _ => gen_sum_agg_stream(seed ^ (n as u64) ^ ((cfg_idx as u64) << 12), n, k_keys),
                };

                let (st_mem, meta_mem) = measure_temporal_engine(
                    1,
                    3,
                    InMemoryTemporalEngine::new,
                    |_| (None, None, None),
                    &lowered,
                    false,
                    &events,
                )?;
                let (true_count, dec_count) = assert_non_vacuous(
                    &format!("suiteC_{workload}_n{n}"),
                    &meta_mem.verdicts,
                )?;

                let (st_loc, meta_loc) = measure_temporal_engine(
                    warmup,
                    timed,
                    LocalTemporalEngine::new,
                    |e| {
                        let (h, m) = e.agg_memo_stats();
                        (Some(e.incremental_leaf_count()), Some(h), Some(m))
                    },
                    &lowered,
                    false,
                    &events,
                )?;
                let parity_loc = meta_loc.verdicts == meta_mem.verdicts;
                if !parity_loc {
                    return Err(format!("Suite C parity mismatch InMemory vs Local on {workload} n={n}"));
                }

                let (st_crv, meta_crv) = measure_temporal_engine(
                    1,
                    3,
                    || DogwoodTemporalEngine::new(false),
                    |_| (None, None, None),
                    &lowered,
                    false,
                    &events,
                )?;
                let parity_crv = meta_crv.verdicts == meta_mem.verdicts;
                if !parity_crv {
                    return Err(format!("Suite C parity mismatch InMemory vs CRV on {workload} n={n}"));
                }

                for (eng, st, meta, parity) in [
                    ("in_memory_engine", st_mem, meta_mem, true),
                    ("local_engine", st_loc, meta_loc, parity_loc),
                    ("crv_dogwood_engine", st_crv, meta_crv, parity_crv),
                ] {
                    rows.push(CorrelatedCompareRow {
                        workload: (*workload).to_string(),
                        k_keys,
                        n,
                        engine: eng.to_string(),
                        observe_median_ms: meta.observe_ms,
                        evaluate_median_ms: meta.evaluate_ms,
                        median_ms: st.median_ms,
                        iqr_ms: st.iqr_ms,
                        events_per_sec: (n as f64) / (st.median_ms / 1e3),
                        decision_count: dec_count,
                        true_count,
                        p50_us: meta.p50_us,
                        p99_us: meta.p99_us,
                        max_us: meta.max_us,
                        incremental_leaves: meta.inc_leaves,
                        agg_memo_hits: meta.memo_hits,
                        agg_memo_misses: meta.memo_misses,
                        parity_ok: parity,
                    });
                }
            }

            // Also run LocalTemporalEngine at n = 50_000 for formerly_ctx_correlated
            if *workload == "formerly_ctx_correlated" {
                let n = 50_000usize;
                let events = gen_ctx_corr_stream(seed ^ (n as u64) ^ 0xC001, n, k_keys);
                let (st_loc, meta_loc) = measure_temporal_engine(
                    warmup,
                    timed,
                    LocalTemporalEngine::new,
                    |e| {
                        let (h, m) = e.agg_memo_stats();
                        (Some(e.incremental_leaf_count()), Some(h), Some(m))
                    },
                    &lowered,
                    false,
                    &events,
                )?;
                let (true_count, dec_count) = assert_non_vacuous("formerly_ctx_correlated_n50000", &meta_loc.verdicts)?;
                rows.push(CorrelatedCompareRow {
                    workload: (*workload).to_string(),
                    k_keys,
                    n,
                    engine: "local_engine".to_string(),
                    observe_median_ms: meta_loc.observe_ms,
                    evaluate_median_ms: meta_loc.evaluate_ms,
                    median_ms: st_loc.median_ms,
                    iqr_ms: st_loc.iqr_ms,
                    events_per_sec: (n as f64) / (st_loc.median_ms / 1e3),
                    decision_count: dec_count,
                    true_count,
                    p50_us: meta_loc.p50_us,
                    p99_us: meta_loc.p99_us,
                    max_us: meta_loc.max_us,
                    incremental_leaves: meta_loc.inc_leaves,
                    agg_memo_hits: meta_loc.memo_hits,
                    agg_memo_misses: meta_loc.memo_misses,
                    parity_ok: true,
                });
            }
        }

        Ok(rows)
    }

    struct AtomicStepClock {
        now_ns: Arc<AtomicI64>,
    }

    impl Clock for AtomicStepClock {
        fn now_nanos(&self) -> i64 {
            self.now_ns.load(Ordering::SeqCst)
        }
    }

    fn event_to_builder(ev: &Event) -> EventBuilder {
        if ev.action() == "Login" {
            let ok = bool_output_true(ev);
            Event::builder("Test::Action::Login", "response")
                .principal("Test::User::\"u_0\"")
                .resource("Test::Gateway::\"gw\"")
                .field("input", "user", Value::String("u_0".to_string()))
                .field("output", "result", Value::Bool(ok))
                .request_context("input", "user", Value::String("u_0".to_string()))
        } else {
            Event::builder("Test::Action::Read", "request")
                .principal("Test::User::\"u_0\"")
                .resource("Test::Gateway::\"gw\"")
                .field("input", "user", Value::String("u_0".to_string()))
                .request_context("input", "user", Value::String("u_0".to_string()))
        }
    }

    fn run_durable_once(
        store_path: &Path,
        events: &[Event],
        durability: Durability,
    ) -> Result<(Vec<bool>, Vec<u128>, u128), String> {
        let _ = std::fs::remove_file(store_path);
        let clock_val = Arc::new(AtomicI64::new(1_700_000_000_000_000_000));
        let clock = AtomicStepClock {
            now_ns: Arc::clone(&clock_val),
        };
        let cfg = DurableConfig::new(0).with_clock(Box::new(clock));
        let mut durable = DurableTemporalEngine::open_with_config(store_path, cfg)
            .map_err(|e| format!("durable open: {e}"))?;
        durable
            .install(
                FORMERLY_UNPINNED_POLICY,
                ACTION_SCHEMA_BENCH,
                Some(UNPINNED_EVENT_SCHEMA),
                None,
            )
            .map_err(|e| format!("durable install: {e}"))?;
        durable
            .set_durability(durability)
            .map_err(|e| format!("durable set_durability: {e}"))?;

        let builders: Vec<EventBuilder> = events.iter().map(event_to_builder).collect();
        let mut verdicts = Vec::with_capacity(events.len());
        let mut dec_ns = Vec::with_capacity(events.len());

        let t0 = Instant::now();
        for b in builders {
            clock_val.fetch_add(1_000_000_000, Ordering::SeqCst);
            let ti = Instant::now();
            let sub = durable
                .submit(b)
                .map_err(|e| format!("durable submit: {e}"))?;
            if let Outcome::Decision(resp) = sub.outcome {
                dec_ns.push(ti.elapsed().as_nanos());
                verdicts.push(resp.allowed());
            }
        }
        durable.flush().map_err(|e| format!("durable flush: {e}"))?;
        let elapsed_ns = t0.elapsed().as_nanos();
        drop(durable);
        let _ = std::fs::remove_file(store_path);
        Ok((verdicts, dec_ns, elapsed_ns))
    }

    fn run_suite_d_durable(seed: u64) -> Result<Vec<DurableCompareRow>, String> {
        let lowered = lower_validated(FORMERLY_UNPINNED_POLICY, ACTION_SCHEMA_BENCH, false)?;
        let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(100));
        let mut rows = Vec::new();
        let pid = std::process::id();

        // Check n=200 (EveryEvent fsync vs baselines) and n=1000 (Periodic 100 vs baselines)
        let n200 = 200usize;
        let events200 = gen_formerly_stream(seed ^ 0xD200, n200, 1);
        let ref200 = run_crv_event_adapter(&events200, &iv, false, false);
        let (true200, dec200) = assert_non_vacuous("durable_n200", &ref200)?;

        // Durable EveryEvent (1 warmup, 3 timed)
        {
            let store = std::env::temp_dir().join(format!("crv_bench_durable_every_{pid}.redb"));
            let (warm_v, _, _) = run_durable_once(&store, &events200, Durability::EveryEvent)?;
            let mut parity = warm_v == ref200;
            let mut samples = Vec::new();
            let mut last_dec_ns = Vec::new();
            for _ in 0..3 {
                let (v, dns, el) = run_durable_once(&store, &events200, Durability::EveryEvent)?;
                samples.push(el);
                parity &= v == ref200;
                last_dec_ns = dns;
            }
            if !parity {
                return Err("Suite D EveryEvent parity mismatch".to_string());
            }
            let st = compute_timing_stats(1, &samples);
            let tails = compute_latency_tails(&last_dec_ns);
            rows.push(DurableCompareRow {
                workload: "formerly_unpinned".to_string(),
                n: n200,
                engine: "durable_engine_every_event".to_string(),
                durability_mode: "EveryEvent(fsync)".to_string(),
                median_ms: st.median_ms,
                iqr_ms: st.iqr_ms,
                min_ms: st.min_ms,
                max_ms: st.max_ms,
                events_per_sec: (n200 as f64) / (st.median_ms / 1e3),
                decision_count: dec200,
                true_count: true200,
                p50_us: tails.p50_ns / 1e3,
                p99_us: tails.p99_ns / 1e3,
                max_us: tails.max_ns / 1e3,
                parity_ok: parity,
            });
        }

        // Durable Periodic on n=200 as well for direct same-N comparison
        {
            let store = std::env::temp_dir().join(format!("crv_bench_durable_p200_{pid}.redb"));
            let mode = Durability::Periodic {
                max_events: 100,
                max_interval: Duration::from_secs(600),
            };
            let (warm_v, _, _) = run_durable_once(&store, &events200, mode)?;
            let mut parity = warm_v == ref200;
            let mut samples = Vec::new();
            let mut last_dec_ns = Vec::new();
            for _ in 0..5 {
                let (v, dns, el) = run_durable_once(&store, &events200, mode)?;
                samples.push(el);
                parity &= v == ref200;
                last_dec_ns = dns;
            }
            if !parity {
                return Err("Suite D Periodic n=200 parity mismatch".to_string());
            }
            let st = compute_timing_stats(1, &samples);
            let tails = compute_latency_tails(&last_dec_ns);
            rows.push(DurableCompareRow {
                workload: "formerly_unpinned".to_string(),
                n: n200,
                engine: "durable_engine_periodic_100".to_string(),
                durability_mode: "Periodic(100)".to_string(),
                median_ms: st.median_ms,
                iqr_ms: st.iqr_ms,
                min_ms: st.min_ms,
                max_ms: st.max_ms,
                events_per_sec: (n200 as f64) / (st.median_ms / 1e3),
                decision_count: dec200,
                true_count: true200,
                p50_us: tails.p50_ns / 1e3,
                p99_us: tails.p99_ns / 1e3,
                max_us: tails.max_ns / 1e3,
                parity_ok: parity,
            });
        }

        for (eng_name, is_mem) in [("local_authorizer_mem", false), ("in_memory_authorizer_mem", true)] {
            let (st, v, p50, p99, max_us) = if is_mem {
                measure_authorizer(3, 7, InMemoryTemporalEngine::new, &lowered, false, &events200)?
            } else {
                measure_authorizer(3, 7, LocalTemporalEngine::new, &lowered, false, &events200)?
            };
            let parity = v == ref200;
            if !parity {
                return Err(format!("Suite D parity mismatch on {eng_name} n=200"));
            }
            rows.push(DurableCompareRow {
                workload: "formerly_unpinned".to_string(),
                n: n200,
                engine: eng_name.to_string(),
                durability_mode: "InMemory".to_string(),
                median_ms: st.median_ms,
                iqr_ms: st.iqr_ms,
                min_ms: st.min_ms,
                max_ms: st.max_ms,
                events_per_sec: (n200 as f64) / (st.median_ms / 1e3),
                decision_count: dec200,
                true_count: true200,
                p50_us: p50,
                p99_us: p99,
                max_us,
                parity_ok: parity,
            });
        }

        // n=1_000 Periodic(100) vs InMemory baselines
        let n1000 = 1_000usize;
        let events1000 = gen_formerly_stream(seed ^ 0xD1000, n1000, 1);
        let ref1000 = run_crv_event_adapter(&events1000, &iv, false, false);
        let (true1000, dec1000) = assert_non_vacuous("durable_n1000", &ref1000)?;
        {
            let store = std::env::temp_dir().join(format!("crv_bench_durable_p1000_{pid}.redb"));
            let mode = Durability::Periodic {
                max_events: 100,
                max_interval: Duration::from_secs(600),
            };
            let (warm_v, _, _) = run_durable_once(&store, &events1000, mode)?;
            let mut parity = warm_v == ref1000;
            let mut samples = Vec::new();
            let mut last_dec_ns = Vec::new();
            for _ in 0..5 {
                let (v, dns, el) = run_durable_once(&store, &events1000, mode)?;
                samples.push(el);
                parity &= v == ref1000;
                last_dec_ns = dns;
            }
            if !parity {
                return Err("Suite D Periodic n=1000 parity mismatch".to_string());
            }
            let st = compute_timing_stats(1, &samples);
            let tails = compute_latency_tails(&last_dec_ns);
            rows.push(DurableCompareRow {
                workload: "formerly_unpinned".to_string(),
                n: n1000,
                engine: "durable_engine_periodic_100".to_string(),
                durability_mode: "Periodic(100)".to_string(),
                median_ms: st.median_ms,
                iqr_ms: st.iqr_ms,
                min_ms: st.min_ms,
                max_ms: st.max_ms,
                events_per_sec: (n1000 as f64) / (st.median_ms / 1e3),
                decision_count: dec1000,
                true_count: true1000,
                p50_us: tails.p50_ns / 1e3,
                p99_us: tails.p99_ns / 1e3,
                max_us: tails.max_ns / 1e3,
                parity_ok: parity,
            });
        }
        for (eng_name, is_mem) in [("local_authorizer_mem", false), ("in_memory_authorizer_mem", true)] {
            let (st, v, p50, p99, max_us) = if is_mem {
                measure_authorizer(3, 7, InMemoryTemporalEngine::new, &lowered, false, &events1000)?
            } else {
                measure_authorizer(3, 7, LocalTemporalEngine::new, &lowered, false, &events1000)?
            };
            let parity = v == ref1000;
            if !parity {
                return Err(format!("Suite D parity mismatch on {eng_name} n=1000"));
            }
            rows.push(DurableCompareRow {
                workload: "formerly_unpinned".to_string(),
                n: n1000,
                engine: eng_name.to_string(),
                durability_mode: "InMemory".to_string(),
                median_ms: st.median_ms,
                iqr_ms: st.iqr_ms,
                min_ms: st.min_ms,
                max_ms: st.max_ms,
                events_per_sec: (n1000 as f64) / (st.median_ms / 1e3),
                decision_count: dec1000,
                true_count: true1000,
                p50_us: p50,
                p99_us: p99,
                max_us,
                parity_ok: parity,
            });
        }

        // CRV SingleAnchor event baseline at n=200 and n=1000 for reference
        for (n_val, evs, ref_v, t_c, d_c) in [
            (n200, &events200, &ref200, true200, dec200),
            (n1000, &events1000, &ref1000, true1000, dec1000),
        ] {
            let (out, st) = measure_simple_fn(3, 7, || run_crv_event_adapter(evs, &iv, false, false))?;
            let mut dec_ns = Vec::with_capacity(d_c);
            let mut sa = SingleAnchor::new(iv.clone()).unwrap();
            for ev in evs {
                let t0 = Instant::now();
                let ans = sa.step(
                    ExactRat::from_i64(ev.timestamp()),
                    true,
                    ev.action() == "Login" && ev.kind() == "response" && bool_output_true(ev),
                );
                let dt = t0.elapsed().as_nanos();
                if is_read_decision(ev) {
                    dec_ns.push(dt);
                }
                std::hint::black_box(ans);
            }
            let tails = compute_latency_tails(&dec_ns);
            rows.push(DurableCompareRow {
                workload: "formerly_unpinned".to_string(),
                n: n_val,
                engine: "crv_single_anchor_on_events".to_string(),
                durability_mode: "InMemory(NoCedar)".to_string(),
                median_ms: st.median_ms,
                iqr_ms: st.iqr_ms,
                min_ms: st.min_ms,
                max_ms: st.max_ms,
                events_per_sec: (n_val as f64) / (st.median_ms / 1e3),
                decision_count: d_c,
                true_count: t_c,
                p50_us: tails.p50_ns / 1e3,
                p99_us: tails.p99_ns / 1e3,
                max_us: tails.max_ns / 1e3,
                parity_ok: &out == ref_v,
            });
        }

        Ok(rows)
    }

    const RSS_ACTION_SCHEMA: &str = r#"
namespace Test {
  type LoginInput = { user: String, payload: String };
  type LoginOutput = { result: Bool };
  type ReadInput = { user: String, payload: String };
  entity Gateway;
  entity User;
  action "Login" appliesTo {
    principal: [User], resource: [Gateway],
    context: { input: LoginInput, output: LoginOutput }
  };
  action "Read" appliesTo {
    principal: [User], resource: [Gateway],
    context: { input: ReadInput }
  };
}
"#;

    fn make_rss_event(i: usize) -> Event {
        let ts = (i + 1) as i64;
        let payload = format!(
            "payload-{i:08}-xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"
        );
        let cycle = i % 260;
        if cycle < 110 && i % 4 == 0 {
            Event::builder("Test::Action::Login", "response")
                .timestamp(ts)
                .principal("Test::User::\"u_0\"")
                .resource("Test::Gateway::\"gw\"")
                .field("input", "user", Value::String("u_0".to_string()))
                .field("input", "payload", Value::String(payload))
                .field("output", "result", Value::Bool(i % 40 != 0))
                .request_context("input", "user", Value::String("u_0".to_string()))
                .build()
        } else {
            Event::builder("Test::Action::Read", "request")
                .timestamp(ts)
                .principal("Test::User::\"u_0\"")
                .resource("Test::Gateway::\"gw\"")
                .field("input", "user", Value::String("u_0".to_string()))
                .field("input", "payload", Value::String(payload))
                .request_context("input", "user", Value::String("u_0".to_string()))
                .build()
        }
    }

    pub fn run_dogwood_rss_worker_impl(
        engine_name: &str,
        n: usize,
        window: i64,
    ) -> Result<DogwoodRssWorkerResult, String> {
        if n == 0 {
            return Err("dogwood-rss-worker: `n` must be > 0".to_string());
        }
        if window <= 0 {
            return Err("dogwood-rss-worker: `window` must be > 0".to_string());
        }
        i64::try_from(n)
            .map_err(|_| format!("dogwood-rss-worker: `n={n}` overflows i64 bounds"))?;
        let policy_src = format!(
            r#"
permit (principal, action == Test::Action::"Read", resource)
when temporal {{
    formerly within {window}s
        Test::Action::"Login"::response{{ output.result: true }}
}};
"#
        );
        let lowered = lower_validated(&policy_src, RSS_ACTION_SCHEMA, false)?;

        let mut decision_count = 0usize;
        let mut true_count = 0usize;
        let t0 = Instant::now();

        match engine_name {
            "in-memory" => {
                let mut eng = InMemoryTemporalEngine::new();
                prepare_temporal_engine(&mut eng, &lowered, false)?;
                for i in 0..n {
                    let ev = make_rss_event(i);
                    eng.observe(&ev);
                    if is_read_decision(&ev) {
                        decision_count += 1;
                        let b = eng.evaluate().map_err(|e| format!("rss mem eval: {e}"))?;
                        if single_leaf_verdict(&b)? {
                            true_count += 1;
                        }
                    }
                }
            }
            "local" => {
                let mut eng = LocalTemporalEngine::new();
                prepare_temporal_engine(&mut eng, &lowered, false)?;
                for i in 0..n {
                    let ev = make_rss_event(i);
                    eng.observe(&ev);
                    if is_read_decision(&ev) {
                        decision_count += 1;
                        let b = eng.evaluate().map_err(|e| format!("rss loc eval: {e}"))?;
                        if single_leaf_verdict(&b)? {
                            true_count += 1;
                        }
                    }
                }
            }
            "crv-dogwood" => {
                let mut eng = DogwoodTemporalEngine::new(false);
                prepare_temporal_engine(&mut eng, &lowered, false)?;
                for i in 0..n {
                    let ev = make_rss_event(i);
                    eng.observe(&ev);
                    if is_read_decision(&ev) {
                        decision_count += 1;
                        let b = eng.evaluate().map_err(|e| format!("rss crv eval: {e}"))?;
                        if single_leaf_verdict(&b)? {
                            true_count += 1;
                        }
                    }
                }
            }
            "crv-window-evict" => {
                let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(window));
                let max_horizon = ExactRat::from_i64(window);
                let mut wb = WindowBuffer::new();
                let mut payloads: VecDeque<String> = VecDeque::new();
                let mut sa = SingleAnchor::new(iv).unwrap();
                for i in 0..n {
                    let ev = make_rss_event(i);
                    let now_ts = ExactRat::from_i64(ev.timestamp());
                    let p_str = match ev.field("input", "payload") {
                        Some(Value::String(s)) => s.clone(),
                        _ => String::new(),
                    };
                    wb.push(now_ts.clone(), i);
                    payloads.push_back(p_str);
                    if i % 64 == 0 {
                        let cutoff = now_ts.sub(&max_horizon);
                        let dropped = wb.evict(&cutoff, &now_ts, &max_horizon);
                        for _ in 0..dropped {
                            payloads.pop_front();
                        }
                    }
                    let eta = ev.action() == "Login"
                        && ev.kind() == "response"
                        && bool_output_true(&ev);
                    let ans = sa.step(now_ts, true, eta);
                    if is_read_decision(&ev) {
                        decision_count += 1;
                        if ans {
                            true_count += 1;
                        }
                    }
                }
                std::hint::black_box(&payloads);
            }
            other => return Err(format!("unknown rss engine `{other}`")),
        }

        let elapsed_ms = t0.elapsed().as_secs_f64() * 1e3;
        let mem = read_proc_status_kib();
        Ok(DogwoodRssWorkerResult {
            engine: engine_name.to_string(),
            n,
            window,
            elapsed_ms,
            decision_count,
            true_count,
            vm_rss_kib: mem.vm_rss_kib,
            vm_hwm_kib: mem.vm_hwm_kib,
            parity_ok: decision_count > 0 && true_count > 0 && true_count < decision_count,
        })
    }

    fn decode_dogwood_rss_worker_result(stdout: &[u8]) -> Result<DogwoodRssWorkerResult, String> {
        use crv_core::iter_json::IterJsonValue;
        let raw = std::str::from_utf8(stdout).map_err(|e| format!("utf8: {e}"))?;
        let v = IterJsonValue::parse_unique(raw, "DogwoodRssWorkerResult")?;
        let req_str = |k: &str| {
            v.get(k)
                .and_then(IterJsonValue::as_str)
                .map(str::to_string)
                .ok_or_else(|| format!("DogwoodRssWorkerResult: missing string `{k}`"))
        };
        let req_usize = |k: &str| {
            let n = v
                .get(k)
                .and_then(IterJsonValue::as_u64)
                .ok_or_else(|| format!("DogwoodRssWorkerResult: missing u64 `{k}`"))?;
            usize::try_from(n)
                .map_err(|_| format!("DogwoodRssWorkerResult: `{k}` overflows usize"))
        };
        let req_i64 = |k: &str| {
            v.get(k)
                .and_then(IterJsonValue::as_i64)
                .ok_or_else(|| format!("DogwoodRssWorkerResult: missing i64 `{k}`"))
        };
        let req_u64 = |k: &str| {
            v.get(k)
                .and_then(IterJsonValue::as_u64)
                .ok_or_else(|| format!("DogwoodRssWorkerResult: missing u64 `{k}`"))
        };
        let req_f64 = |k: &str| {
            v.get(k)
                .and_then(IterJsonValue::as_f64)
                .ok_or_else(|| format!("DogwoodRssWorkerResult: missing f64 `{k}`"))
        };
        let req_bool = |k: &str| {
            v.get(k)
                .and_then(IterJsonValue::as_bool)
                .ok_or_else(|| format!("DogwoodRssWorkerResult: missing bool `{k}`"))
        };
        Ok(DogwoodRssWorkerResult {
            engine: req_str("engine")?,
            n: req_usize("n")?,
            window: req_i64("window")?,
            elapsed_ms: req_f64("elapsed_ms")?,
            decision_count: req_usize("decision_count")?,
            true_count: req_usize("true_count")?,
            vm_rss_kib: req_u64("vm_rss_kib")?,
            vm_hwm_kib: req_u64("vm_hwm_kib")?,
            parity_ok: req_bool("parity_ok")?,
        })
    }

    fn run_suite_e_rss() -> Result<Vec<DogwoodRssWorkerResult>, String> {
        let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
        let mut results = Vec::new();
        for eng in ["in-memory", "local", "crv-dogwood", "crv-window-evict"] {
            let out = Command::new(&exe)
                .args([
                    "dogwood-rss-worker",
                    "--engine",
                    eng,
                    "--n",
                    "20000",
                    "--window",
                    "100",
                ])
                .output()
                .map_err(|e| format!("spawn dogwood-rss-worker {eng}: {e}"))?;
            if !out.status.success() {
                return Err(format!(
                    "dogwood-rss-worker {eng} failed: {}",
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            let row = decode_dogwood_rss_worker_result(&out.stdout)
                .map_err(|e| format!("parse dogwood-rss-worker {eng}: {e}"))?;
            results.push(row);
        }
        let exp_dec = results[0].decision_count;
        let exp_true = results[0].true_count;
        for row in &mut results {
            row.parity_ok &= row.decision_count == exp_dec && row.true_count == exp_true;
            if !row.parity_ok {
                return Err(format!(
                    "Suite E RSS verdict parity mismatch for `{}`: ({}, {}) vs ({exp_true}, {exp_dec})",
                    row.engine, row.true_count, row.decision_count
                ));
            }
        }
        Ok(results)
    }

    pub fn run_dogwood_compare_impl(
        repo_root: &Path,
        out_dir: &Path,
        provenance: &Provenance,
        seed: u64,
    ) -> Result<DogwoodCompareReport, String> {
        let pool16 = rayon::ThreadPoolBuilder::new()
            .num_threads(16)
            .build()
            .map_err(|e| format!("build 16-thread pool: {e}"))?;

        let parity_rows = run_suite_a_parity()?;
        let (streaming_rows, authorizer_rows) = run_suite_b_streaming(seed, &pool16)?;
        let correlated_rows = run_suite_c_correlated(seed)?;
        let durable_rows = run_suite_d_durable(seed)?;
        let rss_rows = run_suite_e_rss()?;

        let all_passed = parity_rows.iter().all(|r| r.all_matched)
            && streaming_rows.iter().all(|r| r.parity_ok)
            && authorizer_rows.iter().all(|r| r.parity_ok)
            && correlated_rows.iter().all(|r| r.parity_ok)
            && durable_rows.iter().all(|r| r.parity_ok)
            && rss_rows.iter().all(|r| r.parity_ok);

        let local_rev = Command::new("git")
            .args(["rev-parse", "HEAD"])
            .current_dir(repo_root.join("dependency/dogwood-local-engine"))
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "unknown".to_string());

        let report = DogwoodCompareReport {
            provenance: provenance.clone(),
            dogwood_language_version: "1.2.1 (patched from dogwood/)".to_string(),
            dogwood_local_engine_version: "1.2.0".to_string(),
            dogwood_local_engine_git_rev: local_rev,
            parity_rows,
            streaming_rows,
            authorizer_rows,
            correlated_rows,
            durable_rows,
            rss_rows,
            all_passed,
        };

        write_json_pretty(&out_dir.join("dogwood_compare.json"), &report)?;

        write_csv_with_provenance(
            &out_dir.join("dogwood_parity.csv"),
            provenance,
            &[
                "id",
                "partition_enabled",
                "steps_checked",
                "in_memory_vs_local_matched",
                "in_memory_vs_crv_matched",
                "local_incremental_leaves",
                "all_matched",
            ],
            &report
                .parity_rows
                .iter()
                .map(|r| {
                    vec![
                        r.id.clone(),
                        r.partition_enabled.to_string(),
                        r.steps_checked.to_string(),
                        r.in_memory_vs_local_matched.to_string(),
                        r.in_memory_vs_crv_matched.to_string(),
                        r.local_incremental_leaves.to_string(),
                        r.all_matched.to_string(),
                    ]
                })
                .collect::<Vec<_>>(),
        )?;

        let all_stream: Vec<&StreamingCompareRow> = report
            .streaming_rows
            .iter()
            .chain(report.authorizer_rows.iter())
            .collect();
        write_csv_with_provenance(
            &out_dir.join("dogwood_streaming.csv"),
            provenance,
            &[
                "workload",
                "k_partitions",
                "n",
                "engine",
                "layer",
                "observe_median_ms",
                "evaluate_median_ms",
                "median_ms",
                "iqr_ms",
                "events_per_sec",
                "decision_count",
                "true_count",
                "p50_us",
                "p99_us",
                "max_us",
                "incremental_leaves",
                "parity_ok",
            ],
            &all_stream
                .iter()
                .map(|r| {
                    vec![
                        r.workload.clone(),
                        r.k_partitions.to_string(),
                        r.n.to_string(),
                        r.engine.clone(),
                        r.layer.clone(),
                        format!("{:.4}", r.observe_median_ms),
                        format!("{:.4}", r.evaluate_median_ms),
                        format!("{:.4}", r.median_ms),
                        format!("{:.4}", r.iqr_ms),
                        format!("{:.1}", r.events_per_sec),
                        r.decision_count.to_string(),
                        r.true_count.to_string(),
                        format!("{:.3}", r.p50_us),
                        format!("{:.3}", r.p99_us),
                        format!("{:.3}", r.max_us),
                        r.incremental_leaves.map_or_else(|| "-".to_string(), |v| v.to_string()),
                        r.parity_ok.to_string(),
                    ]
                })
                .collect::<Vec<_>>(),
        )?;

        write_csv_with_provenance(
            &out_dir.join("dogwood_correlated.csv"),
            provenance,
            &[
                "workload",
                "k_keys",
                "n",
                "engine",
                "observe_median_ms",
                "evaluate_median_ms",
                "median_ms",
                "iqr_ms",
                "events_per_sec",
                "decision_count",
                "true_count",
                "p50_us",
                "p99_us",
                "max_us",
                "incremental_leaves",
                "agg_memo_hits",
                "agg_memo_misses",
                "parity_ok",
            ],
            &report
                .correlated_rows
                .iter()
                .map(|r| {
                    vec![
                        r.workload.clone(),
                        r.k_keys.to_string(),
                        r.n.to_string(),
                        r.engine.clone(),
                        format!("{:.4}", r.observe_median_ms),
                        format!("{:.4}", r.evaluate_median_ms),
                        format!("{:.4}", r.median_ms),
                        format!("{:.4}", r.iqr_ms),
                        format!("{:.1}", r.events_per_sec),
                        r.decision_count.to_string(),
                        r.true_count.to_string(),
                        format!("{:.3}", r.p50_us),
                        format!("{:.3}", r.p99_us),
                        format!("{:.3}", r.max_us),
                        r.incremental_leaves.map_or_else(|| "-".to_string(), |v| v.to_string()),
                        r.agg_memo_hits.map_or_else(|| "-".to_string(), |v| v.to_string()),
                        r.agg_memo_misses.map_or_else(|| "-".to_string(), |v| v.to_string()),
                        r.parity_ok.to_string(),
                    ]
                })
                .collect::<Vec<_>>(),
        )?;

        write_csv_with_provenance(
            &out_dir.join("dogwood_durable.csv"),
            provenance,
            &[
                "workload",
                "n",
                "engine",
                "durability_mode",
                "median_ms",
                "iqr_ms",
                "events_per_sec",
                "decision_count",
                "true_count",
                "p50_us",
                "p99_us",
                "max_us",
                "parity_ok",
            ],
            &report
                .durable_rows
                .iter()
                .map(|r| {
                    vec![
                        r.workload.clone(),
                        r.n.to_string(),
                        r.engine.clone(),
                        r.durability_mode.clone(),
                        format!("{:.4}", r.median_ms),
                        format!("{:.4}", r.iqr_ms),
                        format!("{:.1}", r.events_per_sec),
                        r.decision_count.to_string(),
                        r.true_count.to_string(),
                        format!("{:.3}", r.p50_us),
                        format!("{:.3}", r.p99_us),
                        format!("{:.3}", r.max_us),
                        r.parity_ok.to_string(),
                    ]
                })
                .collect::<Vec<_>>(),
        )?;

        write_csv_with_provenance(
            &out_dir.join("dogwood_rss.csv"),
            provenance,
            &[
                "engine",
                "n",
                "window",
                "elapsed_ms",
                "decision_count",
                "true_count",
                "vm_rss_kib",
                "vm_hwm_kib",
                "parity_ok",
            ],
            &report
                .rss_rows
                .iter()
                .map(|r| {
                    vec![
                        r.engine.clone(),
                        r.n.to_string(),
                        r.window.to_string(),
                        format!("{:.3}", r.elapsed_ms),
                        r.decision_count.to_string(),
                        r.true_count.to_string(),
                        r.vm_rss_kib.to_string(),
                        r.vm_hwm_kib.to_string(),
                        r.parity_ok.to_string(),
                    ]
                })
                .collect::<Vec<_>>(),
        )?;

        if !report.all_passed {
            return Err("dogwood_compare parity gate failed".to_string());
        }
        Ok(report)
    }
}

#[cfg(feature = "dogwood-local")]
pub fn run_dogwood_compare(
    repo_root: &Path,
    out_dir: &Path,
    provenance: &Provenance,
    seed: u64,
) -> Result<DogwoodCompareReport, String> {
    enabled::run_dogwood_compare_impl(repo_root, out_dir, provenance, seed)
}

#[cfg(feature = "dogwood-local")]
pub fn run_dogwood_rss_worker(
    engine: &str,
    n: usize,
    window: i64,
) -> Result<DogwoodRssWorkerResult, String> {
    enabled::run_dogwood_rss_worker_impl(engine, n, window)
}
