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
        Decision, Event, EventBuilder, InMemoryTemporalEngine, LoweredPolicySet, Rejection,
        TemporalBindings, TemporalEngine, UNPINNED_EVENT_SCHEMA, Validator, Value,
    };
    use dogwood_local_engine::{
        Clock, Durability, DurableConfig, DurableTemporalEngine, LocalTemporalEngine, Outcome,
    };

    use super::{
        CorrelatedCompareRow, DogwoodCompareReport, DogwoodRssWorkerResult, DurableCompareRow,
        ParityCompareRow, StreamingCompareRow,
    };
    use crate::dogwood_oracle::fixtures::{
        P1Fixture, build_authorizer, lower_policy, p1_1_fixture, p1_2_fixture, p1_3_fixture,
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
        let lowered = lower_policy(policy_src, action_schema_src, pinned)?;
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

    fn measure_loop<T, F: FnMut() -> Result<(Vec<bool>, T, u128), String>>(
        warmup: usize,
        timed: usize,
        label: &str,
        mut run_once: F,
    ) -> Result<(TimingStats, Vec<bool>, T), String> {
        let mut baseline: Option<Vec<bool>> = None;
        let mut check_drift = |v: &[bool], phase: &str| -> Result<(), String> {
            match &baseline {
                Some(exp) if v != exp.as_slice() => {
                    Err(format!("{label} {phase} iteration verdict drift"))
                }
                None => {
                    baseline = Some(v.to_vec());
                    Ok(())
                }
                _ => Ok(()),
            }
        };
        for _ in 0..warmup {
            let (v, extra, _) = std::hint::black_box(run_once()?);
            check_drift(&v, "warmup")?;
            std::hint::black_box(extra);
        }
        let mut samples = Vec::with_capacity(timed);
        let mut last = None;
        for _ in 0..timed {
            let (v, extra, elapsed_ns) = run_once()?;
            samples.push(elapsed_ns);
            check_drift(&v, "timed")?;
            last = Some((v, extra));
        }
        let (last_v, last_extra) =
            last.ok_or_else(|| format!("{label} requires timed > 0"))?;
        Ok((compute_timing_stats(warmup, &samples), last_v, last_extra))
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
        let (stats, last_verdicts, ()) =
            measure_loop(warmup, timed, "measure_temporal_engine", || {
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
                Ok((verdicts, (), t0.elapsed().as_nanos()))
            })?;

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
        let (stats, last_verdicts, last_dec_ns) =
            measure_loop(warmup, timed, "measure_authorizer", || {
                let mut auth = build_authorizer(lowered.clone(), partitioned, mk_engine())?;
                let mut verdicts = Vec::with_capacity(events.len());
                let mut dec_ns = Vec::with_capacity(events.len());
                let t0 = Instant::now();
                for ev in events {
                    let ti = Instant::now();
                    if let Some(resp) = auth.submit(ev).map_err(|e| format!("submit: {e:?}"))? {
                        dec_ns.push(ti.elapsed().as_nanos());
                        verdicts.push(resp.decision() == Decision::Allow);
                    }
                }
                Ok((verdicts, dec_ns, t0.elapsed().as_nanos()))
            })?;
        let tails = compute_latency_tails(&last_dec_ns);
        Ok((
            stats,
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

    fn local_incremental_leaves(
        lowered: &LoweredPolicySet,
        partitioned: bool,
    ) -> Result<usize, String> {
        let mut diag_loc = LocalTemporalEngine::new();
        let leaves: Vec<_> = if partitioned {
            diag_loc.set_partition_keys(lowered.partition_keys());
            lowered.nonrelativized_temporal_fields().cloned().collect()
        } else {
            lowered.temporal_fields().cloned().collect()
        };
        let sigs: Vec<_> = lowered.event_signatures().collect();
        diag_loc
            .prepare(&leaves, lowered.cedar_schema(), &sigs)
            .map_err(|e| format!("diag prepare: {e:?}"))?;
        Ok(diag_loc.incremental_leaf_count())
    }

    fn run_parity_case(
        id: &str,
        description: &str,
        lowered: LoweredPolicySet,
        partitioned: bool,
        events: &[Event],
        expected: &[Option<Decision>],
        check_crv_ooo: bool,
    ) -> Result<ParityCompareRow, String> {
        let inc_leaves = local_incremental_leaves(&lowered, partitioned)?;
        let mut a_mem =
            build_authorizer(lowered.clone(), partitioned, InMemoryTemporalEngine::new())?;
        let mut a_loc =
            build_authorizer(lowered.clone(), partitioned, LocalTemporalEngine::new())?;
        let mut a_crv =
            build_authorizer(lowered, partitioned, DogwoodTemporalEngine::new(partitioned))?;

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
        let crv_ooo_ok = if check_crv_ooo {
            // Out-of-order rejection check on crv_dogwood (Nonconforming history fails before mutation)
            matches!(
                a_crv.submit(&ev_login(50, "u_0", true)),
                Err(Rejection::Nonconforming { .. })
            )
        } else {
            true
        };
        let n = events.len();
        Ok(ParityCompareRow {
            id: id.to_string(),
            description: description.to_string(),
            partition_enabled: partitioned,
            steps_checked: n,
            in_memory_vs_local_matched: m_loc,
            in_memory_vs_crv_matched: m_crv,
            local_incremental_leaves: inc_leaves,
            all_matched: m_loc == n && m_crv == n && crv_ooo_ok,
        })
    }

    fn run_parity_fixture(
        id: &str,
        description: &str,
        fix: P1Fixture,
    ) -> Result<ParityCompareRow, String> {
        let expected: Vec<Option<Decision>> = fix.expected.into_iter().map(Some).collect();
        run_parity_case(
            id,
            description,
            fix.lowered,
            fix.partition_enabled,
            &fix.events,
            &expected,
            false,
        )
    }

    fn run_suite_a_parity() -> Result<Vec<ParityCompareRow>, String> {
        let mut rows = vec![
            run_parity_fixture(
                "P1.1-pinned",
                "Pinned multi-principal Auth -> Tool (formerly + previous, Bob isolated)",
                p1_1_fixture(40)?,
            )?,
            run_parity_fixture(
                "P1.2-unpinned-agg",
                "Unpinned i128 sum clamp and (amount) vs (amount, tp) dedup counts",
                p1_2_fixture()?,
            )?,
            run_parity_fixture(
                "P1.3-retail",
                "tau-bench retail confirmation + response correlation + decimal canonicalization",
                p1_3_fixture()?,
            )?,
        ];

        // P1.4 Unpinned since boundary + rejection semantics
        let p1_4_policy = r#"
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
        let p1_4_lowered = lower_validated(p1_4_policy, ACTION_SCHEMA_BENCH, false)?;
        let p1_4_events = [
            ev_read(5, "u_0"),          // Deny (no login)
            ev_login(10, "u_0", true),  // None (history)
            ev_read(70, "u_0"),         // Allow (dt = 60 inclusive)
            ev_read(71, "u_0"),         // Deny (dt = 61 expired)
            ev_login(80, "u_0", true),  // None
            ev_logout(85, "u_0", true), // None (clears since)
            ev_read(90, "u_0"),         // Deny (since cleared by logout, even though formerly holds)
            ev_login(95, "u_0", true),  // None
            ev_read(110, "u_0"),        // Allow (re-anchored at 95, dt = 15)
        ];
        let p1_4_expected = [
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
        rows.push(run_parity_case(
            "P1.4-since-boundary",
            "Closed [0,60s] boundary + Logout guard reset + CRV out-of-order rejection",
            p1_4_lowered,
            false,
            &p1_4_events,
            &p1_4_expected,
            true,
        )?);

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
    fn make_streaming_row(
        workload: &str,
        k_partitions: usize,
        n: usize,
        engine: &str,
        layer: &str,
        observe_median_ms: f64,
        evaluate_median_ms: f64,
        st: &TimingStats,
        decision_count: usize,
        true_count: usize,
        p50_us: f64,
        p99_us: f64,
        max_us: f64,
        incremental_leaves: Option<usize>,
        agg_memo_hits: Option<u64>,
        agg_memo_misses: Option<u64>,
        parity_ok: bool,
        note: &str,
    ) -> StreamingCompareRow {
        StreamingCompareRow {
            workload: workload.to_string(),
            k_partitions,
            n,
            engine: engine.to_string(),
            layer: layer.to_string(),
            observe_median_ms,
            evaluate_median_ms,
            median_ms: st.median_ms,
            iqr_ms: st.iqr_ms,
            min_ms: st.min_ms,
            max_ms: st.max_ms,
            events_per_sec: (n as f64) / (st.median_ms / 1e3),
            decision_count,
            true_count,
            p50_us,
            p99_us,
            max_us,
            incremental_leaves,
            agg_memo_hits,
            agg_memo_misses,
            parity_ok,
            note: note.to_string(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn make_correlated_row(
        workload: &str,
        k_keys: usize,
        n: usize,
        engine: &str,
        st: &TimingStats,
        meta: &BenchRunMeta,
        decision_count: usize,
        true_count: usize,
        parity_ok: bool,
    ) -> CorrelatedCompareRow {
        CorrelatedCompareRow {
            workload: workload.to_string(),
            k_keys,
            n,
            engine: engine.to_string(),
            observe_median_ms: meta.observe_ms,
            evaluate_median_ms: meta.evaluate_ms,
            median_ms: st.median_ms,
            iqr_ms: st.iqr_ms,
            events_per_sec: (n as f64) / (st.median_ms / 1e3),
            decision_count,
            true_count,
            p50_us: meta.p50_us,
            p99_us: meta.p99_us,
            max_us: meta.max_us,
            incremental_leaves: meta.inc_leaves,
            agg_memo_hits: meta.memo_hits,
            agg_memo_misses: meta.memo_misses,
            parity_ok,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn bench_streaming_crv_online<S, Init, Step>(
        rows: &mut Vec<StreamingCompareRow>,
        workload: &str,
        k_parts: usize,
        n: usize,
        warmup: usize,
        timed: usize,
        events: &[Event],
        ref_verdicts: &[bool],
        engine: &str,
        layer: &str,
        note: &str,
        mut init: Init,
        mut step: Step,
    ) -> Result<(), String>
    where
        Init: FnMut() -> S,
        Step: FnMut(&mut S, usize, &Event) -> bool,
    {
        let dec_count = ref_verdicts.len();
        let true_count = ref_verdicts.iter().filter(|&&b| b).count();
        let (out, st) = measure_simple_fn(warmup, timed, || {
            let mut state = init();
            let mut verdicts = Vec::with_capacity(dec_count);
            for (i, ev) in events.iter().enumerate() {
                let ans = step(&mut state, i, ev);
                if is_read_decision(ev) {
                    verdicts.push(ans);
                }
            }
            verdicts
        })?;
        let mut dec_ns = Vec::with_capacity(dec_count);
        {
            let mut state = init();
            for (i, ev) in events.iter().enumerate() {
                let t0 = Instant::now();
                let ans = step(&mut state, i, ev);
                let dt = t0.elapsed().as_nanos();
                if is_read_decision(ev) {
                    dec_ns.push(dt);
                }
                std::hint::black_box(ans);
            }
        }
        let tails = compute_latency_tails(&dec_ns);
        let parity = out == ref_verdicts;
        if !parity {
            return Err(format!(
                "parity mismatch on `{workload}` K={k_parts} n={n} for {engine}"
            ));
        }
        rows.push(make_streaming_row(
            workload,
            k_parts,
            n,
            engine,
            layer,
            st.median_ms,
            0.0,
            &st,
            dec_count,
            true_count,
            tails.p50_ns / 1e3,
            tails.p99_ns / 1e3,
            tails.max_ns / 1e3,
            None,
            None,
            None,
            parity,
            note,
        ));
        Ok(())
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
        bench_streaming_crv_online(
            rows,
            workload,
            k_parts,
            n,
            warmup,
            timed,
            events,
            ref_verdicts,
            "crv_single_anchor_on_events",
            "crv_parallel_events",
            "Steps verified SingleAnchor directly on Event stream",
            || (HashMap::<String, SingleAnchor>::new(), SingleAnchor::new(iv.clone()).unwrap()),
            |(map, single), _, ev| {
                let ts = ExactRat::from_i64(ev.timestamp());
                let eta = ev.action() == "Login" && ev.kind() == "response" && bool_output_true(ev);
                let theta = !(is_since
                    && ev.action() == "Logout"
                    && ev.kind() == "response"
                    && bool_output_true(ev));
                if partitioned {
                    let p = ev.principal().unwrap_or_default();
                    map.entry(p)
                        .or_insert_with(|| SingleAnchor::new(iv.clone()).unwrap())
                        .step(ts, theta, eta)
                } else {
                    single.step(ts, theta, eta)
                }
            },
        )?;

        let (ts, theta, eta, dec_idx, part_keys, part_ids) =
            extract_core_trace(events, is_since, partitioned);
        let num_slots = if partitioned { k_parts } else { 1 };

        // 2. CRV SinceQueue core (online)
        bench_streaming_crv_online(
            rows,
            workload,
            k_parts,
            n,
            warmup,
            timed,
            events,
            ref_verdicts,
            "crv_since_queue_core",
            "crv_parallel_core",
            "Core SinceQueue::step_in_place on extracted (ts, theta, eta)",
            || vec![SinceQueue::new(iv.clone()); num_slots],
            |qs, i, _| {
                let pid = if partitioned { part_ids[i] } else { 0 };
                qs[pid].step_in_place(ts[i].clone(), theta[i], eta[i])
            },
        )?;

        // 3. CRV SingleAnchor core (online)
        bench_streaming_crv_online(
            rows,
            workload,
            k_parts,
            n,
            warmup,
            timed,
            events,
            ref_verdicts,
            "crv_single_anchor_core",
            "crv_parallel_core",
            "Core SingleAnchor::step on extracted (ts, theta, eta)",
            || vec![SingleAnchor::new(iv.clone()).unwrap(); num_slots],
            |sas, i, _| {
                let pid = if partitioned { part_ids[i] } else { 0 };
                sas[pid].step(ts[i].clone(), theta[i], eta[i])
            },
        )?;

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
            return Err(format!(
                "parity mismatch on `{workload}` K={k_parts} n={n} for crv_parallel_since_16t"
            ));
        }
        rows.push(make_streaming_row(
            workload,
            k_parts,
            n,
            "crv_parallel_since_16t",
            "crv_parallel_core",
            st_par.median_ms,
            0.0,
            &st_par,
            dec_count,
            true_count,
            0.0,
            0.0,
            0.0,
            None,
            None,
            None,
            parity_par,
            "Offline 16T parallel MergeRank / partitioned dual scan",
        ));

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

        let configs: [(&str, &str, bool, bool, usize); 5] = [
            ("formerly_unpinned", FORMERLY_UNPINNED_POLICY, false, false, 1),
            ("since_unpinned", SINCE_UNPINNED_POLICY, true, false, 1),
            ("formerly_pinned_K1", FORMERLY_PINNED_POLICY, false, true, 1),
            ("formerly_pinned_K16", FORMERLY_PINNED_POLICY, false, true, 16),
            ("formerly_pinned_K256", FORMERLY_PINNED_POLICY, false, true, 256),
        ];

        for (idx_cfg, &(workload, policy_src, is_since, partitioned, k_parts)) in configs.iter().enumerate() {
            let lowered = lower_validated(policy_src, ACTION_SCHEMA_BENCH, partitioned)?;
            for n in [1_000usize, 5_000, 10_000, 50_000] {
                let events = if is_since {
                    gen_since_stream(seed ^ (n as u64) ^ ((idx_cfg as u64) << 8), n)
                } else {
                    gen_formerly_stream(seed ^ (n as u64) ^ ((idx_cfg as u64) << 8), n, k_parts)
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
                    partitioned,
                    &events,
                )?;
                let (true_count, dec_count) = assert_non_vacuous(
                    &format!("{workload}_n{n}"),
                    &meta_loc.verdicts,
                )?;

                // Run InMemoryTemporalEngine & DogwoodTemporalEngine when O(n^2/K) stays fast
                // (all n <= 10_000, plus n = 50_000 when K = 256 so per-partition size is ~195).
                let run_quad = n <= 10_000 || k_parts >= 256;
                let mut ref_verdicts = meta_loc.verdicts.clone();

                if run_quad {
                    let (w_q, t_q) = if n >= 10_000 { (1, 3) } else { (warmup, timed) };
                    let (st_mem, meta_mem) = measure_temporal_engine(
                        w_q,
                        t_q,
                        InMemoryTemporalEngine::new,
                        |_| (None, None, None),
                        &lowered,
                        partitioned,
                        &events,
                    )?;
                    ref_verdicts = meta_mem.verdicts.clone();
                    if meta_loc.verdicts != ref_verdicts {
                        return Err(format!("parity mismatch InMemory vs Local on {workload} n={n}"));
                    }
                    rows.push(make_streaming_row(
                        workload, k_parts, n, "in_memory_engine", "temporal_engine",
                        meta_mem.observe_ms, meta_mem.evaluate_ms, &st_mem, dec_count, true_count,
                        meta_mem.p50_us, meta_mem.p99_us, meta_mem.max_us, None, None, None, true,
                        "Upstream dogwood_language::InMemoryTemporalEngine",
                    ));

                    let (st_crv, meta_crv) = measure_temporal_engine(
                        w_q,
                        t_q,
                        || DogwoodTemporalEngine::new(partitioned),
                        |_| (None, None, None),
                        &lowered,
                        partitioned,
                        &events,
                    )?;
                    let parity_crv = meta_crv.verdicts == ref_verdicts;
                    if !parity_crv {
                        return Err(format!("parity mismatch InMemory vs DogwoodTemporalEngine on {workload} n={n}"));
                    }
                    rows.push(make_streaming_row(
                        workload, k_parts, n, "crv_dogwood_engine", "temporal_engine",
                        meta_crv.observe_ms, meta_crv.evaluate_ms, &st_crv, dec_count, true_count,
                        meta_crv.p50_us, meta_crv.p99_us, meta_crv.max_us, None, None, None, parity_crv,
                        "crv_dogwood::DogwoodTemporalEngine (reference reverse scan)",
                    ));
                }

                rows.push(make_streaming_row(
                    workload, k_parts, n, "local_engine", "temporal_engine",
                    meta_loc.observe_ms, meta_loc.evaluate_ms, &st_loc, dec_count, true_count,
                    meta_loc.p50_us, meta_loc.p99_us, meta_loc.max_us,
                    meta_loc.inc_leaves, meta_loc.memo_hits, meta_loc.memo_misses, true,
                    "Upstream dogwood_local_engine::LocalTemporalEngine",
                ));

                push_streaming_crv_rows(
                    &mut rows,
                    workload,
                    k_parts,
                    n,
                    warmup,
                    timed,
                    &events,
                    is_since,
                    partitioned,
                    &ref_verdicts,
                    &iv,
                    pool16,
                )?;

                // End-to-end Authorizer::submit comparison at n = 5_000 for 3 representative workloads
                if n == 5_000 && matches!(workload, "formerly_unpinned" | "since_unpinned" | "formerly_pinned_K16") {
                    for (eng_name, kind) in [
                        ("in_memory_authorizer", 0u8),
                        ("local_authorizer", 1u8),
                        ("crv_dogwood_authorizer", 2u8),
                    ] {
                        let (st_a, v_a, p50, p99, max_us) = match kind {
                            0 => measure_authorizer(warmup, timed, InMemoryTemporalEngine::new, &lowered, partitioned, &events)?,
                            1 => measure_authorizer(warmup, timed, LocalTemporalEngine::new, &lowered, partitioned, &events)?,
                            _ => measure_authorizer(warmup, timed, || DogwoodTemporalEngine::new(partitioned), &lowered, partitioned, &events)?,
                        };
                        let parity = v_a == ref_verdicts;
                        if !parity {
                            return Err(format!("authorizer parity mismatch on {workload} for {eng_name}"));
                        }
                        auth_rows.push(make_streaming_row(
                            workload, k_parts, n, eng_name, "authorizer",
                            0.0, 0.0, &st_a, dec_count, true_count, p50, p99, max_us,
                            None, None, None, parity,
                            "End-to-end Authorizer::submit (Cedar + TemporalEngine)",
                        ));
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

        let specs: [(&str, &str, &[usize]); 3] = [
            ("formerly_ctx_correlated", FORMERLY_CTX_CORR_POLICY, &[1_000, 5_000, 10_000]),
            ("count_formerly_agg", COUNT_FORMERLY_AGG_POLICY, &[1_000, 5_000]),
            ("sum_since_agg", SUM_SINCE_AGG_POLICY, &[1_000, 5_000]),
        ];

        for (cfg_idx, &(workload, policy_src, ns)) in specs.iter().enumerate() {
            let lowered = lower_validated(policy_src, ACTION_SCHEMA_BENCH, false)?;
            for &n in ns {
                let events = match workload {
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
                    ("in_memory_engine", &st_mem, &meta_mem, true),
                    ("local_engine", &st_loc, &meta_loc, parity_loc),
                    ("crv_dogwood_engine", &st_crv, &meta_crv, parity_crv),
                ] {
                    rows.push(make_correlated_row(
                        workload, k_keys, n, eng, st, meta, dec_count, true_count, parity,
                    ));
                }
            }

            // Also run LocalTemporalEngine at n = 50_000 for formerly_ctx_correlated
            if workload == "formerly_ctx_correlated" {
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
                rows.push(make_correlated_row(
                    workload, k_keys, n, "local_engine", &st_loc, &meta_loc, dec_count, true_count, true,
                ));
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

    #[allow(clippy::too_many_arguments)]
    fn make_durable_row(
        n: usize,
        engine: &str,
        durability_mode: &str,
        st: &TimingStats,
        decision_count: usize,
        true_count: usize,
        p50_us: f64,
        p99_us: f64,
        max_us: f64,
        parity_ok: bool,
    ) -> DurableCompareRow {
        DurableCompareRow {
            workload: "formerly_unpinned".to_string(),
            n,
            engine: engine.to_string(),
            durability_mode: durability_mode.to_string(),
            median_ms: st.median_ms,
            iqr_ms: st.iqr_ms,
            min_ms: st.min_ms,
            max_ms: st.max_ms,
            events_per_sec: (n as f64) / (st.median_ms / 1e3),
            decision_count,
            true_count,
            p50_us,
            p99_us,
            max_us,
            parity_ok,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn bench_durable_mode(
        rows: &mut Vec<DurableCompareRow>,
        store_tag: &str,
        pid: u32,
        events: &[Event],
        ref_verdicts: &[bool],
        true_count: usize,
        dec_count: usize,
        mode: Durability,
        timed: usize,
        engine: &str,
        mode_label: &str,
    ) -> Result<(), String> {
        let store = std::env::temp_dir().join(format!("crv_bench_durable_{store_tag}_{pid}.redb"));
        let (st, verdicts, last_dec_ns) =
            measure_loop(1, timed, &format!("Suite D {mode_label} n={}", events.len()), || {
                run_durable_once(&store, events, mode)
            })?;
        if verdicts != ref_verdicts {
            return Err(format!(
                "Suite D {mode_label} n={} parity mismatch",
                events.len()
            ));
        }
        let tails = compute_latency_tails(&last_dec_ns);
        rows.push(make_durable_row(
            events.len(),
            engine,
            mode_label,
            &st,
            dec_count,
            true_count,
            tails.p50_ns / 1e3,
            tails.p99_ns / 1e3,
            tails.max_ns / 1e3,
            true,
        ));
        Ok(())
    }

    fn bench_durable_in_memory_baselines(
        rows: &mut Vec<DurableCompareRow>,
        lowered: &LoweredPolicySet,
        events: &[Event],
        ref_verdicts: &[bool],
        true_count: usize,
        dec_count: usize,
    ) -> Result<(), String> {
        let n = events.len();
        for (eng_name, is_mem) in [("local_authorizer_mem", false), ("in_memory_authorizer_mem", true)] {
            let (st, v, p50, p99, max_us) = if is_mem {
                measure_authorizer(3, 7, InMemoryTemporalEngine::new, lowered, false, events)?
            } else {
                measure_authorizer(3, 7, LocalTemporalEngine::new, lowered, false, events)?
            };
            let parity = v == ref_verdicts;
            if !parity {
                return Err(format!("Suite D parity mismatch on {eng_name} n={n}"));
            }
            rows.push(make_durable_row(
                n, eng_name, "InMemory", &st, dec_count, true_count, p50, p99, max_us, parity,
            ));
        }
        Ok(())
    }

    fn run_suite_d_durable(seed: u64) -> Result<Vec<DurableCompareRow>, String> {
        let lowered = lower_validated(FORMERLY_UNPINNED_POLICY, ACTION_SCHEMA_BENCH, false)?;
        let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(100));
        let mut rows = Vec::new();
        let pid = std::process::id();
        let periodic_100 = Durability::Periodic {
            max_events: 100,
            max_interval: Duration::from_secs(600),
        };

        // Check n=200 (EveryEvent fsync + Periodic 100 vs baselines) and n=1000 (Periodic 100 vs baselines)
        let n200 = 200usize;
        let events200 = gen_formerly_stream(seed ^ 0xD200, n200, 1);
        let ref200 = run_crv_event_adapter(&events200, &iv, false, false);
        let (true200, dec200) = assert_non_vacuous("durable_n200", &ref200)?;

        bench_durable_mode(
            &mut rows, "every", pid, &events200, &ref200, true200, dec200,
            Durability::EveryEvent, 3, "durable_engine_every_event", "EveryEvent(fsync)",
        )?;
        bench_durable_mode(
            &mut rows, "p200", pid, &events200, &ref200, true200, dec200,
            periodic_100, 5, "durable_engine_periodic_100", "Periodic(100)",
        )?;
        bench_durable_in_memory_baselines(&mut rows, &lowered, &events200, &ref200, true200, dec200)?;

        let n1000 = 1_000usize;
        let events1000 = gen_formerly_stream(seed ^ 0xD1000, n1000, 1);
        let ref1000 = run_crv_event_adapter(&events1000, &iv, false, false);
        let (true1000, dec1000) = assert_non_vacuous("durable_n1000", &ref1000)?;

        bench_durable_mode(
            &mut rows, "p1000", pid, &events1000, &ref1000, true1000, dec1000,
            periodic_100, 5, "durable_engine_periodic_100", "Periodic(100)",
        )?;
        bench_durable_in_memory_baselines(&mut rows, &lowered, &events1000, &ref1000, true1000, dec1000)?;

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
            rows.push(make_durable_row(
                n_val,
                "crv_single_anchor_on_events",
                "InMemory(NoCedar)",
                &st,
                d_c,
                t_c,
                tails.p50_ns / 1e3,
                tails.p99_ns / 1e3,
                tails.max_ns / 1e3,
                &out == ref_v,
            ));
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

    fn run_rss_temporal_engine<E: TemporalEngine>(
        mut eng: E,
        lowered: &LoweredPolicySet,
        n: usize,
    ) -> Result<(usize, usize), String> {
        prepare_temporal_engine(&mut eng, lowered, false)?;
        let mut decision_count = 0usize;
        let mut true_count = 0usize;
        for i in 0..n {
            let ev = make_rss_event(i);
            eng.observe(&ev);
            if is_read_decision(&ev) {
                decision_count += 1;
                let b = eng.evaluate().map_err(|e| format!("rss eval: {e}"))?;
                if single_leaf_verdict(&b)? {
                    true_count += 1;
                }
            }
        }
        Ok((decision_count, true_count))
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

        let t0 = Instant::now();
        let (decision_count, true_count) = match engine_name {
            "in-memory" => run_rss_temporal_engine(InMemoryTemporalEngine::new(), &lowered, n)?,
            "local" => run_rss_temporal_engine(LocalTemporalEngine::new(), &lowered, n)?,
            "crv-dogwood" => run_rss_temporal_engine(DogwoodTemporalEngine::new(false), &lowered, n)?,
            "crv-window-evict" => {
                let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(window));
                let max_horizon = ExactRat::from_i64(window);
                let mut wb = WindowBuffer::new();
                let mut payloads: VecDeque<String> = VecDeque::new();
                let mut sa = SingleAnchor::new(iv).unwrap();
                let mut dc = 0usize;
                let mut tc = 0usize;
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
                        dc += 1;
                        if ans {
                            tc += 1;
                        }
                    }
                }
                std::hint::black_box(&payloads);
                (dc, tc)
            }
            other => return Err(format!("unknown rss engine `{other}`")),
        };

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
            let row: DogwoodRssWorkerResult = serde_json::from_slice(&out.stdout)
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
