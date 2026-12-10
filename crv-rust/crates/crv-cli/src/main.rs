#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::process::ExitCode;

use crv_cli::{
    DogwoodEvalMode, TemporalMode, TemporalOp, check_policy_file, eval_core_files,
    eval_dogwood_files, eval_temporal_file, parse_env_json,
};

fn usage() -> &'static str {
    "crv — Prototype v0.1 CLI for parallel two-sided Extended MFOLTL runtime verification

USAGE:
  crv check-policy --policy <path> [--json]
  crv eval-core --policy <path> --trace <path> [--trace <path>...] [--env <json>] [--json]
  crv eval-temporal --trace <path> --op <since|until> --interval <json> --mode <merge|bsearch|since-queue|single-anchor|cuda-sim-bsearch|cuda-sim-merge|cuda-hw-bsearch|cuda-hw-merge> [--json]
  crv eval-dogwood --policy <path> --trace <path> [--eval-mode <adapter|bool|rows>] [--partition] [--json]"
}

struct FlagParser<'a> {
    args: &'a [String],
    idx: usize,
}

impl<'a> FlagParser<'a> {
    fn next_val(&mut self, flag: &str) -> Result<String, String> {
        self.idx += 1;
        self.args
            .get(self.idx)
            .cloned()
            .ok_or_else(|| format!("missing value for `{flag}`"))
    }

    fn set_path(&mut self, slot: &mut Option<PathBuf>, flag: &str) -> Result<bool, String> {
        *slot = Some(PathBuf::from(self.next_val(flag)?));
        Ok(true)
    }
}

fn parse_flags(
    rest: &[String],
    sub: &str,
    json_out: &mut bool,
    mut handle: impl FnMut(&str, &mut FlagParser<'_>) -> Result<bool, String>,
) -> Result<(), String> {
    let mut p = FlagParser { args: rest, idx: 0 };
    while p.idx < p.args.len() {
        let flag = p.args[p.idx].as_str();
        if flag == "--json" {
            *json_out = true;
        } else if !handle(flag, &mut p)? {
            return Err(format!("unknown flag `{flag}` for `{sub}`"));
        }
        p.idx += 1;
    }
    Ok(())
}

fn parse_choice<T: Copy>(raw: &str, flag: &str, choices: &[(&str, T)]) -> Result<T, String> {
    choices
        .iter()
        .find(|(k, _)| *k == raw)
        .map(|(_, v)| *v)
        .ok_or_else(|| format!("unsupported `{flag}` `{raw}`"))
}

fn req_flag<T>(opt: Option<T>, flag: &str) -> Result<T, String> {
    opt.ok_or_else(|| format!("`{flag}` is required"))
}

fn emit_report<T: serde::Serialize>(json_out: bool, report: &T, plain: impl FnOnce(&T)) {
    if json_out {
        println!("{}", serde_json::to_string_pretty(report).unwrap());
    } else {
        plain(report);
    }
}

fn run(args: &[String]) -> Result<ExitCode, String> {
    if args.len() < 2 || matches!(args[1].as_str(), "-h" | "--help" | "help") {
        println!("{}", usage());
        return Ok(ExitCode::SUCCESS);
    }

    let sub = args[1].as_str();
    let rest = &args[2..];
    let mut json_out = false;
    match sub {
        "check-policy" => {
            let mut policy = None;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--policy" => p.set_path(&mut policy, "--policy"),
                _ => Ok(false),
            })?;
            let report = check_policy_file(&req_flag(policy, "--policy")?)?;
            emit_report(json_out, &report, |r| {
                if r.valid {
                    println!(
                        "OK: past_horizon={}, future_horizon={}, past_only={}, event_guarded_adom={}",
                        r.past_horizon.as_deref().unwrap_or("unbounded"),
                        r.future_horizon.as_deref().unwrap_or("unbounded"),
                        r.past_only,
                        r.event_guarded_adom
                    );
                } else {
                    eprintln!("INVALID POLICY: {}", r.error.as_deref().unwrap_or("unknown compile error"));
                }
            });
            Ok(if report.valid { ExitCode::SUCCESS } else { ExitCode::from(2) })
        }
        "eval-core" => {
            let mut policy = None;
            let mut traces = Vec::new();
            let mut env = Vec::new();
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--policy" => p.set_path(&mut policy, "--policy"),
                "--trace" => { traces.push(PathBuf::from(p.next_val("--trace")?)); Ok(true) }
                "--env" => { env = parse_env_json(&p.next_val("--env")?)?; Ok(true) }
                _ => Ok(false),
            })?;
            let trace_refs: Vec<&std::path::Path> = traces.iter().map(PathBuf::as_path).collect();
            let report = eval_core_files(&req_flag(policy, "--policy")?, &trace_refs, &env)?;
            emit_report(json_out, &report, |r| {
                println!("Compiled once (past={}, future={})", r.past_horizon, r.future_horizon);
                for tr in &r.traces {
                    println!(
                        "  {} (base_idx={}, true={}, false={}): {:?}",
                        tr.path, tr.base_idx, tr.true_count, tr.false_count, tr.verdicts
                    );
                }
            });
            Ok(ExitCode::SUCCESS)
        }
        "eval-temporal" => {
            let mut trace = None;
            let mut op = None;
            let mut interval = None;
            let mut mode = TemporalMode::Merge;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--trace" => p.set_path(&mut trace, "--trace"),
                "--op" => {
                    op = Some(parse_choice(&p.next_val("--op")?, "--op", &[
                        ("since", TemporalOp::Since),
                        ("until", TemporalOp::Until),
                    ])?);
                    Ok(true)
                }
                "--interval" => { interval = Some(p.next_val("--interval")?); Ok(true) }
                "--mode" => {
                    mode = parse_choice(&p.next_val("--mode")?, "--mode", &[
                        ("merge", TemporalMode::Merge),
                        ("bsearch", TemporalMode::Bsearch),
                        ("since-queue", TemporalMode::SinceQueue),
                        ("single-anchor", TemporalMode::SingleAnchor),
                        ("cuda-sim-bsearch", TemporalMode::CudaSimBsearch),
                        ("cuda-sim-merge", TemporalMode::CudaSimMerge),
                        ("cuda-hw-bsearch", TemporalMode::CudaHwBsearch),
                        ("cuda-hw-merge", TemporalMode::CudaHwMerge),
                    ])?;
                    Ok(true)
                }
                _ => Ok(false),
            })?;
            let report = eval_temporal_file(
                &req_flag(trace, "--trace")?,
                req_flag(op, "--op")?,
                &req_flag(interval, "--interval")?,
                mode,
            )?;
            emit_report(json_out, &report, |r| {
                println!(
                    "{} [{}] (true={}, false={}): {:?}",
                    r.op, r.mode, r.true_count, r.false_count, r.verdicts
                );
            });
            Ok(ExitCode::SUCCESS)
        }
        "eval-dogwood" => {
            let mut policy = None;
            let mut trace = None;
            let mut eval_mode = DogwoodEvalMode::Adapter;
            let mut partition = false;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--policy" => p.set_path(&mut policy, "--policy"),
                "--trace" => p.set_path(&mut trace, "--trace"),
                "--eval-mode" => {
                    eval_mode = parse_choice(&p.next_val("--eval-mode")?, "--eval-mode", &[
                        ("adapter", DogwoodEvalMode::Adapter),
                        ("bool", DogwoodEvalMode::Bool),
                        ("rows", DogwoodEvalMode::Rows),
                    ])?;
                    Ok(true)
                }
                "--partition" => { partition = true; Ok(true) }
                _ => Ok(false),
            })?;
            let report = eval_dogwood_files(
                &req_flag(policy, "--policy")?,
                &req_flag(trace, "--trace")?,
                eval_mode,
                partition,
            )?;
            emit_report(json_out, &report, |r| {
                println!(
                    "Dogwood [{} partition={}] events={} verdicts={:?}",
                    r.mode, r.partition_enabled, r.observed_events, r.leaf_verdicts
                );
            });
            Ok(ExitCode::SUCCESS)
        }
        other => Err(format!("unknown subcommand `{other}`\n\n{}", usage())),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    match run(&args) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(1)
        }
    }
}
