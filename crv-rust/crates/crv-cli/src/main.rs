#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::process::ExitCode;

use crv_cli::schema::RationalSpec;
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

fn next_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    args.get(*idx)
        .cloned()
        .ok_or_else(|| format!("missing value for `{flag}`"))
}

fn run(args: &[String]) -> Result<ExitCode, String> {
    if args.len() < 2 || matches!(args[1].as_str(), "-h" | "--help" | "help") {
        println!("{}", usage());
        return Ok(ExitCode::SUCCESS);
    }

    let sub = args[1].as_str();
    let rest = &args[2..];
    match sub {
        "check-policy" => {
            let mut policy: Option<PathBuf> = None;
            let mut json_out = false;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--policy" => policy = Some(PathBuf::from(next_arg(rest, &mut i, "--policy")?)),
                    "--json" => json_out = true,
                    other => return Err(format!("unknown flag `{other}` for `check-policy`")),
                }
                i += 1;
            }
            let policy_path = policy.ok_or_else(|| "`--policy` is required".to_string())?;
            let report = check_policy_file(&policy_path)?;
            if json_out {
                println!("{}", serde_json::to_string_pretty(&report).unwrap());
            } else if report.valid {
                println!(
                    "OK: past_horizon={}, future_horizon={}, past_only={}, event_guarded_adom={}",
                    report.past_horizon.as_deref().unwrap_or("unbounded"),
                    report.future_horizon.as_deref().unwrap_or("unbounded"),
                    report.past_only,
                    report.event_guarded_adom
                );
            } else {
                eprintln!(
                    "INVALID POLICY: {}",
                    report.error.as_deref().unwrap_or("unknown compile error")
                );
            }
            Ok(if report.valid {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(2)
            })
        }
        "eval-core" => {
            let mut policy: Option<PathBuf> = None;
            let mut traces: Vec<PathBuf> = Vec::new();
            let mut env: Vec<RationalSpec> = Vec::new();
            let mut json_out = false;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--policy" => policy = Some(PathBuf::from(next_arg(rest, &mut i, "--policy")?)),
                    "--trace" => traces.push(PathBuf::from(next_arg(rest, &mut i, "--trace")?)),
                    "--env" => env = parse_env_json(&next_arg(rest, &mut i, "--env")?)?,
                    "--json" => json_out = true,
                    other => return Err(format!("unknown flag `{other}` for `eval-core`")),
                }
                i += 1;
            }
            let policy_path = policy.ok_or_else(|| "`--policy` is required".to_string())?;
            let trace_refs: Vec<&std::path::Path> = traces.iter().map(PathBuf::as_path).collect();
            let report = eval_core_files(&policy_path, &trace_refs, &env)?;
            if json_out {
                println!("{}", serde_json::to_string_pretty(&report).unwrap());
            } else {
                println!(
                    "Compiled once (past={}, future={})",
                    report.past_horizon, report.future_horizon
                );
                for tr in &report.traces {
                    println!(
                        "  {} (base_idx={}, true={}, false={}): {:?}",
                        tr.path, tr.base_idx, tr.true_count, tr.false_count, tr.verdicts
                    );
                }
            }
            Ok(ExitCode::SUCCESS)
        }
        "eval-temporal" => {
            let mut trace: Option<PathBuf> = None;
            let mut op: Option<TemporalOp> = None;
            let mut interval: Option<String> = None;
            let mut mode = TemporalMode::Merge;
            let mut json_out = false;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--trace" => trace = Some(PathBuf::from(next_arg(rest, &mut i, "--trace")?)),
                    "--op" => {
                        let raw = next_arg(rest, &mut i, "--op")?;
                        op = Some(match raw.as_str() {
                            "since" => TemporalOp::Since,
                            "until" => TemporalOp::Until,
                            _ => return Err(format!("unsupported `--op` `{raw}`")),
                        });
                    }
                    "--interval" => interval = Some(next_arg(rest, &mut i, "--interval")?),
                    "--mode" => {
                        let raw = next_arg(rest, &mut i, "--mode")?;
                        mode = match raw.as_str() {
                            "merge" => TemporalMode::Merge,
                            "bsearch" => TemporalMode::Bsearch,
                            "since-queue" => TemporalMode::SinceQueue,
                            "single-anchor" => TemporalMode::SingleAnchor,
                            "cuda-sim-bsearch" => TemporalMode::CudaSimBsearch,
                            "cuda-sim-merge" => TemporalMode::CudaSimMerge,
                            "cuda-hw-bsearch" => TemporalMode::CudaHwBsearch,
                            "cuda-hw-merge" => TemporalMode::CudaHwMerge,
                            _ => return Err(format!("unsupported `--mode` `{raw}`")),
                        };
                    }
                    "--json" => json_out = true,
                    other => return Err(format!("unknown flag `{other}` for `eval-temporal`")),
                }
                i += 1;
            }
            let trace_path = trace.ok_or_else(|| "`--trace` is required".to_string())?;
            let op_val = op.ok_or_else(|| "`--op` is required".to_string())?;
            let iv_raw = interval.ok_or_else(|| "`--interval` is required".to_string())?;
            let report = eval_temporal_file(&trace_path, op_val, &iv_raw, mode)?;
            if json_out {
                println!("{}", serde_json::to_string_pretty(&report).unwrap());
            } else {
                println!(
                    "{} [{}] (true={}, false={}): {:?}",
                    report.op, report.mode, report.true_count, report.false_count, report.verdicts
                );
            }
            Ok(ExitCode::SUCCESS)
        }
        "eval-dogwood" => {
            let mut policy: Option<PathBuf> = None;
            let mut trace: Option<PathBuf> = None;
            let mut eval_mode = DogwoodEvalMode::Adapter;
            let mut partition = false;
            let mut json_out = false;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--policy" => policy = Some(PathBuf::from(next_arg(rest, &mut i, "--policy")?)),
                    "--trace" => trace = Some(PathBuf::from(next_arg(rest, &mut i, "--trace")?)),
                    "--eval-mode" => {
                        let raw = next_arg(rest, &mut i, "--eval-mode")?;
                        eval_mode = match raw.as_str() {
                            "adapter" => DogwoodEvalMode::Adapter,
                            "bool" => DogwoodEvalMode::Bool,
                            "rows" => DogwoodEvalMode::Rows,
                            _ => return Err(format!("unsupported `--eval-mode` `{raw}`")),
                        };
                    }
                    "--partition" => partition = true,
                    "--json" => json_out = true,
                    other => return Err(format!("unknown flag `{other}` for `eval-dogwood`")),
                }
                i += 1;
            }
            let policy_path = policy.ok_or_else(|| "`--policy` is required".to_string())?;
            let trace_path = trace.ok_or_else(|| "`--trace` is required".to_string())?;
            let report = eval_dogwood_files(&policy_path, &trace_path, eval_mode, partition)?;
            if json_out {
                println!("{}", serde_json::to_string_pretty(&report).unwrap());
            } else {
                println!(
                    "Dogwood [{} partition={}] events={} verdicts={:?}",
                    report.mode, report.partition_enabled, report.observed_events, report.leaf_verdicts
                );
            }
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
