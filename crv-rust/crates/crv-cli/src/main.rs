#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::process::ExitCode;

use crv_cli::{
    CoreRqcMode, DogwoodEvalMode, LiaRqcMode, NraFilterMode, RealSqlRqcMode, TemporalMode,
    TemporalOp, check_lia_policy_file, check_policy_file_with_rqc, eval_core_files_with_rqc,
    eval_dogwood_files, eval_lia_files, eval_lia_sql_files, eval_sql_files, eval_temporal_file,
    filter_nra_batch_file, filter_nra_batch_str, parse_env_json, parse_int_env_json,
};

fn usage() -> &'static str {
    "crv — Prototype v0.1 CLI for parallel two-sided Extended MFOLTL runtime verification

USAGE:
  crv check-policy --policy <path> [--rqc <window|philly|nra|nra-collapse>] [--sep-tp] [--json]
  crv eval-core --policy <path> --trace <path> [--trace <path>...] [--env <json>] [--rqc <window|philly|nra|nra-collapse>] [--sep-tp] [--json]
  crv eval-sql --policy <path> --trace <path> [--trace <path>...] [--env <json>] [--rqc <auto|lra|nra>] [--plan-mode <optimized|reference>] [--sep-tp] [--threads <usize>] [--print-sql] [--json]
  crv check-lia --policy <path> [--rqc <window|philly>] [--sep-tp] [--json]
  crv eval-lia --policy <path> --trace <path> [--trace <path>...] [--env <json>] [--anchor <usize>] [--rqc <window|philly>] [--sep-tp] [--json]
  crv eval-lia-sql --policy <path> --trace <path> [--trace <path>...] [--env <json>] [--plan-mode <optimized|reference>] [--sep-tp] [--threads <usize>] [--print-sql] [--json]
  crv filter-nra (--batch <path> | --batch-json <json>) [--mode <auto|software|cpu-sim|cuda-hw>] [--grid-cells <N>] [--min-batch <N>] [--json]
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

fn parse_threads(raw: &str) -> Result<usize, String> {
    let t = raw
        .parse::<usize>()
        .map_err(|_| format!("invalid integer `{raw}` for `--threads`"))?;
    if t == 0 {
        return Err("`--threads` must be at least 1".to_string());
    }
    Ok(t)
}

fn print_sql_report_plain(r: &crv_cli::EvalSqlReport) {
    println!(
        "DuckDB {} SQL [backend={}, plan={}, sep_tp={}, threads={}, past_only={}, guarded={}, past={}, future={}]",
        r.duckdb_version,
        r.backend_kind,
        r.plan_mode,
        r.sep_tp,
        r.threads,
        r.past_only,
        r.event_guarded_adom,
        r.past_horizon.as_deref().unwrap_or("unbounded"),
        r.future_horizon.as_deref().unwrap_or("unbounded"),
    );
    if let Some(ref sql) = r.preview_sql {
        println!("--- preview SQL ---\n{sql}\n--- end preview SQL ---");
    }
    for tr in &r.traces {
        println!(
            "  {} (base_idx={}, tier={}, load_ms={:.3}, query_ms={:.3}, total_ms={:.3}, true={}, false={}): {:?}",
            tr.path,
            tr.base_idx,
            tr.arith_tier,
            (tr.load_ns as f64) / 1e6,
            (tr.query_ns as f64) / 1e6,
            (tr.total_ns as f64) / 1e6,
            tr.true_count,
            tr.false_count,
            tr.verdicts
        );
        if let Some(ref sql) = tr.sql_text {
            println!("--- executed SQL ({}) ---\n{sql}\n--- end executed SQL ---", tr.path);
        }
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
            let mut rqc = CoreRqcMode::Window;
            let mut sep_tp = false;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--policy" => p.set_path(&mut policy, "--policy"),
                "--rqc" => {
                    rqc = parse_choice(
                        &p.next_val("--rqc")?,
                        "--rqc",
                        &[
                            ("window", CoreRqcMode::Window),
                            ("philly", CoreRqcMode::Philly),
                            ("nra", CoreRqcMode::Nra),
                            ("nra-collapse", CoreRqcMode::NraCollapse),
                        ],
                    )?;
                    Ok(true)
                }
                "--sep-tp" => {
                    sep_tp = true;
                    Ok(true)
                }
                _ => Ok(false),
            })?;
            let report = check_policy_file_with_rqc(&req_flag(policy, "--policy")?, rqc, sep_tp)?;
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
            let mut rqc = CoreRqcMode::Window;
            let mut sep_tp = false;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--policy" => p.set_path(&mut policy, "--policy"),
                "--trace" => { traces.push(PathBuf::from(p.next_val("--trace")?)); Ok(true) }
                "--env" => { env = parse_env_json(&p.next_val("--env")?)?; Ok(true) }
                "--rqc" => {
                    rqc = parse_choice(
                        &p.next_val("--rqc")?,
                        "--rqc",
                        &[
                            ("window", CoreRqcMode::Window),
                            ("philly", CoreRqcMode::Philly),
                            ("nra", CoreRqcMode::Nra),
                            ("nra-collapse", CoreRqcMode::NraCollapse),
                        ],
                    )?;
                    Ok(true)
                }
                "--sep-tp" => {
                    sep_tp = true;
                    Ok(true)
                }
                _ => Ok(false),
            })?;
            let trace_refs: Vec<&std::path::Path> = traces.iter().map(PathBuf::as_path).collect();
            let report =
                eval_core_files_with_rqc(&req_flag(policy, "--policy")?, &trace_refs, &env, rqc, sep_tp)?;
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
        "eval-sql" => {
            let mut policy = None;
            let mut traces = Vec::new();
            let mut env = Vec::new();
            let mut rqc = RealSqlRqcMode::Auto;
            let mut plan_mode = crv_sql::SqlPlanMode::Optimized;
            let mut sep_tp = false;
            let mut threads = 1usize;
            let mut print_sql = false;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--policy" => p.set_path(&mut policy, "--policy"),
                "--trace" => {
                    traces.push(PathBuf::from(p.next_val("--trace")?));
                    Ok(true)
                }
                "--env" => {
                    env = parse_env_json(&p.next_val("--env")?)?;
                    Ok(true)
                }
                "--rqc" => {
                    rqc = parse_choice(
                        &p.next_val("--rqc")?,
                        "--rqc",
                        &[
                            ("auto", RealSqlRqcMode::Auto),
                            ("lra", RealSqlRqcMode::Lra),
                            ("nra", RealSqlRqcMode::Nra),
                        ],
                    )?;
                    Ok(true)
                }
                "--plan-mode" => {
                    plan_mode = parse_choice(
                        &p.next_val("--plan-mode")?,
                        "--plan-mode",
                        &[
                            ("optimized", crv_sql::SqlPlanMode::Optimized),
                            ("reference", crv_sql::SqlPlanMode::Reference),
                        ],
                    )?;
                    Ok(true)
                }
                "--sep-tp" => {
                    sep_tp = true;
                    Ok(true)
                }
                "--threads" => {
                    threads = parse_threads(&p.next_val("--threads")?)?;
                    Ok(true)
                }
                "--print-sql" => {
                    print_sql = true;
                    Ok(true)
                }
                _ => Ok(false),
            })?;
            let trace_refs: Vec<&std::path::Path> = traces.iter().map(PathBuf::as_path).collect();
            let report = eval_sql_files(
                &req_flag(policy, "--policy")?,
                &trace_refs,
                &env,
                rqc,
                plan_mode,
                sep_tp,
                threads,
                print_sql,
            )?;
            emit_report(json_out, &report, print_sql_report_plain);
            Ok(ExitCode::SUCCESS)
        }
        "check-lia" => {
            let mut policy = None;
            let mut rqc = LiaRqcMode::Window;
            let mut sep_tp = false;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--policy" => p.set_path(&mut policy, "--policy"),
                "--rqc" => {
                    rqc = parse_choice(
                        &p.next_val("--rqc")?,
                        "--rqc",
                        &[("window", LiaRqcMode::Window), ("philly", LiaRqcMode::Philly)],
                    )?;
                    Ok(true)
                }
                "--sep-tp" => {
                    sep_tp = true;
                    Ok(true)
                }
                _ => Ok(false),
            })?;
            let report = check_lia_policy_file(&req_flag(policy, "--policy")?, rqc, sep_tp)?;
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
                    eprintln!(
                        "INVALID POLICY: {}",
                        r.error.as_deref().unwrap_or("unknown LIA compile error")
                    );
                }
            });
            Ok(if report.valid {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(2)
            })
        }
        "eval-lia" => {
            let mut policy = None;
            let mut traces = Vec::new();
            let mut env = Vec::new();
            let mut rqc = LiaRqcMode::Window;
            let mut sep_tp = false;
            let mut anchor: Option<usize> = None;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--policy" => p.set_path(&mut policy, "--policy"),
                "--trace" => {
                    traces.push(PathBuf::from(p.next_val("--trace")?));
                    Ok(true)
                }
                "--env" => {
                    env = parse_int_env_json(&p.next_val("--env")?)?;
                    Ok(true)
                }
                "--anchor" => {
                    let raw = p.next_val("--anchor")?;
                    anchor = Some(
                        raw.parse::<usize>()
                            .map_err(|_| format!("invalid integer `{raw}` for `--anchor`"))?,
                    );
                    Ok(true)
                }
                "--rqc" => {
                    rqc = parse_choice(
                        &p.next_val("--rqc")?,
                        "--rqc",
                        &[("window", LiaRqcMode::Window), ("philly", LiaRqcMode::Philly)],
                    )?;
                    Ok(true)
                }
                "--sep-tp" => {
                    sep_tp = true;
                    Ok(true)
                }
                _ => Ok(false),
            })?;
            let trace_refs: Vec<&std::path::Path> = traces.iter().map(PathBuf::as_path).collect();
            let report = eval_lia_files(
                &req_flag(policy, "--policy")?,
                &trace_refs,
                &env,
                rqc,
                sep_tp,
                anchor,
            )?;
            emit_report(json_out, &report, |r| {
                println!(
                    "Compiled LIA once (past={}, future={})",
                    r.past_horizon, r.future_horizon
                );
                for tr in &r.traces {
                    println!(
                        "  {} (base_idx={}, true={}, false={}): {:?}",
                        tr.path, tr.base_idx, tr.true_count, tr.false_count, tr.verdicts
                    );
                }
            });
            Ok(ExitCode::SUCCESS)
        }
        "eval-lia-sql" => {
            let mut policy = None;
            let mut traces = Vec::new();
            let mut env = Vec::new();
            let mut plan_mode = crv_sql::SqlPlanMode::Optimized;
            let mut sep_tp = false;
            let mut threads = 1usize;
            let mut print_sql = false;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--policy" => p.set_path(&mut policy, "--policy"),
                "--trace" => {
                    traces.push(PathBuf::from(p.next_val("--trace")?));
                    Ok(true)
                }
                "--env" => {
                    env = parse_int_env_json(&p.next_val("--env")?)?;
                    Ok(true)
                }
                "--plan-mode" => {
                    plan_mode = parse_choice(
                        &p.next_val("--plan-mode")?,
                        "--plan-mode",
                        &[
                            ("optimized", crv_sql::SqlPlanMode::Optimized),
                            ("reference", crv_sql::SqlPlanMode::Reference),
                        ],
                    )?;
                    Ok(true)
                }
                "--sep-tp" => {
                    sep_tp = true;
                    Ok(true)
                }
                "--threads" => {
                    threads = parse_threads(&p.next_val("--threads")?)?;
                    Ok(true)
                }
                "--print-sql" => {
                    print_sql = true;
                    Ok(true)
                }
                _ => Ok(false),
            })?;
            let trace_refs: Vec<&std::path::Path> = traces.iter().map(PathBuf::as_path).collect();
            let report = eval_lia_sql_files(
                &req_flag(policy, "--policy")?,
                &trace_refs,
                &env,
                plan_mode,
                sep_tp,
                threads,
                print_sql,
            )?;
            emit_report(json_out, &report, print_sql_report_plain);
            Ok(ExitCode::SUCCESS)
        }
        "filter-nra" => {
            let mut batch: Option<PathBuf> = None;
            let mut batch_json: Option<String> = None;
            let mut mode = NraFilterMode::Auto;
            let mut grid_cells: Option<u32> = None;
            let mut min_batch: Option<usize> = None;
            parse_flags(rest, sub, &mut json_out, |flag, p| match flag {
                "--batch" => p.set_path(&mut batch, "--batch"),
                "--batch-json" => {
                    batch_json = Some(p.next_val("--batch-json")?);
                    Ok(true)
                }
                "--mode" => {
                    mode = parse_choice(
                        &p.next_val("--mode")?,
                        "--mode",
                        &[
                            ("auto", NraFilterMode::Auto),
                            ("software", NraFilterMode::Software),
                            ("cpu-sim", NraFilterMode::CpuSim),
                            ("cuda-hw", NraFilterMode::CudaHw),
                        ],
                    )?;
                    Ok(true)
                }
                "--grid-cells" => {
                    let raw = p.next_val("--grid-cells")?;
                    let cells = raw
                        .parse::<u32>()
                        .map_err(|_| format!("invalid integer `{raw}` for `--grid-cells`"))?;
                    if cells == 0 {
                        return Err("`--grid-cells` must be at least 1".to_string());
                    }
                    grid_cells = Some(cells);
                    Ok(true)
                }
                "--min-batch" => {
                    let raw = p.next_val("--min-batch")?;
                    min_batch = Some(
                        raw.parse::<usize>()
                            .map_err(|_| format!("invalid integer `{raw}` for `--min-batch`"))?,
                    );
                    Ok(true)
                }
                _ => Ok(false),
            })?;
            let min_batch = min_batch.unwrap_or_else(|| {
                if mode == NraFilterMode::Auto { 512 } else { 64 }
            });
            let report = match (batch, batch_json) {
                (Some(_), Some(_)) => {
                    return Err("cannot specify both `--batch` and `--batch-json`".to_string());
                }
                (Some(path), None) => filter_nra_batch_file(&path, mode, grid_cells, min_batch)?,
                (None, Some(raw)) => filter_nra_batch_str(&raw, mode, grid_cells, min_batch)?,
                (None, None) => return Err("`--batch` or `--batch-json` is required".to_string()),
            };
            emit_report(json_out, &report, |r| {
                println!(
                    "NRA filter [{} -> {}] (grid_cells={}, min_batch={}, total={}, definite_true={}, definite_false={}, fallback={}, true={}, false={}): {:?}",
                    r.mode,
                    r.backend,
                    r.grid_cells,
                    r.min_batch,
                    r.total_formulas,
                    r.definite_true_count,
                    r.definite_false_count,
                    r.unknown_fallback_count,
                    r.true_count,
                    r.false_count,
                    r.verdicts
                );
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
