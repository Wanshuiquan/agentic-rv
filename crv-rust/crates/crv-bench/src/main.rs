#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crv_bench::claim12::run_claim12;
use crv_bench::claim3::run_claim3;
use crv_bench::claim4::{run_claim4, run_online_clone_worker, run_window_rss_worker};
use crv_bench::dogwood_compare::{run_dogwood_compare, run_dogwood_rss_worker};
use crv_bench::provenance::{collect_provenance, resolve_crv_bin, validate_profile};
use crv_bench::sql_compare::run_sql_compare;

fn next_arg(args: &[String], i: &mut usize, flag: &str) -> Result<String, String> {
    *i += 1;
    args.get(*i)
        .cloned()
        .ok_or_else(|| format!("missing value for `{flag}`"))
}

fn parse_flag<T: std::str::FromStr>(
    args: &[String],
    i: &mut usize,
    flag: &str,
) -> Result<T, String>
where
    T::Err: std::fmt::Display,
{
    next_arg(args, i, flag)?
        .parse()
        .map_err(|e| format!("bad {flag}: {e}"))
}

fn print_json_ok<T: serde::Serialize>(val: &T) -> Result<ExitCode, String> {
    let json = serde_json::to_string(val).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(ExitCode::SUCCESS)
}

struct CommonBenchArgs {
    repo_root: PathBuf,
    benchmarks_dir: Option<PathBuf>,
    out_dir: Option<PathBuf>,
    seed: u64,
}

impl Default for CommonBenchArgs {
    fn default() -> Self {
        Self {
            repo_root: std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            benchmarks_dir: None,
            out_dir: None,
            seed: 20261205,
        }
    }
}

impl CommonBenchArgs {
    fn try_consume(&mut self, args: &[String], i: &mut usize, flag: &str) -> Result<bool, String> {
        match flag {
            "--repo-root" => self.repo_root = PathBuf::from(next_arg(args, i, "--repo-root")?),
            "--benchmarks-dir" => {
                self.benchmarks_dir = Some(PathBuf::from(next_arg(args, i, "--benchmarks-dir")?));
            }
            "--out-dir" => self.out_dir = Some(PathBuf::from(next_arg(args, i, "--out-dir")?)),
            "--seed" => self.seed = parse_flag(args, i, "--seed")?,
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn resolve_dirs(&self, default_out_leaf: &str) -> (PathBuf, PathBuf) {
        let bdir = self
            .benchmarks_dir
            .clone()
            .unwrap_or_else(|| self.repo_root.join("benchmarks"));
        let odir = self
            .out_dir
            .clone()
            .unwrap_or_else(|| bdir.join("results").join(default_out_leaf));
        (bdir, odir)
    }
}

fn run(args: &[String]) -> Result<ExitCode, String> {
    if args.len() < 2 || matches!(args[1].as_str(), "-h" | "--help") {
        println!(
            "crv-bench — Benchmark Suite v0.1 runner\n\
             USAGE:\n\
               crv-bench <run-all|claim1-2|claim3|claim4> [--repo-root <path>] [--benchmarks-dir <path>] [--out-dir <path>] [--profile <pilot|full>] [--seed <u64>] [--crv-bin <path>]\n\
               crv-bench dogwood-compare [--repo-root <path>] [--benchmarks-dir <path>] [--out-dir <path>] [--seed <u64>]\n\
               crv-bench sql-compare [--repo-root <path>] [--benchmarks-dir <path>] [--out-dir <path>] [--profile <pilot|full>] [--seed <u64>]\n\
               crv-bench dogwood-rss-worker --engine <in-memory|local|crv-dogwood|crv-window-evict> --n <usize> --window <i64>\n\
               crv-bench online-clone-worker --monitor <name> --n <usize>\n\
               crv-bench window-rss-worker --n <usize> --window <i64> --stride <usize> [--evict]"
        );
        return Ok(ExitCode::SUCCESS);
    }

    let sub = args[1].as_str();
    let rest = &args[2..];

    match sub {
        "online-clone-worker" => {
            let mut monitor = String::new();
            let mut n = 0usize;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--monitor" => monitor = next_arg(rest, &mut i, "--monitor")?,
                    "--n" => n = parse_flag(rest, &mut i, "--n")?,
                    other => return Err(format!("unknown flag `{other}`")),
                }
                i += 1;
            }
            if monitor.trim().is_empty() {
                return Err("online-clone-worker requires non-empty `--monitor`".to_string());
            }
            if n == 0 {
                return Err("online-clone-worker: `--n` must be > 0".to_string());
            }
            print_json_ok(&run_online_clone_worker(&monitor, n)?)
        }
        "window-rss-worker" => {
            let mut n = 0usize;
            let mut window = 1_000i64;
            let mut stride = 1_000usize;
            let mut evict = false;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--n" => n = parse_flag(rest, &mut i, "--n")?,
                    "--window" => window = parse_flag(rest, &mut i, "--window")?,
                    "--stride" => stride = parse_flag(rest, &mut i, "--stride")?,
                    "--evict" => evict = true,
                    other => return Err(format!("unknown flag `{other}`")),
                }
                i += 1;
            }
            if n == 0 || window <= 0 || stride == 0 {
                return Err(
                    "window-rss-worker: `--n`, `--window`, and `--stride` must all be > 0"
                        .to_string(),
                );
            }
            print_json_ok(&run_window_rss_worker(n, window, evict, stride)?)
        }
        "dogwood-rss-worker" => {
            let mut engine = String::new();
            let mut n = 20_000usize;
            let mut window = 100i64;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--engine" => engine = next_arg(rest, &mut i, "--engine")?,
                    "--n" => n = parse_flag(rest, &mut i, "--n")?,
                    "--window" => window = parse_flag(rest, &mut i, "--window")?,
                    other => return Err(format!("unknown flag `{other}`")),
                }
                i += 1;
            }
            if engine.trim().is_empty() {
                return Err("dogwood-rss-worker requires non-empty `--engine`".to_string());
            }
            if n == 0 || window <= 0 {
                return Err("dogwood-rss-worker: `--n` and `--window` must be > 0".to_string());
            }
            print_json_ok(&run_dogwood_rss_worker(&engine, n, window)?)
        }
        "dogwood-compare" => {
            let mut common = CommonBenchArgs::default();
            let mut i = 0;
            while i < rest.len() {
                let flag = rest[i].as_str();
                if !common.try_consume(rest, &mut i, flag)? {
                    return Err(format!("unknown flag `{flag}`"));
                }
                i += 1;
            }
            let (_bdir, odir) = common.resolve_dirs("dogwood_compare");
            let provenance = collect_provenance(
                &common.repo_root,
                "dogwood_compare",
                common.seed,
                vec![args.join(" ")],
            );
            let report = run_dogwood_compare(&common.repo_root, &odir, &provenance, common.seed)?;
            println!(
                "[DogwoodCompare] parity_cases={}, streaming_rows={}, authorizer_rows={}, correlated_rows={}, durable_rows={}, rss_rows={}, all_passed={}",
                report.parity_rows.len(),
                report.streaming_rows.len(),
                report.authorizer_rows.len(),
                report.correlated_rows.len(),
                report.durable_rows.len(),
                report.rss_rows.len(),
                report.all_passed
            );
            if report.all_passed {
                Ok(ExitCode::SUCCESS)
            } else {
                Err("one or more Dogwood comparison checks failed".to_string())
            }
        }
        "sql-compare" => {
            let mut common = CommonBenchArgs::default();
            let mut profile = "full".to_string();
            let mut i = 0;
            while i < rest.len() {
                let flag = rest[i].as_str();
                if !common.try_consume(rest, &mut i, flag)? {
                    match flag {
                        "--profile" => profile = next_arg(rest, &mut i, "--profile")?,
                        other => return Err(format!("unknown flag `{other}`")),
                    }
                }
                i += 1;
            }
            validate_profile(&profile)?;
            let (bdir, odir) = common.resolve_dirs("sql_duckdb_compare");
            let provenance = collect_provenance(
                &common.repo_root,
                &profile,
                common.seed,
                vec![args.join(" ")],
            );
            let report = run_sql_compare(&common.repo_root, &bdir, &odir, &provenance)?;
            println!(
                "[SqlCompare] duckdb={}, parity_rows={}, plan_rows={}, scale_rows={}, stream_rows={}, dogwood_rows={}, total_mismatches={}, all_passed={}",
                report.duckdb_version,
                report.correctness_rows.len(),
                report.plan_ablation_rows.len(),
                report.scale_rows.len(),
                report.streaming_rows.len(),
                report.dogwood_ablation_rows.len(),
                report.total_mismatches,
                report.all_passed
            );
            if report.all_passed {
                Ok(ExitCode::SUCCESS)
            } else {
                Err("one or more SQL/DuckDB comparison parity checks failed".to_string())
            }
        }
        "run-all" | "claim1-2" | "claim3" | "claim4" => {
            let mut common = CommonBenchArgs::default();
            let mut profile = "pilot".to_string();
            let mut crv_bin: Option<PathBuf> = None;

            let mut i = 0;
            while i < rest.len() {
                let flag = rest[i].as_str();
                if !common.try_consume(rest, &mut i, flag)? {
                    match flag {
                        "--profile" => profile = next_arg(rest, &mut i, "--profile")?,
                        "--crv-bin" => {
                            crv_bin = Some(PathBuf::from(next_arg(rest, &mut i, "--crv-bin")?));
                        }
                        other => return Err(format!("unknown flag `{other}`")),
                    }
                }
                i += 1;
            }

            validate_profile(&profile)?;
            let (bdir, odir) = common.resolve_dirs(&profile);
            if let Some(ref explicit_crv) = crv_bin {
                if !explicit_crv.is_file() {
                    return Err(format!(
                        "specified --crv-bin `{}` does not exist",
                        explicit_crv.display()
                    ));
                }
            }

            let invocations = vec![
                "crv check-policy --policy <path> --json".to_string(),
                "crv eval-core --policy <path> --trace <path> [--trace <path>...] --json".to_string(),
                "crv eval-temporal --trace <path> --op <since|until> --interval <json> --mode <merge|bsearch|since-queue|single-anchor|cuda-sim-bsearch|cuda-sim-merge> --json".to_string(),
                "crv eval-dogwood --policy <path> --trace <path> [--eval-mode <adapter|bool|rows>] [--partition] --json".to_string(),
                args.join(" "),
            ];
            let provenance =
                collect_provenance(&common.repo_root, &profile, common.seed, invocations);

            let mut ok = true;
            if sub == "run-all" || sub == "claim1-2" {
                let crv_path = resolve_crv_bin(crv_bin.as_deref(), &common.repo_root)?;
                let r12 = run_claim12(
                    &common.repo_root,
                    &bdir,
                    &odir,
                    Path::new(&crv_path),
                    &provenance,
                    common.seed,
                )?;
                println!(
                    "[Claim 1-2] compile-once policies={}, eval_points={}, z3_matched={}/{}, upstream_matched={}/{}, cli_checks={}/{}, passed={}",
                    r12.claim1_compile_once_rows.len(),
                    r12.claim1_total_eval_points,
                    r12.claim2_combined_z3.matched,
                    r12.claim2_combined_z3.total_queries,
                    r12.claim2_dogwood_upstream.total_matched,
                    r12.claim2_dogwood_upstream.total_checks,
                    r12.cli_checks.iter().filter(|c| c.passed).count(),
                    r12.cli_checks.len(),
                    r12.all_passed
                );
                ok &= r12.all_passed;
            }
            if sub == "run-all" || sub == "claim3" {
                let r3 = run_claim3(&odir, &provenance, &profile, common.seed)?;
                println!(
                    "[Claim 3] single_rows={}, bitwidth_rows={}, part_rows={}, helly_rows={}, all_parity_ok={}",
                    r3.single_trace_rows.len(),
                    r3.bitwidth_rows.len(),
                    r3.partitioned_csr_rows.len(),
                    r3.helly_batch_rows.len(),
                    r3.all_parity_ok
                );
                ok &= r3.all_parity_ok;
            }
            if sub == "run-all" || sub == "claim4" {
                let r4 = run_claim4(&odir, &provenance, &profile, common.seed)?;
                println!(
                    "[Claim 4] tail_rows={}, clone_rows={}, rss_rows={}, all_parity_ok={}",
                    r4.online_tail_rows.len(),
                    r4.clone_separation_rows.len(),
                    r4.window_rss_rows.len(),
                    r4.all_parity_ok
                );
                ok &= r4.all_parity_ok;
            }
            if ok {
                Ok(ExitCode::SUCCESS)
            } else {
                Err("one or more benchmark assertions or parity checks failed".to_string())
            }
        }
        other => Err(format!("unknown subcommand `{other}`")),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    match run(&args) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}
