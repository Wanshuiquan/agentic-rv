use std::fs;
use std::path::Path;
use std::process::Command;

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Provenance {
    pub timestamp_utc: String,
    pub git_commit: String,
    pub git_dirty: bool,
    pub rustc_version: String,
    pub verus_version: String,
    pub lean_toolchain: String,
    pub z3_version: String,
    pub cpu_model: String,
    pub cpu_logical_cores: usize,
    pub host_ram_kib: u64,
    pub gpu_device: String,
    pub rayon_num_threads_env: String,
    pub prng_seed: u64,
    pub profile: String,
    pub cli_invocations: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TimingStats {
    pub warmup_runs: usize,
    pub timed_runs: usize,
    pub median_ms: f64,
    pub iqr_ms: f64,
    pub min_ms: f64,
    pub max_ms: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LatencyTailStats {
    pub samples: usize,
    pub p50_ns: f64,
    pub p99_ns: f64,
    pub p99_9_ns: f64,
    pub max_ns: f64,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct ProcMemKib {
    pub vm_rss_kib: u64,
    pub vm_hwm_kib: u64,
}

fn run_cmd_line(bin: &str, args: &[&str], cwd: Option<&Path>) -> Option<String> {
    let mut cmd = Command::new(bin);
    cmd.args(args);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    let out = cmd.output().ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if text.is_empty() {
        None
    } else {
        Some(text.lines().next().unwrap_or("").trim().to_string())
    }
}

pub fn collect_provenance(
    repo_root: &Path,
    profile: &str,
    seed: u64,
    cli_invocations: Vec<String>,
) -> Provenance {
    let timestamp_utc = run_cmd_line("date", &["-u", "+%Y-%m-%dT%H:%M:%SZ"], None)
        .unwrap_or_else(|| "unknown".to_string());
    let git_commit = run_cmd_line("git", &["rev-parse", "HEAD"], Some(repo_root))
        .unwrap_or_else(|| "unknown".to_string());
    let git_dirty = Command::new("git")
        .args(["status", "--porcelain"])
        .current_dir(repo_root)
        .output()
        .map(|o| !String::from_utf8_lossy(&o.stdout).trim().is_empty())
        .unwrap_or(true);

    let rustc_version =
        run_cmd_line("rustc", &["--version"], None).unwrap_or_else(|| "unknown".to_string());

    let verus_bin = repo_root.join("dependency/verus-0.2026.09.20-x86-linux/verus");
    let verus_version = if verus_bin.exists() {
        Command::new(&verus_bin)
            .arg("--version")
            .output()
            .ok()
            .map(|o| {
                String::from_utf8_lossy(&o.stdout)
                    .lines()
                    .take(2)
                    .map(str::trim)
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "unknown".to_string())
    } else {
        "not-found".to_string()
    };

    let lean_toolchain = fs::read_to_string(repo_root.join("formalization/crv-lean/lean-toolchain"))
        .map(|s| s.trim().to_string())
        .unwrap_or_else(|_| "unknown".to_string());

    let z3_version = run_cmd_line("/usr/bin/z3", &["--version"], None)
        .unwrap_or_else(|| "unavailable".to_string());

    let cpu_model = fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|txt| {
            txt.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split_once(':'))
                .map(|(_, v)| v.trim().to_string())
        })
        .unwrap_or_else(|| "unknown".to_string());

    let cpu_logical_cores = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);

    let host_ram_kib = fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|txt| {
            txt.lines()
                .find(|l| l.starts_with("MemTotal:"))
                .and_then(|l| l.split_whitespace().nth(1))
                .and_then(|v| v.parse::<u64>().ok())
        })
        .unwrap_or(0);

    let gpu_device = Command::new("nvidia-smi")
        .args(["--query-gpu=name,driver_version", "--format=csv,noheader"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "none (CpuSimBackend)".to_string());

    let rayon_num_threads_env =
        std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "unset (per-run pool)".to_string());

    Provenance {
        timestamp_utc,
        git_commit,
        git_dirty,
        rustc_version,
        verus_version,
        lean_toolchain,
        z3_version,
        cpu_model,
        cpu_logical_cores,
        host_ram_kib,
        gpu_device,
        rayon_num_threads_env,
        prng_seed: seed,
        profile: profile.to_string(),
        cli_invocations,
    }
}

pub fn read_proc_status_kib() -> ProcMemKib {
    let mut vm_rss_kib = 0u64;
    let mut vm_hwm_kib = 0u64;
    if let Ok(txt) = fs::read_to_string("/proc/self/status") {
        for line in txt.lines() {
            if let Some(rest) = line.strip_prefix("VmRSS:") {
                if let Some(v) = rest.split_whitespace().next().and_then(|s| s.parse().ok()) {
                    vm_rss_kib = v;
                }
            } else if let Some(rest) = line.strip_prefix("VmHWM:") {
                if let Some(v) = rest.split_whitespace().next().and_then(|s| s.parse().ok()) {
                    vm_hwm_kib = v;
                }
            }
        }
    }
    ProcMemKib {
        vm_rss_kib,
        vm_hwm_kib,
    }
}

fn quantile_sorted(sorted: &[f64], q: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    if sorted.len() == 1 {
        return sorted[0];
    }
    let pos = q.clamp(0.0, 1.0) * (sorted.len() - 1) as f64;
    let lo = pos.floor() as usize;
    let hi = pos.ceil() as usize;
    let frac = pos - (lo as f64);
    sorted[lo] * (1.0 - frac) + sorted[hi] * frac
}

pub fn compute_timing_stats(warmup_runs: usize, samples_ns: &[u128]) -> TimingStats {
    let mut ms: Vec<f64> = samples_ns.iter().map(|&ns| (ns as f64) / 1e6).collect();
    ms.sort_by(|a, b| a.total_cmp(b));
    let q25 = quantile_sorted(&ms, 0.25);
    let q50 = quantile_sorted(&ms, 0.50);
    let q75 = quantile_sorted(&ms, 0.75);
    TimingStats {
        warmup_runs,
        timed_runs: samples_ns.len(),
        median_ms: q50,
        iqr_ms: q75 - q25,
        min_ms: *ms.first().unwrap_or(&0.0),
        max_ms: *ms.last().unwrap_or(&0.0),
    }
}

pub fn compute_latency_tails(samples_ns: &[u128]) -> LatencyTailStats {
    let mut vals: Vec<f64> = samples_ns.iter().map(|&ns| ns as f64).collect();
    vals.sort_by(|a, b| a.total_cmp(b));
    LatencyTailStats {
        samples: vals.len(),
        p50_ns: quantile_sorted(&vals, 0.50),
        p99_ns: quantile_sorted(&vals, 0.99),
        p99_9_ns: quantile_sorted(&vals, 0.999),
        max_ns: *vals.last().unwrap_or(&0.0),
    }
}

pub fn write_csv_with_provenance(
    path: &Path,
    provenance: &Provenance,
    header: &[&str],
    rows: &[Vec<String>],
) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create_dir_all `{}`: {e}", parent.display()))?;
    }
    let prov_json = serde_json::to_string(provenance).map_err(|e| e.to_string())?;
    let mut out = String::new();
    out.push_str(&format!("# provenance: {prov_json}\n"));
    out.push_str(&header.join(","));
    out.push('\n');
    for row in rows {
        out.push_str(&row.join(","));
        out.push('\n');
    }
    fs::write(path, out).map_err(|e| format!("write `{}`: {e}", path.display()))
}

pub fn write_json_pretty<T: Serialize>(path: &Path, value: &T) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create_dir_all `{}`: {e}", parent.display()))?;
    }
    let body = serde_json::to_string_pretty(value).map_err(|e| e.to_string())?;
    fs::write(path, format!("{body}\n")).map_err(|e| format!("write `{}`: {e}", path.display()))
}
