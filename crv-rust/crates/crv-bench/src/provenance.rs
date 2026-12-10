use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::{Deserialize, Serialize};

pub use crate::source_hash::{
    Sha256, compute_source_tree_sha256, compute_source_tree_sha256_with_paths, discover_repo_root,
    resolve_git_commit_from_fs, sha256_hex,
};

pub const MAX_SAFE_ALLOC_BYTES: usize = 2 * 1024 * 1024 * 1024;

/// Safely reserves a `Vec<T>` of length `len`, checking `len * size_of::<T>()` against
/// `MAX_SAFE_ALLOC_BYTES` and using `try_reserve_exact` so absurd CLI dimensions return `Err`
/// rather than aborting with a capacity overflow panic (exit 101).
pub fn try_alloc_vec<T>(len: usize, what: &str) -> Result<Vec<T>, String> {
    let elem_size = std::mem::size_of::<T>();
    if elem_size == 0 {
        if len > isize::MAX as usize {
            return Err(format!(
                "allocation length overflow for {what}: len={len} exceeds isize::MAX"
            ));
        }
    } else {
        match len.checked_mul(elem_size) {
            Some(bytes) if bytes <= MAX_SAFE_ALLOC_BYTES => {}
            Some(bytes) => {
                return Err(format!(
                    "requested allocation for {what} ({len} * {elem_size} = {bytes} bytes) exceeds 2 GiB safety limit"
                ));
            }
            None => {
                return Err(format!(
                    "allocation byte-size overflow for {what} (len={len}, elem_size={elem_size})"
                ));
            }
        }
    }
    let mut v = Vec::new();
    v.try_reserve_exact(len)
        .map_err(|e| format!("failed reserving {len} elements for {what}: {e}"))?;
    Ok(v)
}

/// Validates `--profile` strictly for benchmark harnesses (`"pilot"` or `"full"`).
pub fn validate_profile(profile: &str) -> Result<(), String> {
    if profile == "pilot" || profile == "full" {
        Ok(())
    } else {
        Err(format!(
            "invalid --profile `{profile}`; expected `pilot` or `full`"
        ))
    }
}

/// RFC 4180 field escaping for CSV headers and cells.
pub fn csv_escape_field(s: &str) -> String {
    if s.contains([',', '"', '\n', '\r']) {
        let escaped = s.replace('"', "\"\"");
        format!("\"{escaped}\"")
    } else {
        s.to_string()
    }
}

/// Discovers the workspace repository root from CWD, executable ancestors, or compile-time manifest dir.
pub fn discover_workspace_root() -> PathBuf {
    if let Ok(cwd) = std::env::current_dir() {
        if let Some(root) = discover_repo_root(&cwd) {
            return root;
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(root) = discover_repo_root(&exe) {
            return root;
        }
    }
    if let Some(root) = discover_repo_root(Path::new(env!("CARGO_MANIFEST_DIR"))) {
        return root;
    }
    PathBuf::from(".")
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Provenance {
    pub timestamp_utc: String,
    pub git_commit: String,
    pub git_dirty: bool,
    pub source_tree_sha256: String,
    pub source_file_count: usize,
    #[serde(default)]
    pub cargo_lock_sha256: String,
    #[serde(default)]
    pub build_profile: String,
    #[serde(default)]
    pub build_target: String,
    #[serde(default)]
    pub runtime_checkout_sha256: Option<String>,
    #[serde(default)]
    pub runtime_checkout_file_count: Option<usize>,
    #[serde(default)]
    pub runtime_matches_build_source: Option<bool>,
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

#[derive(Debug, Clone, Serialize)]
pub struct CsvProvenanceMeta {
    pub git_commit: String,
    pub git_dirty: bool,
    pub source_tree_sha256: String,
    pub source_file_count: usize,
    pub cargo_lock_sha256: String,
    pub build_profile: String,
    pub build_target: String,
    pub runtime_checkout_sha256: Option<String>,
    pub runtime_checkout_file_count: Option<usize>,
    pub runtime_matches_build_source: Option<bool>,
    pub cpu_model: String,
    pub gpu_device: String,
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

fn clean_nonempty(s: Option<&str>) -> Option<String> {
    s.map(str::trim)
        .filter(|v| !v.is_empty())
        .map(str::to_string)
}

fn resolve_git_commit_with(
    runtime_env: Option<&str>,
    runtime_git: Option<&str>,
    fs_git: Option<&str>,
    build_env: Option<&str>,
) -> String {
    clean_nonempty(runtime_env)
        .or_else(|| clean_nonempty(runtime_git))
        .or_else(|| clean_nonempty(fs_git))
        .or_else(|| clean_nonempty(build_env))
        .unwrap_or_else(|| "unknown".to_string())
}

pub fn resolve_git_commit(repo_root: &Path) -> String {
    let runtime_env = std::env::var("CRV_GIT_COMMIT").ok();
    let runtime_git = run_cmd_line("git", &["rev-parse", "HEAD"], Some(repo_root));
    let fs_git = if runtime_env.as_deref().and_then(|s| clean_nonempty(Some(s))).is_none()
        && runtime_git.is_none()
    {
        resolve_git_commit_from_fs(repo_root)
    } else {
        None
    };
    resolve_git_commit_with(
        runtime_env.as_deref(),
        runtime_git.as_deref(),
        fs_git.as_deref(),
        option_env!("CRV_BUILD_GIT_COMMIT"),
    )
}

pub fn parse_env_git_dirty(raw: Option<&str>) -> Option<bool> {
    let s = raw?.trim();
    if s.eq_ignore_ascii_case("true")
        || s == "1"
        || s.eq_ignore_ascii_case("yes")
        || s.eq_ignore_ascii_case("dirty")
    {
        Some(true)
    } else if s.eq_ignore_ascii_case("false")
        || s == "0"
        || s.eq_ignore_ascii_case("no")
        || s.eq_ignore_ascii_case("clean")
    {
        Some(false)
    } else {
        None
    }
}

pub fn build_source_tree_sha256() -> Option<(&'static str, usize)> {
    let sha = option_env!("CRV_BUILD_SOURCE_TREE_SHA256")
        .map(str::trim)
        .filter(|s| !s.is_empty())?;
    let cnt = option_env!("CRV_BUILD_SOURCE_FILE_COUNT")
        .and_then(|s| s.trim().parse::<usize>().ok())?;
    Some((sha, cnt))
}

pub fn build_cargo_lock_sha256() -> &'static str {
    option_env!("CRV_BUILD_CARGO_LOCK_SHA256")
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("unknown")
}

pub fn build_profile_name() -> &'static str {
    option_env!("CRV_BUILD_PROFILE")
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("unknown")
}

pub fn build_target_triple() -> &'static str {
    option_env!("CRV_BUILD_TARGET")
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("unknown")
}

pub fn build_git_dirty() -> Option<bool> {
    parse_env_git_dirty(option_env!("CRV_BUILD_GIT_DIRTY"))
}

pub fn query_git_dirty_raw(repo_root: &Path) -> Option<bool> {
    let out = Command::new("git")
        .args(["status", "--porcelain"])
        .current_dir(repo_root)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    Some(!String::from_utf8_lossy(&out.stdout).trim().is_empty())
}

pub fn resolve_git_dirty_with(
    runtime_env: Option<&str>,
    runtime_git_dirty: Option<bool>,
    build_dirty: Option<bool>,
    runtime_matches_build_source: Option<bool>,
) -> bool {
    if let Some(env_b) = parse_env_git_dirty(runtime_env) {
        return env_b;
    }
    match runtime_git_dirty {
        None => true,
        Some(rt_dirty) => {
            rt_dirty || build_dirty.unwrap_or(false) || (runtime_matches_build_source == Some(false))
        }
    }
}

pub fn check_git_dirty(repo_root: &Path) -> bool {
    if let Some(env_b) = parse_env_git_dirty(std::env::var("CRV_GIT_DIRTY").ok().as_deref()) {
        return env_b;
    }
    query_git_dirty_raw(repo_root).unwrap_or(true)
}

pub fn read_host_cpu_model() -> String {
    fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|txt| {
            txt.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split_once(':'))
                .map(|(_, v)| v.trim().to_string())
        })
        .unwrap_or_else(|| "unknown".to_string())
}

struct CoreProvenanceFields {
    git_commit: String,
    git_dirty: bool,
    source_tree_sha256: String,
    source_file_count: usize,
    cargo_lock_sha256: String,
    build_profile: String,
    build_target: String,
    runtime_checkout_sha256: Option<String>,
    runtime_checkout_file_count: Option<usize>,
    runtime_matches_build_source: Option<bool>,
}

pub fn assemble_core_provenance_with(
    repo_root: &Path,
    build_tree: Option<(&str, usize)>,
    build_lock: &str,
    build_profile: &str,
    build_target: &str,
    runtime_dirty_env: Option<&str>,
    runtime_git_dirty: Option<bool>,
    build_dirty: Option<bool>,
) -> (
    String,
    bool,
    String,
    usize,
    String,
    String,
    String,
    Option<String>,
    Option<usize>,
    Option<bool>,
) {
    let git_commit = resolve_git_commit(repo_root);
    let (rt_sha, rt_cnt) = compute_source_tree_sha256(repo_root);
    let has_checkout = rt_cnt > 0 || repo_root.join("crv-rust/crates").is_dir();
    let (runtime_checkout_sha256, runtime_checkout_file_count) = if has_checkout {
        (Some(rt_sha.clone()), Some(rt_cnt))
    } else {
        (None, None)
    };
    let (source_tree_sha256, source_file_count) = match build_tree {
        Some((sha, cnt)) => (sha.to_string(), cnt),
        None => (rt_sha, rt_cnt),
    };
    let runtime_matches_build_source = match (&runtime_checkout_sha256, runtime_checkout_file_count) {
        (Some(r_sha), Some(r_cnt)) => {
            Some(*r_sha == source_tree_sha256 && r_cnt == source_file_count)
        }
        _ => None,
    };
    let git_dirty = resolve_git_dirty_with(
        runtime_dirty_env,
        runtime_git_dirty,
        build_dirty,
        runtime_matches_build_source,
    );
    (
        git_commit,
        git_dirty,
        source_tree_sha256,
        source_file_count,
        build_lock.to_string(),
        build_profile.to_string(),
        build_target.to_string(),
        runtime_checkout_sha256,
        runtime_checkout_file_count,
        runtime_matches_build_source,
    )
}

fn collect_core_provenance(repo_root: &Path) -> CoreProvenanceFields {
    let runtime_dirty_env = std::env::var("CRV_GIT_DIRTY").ok();
    let runtime_git_dirty = query_git_dirty_raw(repo_root);
    let (
        git_commit,
        git_dirty,
        source_tree_sha256,
        source_file_count,
        cargo_lock_sha256,
        build_profile,
        build_target,
        runtime_checkout_sha256,
        runtime_checkout_file_count,
        runtime_matches_build_source,
    ) = assemble_core_provenance_with(
        repo_root,
        build_source_tree_sha256(),
        build_cargo_lock_sha256(),
        build_profile_name(),
        build_target_triple(),
        runtime_dirty_env.as_deref(),
        runtime_git_dirty,
        build_git_dirty(),
    );
    CoreProvenanceFields {
        git_commit,
        git_dirty,
        source_tree_sha256,
        source_file_count,
        cargo_lock_sha256,
        build_profile,
        build_target,
        runtime_checkout_sha256,
        runtime_checkout_file_count,
        runtime_matches_build_source,
    }
}

pub fn collect_csv_provenance_comment(
    repo_root: &Path,
    cpu_model: String,
    gpu_device: String,
) -> Result<String, String> {
    let core = collect_core_provenance(repo_root);
    let meta = CsvProvenanceMeta {
        git_commit: core.git_commit,
        git_dirty: core.git_dirty,
        source_tree_sha256: core.source_tree_sha256,
        source_file_count: core.source_file_count,
        cargo_lock_sha256: core.cargo_lock_sha256,
        build_profile: core.build_profile,
        build_target: core.build_target,
        runtime_checkout_sha256: core.runtime_checkout_sha256,
        runtime_checkout_file_count: core.runtime_checkout_file_count,
        runtime_matches_build_source: core.runtime_matches_build_source,
        cpu_model,
        gpu_device,
    };
    let json = serde_json::to_string(&meta).map_err(|e| e.to_string())?;
    Ok(format!("# provenance: {json}"))
}

pub fn collect_provenance(
    repo_root: &Path,
    profile: &str,
    seed: u64,
    cli_invocations: Vec<String>,
) -> Provenance {
    let timestamp_utc = run_cmd_line("date", &["-u", "+%Y-%m-%dT%H:%M:%SZ"], None)
        .unwrap_or_else(|| "unknown".to_string());
    let core = collect_core_provenance(repo_root);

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

    let cpu_model = read_host_cpu_model();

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
        git_commit: core.git_commit,
        git_dirty: core.git_dirty,
        source_tree_sha256: core.source_tree_sha256,
        source_file_count: core.source_file_count,
        cargo_lock_sha256: core.cargo_lock_sha256,
        build_profile: core.build_profile,
        build_target: core.build_target,
        runtime_checkout_sha256: core.runtime_checkout_sha256,
        runtime_checkout_file_count: core.runtime_checkout_file_count,
        runtime_matches_build_source: core.runtime_matches_build_source,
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

pub fn resolve_crv_bin_with(
    explicit: Option<&Path>,
    crv_bin_env: Option<&str>,
    current_exe: Option<&Path>,
    cargo_target_dir: Option<&str>,
    repo_root: &Path,
) -> Result<PathBuf, String> {
    let bin_name = format!("crv{}", std::env::consts::EXE_SUFFIX);
    let mut searched = Vec::new();

    if let Some(p) = explicit {
        if p.is_file() {
            return Ok(p.to_path_buf());
        }
        return Err(format!("specified --crv-bin `{}` does not exist", p.display()));
    }

    if let Some(env_p) = clean_nonempty(crv_bin_env) {
        let p = PathBuf::from(&env_p);
        if p.is_file() {
            return Ok(p);
        }
        searched.push(format!("CRV_BIN={}", p.display()));
    }

    if let Some(sib) = current_exe.and_then(|e| e.parent()).map(|d| d.join(&bin_name)) {
        if sib.is_file() {
            return Ok(sib);
        }
        searched.push(sib.display().to_string());
    }

    if let Some(target_dir) = clean_nonempty(cargo_target_dir) {
        let td = PathBuf::from(target_dir);
        for profile in ["release", "debug"] {
            let cand = td.join(profile).join(&bin_name);
            if cand.is_file() {
                return Ok(cand);
            }
            searched.push(cand.display().to_string());
        }
    }

    for profile in ["release", "debug"] {
        let cand = repo_root.join("crv-rust/target").join(profile).join(&bin_name);
        if cand.is_file() {
            return Ok(cand);
        }
        searched.push(cand.display().to_string());
    }

    Err(format!(
        "cannot locate `{bin_name}` binary; checked: {}",
        searched.join(", ")
    ))
}

/// Resolves the `crv` CLI binary in precedence order:
/// `--crv-bin` > `$CRV_BIN` > sibling beside `current_exe` > `$CARGO_TARGET_DIR/{release,debug}/crv`
/// > `<repo_root>/crv-rust/target/{release,debug}/crv`.
pub fn resolve_crv_bin(explicit: Option<&Path>, repo_root: &Path) -> Result<PathBuf, String> {
    let crv_bin_env = std::env::var("CRV_BIN").ok();
    let current_exe = std::env::current_exe().ok();
    let cargo_target_dir = std::env::var("CARGO_TARGET_DIR").ok();
    resolve_crv_bin_with(
        explicit,
        crv_bin_env.as_deref(),
        current_exe.as_deref(),
        cargo_target_dir.as_deref(),
        repo_root,
    )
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

pub fn write_csv_with_comment(
    path: &Path,
    comment_line: Option<&str>,
    header: &[&str],
    rows: &[Vec<String>],
) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("create_dir_all `{}`: {e}", parent.display()))?;
    }
    let mut out = String::new();
    if let Some(c) = comment_line {
        out.push_str(c.trim_end_matches(&['\r', '\n'][..]));
        out.push('\n');
    }
    let escaped_hdr: Vec<String> = header.iter().map(|h| csv_escape_field(h)).collect();
    out.push_str(&escaped_hdr.join(","));
    out.push('\n');
    for row in rows {
        let escaped_row: Vec<String> = row.iter().map(|cell| csv_escape_field(cell)).collect();
        out.push_str(&escaped_row.join(","));
        out.push('\n');
    }
    fs::write(path, out).map_err(|e| format!("write `{}`: {e}", path.display()))
}

pub fn write_csv_with_provenance(
    path: &Path,
    provenance: &Provenance,
    header: &[&str],
    rows: &[Vec<String>],
) -> Result<(), String> {
    let prov_json = serde_json::to_string(provenance).map_err(|e| e.to_string())?;
    let comment = format!("# provenance: {prov_json}");
    write_csv_with_comment(path, Some(&comment), header, rows)
}

pub fn write_json_pretty<T: Serialize>(path: &Path, value: &T) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("create_dir_all `{}`: {e}", parent.display()))?;
    }
    let body = serde_json::to_string_pretty(value).map_err(|e| e.to_string())?;
    fs::write(path, format!("{body}\n")).map_err(|e| format!("write `{}`: {e}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn git_commit_resolution_precedence_and_build_fallback() {
        assert_eq!(
            resolve_git_commit_with(Some(" env123 "), Some("git456"), Some("fs789"), Some("bld789")),
            "env123"
        );
        assert_eq!(
            resolve_git_commit_with(Some("  "), Some(" git456 "), Some("fs789"), Some("bld789")),
            "git456"
        );
        assert_eq!(
            resolve_git_commit_with(None, Some(""), Some(" fs789 "), Some("bld789")),
            "fs789"
        );
        assert_eq!(
            resolve_git_commit_with(None, None, Some(""), Some(" bld789 ")),
            "bld789"
        );
        assert_eq!(
            resolve_git_commit_with(None, None, None, Some("")),
            "unknown"
        );
        assert_eq!(resolve_git_commit_with(None, None, None, None), "unknown");

        // Build script injects non-empty commit in git checkouts / CRV_GIT_COMMIT builds
        let built = option_env!("CRV_BUILD_GIT_COMMIT").unwrap_or("");
        assert!(!built.is_empty(), "expected CRV_BUILD_GIT_COMMIT from build.rs");

        // Known FIPS 180-4 SHA-256 test vectors
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }
}
