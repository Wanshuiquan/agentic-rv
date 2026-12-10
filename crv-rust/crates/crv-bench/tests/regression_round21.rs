#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crv_bench::claim12::{parse_manifest_file_iter, run_claim12};
use crv_bench::claim3::run_claim3;
use crv_bench::claim4::{run_claim4, run_online_clone_worker, run_window_rss_worker};
use crv_bench::generators::{
    BitWidthKind, SkewKind, try_gen_helly_batch, try_gen_partitioned_trace, try_gen_temporal_trace,
};
use crv_bench::provenance::{
    collect_provenance, compute_source_tree_sha256, resolve_crv_bin_with, resolve_git_commit,
    resolve_git_commit_from_fs, try_alloc_vec, write_csv_with_provenance,
};

static BENCH_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct BenchTempDir(PathBuf);

impl BenchTempDir {
    fn new(tag: &str) -> Self {
        let seq = BENCH_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "crv_bench_r21_{tag}_{}_{}_{}",
            std::process::id(),
            seq,
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for BenchTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn parse_csv_record_rfc4180(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut chars = line.chars().peekable();
    let mut in_quotes = false;
    while let Some(c) = chars.next() {
        if in_quotes {
            if c == '"' {
                if chars.peek() == Some(&'"') {
                    chars.next();
                    cur.push('"');
                } else {
                    in_quotes = false;
                }
            } else {
                cur.push(c);
            }
        } else if c == '"' && cur.is_empty() {
            in_quotes = true;
        } else if c == ',' {
            out.push(std::mem::take(&mut cur));
        } else {
            cur.push(c);
        }
    }
    out.push(cur);
    out
}

#[test]
fn round23_major3_empty_manifest_and_zero_coverage_rejected() {
    assert!(
        parse_manifest_file_iter(r#"{"suite_version":"0.1","date":"2026-12-10","policies":[]}"#)
            .is_err(),
        "empty `policies` array must be rejected"
    );

    let tmp = BenchTempDir::new("empty_cov");
    let bdir = tmp.path().join("benchmarks");
    let pdir = bdir.join("policies");
    let odir = tmp.path().join("out");
    fs::create_dir_all(&pdir).unwrap();
    // Valid JSON policy list, but zero `core` policies -> claim1_rows is empty & micro_z3 == 0 -> coverage gate fails
    fs::write(
        pdir.join("manifest.json"),
        serde_json::json!({
            "suite_version": "0.1",
            "date": "2026-12-10",
            "policies": [{
                "id": "dog_only",
                "family": "dogwood",
                "engine": "dogwood",
                "policy_path": "policies/missing_unused.cedar",
                "description": "non-core placeholder",
                "expected_static_check": {},
                "required_event_schema": "none",
                "pinned_oracle_classification": "safe",
                "counterexample_refs": []
            }]
        })
        .to_string(),
    )
    .unwrap();
    let prov = collect_provenance(tmp.path(), "pilot", 42, vec![]);
    let res = run_claim12(tmp.path(), &bdir, &odir, Path::new("/bin/true"), &prov, 42);
    assert!(
        res.is_err(),
        "run_claim12 must reject zero core/CLI/micro coverage manifest"
    );
}

#[test]
fn round23_minor2_profile_strict_pilot_full_only() {
    let tmp = BenchTempDir::new("bad_profile");
    let bad_prov = collect_provenance(tmp.path(), "0", 1, vec![]);
    assert!(run_claim3(tmp.path(), &bad_prov, "0", 1).is_err());
    assert!(run_claim4(tmp.path(), &bad_prov, "0", 1).is_err());
    assert!(run_claim12(tmp.path(), tmp.path(), tmp.path(), Path::new("/bin/true"), &bad_prov, 1).is_err());

    let bin = env!("CARGO_BIN_EXE_crv-bench");
    for sub in ["run-all", "claim1-2", "claim3", "claim4"] {
        let out = Command::new(bin)
            .args([sub, "--profile", "0", "--out-dir"])
            .arg(tmp.path())
            .output()
            .expect("spawn crv-bench");
        assert_eq!(
            out.status.code(),
            Some(1),
            "`crv-bench {sub} --profile 0` must fail cleanly"
        );
    }
}

#[test]
fn round23_minor1_u64_max_no_panic_101() {
    assert!(try_alloc_vec::<u64>(usize::MAX, "test").is_err());
    assert!(try_gen_temporal_trace(1, usize::MAX, SkewKind::Uniform, BitWidthKind::SmallI128).is_err());
    assert!(try_gen_partitioned_trace(1, 3, usize::MAX, SkewKind::Uniform).is_err());
    assert!(try_gen_helly_batch(1, 3, usize::MAX, 1).is_err());
    assert!(run_online_clone_worker("helly_pure", usize::MAX).is_err());
    assert!(run_window_rss_worker(usize::MAX, 4, true, 1).is_err());

    let bin = env!("CARGO_BIN_EXE_crv-bench");
    let bad_cmds: &[&[&str]] = &[
        &["online-clone-worker", "--monitor", "helly_pure", "--n", "18446744073709551615"],
        &["window-rss-worker", "--n", "18446744073709551615", "--window", "4", "--stride", "1"],
        &["dogwood-rss-worker", "--engine", "in-memory", "--n", "18446744073709551615", "--window", "4"],
    ];
    for args in bad_cmds {
        let out = Command::new(bin).args(*args).output().expect("spawn crv-bench");
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected clean exit(1) (no exit 101 panic) for `{}`",
            args.join(" ")
        );
    }
}

#[test]
fn round23_minor3_packed_refs_and_linked_worktree_resolution() {
    let tmp = BenchTempDir::new("git_refs");
    let main_repo = tmp.path().join("main_repo");
    let git_dir = main_repo.join(".git");
    fs::create_dir_all(git_dir.join("worktrees/wt1")).unwrap();

    let sha_a = "1111111111111111111111111111111111111111";
    let sha_b = "2222222222222222222222222222222222222222";
    let sha_c = "3333333333333333333333333333333333333333";
    let sha_wt = "4444444444444444444444444444444444444444";

    fs::write(git_dir.join("HEAD"), "ref: refs/heads/feat/packed\n").unwrap();
    fs::write(
        git_dir.join("packed-refs"),
        format!(
            "# pack-refs with: peeled fully-peeled sorted\n\
             {sha_a} refs/heads/feat/packed-other\n\
             {sha_b} refs/heads/feat/packed\n\
             ^{sha_a}\n\
             {sha_wt} refs/heads/wt-branch\n"
        ),
    )
    .unwrap();
    assert_eq!(
        resolve_git_commit_from_fs(&main_repo).as_deref(),
        Some(sha_b)
    );

    // Advance packed-refs and confirm updated OID is observed
    fs::write(
        git_dir.join("packed-refs"),
        format!("{sha_c} refs/heads/feat/packed\n{sha_wt} refs/heads/wt-branch\n"),
    )
    .unwrap();
    assert_eq!(
        resolve_git_commit_from_fs(&main_repo).as_deref(),
        Some(sha_c)
    );
    if std::env::var_os("CRV_GIT_COMMIT").is_none() {
        assert_eq!(resolve_git_commit(&main_repo), sha_c);
    }

    // Linked worktree using `.git` file (`gitdir:`) + `commondir` resolving against shared `packed-refs`
    let wt_dir = tmp.path().join("linked_wt");
    fs::create_dir_all(&wt_dir).unwrap();
    fs::write(
        wt_dir.join(".git"),
        format!("gitdir: {}\n", git_dir.join("worktrees/wt1").display()),
    )
    .unwrap();
    fs::write(git_dir.join("worktrees/wt1/commondir"), "../..\n").unwrap();
    fs::write(git_dir.join("worktrees/wt1/HEAD"), "ref: refs/heads/wt-branch\n").unwrap();
    assert_eq!(
        resolve_git_commit_from_fs(&wt_dir).as_deref(),
        Some(sha_wt)
    );
}

#[test]
fn round23_minor4_source_tree_sha256_excludes_root_cargo_toml() {
    let tmp = BenchTempDir::new("src_hash");
    let setup = |root: &Path, cargo_toml_body: &str, extra_rs: &str| {
        fs::create_dir_all(root.join("crv-rust/crates/demo/src")).unwrap();
        fs::create_dir_all(root.join("crv-rust/crates/target")).unwrap();
        fs::create_dir_all(root.join("benchmarks/sub")).unwrap();
        fs::write(root.join("crv-rust/Cargo.toml"), cargo_toml_body).unwrap();
        fs::write(root.join("crv-rust/crates/demo/src/lib.rs"), extra_rs).unwrap();
        fs::write(root.join("crv-rust/crates/target/ignored.rs"), "bad").unwrap();
        fs::write(root.join("benchmarks/run_benchmarks.py"), "print(1)\n").unwrap();
        fs::write(root.join("benchmarks/sub/ignored.py"), "print(2)\n").unwrap();
    };

    let repo_a = tmp.path().join("repo_a");
    let repo_b = tmp.path().join("repo_b");
    let repo_c = tmp.path().join("repo_c");
    setup(&repo_a, "[workspace]\n[patch.crates-io]\nfoo = { path = \"x\" }\n", "pub fn a() {}");
    setup(&repo_b, "[workspace]\n", "pub fn a() {}");
    setup(&repo_c, "[workspace]\n", "pub fn b() {}");

    let (ha, ca) = compute_source_tree_sha256(&repo_a);
    let (hb, cb) = compute_source_tree_sha256(&repo_b);
    let (hc, cc) = compute_source_tree_sha256(&repo_c);
    assert_eq!(ca, 2);
    assert_eq!(cb, 2);
    assert_eq!(cc, 2);
    assert_eq!(ha, hb, "modifying root crv-rust/Cargo.toml must not alter source_tree_sha256");
    assert_ne!(ha, hc, "modifying crate .rs file must alter source_tree_sha256");
}

#[test]
fn round23_minor7_rfc4180_trial_comma_preserves_20_columns() {
    let tmp = BenchTempDir::new("csv_4180");
    let csv_path = tmp.path().join("escaped.csv");
    let prov = collect_provenance(tmp.path(), "pilot", 9, vec![]);
    let header: [&str; 20] = [
        "c0", "c1", "c2", "c3", "c4", "c5", "c6", "c7", "c8", "c9", "c10", "c11", "c12", "c13",
        "c14", "c15", "c16", "c17", "c18", "c19",
    ];
    let mut row: Vec<String> = (0..20).map(|i| format!("v{i}")).collect();
    row[0] = "trial,comma".to_string();
    row[1] = "quoted\"value".to_string();
    row[2] = "both,\"combo\"".to_string();
    write_csv_with_provenance(&csv_path, &prov, &header, &[row.clone()]).unwrap();

    let raw = fs::read_to_string(&csv_path).unwrap();
    let lines: Vec<&str> = raw
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(lines.len(), 2);
    assert_eq!(parse_csv_record_rfc4180(lines[0]).len(), 20);
    let parsed_row = parse_csv_record_rfc4180(lines[1]);
    assert_eq!(parsed_row.len(), 20);
    assert_eq!(parsed_row, row);
}

#[test]
fn round23_minor11_resolve_crv_bin_precedence_and_cargo_target_dir() {
    let tmp = BenchTempDir::new("crv_bin");
    let repo_root = tmp.path().join("repo");
    let repo_rel = repo_root.join("crv-rust/target/release");
    let td_dbg = tmp.path().join("custom_target/debug");
    let td_rel = tmp.path().join("custom_target/release");
    let sibling_dir = tmp.path().join("sibling_dir");
    let env_dir = tmp.path().join("env_dir");
    let explicit_dir = tmp.path().join("explicit_dir");

    for d in [&repo_rel, &td_dbg, &td_rel, &sibling_dir, &env_dir, &explicit_dir] {
        fs::create_dir_all(d).unwrap();
    }
    let bin_name = format!("crv{}", std::env::consts::EXE_SUFFIX);
    let repo_crv = repo_rel.join(&bin_name);
    let td_dbg_crv = td_dbg.join(&bin_name);
    let td_rel_crv = td_rel.join(&bin_name);
    let sib_exe = sibling_dir.join(format!("crv-bench{}", std::env::consts::EXE_SUFFIX));
    let sib_crv = sibling_dir.join(&bin_name);
    let env_crv = env_dir.join(&bin_name);
    let exp_crv = explicit_dir.join(&bin_name);

    for f in [&repo_crv, &td_dbg_crv, &td_rel_crv, &sib_exe, &sib_crv, &env_crv, &exp_crv] {
        fs::write(f, b"stub").unwrap();
    }

    let td_root = tmp.path().join("custom_target");
    let td_str = td_root.to_string_lossy().into_owned();
    let env_str = env_crv.to_string_lossy().into_owned();

    // 1. --crv-bin wins over everything
    assert_eq!(
        resolve_crv_bin_with(Some(&exp_crv), Some(&env_str), Some(&sib_exe), Some(&td_str), &repo_root).unwrap(),
        exp_crv
    );
    // 2. $CRV_BIN wins over sibling and CARGO_TARGET_DIR
    assert_eq!(
        resolve_crv_bin_with(None, Some(&env_str), Some(&sib_exe), Some(&td_str), &repo_root).unwrap(),
        env_crv
    );
    // 3. Sibling beside current_exe wins over CARGO_TARGET_DIR and repo_root/crv-rust/target
    assert_eq!(
        resolve_crv_bin_with(None, None, Some(&sib_exe), Some(&td_str), &repo_root).unwrap(),
        sib_crv
    );
    // 4. CARGO_TARGET_DIR/release wins over debug and repo_root fallback when sibling absent
    fs::remove_file(&sib_crv).unwrap();
    assert_eq!(
        resolve_crv_bin_with(None, None, Some(&sib_exe), Some(&td_str), &repo_root).unwrap(),
        td_rel_crv
    );
    // 5. CARGO_TARGET_DIR/debug used if release absent
    fs::remove_file(&td_rel_crv).unwrap();
    assert_eq!(
        resolve_crv_bin_with(None, None, Some(&sib_exe), Some(&td_str), &repo_root).unwrap(),
        td_dbg_crv
    );
    // 6. repo_root/crv-rust/target/release fallback when CARGO_TARGET_DIR absent
    assert_eq!(
        resolve_crv_bin_with(None, None, Some(&sib_exe), None, &repo_root).unwrap(),
        repo_crv
    );
}
