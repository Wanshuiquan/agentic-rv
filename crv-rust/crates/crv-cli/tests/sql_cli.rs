#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crv_core::iter_json::IterJsonValue;

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "crv_sql_cli_{tag}_{}_{}",
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .expect("workspace root")
        .to_path_buf()
}

fn run_crv(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_crv"))
        .args(args)
        .output()
        .expect("spawn crv binary");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

fn parse_verdicts(json_str: &str) -> Vec<bool> {
    let root = IterJsonValue::parse_unique(json_str, "cli_report").expect("valid JSON");
    let arr = root
        .get("traces")
        .and_then(IterJsonValue::as_array)
        .expect("traces array");
    assert_eq!(arr.len(), 1);
    arr[0]
        .get("verdicts")
        .and_then(IterJsonValue::as_array)
        .expect("verdicts array")
        .iter()
        .map(|v| v.as_bool().expect("bool verdict"))
        .collect()
}

#[test]
fn eval_sql_lra_parity_and_print_sql() {
    let root = repo_root();
    let policy = root.join("benchmarks/policies/suite2/q_cross_since.json");
    let trace = root.join("benchmarks/traces/suite2/q_cross_split_trap.jsonl");
    let p = policy.to_str().unwrap();
    let t = trace.to_str().unwrap();

    let (c_core, out_core, err_core) = run_crv(&["eval-core", "--policy", p, "--trace", t, "--json"]);
    assert_eq!(c_core, 0, "eval-core failed: {err_core}");
    let v_core = parse_verdicts(&out_core);
    assert_eq!(v_core, vec![true, true, false]);

    for mode in ["optimized", "reference"] {
        let (c, out, err) = run_crv(&[
            "eval-sql",
            "--policy",
            p,
            "--trace",
            t,
            "--plan-mode",
            mode,
            "--print-sql",
            "--threads",
            "2",
            "--json",
        ]);
        assert_eq!(c, 0, "eval-sql ({mode}) failed: {err}");
        let parsed = IterJsonValue::parse_unique(&out, "eval-sql").unwrap();
        assert_eq!(parsed.get("backend_kind").and_then(IterJsonValue::as_str), Some("lra"));
        assert_eq!(parsed.get("plan_mode").and_then(IterJsonValue::as_str), Some(mode));
        assert_eq!(parsed.get("threads").and_then(IterJsonValue::as_i64), Some(2));
        assert!(parsed.get("preview_sql").and_then(IterJsonValue::as_str).is_some_and(|s| !s.is_empty()));
        assert!(
            parsed
                .get("traces")
                .and_then(IterJsonValue::as_array)
                .and_then(|a| a.first())
                .and_then(|tr| tr.get("sql_text"))
                .and_then(IterJsonValue::as_str)
                .is_some_and(|s| !s.is_empty())
        );
        assert_eq!(parse_verdicts(&out), v_core);
    }

    let (c_plain, out_plain, err_plain) =
        run_crv(&["eval-sql", "--policy", p, "--trace", t, "--print-sql"]);
    assert_eq!(c_plain, 0, "plain eval-sql failed: {err_plain}");
    assert!(out_plain.contains("DuckDB"));
    assert!(out_plain.contains("--- preview SQL ---"));
    assert!(out_plain.contains("--- executed SQL"));
}

#[test]
fn eval_sql_nra_auto_and_explicit_parity() {
    let root = repo_root();
    let policy = root.join("benchmarks/policies/suite3_nra/q_energy.json");
    let trace = root.join("benchmarks/traces/suite3_nra/q_energy_violation.jsonl");
    let p = policy.to_str().unwrap();
    let t = trace.to_str().unwrap();

    for rqc in ["auto", "nra"] {
        for mode in ["optimized", "reference"] {
            let (c, out, err) = run_crv(&[
                "eval-sql",
                "--policy",
                p,
                "--trace",
                t,
                "--rqc",
                rqc,
                "--plan-mode",
                mode,
                "--json",
            ]);
            assert_eq!(c, 0, "eval-sql NRA ({rqc}/{mode}) failed: {err}");
            let parsed = IterJsonValue::parse_unique(&out, "eval-sql-nra").unwrap();
            assert_eq!(parsed.get("backend_kind").and_then(IterJsonValue::as_str), Some("nra"));
            assert_eq!(parse_verdicts(&out), vec![true, false, true]);
        }
    }
}

#[test]
fn eval_lia_sql_parity_with_eval_lia() {
    let root = repo_root();
    let tmp = TempDirGuard::new("lia_parity");
    // Equivalent to suite2/q_split_lia.json in crv-cli's IntFormulaSpec schema.
    let policy = tmp.path().join("q_split_lia_cli.json");
    fs::write(
        &policy,
        r#"{
          "kind": "ex_z",
          "inner": {
            "kind": "conj",
            "lhs": {
              "kind": "atom",
              "atom": {
                "kind": "congr",
                "expr": {"kind": "var", "id": 0},
                "modulus": 2,
                "rem": 0
              }
            },
            "rhs": {
              "kind": "neg",
              "inner": {
                "kind": "once",
                "interval": {"left": 0, "right": 10, "left_open": false, "right_open": false},
                "inner": {
                  "kind": "ex_adom",
                  "inner": {
                    "kind": "ex_adom",
                    "inner": {
                      "kind": "conj",
                      "lhs": {"kind": "rel", "rel": "0", "args": [1, 0]},
                      "rhs": {
                        "kind": "neg",
                        "inner": {
                          "kind": "conj",
                          "lhs": {
                            "kind": "atom",
                            "atom": {
                              "kind": "cmp",
                              "op": "le",
                              "lhs": {"kind": "var", "id": 1},
                              "rhs": {"kind": "var", "id": 2}
                            }
                          },
                          "rhs": {
                            "kind": "atom",
                            "atom": {
                              "kind": "cmp",
                              "op": "le",
                              "lhs": {"kind": "var", "id": 2},
                              "rhs": {"kind": "var", "id": 0}
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }"#,
    )
    .unwrap();
    let trace = root.join("benchmarks/traces/suite2/q_split_lra_sat_lia_unsat.jsonl");
    let p = policy.to_str().unwrap();
    let t = trace.to_str().unwrap();

    let (c_lia, out_lia, err_lia) = run_crv(&["eval-lia", "--policy", p, "--trace", t, "--json"]);
    assert_eq!(c_lia, 0, "eval-lia failed: {err_lia}");
    let v_lia = parse_verdicts(&out_lia);
    assert_eq!(v_lia, vec![true, false, true]);

    for mode in ["optimized", "reference"] {
        let (c, out, err) = run_crv(&[
            "eval-lia-sql",
            "--policy",
            p,
            "--trace",
            t,
            "--plan-mode",
            mode,
            "--json",
        ]);
        assert_eq!(c, 0, "eval-lia-sql ({mode}) failed: {err}");
        let parsed = IterJsonValue::parse_unique(&out, "eval-lia-sql").unwrap();
        assert_eq!(parsed.get("backend_kind").and_then(IterJsonValue::as_str), Some("lia"));
        assert_eq!(parse_verdicts(&out), v_lia);
    }
}

#[test]
fn eval_sql_env_and_sep_tp_and_error_cases() {
    let tmp = TempDirGuard::new("env_sep_tp");
    let env_pol = tmp.path().join("env_pol.json");
    fs::write(
        &env_pol,
        r#"{"kind":"ex_adom","inner":{"kind":"conj","lhs":{"kind":"rel","rel":"R","args":[0]},"rhs":{"kind":"atom","op":"eq","lhs":{"kind":"var","id":0},"rhs":{"kind":"var","id":1}}}}"#,
    )
    .unwrap();
    let env_tr = tmp.path().join("env_tr.jsonl");
    fs::write(
        &env_tr,
        "{\"ts\":0,\"relations\":{\"R\":[[7]]}}\n{\"ts\":1,\"relations\":{\"R\":[[8]]}}\n",
    )
    .unwrap();
    let (c, out, err) = run_crv(&[
        "eval-sql",
        "--policy",
        env_pol.to_str().unwrap(),
        "--trace",
        env_tr.to_str().unwrap(),
        "--env",
        "[7]",
        "--json",
    ]);
    assert_eq!(c, 0, "eval-sql --env failed: {err}");
    assert_eq!(parse_verdicts(&out), vec![true, false]);

    // sep_tp with ExR binding tp(v)
    let sep_pol = tmp.path().join("sep_pol.json");
    fs::write(
        &sep_pol,
        r#"{"kind":"ex_r","inner":{"kind":"conj","lhs":{"kind":"tp","var":0},"rhs":{"kind":"atom","op":"eq","lhs":{"kind":"var","id":0},"rhs":{"kind":"const","value":1}}}}"#,
    )
    .unwrap();
    let sep_ok_tr = tmp.path().join("sep_ok.jsonl");
    fs::write(
        &sep_ok_tr,
        "{\"ts\":0,\"relations\":{\"D\":[[0],[1]]}}\n{\"ts\":1,\"relations\":{}}\n",
    )
    .unwrap();
    let (c_ok, out_ok, err_ok) = run_crv(&[
        "eval-sql",
        "--policy",
        sep_pol.to_str().unwrap(),
        "--trace",
        sep_ok_tr.to_str().unwrap(),
        "--rqc",
        "lra",
        "--sep-tp",
        "--json",
    ]);
    assert_eq!(c_ok, 0, "eval-sql --sep-tp ok failed: {err_ok}");
    assert_eq!(parse_verdicts(&out_ok), vec![false, true]);

    // sep_tp fails when global timepoints are absent from active data domain
    let sep_bad_tr = tmp.path().join("sep_bad.jsonl");
    fs::write(
        &sep_bad_tr,
        "{\"ts\":0,\"relations\":{\"D\":[[0]]}}\n{\"ts\":1,\"relations\":{}}\n",
    )
    .unwrap();
    let (c_bad, _, err_bad) = run_crv(&[
        "eval-sql",
        "--policy",
        sep_pol.to_str().unwrap(),
        "--trace",
        sep_bad_tr.to_str().unwrap(),
        "--rqc",
        "lra",
        "--sep-tp",
    ]);
    assert_ne!(c_bad, 0);
    assert!(err_bad.contains("timepoints"), "unexpected error: {err_bad}");

    // Flag and policy validation errors
    let root = repo_root();
    let bad_iv = root.join("benchmarks/policies/p2_4b_err_malformed_interval.json");
    let empty_tr = root.join("benchmarks/traces/micro/empty_core.json");
    let q_cross = root.join("benchmarks/policies/suite2/q_cross_since.json");
    let q_cross_tr = root.join("benchmarks/traces/suite2/q_cross_split_trap.jsonl");

    assert_ne!(
        run_crv(&[
            "eval-sql",
            "--policy",
            q_cross.to_str().unwrap(),
            "--trace",
            q_cross_tr.to_str().unwrap(),
            "--sep-tp",
        ])
        .0,
        0
    );
    assert_ne!(
        run_crv(&[
            "eval-sql",
            "--policy",
            q_cross.to_str().unwrap(),
            "--trace",
            q_cross_tr.to_str().unwrap(),
            "--threads",
            "0",
        ])
        .0,
        0
    );
    assert_ne!(
        run_crv(&[
            "eval-sql",
            "--policy",
            q_cross.to_str().unwrap(),
            "--trace",
            q_cross_tr.to_str().unwrap(),
            "--plan-mode",
            "invalid",
        ])
        .0,
        0
    );
    assert_ne!(
        run_crv(&[
            "eval-sql",
            "--policy",
            bad_iv.to_str().unwrap(),
            "--trace",
            q_cross_tr.to_str().unwrap(),
        ])
        .0,
        0
    );
    assert_ne!(
        run_crv(&[
            "eval-sql",
            "--policy",
            q_cross.to_str().unwrap(),
            "--trace",
            empty_tr.to_str().unwrap(),
        ])
        .0,
        0
    );
}
