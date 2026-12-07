#![recursion_limit = "512"]

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("crv_cli_test_{}_{tag}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_crv")
}

#[test]
fn cli_compile_once_calibration_offset_across_unseen_traces() {
    let dir = temp_dir("calibration");
    let policy_path = dir.join("calibration.json");
    let trace_ok_path = dir.join("trace_ok.jsonl");
    let trace_bad_path = dir.join("trace_bad.json");

    // Calibration offset invariant:
    // ∃ c ∈ ℝ. ¬ Once_[0, 5] ( ∃x ∈ adom. ∃y ∈ adom. M(x, y) ∧ ¬(|(y - x) - c| <= 1/4) )
    // Under ExAdom(y) under ExAdom(x) under ExR(c): y = var 0, x = var 1, c = var 2.
    let diff_minus_c = serde_json::json!({
        "kind": "sub",
        "lhs": { "kind": "sub", "lhs": { "kind": "var", "id": 0 }, "rhs": { "kind": "var", "id": 1 } },
        "rhs": { "kind": "var", "id": 2 }
    });
    let policy_json = serde_json::json!({
        "kind": "ex_r",
        "inner": {
            "kind": "neg",
            "inner": {
                "kind": "once",
                "interval": { "left": 0, "right": 5 },
                "inner": {
                    "kind": "ex_adom",
                    "inner": {
                        "kind": "ex_adom",
                        "inner": {
                            "kind": "conj",
                            "lhs": { "kind": "rel", "rel": "M", "args": [1, 0] },
                            "rhs": {
                                "kind": "neg",
                                "inner": {
                                    "kind": "conj",
                                    "lhs": {
                                        "kind": "atom",
                                        "op": "le",
                                        "lhs": diff_minus_c,
                                        "rhs": { "kind": "const", "value": "1/4" }
                                    },
                                    "rhs": {
                                        "kind": "atom",
                                        "op": "ge",
                                        "lhs": diff_minus_c,
                                        "rhs": { "kind": "const", "value": "-1/4" }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    });
    fs::write(&policy_path, serde_json::to_string_pretty(&policy_json).unwrap()).unwrap();

    // Trace 1 (JSONL): pairs with diffs 10.1 and 10.5 (spread 0.4 <= 0.5, witness c = 10.3 satisfies!).
    let trace_ok_jsonl = r#"{"ts": 0, "relations": {"M": [[0, "10.1"]]}}
{"ts": 3, "relations": {"M": [[2, "12.5"]]}}
"#;
    fs::write(&trace_ok_path, trace_ok_jsonl).unwrap();

    // Trace 2 (JSON): pairs with diffs 1/1 and 7/4 (spread 3/4 > 1/2, no witness c exists!).
    let trace_bad_json = serde_json::json!({
        "base_idx": 10,
        "events": [
            { "ts": "0", "relations": { "M": [[1, 2]] } },
            { "ts": "4", "relations": { "M": [[1, "11/4"]] } }
        ]
    });
    fs::write(&trace_bad_path, serde_json::to_string_pretty(&trace_bad_json).unwrap()).unwrap();

    let check_out = Command::new(bin_path())
        .args(["check-policy", "--policy", policy_path.to_str().unwrap(), "--json"])
        .output()
        .unwrap();
    assert!(check_out.status.success(), "{:?}", check_out);
    let check_json: serde_json::Value = serde_json::from_slice(&check_out.stdout).unwrap();
    assert_eq!(check_json["valid"], true);
    assert_eq!(check_json["past_only"], true);
    assert_eq!(check_json["past_horizon"], "5");
    assert_eq!(check_json["future_horizon"], "0");

    // Compile ONCE and evaluate BOTH unseen traces in a single CLI invocation.
    let eval_out = Command::new(bin_path())
        .args([
            "eval-core",
            "--policy",
            policy_path.to_str().unwrap(),
            "--trace",
            trace_ok_path.to_str().unwrap(),
            "--trace",
            trace_bad_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(eval_out.status.success(), "{}", String::from_utf8_lossy(&eval_out.stderr));
    let report: serde_json::Value = serde_json::from_slice(&eval_out.stdout).unwrap();
    assert_eq!(report["past_horizon"], "5");
    assert_eq!(report["traces"][0]["verdicts"], serde_json::json!([true, true]));
    assert_eq!(report["traces"][1]["base_idx"], 10);
    assert_eq!(report["traces"][1]["verdicts"], serde_json::json!([true, false]));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_check_policy_structured_rejections() {
    let dir = temp_dir("rejections");
    let cases = vec![
        (
            "non_affine",
            serde_json::json!({
                "kind": "ex_r",
                "inner": {
                    "kind": "atom",
                    "op": "eq",
                    "lhs": { "kind": "mul", "lhs": { "kind": "var", "id": 0 }, "rhs": { "kind": "var", "id": 0 } },
                    "rhs": { "kind": "const", "value": 2 }
                }
            }),
            "NonAffineProduct",
        ),
        (
            "malformed_interval",
            serde_json::json!({
                "kind": "once",
                "interval": { "left": -1, "right": 2 },
                "inner": { "kind": "rel", "rel": "P", "args": [] }
            }),
            "MalformedInterval",
        ),
        (
            "unbounded_horizon",
            serde_json::json!({
                "kind": "eventually",
                "interval": { "left": 0, "right": null },
                "inner": { "kind": "rel", "rel": "P", "args": [] }
            }),
            "UnboundedHorizon",
        ),
        (
            "unguarded_adom",
            serde_json::json!({
                "kind": "ex_adom",
                "inner": { "kind": "neg", "inner": { "kind": "rel", "rel": "R", "args": [0] } }
            }),
            "UnguardedAdom",
        ),
    ];

    for (name, body, expected_err) in cases {
        let p = dir.join(format!("{name}.json"));
        fs::write(&p, serde_json::to_string(&body).unwrap()).unwrap();
        let out = Command::new(bin_path())
            .args(["check-policy", "--policy", p.to_str().unwrap(), "--json"])
            .output()
            .unwrap();
        assert!(!out.status.success(), "{name} should exit non-zero");
        let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(parsed["valid"], false);
        let err_str = parsed["error"].as_str().unwrap();
        assert!(err_str.contains(expected_err), "{name}: got {err_str}");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_eval_temporal_mode_parity_and_dogwood() {
    let dir = temp_dir("temporal_dogwood");
    let t_trace = dir.join("temporal.jsonl");
    fs::write(
        &t_trace,
        "{\"ts\": \"0\", \"theta\": true, \"eta\": true}\n\
         {\"ts\": \"3/2\", \"theta\": true, \"eta\": false}\n\
         {\"ts\": \"4\", \"theta\": true, \"eta\": false}\n\
         {\"ts\": \"5\", \"theta\": false, \"eta\": true}\n",
    )
    .unwrap();

    let iv = "{\"left\": 0, \"right\": \"5/2\", \"left_open\": false, \"right_open\": false}";
    let mut outputs = Vec::new();
    for mode in [
        "merge",
        "bsearch",
        "since-queue",
        "single-anchor",
        "cuda-sim-bsearch",
        "cuda-sim-merge",
        "cuda-hw-bsearch",
        "cuda-hw-merge",
    ] {
        let out = Command::new(bin_path())
            .args([
                "eval-temporal",
                "--trace",
                t_trace.to_str().unwrap(),
                "--op",
                "since",
                "--interval",
                iv,
                "--mode",
                mode,
                "--json",
            ])
            .output()
            .unwrap();
        assert!(out.status.success(), "{mode}: {}", String::from_utf8_lossy(&out.stderr));
        let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        outputs.push(parsed["verdicts"].clone());
    }
    assert_eq!(outputs[0], serde_json::json!([true, true, false, true]));
    for v in &outputs[1..] {
        assert_eq!(v, &outputs[0]);
    }

    let dw_policy = dir.join("dw_policy.json");
    let dw_trace = dir.join("dw_trace.jsonl");
    let dw_bad_trace = dir.join("dw_bad_trace.jsonl");
    let pol_json = serde_json::json!({
        "partition_keys": [["user"]],
        "leaves": [{
            "id": "leaf_prev",
            "formula": {
                "kind": "formerly",
                "window": { "amount": 10, "unit": "seconds" },
                "inner": {
                    "kind": "predicate",
                    "identity": { "namespace": [], "action": "Auth", "kind": "call" },
                    "args": []
                }
            }
        }]
    });
    fs::write(&dw_policy, serde_json::to_string(&pol_json).unwrap()).unwrap();
    fs::write(
        &dw_trace,
        "{\"ts\": 10, \"identity\": {\"action\": \"Auth\", \"kind\": \"call\"}, \"fields\": [[\"user\", {\"type\": \"str\", \"value\": \"alice\"}]]}\n\
         {\"ts\": 15, \"identity\": {\"action\": \"Tool\", \"kind\": \"call\"}, \"fields\": [[\"user\", {\"type\": \"str\", \"value\": \"alice\"}]]}\n",
    )
    .unwrap();
    fs::write(
        &dw_bad_trace,
        "{\"ts\": 15, \"identity\": {\"action\": \"Auth\", \"kind\": \"call\"}, \"fields\": [[\"user\", {\"type\": \"str\", \"value\": \"alice\"}]]}\n\
         {\"ts\": 10, \"identity\": {\"action\": \"Tool\", \"kind\": \"call\"}, \"fields\": [[\"user\", {\"type\": \"str\", \"value\": \"alice\"}]]}\n",
    )
    .unwrap();

    let ok_dw = Command::new(bin_path())
        .args([
            "eval-dogwood",
            "--policy",
            dw_policy.to_str().unwrap(),
            "--trace",
            dw_trace.to_str().unwrap(),
            "--partition",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(ok_dw.status.success(), "{}", String::from_utf8_lossy(&ok_dw.stderr));
    let parsed_dw: serde_json::Value = serde_json::from_slice(&ok_dw.stdout).unwrap();
    assert_eq!(parsed_dw["leaf_verdicts"]["leaf_prev"], true);

    let bad_dw = Command::new(bin_path())
        .args([
            "eval-dogwood",
            "--policy",
            dw_policy.to_str().unwrap(),
            "--trace",
            dw_bad_trace.to_str().unwrap(),
            "--partition",
        ])
        .output()
        .unwrap();
    assert!(!bad_dw.status.success());
    let err_txt = String::from_utf8_lossy(&bad_dw.stderr);
    assert!(err_txt.contains("Nonconforming"), "got: {err_txt}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_regressions_partition_isolation_json_errors_and_base_idx_overflow() {
    let dir = temp_dir("regressions");

    // [C-1] Cross-tenant Alice Auth@10 then Bob Tool@15 under --partition across ALL 3 eval modes.
    let dw_policy = dir.join("dw_policy.json");
    let dw_cross = dir.join("dw_cross.jsonl");
    let pol_json = serde_json::json!({
        "partition_keys": [["user"]],
        "leaves": [{
            "id": "leaf_prev",
            "formula": {
                "kind": "formerly",
                "window": { "amount": 10, "unit": "seconds" },
                "inner": {
                    "kind": "predicate",
                    "identity": { "namespace": [], "action": "Auth", "kind": "call" },
                    "args": []
                }
            }
        }]
    });
    fs::write(&dw_policy, serde_json::to_string(&pol_json).unwrap()).unwrap();
    fs::write(
        &dw_cross,
        "{\"ts\": 10, \"identity\": {\"action\": \"Auth\", \"kind\": \"call\"}, \"fields\": [[\"user\", {\"type\": \"str\", \"value\": \"alice\"}]]}\n\
         {\"ts\": 15, \"identity\": {\"action\": \"Tool\", \"kind\": \"call\"}, \"fields\": [[\"user\", {\"type\": \"str\", \"value\": \"bob\"}]]}\n",
    )
    .unwrap();
    for mode in ["adapter", "bool", "rows"] {
        let out = Command::new(bin_path())
            .args([
                "eval-dogwood",
                "--policy",
                dw_policy.to_str().unwrap(),
                "--trace",
                dw_cross.to_str().unwrap(),
                "--eval-mode",
                mode,
                "--partition",
                "--json",
            ])
            .output()
            .unwrap();
        assert!(out.status.success(), "{mode}: {}", String::from_utf8_lossy(&out.stderr));
        let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(parsed["leaf_verdicts"]["leaf_prev"], false, "cross-tenant leak in mode `{mode}`");
    }

    // [M-13] Container errors must NOT silently fall back to JSONL.
    let bad_temp_obj = dir.join("bad_temp_obj.json");
    fs::write(
        &bad_temp_obj,
        r#"{"events":"wrong","ts":0,"theta":true,"eta":true}"#,
    )
    .unwrap();
    let out1 = Command::new(bin_path())
        .args([
            "eval-temporal",
            "--trace",
            bad_temp_obj.to_str().unwrap(),
            "--op",
            "since",
            "--interval",
            r#"{"left":0,"right":1}"#,
            "--mode",
            "merge",
        ])
        .output()
        .unwrap();
    assert!(!out1.status.success(), "malformed `events` container must fail");

    let bad_temp_float = dir.join("bad_temp_float.json");
    fs::write(
        &bad_temp_float,
        "{\n  \"events\": [\n    { \"ts\": 1.5, \"theta\": true, \"eta\": true }\n  ]\n}\n",
    )
    .unwrap();
    let out2 = Command::new(bin_path())
        .args([
            "eval-temporal",
            "--trace",
            bad_temp_float.to_str().unwrap(),
            "--op",
            "since",
            "--interval",
            r#"{"left":0,"right":1}"#,
            "--mode",
            "merge",
        ])
        .output()
        .unwrap();
    assert!(!out2.status.success());
    let err2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        err2.contains("container"),
        "expected container diagnostic rather than JSONL fallback, got: {err2}"
    );

    // [M-2] base_idx + ts.len() overflow must return structured exit error (not panic 101).
    let tp_pol = dir.join("tp_pol.json");
    let overflow_trace = dir.join("overflow_trace.json");
    fs::write(&tp_pol, serde_json::json!({ "kind": "tp", "var": 0 }).to_string()).unwrap();
    fs::write(
        &overflow_trace,
        format!(
            "{{\"base_idx\": {}, \"events\": [{{\"ts\": 0}}, {{\"ts\": 1}}]}}",
            usize::MAX
        ),
    )
    .unwrap();
    let out3 = Command::new(bin_path())
        .args([
            "eval-core",
            "--policy",
            tp_pol.to_str().unwrap(),
            "--trace",
            overflow_trace.to_str().unwrap(),
            "--env",
            "[0]",
        ])
        .output()
        .unwrap();
    assert_eq!(out3.status.code(), Some(1), "expected clean error exit 1, stderr: {}", String::from_utf8_lossy(&out3.stderr));
    let err3 = String::from_utf8_lossy(&out3.stderr);
    assert!(err3.contains("overflows usize"), "got: {err3}");

    let _ = fs::remove_dir_all(&dir);
}
