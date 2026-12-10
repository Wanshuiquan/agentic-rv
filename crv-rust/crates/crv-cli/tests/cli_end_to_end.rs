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

    // Minor 4: reject duplicate object keys (`{"kind":"tp","var":0,"var":1}`) across policies & traces.
    let dup_pol = dir.join("dup_pol.json");
    fs::write(&dup_pol, r#"{"kind":"tp","var":0,"var":1}"#).unwrap();
    let out_dup_pol = Command::new(bin_path())
        .args(["check-policy", "--policy", dup_pol.to_str().unwrap(), "--json"])
        .output()
        .unwrap();
    assert!(!out_dup_pol.status.success(), "duplicate policy field must fail");
    let err_dup_pol = String::from_utf8_lossy(&out_dup_pol.stderr);
    assert!(
        err_dup_pol.contains("duplicate field `var`"),
        "expected duplicate field error, got: {err_dup_pol}"
    );

    let dup_trace = dir.join("dup_trace.json");
    fs::write(
        &dup_trace,
        r#"{"events":[{"ts":0,"relations":{"R":[[0]],"R":[[1]]}}]}"#,
    )
    .unwrap();
    let out_dup_tr = Command::new(bin_path())
        .args([
            "eval-core",
            "--policy",
            tp_pol.to_str().unwrap(),
            "--trace",
            dup_trace.to_str().unwrap(),
            "--env",
            "[0]",
        ])
        .output()
        .unwrap();
    assert!(!out_dup_tr.status.success(), "duplicate trace relation key must fail");
    let err_dup_tr = String::from_utf8_lossy(&out_dup_tr.stderr);
    assert!(
        err_dup_tr.contains("duplicate field `R`"),
        "expected duplicate field error on relations, got: {err_dup_tr}"
    );

    // Minor 3: reject JSON float constant `0.5` across check-policy and eval-core.
    let float_pol = dir.join("float_pol.json");
    fs::write(
        &float_pol,
        r#"{"kind":"atom","op":"eq","lhs":{"kind":"const","value":0.5},"rhs":{"kind":"const","value":0}}"#,
    )
    .unwrap();
    let out_float_pol = Command::new(bin_path())
        .args(["check-policy", "--policy", float_pol.to_str().unwrap(), "--json"])
        .output()
        .unwrap();
    assert!(!out_float_pol.status.success(), "JSON float constant 0.5 must be rejected");
    let err_float_pol = String::from_utf8_lossy(&out_float_pol.stderr);
    assert!(
        err_float_pol.contains("expected signed 64-bit integer for RationalSpec"),
        "expected integer rejection for 0.5, got: {err_float_pol}"
    );

    let valid_trace_0 = dir.join("valid_trace_0.json");
    fs::write(&valid_trace_0, r#"[{"ts":0}]"#).unwrap();
    let out_float_eval = Command::new(bin_path())
        .args([
            "eval-core",
            "--policy",
            float_pol.to_str().unwrap(),
            "--trace",
            valid_trace_0.to_str().unwrap(),
            "--env",
            "[0]",
        ])
        .output()
        .unwrap();
    assert!(!out_float_eval.status.success(), "eval-core must reject JSON float 0.5");
    let err_float_eval = String::from_utf8_lossy(&out_float_eval.stderr);
    assert!(
        err_float_eval.contains("expected signed 64-bit integer for RationalSpec"),
        "expected RationalSpec float rejection, got: {err_float_eval}"
    );

    let dup_jsonl = dir.join("dup_jsonl.jsonl");
    fs::write(&dup_jsonl, "{\"ts\":0,\"ts\":1}\n{\"ts\":2}\n").unwrap();
    let out_dup_jsonl = Command::new(bin_path())
        .args([
            "eval-core",
            "--policy",
            tp_pol.to_str().unwrap(),
            "--trace",
            dup_jsonl.to_str().unwrap(),
            "--env",
            "[0]",
        ])
        .output()
        .unwrap();
    assert!(!out_dup_jsonl.status.success(), "duplicate key in JSONL must fail");
    let err_dup_jsonl = String::from_utf8_lossy(&out_dup_jsonl.stderr);
    assert!(
        err_dup_jsonl.contains("duplicate field `ts`"),
        "expected duplicate field error on JSONL, got: {err_dup_jsonl}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_schema_deep_ast_32768_on_2mib_stack() {
    use crv_cli::schema::{
        CmpOpSpec, CoreFormulaSpec, DogwoodArithSpec, DogwoodFormulaSpec, DogwoodTermSpec,
        DogwoodValueSpec, PolySpec, RationalSpec,
    };
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const DEPTH: usize = 32_768;

            let mut poly_spec = PolySpec::Const {
                value: RationalSpec::Int(1),
            };
            for _ in 0..DEPTH {
                poly_spec = PolySpec::Add {
                    lhs: Box::new(poly_spec),
                    rhs: Box::new(PolySpec::Const {
                        value: RationalSpec::Int(0),
                    }),
                };
            }
            let poly_clone = poly_spec.clone();
            assert!(!format!("{poly_spec:?}").is_empty());
            let poly = poly_clone.to_poly().expect("deep PolySpec conversion");
            drop(poly);
            drop(poly_clone);
            drop(poly_spec);

            let mut core_spec = CoreFormulaSpec::Tp { var: 0 };
            for _ in 0..DEPTH {
                core_spec = CoreFormulaSpec::Neg {
                    inner: Box::new(core_spec),
                };
            }
            let core_clone = core_spec.clone();
            assert!(!format!("{core_spec:?}").is_empty());
            let core_f = core_clone
                .to_core_formula()
                .expect("deep CoreFormulaSpec conversion");
            drop(core_f);
            drop(core_clone);
            drop(core_spec);

            let mut dw_val_spec = DogwoodValueSpec::Int { value: 7 };
            for d in 0..DEPTH {
                if d % 2 == 0 {
                    dw_val_spec = DogwoodValueSpec::Array {
                        items: vec![dw_val_spec],
                    };
                } else {
                    dw_val_spec = DogwoodValueSpec::Obj {
                        fields: vec![("v".into(), dw_val_spec)],
                    };
                }
            }
            let dw_val_clone = dw_val_spec.clone();
            assert!(!format!("{dw_val_spec:?}").is_empty());
            let dw_val = dw_val_clone.to_dogwood_value();
            drop(dw_val);
            drop(dw_val_clone);
            drop(dw_val_spec);

            let mut dw_term_spec = DogwoodTermSpec::Lit {
                value: DogwoodValueSpec::Int { value: 1 },
            };
            for _ in 0..DEPTH {
                dw_term_spec = DogwoodTermSpec::Arith {
                    op: DogwoodArithSpec::Add,
                    lhs: Box::new(dw_term_spec),
                    rhs: Box::new(DogwoodTermSpec::Lit {
                        value: DogwoodValueSpec::Int { value: 0 },
                    }),
                };
            }
            let dw_term_clone = dw_term_spec.clone();
            assert!(!format!("{dw_term_spec:?}").is_empty());
            let dw_term = dw_term_clone
                .to_term()
                .expect("deep DogwoodTermSpec conversion");
            drop(dw_term);
            drop(dw_term_clone);

            let mut dw_formula_spec = DogwoodFormulaSpec::Comparison {
                op: CmpOpSpec::Eq,
                lhs: dw_term_spec,
                rhs: DogwoodTermSpec::Lit {
                    value: DogwoodValueSpec::Int { value: 1 },
                },
            };
            for _ in 0..DEPTH {
                dw_formula_spec = DogwoodFormulaSpec::Not {
                    inner: Box::new(dw_formula_spec),
                };
            }
            let dw_formula_clone = dw_formula_spec.clone();
            assert!(!format!("{dw_formula_spec:?}").is_empty());
            let dw_formula = dw_formula_clone
                .to_formula()
                .expect("deep DogwoodFormulaSpec conversion");
            drop(dw_formula);
            drop(dw_formula_clone);
            drop(dw_formula_spec);
        })
        .expect("spawn 2 MiB stack thread");
    handle
        .join()
        .expect("crv-cli schema 32768 depth test must not overflow 2 MiB stack");
}

#[test]
fn cli_deep_json_4_127_32768_end_to_end_on_2mib_stack() {
    fn build_nested_core_neg_json(depth: usize, inner: &str) -> String {
        let mut s = String::with_capacity(depth * 28 + inner.len() + 16);
        for _ in 0..depth {
            s.push_str("{\"kind\":\"neg\",\"inner\":");
        }
        s.push_str(inner);
        for _ in 0..depth {
            s.push('}');
        }
        s
    }

    fn build_nested_poly_add_json(depth: usize) -> String {
        let mut s = String::with_capacity(depth * 60 + 64);
        for _ in 0..depth {
            s.push_str("{\"kind\":\"add\",\"lhs\":");
        }
        s.push_str("{\"kind\":\"const\",\"value\":1}");
        for _ in 0..depth {
            s.push_str(",\"rhs\":{\"kind\":\"const\",\"value\":0}}");
        }
        s
    }

    fn build_nested_dw_val_json(depth: usize) -> String {
        let mut s = String::with_capacity(depth * 32 + 64);
        for d in 0..depth {
            if d % 2 == 0 {
                s.push_str("{\"type\":\"array\",\"items\":[");
            } else {
                s.push_str("{\"type\":\"obj\",\"fields\":[[\"v\",");
            }
        }
        s.push_str("{\"type\":\"int\",\"value\":1}");
        for d in (0..depth).rev() {
            if d % 2 == 0 {
                s.push_str("]}");
            } else {
                s.push_str("]]}");
            }
        }
        s
    }

    fn build_nested_dw_not_json(depth: usize, inner: &str) -> String {
        let mut s = String::with_capacity(depth * 28 + inner.len() + 16);
        for _ in 0..depth {
            s.push_str("{\"kind\":\"not\",\"inner\":");
        }
        s.push_str(inner);
        for _ in 0..depth {
            s.push('}');
        }
        s
    }

    let handle = std::thread::Builder::new()
        .name("cli-deep-json-2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let dir = temp_dir("deep_json_4_127_32768");
            let trace_path = dir.join("trace.json");
            fs::write(
                &trace_path,
                r#"{"base_idx":0,"events":[{"ts":0,"relations":{"P":[[]]}}]}"#,
            )
            .unwrap();

            for &depth in &[4usize, 127usize, 32_768usize] {
                let poly_json = build_nested_poly_add_json(depth);
                let atom_and_rel = format!(
                    "{{\"kind\":\"conj\",\"lhs\":{{\"kind\":\"atom\",\"op\":\"eq\",\"lhs\":{poly_json},\"rhs\":{{\"kind\":\"const\",\"value\":1}}}},\"rhs\":{{\"kind\":\"rel\",\"rel\":\"P\",\"args\":[]}}}}"
                );
                let policy_json = build_nested_core_neg_json(depth, &atom_and_rel);
                let policy_path = dir.join(format!("core_policy_{depth}.json"));
                fs::write(&policy_path, &policy_json).unwrap();

                // Real CLI `crv check-policy --policy ... --json`
                let chk_out = Command::new(bin_path())
                    .args([
                        "check-policy",
                        "--policy",
                        policy_path.to_str().unwrap(),
                        "--json",
                    ])
                    .output()
                    .unwrap();
                assert!(
                    chk_out.status.success(),
                    "check-policy depth {depth} stderr: {}",
                    String::from_utf8_lossy(&chk_out.stderr)
                );
                let chk_rep: serde_json::Value = serde_json::from_slice(&chk_out.stdout).unwrap();
                assert_eq!(chk_rep["valid"], true);
                assert_eq!(chk_rep["past_only"], true);

                // Real CLI `crv eval-core --policy ... --trace ... --json`
                let expected = depth % 2 == 0;
                let eval_out = Command::new(bin_path())
                    .args([
                        "eval-core",
                        "--policy",
                        policy_path.to_str().unwrap(),
                        "--trace",
                        trace_path.to_str().unwrap(),
                        "--json",
                    ])
                    .output()
                    .unwrap();
                assert!(
                    eval_out.status.success(),
                    "eval-core depth {depth} stderr: {}",
                    String::from_utf8_lossy(&eval_out.stderr)
                );
                let eval_rep: serde_json::Value = serde_json::from_slice(&eval_out.stdout).unwrap();
                assert_eq!(eval_rep["traces"][0]["verdicts"], serde_json::json!([expected]));

                // In-process on the 2 MiB thread stack
                let inproc_chk = crv_cli::check_policy_file(&policy_path).unwrap();
                assert!(inproc_chk.valid);
                let trace_ref = trace_path.as_path();
                let inproc_eval =
                    crv_cli::eval_core_files(&policy_path, std::slice::from_ref(&trace_ref), &[])
                        .unwrap();
                assert_eq!(inproc_eval.traces[0].verdicts, vec![expected]);

                // Deep Dogwood policy (`Not^D(Formerly(Predicate))`) + deep DogwoodValueSpec (`Array`/`Obj` ^ D)
                let pred_leaf = "{\"kind\":\"formerly\",\"window\":{\"amount\":10,\"unit\":\"seconds\"},\"inner\":{\"kind\":\"predicate\",\"identity\":{\"namespace\":[],\"action\":\"Auth\",\"kind\":\"call\"},\"args\":[]}}";
                let dw_formula = build_nested_dw_not_json(depth, pred_leaf);
                let dw_pol_json = format!(
                    "{{\"partition_keys\":[],\"leaves\":[{{\"id\":\"leaf_d\",\"formula\":{dw_formula}}}]}}"
                );
                let dw_val = build_nested_dw_val_json(depth);
                let dw_trace_json = format!(
                    "[{{\"ts\":10,\"identity\":{{\"action\":\"Auth\",\"kind\":\"call\"}},\"fields\":[[\"payload\",{dw_val}]]}}]"
                );
                let dw_pol_path = dir.join(format!("dw_pol_{depth}.json"));
                let dw_tr_path = dir.join(format!("dw_tr_{depth}.json"));
                fs::write(&dw_pol_path, &dw_pol_json).unwrap();
                fs::write(&dw_tr_path, &dw_trace_json).unwrap();

                let dw_out = Command::new(bin_path())
                    .args([
                        "eval-dogwood",
                        "--policy",
                        dw_pol_path.to_str().unwrap(),
                        "--trace",
                        dw_tr_path.to_str().unwrap(),
                        "--eval-mode",
                        "adapter",
                        "--json",
                    ])
                    .output()
                    .unwrap();
                assert!(
                    dw_out.status.success(),
                    "eval-dogwood depth {depth} stderr: {}",
                    String::from_utf8_lossy(&dw_out.stderr)
                );
                let dw_rep: serde_json::Value = serde_json::from_slice(&dw_out.stdout).unwrap();
                assert_eq!(dw_rep["leaf_verdicts"]["leaf_d"], expected);

                let inproc_dw = crv_cli::eval_dogwood_files(
                    &dw_pol_path,
                    &dw_tr_path,
                    crv_cli::DogwoodEvalMode::Adapter,
                    false,
                )
                .unwrap();
                assert_eq!(inproc_dw.leaf_verdicts.get("leaf_d"), Some(&expected));
            }

            let _ = fs::remove_dir_all(&dir);
        })
        .expect("spawn 2 MiB thread");
    handle
        .join()
        .expect("cli_deep_json_4_127_32768_end_to_end_on_2mib_stack finished cleanly");
}

#[test]
fn cli_round16_major2_minor1_minor5_minor10_regressions() {
    use crv_cli::schema::{
        CmpOpSpec, CoreFormulaSpec, DogwoodAggSpec, DogwoodArithSpec, DogwoodEventSpec,
        DogwoodFormulaSpec, DogwoodLeafSpec, DogwoodPolicyFileSpec, DogwoodTermSpec,
        DogwoodValueSpec, IdentitySpec, PolySpec, RationalSpec, TimeUnitSpec, WindowSpec,
        parse_core_formula_str, parse_core_trace_str, parse_dogwood_events_str,
        parse_dogwood_policy_str, parse_env_specs_str, parse_interval_spec_str,
        parse_rational_text, parse_temporal_trace_str,
    };
    use crv_core::iter_json::IterJsonValue;
    use crv_core::num::ExactRat;

    // 1. Minor 10: parse_rational_text decimal normalization & checked digit limits
    let ones_trailing = format!("1.{}", "0".repeat(100_000));
    assert_eq!(parse_rational_text(&ones_trailing), Ok(ExactRat::from_i64(1)));
    let neg_zeros = format!("-0.{}", "0".repeat(50_000));
    assert_eq!(parse_rational_text(&neg_zeros), Ok(ExactRat::zero()));
    assert_eq!(parse_rational_text("-0.0500"), Ok(ExactRat::new(-1, 20)));
    assert!(parse_rational_text("1.0a0").is_err());
    let too_many_frac = format!("0.{}1", "0".repeat(70_000));
    assert!(parse_rational_text(&too_many_frac).is_err());

    // 2. Minor 5: reject duplicate keys in unknown subfields across all parsers & from_iter_json
    let dup_core = r#"{"kind":"tp","var":0,"metadata":{"x":1,"x":2}}"#;
    let err = parse_core_formula_str(dup_core).unwrap_err();
    assert!(err.contains("duplicate field `x`"), "got: {err}");
    let dup_core_val = IterJsonValue::parse(dup_core).unwrap();
    assert!(CoreFormulaSpec::from_iter_json(&dup_core_val).is_err());

    let dup_poly_val =
        IterJsonValue::parse(r#"{"kind":"var","id":0,"metadata":{"x":1,"x":2}}"#).unwrap();
    assert!(PolySpec::from_iter_json(&dup_poly_val).is_err());

    let dup_dw_val = IterJsonValue::parse(r#"{"type":"null","metadata":{"x":1,"x":2}}"#).unwrap();
    assert!(DogwoodValueSpec::from_iter_json(&dup_dw_val).is_err());

    let dup_dw_term =
        IterJsonValue::parse(r#"{"kind":"wildcard","metadata":{"x":1,"x":2}}"#).unwrap();
    assert!(DogwoodTermSpec::from_iter_json(&dup_dw_term).is_err());

    let dup_dw_formula =
        IterJsonValue::parse(r#"{"kind":"tp","name":"t","metadata":{"x":1,"x":2}}"#).unwrap();
    assert!(DogwoodFormulaSpec::from_iter_json(&dup_dw_formula).is_err());

    let dup_dw_pol = r#"{"partition_keys":[],"leaves":[],"metadata":{"x":1,"x":2}}"#;
    assert!(parse_dogwood_policy_str(dup_dw_pol).is_err());
    let dup_dw_pol_val = IterJsonValue::parse(dup_dw_pol).unwrap();
    assert!(DogwoodPolicyFileSpec::from_iter_json(&dup_dw_pol_val).is_err());

    assert!(parse_interval_spec_str(r#"{"left":0,"metadata":{"x":1,"x":2}}"#).is_err());
    assert!(parse_env_specs_str(r#"[{"num":1,"den":2,"metadata":{"x":1,"x":2}}]"#).is_err());
    assert!(parse_core_trace_str(r#"[{"ts":0,"metadata":{"x":1,"x":2}}]"#).is_err());
    assert!(
        parse_temporal_trace_str(r#"[{"ts":0,"theta":true,"eta":false,"metadata":{"x":1,"x":2}}]"#)
            .is_err()
    );
    assert!(
        parse_dogwood_events_str(
            r#"[{"ts":0,"identity":{"action":"A","kind":"request"},"metadata":{"x":1,"x":2}}]"#
        )
        .is_err()
    );

    let dir = temp_dir("round16_regressions");
    let dup_sub_path = dir.join("dup_sub.json");
    fs::write(&dup_sub_path, dup_core).unwrap();
    let out_dup_sub = Command::new(bin_path())
        .args([
            "check-policy",
            "--policy",
            dup_sub_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(!out_dup_sub.status.success());
    assert!(
        String::from_utf8_lossy(&out_dup_sub.stderr).contains("duplicate field `x`"),
        "stderr: {}",
        String::from_utf8_lossy(&out_dup_sub.stderr)
    );

    // 3. Minor 1: reject zero-segment [] paths and keep [""] intact
    assert!(
        parse_dogwood_policy_str(r#"{"partition_keys":[[]],"leaves":[]}"#).is_err(),
        "zero-segment partition_keys [[]] must be rejected"
    );
    assert!(
        parse_dogwood_policy_str(
            r#"{"partition_keys":[],"leaves":[{"id":"l","formula":{"kind":"comparison","op":"eq","lhs":{"kind":"context_field","path":[]},"rhs":{"kind":"lit","value":{"type":"int","value":1}}}}]}"#
        )
        .is_err(),
        "zero-segment context_field [] must be rejected"
    );
    assert!(
        parse_dogwood_policy_str(
            r#"{"partition_keys":[],"leaves":[{"id":"l","formula":{"kind":"comparison","op":"eq","lhs":{"kind":"scope_field","path":[]},"rhs":{"kind":"lit","value":{"type":"int","value":1}}}}]}"#
        )
        .is_err(),
        "zero-segment scope_field [] must be rejected"
    );
    assert!(
        parse_dogwood_events_str(
            r#"[{"ts":1,"identity":{"action":"Read","kind":"request"},"context_values":[[[],{"type":"int","value":1}]]}]"#
        )
        .is_err()
    );
    assert!(
        parse_dogwood_events_str(
            r#"[{"ts":1,"identity":{"action":"Read","kind":"request"},"scope_values":[[[],{"type":"int","value":1}]]}]"#
        )
        .is_err()
    );

    let empty_seg_pol = dir.join("empty_seg_pol.json");
    let empty_seg_tr = dir.join("empty_seg_tr.json");
    fs::write(
        &empty_seg_pol,
        r#"{"partition_keys":[[""]],"leaves":[{"id":"leaf_empty","formula":{"kind":"formerly","window":{"amount":60,"unit":"seconds"},"inner":{"kind":"predicate","identity":{"namespace":["App","Action"],"action":"Read","kind":"request"},"args":[["",{"kind":"lit","value":{"type":"int","value":31}}]]}}}]}"#,
    )
    .unwrap();
    fs::write(
        &empty_seg_tr,
        r#"[{"ts":10,"identity":{"namespace":["App","Action"],"action":"Read","kind":"request"},"fields":[["",{"type":"int","value":31}]]}]"#,
    )
    .unwrap();
    let ok_empty_seg = Command::new(bin_path())
        .args([
            "eval-dogwood",
            "--policy",
            empty_seg_pol.to_str().unwrap(),
            "--trace",
            empty_seg_tr.to_str().unwrap(),
            "--eval-mode",
            "adapter",
            "--partition",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        ok_empty_seg.status.success(),
        "single empty-segment [\"\"] CLI eval failed: {}",
        String::from_utf8_lossy(&ok_empty_seg.stderr)
    );
    let ok_rep: serde_json::Value = serde_json::from_slice(&ok_empty_seg.stdout).unwrap();
    assert_eq!(ok_rep["leaf_verdicts"]["leaf_empty"], true);

    // 4. Major 2: iterative write_json/to_json_string handles depth 32,768 on 2 MiB stack,
    // while serde::Serialize returns safe Err beyond depth 64 instead of overflowing stack.
    let shallow_poly = PolySpec::Add {
        lhs: Box::new(PolySpec::Var { id: 0 }),
        rhs: Box::new(PolySpec::Const {
            value: RationalSpec::Int(3),
        }),
    };
    let shallow_serde = serde_json::to_string(&shallow_poly).unwrap();
    assert_eq!(shallow_serde, shallow_poly.to_json_string());

    let handle = std::thread::Builder::new()
        .name("cli-major2-ser-2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // Depth 65 Atom wrapping deep PolySpec must safely reject in serde_json::to_writer
            let mut poly_65 = PolySpec::Const {
                value: RationalSpec::Int(1),
            };
            for _ in 0..65 {
                poly_65 = PolySpec::Add {
                    lhs: Box::new(poly_65),
                    rhs: Box::new(PolySpec::Var { id: 0 }),
                };
            }
            let atom_with_deep_poly = CoreFormulaSpec::Atom {
                op: CmpOpSpec::Eq,
                lhs: poly_65.clone(),
                rhs: PolySpec::Var { id: 0 },
            };
            let mut sink = Vec::new();
            let err_poly = serde_json::to_writer(&mut sink, &poly_65).unwrap_err();
            assert!(err_poly.to_string().contains("write_json / to_json_string"));
            sink.clear();
            let err_atom = serde_json::to_writer(&mut sink, &atom_with_deep_poly).unwrap_err();
            assert!(err_atom.to_string().contains("write_json / to_json_string"));

            // Depth 32,768 across all 5 recursive enums + 3 enclosing Dogwood structs
            let mut deep_poly = PolySpec::Const {
                value: RationalSpec::Int(1),
            };
            for _ in 0..32_768 {
                deep_poly = PolySpec::Add {
                    lhs: Box::new(deep_poly),
                    rhs: Box::new(PolySpec::Const {
                        value: RationalSpec::Int(0),
                    }),
                };
            }
            let poly_json = deep_poly.to_json_string();
            let rt_poly = PolySpec::from_iter_json(&IterJsonValue::parse(&poly_json).unwrap())
                .expect("roundtrip 32768 PolySpec");
            assert_eq!(rt_poly.to_json_string().len(), poly_json.len());
            sink.clear();
            assert!(serde_json::to_writer(&mut sink, &deep_poly).is_err());

            let mut deep_core = CoreFormulaSpec::Tp { var: 0 };
            for _ in 0..32_768 {
                deep_core = CoreFormulaSpec::Neg {
                    inner: Box::new(deep_core),
                };
            }
            let mut buf = Vec::new();
            deep_core.write_json(&mut buf).unwrap();
            let core_json = String::from_utf8(buf).unwrap();
            assert_eq!(core_json, deep_core.to_json_string());
            let rt_core = parse_core_formula_str(&core_json).expect("roundtrip 32768 CoreFormulaSpec");
            assert_eq!(rt_core.to_json_string(), core_json);
            sink.clear();
            let err_core = serde_json::to_writer(&mut sink, &deep_core).unwrap_err();
            assert!(err_core.to_string().contains("write_json / to_json_string"));

            let mut deep_dw_val = DogwoodValueSpec::Int { value: 7 };
            for i in 0..32_768 {
                deep_dw_val = if i % 2 == 0 {
                    DogwoodValueSpec::Array {
                        items: vec![deep_dw_val],
                    }
                } else {
                    DogwoodValueSpec::Obj {
                        fields: vec![("k".to_string(), deep_dw_val)],
                    }
                };
            }
            let dw_val_json = deep_dw_val.to_json_string();
            let rt_dw_val =
                DogwoodValueSpec::from_iter_json(&IterJsonValue::parse(&dw_val_json).unwrap())
                    .expect("roundtrip 32768 DogwoodValueSpec");
            assert_eq!(rt_dw_val.to_json_string(), dw_val_json);
            sink.clear();
            assert!(serde_json::to_writer(&mut sink, &deep_dw_val).is_err());

            let mut deep_dw_term = DogwoodTermSpec::Lit {
                value: DogwoodValueSpec::Int { value: 1 },
            };
            for _ in 0..32_768 {
                deep_dw_term = DogwoodTermSpec::Arith {
                    op: DogwoodArithSpec::Add,
                    lhs: Box::new(deep_dw_term),
                    rhs: Box::new(DogwoodTermSpec::Wildcard),
                };
            }
            let dw_term_json = deep_dw_term.to_json_string();
            let rt_dw_term =
                DogwoodTermSpec::from_iter_json(&IterJsonValue::parse(&dw_term_json).unwrap())
                    .expect("roundtrip 32768 DogwoodTermSpec");
            assert_eq!(rt_dw_term.to_json_string(), dw_term_json);
            sink.clear();
            assert!(serde_json::to_writer(&mut sink, &deep_dw_term).is_err());

            let agg_term = DogwoodTermSpec::Agg {
                agg: DogwoodAggSpec::Count,
                for_vars: vec![],
                body: Box::new(DogwoodFormulaSpec::Tp {
                    name: "x".to_string(),
                }),
            };
            let mut deep_dw_formula = DogwoodFormulaSpec::Comparison {
                op: CmpOpSpec::Eq,
                lhs: agg_term,
                rhs: DogwoodTermSpec::Lit {
                    value: DogwoodValueSpec::Int { value: 0 },
                },
            };
            for _ in 0..32_768 {
                deep_dw_formula = DogwoodFormulaSpec::Not {
                    inner: Box::new(deep_dw_formula),
                };
            }
            let dw_f_json = deep_dw_formula.to_json_string();
            let rt_dw_f =
                DogwoodFormulaSpec::from_iter_json(&IterJsonValue::parse(&dw_f_json).unwrap())
                    .expect("roundtrip 32768 DogwoodFormulaSpec");
            assert_eq!(rt_dw_f.to_json_string(), dw_f_json);
            sink.clear();
            assert!(serde_json::to_writer(&mut sink, &deep_dw_formula).is_err());

            let leaf = DogwoodLeafSpec {
                id: "l_deep".to_string(),
                formula: DogwoodFormulaSpec::Formerly {
                    window: WindowSpec {
                        amount: 10,
                        unit: TimeUnitSpec::Seconds,
                    },
                    inner: Box::new(deep_dw_formula),
                },
            };
            let leaf_json = leaf.to_json_string();
            let rt_leaf =
                DogwoodLeafSpec::from_iter_json(&IterJsonValue::parse(&leaf_json).unwrap())
                    .expect("roundtrip DogwoodLeafSpec");
            assert_eq!(rt_leaf.to_json_string(), leaf_json);

            let pol = DogwoodPolicyFileSpec {
                partition_keys: vec![vec!["".to_string()]],
                leaves: vec![rt_leaf],
            };
            let pol_json = pol.to_json_string();
            let rt_pol = parse_dogwood_policy_str(&pol_json).expect("roundtrip DogwoodPolicyFileSpec");
            assert_eq!(rt_pol.to_json_string(), pol_json);
            sink.clear();
            assert!(serde_json::to_writer(&mut sink, &rt_pol).is_err());

            let ev = DogwoodEventSpec {
                ts: 42,
                identity: IdentitySpec {
                    namespace: vec![],
                    action: "Act".to_string(),
                    kind: "request".to_string(),
                },
                fields: vec![("".to_string(), deep_dw_val)],
                context_values: vec![(
                    vec!["".to_string()],
                    DogwoodValueSpec::Int { value: 31 },
                )],
                scope_values: vec![(
                    vec!["principal".to_string()],
                    DogwoodValueSpec::Str {
                        value: "alice".to_string(),
                    },
                )],
            };
            let ev_json = ev.to_json_string();
            let rt_ev =
                DogwoodEventSpec::from_iter_json(&IterJsonValue::parse(&ev_json).unwrap())
                    .expect("roundtrip DogwoodEventSpec");
            assert_eq!(rt_ev.to_json_string(), ev_json);
            sink.clear();
            assert!(serde_json::to_writer(&mut sink, &rt_ev).is_err());
        })
        .expect("spawn 2 MiB thread");
    handle
        .join()
        .expect("cli_round16_major2_minor1_minor5_minor10_regressions 2 MiB thread clean");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_round17_major2_minor2_minor3_minor4_minor7_regressions() {
    use crv_cli::schema::{
        CmpOpSpec, CoreFormulaSpec, DogwoodAggSpec, DogwoodArithSpec, DogwoodEventSpec,
        DogwoodFormulaSpec, DogwoodLeafSpec, DogwoodPolicyFileSpec, DogwoodTermSpec,
        DogwoodValueSpec, IdentitySpec, PolySpec, RationalSpec, TemporalEventSpec,
        TemporalTraceSpec, TimeUnitSpec, TraceEventSpec, TraceSpec, WindowSpec,
        parse_rational_text,
    };
    use crv_core::iter_json::IterJsonValue;
    use serde::Deserialize;

    fn drain_serde_value(v: serde_json::Value) {
        let mut stack = vec![v];
        while let Some(cur) = stack.pop() {
            match cur {
                serde_json::Value::Array(items) => {
                    for it in items {
                        stack.push(it);
                    }
                }
                serde_json::Value::Object(map) => {
                    for (_, val) in map {
                        stack.push(val);
                    }
                }
                _ => {}
            }
        }
    }

    // 1. Minor 2: exact 0-based depth boundary 63/64 (Ok) vs 65 (Err) symmetric across Serialize & Deserialize
    let make_neg_core = |d: usize| {
        let mut f = CoreFormulaSpec::Tp { var: 0 };
        for _ in 0..d {
            f = CoreFormulaSpec::Neg { inner: Box::new(f) };
        }
        f
    };
    for d in [63usize, 64] {
        let spec = make_neg_core(d);
        let json_str = serde_json::to_string(&spec).expect("depth <= 64 must serialize");
        let rt = CoreFormulaSpec::deserialize(&mut serde_json::Deserializer::from_str(&json_str))
            .expect("depth <= 64 must deserialize symmetrically");
        assert_eq!(rt.to_json_string(), spec.to_json_string());
    }
    let spec_65 = make_neg_core(65);
    assert!(
        serde_json::to_string(&spec_65).is_err(),
        "depth 65 Serialize must fail"
    );
    let json_65 = spec_65.to_json_string();
    assert!(
        serde_json::from_str::<CoreFormulaSpec>(&json_65).is_err(),
        "depth 65 Deserialize must fail symmetrically"
    );

    // Embedded PolySpec inside CoreFormulaSpec::Atom shares the same 0-based depth 64 limit
    let make_add_poly = |d: usize| {
        let mut p = PolySpec::Var { id: 0 };
        for _ in 0..d {
            p = PolySpec::Add {
                lhs: Box::new(p),
                rhs: Box::new(PolySpec::Const {
                    value: RationalSpec::Int(1),
                }),
            };
        }
        p
    };
    let atom_64 = CoreFormulaSpec::Atom {
        op: CmpOpSpec::Eq,
        lhs: make_add_poly(63),
        rhs: PolySpec::Var { id: 0 },
    };
    let atom_64_json = serde_json::to_string(&atom_64).expect("Atom + Add^63 (total depth 64) Ok");
    assert!(serde_json::from_str::<CoreFormulaSpec>(&atom_64_json).is_ok());

    let atom_65 = CoreFormulaSpec::Atom {
        op: CmpOpSpec::Eq,
        lhs: make_add_poly(64),
        rhs: PolySpec::Var { id: 0 },
    };
    assert!(serde_json::to_string(&atom_65).is_err());
    assert!(serde_json::from_str::<CoreFormulaSpec>(&atom_65.to_json_string()).is_err());

    // Duplicate key rejected directly inside Deserialize (BTreeSet check in BoundedIterJsonSeed)
    let dup_serde: Result<CoreFormulaSpec, _> =
        serde_json::from_str(r#"{"kind":"tp","var":0,"var":1}"#);
    assert!(dup_serde.is_err());

    // 2. Major 2: 32,768-deep serde_json::Value deserialization across all recursive schemas
    //    and unknown-subfield TraceEventSpec must safely return Err on 2 MiB stack without SIGABRT.
    let handle = std::thread::Builder::new()
        .name("cli-round17-major2-2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const DEPTH: usize = 32_768;

            // CoreFormulaSpec (Neg^32768(Tp(0)))
            let mut v_core = serde_json::json!({"kind": "tp", "var": 0});
            for _ in 0..DEPTH {
                let mut m = serde_json::Map::new();
                m.insert("kind".to_string(), serde_json::Value::String("neg".to_string()));
                m.insert("inner".to_string(), v_core);
                v_core = serde_json::Value::Object(m);
            }
            assert!(CoreFormulaSpec::deserialize(&v_core).is_err());
            drain_serde_value(v_core);

            // PolySpec (Add^32768)
            let mut v_poly = serde_json::json!({"kind": "var", "id": 0});
            for _ in 0..DEPTH {
                let mut m = serde_json::Map::new();
                m.insert("kind".to_string(), serde_json::Value::String("add".to_string()));
                m.insert("lhs".to_string(), v_poly);
                m.insert("rhs".to_string(), serde_json::json!({"kind": "var", "id": 1}));
                v_poly = serde_json::Value::Object(m);
            }
            assert!(PolySpec::deserialize(&v_poly).is_err());
            drain_serde_value(v_poly);

            // DogwoodValueSpec (Array^32768)
            let mut v_dw_val = serde_json::json!({"type": "int", "value": 7});
            for _ in 0..DEPTH {
                let mut m = serde_json::Map::new();
                m.insert("type".to_string(), serde_json::Value::String("array".to_string()));
                m.insert("items".to_string(), serde_json::Value::Array(vec![v_dw_val]));
                v_dw_val = serde_json::Value::Object(m);
            }
            assert!(DogwoodValueSpec::deserialize(&v_dw_val).is_err());
            drain_serde_value(v_dw_val);

            // DogwoodTermSpec (Arith^32768)
            let mut v_dw_term = serde_json::json!({"kind": "wildcard"});
            for _ in 0..DEPTH {
                let mut m = serde_json::Map::new();
                m.insert("kind".to_string(), serde_json::Value::String("arith".to_string()));
                m.insert("op".to_string(), serde_json::Value::String("add".to_string()));
                m.insert("lhs".to_string(), v_dw_term);
                m.insert("rhs".to_string(), serde_json::json!({"kind": "wildcard"}));
                v_dw_term = serde_json::Value::Object(m);
            }
            assert!(DogwoodTermSpec::deserialize(&v_dw_term).is_err());
            drain_serde_value(v_dw_term);

            // DogwoodFormulaSpec (Not^32768)
            let mut v_dw_form = serde_json::json!({"kind": "tp", "name": "t"});
            for _ in 0..DEPTH {
                let mut m = serde_json::Map::new();
                m.insert("kind".to_string(), serde_json::Value::String("not".to_string()));
                m.insert("inner".to_string(), v_dw_form);
                v_dw_form = serde_json::Value::Object(m);
            }
            assert!(DogwoodFormulaSpec::deserialize(&v_dw_form).is_err());
            drain_serde_value(v_dw_form);

            // TraceEventSpec with 32,768-deep unknown `metadata` array
            let mut v_meta = serde_json::Value::Number(1.into());
            for _ in 0..DEPTH {
                v_meta = serde_json::Value::Array(vec![v_meta]);
            }
            let mut v_tr = serde_json::Map::new();
            v_tr.insert("ts".to_string(), serde_json::Value::Number(0.into()));
            v_tr.insert("metadata".to_string(), v_meta);
            let v_tr_val = serde_json::Value::Object(v_tr);
            assert!(TraceEventSpec::deserialize(&v_tr_val).is_err());
            drain_serde_value(v_tr_val);

            // Nested `visit_some` chain on custom non-JSON `Deserializer` respects MAX_SERDE_CONTAINER_DEPTH
            struct SomeChainDeserializer {
                remaining: usize,
            }
            impl<'de> serde::Deserializer<'de> for SomeChainDeserializer {
                type Error = serde::de::value::Error;
                fn deserialize_any<V: serde::de::Visitor<'de>>(
                    self,
                    visitor: V,
                ) -> Result<V::Value, Self::Error> {
                    if self.remaining > 0 {
                        visitor.visit_some(SomeChainDeserializer {
                            remaining: self.remaining - 1,
                        })
                    } else {
                        serde_json::json!({"kind": "tp", "var": 0})
                            .deserialize_any(visitor)
                            .map_err(serde::de::Error::custom)
                    }
                }
                serde::forward_to_deserialize_any! {
                    bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
                    bytes byte_buf option unit unit_struct newtype_struct seq tuple
                    tuple_struct map struct enum identifier ignored_any
                }
            }
            assert!(matches!(
                CoreFormulaSpec::deserialize(SomeChainDeserializer { remaining: 4 }),
                Ok(CoreFormulaSpec::Tp { var: 0 })
            ));
            assert!(matches!(
                CoreFormulaSpec::deserialize(SomeChainDeserializer { remaining: 255 }),
                Ok(CoreFormulaSpec::Tp { var: 0 })
            ));
            assert!(
                CoreFormulaSpec::deserialize(SomeChainDeserializer { remaining: 256 }).is_err()
            );
            assert!(
                CoreFormulaSpec::deserialize(SomeChainDeserializer { remaining: DEPTH }).is_err()
            );
        })
        .expect("spawn 2 MiB thread");
    handle
        .join()
        .expect("round17 Major 2 32,768 serde_json::Value deserialization clean on 2 MiB stack");

    // 3. Minor 3: DogwoodTermSpec / DogwoodFormulaSpec / DogwoodEventSpec `.to_*()` reject `vec![]` while preserving `[""]`
    assert!(DogwoodTermSpec::ContextField { path: vec![] }.to_term().is_err());
    assert!(DogwoodTermSpec::ScopeField { path: vec![] }.to_term().is_err());
    assert!(
        DogwoodTermSpec::ContextField {
            path: vec!["".to_string()]
        }
        .to_term()
        .is_ok()
    );
    assert!(
        DogwoodTermSpec::ScopeField {
            path: vec!["".to_string()]
        }
        .to_term()
        .is_ok()
    );
    assert!(
        DogwoodFormulaSpec::Comparison {
            op: CmpOpSpec::Eq,
            lhs: DogwoodTermSpec::ContextField { path: vec![] },
            rhs: DogwoodTermSpec::Lit {
                value: DogwoodValueSpec::Int { value: 31 }
            },
        }
        .to_formula()
        .is_err()
    );
    assert!(
        DogwoodEventSpec {
            ts: 1,
            identity: IdentitySpec {
                namespace: vec![],
                action: "Act".to_string(),
                kind: "request".to_string(),
            },
            fields: vec![],
            context_values: vec![(vec![], DogwoodValueSpec::Int { value: 1 })],
            scope_values: vec![],
        }
        .to_event()
        .is_err()
    );

    // 4. Minor 4: all public `from_iter_json` entrypoints reject nested duplicate keys even via `IterJsonValue::parse`
    let nested_dup_samples = [
        (
            "TraceEventSpec",
            r#"{"ts":0,"metadata":[{"x":1,"x":2}]}"#,
            TraceEventSpec::from_iter_json(&IterJsonValue::parse(r#"{"ts":0,"metadata":[{"x":1,"x":2}]}"#).unwrap()).is_err(),
        ),
        (
            "TraceSpec",
            "",
            TraceSpec::from_iter_json(&IterJsonValue::parse(r#"{"events":[],"metadata":[{"x":1,"x":2}]}"#).unwrap()).is_err(),
        ),
        (
            "TemporalEventSpec",
            "",
            TemporalEventSpec::from_iter_json(&IterJsonValue::parse(r#"{"ts":0,"theta":true,"eta":false,"metadata":[{"x":1,"x":2}]}"#).unwrap()).is_err(),
        ),
        (
            "TemporalTraceSpec",
            "",
            TemporalTraceSpec::from_iter_json(&IterJsonValue::parse(r#"{"events":[],"metadata":[{"x":1,"x":2}]}"#).unwrap()).is_err(),
        ),
        (
            "WindowSpec",
            "",
            WindowSpec::from_iter_json(&IterJsonValue::parse(r#"{"amount":10,"metadata":[{"x":1,"x":2}]}"#).unwrap()).is_err(),
        ),
        (
            "IdentitySpec",
            "",
            IdentitySpec::from_iter_json(&IterJsonValue::parse(r#"{"action":"A","kind":"request","metadata":[{"x":1,"x":2}]}"#).unwrap()).is_err(),
        ),
        (
            "DogwoodAggSpec",
            "",
            DogwoodAggSpec::from_iter_json(&IterJsonValue::parse(r#"{"kind":"count","metadata":[{"x":1,"x":2}]}"#).unwrap()).is_err(),
        ),
        (
            "RationalSpec",
            "",
            RationalSpec::from_iter_json(&IterJsonValue::parse(r#"{"num":1,"den":2,"metadata":[{"x":1,"x":2}]}"#).unwrap()).is_err(),
        ),
    ];
    for (name, _, is_err) in nested_dup_samples {
        assert!(is_err, "{name}::from_iter_json must reject nested duplicate keys");
    }

    // 5. Minor 7: bounded error length on 1,048,579-byte decimal literal
    let huge_dec = format!("0.{}1", "0".repeat(1_048_576));
    assert_eq!(huge_dec.len(), 1_048_579);
    let err_huge = parse_rational_text(&huge_dec).unwrap_err();
    assert!(
        err_huge.len() <= 256 && err_huge.contains("len=1048579"),
        "expected bounded error <= 256 bytes, got len={}: {err_huge}",
        err_huge.len()
    );
    let _ = (
        DogwoodArithSpec::Add,
        TimeUnitSpec::Seconds,
        DogwoodLeafSpec {
            id: "l".into(),
            formula: DogwoodFormulaSpec::Tp { name: "t".into() },
        },
        DogwoodPolicyFileSpec {
            partition_keys: vec![],
            leaves: vec![],
        },
    );
}

#[test]
fn cli_round20_major1_minor5_minor6_regressions() {
    use crv_cli::schema::{
        DogwoodPolicyFileSpec, DogwoodValueSpec, RationalSpec, TraceEventSpec,
        parse_dogwood_policy_str,
    };
    use crv_core::iter_json::IterJsonValue;
    use serde::Deserialize;

    // 1. Major 1: duplicate leaf ID `"p"` rejected cleanly at parser, schema validator, and all CLI modes.
    let dup_policy_json = serde_json::json!({
        "partition_keys": [],
        "leaves": [
            {
                "id": "p",
                "formula": {
                    "kind": "comparison",
                    "op": "eq",
                    "lhs": { "kind": "lit", "value": { "type": "int", "value": 1 } },
                    "rhs": { "kind": "lit", "value": { "type": "int", "value": 0 } }
                }
            },
            {
                "id": "p",
                "formula": {
                    "kind": "comparison",
                    "op": "eq",
                    "lhs": { "kind": "lit", "value": { "type": "int", "value": 1 } },
                    "rhs": { "kind": "lit", "value": { "type": "int", "value": 1 } }
                }
            }
        ]
    });
    let dup_policy_str = serde_json::to_string(&dup_policy_json).unwrap();
    for err in [
        parse_dogwood_policy_str(&dup_policy_str).unwrap_err(),
        DogwoodPolicyFileSpec::from_iter_json(&IterJsonValue::parse(&dup_policy_str).unwrap())
            .unwrap_err(),
        serde_json::from_str::<DogwoodPolicyFileSpec>(&dup_policy_str)
            .unwrap_err()
            .to_string(),
    ] {
        assert!(
            err.contains("duplicate leaf id")
                && err.contains("`p`")
                && err.contains("0")
                && err.contains("1"),
            "unexpected duplicate leaf id error: {err}"
        );
    }

    let dir = temp_dir("round20_dup_leaf");
    let dup_pol_path = dir.join("dup_policy.json");
    let dup_tr_path = dir.join("trace.jsonl");
    fs::write(&dup_pol_path, &dup_policy_str).unwrap();
    fs::write(
        &dup_tr_path,
        "{\"ts\":0,\"identity\":{\"action\":\"Act\",\"kind\":\"request\"},\"fields\":[]}\n",
    )
    .unwrap();
    for (mode_flag, eval_mode) in [
        ("adapter", crv_cli::DogwoodEvalMode::Adapter),
        ("bool", crv_cli::DogwoodEvalMode::Bool),
        ("rows", crv_cli::DogwoodEvalMode::Rows),
    ] {
        let inproc_err =
            crv_cli::eval_dogwood_files(&dup_pol_path, &dup_tr_path, eval_mode, false)
                .unwrap_err();
        assert!(
            inproc_err.contains("duplicate leaf id")
                && inproc_err.contains("`p`")
                && inproc_err.contains("0")
                && inproc_err.contains("1"),
            "mode {mode_flag} in-proc error missing fields: {inproc_err}"
        );
        let out = Command::new(bin_path())
            .args([
                "eval-dogwood",
                "--policy",
                dup_pol_path.to_str().unwrap(),
                "--trace",
                dup_tr_path.to_str().unwrap(),
                "--eval-mode",
                mode_flag,
            ])
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "CLI mode {mode_flag} must fail on duplicate leaf ID"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("duplicate leaf id")
                && stderr.contains("`p`")
                && stderr.contains("0")
                && stderr.contains("1"),
            "CLI mode {mode_flag} stderr missing details: {stderr}"
        );
    }
    let _ = fs::remove_dir_all(&dir);

    // 2. Minor 5: handcrafted non-RFC-8259 IterJsonValue::Number("01" | "+1" | "-00") must be rejected.
    for bad_num in ["01", "+1", "-00"] {
        assert!(
            RationalSpec::from_iter_json(&IterJsonValue::Number(bad_num.to_string())).is_err(),
            "RationalSpec must reject malformed IterJsonValue::Number(\"{bad_num}\")"
        );
        let dw_int_val = IterJsonValue::Object(vec![
            ("type".to_string(), IterJsonValue::Str("int".to_string())),
            ("value".to_string(), IterJsonValue::Number(bad_num.to_string())),
        ]);
        assert!(
            DogwoodValueSpec::from_iter_json(&dw_int_val).is_err(),
            "DogwoodValueSpec must reject malformed IterJsonValue::Number(\"{bad_num}\")"
        );
        let trace_ev_val = IterJsonValue::Object(vec![
            ("ts".to_string(), IterJsonValue::Number(bad_num.to_string())),
            ("relations".to_string(), IterJsonValue::Object(Vec::new())),
        ]);
        assert!(
            TraceEventSpec::from_iter_json(&trace_ev_val).is_err(),
            "TraceEventSpec must reject malformed IterJsonValue::Number(\"{bad_num}\")"
        );
    }

    // 3. Minor 6: DogwoodValueSpec::Obj 3-JSON-containers-per-AST-node depth boundary:
    //    depth 42 (3*42+1 = 127 < 128) passes serde_json::from_str;
    //    depth 43 (3*43+1 = 130 >= 128) hits serde_json text limit while serde_json::Value + Serialize
    //    accept 43 and 64 and reject 65; IterJsonValue::parse_unique + from_iter_json accept 43, 64, 65.
    fn make_dw_obj_spec(depth: usize) -> DogwoodValueSpec {
        let mut cur = DogwoodValueSpec::Int { value: 0 };
        for _ in 0..depth {
            cur = DogwoodValueSpec::Obj {
                fields: vec![("k".to_string(), cur)],
            };
        }
        cur
    }
    fn make_dw_obj_serde_val(depth: usize) -> serde_json::Value {
        let mut cur = serde_json::json!({ "type": "int", "value": 0 });
        for _ in 0..depth {
            let mut m = serde_json::Map::new();
            m.insert("type".into(), serde_json::Value::String("obj".into()));
            m.insert(
                "fields".into(),
                serde_json::Value::Array(vec![serde_json::Value::Array(vec![
                    serde_json::Value::String("k".into()),
                    cur,
                ])]),
            );
            cur = serde_json::Value::Object(m);
        }
        cur
    }
    fn drain_serde_val(v: serde_json::Value) {
        let mut stack = vec![v];
        while let Some(cur) = stack.pop() {
            match cur {
                serde_json::Value::Array(items) => {
                    for it in items {
                        stack.push(it);
                    }
                }
                serde_json::Value::Object(map) => {
                    for (_, val) in map {
                        stack.push(val);
                    }
                }
                _ => {}
            }
        }
    }

    let spec_42 = make_dw_obj_spec(42);
    let json_42 = serde_json::to_string(&spec_42).expect("depth 42 serializes");
    assert!(
        serde_json::from_str::<DogwoodValueSpec>(&json_42).is_ok(),
        "depth 42 Obj passes serde_json::from_str (127 JSON container levels)"
    );

    let spec_43 = make_dw_obj_spec(43);
    let json_43 = serde_json::to_string(&spec_43).expect("depth 43 serializes");
    assert!(
        serde_json::from_str::<DogwoodValueSpec>(&json_43).is_err(),
        "depth 43 Obj hits serde_json::from_str text depth limit (130 JSON container levels)"
    );
    let val_43 = make_dw_obj_serde_val(43);
    assert!(
        DogwoodValueSpec::deserialize(&val_43).is_ok(),
        "depth 43 Obj passes &serde_json::Value Deserialize"
    );
    drain_serde_val(val_43);

    let spec_64 = make_dw_obj_spec(64);
    let json_64 = serde_json::to_string(&spec_64).expect("depth 64 serializes");
    let val_64 = make_dw_obj_serde_val(64);
    assert!(
        DogwoodValueSpec::deserialize(&val_64).is_ok(),
        "depth 64 Obj passes &serde_json::Value Deserialize"
    );
    drain_serde_val(val_64);

    let spec_65 = make_dw_obj_spec(65);
    assert!(
        serde_json::to_string(&spec_65).is_err(),
        "depth 65 Obj exceeds safe Serialize limit"
    );
    let json_65 = spec_65.to_json_string();
    let val_65 = make_dw_obj_serde_val(65);
    assert!(
        DogwoodValueSpec::deserialize(&val_65).is_err(),
        "depth 65 Obj rejects symmetric &serde_json::Value Deserialize"
    );
    drain_serde_val(val_65);

    for raw_ok in [&json_43, &json_64, &json_65] {
        let parsed = IterJsonValue::parse_unique(raw_ok, "DogwoodValueSpec").unwrap();
        assert!(DogwoodValueSpec::from_iter_json(&parsed).is_ok());
    }
}

#[test]
fn cli_round21_minor1_minor2_iterative_eq_and_metadata_number_regressions() {
    use crv_cli::schema::{
        CmpOpSpec, CoreFormulaSpec, DogwoodAggSpec, DogwoodArithSpec, DogwoodFormulaSpec,
        DogwoodLeafSpec, DogwoodPolicyFileSpec, DogwoodTermSpec, DogwoodValueSpec, PolySpec,
        RationalSpec, TraceEventSpec,
    };
    use crv_core::iter_json::IterJsonValue;

    const DEPTH: usize = 32_768;

    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 1. PolySpec deep equality & inequality at depth 32,768
            let mut p1 = PolySpec::Const {
                value: RationalSpec::Int(1),
            };
            let mut p2 = PolySpec::Const {
                value: RationalSpec::Int(2),
            };
            for _ in 0..DEPTH {
                p1 = PolySpec::Add {
                    lhs: Box::new(p1),
                    rhs: Box::new(PolySpec::Var { id: 0 }),
                };
                p2 = PolySpec::Add {
                    lhs: Box::new(p2),
                    rhs: Box::new(PolySpec::Var { id: 0 }),
                };
            }
            let p1_clone = p1.clone();
            assert_eq!(p1, p1_clone);
            assert_ne!(p1, p2);

            // 2. CoreFormulaSpec deep equality & inequality at depth 32,768
            let mut c1 = CoreFormulaSpec::Tp { var: 0 };
            let mut c2 = CoreFormulaSpec::Tp { var: 1 };
            for _ in 0..DEPTH {
                c1 = CoreFormulaSpec::Neg { inner: Box::new(c1) };
                c2 = CoreFormulaSpec::Neg { inner: Box::new(c2) };
            }
            let c1_clone = c1.clone();
            assert_eq!(c1, c1_clone);
            assert_ne!(c1, c2);

            // 3. DogwoodValueSpec deep equality & inequality at depth 32,768
            let mut dv1 = DogwoodValueSpec::Int { value: 1 };
            let mut dv2 = DogwoodValueSpec::Int { value: 2 };
            for _ in 0..DEPTH {
                dv1 = DogwoodValueSpec::Array { items: vec![dv1] };
                dv2 = DogwoodValueSpec::Array { items: vec![dv2] };
            }
            let dv1_clone = dv1.clone();
            assert_eq!(dv1, dv1_clone);
            assert_ne!(dv1, dv2);

            // 4. Mutually recursive DogwoodTermSpec <-> DogwoodFormulaSpec at depth 32,768
            let mut dt1 = DogwoodTermSpec::Var {
                name: "x".to_string(),
            };
            let mut dt2 = DogwoodTermSpec::Var {
                name: "y".to_string(),
            };
            for step in 0..DEPTH {
                if step % 2 == 0 {
                    dt1 = DogwoodTermSpec::Arith {
                        op: DogwoodArithSpec::Add,
                        lhs: Box::new(dt1),
                        rhs: Box::new(DogwoodTermSpec::Wildcard),
                    };
                    dt2 = DogwoodTermSpec::Arith {
                        op: DogwoodArithSpec::Add,
                        lhs: Box::new(dt2),
                        rhs: Box::new(DogwoodTermSpec::Wildcard),
                    };
                } else {
                    dt1 = DogwoodTermSpec::Agg {
                        agg: DogwoodAggSpec::Count,
                        for_vars: vec![],
                        body: Box::new(DogwoodFormulaSpec::Comparison {
                            op: CmpOpSpec::Eq,
                            lhs: dt1,
                            rhs: DogwoodTermSpec::Wildcard,
                        }),
                    };
                    dt2 = DogwoodTermSpec::Agg {
                        agg: DogwoodAggSpec::Count,
                        for_vars: vec![],
                        body: Box::new(DogwoodFormulaSpec::Comparison {
                            op: CmpOpSpec::Eq,
                            lhs: dt2,
                            rhs: DogwoodTermSpec::Wildcard,
                        }),
                    };
                }
            }
            let dt1_clone = dt1.clone();
            assert_eq!(dt1, dt1_clone);
            assert_ne!(dt1, dt2);

            let mut df1 = DogwoodFormulaSpec::Tp {
                name: "a".to_string(),
            };
            let mut df2 = DogwoodFormulaSpec::Tp {
                name: "b".to_string(),
            };
            for step in 0..DEPTH {
                if step % 2 == 0 {
                    df1 = DogwoodFormulaSpec::Not {
                        inner: Box::new(df1),
                    };
                    df2 = DogwoodFormulaSpec::Not {
                        inner: Box::new(df2),
                    };
                } else {
                    df1 = DogwoodFormulaSpec::Comparison {
                        op: CmpOpSpec::Eq,
                        lhs: DogwoodTermSpec::Agg {
                            agg: DogwoodAggSpec::Count,
                            for_vars: vec![],
                            body: Box::new(df1),
                        },
                        rhs: DogwoodTermSpec::Var {
                            name: "z".to_string(),
                        },
                    };
                    df2 = DogwoodFormulaSpec::Comparison {
                        op: CmpOpSpec::Eq,
                        lhs: DogwoodTermSpec::Agg {
                            agg: DogwoodAggSpec::Count,
                            for_vars: vec![],
                            body: Box::new(df2),
                        },
                        rhs: DogwoodTermSpec::Var {
                            name: "z".to_string(),
                        },
                    };
                }
            }
            let df1_clone = df1.clone();
            assert_eq!(df1, df1_clone);
            assert_ne!(df1, df2);

            // 5. DogwoodPolicyFileSpec wrapping depth-32,768 formula
            let pol1 = DogwoodPolicyFileSpec {
                partition_keys: vec![vec!["principal".to_string()]],
                leaves: vec![DogwoodLeafSpec {
                    id: "leaf".to_string(),
                    formula: df1_clone,
                }],
            };
            let pol1_dup = DogwoodPolicyFileSpec {
                partition_keys: vec![vec!["principal".to_string()]],
                leaves: vec![DogwoodLeafSpec {
                    id: "leaf".to_string(),
                    formula: df1,
                }],
            };
            let pol2 = DogwoodPolicyFileSpec {
                partition_keys: vec![vec!["principal".to_string()]],
                leaves: vec![DogwoodLeafSpec {
                    id: "leaf".to_string(),
                    formula: df2,
                }],
            };
            assert_eq!(pol1, pol1_dup);
            assert_ne!(pol1, pol2);
        })
        .unwrap();
    handle.join().unwrap();

    // Minor 2: reject malformed handcrafted IterJsonValue::Number hidden in metadata: [...]
    for bad in ["01", "+1", "-00", "0,1"] {
        let ev_arr = IterJsonValue::Object(vec![
            ("ts".to_string(), IterJsonValue::Number("0".to_string())),
            (
                "metadata".to_string(),
                IterJsonValue::Array(vec![IterJsonValue::Number(bad.to_string())]),
            ),
        ]);
        assert!(
            TraceEventSpec::from_iter_json(&ev_arr).is_err(),
            "expected malformed metadata array number `{bad}` to be rejected"
        );

        let ev_nested_obj = IterJsonValue::Object(vec![
            ("ts".to_string(), IterJsonValue::Number("0".to_string())),
            (
                "metadata".to_string(),
                IterJsonValue::Array(vec![IterJsonValue::Object(vec![(
                    "nested".to_string(),
                    IterJsonValue::Number(bad.to_string()),
                )])]),
            ),
        ]);
        assert!(
            TraceEventSpec::from_iter_json(&ev_nested_obj).is_err(),
            "expected malformed nested metadata object number `{bad}` to be rejected"
        );
    }

    let ev_valid = IterJsonValue::Object(vec![
        ("ts".to_string(), IterJsonValue::Number("0".to_string())),
        (
            "metadata".to_string(),
            IterJsonValue::Array(vec![IterJsonValue::Number("1.5e-2".to_string())]),
        ),
    ]);
    assert!(TraceEventSpec::from_iter_json(&ev_valid).is_ok());
}
