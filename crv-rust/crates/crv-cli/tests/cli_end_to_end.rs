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

#[test]
fn cli_core_rqc_modes_and_sep_tp() {
    let dir = temp_dir("core_rqc_modes");
    let lin_pol = dir.join("lin.json");
    let nra_pol = dir.join("nra.json");
    let unb_pol = dir.join("unbounded.json");
    let sep_pol = dir.join("sep_tp.json");
    let trace_path = dir.join("trace.json");

    // ∃x ∈ ℝ. Once_[0, 1](R(x)) ∧ x >= 2 ∧ x <= 4
    let lin_json = serde_json::json!({
        "kind": "ex_r",
        "inner": {
            "kind": "conj",
            "lhs": {
                "kind": "once",
                "interval": { "left": 0, "right": 1 },
                "inner": { "kind": "rel", "rel": "R", "args": [0] }
            },
            "rhs": {
                "kind": "conj",
                "lhs": {
                    "kind": "atom",
                    "op": "ge",
                    "lhs": { "kind": "var", "id": 0 },
                    "rhs": { "kind": "const", "value": 2 }
                },
                "rhs": {
                    "kind": "atom",
                    "op": "le",
                    "lhs": { "kind": "var", "id": 0 },
                    "rhs": { "kind": "const", "value": 4 }
                }
            }
        }
    });
    fs::write(&lin_pol, serde_json::to_string_pretty(&lin_json).unwrap()).unwrap();

    // Nonlinear: ∃x ∈ ℝ. x*x - 2 = 0 (always true over ℝ)
    let nra_json = serde_json::json!({
        "kind": "ex_r",
        "inner": {
            "kind": "atom",
            "op": "eq",
            "lhs": {
                "kind": "sub",
                "lhs": {
                    "kind": "mul",
                    "lhs": { "kind": "var", "id": 0 },
                    "rhs": { "kind": "var", "id": 0 }
                },
                "rhs": { "kind": "const", "value": 2 }
            },
            "rhs": { "kind": "const", "value": 0 }
        }
    });
    fs::write(&nra_pol, serde_json::to_string_pretty(&nra_json).unwrap()).unwrap();

    // Unbounded temporal horizon: Once_[0, ∞)(P())
    let unb_json = serde_json::json!({
        "kind": "once",
        "interval": { "left": 0 },
        "inner": { "kind": "rel", "rel": "P", "args": [] }
    });
    fs::write(&unb_pol, serde_json::to_string_pretty(&unb_json).unwrap()).unwrap();

    // Bound Tp under ExR: ∃x ∈ ℝ. Tp(0) ∧ (x >= 1)
    let sep_json = serde_json::json!({
        "kind": "ex_r",
        "inner": {
            "kind": "conj",
            "lhs": { "kind": "tp", "var": 0 },
            "rhs": {
                "kind": "atom",
                "op": "ge",
                "lhs": { "kind": "var", "id": 0 },
                "rhs": { "kind": "const", "value": 1 }
            }
        }
    });
    fs::write(&sep_pol, serde_json::to_string_pretty(&sep_json).unwrap()).unwrap();

    let trace_json = serde_json::json!({
        "base_idx": 0,
        "events": [
            { "ts": 0, "relations": { "R": [[3]], "T": [[0]] } },
            { "ts": 2, "relations": { "R": [[5]], "P": [[]], "T": [[1]] } }
        ]
    });
    fs::write(&trace_path, serde_json::to_string_pretty(&trace_json).unwrap()).unwrap();

    // All 4 --rqc modes agree on lin_pol -> [true, false].
    for mode in ["window", "philly", "nra", "nra-collapse"] {
        let chk = Command::new(bin_path())
            .args(["check-policy", "--policy"])
            .arg(&lin_pol)
            .args(["--rqc", mode, "--json"])
            .output()
            .unwrap();
        assert!(chk.status.success(), "check-policy failed for {mode}: {}", String::from_utf8_lossy(&chk.stderr));
        let chk_v: serde_json::Value = serde_json::from_slice(&chk.stdout).unwrap();
        assert_eq!(chk_v["valid"], serde_json::Value::Bool(true));

        let ev = Command::new(bin_path())
            .args(["eval-core", "--policy"])
            .arg(&lin_pol)
            .arg("--trace")
            .arg(&trace_path)
            .args(["--rqc", mode, "--json"])
            .output()
            .unwrap();
        assert!(ev.status.success(), "eval-core failed for {mode}: {}", String::from_utf8_lossy(&ev.stderr));
        let ev_v: serde_json::Value = serde_json::from_slice(&ev.stdout).unwrap();
        assert_eq!(ev_v["traces"][0]["verdicts"], serde_json::json!([true, false]));
    }

    // --sep-tp rejected on window & nra.
    for bad_mode in ["window", "nra"] {
        let bad = Command::new(bin_path())
            .args(["check-policy", "--policy"])
            .arg(&lin_pol)
            .args(["--rqc", bad_mode, "--sep-tp", "--json"])
            .output()
            .unwrap();
        assert!(!bad.status.success(), "--sep-tp should fail for {bad_mode}");
    }

    // Nonlinear policy: rejected by window & philly (exit code 2), accepted by nra & nra-collapse.
    for rej_mode in ["window", "philly"] {
        let rej = Command::new(bin_path())
            .args(["check-policy", "--policy"])
            .arg(&nra_pol)
            .args(["--rqc", rej_mode, "--json"])
            .output()
            .unwrap();
        assert_eq!(rej.status.code(), Some(2), "expected exit 2 for {rej_mode}");
        let rej_v: serde_json::Value = serde_json::from_slice(&rej.stdout).unwrap();
        assert_eq!(rej_v["valid"], serde_json::Value::Bool(false));
    }
    for ok_mode in ["nra", "nra-collapse"] {
        let ev = Command::new(bin_path())
            .args(["eval-core", "--policy"])
            .arg(&nra_pol)
            .arg("--trace")
            .arg(&trace_path)
            .args(["--rqc", ok_mode, "--json"])
            .output()
            .unwrap();
        assert!(ev.status.success(), "nonlinear eval-core failed for {ok_mode}");
        let ev_v: serde_json::Value = serde_json::from_slice(&ev.stdout).unwrap();
        assert_eq!(ev_v["traces"][0]["verdicts"], serde_json::json!([true, true]));
    }

    // Unbounded Once_[0, inf): nra rejects (exit 2), nra-collapse accepts with "unbounded" horizon & [false, true].
    let unb_rej = Command::new(bin_path())
        .args(["check-policy", "--policy"])
        .arg(&unb_pol)
        .args(["--rqc", "nra", "--json"])
        .output()
        .unwrap();
    assert_eq!(unb_rej.status.code(), Some(2));
    let unb_ok = Command::new(bin_path())
        .args(["eval-core", "--policy"])
        .arg(&unb_pol)
        .arg("--trace")
        .arg(&trace_path)
        .args(["--rqc", "nra-collapse", "--json"])
        .output()
        .unwrap();
    assert!(unb_ok.status.success(), "nra-collapse unbounded failed: {}", String::from_utf8_lossy(&unb_ok.stderr));
    let unb_v: serde_json::Value = serde_json::from_slice(&unb_ok.stdout).unwrap();
    assert_eq!(unb_v["past_horizon"], serde_json::json!("unbounded"));
    assert_eq!(unb_v["traces"][0]["verdicts"], serde_json::json!([false, true]));

    // sep_tp: ExR binding Tp(0) fails philly without --sep-tp (exit 2), succeeds with --sep-tp on TimesInDataDomain trace -> [false, true].
    let sep_no = Command::new(bin_path())
        .args(["check-policy", "--policy"])
        .arg(&sep_pol)
        .args(["--rqc", "philly", "--json"])
        .output()
        .unwrap();
    assert_eq!(sep_no.status.code(), Some(2));
    let sep_yes = Command::new(bin_path())
        .args(["eval-core", "--policy"])
        .arg(&sep_pol)
        .arg("--trace")
        .arg(&trace_path)
        .args(["--rqc", "philly", "--sep-tp", "--json"])
        .output()
        .unwrap();
    assert!(sep_yes.status.success(), "philly --sep-tp eval failed: {}", String::from_utf8_lossy(&sep_yes.stderr));
    let sep_v: serde_json::Value = serde_json::from_slice(&sep_yes.stdout).unwrap();
    assert_eq!(sep_v["traces"][0]["verdicts"], serde_json::json!([false, true]));
}

#[test]
fn cli_check_lia_and_eval_lia_window_and_philly() {
    let dir = temp_dir("lia_cli");
    let ok_pol = dir.join("lia_ok.json");
    let bad_pol = dir.join("lia_bad.json");
    let sep_pol = dir.join("lia_sep_tp.json");
    let trace_path = dir.join("lia_trace.json");

    // ∃x ∈ ℤ. Once_[0, 1](R(x)) ∧ (x + y ≡ 0 (mod 3))
    let ok_json = serde_json::json!({
        "kind": "ex_z",
        "inner": {
            "kind": "conj",
            "lhs": {
                "kind": "once",
                "interval": { "left": 0, "right": 1 },
                "inner": { "kind": "rel", "rel": "R", "args": [0] }
            },
            "rhs": {
                "kind": "atom",
                "atom": {
                    "kind": "congr",
                    "expr": {
                        "kind": "add",
                        "lhs": { "kind": "var", "id": 0 },
                        "rhs": { "kind": "var", "id": 1 }
                    },
                    "modulus": 3,
                    "rem": 0
                }
            }
        }
    });
    fs::write(&ok_pol, serde_json::to_string_pretty(&ok_json).unwrap()).unwrap();

    // NonAffineProduct: Var(0) * Var(1) = 0
    let bad_json = serde_json::json!({
        "kind": "atom",
        "op": "eq",
        "lhs": {
            "kind": "mul",
            "lhs": { "kind": "var", "id": 0 },
            "rhs": { "kind": "var", "id": 1 }
        },
        "rhs": { "kind": "const", "value": 0 }
    });
    fs::write(&bad_pol, serde_json::to_string_pretty(&bad_json).unwrap()).unwrap();

    // ∃x ∈ ℤ. Tp(0) ∧ (x ≡ 1 (mod 2))
    let sep_json = serde_json::json!({
        "kind": "ex_z",
        "inner": {
            "kind": "conj",
            "lhs": { "kind": "tp", "var": 0 },
            "rhs": {
                "kind": "atom",
                "atom": {
                    "kind": "congr",
                    "expr": { "kind": "var", "id": 0 },
                    "modulus": 2,
                    "rem": 1
                }
            }
        }
    });
    fs::write(&sep_pol, serde_json::to_string_pretty(&sep_json).unwrap()).unwrap();

    let trace_json = serde_json::json!({
        "base_idx": 0,
        "events": [
            { "ts": 0, "relations": { "R": [[2]], "T": [[0]] } },
            { "ts": 2, "relations": { "R": [[4]], "T": [[1]] } }
        ]
    });
    fs::write(&trace_path, serde_json::to_string_pretty(&trace_json).unwrap()).unwrap();

    // Invalid LIA policy exits with code 2 & valid=false.
    let bad_chk = Command::new(bin_path())
        .args(["check-lia", "--policy"])
        .arg(&bad_pol)
        .args(["--json"])
        .output()
        .unwrap();
    assert_eq!(bad_chk.status.code(), Some(2));
    let bad_v: serde_json::Value = serde_json::from_slice(&bad_chk.stdout).unwrap();
    assert_eq!(bad_v["valid"], serde_json::Value::Bool(false));

    // --sep-tp rejected on window.
    let bad_sep = Command::new(bin_path())
        .args(["check-lia", "--policy"])
        .arg(&ok_pol)
        .args(["--rqc", "window", "--sep-tp"])
        .output()
        .unwrap();
    assert!(!bad_sep.status.success());

    // window vs philly vs philly --sep-tp parity -> [true, false] with --env '[1]'.
    for extra in [&["--rqc", "window"][..], &["--rqc", "philly"][..], &["--rqc", "philly", "--sep-tp"][..]] {
        let chk = Command::new(bin_path())
            .args(["check-lia", "--policy"])
            .arg(&ok_pol)
            .args(extra)
            .arg("--json")
            .output()
            .unwrap();
        assert!(chk.status.success(), "check-lia failed for {extra:?}: {}", String::from_utf8_lossy(&chk.stderr));
        let chk_v: serde_json::Value = serde_json::from_slice(&chk.stdout).unwrap();
        assert_eq!(chk_v["valid"], serde_json::Value::Bool(true));

        let ev = Command::new(bin_path())
            .args(["eval-lia", "--policy"])
            .arg(&ok_pol)
            .arg("--trace")
            .arg(&trace_path)
            .args(["--env", "[1]"])
            .args(extra)
            .arg("--json")
            .output()
            .unwrap();
        assert!(ev.status.success(), "eval-lia failed for {extra:?}: {}", String::from_utf8_lossy(&ev.stderr));
        let ev_v: serde_json::Value = serde_json::from_slice(&ev.stdout).unwrap();
        assert_eq!(ev_v["traces"][0]["verdicts"], serde_json::json!([true, false]));
    }

    // --anchor 1 selects single verdict [false].
    let ev_anchor = Command::new(bin_path())
        .args(["eval-lia", "--policy"])
        .arg(&ok_pol)
        .arg("--trace")
        .arg(&trace_path)
        .args(["--env", "[1]", "--anchor", "1", "--rqc", "philly", "--json"])
        .output()
        .unwrap();
    assert!(ev_anchor.status.success());
    let anchor_v: serde_json::Value = serde_json::from_slice(&ev_anchor.stdout).unwrap();
    assert_eq!(anchor_v["traces"][0]["verdicts"], serde_json::json!([false]));

    // sep_tp for ExZ binding Tp(0): philly without --sep-tp exits 2, with --sep-tp gives [false, true].
    let sep_no = Command::new(bin_path())
        .args(["check-lia", "--policy"])
        .arg(&sep_pol)
        .args(["--rqc", "philly", "--json"])
        .output()
        .unwrap();
    assert_eq!(sep_no.status.code(), Some(2));

    let sep_yes = Command::new(bin_path())
        .args(["eval-lia", "--policy"])
        .arg(&sep_pol)
        .arg("--trace")
        .arg(&trace_path)
        .args(["--rqc", "philly", "--sep-tp", "--json"])
        .output()
        .unwrap();
    assert!(sep_yes.status.success(), "eval-lia philly --sep-tp failed: {}", String::from_utf8_lossy(&sep_yes.stderr));
    let sep_v: serde_json::Value = serde_json::from_slice(&sep_yes.stdout).unwrap();
    assert_eq!(sep_v["traces"][0]["verdicts"], serde_json::json!([false, true]));
}

#[test]
fn cli_filter_nra_modes_and_parity() {
    let dir = temp_dir("filter_nra");
    let batch_path = dir.join("batch.json");

    // 0: x^2 + 1 <= 0 -> false (DefiniteFalse across Cauchy box & tails)
    // 1: x^4 - 5x^2 + 4 < 0 -> true (non-convex two-interval witness x = 3/2)
    // 2: Guard(false) -> false
    // 3: (x^2 - 2)^2 <= 0 -> true (even-root tangency fallback to exact CPU nra_decide_1)
    let batch_json = serde_json::json!({
        "grid_cells": 64,
        "formulas": [
            { "kind": "atom", "poly": [1, 0, 1], "op": "le" },
            { "kind": "atom", "poly": [4, 0, -5, 0, 1], "op": "lt" },
            { "kind": "guard", "value": false },
            { "kind": "atom", "poly": [4, 0, -4, 0, 1], "op": "le" }
        ]
    });
    let raw_batch = serde_json::to_string_pretty(&batch_json).unwrap();
    fs::write(&batch_path, &raw_batch).unwrap();

    for mode in ["software", "cpu-sim", "auto"] {
        let out = Command::new(bin_path())
            .args(["filter-nra", "--batch"])
            .arg(&batch_path)
            .args(["--mode", mode, "--min-batch", "1", "--json"])
            .output()
            .unwrap();
        assert!(out.status.success(), "filter-nra failed for {mode}: {}", String::from_utf8_lossy(&out.stderr));
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(v["mode"], serde_json::json!(mode));
        assert_eq!(v["grid_cells"], serde_json::json!(64));
        assert_eq!(v["min_batch"], serde_json::json!(1));
        assert_eq!(v["total_formulas"], serde_json::json!(4));
        assert_eq!(v["verdicts"], serde_json::json!([false, true, false, true]));
        assert_eq!(v["true_count"], serde_json::json!(2));
        assert_eq!(v["false_count"], serde_json::json!(2));
        if mode == "auto" {
            if crv_cuda_ffi::cuda_hardware_available() {
                assert_eq!(v["backend"], serde_json::json!("cuda-hw"));
                assert_eq!(v["fallback_triggered"], serde_json::json!(false));
                assert!(v["fallback_reason"].is_null());
                assert!(v["definite_false_count"].as_u64().unwrap() >= 1);
                assert!(v["unknown_fallback_count"].as_u64().unwrap() >= 1);
            } else {
                assert_eq!(v["backend"], serde_json::json!("cpu-fallback"));
                assert_eq!(v["fallback_triggered"], serde_json::json!(true));
                assert_eq!(v["fallback_reason"], serde_json::json!("HardwareUnavailable"));
                assert_eq!(v["definite_true_count"], serde_json::json!(0));
                assert_eq!(v["definite_false_count"], serde_json::json!(0));
                assert_eq!(v["unknown_fallback_count"], v["total_formulas"]);
            }
        } else {
            assert!(v["definite_false_count"].as_u64().unwrap() >= 1);
            assert!(v["unknown_fallback_count"].as_u64().unwrap() >= 1);
        }
        assert!(v["total_ns"].as_u64().is_some());
    }

    // Default `--mode auto` without `--min-batch` uses min_batch == 512.
    let default_auto_out = Command::new(bin_path())
        .args(["filter-nra", "--batch"])
        .arg(&batch_path)
        .args(["--mode", "auto", "--json"])
        .output()
        .unwrap();
    assert!(
        default_auto_out.status.success(),
        "filter-nra default auto failed: {}",
        String::from_utf8_lossy(&default_auto_out.stderr)
    );
    let dav: serde_json::Value = serde_json::from_slice(&default_auto_out.stdout).unwrap();
    assert_eq!(dav["mode"], serde_json::json!("auto"));
    assert_eq!(dav["min_batch"], serde_json::json!(512));
    assert_eq!(dav["verdicts"], serde_json::json!([false, true, false, true]));
    assert_eq!(dav["backend"], serde_json::json!("cpu-fallback"));
    assert_eq!(dav["fallback_triggered"], serde_json::json!(true));
    assert_eq!(
        dav["fallback_reason"],
        serde_json::json!(if crv_cuda_ffi::cuda_hardware_available() {
            "BelowGpuThreshold"
        } else {
            "HardwareUnavailable"
        })
    );
    assert_eq!(dav["unknown_fallback_count"], dav["total_formulas"]);

    // --batch-json inline path + --grid-cells override.
    let inline_out = Command::new(bin_path())
        .args(["filter-nra", "--batch-json", &raw_batch, "--mode", "cpu-sim", "--grid-cells", "32", "--min-batch", "1", "--json"])
        .output()
        .unwrap();
    assert!(inline_out.status.success());
    let iv: serde_json::Value = serde_json::from_slice(&inline_out.stdout).unwrap();
    assert_eq!(iv["grid_cells"], serde_json::json!(32));
    assert_eq!(iv["verdicts"], serde_json::json!([false, true, false, true]));

    // Validation errors: --grid-cells 0 and conflicting --batch + --batch-json.
    assert!(
        !Command::new(bin_path())
            .args(["filter-nra", "--batch-json", &raw_batch, "--grid-cells", "0"])
            .output()
            .unwrap()
            .status
            .success()
    );
    assert!(
        !Command::new(bin_path())
            .args(["filter-nra", "--batch"])
            .arg(&batch_path)
            .args(["--batch-json", &raw_batch])
            .output()
            .unwrap()
            .status
            .success()
    );

    // --mode cuda-hw: parity if GPU available, non-zero error if unavailable.
    let hw_out = Command::new(bin_path())
        .args(["filter-nra", "--batch"])
        .arg(&batch_path)
        .args(["--mode", "cuda-hw", "--min-batch", "1", "--json"])
        .output()
        .unwrap();
    if crv_cuda_ffi::cuda_hardware_available() {
        assert!(hw_out.status.success(), "cuda-hw failed unexpectedly: {}", String::from_utf8_lossy(&hw_out.stderr));
        let hv: serde_json::Value = serde_json::from_slice(&hw_out.stdout).unwrap();
        assert_eq!(hv["backend"], serde_json::json!("cuda-hw"));
        assert_eq!(hv["verdicts"], serde_json::json!([false, true, false, true]));
        assert!(hv["gpu_phase_timings"].is_object());
    } else {
        assert!(!hw_out.status.success(), "cuda-hw should fail when CUDA hardware is unavailable");
    }
}

#[test]
fn cli_schema_ext_deep_32768_and_serde_depth_bounds() {
    use crv_cli::schema::{CmpOpSpec, PolySpec};
    use crv_cli::schema_ext::{
        BoolNraSpec, IntArithAtomSpec, IntFormulaSpec, IntPolySpec, IntSpec, UniPolyRatSpec,
        parse_bool_nra_str, parse_int_formula_str, parse_int_trace_str,
        parse_nra_filter_batch_str,
    };

    // 1. 2 MiB thread stack test at depth 32,768 across IntPolySpec, IntFormulaSpec, BoolNraSpec.
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const DEPTH: usize = 32_768;

            // IntPolySpec depth 32,768
            let mut p1 = IntPolySpec::Var { id: 0 };
            let mut p2 = IntPolySpec::Var { id: 1 };
            for _ in 0..DEPTH {
                p1 = IntPolySpec::Add {
                    lhs: Box::new(p1),
                    rhs: Box::new(IntPolySpec::Const { value: IntSpec::Int(1) }),
                };
                p2 = IntPolySpec::Add {
                    lhs: Box::new(p2),
                    rhs: Box::new(IntPolySpec::Const { value: IntSpec::Int(1) }),
                };
            }
            let p1_clone = p1.clone();
            assert_eq!(p1, p1_clone);
            assert_ne!(p1, p2);
            assert!(!format!("{p1:?}").is_empty());
            drop(p2);

            // IntFormulaSpec depth 32,768 -> to_json_string -> parse_int_formula_str roundtrip
            let mut f1 = IntFormulaSpec::Tp { var: 0 };
            let mut f2 = IntFormulaSpec::Tp { var: 1 };
            for _ in 0..DEPTH {
                f1 = IntFormulaSpec::Neg { inner: Box::new(f1) };
                f2 = IntFormulaSpec::Neg { inner: Box::new(f2) };
            }
            let f1_clone = f1.clone();
            assert_eq!(f1, f1_clone);
            assert_ne!(f1, f2);
            assert!(!format!("{f1:?}").is_empty());
            let f1_json = f1.to_json_string();
            let f1_parsed = parse_int_formula_str(&f1_json).expect("32,768-deep IntFormulaSpec parse");
            assert_eq!(f1_parsed, f1_clone);
            drop(f2);
            drop(f1_parsed);
            drop(f1_clone);
            drop(f1);

            // IntFormulaSpec wrapping depth-32,768 IntPolySpec
            let deep_atom_formula = IntFormulaSpec::Atom {
                atom: IntArithAtomSpec::Cmp {
                    op: CmpOpSpec::Eq,
                    lhs: p1,
                    rhs: IntPolySpec::Const { value: IntSpec::Int(0) },
                },
            };
            let deep_atom_json = deep_atom_formula.to_json_string();
            let deep_atom_parsed = parse_int_formula_str(&deep_atom_json)
                .expect("32,768-deep IntPolySpec inside IntFormulaSpec");
            assert_eq!(deep_atom_parsed, deep_atom_formula);
            drop(deep_atom_parsed);
            drop(deep_atom_formula);

            // BoolNraSpec depth 32,768 -> to_json_string -> parse_bool_nra_str roundtrip
            let mut b1 = BoolNraSpec::Guard { value: true };
            let mut b2 = BoolNraSpec::Guard { value: false };
            for _ in 0..DEPTH {
                b1 = BoolNraSpec::Neg { inner: Box::new(b1) };
                b2 = BoolNraSpec::Neg { inner: Box::new(b2) };
            }
            let b1_clone = b1.clone();
            assert_eq!(b1, b1_clone);
            assert_ne!(b1, b2);
            assert!(!format!("{b1:?}").is_empty());
            let b1_json = b1.to_json_string();
            let b1_parsed = parse_bool_nra_str(&b1_json).expect("32,768-deep BoolNraSpec parse");
            assert_eq!(b1_parsed, b1_clone);
            drop(b2);
            drop(b1_parsed);
            drop(b1_clone);
            drop(b1);

            let _ = std::mem::size_of::<PolySpec>();
        })
        .unwrap();
    handle.join().unwrap();

    // 2. Serde 0-based depth limit <= 64 Ok vs 65 Err across schema_ext types.
    let make_int_neg = |d: usize| {
        let mut f = IntFormulaSpec::Tp { var: 0 };
        for _ in 0..d {
            f = IntFormulaSpec::Neg { inner: Box::new(f) };
        }
        f
    };
    let int_64 = make_int_neg(64);
    let int_64_s = serde_json::to_string(&int_64).expect("IntFormulaSpec Neg^64 Serialize Ok");
    assert_eq!(
        serde_json::from_str::<IntFormulaSpec>(&int_64_s).expect("IntFormulaSpec Neg^64 Deserialize Ok"),
        int_64
    );
    let int_65 = make_int_neg(65);
    assert!(serde_json::to_string(&int_65).is_err());
    assert!(serde_json::from_str::<IntFormulaSpec>(&int_65.to_json_string()).is_err());

    let make_int_add = |d: usize| {
        let mut p = IntPolySpec::Var { id: 0 };
        for _ in 0..d {
            p = IntPolySpec::Add {
                lhs: Box::new(p),
                rhs: Box::new(IntPolySpec::Const { value: IntSpec::Int(1) }),
            };
        }
        p
    };
    let atom_64 = IntFormulaSpec::Atom {
        atom: IntArithAtomSpec::Cmp {
            op: CmpOpSpec::Eq,
            lhs: make_int_add(62),
            rhs: IntPolySpec::Var { id: 0 },
        },
    };
    let atom_64_s = serde_json::to_string(&atom_64).expect("IntFormulaSpec::Atom(Add^62) depth 64 Ok");
    assert_eq!(
        serde_json::from_str::<IntFormulaSpec>(&atom_64_s).expect("Deserialize depth 64 Ok"),
        atom_64
    );
    let atom_65 = IntFormulaSpec::Atom {
        atom: IntArithAtomSpec::Cmp {
            op: CmpOpSpec::Eq,
            lhs: make_int_add(63),
            rhs: IntPolySpec::Var { id: 0 },
        },
    };
    assert!(serde_json::to_string(&atom_65).is_err());
    assert!(serde_json::from_str::<IntFormulaSpec>(&atom_65.to_json_string()).is_err());

    let make_b_neg = |d: usize| {
        let mut b = BoolNraSpec::Atom {
            poly: UniPolyRatSpec { coeffs: vec![] },
            op: CmpOpSpec::Eq,
        };
        for _ in 0..d {
            b = BoolNraSpec::Neg { inner: Box::new(b) };
        }
        b
    };
    let b_64 = make_b_neg(64);
    let b_64_s = serde_json::to_string(&b_64).expect("BoolNraSpec Neg^64 Serialize Ok");
    assert_eq!(
        serde_json::from_str::<BoolNraSpec>(&b_64_s).expect("BoolNraSpec Neg^64 Deserialize Ok"),
        b_64
    );
    let b_65 = make_b_neg(65);
    assert!(serde_json::to_string(&b_65).is_err());
    assert!(serde_json::from_str::<BoolNraSpec>(&b_65.to_json_string()).is_err());

    // 3. Duplicate-key rejection across schema_ext parsers.
    assert!(parse_int_formula_str(r#"{"kind":"tp","var":0,"var":1}"#).is_err());
    assert!(parse_int_trace_str(r#"{"events":[{"ts":0,"ts":1}]}"#).is_err());
    assert!(parse_bool_nra_str(r#"{"kind":"guard","value":true,"value":false}"#).is_err());
    assert!(parse_nra_filter_batch_str(r#"{"formulas":[],"formulas":[]}"#).is_err());
}

#[test]
fn cli_filter_nra_exhaustive_thresholds_and_errors() {
    use serde_json::{Value, json};

    let dir = temp_dir("filter_nra_thresholds");
    let path = dir.join("batch.json");
    let formulas = json!([
        {"kind": "guard", "value": true},
        {"kind": "atom", "poly": [], "op": "ne"},
        {"kind": "atom", "poly": [4, 0, -4, 0, 1], "op": "eq"}
    ]);
    let raw = json!({"grid_cells": 11, "formulas": formulas}).to_string();
    fs::write(&path, &raw).unwrap();
    let file_input = ["--batch", path.to_str().unwrap()];
    let inline_input = ["--batch-json", &raw];
    let run = |input: &[&str], flags: &[&str]| {
        Command::new(bin_path())
            .arg("filter-nra")
            .args(input)
            .args(flags)
            .arg("--json")
            .output()
            .unwrap()
    };
    let report = |input: &[&str], flags: &[&str]| -> Value {
        let out = run(input, flags);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{flags:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let result: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(result["verdicts"], json!([true, false, true]));
        assert_eq!(result["total_formulas"], 3);
        assert_eq!(result["true_count"], 2);
        assert_eq!(result["false_count"], 1);
        result
    };

    let hw_available = crv_cuda_ffi::cuda_hardware_available();
    let auto_backend = if hw_available { "cuda-hw" } else { "cpu-fallback" };
    for (mode, backend) in [
        ("software", "software"),
        ("cpu-sim", "cpu-sim"),
        ("auto", auto_backend),
    ] {
        for input in [&file_input, &inline_input] {
            let result = report(input, &["--mode", mode, "--min-batch", "3"]);
            assert_eq!(result["mode"], mode);
            assert_eq!(result["backend"], backend);
            assert_eq!(result["grid_cells"], 11);
            if mode == "auto" && !hw_available {
                assert_eq!(result["fallback_triggered"], true);
                assert_eq!(result["fallback_reason"], "HardwareUnavailable");
                assert_eq!(result["unknown_fallback_count"], result["total_formulas"]);
            } else {
                assert_eq!(result["fallback_triggered"], false);
                assert!(result["fallback_reason"].is_null());
            }
        }
    }

    let auto_default = report(&inline_input, &["--mode", "auto"]);
    assert_eq!(auto_default["min_batch"], 512);
    assert_eq!(auto_default["backend"], "cpu-fallback");
    assert_eq!(auto_default["fallback_triggered"], true);
    assert_eq!(
        auto_default["fallback_reason"],
        if hw_available {
            "BelowGpuThreshold"
        } else {
            "HardwareUnavailable"
        }
    );
    assert_eq!(auto_default["unknown_fallback_count"], 3);

    let sim_default = report(&inline_input, &["--mode", "cpu-sim"]);
    assert_eq!(sim_default["min_batch"], 64);
    assert_eq!(sim_default["backend"], "cpu-fallback");
    assert_eq!(sim_default["fallback_triggered"], true);
    assert_eq!(sim_default["fallback_reason"], "BelowGpuThreshold");

    let default_grid = formulas.to_string();
    for (input, override_flags, expected_grid) in [
        (inline_input, &[][..], 11),
        (inline_input, &["--grid-cells", "7"][..], 7),
        (
            ["--batch-json", &default_grid],
            &[][..],
            crv_core::DEFAULT_NRA_FILTER_GRID_CELLS,
        ),
    ] {
        let mut flags = vec!["--mode", "software"];
        flags.extend_from_slice(override_flags);
        assert_eq!(report(&input, &flags)["grid_cells"], expected_grid);
    }

    for (threshold, fallback) in [("4", true), ("3", false), ("2", false)] {
        let result = report(
            &inline_input,
            &["--mode", "cpu-sim", "--min-batch", threshold],
        );
        assert_eq!(result["min_batch"], threshold.parse::<usize>().unwrap());
        assert_eq!(result["fallback_triggered"], fallback);
        if fallback {
            assert_eq!(result["backend"], "cpu-fallback");
            assert_eq!(result["fallback_reason"], "BelowGpuThreshold");
            assert_eq!(result["unknown_fallback_count"], 3);
        } else {
            assert_eq!(result["backend"], "cpu-sim");
            assert!(result["fallback_reason"].is_null());
            assert_eq!(result["unknown_fallback_count"], 1);
        }
    }

    let zero_grid = json!({"grid_cells": 0, "formulas": formulas}).to_string();
    for (input, flags, expected) in [
        (&inline_input[..], &["--unknown"][..], "unknown flag"),
        (&inline_input, &["--mode", "bogus"], "unsupported"),
        (&inline_input, &["--mode", "--json"], "unsupported"),
        (&inline_input, &["--grid-cells", "0"], "at least 1"),
        (&inline_input, &["--grid-cells", "-1"], "invalid integer"),
        (&inline_input, &["--min-batch", "none"], "invalid integer"),
        (
            &["--batch-json", &zero_grid],
            &["--grid-cells", "7"],
            "at least 1",
        ),
        (&file_input, &inline_input, "cannot specify both"),
        (&[], &[], "is required"),
    ] {
        let out = run(input, flags);
        assert_eq!(out.status.code(), Some(1), "{input:?} {flags:?}");
        assert!(out.stdout.is_empty());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(expected), "{input:?} {flags:?}: {stderr}");
    }
    if !hw_available {
        let out = run(&inline_input, &["--mode", "cuda-hw", "--min-batch", "4"]);
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("CUDA hardware is unavailable"));
    }

    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn cli_lia_exhaustive_exit_codes_anchors_and_env() {
    use num_bigint::BigInt;
    use serde_json::{Value, json};

    let dir = temp_dir("lia_cli_exit_codes");
    let write = |name: &str, body: Value| {
        let path = dir.join(name);
        fs::write(&path, body.to_string()).unwrap();
        path
    };
    let big = BigInt::from(1u8) << 200usize;
    let trace_json = json!({
        "base_idx": 11,
        "events": [
            {"ts": 0, "relations": {"R": [[(&big + 7u8).to_string()]], "T": [[11]]}},
            {"ts": 2, "relations": {"R": [[(&big + 8u8).to_string()]], "T": [[12]]}},
            {"ts": 3, "relations": {"T": [[13]]}}
        ]
    });
    let trace = write("trace.json", trace_json.clone());
    let mut missing_local_timepoint = trace_json;
    missing_local_timepoint["events"][0]["relations"]["T"] = json!([[11], [12]]);
    missing_local_timepoint["events"][1]["relations"]["T"] = json!([]);
    let bad_timepoint = write("timepoint.json", missing_local_timepoint);
    let vr = |id| json!({"kind": "var", "id": id});
    let policy = write(
        "linear.json",
        json!({
            "kind": "ex_z",
            "inner": {
                "kind": "conj",
                "lhs": {"kind": "once", "interval": {"left": 0, "right": 1},
                        "inner": {"kind": "rel", "rel": "R", "args": [0]}},
                "rhs": {"kind": "cmp", "op": "eq",
                        "lhs": {"kind": "add", "lhs": vr(0), "rhs": vr(1)},
                        "rhs": vr(2)}
            }
        }),
    );
    let sep_policy = write(
        "separation.json",
        json!({
            "kind": "ex_z",
            "inner": {"kind": "conj", "lhs": {"kind": "tp", "var": 0},
                      "rhs": {"kind": "congr", "expr": vr(0), "modulus": 2, "rem": 0}}
        }),
    );
    let malformed = dir.join("malformed.json");
    fs::write(&malformed, "{").unwrap();
    let absent = dir.join("absent.json");

    let run =
        |sub: &str, policy: &std::path::Path, trace: Option<&std::path::Path>, flags: &[&str]| {
            let mut command = Command::new(bin_path());
            command.args([sub, "--policy"]).arg(policy);
            if let Some(trace) = trace {
                command.arg("--trace").arg(trace);
            }
            command.args(flags).arg("--json").output().unwrap()
        };
    let expect_json = |out: std::process::Output, code| -> Value {
        assert_eq!(
            out.status.code(),
            Some(code),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let expect_error = |out: std::process::Output, diagnostic: &str| {
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{stderr}");
        assert!(out.stdout.is_empty());
        assert!(
            stderr.contains(diagnostic),
            "expected {diagnostic:?} in {stderr:?}"
        );
    };

    let numeric_env = format!("[-7,{big}]");
    let string_env = json!([-7, big.to_string()]).to_string();
    for mode_flags in [
        &["--rqc", "window"][..],
        &["--rqc", "philly"],
        &["--rqc", "philly", "--sep-tp"],
    ] {
        assert_eq!(
            expect_json(run("check-lia", &policy, None, mode_flags), 0)["valid"],
            true
        );
        for env in [&numeric_env, &string_env] {
            let mut flags = mode_flags.to_vec();
            flags.extend(["--env", env]);
            let full = expect_json(run("eval-lia", &policy, Some(&trace), &flags), 0);
            let report = &full["traces"][0];
            assert_eq!(report["base_idx"], 11);
            assert_eq!(report["verdicts"], json!([true, false, false]));
            assert_eq!(report["true_count"], 1);
            assert_eq!(report["false_count"], 2);

            for (anchor, index) in [("0", 0), ("2", 2)] {
                let mut selected = flags.clone();
                selected.extend(["--anchor", anchor]);
                let single = expect_json(run("eval-lia", &policy, Some(&trace), &selected), 0);
                assert_eq!(
                    single["traces"][0]["verdicts"],
                    json!([report["verdicts"][index]])
                );
            }
            flags.extend(["--anchor", "3"]);
            expect_error(run("eval-lia", &policy, Some(&trace), &flags), "anchor");
        }
    }

    let rejected = [
        (
            "NonAffineProduct",
            json!({"kind": "cmp", "op": "eq",
                                    "lhs": {"kind": "mul", "lhs": vr(0), "rhs": vr(1)},
                                    "rhs": {"kind": "const", "value": 0}}),
        ),
        (
            "InvalidModulus",
            json!({"kind": "congr", "expr": vr(0), "modulus": 0, "rem": 0}),
        ),
        (
            "UnguardedAdom",
            json!({"kind": "ex_adom",
                                "inner": {"kind": "neg", "inner": {"kind": "rel", "rel": "R", "args": [0]}}}),
        ),
        (
            "UnboundedHorizon",
            json!({"kind": "once", "interval": {"left": 0},
                                   "inner": {"kind": "rel", "rel": "P", "args": []}}),
        ),
    ];
    for (diagnostic, body) in rejected {
        let invalid = write(&format!("{diagnostic}.json"), body);
        for mode in ["window", "philly"] {
            let flags = ["--rqc", mode];
            let checked = expect_json(run("check-lia", &invalid, None, &flags), 2);
            assert_eq!(checked["valid"], false);
            assert!(
                checked["error"].as_str().unwrap().contains(diagnostic),
                "{mode}: {checked}"
            );
            expect_error(run("eval-lia", &invalid, Some(&trace), &flags), diagnostic);
        }
    }

    for (sub, trace_arg) in [("check-lia", None), ("eval-lia", Some(trace.as_path()))] {
        expect_error(run(sub, &absent, trace_arg, &[]), "failed to read");
        expect_error(
            run(sub, &malformed, trace_arg, &[]),
            "invalid LIA policy JSON",
        );
        expect_error(
            run(sub, &policy, trace_arg, &["--rqc", "window", "--sep-tp"]),
            "only supported",
        );
    }
    expect_error(
        run("eval-lia", &policy, Some(&absent), &[]),
        "failed to read",
    );
    expect_error(
        run("eval-lia", &policy, Some(&trace), &["--env", "[\"1.5\"]"]),
        "invalid --env JSON",
    );

    let philly = ["--rqc", "philly"];
    let separated = ["--rqc", "philly", "--sep-tp"];
    assert_eq!(
        expect_json(run("check-lia", &sep_policy, None, &philly), 2)["valid"],
        false
    );
    assert_eq!(
        expect_json(run("check-lia", &sep_policy, None, &separated), 0)["valid"],
        true
    );
    let verdicts = expect_json(run("eval-lia", &sep_policy, Some(&trace), &separated), 0);
    assert_eq!(
        verdicts["traces"][0]["verdicts"],
        json!([false, true, false])
    );
    expect_error(
        run("eval-lia", &sep_policy, Some(&bad_timepoint), &separated),
        "global timepoint is missing from its own snapshot",
    );

    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn cli_core_rqc_four_mode_matrix_and_error_contracts() {
    use serde_json::{Value, json};

    let dir = temp_dir("core_rqc_multi_trace");
    let write = |name: &str, body: Value| {
        let path = dir.join(name);
        fs::write(&path, body.to_string()).unwrap();
        path
    };
    let traces = [
        write(
            "trace_a.json",
            json!({"base_idx": 10, "events": [
                {"ts": 0, "relations": {"R": [["3/2"]], "T": [[10]], "P": [[]]}},
                {"ts": 1, "relations": {"R": [["4/3"]], "T": [[11]]}},
                {"ts": 3, "relations": {"R": [["4/3"]], "T": [[12]]}}
            ]}),
        ),
        write(
            "trace_b.json",
            json!({"base_idx": 42, "events": [
                {"ts": 0, "relations": {"R": [["4/3"]]}},
                {"ts": 2, "relations": {"R": [[2]], "T": [[42], [43]], "P": [[]]}}
            ]}),
        ),
    ];
    let var = |id| json!({"kind": "var", "id": id});
    let linear = write(
        "linear.json",
        json!({
            "kind": "ex_r",
            "inner": {
                "kind": "conj",
                "lhs": {"kind": "once", "interval": {"left": 0, "right": 1},
                        "inner": {"kind": "rel", "rel": "R", "args": [0]}},
                "rhs": {"kind": "atom", "op": "ge", "lhs": var(0), "rhs": var(1)}
            }
        }),
    );
    let nonlinear = write(
        "nonlinear.json",
        json!({
            "kind": "ex_r",
            "inner": {"kind": "atom", "op": "eq", "rhs": var(1),
                      "lhs": {"kind": "mul", "lhs": var(0), "rhs": var(0)}}
        }),
    );
    let sep_policy = write(
        "separation.json",
        json!({
            "kind": "ex_r",
            "inner": {"kind": "conj", "lhs": {"kind": "tp", "var": 0},
                      "rhs": {"kind": "atom", "op": "ge", "lhs": var(0),
                              "rhs": {"kind": "const", "value": 11}}}
        }),
    );
    let unguarded = write(
        "unguarded.json",
        json!({
            "kind": "ex_adom",
            "inner": {"kind": "neg", "inner": {"kind": "rel", "rel": "R", "args": [0]}}
        }),
    );
    let unbounded = write(
        "unbounded.json",
        json!({
            "kind": "once", "interval": {"left": 0},
            "inner": {"kind": "rel", "rel": "P", "args": []}
        }),
    );

    let run = |sub: &str, policy: &std::path::Path, trace_paths: &[PathBuf], flags: &[&str]| {
        let mut command = Command::new(bin_path());
        command.args([sub, "--policy"]).arg(policy);
        for path in trace_paths {
            command.arg("--trace").arg(path);
        }
        command.args(flags).arg("--json").output().unwrap()
    };
    let expect_json = |out: std::process::Output, code| -> Value {
        assert_eq!(
            out.status.code(),
            Some(code),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let expect_error = |out: std::process::Output, diagnostic: &str| {
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{stderr}");
        assert!(out.stdout.is_empty());
        assert!(
            stderr.contains(diagnostic),
            "expected {diagnostic:?} in {stderr:?}"
        );
    };
    let expect_traces = |report: &Value, expected: &[Value]| {
        let reports = report["traces"].as_array().unwrap();
        assert_eq!(reports.len(), expected.len());
        for (index, (got, want)) in reports.iter().zip(expected).enumerate() {
            assert_eq!(got["path"], traces[index].to_str().unwrap());
            assert_eq!(got["base_idx"], [10, 42][index]);
            assert_eq!(&got["verdicts"], want);
            let verdicts = want.as_array().unwrap();
            let yes = verdicts
                .iter()
                .filter(|v| v.as_bool() == Some(true))
                .count();
            assert_eq!(got["true_count"], yes);
            assert_eq!(got["false_count"], verdicts.len() - yes);
        }
    };

    for mode in ["window", "philly", "nra", "nra-collapse"] {
        let flags = ["--rqc", mode, "--env", "[\"3/2\"]"];
        let report = expect_json(run("eval-core", &linear, &traces, &flags), 0);
        assert_eq!(report["past_horizon"], "1");
        assert_eq!(report["future_horizon"], "0");
        expect_traces(&report, &[json!([true, true, false]), json!([false, true])]);

        let nonlinear_ok = matches!(mode, "nra" | "nra-collapse");
        let check = run("check-policy", &nonlinear, &[], &["--rqc", mode]);
        assert_eq!(
            expect_json(check, if nonlinear_ok { 0 } else { 2 })["valid"],
            nonlinear_ok
        );
        if nonlinear_ok {
            let report = expect_json(run("eval-core", &nonlinear, &traces, &flags), 0);
            expect_traces(&report, &[json!([true, true, true]), json!([true, true])]);
        }

        for (policy, diagnostic, expected) in [
            // The collapsed evaluator can use later values from the same trace's active domain.
            (
                &unguarded,
                "UnguardedAdom",
                [json!([true, true, true]), json!([true, true])],
            ),
            (
                &unbounded,
                "UnboundedHorizon",
                [json!([true, true, true]), json!([false, true])],
            ),
        ] {
            let collapse = mode == "nra-collapse";
            let check = run("check-policy", policy, &[], &["--rqc", mode]);
            let report = expect_json(check, if collapse { 0 } else { 2 });
            assert_eq!(report["valid"], collapse);
            if collapse {
                let report = expect_json(run("eval-core", policy, &traces, &flags), 0);
                expect_traces(&report, &expected);
                if diagnostic == "UnboundedHorizon" {
                    assert_eq!(report["past_horizon"], "unbounded");
                }
            } else {
                assert!(
                    report["error"].as_str().unwrap().contains(diagnostic),
                    "{mode}: {report}"
                );
            }
        }
    }

    for mode in ["window", "nra"] {
        let flags = ["--rqc", mode, "--sep-tp"];
        expect_error(
            run("check-policy", &sep_policy, &[], &flags),
            "only supported",
        );
        expect_error(
            run("eval-core", &sep_policy, &traces, &flags),
            "only supported",
        );
    }
    let separated = ["--rqc", "philly", "--sep-tp"];
    let good = expect_json(run("eval-core", &sep_policy, &traces[..1], &separated), 0);
    expect_traces(&good, &[json!([false, true, true])]);
    expect_error(
        run("eval-core", &sep_policy, &traces, &separated),
        "trace global timepoints missing from active data domain",
    );

    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn cli_schema_ext_adversarial_json_and_deep_32768() {
    use crv_cli::schema::CmpOpSpec;
    use crv_cli::schema_ext::{
        BoolNraSpec, IntArithAtomSpec, IntPolySpec, IntSpec, NraFilterBatchSpec, parse_int_env_str,
        parse_int_formula_str, parse_int_trace_str, parse_nra_filter_batch_str,
    };
    use crv_core::iter_json::IterJsonValue;

    let nested_duplicate = r#"{"formulas":[],"metadata":[{"extra":1,"\u0065xtra":2}]}"#;
    let error = parse_nra_filter_batch_str(nested_duplicate).unwrap_err();
    assert!(
        error.contains("duplicate") && error.contains("extra"),
        "{error}"
    );
    let error = parse_int_formula_str(r#"{"kind":"tp","var":0,"var":1}"#).unwrap_err();
    assert!(
        error.contains("duplicate") && error.contains("var"),
        "{error}"
    );

    // Unique undeclared fields are ignored. They cannot replace required fields or kinds.
    let with_extra = r#"{"formulas":[{"kind":"guard","value":true,"tag":"metadata"}],"extra":7}"#;
    assert_eq!(
        parse_nra_filter_batch_str(with_extra),
        parse_nra_filter_batch_str(r#"[{"kind":"guard","value":true}]"#)
    );
    assert!(
        parse_nra_filter_batch_str(r#"{"formula":[]}"#)
            .unwrap_err()
            .contains("formulas")
    );
    assert!(
        parse_nra_filter_batch_str(r#"[{"kind":"alien","value":true}]"#)
            .unwrap_err()
            .contains("unknown BoolNraSpec kind")
    );
    for error in [
        parse_nra_filter_batch_str(r#"{"formulas":[]} []"#).unwrap_err(),
        parse_int_formula_str(r#"{"kind":"tp","var":0} garbage"#).unwrap_err(),
    ] {
        assert!(error.contains("trailing"), "{error}");
    }

    for zero in [r#""1/0""#, r#"{"num":1,"den":0}"#] {
        let raw_batch = format!(r#"[{{"kind":"atom","poly":[{zero}],"op":"eq"}}]"#);
        let batch = parse_nra_filter_batch_str(&raw_batch).expect("rational representation parses");
        assert_eq!(
            batch.to_bool_nras().unwrap_err(),
            "rational denominator cannot be zero"
        );
        let raw_trace = format!(r#"{{"events":[{{"ts":{zero}}}]}}"#);
        let error = parse_int_trace_str(&raw_trace).unwrap_err();
        assert!(
            error.contains("rational denominator cannot be zero"),
            "{error}"
        );
    }
    let zero_modulus = parse_int_formula_str(
        r#"{"kind":"congr","expr":{"kind":"var","id":0},"modulus":0,"rem":0}"#,
    )
    .unwrap()
    .to_int_formula()
    .unwrap();
    assert_eq!(
        crv_core::compile_lia(&zero_modulus).err(),
        Some(crv_core::LiaCompileError::InvalidModulus)
    );
    for malformed in ["1.5", "+-1", ""] {
        let raw = serde_json::json!([malformed]).to_string();
        let error = parse_int_env_str(&raw).unwrap_err();
        assert!(error.contains("integer literal"), "{raw}: {error}");
        assert!(IntSpec::Text(malformed.to_owned()).to_exact_int().is_err());
    }
    assert!(parse_int_env_str("[1.5]").is_err());

    fn assert_serde_depth_boundary<T>(at_limit: T, over_limit: T, over_json: String)
    where
        T: serde::Serialize + serde::de::DeserializeOwned + std::fmt::Debug + PartialEq,
    {
        let json = serde_json::to_string(&at_limit).expect("depth 64 must serialize");
        assert_eq!(
            serde_json::from_str::<T>(&json).expect("depth 64 must deserialize"),
            at_limit
        );
        let error = serde_json::to_string(&over_limit).unwrap_err();
        assert!(error.to_string().contains("depth"), "{error}");
        let error = serde_json::from_str::<T>(&over_json).unwrap_err();
        assert!(error.to_string().contains("depth"), "{error}");
    }

    let make_poly = |depth| {
        (0..depth).fold(IntPolySpec::Var { id: 7 }, |rhs, _| IntPolySpec::Sub {
            lhs: Box::new(IntPolySpec::Const {
                value: IntSpec::Int(-3),
            }),
            rhs: Box::new(rhs),
        })
    };
    let poly65 = make_poly(65);
    let json65 = poly65.to_json_string();
    assert_serde_depth_boundary(make_poly(64), poly65, json65);

    let make_atom = |poly_depth| IntArithAtomSpec::Cmp {
        op: CmpOpSpec::Ge,
        lhs: make_poly(poly_depth),
        rhs: IntPolySpec::Var { id: 0 },
    };
    let atom65 = make_atom(64);
    let json65 = atom65.to_json_string();
    assert_serde_depth_boundary(make_atom(63), atom65, json65);

    // Batch depth is measured from each formula root.
    let make_batch = |depth| NraFilterBatchSpec {
        grid_cells: Some(8),
        formulas: vec![
            BoolNraSpec::Guard { value: false },
            (0..depth).fold(BoolNraSpec::Guard { value: true }, |inner, _| {
                BoolNraSpec::Neg {
                    inner: Box::new(inner),
                }
            }),
        ],
    };
    let batch65 = make_batch(65);
    let json65 = batch65.to_json_string();
    assert_eq!(parse_nra_filter_batch_str(&json65).unwrap(), batch65);
    assert_serde_depth_boundary(make_batch(64), batch65, json65);

    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let poly = make_poly(32_768);
            let mut bytes = Vec::new();
            poly.write_json(&mut bytes).unwrap();
            let text = poly.to_json_string();
            assert_eq!(bytes, text.as_bytes());
            let raw = IterJsonValue::parse_unique(&text, "IntPolySpec").unwrap();
            let roundtrip = IntPolySpec::from_iter_json(&raw).unwrap();
            assert_eq!(roundtrip, poly);
            assert_eq!(roundtrip.to_json_string(), text);
        })
        .unwrap()
        .join()
        .unwrap();
}
