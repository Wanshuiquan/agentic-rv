#![forbid(unsafe_code)]

use std::fs;

use crv_cli::schema::CoreFormulaSpec;
use crv_core::iter_json::IterJsonValue;
use crv_core::{CmpOp, ExactInt, ExactRat, IntArithAtom, IntFormula, IntIndexedTrace, IntPoly, IntSnapshot};
use crv_smt_baseline::StepVerdict;
use crv_smt_baseline::paper_eval::{count_online_vs_ref_and_z3, count_z3_parity_mismatches};
use crv_smt_baseline::suite2::{
    IntFormulaSpec, IntIntervalSpec, IntPolySpec, LiaPolicyFileSpec, decode_int_interval_spec,
    decode_int_poly_spec, decode_lia_policy_file_value, parse_int_formula_spec_iter,
    parse_int_trace_str, run_suite2_parity, run_z3_lia_raw_assertions, try_int_formula_smt,
};
use serde::Deserialize as _;

#[test]
fn round19_minor1_int_smt_env_trailing_semicolon_comment_guarded() {
    let mut snap = IntSnapshot::new();
    snap.insert(
        "r",
        vec![
            vec![ExactInt::zero()],
            vec![ExactInt::from_i64(7), ExactInt::from_i64(9)],
        ],
    );
    let trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![snap], 0).expect("int trace");
    let env_comments = vec![
        "iz_0 ; trailing comment 0".to_string(),
        "iz_1 ; trailing comment 1".to_string(),
    ];

    let f_cmp = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::var(0),
        rhs: IntPoly::constant(ExactInt::zero()),
    });
    let f_rel1 = IntFormula::Rel {
        rel: "r".to_string(),
        args: vec![0],
    };
    let f_rel2 = IntFormula::Rel {
        rel: "r".to_string(),
        args: vec![0, 1],
    };
    let f_tp = IntFormula::Tp(0);

    for (tag, f) in [("cmp", f_cmp), ("rel1", f_rel1), ("rel2", f_rel2), ("tp", f_tp)] {
        let body = try_int_formula_smt(&f, &trace, 0, &env_comments).expect("try_int_formula_smt");
        let wrapped = format!("(exists ((iz_0 Int) (iz_1 Int)) {body})");
        assert_eq!(
            run_z3_lia_raw_assertions(&[wrapped], 2000).expect("z3 lia"),
            vec![true],
            "LIA trailing semicolon comment guard failed on {tag}: body={body}"
        );
    }

    // Raw assertion ending in a `;` comment passed directly to run_z3_lia_raw_assertions
    assert_eq!(
        run_z3_lia_raw_assertions(&["(= 0 0) ; trailing assertion comment".to_string()], 2000)
            .expect("raw trailing comment"),
        vec![true]
    );
}

#[test]
fn round19_minor5_z3_complete_flag_catches_short_verdicts() {
    // Non-truncated full run (`z3_complete = true`) must count missing verdicts via abs_diff
    assert_eq!(
        count_z3_parity_mismatches(&[StepVerdict::Sat], &[true, true], true),
        1
    );
    assert_eq!(
        count_z3_parity_mismatches(&[StepVerdict::Sat], &[true, true, false], true),
        2
    );
    assert_eq!(
        count_online_vs_ref_and_z3(&[true, true], &[true, true], &[StepVerdict::Sat], true),
        1
    );

    // Explicit timed-out truncated run (`z3_complete = false`) compares only the evaluated prefix
    assert_eq!(
        count_z3_parity_mismatches(&[StepVerdict::Sat], &[true, true], false),
        0
    );
    assert_eq!(
        count_online_vs_ref_and_z3(&[true, true], &[true, true], &[StepVerdict::Sat], false),
        0
    );
}

#[test]
fn round19_minor6_lra_policy_logic_field_validated_strictly() {
    let base = std::env::temp_dir().join(format!(
        "crv_round19_minor6_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(&base).unwrap();

    let tr_file = base.join("trace.jsonl");
    fs::write(&tr_file, "{\"ts\":\"0\"}\n").unwrap();

    let run_manifest_with_lra_policy = |tag: &str, pol_json: &str| -> Result<(usize, usize, usize), String> {
        let ppath = base.join(format!("pol_{tag}.json"));
        let mpath = base.join(format!("man_{tag}.json"));
        fs::write(&ppath, pol_json).unwrap();
        let manifest_json = format!(
            r#"{{
  "policies": [
    {{
      "id": "P_{tag}",
      "name": "{tag}",
      "logic": "LRA",
      "policy_file": "{}",
      "traces": [
        {{
          "name": "t",
          "trace_file": "{}",
          "expected_verdicts": [true]
        }}
      ]
    }}
  ]
}}"#,
            ppath.display(),
            tr_file.display()
        );
        fs::write(&mpath, manifest_json).unwrap();
        run_suite2_parity(&mpath)
    };

    // Valid LRA wrapper & root QF_LRA policies must succeed with 0 mismatches
    let (_, _, m1) = run_manifest_with_lra_policy(
        "ok_wrapper",
        r#"{"logic":"LRA","formula":{"kind":"atom","op":"eq","lhs":{"kind":"const","value":0},"rhs":{"kind":"const","value":0}}}"#,
    )
    .expect("LRA wrapper policy");
    assert_eq!(m1, 0);

    let (_, _, m2) = run_manifest_with_lra_policy(
        "ok_qflra_root",
        r#"{"logic":"QF_LRA","kind":"atom","op":"eq","lhs":{"kind":"const","value":0},"rhs":{"kind":"const","value":0}}"#,
    )
    .expect("QF_LRA root policy");
    assert_eq!(m2, 0);

    // Mismatched / invalid `"logic"` values inside LRA policy files must be rejected
    for (tag, bad_json) in [
        (
            "bad_lia",
            r#"{"logic":"LIA","kind":"atom","op":"eq","lhs":{"kind":"const","value":0},"rhs":{"kind":"const","value":0}}"#,
        ),
        (
            "bad_qflia",
            r#"{"logic":"QF_LIA","formula":{"kind":"atom","op":"eq","lhs":{"kind":"const","value":0},"rhs":{"kind":"const","value":0}}}"#,
        ),
        (
            "bad_lir",
            r#"{"logic":"LIR","kind":"atom","op":"eq","lhs":{"kind":"const","value":0},"rhs":{"kind":"const","value":0}}"#,
        ),
        (
            "bad_null",
            r#"{"logic":null,"kind":"atom","op":"eq","lhs":{"kind":"const","value":0},"rhs":{"kind":"const","value":0}}"#,
        ),
        (
            "bad_int",
            r#"{"logic":123,"kind":"atom","op":"eq","lhs":{"kind":"const","value":0},"rhs":{"kind":"const","value":0}}"#,
        ),
    ] {
        assert!(
            run_manifest_with_lra_policy(tag, bad_json).is_err(),
            "expected run_suite2_parity to reject LRA policy with `{tag}`"
        );
    }

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn round19_minor7_bounded_error_echoes_and_utf8_safety() {
    let huge_bad = "α".repeat(5_000);
    let trace_line = format!("{{\"ts\":\"0\",\"relations\":{{\"r\":[[\"{huge_bad}\"]]}}}}\n");
    let err_cell = crv_smt_baseline::suite2::parse_int_trace_str(&trace_line).unwrap_err();
    assert!(
        err_cell.len() < 256 && err_cell.contains("bytes total"),
        "expected bounded error message for huge bad int cell, got len={}: {err_cell}",
        err_cell.len()
    );

    let ts_line = format!("{{\"ts\":\"{huge_bad}\"}}\n");
    let err_ts = crv_smt_baseline::suite2::parse_int_trace_str(&ts_line).unwrap_err();
    assert!(
        err_ts.len() < 256 && err_ts.contains("bytes total"),
        "expected bounded error message for huge bad ts, got len={}: {err_ts}",
        err_ts.len()
    );

    let spec = IntFormulaSpec::IntCmp {
        poly: IntPolySpec {
            constant: "0".to_string(),
            terms: vec![],
        },
        cmp: huge_bad,
    };
    let err_cmp = spec.to_int_formula().unwrap_err();
    assert!(
        err_cmp.len() < 256 && err_cmp.contains("bytes total"),
        "expected bounded error message for huge bad cmp op, got len={}: {err_cmp}",
        err_cmp.len()
    );

    // Huge bad modulus in Congr::to_int_formula must be bounded
    let congr_spec = IntFormulaSpec::Congr {
        poly: IntPolySpec {
            constant: "0".to_string(),
            terms: vec![],
        },
        modulus: "γ".repeat(5_000),
        remainder: "0".to_string(),
    };
    let err_mod = congr_spec.to_int_formula().unwrap_err();
    assert!(
        err_mod.len() < 256 && err_mod.contains("bytes total"),
        "expected bounded error message for huge bad modulus, got len={}: {err_mod}",
        err_mod.len()
    );

    // Huge unknown op in parse_int_formula_spec_iter must be bounded
    let huge_op = "β".repeat(5_000);
    let err_op = parse_int_formula_spec_iter(&format!(r#"{{"op":"{huge_op}"}}"#)).unwrap_err();
    assert!(
        err_op.len() < 256 && err_op.contains("bytes total"),
        "expected bounded error message for huge unknown op, got len={}: {err_op}",
        err_op.len()
    );

    // Huge relation name with non-array in parse_int_trace_str must be bounded
    let huge_rel = "δ".repeat(5_000);
    let err_rel =
        parse_int_trace_str(&format!("{{\"ts\":\"0\",\"relations\":{{\"{huge_rel}\":123}}}}\n"))
            .unwrap_err();
    assert!(
        err_rel.len() < 256 && err_rel.contains("bytes total"),
        "expected bounded error message for huge bad relation name, got len={}: {err_rel}",
        err_rel.len()
    );
}

#[test]
fn round19_deep_nested_some_deserializer_rejected_at_depth_limit_on_2mib_stack() {
    struct NestedSomeDeserializer(usize);

    impl<'de> serde::Deserializer<'de> for NestedSomeDeserializer {
        type Error = serde::de::value::Error;

        fn deserialize_any<V: serde::de::Visitor<'de>>(
            self,
            visitor: V,
        ) -> Result<V::Value, Self::Error> {
            if self.0 == 0 {
                visitor.visit_unit()
            } else {
                visitor.visit_some(NestedSomeDeserializer(self.0 - 1))
            }
        }

        serde::forward_to_deserialize_any! {
            bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
            bytes byte_buf option unit unit_struct newtype_struct seq tuple
            tuple_struct map struct enum identifier ignored_any
        }
    }

    std::thread::Builder::new()
        .name("r19_nested_some_2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            assert!(IntFormulaSpec::deserialize(NestedSomeDeserializer(32_768)).is_err());
            assert!(IntPolySpec::deserialize(NestedSomeDeserializer(32_768)).is_err());
            assert!(IntIntervalSpec::deserialize(NestedSomeDeserializer(32_768)).is_err());
            assert!(LiaPolicyFileSpec::deserialize(NestedSomeDeserializer(32_768)).is_err());
        })
        .expect("spawn 2 MiB thread")
        .join()
        .expect("2 MiB thread panicked");
}

#[test]
fn round20_iter_json_invalid_number_tokens_rejected_in_suite2_and_core_decoders() {
    for bad_num in ["01", "+1", "-00", "01.5", "+0"] {
        // 1. IntPolySpec term variable index
        let poly_val = IterJsonValue::Object(vec![
            ("constant".to_string(), IterJsonValue::Str("0".to_string())),
            (
                "terms".to_string(),
                IterJsonValue::Array(vec![IterJsonValue::Array(vec![
                    IterJsonValue::Number(bad_num.to_string()),
                    IterJsonValue::Str("1".to_string()),
                ])]),
            ),
        ]);
        assert!(
            decode_int_poly_spec(&poly_val).is_err(),
            "decode_int_poly_spec should reject non-RFC8259 Number({bad_num:?})"
        );

        // 2. IntFormulaSpec Tp variable index
        let int_tp_val = IterJsonValue::Object(vec![
            ("op".to_string(), IterJsonValue::Str("Tp".to_string())),
            ("var".to_string(), IterJsonValue::Number(bad_num.to_string())),
        ]);
        assert!(
            crv_smt_baseline::suite2::decode_int_formula_spec_value(&int_tp_val).is_err(),
            "decode_int_formula_spec_value should reject Number({bad_num:?})"
        );

        // 3. CoreFormulaSpec Tp variable index via crv_cli::schema
        let core_tp_val = IterJsonValue::Object(vec![
            ("kind".to_string(), IterJsonValue::Str("tp".to_string())),
            ("var".to_string(), IterJsonValue::Number(bad_num.to_string())),
        ]);
        assert!(
            CoreFormulaSpec::from_iter_json(&core_tp_val).is_err(),
            "CoreFormulaSpec::from_iter_json should reject Number({bad_num:?})"
        );

        // 4. CoreFormulaSpec atom constant via RationalSpec::from_iter_json
        let core_atom_val = IterJsonValue::Object(vec![
            ("kind".to_string(), IterJsonValue::Str("atom".to_string())),
            ("op".to_string(), IterJsonValue::Str("eq".to_string())),
            (
                "lhs".to_string(),
                IterJsonValue::Object(vec![
                    ("kind".to_string(), IterJsonValue::Str("const".to_string())),
                    ("value".to_string(), IterJsonValue::Number(bad_num.to_string())),
                ]),
            ),
            (
                "rhs".to_string(),
                IterJsonValue::Object(vec![
                    ("kind".to_string(), IterJsonValue::Str("const".to_string())),
                    ("value".to_string(), IterJsonValue::Number("0".to_string())),
                ]),
            ),
        ]);
        assert!(
            CoreFormulaSpec::from_iter_json(&core_atom_val).is_err(),
            "CoreFormulaSpec RationalSpec should reject Number({bad_num:?})"
        );
    }
}

fn drop_serde_value_iteratively(root: serde_json::Value) {
    let mut stack = vec![root];
    while let Some(val) = stack.pop() {
        match val {
            serde_json::Value::Array(items) => stack.extend(items),
            serde_json::Value::Object(map) => {
                for (_, child) in map {
                    stack.push(child);
                }
            }
            _ => {}
        }
    }
}

#[test]
fn round19_major2_deep_32768_serde_deserialize_rejected_cleanly_on_2mib_stack() {
    fn json_obj<const N: usize>(entries: [(&str, serde_json::Value); N]) -> serde_json::Value {
        let mut map = serde_json::Map::new();
        for (k, v) in entries {
            map.insert(k.to_string(), v);
        }
        serde_json::Value::Object(map)
    }

    std::thread::Builder::new()
        .name("r19_major2_2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const DEEP: usize = 32_768;

            // 1. Deep 32,768 IntFormulaSpec serde_json::Value must fail cleanly at container depth limit
            let mut f_val = json_obj([
                ("op", serde_json::Value::String("Tp".to_string())),
                ("var", serde_json::Value::from(0u64)),
            ]);
            for _ in 0..DEEP {
                f_val = json_obj([
                    ("op", serde_json::Value::String("Neg".to_string())),
                    ("sub", f_val),
                ]);
            }
            assert!(
                IntFormulaSpec::deserialize(&f_val).is_err(),
                "32768-deep IntFormulaSpec::deserialize must return Err cleanly"
            );

            // 2. Deep 32,768 LiaPolicyFileSpec serde_json::Value
            let pol_val = json_obj([
                ("logic", serde_json::Value::String("LIA".to_string())),
                ("formula", f_val),
            ]);
            assert!(
                LiaPolicyFileSpec::deserialize(&pol_val).is_err(),
                "32768-deep LiaPolicyFileSpec::deserialize must return Err cleanly"
            );
            drop_serde_value_iteratively(pol_val);

            // 3. Deep 32,768 unknown field inside IntPolySpec, IntIntervalSpec, and IntFormulaSpec
            let mut deep_extra_a = serde_json::Value::from(0u64);
            let mut deep_extra_b = serde_json::Value::from(0u64);
            let mut deep_extra_c = serde_json::Value::from(0u64);
            for _ in 0..DEEP {
                deep_extra_a = serde_json::Value::Array(vec![deep_extra_a]);
                deep_extra_b = serde_json::Value::Array(vec![deep_extra_b]);
                deep_extra_c = serde_json::Value::Array(vec![deep_extra_c]);
            }

            let poly_val = json_obj([
                ("constant", serde_json::Value::String("0".to_string())),
                ("terms", serde_json::Value::Array(Vec::new())),
                ("extra", deep_extra_a),
            ]);
            assert!(
                IntPolySpec::deserialize(&poly_val).is_err(),
                "IntPolySpec::deserialize must cut off 32768-deep unknown field cleanly"
            );
            drop_serde_value_iteratively(poly_val);

            let iv_val = json_obj([
                ("lower", serde_json::Value::String("0".to_string())),
                ("left_open", serde_json::Value::Bool(false)),
                ("upper", serde_json::Value::String("1".to_string())),
                ("right_open", serde_json::Value::Bool(false)),
                ("extra", deep_extra_b),
            ]);
            assert!(
                IntIntervalSpec::deserialize(&iv_val).is_err(),
                "IntIntervalSpec::deserialize must cut off 32768-deep unknown field cleanly"
            );
            drop_serde_value_iteratively(iv_val);

            let formula_unknown_val = json_obj([
                ("op", serde_json::Value::String("Tp".to_string())),
                ("var", serde_json::Value::from(0u64)),
                ("extra", deep_extra_c),
            ]);
            assert!(
                IntFormulaSpec::deserialize(&formula_unknown_val).is_err(),
                "IntFormulaSpec::deserialize must cut off 32768-deep unknown field cleanly"
            );
            drop_serde_value_iteratively(formula_unknown_val);

            // 4. Duplicate keys via serde_json::from_str are rejected cleanly
            assert!(
                serde_json::from_str::<IntFormulaSpec>(r#"{"op":"Tp","var":0,"var":1}"#).is_err()
            );
            assert!(
                serde_json::from_str::<IntPolySpec>(
                    r#"{"constant":"0","constant":"1","terms":[]}"#
                )
                .is_err()
            );
        })
        .expect("spawn 2 MiB thread")
        .join()
        .expect("2 MiB thread panicked");
}

#[test]
fn round19_minor2_zero_based_depth_64_boundary_symmetric() {
    let build_neg_chain = |n: usize| -> IntFormulaSpec {
        let mut s = IntFormulaSpec::Tp { var: 0 };
        for _ in 0..n {
            s = IntFormulaSpec::Neg { sub: Box::new(s) };
        }
        s
    };

    // Depth 63 and 64 pass both Serialize and Deserialize cleanly
    for n in [63usize, 64usize] {
        let spec = build_neg_chain(n);
        let json = serde_json::to_string(&spec)
            .unwrap_or_else(|e| panic!("depth {n} Serialize should succeed: {e}"));
        assert_eq!(json, spec.to_json_string());

        let rt_str: IntFormulaSpec = serde_json::from_str(&json)
            .unwrap_or_else(|e| panic!("depth {n} from_str should succeed: {e}"));
        assert_eq!(rt_str.to_json_string(), json);

        let val: serde_json::Value = serde_json::from_str(&json).unwrap();
        let rt_val = IntFormulaSpec::deserialize(&val)
            .unwrap_or_else(|e| panic!("depth {n} Value deserialize should succeed: {e}"));
        assert_eq!(rt_val.to_json_string(), json);

        let pol = LiaPolicyFileSpec {
            logic: "LIA".to_string(),
            formula: spec,
        };
        let pol_json = serde_json::to_string(&pol).expect("LiaPolicyFileSpec depth <= 64 Serialize");
        let pol_rt: LiaPolicyFileSpec =
            serde_json::from_str(&pol_json).expect("LiaPolicyFileSpec depth <= 64 Deserialize");
        assert_eq!(pol_rt.to_json_string(), pol.to_json_string());
    }

    // Depth 65 is rejected symmetrically by Serialize and Deserialize, while iterative APIs succeed
    let spec65 = build_neg_chain(65);
    assert!(serde_json::to_string(&spec65).is_err());
    let json65 = spec65.to_json_string();
    assert!(serde_json::from_str::<IntFormulaSpec>(&json65).is_err());
    let val65: serde_json::Value = serde_json::from_str(&json65).unwrap();
    assert!(IntFormulaSpec::deserialize(&val65).is_err());
    assert!(parse_int_formula_spec_iter(&json65).is_ok());

    let pol65 = LiaPolicyFileSpec {
        logic: "LIA".to_string(),
        formula: spec65,
    };
    assert!(serde_json::to_string(&pol65).is_err());
    let pol65_json = pol65.to_json_string();
    assert!(serde_json::from_str::<LiaPolicyFileSpec>(&pol65_json).is_err());
}

#[test]
fn round19_minor4_direct_decode_rejects_nested_duplicate_keys() {
    let v_poly =
        IterJsonValue::parse(r#"{"constant":"0","terms":[],"meta":[{"k":1,"k":2}]}"#).unwrap();
    assert!(decode_int_poly_spec(&v_poly).is_err());

    let v_iv = IterJsonValue::parse(
        r#"{"lower":"0","left_open":false,"upper":"1","right_open":false,"meta":{"k":1,"k":2}}"#,
    )
    .unwrap();
    assert!(decode_int_interval_spec(&v_iv).is_err());

    let v_pol = IterJsonValue::parse(
        r#"{"logic":"LIA","formula":{"op":"Tp","var":0,"extra":{"a":1,"a":2}}}"#,
    )
    .unwrap();
    assert!(decode_lia_policy_file_value(&v_pol).is_err());
}
