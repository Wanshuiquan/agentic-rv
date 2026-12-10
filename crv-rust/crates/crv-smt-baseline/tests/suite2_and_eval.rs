use std::fs;
use std::path::{Path, PathBuf};

use crv_core::{compile_lia, eval_lia_plan};
use crv_smt_baseline::paper_eval::{
    Rq2Config, Rq3Config, Rq4Config, run_bench_rq2_with_bin, run_bench_rq3_with_bin,
    run_bench_rq4_with_bin,
};
use crv_smt_baseline::suite2::{
    LiaPolicyFileSpec, cmd_gen_dataset, gen_q_split_lia, parse_int_trace_str,
};
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig};

#[test]
fn int_formula_spec_and_trace_parsing() {
    let policy_json = r#"{
        "logic": "LIA",
        "formula": {
            "op": "ExZ",
            "body": {
                "op": "Conj",
                "lhs": {
                    "op": "Once",
                    "interval": { "lower": "0", "left_open": false, "upper": "2", "right_open": false },
                    "sub": {
                        "op": "ExAdom",
                        "body": {
                            "op": "Conj",
                            "lhs": { "op": "Rel", "rel": 0, "vars": [0] },
                            "rhs": {
                                "op": "IntCmp",
                                "poly": { "constant": "0", "terms": [[1, "1"], [0, "-1"]] },
                                "cmp": "Eq"
                            }
                        }
                    }
                },
                "rhs": {
                    "op": "Congr",
                    "poly": { "constant": "0", "terms": [[0, "1"]] },
                    "modulus": "2",
                    "remainder": "0"
                }
            }
        }
    }"#;

    let spec: LiaPolicyFileSpec = serde_json::from_str(policy_json).expect("parse LiaPolicyFileSpec");
    assert_eq!(spec.logic, "LIA");
    let formula = spec.formula.to_int_formula().expect("to_int_formula");
    let plan = compile_lia(&formula).expect("compile_lia");

    let trace_jsonl = concat!(
        "{\"ts\": \"0\", \"relations\": {\"0\": [[\"3\"]]}}\n",
        "{\"ts\": \"1\", \"relations\": {\"0\": [[\"4\"]]}}\n",
        "{\"ts\": \"4\", \"relations\": {\"0\": [[\"5\"]]}}\n",
    );
    let trace = parse_int_trace_str(trace_jsonl).expect("parse_int_trace_str");

    let mut mon = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_lia());
    let expected = [false, true, false];
    for i in 0..trace.len() {
        let lia_v = eval_lia_plan(&plan, &trace, i, &[]);
        let z3_v = mon.step_int_at(&formula, &trace, i, &[]);
        assert_eq!(lia_v, expected[i], "lia mismatch at {i}");
        assert_eq!(
            z3_v,
            if expected[i] {
                StepVerdict::Sat
            } else {
                StepVerdict::Unsat
            },
            "z3 mismatch at {i}"
        );
    }
}

#[test]
fn q_split_lia_generator_and_parity() {
    let (formula, trace) = gen_q_split_lia(42, 10, 4);
    let plan = compile_lia(&formula).expect("compile_lia");
    let mut mon = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_lia());
    for i in 0..trace.len() {
        let lia_v = eval_lia_plan(&plan, &trace, i, &[]);
        let z3_v = mon.step_int_at(&formula, &trace, i, &[]).as_bool();
        assert_eq!(z3_v, Some(lia_v), "Q-SPLIT parity mismatch at {i}");
    }
}

fn unique_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "crv_suite2_{tag}_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn gen_dataset_and_tiny_rq2_rq3_rq4_smoke() {
    let tmp = unique_temp_dir("eval_smoke");

    let ds_dir = tmp.join("dataset");
    cmd_gen_dataset(&ds_dir, 42, 20).expect("gen_dataset");
    for f in ["q_fx.jsonl", "q_split.jsonl", "q_cross.jsonl", "q_calib.jsonl"] {
        assert!(ds_dir.join(f).exists(), "missing dataset file {f}");
    }

    let rq_dir = tmp.join("rq_out");
    let worker = Path::new(env!("CARGO_BIN_EXE_crv-smt-baseline"));
    run_bench_rq2_with_bin(
        &Rq2Config {
            windows: vec![5, 10],
            events: 25,
            tail_events: 25,
            timeout_ms: 100,
            rebuild_factor: 2,
        },
        &rq_dir,
        Some(worker),
    )
    .expect("run_bench_rq2");

    run_bench_rq3_with_bin(
        &Rq3Config {
            tenants: vec![5, 10],
            events_per_tenant: 4,
            z3_max_tenants: 5,
            long_n: 200,
            cuda_hw: false,
        },
        &rq_dir,
        Some(worker),
    )
    .expect("run_bench_rq3");

    run_bench_rq4_with_bin(
        &Rq4Config {
            events: 200,
            rss_events: 500,
            rss_checkpoints: 5,
        },
        &rq_dir,
        Some(worker),
    )
    .expect("run_bench_rq4");

    for csv_name in [
        "rq2_window_scaling.csv",
        "rq2_tail_trace.csv",
        "rq3_throughput.csv",
        "rq3_memory.csv",
        "rq4_bitwidth_ablation.csv",
        "rq4_structure_ablation.csv",
        "rq4_rss_curve.csv",
    ] {
        let p = rq_dir.join(csv_name);
        assert!(p.exists(), "missing {csv_name}");
        let body = fs::read_to_string(&p).expect("read csv");
        assert!(
            body.lines().next().is_some_and(|l| l.starts_with("# provenance: ")),
            "missing `# provenance:` line in {csv_name}"
        );
        assert!(
            body.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).count() >= 2,
            "empty {csv_name}"
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn suite2_parity_works_from_crv_rust_cwd() {
    use std::process::Command;
    let bin = env!("CARGO_BIN_EXE_crv-smt-baseline");
    let crv_rust_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = Command::new(bin)
        .current_dir(&crv_rust_dir)
        .args(["suite2-parity", "--manifest", "../benchmarks/policies/suite2/manifest.json"])
        .output()
        .expect("run suite2-parity");
    assert!(
        out.status.success(),
        "suite2-parity failed from crv-rust cwd: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse parity json");
    assert_eq!(v["parity_mismatch"], 0);
}

#[test]
fn naive_window_rescan_matches_helly_deque() {
    use crv_core::ExactRat;
    use crv_parallel::{HellyContribution, HellyDeque};
    use crv_smt_baseline::paper_eval::eval_naive_window_rescan;
    use crv_smt_baseline::suite2::gen_q_fx_helly;

    let w = 12usize;
    let stream = gen_q_fx_helly(42, 60, w);
    let contribs: Vec<HellyContribution> = stream
        .iter()
        .map(|(ts, ev)| HellyContribution {
            ts: ts.clone(),
            guard_ok: ev.guard_ok,
            opt_lower: ev.lowers.first().cloned(),
            opt_upper: ev.uppers.first().cloned(),
            opt_excl: ev.excluded.first().cloned(),
        })
        .collect();
    let (naive_v, _) = eval_naive_window_rescan(&contribs, w);
    let mut dq = HellyDeque::new(ExactRat::from_i64((w - 1) as i64));
    for (i, c) in contribs.iter().enumerate() {
        assert_eq!(naive_v[i], dq.step(c), "naive_window_rescan mismatch at {i}");
    }
}

#[test]
fn gen_dataset_matches_suite2_policies_and_passes_parity() {
    use crv_cli::schema::{CoreFormulaSpec, parse_core_trace_str};
    use crv_core::{compile_lra, eval_plan};
    use crv_smt_baseline::{Z3Logic, Z3Mode};

    let tmp = unique_temp_dir("gen_parity");
    cmd_gen_dataset(&tmp, 42, 12).expect("cmd_gen_dataset");

    let policies_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../benchmarks/policies/suite2");

    // 1. LRA policies: q_fx, q_calib, q_cross
    for (pol_file, trace_file) in [
        ("q_fx_slippage.json", "q_fx.jsonl"),
        ("q_calib_drift.json", "q_calib.jsonl"),
        ("q_cross_since.json", "q_cross.jsonl"),
    ] {
        let p_raw = fs::read_to_string(policies_dir.join(pol_file)).expect("read policy");
        let spec: CoreFormulaSpec = serde_json::from_str(&p_raw).expect("parse policy");
        let formula = spec.to_core_formula().expect("to_core_formula");
        let plan = compile_lra(&formula).expect("compile_lra");
        let t_raw = fs::read_to_string(tmp.join(trace_file)).expect("read generated trace");
        let trace = parse_core_trace_str(&t_raw).expect("parse generated LRA trace");

        let mut mon = IncrementalZ3Monitor::new(Z3BaselineConfig {
            mode: Z3Mode::IncQe,
            logic: Z3Logic::Lra,
            rebuild_factor: 2,
            min_rebuild_cap: 64,
            timeout_ms: 2000,
        });
        for i in 0..trace.ts().len() {
            let core_v = eval_plan(&plan, &trace, i, &[]);
            let z3_v = mon.step_core_at(&formula, &trace, i, &[]).as_bool();
            assert_eq!(z3_v, Some(core_v), "parity mismatch on {pol_file} @ {i}");
        }
    }

    // 2. LIA policy: q_split_lia.json
    let lia_raw = fs::read_to_string(policies_dir.join("q_split_lia.json")).expect("read q_split");
    let lia_spec: LiaPolicyFileSpec = serde_json::from_str(&lia_raw).expect("parse q_split");
    let lia_formula = lia_spec.formula.to_int_formula().expect("to_int_formula");
    let lia_plan = compile_lia(&lia_formula).expect("compile_lia");
    let lia_trace_raw = fs::read_to_string(tmp.join("q_split.jsonl")).expect("read q_split.jsonl");
    let lia_trace = parse_int_trace_str(&lia_trace_raw).expect("parse_int_trace_str");
    let mut mon_lia = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_lia());
    for i in 0..lia_trace.len() {
        let lia_v = eval_lia_plan(&lia_plan, &lia_trace, i, &[]);
        let z3_v = mon_lia.step_int_at(&lia_formula, &lia_trace, i, &[]).as_bool();
        assert_eq!(z3_v, Some(lia_v), "parity mismatch on q_split @ {i}");
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn bench_suite2_gpu_and_csr_cpu_smoke() {
    use crv_smt_baseline::gpu_cpu_eval::{
        CsrCpuConfig, Suite2GpuConfig, Suite2GpuMode, run_bench_csr_cpu, run_bench_suite2_gpu,
    };

    let tmp = unique_temp_dir("gpu_cpu_smoke");

    run_bench_suite2_gpu(
        &Suite2GpuConfig {
            mode: Suite2GpuMode::CpuSim,
            threads: 4,
            configs: vec![(200, 4, 8)],
        },
        &tmp,
    )
    .expect("run_bench_suite2_gpu");

    let s2_csv = fs::read_to_string(tmp.join("suite2_gpu_vs_cpu.csv")).expect("read suite2 csv");
    assert!(s2_csv.lines().next().is_some_and(|l| l.starts_with("# provenance: ")));
    let s2_lines: Vec<&str> = s2_csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(s2_lines.len(), 3); // header + Q-FX + Q-CALIB
    for row in &s2_lines[1..] {
        assert!(row.ends_with(",false,0"), "unexpected parity/fallback in {row}");
    }

    run_bench_csr_cpu(
        &CsrCpuConfig {
            threads: 4,
            configs: vec![(200, 4), (400, 16)],
        },
        &tmp,
    )
    .expect("run_bench_csr_cpu");

    let csr_csv = fs::read_to_string(tmp.join("local_cpu_csr.csv")).expect("read csr cpu csv");
    assert!(csr_csv.lines().next().is_some_and(|l| l.starts_with("# provenance: ")));
    let csr_lines: Vec<&str> = csr_csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(csr_lines.len(), 3);
    for row in &csr_lines[1..] {
        assert!(row.ends_with(",0"), "unexpected mismatch in {row}");
    }

    let _ = fs::remove_dir_all(&tmp);
}
