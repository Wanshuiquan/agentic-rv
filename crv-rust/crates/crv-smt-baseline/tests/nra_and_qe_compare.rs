use std::fs;
use std::path::PathBuf;

use crv_core::nra_interval_filter::{
    DEFAULT_NRA_FILTER_GRID_CELLS, filter_bool_nra_software, resolve_nra_filter_with_fallback,
};
use crv_core::nra_rqc::nra_decide_1;
use crv_core::{
    compile_nra, eval_core_no_ex_r, rqc_collapse_core_with, try_eval_nra_plan,
};
use crv_cuda::{AdaptiveDispatcher, CpuSimBackend};
use crv_smt_baseline::monitor::check_bool_nra_standalone;
use crv_smt_baseline::nra_eval::{
    BenchNraConfig, BenchQeCompareConfig, build_nra_grid, gen_nra_temporal_trace,
    gen_q_barrier_batch, make_q_amm, make_q_circle, make_q_collinear, make_q_energy,
    run_bench_nra, run_bench_qe_compare,
};
use crv_smt_baseline::{IncrementalZ3Monitor, Z3BaselineConfig};

#[test]
fn temporal_nra_policies_three_way_parity() {
    let w = 4usize;
    for (wl, f) in [
        ("Q-ENERGY", make_q_energy(w)),
        ("Q-CIRCLE", make_q_circle(w)),
        ("Q-AMM", make_q_amm(w)),
        ("Q-COLLINEAR", make_q_collinear(w)),
    ] {
        let trace = gen_nra_temporal_trace(wl, 42, 12, w);
        let plan = compile_nra(&f).expect("compile_nra");
        let run_collapse = matches!(wl, "Q-ENERGY" | "Q-CIRCLE");
        let collapsed = if run_collapse {
            Some(rqc_collapse_core_with(false, &f, None).expect("rqc_collapse"))
        } else {
            None
        };
        let mut z3_mon = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_nra());

        for i in 0..trace.ts().len() {
            let v_nra = try_eval_nra_plan(&plan, &trace, i, &[]).expect("eval_nra");
            if let Some(ref col) = collapsed {
                let col_f = col.try_formula().expect("try_formula");
                let v_col = eval_core_no_ex_r(col_f, &trace, i, &[]).expect("eval_col");
                assert_eq!(v_nra, v_col, "{wl} nra vs collapse mismatch at {i}");
            }
            let v_z3 = z3_mon.step_core_at(&f, &trace, i, &[]).as_bool();
            assert_eq!(v_z3, Some(v_nra), "{wl} z3 vs nra mismatch at {i}");
        }
    }
}

#[test]
fn barrier_batch_four_way_parity() {
    let phis = gen_q_barrier_batch(123, 24, 0.25);
    let grid_cells = DEFAULT_NRA_FILTER_GRID_CELLS as u32;
    let grid = build_nra_grid(grid_cells);
    let disp = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
    let (sim_out, _) = disp
        .eval_nra_filter_batch(&phis, grid_cells)
        .expect("CpuSim batch");

    for (idx, phi) in phis.iter().enumerate() {
        let v_sturm = nra_decide_1(phi).expect("nra_decide_1");
        let fv = filter_bool_nra_software(phi, &grid).expect("filter_sw");
        let v_sw = resolve_nra_filter_with_fallback(phi, fv).expect("resolve_sw");
        let v_z3 = check_bool_nra_standalone(phi, 2000).as_bool();
        assert_eq!(v_sturm, v_sw, "sturm vs sw mismatch at {idx}");
        assert_eq!(v_sturm, sim_out[idx], "sturm vs sim mismatch at {idx}");
        assert_eq!(v_z3, Some(v_sturm), "sturm vs z3 mismatch at {idx}");
    }
}

#[test]
fn bench_nra_and_qe_compare_smoke() {
    let tmp = PathBuf::from("/tmp/crv_smt_nra_qe_smoke");
    let _ = fs::remove_dir_all(&tmp);

    run_bench_nra(
        &BenchNraConfig {
            windows: vec![4],
            events: 8,
            threads: 4,
            batches: vec![32],
            fallback_rates: vec![0.0, 0.10],
            cuda_hw: false,
            timeout_ms: 500,
        },
        &tmp,
    )
    .expect("run_bench_nra");

    for csv in ["rq5_nra_temporal.csv", "rq5_nra_batch_filter.csv"] {
        let body = fs::read_to_string(tmp.join(csv)).expect("read rq5 csv");
        let lines: Vec<&str> = body.lines().collect();
        assert!(lines.len() >= 3, "expected rows in {csv}");
        for row in &lines[1..] {
            assert!(row.ends_with(",0"), "parity mismatch in {csv}: {row}");
        }
    }

    run_bench_qe_compare(
        &BenchQeCompareConfig {
            threads: 4,
            tenants: 4,
            events_per_tenant: 8,
            windows: vec![4],
            cuda_hw: false,
        },
        &tmp,
    )
    .expect("run_bench_qe_compare");

    let rq6 = fs::read_to_string(tmp.join("rq6_qe_paradigm_compare.csv")).expect("read rq6 csv");
    let rq6_lines: Vec<&str> = rq6.lines().collect();
    assert!(rq6_lines.len() >= 10, "expected rows in rq6");
    for row in &rq6_lines[1..] {
        assert!(row.ends_with(",0"), "parity mismatch in rq6: {row}");
    }

    let _ = fs::remove_dir_all(&tmp);
}
