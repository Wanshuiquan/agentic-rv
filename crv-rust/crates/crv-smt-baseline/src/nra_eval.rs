use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use crv_bench::generators::SplitMix64;
use crv_bench::provenance::compute_latency_tails;
use crv_cli::schema::{CoreFormulaSpec, parse_core_trace_str};
use crv_cli::schema_ext::NraFilterBatchSpec;
use crv_core::nra_interval_filter::{
    DEFAULT_NRA_FILTER_GRID_CELLS, filter_bool_nra_software, resolve_nra_filter_with_fallback,
};
use crv_core::nra_rqc::{BoolNRA, UniPolyRat, nra_decide_1};
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactRat, IndexedTrace, Interval, LowerBound, Poly, RightBound,
    Snapshot, UpperBound, compile_lia, compile_lia_philly_rqc, compile_lra, compile_lra_philly_rqc,
    compile_nra, eval_core_no_ex_r, eval_lia_plan, eval_plan, rqc_collapse_core_with,
    try_eval_lia_philly_plan, try_eval_lra_philly_plan, try_eval_nra_plan,
};
use crv_cuda::{
    AdaptiveDispatcher, CpuSimBackend, GpuBoundsMode, HellyEventInput, marshal_helly_batch,
};
use crv_cuda_ffi::{CudaHardwareBackend, cuda_device_name, cuda_hardware_available};
use crv_parallel::{
    HellyContribution, HellyDeque, compile_online_lia, compile_online_lra,
};
use rayon::prelude::*;
use serde::Deserialize;

use crate::config::Z3BaselineConfig;
use crate::monitor::{IncrementalZ3Monitor, check_bool_nra_standalone};
use crate::suite2::{gen_q_calib_helly, gen_q_cross_since, gen_q_fx_helly, gen_q_split_lia};

pub fn build_nra_grid(grid_cells: u32) -> Vec<(ExactRat, ExactRat)> {
    let n = grid_cells.max(1) as i128;
    let span = 32i128; // [-16, 16]
    (0..n)
        .map(|i| {
            let lo = ExactRat::new(-16 * n + i * span, n);
            let hi = ExactRat::new(-16 * n + (i + 1) * span, n);
            (lo, hi)
        })
        .collect()
}

fn helly_stream_to_core_formula_and_trace(
    stream: &[(ExactRat, HellyEventInput)],
    w: usize,
) -> Result<(CoreFormula, IndexedTrace), String> {
    let has_excl = stream.iter().any(|(_, ev)| !ev.excluded.is_empty());
    let mut ts = Vec::with_capacity(stream.len());
    let mut snaps = Vec::with_capacity(stream.len());
    for (t, ev) in stream {
        ts.push(t.clone());
        let mut s = Snapshot::new();
        if ev.guard_ok {
            let l = match ev.lowers.first() {
                Some(LowerBound::Finite { val, strict: false }) => val.clone(),
                other => {
                    return Err(format!("unsupported lower bound in Helly stream: {other:?}"));
                }
            };
            let u = match ev.uppers.first() {
                Some(UpperBound::Finite { val, strict: false }) => val.clone(),
                other => {
                    return Err(format!("unsupported upper bound in Helly stream: {other:?}"));
                }
            };
            if has_excl {
                let e = ev
                    .excluded
                    .first()
                    .cloned()
                    .unwrap_or_else(|| l.sub(&ExactRat::one()));
                s.insert("Ev", vec![vec![l, u, e]]);
            } else {
                s.insert("Ev", vec![vec![l, u]]);
            }
        }
        snaps.push(s);
    }
    let trace = IndexedTrace::try_new(ts, snaps, 0)
        .ok_or_else(|| "invalid helly trace".to_string())?;
    let iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(w.saturating_sub(1) as i64)),
        left_open: false,
        right_open: false,
    };
    let formula = if has_excl {
        // ExR(x=3), ExAdom(l=2), ExAdom(u=1), ExAdom(e=0)
        let ok = CoreFormula::Conj(
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Atom(ArithAtom {
                    op: CmpOp::Le,
                    lhs: Poly::var(2),
                    rhs: Poly::var(3),
                })),
                Box::new(CoreFormula::Atom(ArithAtom {
                    op: CmpOp::Le,
                    lhs: Poly::var(3),
                    rhs: Poly::var(1),
                })),
            )),
            Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom {
                op: CmpOp::Eq,
                lhs: Poly::var(3),
                rhs: Poly::var(0),
            })))),
        );
        let body = CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "Ev".to_string(),
                args: vec![2, 1, 0],
            }),
            Box::new(CoreFormula::Neg(Box::new(ok))),
        );
        CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv,
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
                CoreFormula::ExAdom(Box::new(body)),
            ))))),
        )))))
    } else {
        // ExR(x=2), ExAdom(l=1), ExAdom(u=0)
        let ok = CoreFormula::Conj(
            Box::new(CoreFormula::Atom(ArithAtom {
                op: CmpOp::Le,
                lhs: Poly::var(1),
                rhs: Poly::var(2),
            })),
            Box::new(CoreFormula::Atom(ArithAtom {
                op: CmpOp::Le,
                lhs: Poly::var(2),
                rhs: Poly::var(0),
            })),
        );
        let body = CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "Ev".to_string(),
                args: vec![1, 0],
            }),
            Box::new(CoreFormula::Neg(Box::new(ok))),
        );
        CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv,
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
                body,
            ))))),
        )))))
    };
    Ok((formula, trace))
}

fn write_csv(path: &Path, header: &[&str], rows: &[Vec<String>]) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create_dir_all: {e}"))?;
    }
    let mut out = String::new();
    out.push_str(&header.join(","));
    out.push('\n');
    for r in rows {
        out.push_str(&r.join(","));
        out.push('\n');
    }
    fs::write(path, out).map_err(|e| format!("write `{}`: {e}", path.display()))
}

fn resolve_manifest_rel(manifest_path: &Path, rel: &str) -> PathBuf {
    let p = Path::new(rel);
    if p.is_absolute() && p.exists() {
        return p.to_path_buf();
    }
    let abs = fs::canonicalize(manifest_path).unwrap_or_else(|_| manifest_path.to_path_buf());
    for anc in abs.ancestors() {
        let cand = anc.join(rel);
        if cand.exists() {
            return cand;
        }
    }
    PathBuf::from(rel)
}

// ============================================================================
// 1. Programmatic Temporal NRA Constructors & Seeded Trace Generators
// ============================================================================

/// `Q-ENERGY`: ∃vmax ∈ (0, 10]. ¬Once_[0, W] (∃adom vx, vy. Vel(vx, vy) ∧ ¬(vx² + vy² ≤ vmax²))
pub fn make_q_energy(w: usize) -> CoreFormula {
    // Under ExR(vmax) [var 2], ExAdom(vx) [var 1], ExAdom(vy) [var 0]
    let vx2_plus_vy2 = Poly::Add(
        Box::new(Poly::Mul(Box::new(Poly::var(1)), Box::new(Poly::var(1)))),
        Box::new(Poly::Mul(Box::new(Poly::var(0)), Box::new(Poly::var(0)))),
    );
    let vmax2 = Poly::Mul(Box::new(Poly::var(2)), Box::new(Poly::var(2)));
    let inner_body = CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "Vel".to_string(),
            args: vec![1, 0],
        }),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Le,
            lhs: vx2_plus_vy2,
            rhs: vmax2,
        })))),
    );
    let once_viol = CoreFormula::Once(
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(w as i64)),
            left_open: false,
            right_open: false,
        },
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            inner_body,
        ))))),
    );
    let guard_vmax = CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Gt,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::zero()),
        })),
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Le,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::from_i64(10)),
        })),
    );
    CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(guard_vmax),
        Box::new(CoreFormula::Neg(Box::new(once_viol))),
    )))
}

/// `Q-CIRCLE`: ∃r ∈ [1, 5]. ¬Once_[0, W] (∃adom x, y. Pos(x, y) ∧ ¬(r² - 1 ≤ x² + y² ∧ x² + y² ≤ r² + 1))
pub fn make_q_circle(w: usize) -> CoreFormula {
    let x2_y2 = Poly::Add(
        Box::new(Poly::Mul(Box::new(Poly::var(1)), Box::new(Poly::var(1)))),
        Box::new(Poly::Mul(Box::new(Poly::var(0)), Box::new(Poly::var(0)))),
    );
    let r2 = Poly::Mul(Box::new(Poly::var(2)), Box::new(Poly::var(2)));
    let r2_m1 = Poly::Sub(
        Box::new(r2.clone()),
        Box::new(Poly::constant(ExactRat::one())),
    );
    let r2_p1 = Poly::Add(Box::new(r2), Box::new(Poly::constant(ExactRat::one())));
    let ok = CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Ge,
            lhs: x2_y2.clone(),
            rhs: r2_m1,
        })),
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Le,
            lhs: x2_y2,
            rhs: r2_p1,
        })),
    );
    let inner_body = CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "Pos".to_string(),
            args: vec![1, 0],
        }),
        Box::new(CoreFormula::Neg(Box::new(ok))),
    );
    let once_viol = CoreFormula::Once(
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(w as i64)),
            left_open: false,
            right_open: false,
        },
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            inner_body,
        ))))),
    );
    let guard_r = CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Ge,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::one()),
        })),
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Le,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::from_i64(5)),
        })),
    );
    CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(guard_r),
        Box::new(CoreFormula::Neg(Box::new(once_viol))),
    )))
}

/// `Q-AMM`: ∃λ ∈ (0, 2]. ¬Once_[0, W] (∃adom x, y, k. Pool(x, y, k) ∧ ¬(λ² x y ≥ k ∧ λ x ≤ 2 y))
pub fn make_q_amm(w: usize) -> CoreFormula {
    // Under ExR(λ) [3], ExAdom(x) [2], ExAdom(y) [1], ExAdom(k) [0]
    let lam2_xy = Poly::Mul(
        Box::new(Poly::Mul(Box::new(Poly::var(3)), Box::new(Poly::var(3)))),
        Box::new(Poly::Mul(Box::new(Poly::var(2)), Box::new(Poly::var(1)))),
    );
    let lam_x = Poly::Mul(Box::new(Poly::var(3)), Box::new(Poly::var(2)));
    let two_y = Poly::Mul(
        Box::new(Poly::constant(ExactRat::from_i64(2))),
        Box::new(Poly::var(1)),
    );
    let ok = CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Ge,
            lhs: lam2_xy,
            rhs: Poly::var(0),
        })),
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Le,
            lhs: lam_x,
            rhs: two_y,
        })),
    );
    let inner_body = CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "Pool".to_string(),
            args: vec![2, 1, 0],
        }),
        Box::new(CoreFormula::Neg(Box::new(ok))),
    );
    let once_viol = CoreFormula::Once(
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(w as i64)),
            left_open: false,
            right_open: false,
        },
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            CoreFormula::ExAdom(Box::new(inner_body)),
        ))))),
    );
    let guard_lam = CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Gt,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::zero()),
        })),
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Le,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::from_i64(2)),
        })),
    );
    CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(guard_lam),
        Box::new(CoreFormula::Neg(Box::new(once_viol))),
    )))
}

/// `Q-COLLINEAR`: ∃u ∃v. ¬Once_[0, W] (∃adom x, y. Pt(x, y) ∧ ¬(y = u x + v))
pub fn make_q_collinear(w: usize) -> CoreFormula {
    // Under ExR(u) [3], ExR(v) [2], ExAdom(x) [1], ExAdom(y) [0]
    let ux_plus_v = Poly::Add(
        Box::new(Poly::Mul(Box::new(Poly::var(3)), Box::new(Poly::var(1)))),
        Box::new(Poly::var(2)),
    );
    let inner_body = CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "Pt".to_string(),
            args: vec![1, 0],
        }),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(0),
            rhs: ux_plus_v,
        })))),
    );
    let once_viol = CoreFormula::Once(
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(w as i64)),
            left_open: false,
            right_open: false,
        },
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            inner_body,
        ))))),
    );
    CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Neg(
        Box::new(once_viol),
    )))))
}

pub fn gen_nra_temporal_trace(workload: &str, seed: u64, n: usize, w: usize) -> IndexedTrace {
    let mut rng = SplitMix64(seed);
    let mut ts = Vec::with_capacity(n);
    let mut snaps = Vec::with_capacity(n);
    for i in 0..n {
        ts.push(ExactRat::from_i64(i as i64));
        let mut s = Snapshot::new();
        match workload {
            "Q-ENERGY" => {
                let viol = i % (w.max(2) + 5) == w + 2;
                let (vx, vy) = if viol {
                    (8, 7) // 64+49=113 > 100
                } else {
                    (rng.gen_range_i64(1, 7), rng.gen_range_i64(1, 7)) // <= 98 <= 100
                };
                s.insert(
                    "Vel",
                    vec![vec![ExactRat::from_i64(vx), ExactRat::from_i64(vy)]],
                );
            }
            "Q-CIRCLE" => {
                let viol = i % (w.max(2) + 6) == w + 3;
                let (x, y) = if viol { (7, 7) } else { (2, 1) }; // r=2 -> r²±1 = [3,5]; 2²+1²=5
                s.insert("Pos", vec![vec![ExactRat::from_i64(x), ExactRat::from_i64(y)]]);
            }
            "Q-AMM" => {
                let viol = i % (w.max(2) + 7) == w + 3;
                let (x, y, k) = if viol { (10, 1, 100) } else { (4, 4, 16) };
                s.insert(
                    "Pool",
                    vec![vec![
                        ExactRat::from_i64(x),
                        ExactRat::from_i64(y),
                        ExactRat::from_i64(k),
                    ]],
                );
            }
            "Q-COLLINEAR" => {
                let viol = i % (w.max(2) + 4) == w + 1;
                let x = (i % 5) as i64;
                let y = if viol { 2 * x + 5 } else { 2 * x + 1 };
                s.insert("Pt", vec![vec![ExactRat::from_i64(x), ExactRat::from_i64(y)]]);
            }
            _ => {}
        }
        snaps.push(s);
    }
    IndexedTrace::try_new(ts, snaps, 0).expect("valid NRA trace")
}

// ============================================================================
// 2. Route-3 1D Non-Convex Barrier Batch Generator (Q-BARRIER-BATCH)
// ============================================================================

pub fn gen_q_barrier_batch(
    seed: u64,
    batch_size: usize,
    fallback_rate_target: f64,
) -> Vec<BoolNRA> {
    let mut rng = SplitMix64(seed);
    let mut out = Vec::with_capacity(batch_size);
    let fb_threshold = (fallback_rate_target.clamp(0.0, 1.0) * 1000.0) as u64;

    for i in 0..batch_size {
        let pick = (rng.next_u64() % 1000) < fb_threshold;
        let phi = if pick {
            // Exact irrational tangency / Sturm-fallback trap: (z^2 - p)^2 <= 0 (p in {2,3,5,7})
            let p = [2i64, 3, 5, 7][i % 4];
            BoolNRA::Atom {
                poly: UniPolyRat::from_coeffs(vec![
                    ExactRat::from_i64(p * p),
                    ExactRat::zero(),
                    ExactRat::from_i64(-2 * p),
                    ExactRat::zero(),
                    ExactRat::one(),
                ]),
                op: CmpOp::Le,
            }
        } else {
            match i % 4 {
                0 => {
                    // Cauchy-tail certifiable: -z^4 + a z^2 - b < 0 (always true as z -> inf)
                    let a = rng.gen_range_i64(1, 5);
                    let b = rng.gen_range_i64(1, 5);
                    BoolNRA::Atom {
                        poly: UniPolyRat::from_coeffs(vec![
                            ExactRat::from_i64(-b),
                            ExactRat::zero(),
                            ExactRat::from_i64(a),
                            ExactRat::zero(),
                            ExactRat::from_i64(-1),
                        ]),
                        op: CmpOp::Lt,
                    }
                }
                1 => {
                    // Strictly positive SOS: z^4 + a z^2 + b <= 0 (grid DefiniteFalse)
                    let a = rng.gen_range_i64(1, 6);
                    let b = rng.gen_range_i64(1, 6);
                    BoolNRA::Atom {
                        poly: UniPolyRat::from_coeffs(vec![
                            ExactRat::from_i64(b),
                            ExactRat::zero(),
                            ExactRat::from_i64(a),
                            ExactRat::zero(),
                            ExactRat::one(),
                        ]),
                        op: CmpOp::Le,
                    }
                }
                2 => {
                    // Double-well feasible: z^4 - 5 z^2 + 4 < 0 ∧ z^2 - 2 > 0 (grid DefiniteTrue)
                    BoolNRA::Conj(
                        Box::new(BoolNRA::Atom {
                            poly: UniPolyRat::from_coeffs(vec![
                                ExactRat::from_i64(4),
                                ExactRat::zero(),
                                ExactRat::from_i64(-5),
                                ExactRat::zero(),
                                ExactRat::one(),
                            ]),
                            op: CmpOp::Lt,
                        }),
                        Box::new(BoolNRA::Atom {
                            poly: UniPolyRat::from_coeffs(vec![
                                ExactRat::from_i64(-2),
                                ExactRat::zero(),
                                ExactRat::one(),
                            ]),
                            op: CmpOp::Gt,
                        }),
                    )
                }
                _ => {
                    // Sextic strictly positive: z^6 + 2 z^2 + c <= 0 (DefiniteFalse)
                    let c = rng.gen_range_i64(1, 8);
                    BoolNRA::Atom {
                        poly: UniPolyRat::from_coeffs(vec![
                            ExactRat::from_i64(c),
                            ExactRat::zero(),
                            ExactRat::from_i64(2),
                            ExactRat::zero(),
                            ExactRat::zero(),
                            ExactRat::zero(),
                            ExactRat::one(),
                        ]),
                        op: CmpOp::Le,
                    }
                }
            }
        };
        out.push(phi);
    }
    out
}

// ============================================================================
// 3. Suite III NRA Parity Gate (nra-parity)
// ============================================================================

#[derive(Debug, Deserialize)]
struct Suite3Manifest {
    #[serde(default)]
    temporal_policies: Vec<Suite3TemporalEntry>,
    #[serde(default)]
    batch_policies: Vec<Suite3BatchEntry>,
}

#[derive(Debug, Deserialize)]
struct Suite3TemporalEntry {
    id: String,
    policy_file: String,
    traces: Vec<Suite3TemporalTrace>,
}

#[derive(Debug, Deserialize)]
struct Suite3TemporalTrace {
    name: String,
    trace_file: String,
    expected_verdicts: Option<Vec<bool>>,
}

#[derive(Debug, Deserialize)]
struct Suite3BatchEntry {
    id: String,
    batch_file: String,
    expected_verdicts: Option<Vec<bool>>,
}

pub fn run_nra_parity(manifest_path: &Path) -> Result<(usize, usize, usize, usize, usize), String> {
    let raw = fs::read_to_string(manifest_path)
        .map_err(|e| format!("read `{}`: {e}", manifest_path.display()))?;
    let manifest: Suite3Manifest =
        serde_json::from_str(&raw).map_err(|e| format!("parse suite3 manifest: {e}"))?;

    let mut temporal_cases = 0usize;
    let mut temporal_points = 0usize;
    let mut batch_cases = 0usize;
    let mut batch_formulas = 0usize;
    let mut mismatches = 0usize;

    for pol in &manifest.temporal_policies {
        let p_path = resolve_manifest_rel(manifest_path, &pol.policy_file);
        let p_raw = fs::read_to_string(&p_path)
            .map_err(|e| format!("read `{}`: {e}", p_path.display()))?;
        let spec: CoreFormulaSpec = serde_json::from_str(&p_raw)
            .map_err(|e| format!("parse `{}`: {e}", p_path.display()))?;
        let formula = spec.to_core_formula()?;
        let nra_plan = compile_nra(&formula).map_err(|e| format!("compile_nra `{}`: {e:?}", pol.id))?;
        let id_low = pol.id.to_lowercase();
        let run_collapse = !id_low.contains("amm") && !id_low.contains("collinear");
        let collapsed = if run_collapse {
            Some(
                rqc_collapse_core_with(false, &formula, None)
                    .map_err(|e| format!("rqc_collapse `{}`: {e:?}", pol.id))?,
            )
        } else {
            None
        };

        for tr in &pol.traces {
            let t_path = resolve_manifest_rel(manifest_path, &tr.trace_file);
            let t_raw = fs::read_to_string(&t_path)
                .map_err(|e| format!("read `{}`: {e}", t_path.display()))?;
            let trace = parse_core_trace_str(&t_raw)?;
            let mut z3_mon = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_nra());

            for i in 0..trace.ts().len() {
                let v_nra = try_eval_nra_plan(&nra_plan, &trace, i, &[])
                    .map_err(|e| format!("eval_nra `{}`@{i}: {e:?}", pol.id))?;
                let v_col = if let Some(ref col) = collapsed {
                    let col_f = col
                        .try_formula()
                        .map_err(|e| format!("try_formula: {e:?}"))?;
                    eval_core_no_ex_r(col_f, &trace, i, &[])
                        .map_err(|e| format!("eval_collapsed `{}`@{i}: {e:?}", pol.id))?
                } else {
                    v_nra
                };
                let v_z3 = z3_mon.step_core_at(&formula, &trace, i, &[]).as_bool();

                temporal_points += 1;
                if v_nra != v_col || v_z3 != Some(v_nra) {
                    mismatches += 1;
                    eprintln!(
                        "NRA TEMPORAL MISMATCH {} / {} @ {i}: nra={v_nra} col={v_col} z3={v_z3:?}",
                        pol.id, tr.name
                    );
                }
                if let Some(exp) = &tr.expected_verdicts {
                    if let Some(&e) = exp.get(i) {
                        if v_nra != e {
                            mismatches += 1;
                        }
                    }
                }
            }
            temporal_cases += 1;
        }
    }

    for b_entry in &manifest.batch_policies {
        let b_path = resolve_manifest_rel(manifest_path, &b_entry.batch_file);
        let b_raw = fs::read_to_string(&b_path)
            .map_err(|e| format!("read `{}`: {e}", b_path.display()))?;
        let spec: NraFilterBatchSpec = serde_json::from_str(&b_raw)
            .map_err(|e| format!("parse batch `{}`: {e}", b_path.display()))?;
        let phis = spec.to_bool_nras()?;
        let grid_cells = spec
            .grid_cells
            .unwrap_or(DEFAULT_NRA_FILTER_GRID_CELLS as u32);
        let grid = build_nra_grid(grid_cells);

        let disp = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
        let (sim_out, _) = disp
            .eval_nra_filter_batch(&phis, grid_cells)
            .map_err(|e| format!("CpuSim eval_nra_filter_batch: {e:?}"))?;

        for (idx, phi) in phis.iter().enumerate() {
            let v_sturm = nra_decide_1(phi).map_err(|e| format!("nra_decide_1: {e:?}"))?;
            let fv = filter_bool_nra_software(phi, &grid)
                .map_err(|e| format!("filter_bool_nra_software: {e:?}"))?;
            let v_sw = resolve_nra_filter_with_fallback(phi, fv)
                .map_err(|e| format!("resolve_nra_filter: {e:?}"))?;
            let v_z3 = check_bool_nra_standalone(phi, 2000).as_bool();

            batch_formulas += 1;
            if v_sturm != v_sw || v_sturm != sim_out[idx] || v_z3 != Some(v_sturm) {
                mismatches += 1;
                eprintln!(
                    "NRA BATCH MISMATCH {} #{idx}: sturm={v_sturm} sw={v_sw} sim={} z3={v_z3:?}",
                    b_entry.id, sim_out[idx]
                );
            }
            if let Some(exp) = &b_entry.expected_verdicts {
                if let Some(&e) = exp.get(idx) {
                    if v_sturm != e {
                        mismatches += 1;
                    }
                }
            }
        }
        batch_cases += 1;
    }

    Ok((
        temporal_cases,
        temporal_points,
        batch_cases,
        batch_formulas,
        mismatches,
    ))
}

// ============================================================================
// 4. RQ5 Benchmark Runner (bench-nra)
// ============================================================================

pub struct BenchNraConfig {
    pub windows: Vec<usize>,
    pub events: usize,
    pub threads: usize,
    pub batches: Vec<usize>,
    pub fallback_rates: Vec<f64>,
    pub cuda_hw: bool,
    pub timeout_ms: u32,
}

pub fn run_bench_nra(cfg: &BenchNraConfig, out_dir: &Path) -> Result<(), String> {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(cfg.threads.max(1))
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;

    let hw_avail = if cfg.cuda_hw {
        if !cuda_hardware_available() {
            return Err(
                "--cuda-mode hw requested in bench-nra, but no CUDA hardware is available"
                    .to_string(),
            );
        }
        true
    } else {
        false
    };

    // --- Part A: Temporal NRA (rq5_nra_temporal.csv) ---
    let mut temp_rows = Vec::new();
    for workload in ["Q-ENERGY", "Q-CIRCLE", "Q-AMM", "Q-COLLINEAR"] {
        for &w in &cfg.windows {
            if workload == "Q-COLLINEAR" && w > 20 {
                continue;
            }
            let formula = match workload {
                "Q-ENERGY" => make_q_energy(w),
                "Q-CIRCLE" => make_q_circle(w),
                "Q-AMM" => make_q_amm(w),
                "Q-COLLINEAR" => make_q_collinear(w),
                _ => unreachable!(),
            };
            let n = if workload == "Q-COLLINEAR" {
                cfg.events.min(30)
            } else {
                cfg.events
            };
            let trace = gen_nra_temporal_trace(workload, 42 ^ (w as u64), n, w);

            // 1. compile_nra (serial + rayon)
            let t_c1 = Instant::now();
            let nra_plan = compile_nra(&formula).map_err(|e| format!("compile_nra: {e:?}"))?;
            let c1_us = (t_c1.elapsed().as_nanos() as f64) / 1000.0;

            let mut lats_1t = Vec::with_capacity(n);
            let mut ref_verdicts = Vec::with_capacity(n);
            let t_e1 = Instant::now();
            for i in 0..n {
                let ts0 = Instant::now();
                let v = try_eval_nra_plan(&nra_plan, &trace, i, &[])
                    .map_err(|e| format!("eval_nra: {e:?}"))?;
                lats_1t.push(ts0.elapsed().as_nanos());
                ref_verdicts.push(v);
            }
            let e1_ms = t_e1.elapsed().as_secs_f64() * 1000.0;
            let tails_1t = compute_latency_tails(&lats_1t);
            temp_rows.push(vec![
                workload.to_string(),
                "agentic-rv".to_string(),
                "nra".to_string(),
                "serial_1t".to_string(),
                "1".to_string(),
                w.to_string(),
                n.to_string(),
                format!("{c1_us:.3}"),
                format!("{e1_ms:.3}"),
                format!("{:.3}", tails_1t.p50_ns / 1000.0),
                format!("{:.3}", tails_1t.p99_ns / 1000.0),
                format!("{:.3}", tails_1t.max_ns / 1000.0),
                format!("{:.3}", (n as f64) / (e1_ms / 1000.0).max(1e-9)),
                "0.000000".to_string(),
                "0".to_string(),
            ]);

            let t_er = Instant::now();
            let ray_res: Vec<(bool, u128)> = pool.install(|| {
                (0..n)
                    .into_par_iter()
                    .map(|i| {
                        let ts0 = Instant::now();
                        let v = try_eval_nra_plan(&nra_plan, &trace, i, &[])
                            .map_err(|e| format!("eval_nra rayon {i}: {e:?}"))?;
                        Ok((v, ts0.elapsed().as_nanos()))
                    })
                    .collect::<Result<Vec<_>, String>>()
            })?;
            let er_ms = t_er.elapsed().as_secs_f64() * 1000.0;
            let lats_r: Vec<u128> = ray_res.iter().map(|x| x.1).collect();
            let mis_r = ray_res
                .iter()
                .enumerate()
                .filter(|(i, (v, _))| *v != ref_verdicts[*i])
                .count();
            let tails_r = compute_latency_tails(&lats_r);
            temp_rows.push(vec![
                workload.to_string(),
                "agentic-rv".to_string(),
                "nra".to_string(),
                "rayon".to_string(),
                cfg.threads.to_string(),
                w.to_string(),
                n.to_string(),
                format!("{c1_us:.3}"),
                format!("{er_ms:.3}"),
                format!("{:.3}", tails_r.p50_ns / 1000.0),
                format!("{:.3}", tails_r.p99_ns / 1000.0),
                format!("{:.3}", tails_r.max_ns / 1000.0),
                format!("{:.3}", (n as f64) / (er_ms / 1000.0).max(1e-9)),
                "0.000000".to_string(),
                mis_r.to_string(),
            ]);

            // 2. rqc_collapse_core_with (nra-collapse) - skip Q-AMM/Q-COLLINEAR symbolic root blowup
            if matches!(workload, "Q-ENERGY" | "Q-CIRCLE") {
                let t_c2 = Instant::now();
                let collapsed = rqc_collapse_core_with(false, &formula, None)
                    .map_err(|e| format!("rqc_collapse: {e:?}"))?;
                let c2_us = (t_c2.elapsed().as_nanos() as f64) / 1000.0;

                let col_f = collapsed
                    .try_formula()
                    .map_err(|e| format!("try_formula: {e:?}"))?;
                let mut lats_col = Vec::with_capacity(n);
                let mut mis_col = 0usize;
                let t_ec = Instant::now();
                for i in 0..n {
                    let ts0 = Instant::now();
                    let v = eval_core_no_ex_r(col_f, &trace, i, &[])
                        .map_err(|e| format!("eval_collapsed: {e:?}"))?;
                    lats_col.push(ts0.elapsed().as_nanos());
                    if v != ref_verdicts[i] {
                        mis_col += 1;
                    }
                }
                let ec_ms = t_ec.elapsed().as_secs_f64() * 1000.0;
                let tails_col = compute_latency_tails(&lats_col);
                temp_rows.push(vec![
                    workload.to_string(),
                    "agentic-rv".to_string(),
                    "nra-collapse".to_string(),
                    "serial_1t".to_string(),
                    "1".to_string(),
                    w.to_string(),
                    n.to_string(),
                    format!("{c2_us:.3}"),
                    format!("{ec_ms:.3}"),
                    format!("{:.3}", tails_col.p50_ns / 1000.0),
                    format!("{:.3}", tails_col.p99_ns / 1000.0),
                    format!("{:.3}", tails_col.max_ns / 1000.0),
                    format!("{:.3}", (n as f64) / (ec_ms / 1000.0).max(1e-9)),
                    "0.000000".to_string(),
                    mis_col.to_string(),
                ]);

                let t_ecr = Instant::now();
                let col_ray: Vec<(bool, u128)> = pool.install(|| {
                    (0..n)
                        .into_par_iter()
                        .map(|i| {
                            let ts0 = Instant::now();
                            let v = eval_core_no_ex_r(col_f, &trace, i, &[])
                                .map_err(|e| format!("eval_collapsed rayon {i}: {e:?}"))?;
                            Ok((v, ts0.elapsed().as_nanos()))
                        })
                        .collect::<Result<Vec<_>, String>>()
                })?;
                let ecr_ms = t_ecr.elapsed().as_secs_f64() * 1000.0;
                let lats_cr: Vec<u128> = col_ray.iter().map(|x| x.1).collect();
                let mis_cr = col_ray
                    .iter()
                    .enumerate()
                    .filter(|(i, (v, _))| *v != ref_verdicts[*i])
                    .count();
                let tails_cr = compute_latency_tails(&lats_cr);
                temp_rows.push(vec![
                    workload.to_string(),
                    "agentic-rv".to_string(),
                    "nra-collapse".to_string(),
                    "rayon".to_string(),
                    cfg.threads.to_string(),
                    w.to_string(),
                    n.to_string(),
                    format!("{c2_us:.3}"),
                    format!("{ecr_ms:.3}"),
                    format!("{:.3}", tails_cr.p50_ns / 1000.0),
                    format!("{:.3}", tails_cr.p99_ns / 1000.0),
                    format!("{:.3}", tails_cr.max_ns / 1000.0),
                    format!("{:.3}", (n as f64) / (ecr_ms / 1000.0).max(1e-9)),
                    "0.000000".to_string(),
                    mis_cr.to_string(),
                ]);
            }

            // 3. Z3-NRA baseline (capped to 5s wall budget per cell)
            let mut z3_cfg = Z3BaselineConfig::qe_nra();
            z3_cfg.timeout_ms = cfg.timeout_ms;
            let mut z3_mon = IncrementalZ3Monitor::new(z3_cfg);
            let mut lats_z3 = Vec::new();
            let mut z3_timeouts = 0usize;
            let mut z3_mis = 0usize;
            let z3_start = Instant::now();
            for i in 0..n {
                let ts0 = Instant::now();
                let v = z3_mon.step_core_at(&formula, &trace, i, &[]);
                lats_z3.push(ts0.elapsed().as_nanos());
                match v.as_bool() {
                    Some(b) => {
                        if b != ref_verdicts[i] {
                            z3_mis += 1;
                        }
                    }
                    None => z3_timeouts += 1,
                }
                if z3_start.elapsed().as_secs() >= 5 && i >= 4 {
                    break;
                }
            }
            let z3_n = lats_z3.len();
            let z3_ms = z3_start.elapsed().as_secs_f64() * 1000.0;
            let tails_z3 = compute_latency_tails(&lats_z3);
            let to_rate = (z3_timeouts as f64) / (z3_n.max(1) as f64);
            temp_rows.push(vec![
                workload.to_string(),
                "Z3-NRA".to_string(),
                "smt_nra".to_string(),
                "serial_1t".to_string(),
                "1".to_string(),
                w.to_string(),
                z3_n.to_string(),
                "0.000".to_string(),
                format!("{z3_ms:.3}"),
                format!("{:.3}", tails_z3.p50_ns / 1000.0),
                format!("{:.3}", tails_z3.p99_ns / 1000.0),
                format!("{:.3}", tails_z3.max_ns / 1000.0),
                format!("{:.3}", (z3_n as f64) / (z3_ms / 1000.0).max(1e-9)),
                format!("{to_rate:.6}"),
                z3_mis.to_string(),
            ]);
        }
    }

    write_csv(
        &out_dir.join("rq5_nra_temporal.csv"),
        &[
            "workload",
            "engine",
            "rqc_mode",
            "parallel_mode",
            "threads",
            "window_size",
            "events",
            "compile_us",
            "eval_total_ms",
            "per_event_p50_us",
            "per_event_p99_us",
            "per_event_max_us",
            "throughput_ev_s",
            "timeout_rate",
            "parity_mismatch",
        ],
        &temp_rows,
    )?;

    // --- Part B: Route-3 Batch 1D Non-Convex NRA Filter (rq5_nra_batch_filter.csv) ---
    let mut batch_rows = Vec::new();
    let grid_cells = DEFAULT_NRA_FILTER_GRID_CELLS as u32;
    let grid = build_nra_grid(grid_cells);
    let hw_name = if hw_avail {
        cuda_device_name().unwrap_or_else(|| "CudaHardware".to_string())
    } else {
        "none (CpuSimBackend)".to_string()
    };

    for &fb_rate in &cfg.fallback_rates {
        for &bsize in &cfg.batches {
            let phis = gen_q_barrier_batch(2026 ^ (bsize as u64), bsize, fb_rate);

            // 1. sturm_serial_1t (ground truth)
            let t_s1 = Instant::now();
            let ref_out: Vec<bool> = phis
                .iter()
                .map(|p| nra_decide_1(p).map_err(|e| format!("nra_decide_1: {e:?}")))
                .collect::<Result<Vec<_>, String>>()?;
            let s1_ms = t_s1.elapsed().as_secs_f64() * 1000.0;
            batch_rows.push(vec![
                "Q-BARRIER-BATCH".to_string(),
                "sturm_serial_1t".to_string(),
                bsize.to_string(),
                format!("{fb_rate:.2}"),
                grid_cells.to_string(),
                "1".to_string(),
                "0".to_string(),
                "0".to_string(),
                bsize.to_string(),
                "1.0000".to_string(),
                format!("{s1_ms:.3}"),
                "0.000".to_string(),
                "0.000".to_string(),
                "0.000".to_string(),
                "0.000".to_string(),
                format!("{s1_ms:.3}"),
                format!("{:.3}", (bsize as f64) / (s1_ms / 1000.0).max(1e-9)),
                "cpu".to_string(),
                "0".to_string(),
            ]);

            // 2. filter_software_1t
            let t_sw = Instant::now();
            let mut dt_sw = 0usize;
            let mut df_sw = 0usize;
            let mut unk_sw = 0usize;
            let mut mis_sw = 0usize;
            let mut sw_fb_ns = 0u128;
            for (idx, p) in phis.iter().enumerate() {
                let fv = filter_bool_nra_software(p, &grid)
                    .map_err(|e| format!("filter_sw: {e:?}"))?;
                match fv {
                    crv_core::NraFilterVerdict::DefiniteTrue => dt_sw += 1,
                    crv_core::NraFilterVerdict::DefiniteFalse => df_sw += 1,
                    crv_core::NraFilterVerdict::Unknown => unk_sw += 1,
                }
                let t_fb = Instant::now();
                let b = resolve_nra_filter_with_fallback(p, fv)
                    .map_err(|e| format!("resolve_sw: {e:?}"))?;
                if matches!(fv, crv_core::NraFilterVerdict::Unknown) {
                    sw_fb_ns += t_fb.elapsed().as_nanos();
                }
                if b != ref_out[idx] {
                    mis_sw += 1;
                }
            }
            let sw_ms = t_sw.elapsed().as_secs_f64() * 1000.0;
            let sw_fb_ms = (sw_fb_ns as f64) / 1e6;
            batch_rows.push(vec![
                "Q-BARRIER-BATCH".to_string(),
                "filter_software_1t".to_string(),
                bsize.to_string(),
                format!("{fb_rate:.2}"),
                grid_cells.to_string(),
                "1".to_string(),
                dt_sw.to_string(),
                df_sw.to_string(),
                unk_sw.to_string(),
                format!("{:.4}", (unk_sw as f64) / (bsize as f64)),
                format!("{sw_ms:.3}"),
                "0.000".to_string(),
                "0.000".to_string(),
                "0.000".to_string(),
                "0.000".to_string(),
                format!("{sw_fb_ms:.3}"),
                format!("{:.3}", (bsize as f64) / (sw_ms / 1000.0).max(1e-9)),
                "cpu".to_string(),
                mis_sw.to_string(),
            ]);

            // 3. sturm_rayon
            let t_sr = Instant::now();
            let sr_out: Vec<bool> = pool.install(|| {
                phis.par_iter()
                    .map(|p| nra_decide_1(p).map_err(|e| format!("nra_decide_1 rayon: {e:?}")))
                    .collect::<Result<Vec<_>, String>>()
            })?;
            let sr_ms = t_sr.elapsed().as_secs_f64() * 1000.0;
            let mis_sr = sr_out
                .iter()
                .enumerate()
                .filter(|(i, v)| **v != ref_out[*i])
                .count();
            batch_rows.push(vec![
                "Q-BARRIER-BATCH".to_string(),
                "sturm_rayon".to_string(),
                bsize.to_string(),
                format!("{fb_rate:.2}"),
                grid_cells.to_string(),
                cfg.threads.to_string(),
                "0".to_string(),
                "0".to_string(),
                bsize.to_string(),
                "1.0000".to_string(),
                format!("{sr_ms:.3}"),
                "0.000".to_string(),
                "0.000".to_string(),
                "0.000".to_string(),
                "0.000".to_string(),
                format!("{sr_ms:.3}"),
                format!("{:.3}", (bsize as f64) / (sr_ms / 1000.0).max(1e-9)),
                "cpu-rayon".to_string(),
                mis_sr.to_string(),
            ]);

            // 4. filter_cpu_sim (always) + filter_cuda_hw (when cuda_hw)
            let disp_sim = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
            let (sim_out, sim_prof) = disp_sim
                .eval_nra_filter_batch_profiled(&phis, grid_cells)
                .map_err(|e| format!("sim profiled: {e:?}"))?;
            let mis_sim = sim_out
                .iter()
                .enumerate()
                .filter(|(i, v)| **v != ref_out[*i])
                .count();
            let st = &sim_prof.stats;
            let sim_tot_ms = (sim_prof.total_ns as f64) / 1e6;
            batch_rows.push(vec![
                "Q-BARRIER-BATCH".to_string(),
                "filter_cpu_sim".to_string(),
                bsize.to_string(),
                format!("{fb_rate:.2}"),
                grid_cells.to_string(),
                cfg.threads.to_string(),
                st.definite_true_count.to_string(),
                st.definite_false_count.to_string(),
                st.unknown_fallback_count.to_string(),
                format!("{:.4}", (st.unknown_fallback_count as f64) / (bsize as f64)),
                format!("{sim_tot_ms:.3}"),
                format!("{:.3}", (sim_prof.marshal_ns as f64) / 1e6),
                "0.000".to_string(),
                format!("{:.3}", (sim_prof.ffi_ns as f64) / 1e6),
                "0.000".to_string(),
                format!("{:.3}", (sim_prof.fallback_ns as f64) / 1e6),
                format!("{:.3}", (bsize as f64) / (sim_tot_ms / 1000.0).max(1e-9)),
                "none (CpuSimBackend)".to_string(),
                mis_sim.to_string(),
            ]);

            if hw_avail {
                let disp_hw = AdaptiveDispatcher::new(
                    CudaHardwareBackend::new(GpuBoundsMode::BinarySearch),
                    1,
                );
                let (hw_out, hw_prof) = disp_hw
                    .eval_nra_filter_batch_profiled(&phis, grid_cells)
                    .map_err(|e| format!("cuda hw profiled: {e:?}"))?;
                let mis_hw = hw_out
                    .iter()
                    .enumerate()
                    .filter(|(i, v)| **v != ref_out[*i])
                    .count();
                let hst = &hw_prof.stats;
                let (h2d, kern, d2h) = match hst.phase_timings {
                    Some(pt) => (pt.h2d_ms, pt.kernel_ms, pt.d2h_ms),
                    None => (0.0, (hw_prof.ffi_ns as f64) / 1e6, 0.0),
                };
                let hw_tot_ms = (hw_prof.total_ns as f64) / 1e6;
                batch_rows.push(vec![
                    "Q-BARRIER-BATCH".to_string(),
                    "filter_cuda_hw".to_string(),
                    bsize.to_string(),
                    format!("{fb_rate:.2}"),
                    grid_cells.to_string(),
                    cfg.threads.to_string(),
                    hst.definite_true_count.to_string(),
                    hst.definite_false_count.to_string(),
                    hst.unknown_fallback_count.to_string(),
                    format!("{:.4}", (hst.unknown_fallback_count as f64) / (bsize as f64)),
                    format!("{hw_tot_ms:.3}"),
                    format!("{:.3}", (hw_prof.marshal_ns as f64) / 1e6),
                    format!("{h2d:.3}"),
                    format!("{kern:.3}"),
                    format!("{d2h:.3}"),
                    format!("{:.3}", (hw_prof.fallback_ns as f64) / 1e6),
                    format!("{:.3}", (bsize as f64) / (hw_tot_ms / 1000.0).max(1e-9)),
                    hw_name.clone(),
                    mis_hw.to_string(),
                ]);
            }

            // 5. z3_qf_nra (capped to 4s wall budget per cell)
            let z3_b_start = Instant::now();
            let mut z3_cnt = 0usize;
            let mut z3_mis = 0usize;
            for (idx, p) in phis.iter().enumerate() {
                let v = check_bool_nra_standalone(p, cfg.timeout_ms);
                if let Some(b) = v.as_bool() {
                    if b != ref_out[idx] {
                        z3_mis += 1;
                    }
                }
                z3_cnt += 1;
                if z3_b_start.elapsed().as_secs() >= 4 && z3_cnt >= 32 {
                    break;
                }
            }
            let z3_b_ms = z3_b_start.elapsed().as_secs_f64() * 1000.0;
            batch_rows.push(vec![
                "Q-BARRIER-BATCH".to_string(),
                "z3_qf_nra".to_string(),
                bsize.to_string(),
                format!("{fb_rate:.2}"),
                "0".to_string(),
                "1".to_string(),
                "0".to_string(),
                "0".to_string(),
                z3_cnt.to_string(),
                "1.0000".to_string(),
                format!("{z3_b_ms:.3}"),
                "0.000".to_string(),
                "0.000".to_string(),
                "0.000".to_string(),
                "0.000".to_string(),
                format!("{z3_b_ms:.3}"),
                format!("{:.3}", (z3_cnt as f64) / (z3_b_ms / 1000.0).max(1e-9)),
                "z3".to_string(),
                z3_mis.to_string(),
            ]);
        }
    }

    write_csv(
        &out_dir.join("rq5_nra_batch_filter.csv"),
        &[
            "workload",
            "backend",
            "batch_size",
            "fallback_rate_target",
            "grid_cells",
            "threads",
            "definite_true",
            "definite_false",
            "unknown_fallback",
            "actual_fallback_rate",
            "total_ms",
            "marshal_ms",
            "h2d_ms",
            "kernel_ms",
            "d2h_ms",
            "fallback_ms",
            "throughput_qps",
            "gpu_device",
            "parity_mismatch",
        ],
        &batch_rows,
    )?;

    Ok(())
}

// ============================================================================
// 5. RQ6 Two-QE-Algorithm Comparison across All Parallel Versions (bench-qe-compare)
// ============================================================================

pub struct BenchQeCompareConfig {
    pub threads: usize,
    pub tenants: usize,
    pub events_per_tenant: usize,
    pub windows: Vec<usize>,
    pub cuda_hw: bool,
}

pub fn run_bench_qe_compare(cfg: &BenchQeCompareConfig, out_dir: &Path) -> Result<(), String> {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(cfg.threads.max(1))
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;

    let hw_avail = if cfg.cuda_hw {
        if !cuda_hardware_available() {
            return Err(
                "--cuda-mode hw requested in bench-qe-compare, but no CUDA hardware is available"
                    .to_string(),
            );
        }
        true
    } else {
        false
    };
    let gpu_name = if hw_avail {
        cuda_device_name().unwrap_or_else(|| "CudaHardware".to_string())
    } else {
        "none (CpuSimBackend)".to_string()
    };

    let mut rows: Vec<Vec<String>> = Vec::new();
    let mut push_row = |theory: &str,
                        workload: &str,
                        paradigm: &str,
                        exec_mode: &str,
                        threads: usize,
                        w: usize,
                        tenants: usize,
                        total_ev: usize,
                        compile_us: f64,
                        eval_ms: f64,
                        base_1t_ms: f64,
                        gpu_dev: &str,
                        mis: usize| {
        let per_ev_us = (eval_ms * 1000.0) / (total_ev.max(1) as f64);
        let tput = (total_ev as f64) / (eval_ms / 1000.0).max(1e-9);
        let speedup = if eval_ms > 0.0 && base_1t_ms > 0.0 {
            base_1t_ms / eval_ms
        } else {
            1.0
        };
        rows.push(vec![
            theory.to_string(),
            workload.to_string(),
            paradigm.to_string(),
            exec_mode.to_string(),
            threads.to_string(),
            w.to_string(),
            tenants.to_string(),
            total_ev.to_string(),
            format!("{compile_us:.3}"),
            format!("{eval_ms:.3}"),
            format!("{per_ev_us:.3}"),
            format!("{tput:.3}"),
            format!("{speedup:.3}"),
            gpu_dev.to_string(),
            mis.to_string(),
        ]);
    };

    // --- 1. LRA: Window (compile_lra) vs Philly (compile_lra_philly_rqc) vs Online (compile_online_lra / HellyDeque) vs GPU Batch ---
    for &w in &cfg.windows {
        let n = cfg.events_per_tenant;
        let tenants = cfg.tenants;
        let total_ev = tenants * n;

        // Build Q-CROSS CoreFormula + trace (supports Window, Philly, and Online!)
        let (iv, lhs, rhs, cross_trace) = gen_q_cross_since(303, n, w);
        let cross_f = CoreFormula::ExR(Box::new(CoreFormula::Since(
            iv.clone(),
            Box::new(lhs),
            Box::new(rhs),
        )));
        let past_h = ExactRat::from_i64(w.saturating_sub(1) as i64);

        let tc_win = Instant::now();
        let win_plan = compile_lra(&cross_f).map_err(|e| format!("compile_lra: {e:?}"))?;
        let win_c_us = (tc_win.elapsed().as_nanos() as f64) / 1000.0;

        let tc_phi = Instant::now();
        let phi_plan =
            compile_lra_philly_rqc(false, &cross_f).map_err(|e| format!("compile_philly: {e:?}"))?;
        let phi_c_us = (tc_phi.elapsed().as_nanos() as f64) / 1000.0;

        // Serial 1T Window
        let t_w1 = Instant::now();
        let mut ref_cross = Vec::with_capacity(n);
        for _ in 0..tenants {
            ref_cross.clear();
            for i in 0..n {
                let (sliced, anchor) = cross_trace.slice_trace(i, &past_h, &ExactRat::zero());
                ref_cross.push(eval_plan(&win_plan, &sliced, anchor, &[]));
            }
        }
        let w1_ms = t_w1.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LRA",
            "Q-CROSS",
            "window",
            "serial_1t",
            1,
            w,
            tenants,
            total_ev,
            win_c_us,
            w1_ms,
            w1_ms,
            "cpu",
            0,
        );

        // Rayon MT Window
        let t_wr = Instant::now();
        let wr_mis: usize = pool.install(|| {
            (0..tenants)
                .into_par_iter()
                .map(|_| {
                    let mut m = 0usize;
                    for i in 0..n {
                        let (sliced, anchor) = cross_trace.slice_trace(i, &past_h, &ExactRat::zero());
                        if eval_plan(&win_plan, &sliced, anchor, &[]) != ref_cross[i] {
                            m += 1;
                        }
                    }
                    m
                })
                .sum()
        });
        let wr_ms = t_wr.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LRA",
            "Q-CROSS",
            "window",
            "rayon_mt",
            cfg.threads,
            w,
            tenants,
            total_ev,
            win_c_us,
            wr_ms,
            w1_ms,
            "cpu",
            wr_mis,
        );

        // Serial 1T Philly (15s per-cell wall-clock cap)
        let t_p1 = Instant::now();
        let mut p1_mis = 0usize;
        let mut p1_ev = 0usize;
        for _ in 0..tenants {
            for i in 0..n {
                let (sliced, anchor) = cross_trace.slice_trace(i, &past_h, &ExactRat::zero());
                let v = try_eval_lra_philly_plan(&phi_plan, &sliced, anchor, &[])
                    .map_err(|e| format!("eval_philly: {e:?}"))?;
                if v != ref_cross[i] {
                    p1_mis += 1;
                }
                p1_ev += 1;
                if t_p1.elapsed().as_secs() >= 15 && p1_ev >= n {
                    break;
                }
            }
            if t_p1.elapsed().as_secs() >= 15 && p1_ev >= n {
                break;
            }
        }
        let p1_ms = t_p1.elapsed().as_secs_f64() * 1000.0;
        let p1_base_ms = p1_ms * (total_ev as f64) / (p1_ev.max(1) as f64);
        push_row(
            "LRA",
            "Q-CROSS",
            "philly",
            "serial_1t",
            1,
            w,
            tenants,
            p1_ev,
            phi_c_us,
            p1_ms,
            p1_ms,
            "cpu",
            p1_mis,
        );

        // Rayon MT Philly
        let t_pr = Instant::now();
        let pr_mis: usize = pool.install(|| {
            (0..tenants)
                .into_par_iter()
                .map(|_| {
                    let mut m = 0usize;
                    for i in 0..n {
                        let (sliced, anchor) = cross_trace.slice_trace(i, &past_h, &ExactRat::zero());
                        let v = try_eval_lra_philly_plan(&phi_plan, &sliced, anchor, &[])
                            .map_err(|e| format!("philly_lra rayon {i}: {e:?}"))?;
                        if v != ref_cross[i] {
                            m += 1;
                        }
                    }
                    Ok::<usize, String>(m)
                })
                .try_reduce(|| 0usize, |a, b| Ok(a + b))
        })?;
        let pr_ms = t_pr.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LRA",
            "Q-CROSS",
            "philly",
            "rayon_mt",
            cfg.threads,
            w,
            tenants,
            total_ev,
            phi_c_us,
            pr_ms,
            p1_base_ms,
            "cpu",
            pr_mis,
        );

        // Online Incremental LRA (compile_online_lra -> TwoSidedSharedSince)
        let tc_on = Instant::now();
        let _ = compile_online_lra(&cross_f).map_err(|e| format!("compile_online_lra: {e:?}"))?;
        let on_c_us = (tc_on.elapsed().as_nanos() as f64) / 1000.0;
        let mut mons_o1 = (0..tenants)
            .map(|_| compile_online_lra(&cross_f).map_err(|e| format!("compile_online_lra: {e:?}")))
            .collect::<Result<Vec<_>, String>>()?;
        let t_o1 = Instant::now();
        let mut o1_mis = 0usize;
        for mon in &mut mons_o1 {
            for i in 0..n {
                let v = mon
                    .step(
                        cross_trace.ts()[i].clone(),
                        cross_trace.snapshots()[i].clone(),
                    )
                    .map_err(|e| format!("online_lra step: {e:?}"))?;
                if v != ref_cross[i] {
                    o1_mis += 1;
                }
            }
        }
        let o1_ms = t_o1.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LRA",
            "Q-CROSS",
            "online_incremental",
            "serial_1t",
            1,
            w,
            tenants,
            total_ev,
            on_c_us,
            o1_ms,
            o1_ms,
            "cpu",
            o1_mis,
        );

        let mons_or = (0..tenants)
            .map(|_| compile_online_lra(&cross_f).map_err(|e| format!("compile_online_lra: {e:?}")))
            .collect::<Result<Vec<_>, String>>()?;
        let t_or = Instant::now();
        let or_mis: usize = pool.install(|| {
            mons_or
                .into_par_iter()
                .map(|mut mon| {
                    let mut m = 0usize;
                    for i in 0..n {
                        let v = mon
                            .step(
                                cross_trace.ts()[i].clone(),
                                cross_trace.snapshots()[i].clone(),
                            )
                            .map_err(|e| format!("online_lra rayon step {i}: {e:?}"))?;
                        if v != ref_cross[i] {
                            m += 1;
                        }
                    }
                    Ok::<usize, String>(m)
                })
                .try_reduce(|| 0usize, |a, b| Ok(a + b))
        })?;
        let or_ms = t_or.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LRA",
            "Q-CROSS",
            "online_incremental",
            "rayon_mt",
            cfg.threads,
            w,
            tenants,
            total_ev,
            on_c_us,
            or_ms,
            o1_ms,
            "cpu",
            or_mis,
        );

        // LRA Helly GPU Batch vs HellyDeque on Q-FX & Q-CALIB
        for (wl, stream) in [
            ("Q-FX", gen_q_fx_helly(101, n, w)),
            ("Q-CALIB", gen_q_calib_helly(202, n, w)),
        ] {
            let mut seg_offsets = Vec::with_capacity(tenants + 1);
            seg_offsets.push(0usize);
            for t in 1..=tenants {
                seg_offsets.push(t * n);
            }
            let mut all_ev: Vec<HellyEventInput> = Vec::with_capacity(total_ev);
            let mut all_qs = Vec::with_capacity(total_ev);
            for s in 0..tenants {
                let start = s * n;
                for local_i in 0..n {
                    all_ev.push(stream[local_i].1.clone());
                    all_qs.push(crv_cuda::HellyWindowQuery {
                        seg_id: s,
                        lo_idx: start + (local_i + 1).saturating_sub(w),
                        stop_idx: start + local_i + 1,
                        query_guard_ok: true,
                    });
                }
            }
            let t_h1 = Instant::now();
            let mut h_ref = Vec::with_capacity(n);
            for _ in 0..tenants {
                h_ref.clear();
                let mut dq = HellyDeque::new(past_h.clone());
                for (ts, ev) in &stream {
                    h_ref.push(dq.step(&HellyContribution {
                        ts: ts.clone(),
                        guard_ok: ev.guard_ok,
                        opt_lower: ev.lowers.first().cloned(),
                        opt_upper: ev.uppers.first().cloned(),
                        opt_excl: ev.excluded.first().cloned(),
                    }));
                }
            }
            let h1_ms = t_h1.elapsed().as_secs_f64() * 1000.0;
            push_row(
                "LRA",
                wl,
                "online_incremental",
                "serial_1t",
                1,
                w,
                tenants,
                total_ev,
                0.0,
                h1_ms,
                h1_ms,
                "cpu",
                0,
            );

            let t_hr = Instant::now();
            let hr_mis: usize = pool.install(|| {
                (0..tenants)
                    .into_par_iter()
                    .map(|_| {
                        let mut dq = HellyDeque::new(past_h.clone());
                        let mut m = 0usize;
                        for (i, (ts, ev)) in stream.iter().enumerate() {
                            let v = dq.step(&HellyContribution {
                                ts: ts.clone(),
                                guard_ok: ev.guard_ok,
                                opt_lower: ev.lowers.first().cloned(),
                                opt_upper: ev.uppers.first().cloned(),
                                opt_excl: ev.excluded.first().cloned(),
                            });
                            if v != h_ref[i] {
                                m += 1;
                            }
                        }
                        m
                    })
                    .sum()
            });
            let hr_ms = t_hr.elapsed().as_secs_f64() * 1000.0;
            push_row(
                "LRA",
                wl,
                "online_incremental",
                "rayon_mt",
                cfg.threads,
                w,
                tenants,
                total_ev,
                0.0,
                hr_ms,
                h1_ms,
                "cpu",
                hr_mis,
            );

            let t_hg = Instant::now();
            let batch = marshal_helly_batch(&seg_offsets, &all_ev, &all_qs)
                .map_err(|e| format!("marshal_helly: {e:?}"))?;
            let g_out = if hw_avail {
                let hw = CudaHardwareBackend::new(GpuBoundsMode::BinarySearch);
                crv_cuda::GpuTemporalBackend::launch_helly_queries(&hw, &batch)
                    .map_err(|e| format!("hw helly: {e:?}"))?
            } else {
                let sim = CpuSimBackend::new(256, GpuBoundsMode::BinarySearch);
                crv_cuda::GpuTemporalBackend::launch_helly_queries(&sim, &batch)
                    .map_err(|e| format!("sim helly: {e:?}"))?
            };
            let hg_ms = t_hg.elapsed().as_secs_f64() * 1000.0;
            let hg_mis = g_out
                .iter()
                .enumerate()
                .filter(|(idx, (sat, _))| *sat != h_ref[idx % n])
                .count();
            push_row(
                "LRA",
                wl,
                "window_helly_gpu",
                "gpu_batch",
                1,
                w,
                tenants,
                total_ev,
                0.0,
                hg_ms,
                h1_ms,
                &gpu_name,
                hg_mis,
            );

            // Window (compile_lra) and Philly (compile_lra_philly_rqc) on Q-FX & Q-CALIB
            let (h_core_f, h_core_tr) = helly_stream_to_core_formula_and_trace(&stream, w)?;
            let tc_hw = Instant::now();
            let hw_plan = compile_lra(&h_core_f).map_err(|e| format!("compile_lra {wl}: {e:?}"))?;
            let hw_c_us = (tc_hw.elapsed().as_nanos() as f64) / 1000.0;

            let tc_hp = Instant::now();
            let hp_plan = compile_lra_philly_rqc(false, &h_core_f)
                .map_err(|e| format!("compile_philly {wl}: {e:?}"))?;
            let hp_c_us = (tc_hp.elapsed().as_nanos() as f64) / 1000.0;

            let t_hw1 = Instant::now();
            let mut hw1_mis = 0usize;
            for _ in 0..tenants {
                for i in 0..n {
                    let (sliced, anchor) = h_core_tr.slice_trace(i, &past_h, &ExactRat::zero());
                    if eval_plan(&hw_plan, &sliced, anchor, &[]) != h_ref[i] {
                        hw1_mis += 1;
                    }
                }
            }
            let hw1_ms = t_hw1.elapsed().as_secs_f64() * 1000.0;
            push_row(
                "LRA",
                wl,
                "window",
                "serial_1t",
                1,
                w,
                tenants,
                total_ev,
                hw_c_us,
                hw1_ms,
                hw1_ms,
                "cpu",
                hw1_mis,
            );

            let t_hwr = Instant::now();
            let hwr_mis: usize = pool.install(|| {
                (0..tenants)
                    .into_par_iter()
                    .map(|_| {
                        let mut m = 0usize;
                        for i in 0..n {
                            let (sliced, anchor) =
                                h_core_tr.slice_trace(i, &past_h, &ExactRat::zero());
                            if eval_plan(&hw_plan, &sliced, anchor, &[]) != h_ref[i] {
                                m += 1;
                            }
                        }
                        m
                    })
                    .sum()
            });
            let hwr_ms = t_hwr.elapsed().as_secs_f64() * 1000.0;
            push_row(
                "LRA",
                wl,
                "window",
                "rayon_mt",
                cfg.threads,
                w,
                tenants,
                total_ev,
                hw_c_us,
                hwr_ms,
                hw1_ms,
                "cpu",
                hwr_mis,
            );

            let t_hp1 = Instant::now();
            let mut hp1_mis = 0usize;
            let mut hp1_ev = 0usize;
            for _ in 0..tenants {
                for i in 0..n {
                    let (sliced, anchor) = h_core_tr.slice_trace(i, &past_h, &ExactRat::zero());
                    let v = try_eval_lra_philly_plan(&hp_plan, &sliced, anchor, &[])
                        .map_err(|e| format!("philly {wl} {i}: {e:?}"))?;
                    if v != h_ref[i] {
                        hp1_mis += 1;
                    }
                    hp1_ev += 1;
                    if t_hp1.elapsed().as_secs() >= 15 && hp1_ev >= n {
                        break;
                    }
                }
                if t_hp1.elapsed().as_secs() >= 15 && hp1_ev >= n {
                    break;
                }
            }
            let hp1_ms = t_hp1.elapsed().as_secs_f64() * 1000.0;
            let hp1_base_ms = hp1_ms * (total_ev as f64) / (hp1_ev.max(1) as f64);
            push_row(
                "LRA",
                wl,
                "philly",
                "serial_1t",
                1,
                w,
                tenants,
                hp1_ev,
                hp_c_us,
                hp1_ms,
                hp1_ms,
                "cpu",
                hp1_mis,
            );

            let t_hpr = Instant::now();
            let hpr_mis: usize = pool.install(|| {
                (0..tenants)
                    .into_par_iter()
                    .map(|_| {
                        let mut m = 0usize;
                        for i in 0..n {
                            let (sliced, anchor) =
                                h_core_tr.slice_trace(i, &past_h, &ExactRat::zero());
                            let v = try_eval_lra_philly_plan(&hp_plan, &sliced, anchor, &[])
                                .map_err(|e| format!("philly {wl} rayon {i}: {e:?}"))?;
                            if v != h_ref[i] {
                                m += 1;
                            }
                        }
                        Ok::<usize, String>(m)
                    })
                    .try_reduce(|| 0usize, |a, b| Ok(a + b))
            })?;
            let hpr_ms = t_hpr.elapsed().as_secs_f64() * 1000.0;
            push_row(
                "LRA",
                wl,
                "philly",
                "rayon_mt",
                cfg.threads,
                w,
                tenants,
                total_ev,
                hp_c_us,
                hpr_ms,
                hp1_base_ms,
                "cpu",
                hpr_mis,
            );
        }

        // --- 2. LIA: Window (compile_lia) vs Philly (compile_lia_philly_rqc) vs Online (compile_online_lia) ---
        let (lia_f, lia_trace) = gen_q_split_lia(404, n, w);
        let tc_lw = Instant::now();
        let lia_win = compile_lia(&lia_f).map_err(|e| format!("compile_lia: {e:?}"))?;
        let lw_c_us = (tc_lw.elapsed().as_nanos() as f64) / 1000.0;

        let tc_lp = Instant::now();
        let lia_phi = compile_lia_philly_rqc(false, &lia_f)
            .map_err(|e| format!("compile_lia_philly: {e:?}"))?;
        let lp_c_us = (tc_lp.elapsed().as_nanos() as f64) / 1000.0;

        let tc_lo = Instant::now();
        let _ = compile_online_lia(&lia_f).map_err(|e| format!("compile_online_lia: {e:?}"))?;
        let lo_c_us = (tc_lo.elapsed().as_nanos() as f64) / 1000.0;

        let t_lw1 = Instant::now();
        let mut ref_lia = Vec::with_capacity(n);
        for _ in 0..tenants {
            ref_lia.clear();
            for i in 0..n {
                let (sliced, anchor) = lia_trace.slice_trace(i, &past_h, &ExactRat::zero());
                ref_lia.push(eval_lia_plan(&lia_win, &sliced, anchor, &[]));
            }
        }
        let lw1_ms = t_lw1.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LIA",
            "Q-SPLIT",
            "window",
            "serial_1t",
            1,
            w,
            tenants,
            total_ev,
            lw_c_us,
            lw1_ms,
            lw1_ms,
            "cpu",
            0,
        );

        let t_lwr = Instant::now();
        let lwr_mis: usize = pool.install(|| {
            (0..tenants)
                .into_par_iter()
                .map(|_| {
                    let mut m = 0usize;
                    for i in 0..n {
                        let (sliced, anchor) = lia_trace.slice_trace(i, &past_h, &ExactRat::zero());
                        if eval_lia_plan(&lia_win, &sliced, anchor, &[]) != ref_lia[i] {
                            m += 1;
                        }
                    }
                    m
                })
                .sum()
        });
        let lwr_ms = t_lwr.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LIA",
            "Q-SPLIT",
            "window",
            "rayon_mt",
            cfg.threads,
            w,
            tenants,
            total_ev,
            lw_c_us,
            lwr_ms,
            lw1_ms,
            "cpu",
            lwr_mis,
        );

        let t_lp1 = Instant::now();
        let mut lp1_mis = 0usize;
        let mut lp1_ev = 0usize;
        for _ in 0..tenants {
            for i in 0..n {
                let (sliced, anchor) = lia_trace.slice_trace(i, &past_h, &ExactRat::zero());
                let v = try_eval_lia_philly_plan(&lia_phi, &sliced, anchor, &[])
                    .map_err(|e| format!("eval_lia_philly: {e:?}"))?;
                if v != ref_lia[i] {
                    lp1_mis += 1;
                }
                lp1_ev += 1;
                if t_lp1.elapsed().as_secs() >= 15 && lp1_ev >= n {
                    break;
                }
            }
            if t_lp1.elapsed().as_secs() >= 15 && lp1_ev >= n {
                break;
            }
        }
        let lp1_ms = t_lp1.elapsed().as_secs_f64() * 1000.0;
        let lp1_base_ms = lp1_ms * (total_ev as f64) / (lp1_ev.max(1) as f64);
        push_row(
            "LIA",
            "Q-SPLIT",
            "philly",
            "serial_1t",
            1,
            w,
            tenants,
            lp1_ev,
            lp_c_us,
            lp1_ms,
            lp1_ms,
            "cpu",
            lp1_mis,
        );

        let t_lpr = Instant::now();
        let lpr_mis: usize = pool.install(|| {
            (0..tenants)
                .into_par_iter()
                .map(|_| {
                    let mut m = 0usize;
                    for i in 0..n {
                        let (sliced, anchor) = lia_trace.slice_trace(i, &past_h, &ExactRat::zero());
                        let v = try_eval_lia_philly_plan(&lia_phi, &sliced, anchor, &[])
                            .map_err(|e| format!("philly_lia rayon {i}: {e:?}"))?;
                        if v != ref_lia[i] {
                            m += 1;
                        }
                    }
                    Ok::<usize, String>(m)
                })
                .try_reduce(|| 0usize, |a, b| Ok(a + b))
        })?;
        let lpr_ms = t_lpr.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LIA",
            "Q-SPLIT",
            "philly",
            "rayon_mt",
            cfg.threads,
            w,
            tenants,
            total_ev,
            lp_c_us,
            lpr_ms,
            lp1_base_ms,
            "cpu",
            lpr_mis,
        );

        let mons_lo1 = (0..tenants)
            .map(|_| compile_online_lia(&lia_f).map_err(|e| format!("compile_online_lia: {e:?}")))
            .collect::<Result<Vec<_>, String>>()?;
        let t_lo1 = Instant::now();
        let mut lo1_mis = 0usize;
        for mut mon in mons_lo1 {
            for i in 0..n {
                let v = mon
                    .step(lia_trace.ts()[i].clone(), lia_trace.snapshots()[i].clone())
                    .map_err(|e| format!("online_lia: {e:?}"))?;
                if v != ref_lia[i] {
                    lo1_mis += 1;
                }
            }
        }
        let lo1_ms = t_lo1.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LIA",
            "Q-SPLIT",
            "online_incremental",
            "serial_1t",
            1,
            w,
            tenants,
            total_ev,
            lo_c_us,
            lo1_ms,
            lo1_ms,
            "cpu",
            lo1_mis,
        );

        let mons_lor = (0..tenants)
            .map(|_| compile_online_lia(&lia_f).map_err(|e| format!("compile_online_lia: {e:?}")))
            .collect::<Result<Vec<_>, String>>()?;
        let t_lor = Instant::now();
        let lor_mis: usize = pool.install(|| {
            mons_lor
                .into_par_iter()
                .map(|mut mon| {
                    let mut m = 0usize;
                    for i in 0..n {
                        let v = mon
                            .step(lia_trace.ts()[i].clone(), lia_trace.snapshots()[i].clone())
                            .map_err(|e| format!("online_lia rayon {i}: {e:?}"))?;
                        if v != ref_lia[i] {
                            m += 1;
                        }
                    }
                    Ok::<usize, String>(m)
                })
                .try_reduce(|| 0usize, |a, b| Ok(a + b))
        })?;
        let lor_ms = t_lor.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "LIA",
            "Q-SPLIT",
            "online_incremental",
            "rayon_mt",
            cfg.threads,
            w,
            tenants,
            total_ev,
            lo_c_us,
            lor_ms,
            lo1_ms,
            "cpu",
            lor_mis,
        );
    }

    // --- 3. NRA: Window/Symbolic (compile_nra) vs Libkin Collapse (rqc_collapse_core_with) ---
    let nra_w = cfg.windows.first().copied().unwrap_or(10).min(20);
    for wl in ["Q-ENERGY", "Q-CIRCLE", "Q-AMM", "Q-COLLINEAR"] {
        let f = match wl {
            "Q-ENERGY" => make_q_energy(nra_w),
            "Q-CIRCLE" => make_q_circle(nra_w),
            "Q-AMM" => make_q_amm(nra_w),
            "Q-COLLINEAR" => make_q_collinear(nra_w),
            _ => unreachable!(),
        };
        let n = cfg.events_per_tenant.min(25);
        let tenants = cfg.tenants.min(16);
        let total_ev = tenants * n;
        let trace = gen_nra_temporal_trace(wl, 99, n, nra_w);

        let tc_n1 = Instant::now();
        let plan_nra = compile_nra(&f).map_err(|e| format!("compile_nra: {e:?}"))?;
        let c_n1_us = (tc_n1.elapsed().as_nanos() as f64) / 1000.0;


        let t_n1 = Instant::now();
        let mut ref_n = Vec::with_capacity(n);
        for _ in 0..tenants {
            ref_n.clear();
            for i in 0..n {
                ref_n.push(
                    try_eval_nra_plan(&plan_nra, &trace, i, &[])
                        .map_err(|e| format!("eval_nra: {e:?}"))?,
                );
            }
        }
        let n1_ms = t_n1.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "NRA",
            wl,
            "nra",
            "serial_1t",
            1,
            nra_w,
            tenants,
            total_ev,
            c_n1_us,
            n1_ms,
            n1_ms,
            "cpu",
            0,
        );

        let t_nr = Instant::now();
        let nr_mis: usize = pool.install(|| {
            (0..tenants)
                .into_par_iter()
                .map(|_| {
                    let mut m = 0usize;
                    for i in 0..n {
                        let v = try_eval_nra_plan(&plan_nra, &trace, i, &[])
                            .map_err(|e| format!("eval_nra rayon {i}: {e:?}"))?;
                        if v != ref_n[i] {
                            m += 1;
                        }
                    }
                    Ok::<usize, String>(m)
                })
                .try_reduce(|| 0usize, |a, b| Ok(a + b))
        })?;
        let nr_ms = t_nr.elapsed().as_secs_f64() * 1000.0;
        push_row(
            "NRA",
            wl,
            "nra",
            "rayon_mt",
            cfg.threads,
            nra_w,
            tenants,
            total_ev,
            c_n1_us,
            nr_ms,
            n1_ms,
            "cpu",
            nr_mis,
        );

        if matches!(wl, "Q-ENERGY" | "Q-CIRCLE") {
            let tc_n2 = Instant::now();
            let col_nra = rqc_collapse_core_with(false, &f, None)
                .map_err(|e| format!("rqc_collapse: {e:?}"))?;
            let c_n2_us = (tc_n2.elapsed().as_nanos() as f64) / 1000.0;

            let col_f = col_nra
                .try_formula()
                .map_err(|e| format!("try_formula: {e:?}"))?;
            let t_c1 = Instant::now();
            let mut c1_mis = 0usize;
            let mut c1_ev = 0usize;
            for _ in 0..tenants {
                for i in 0..n {
                    let v = eval_core_no_ex_r(col_f, &trace, i, &[])
                        .map_err(|e| format!("eval_collapsed: {e:?}"))?;
                    if v != ref_n[i] {
                        c1_mis += 1;
                    }
                    c1_ev += 1;
                    if t_c1.elapsed().as_secs() >= 15 && c1_ev >= n {
                        break;
                    }
                }
                if t_c1.elapsed().as_secs() >= 15 && c1_ev >= n {
                    break;
                }
            }
            let c1_ms = t_c1.elapsed().as_secs_f64() * 1000.0;
            let c1_base_ms = c1_ms * (total_ev as f64) / (c1_ev.max(1) as f64);
            push_row(
                "NRA",
                wl,
                "nra_collapse",
                "serial_1t",
                1,
                nra_w,
                tenants,
                c1_ev,
                c_n2_us,
                c1_ms,
                c1_ms,
                "cpu",
                c1_mis,
            );

            let t_cr = Instant::now();
            let cr_mis: usize = pool.install(|| {
                (0..tenants)
                    .into_par_iter()
                    .map(|_| {
                        let mut m = 0usize;
                        for i in 0..n {
                            let v = eval_core_no_ex_r(col_f, &trace, i, &[])
                                .map_err(|e| format!("eval_collapsed rayon {i}: {e:?}"))?;
                            if v != ref_n[i] {
                                m += 1;
                            }
                        }
                        Ok::<usize, String>(m)
                    })
                    .try_reduce(|| 0usize, |a, b| Ok(a + b))
            })?;
            let cr_ms = t_cr.elapsed().as_secs_f64() * 1000.0;
            push_row(
                "NRA",
                wl,
                "nra_collapse",
                "rayon_mt",
                cfg.threads,
                nra_w,
                tenants,
                total_ev,
                c_n2_us,
                cr_ms,
                c1_base_ms,
                "cpu",
                cr_mis,
            );
        }
    }

    // Route-3 Q-BARRIER-BATCH: exact_sturm vs filter_nra across serial_1t, rayon_mt, gpu_batch
    let b_sz = (cfg.tenants * cfg.events_per_tenant).clamp(64, 4096);
    let phis = gen_q_barrier_batch(777, b_sz, 0.05);
    let grid_cells = DEFAULT_NRA_FILTER_GRID_CELLS as u32;
    let grid = build_nra_grid(grid_cells);

    let t_b1 = Instant::now();
    let b_ref: Vec<bool> = phis
        .iter()
        .map(|p| nra_decide_1(p).map_err(|e| format!("nra_decide_1: {e:?}")))
        .collect::<Result<Vec<_>, String>>()?;
    let b1_ms = t_b1.elapsed().as_secs_f64() * 1000.0;
    push_row(
        "NRA",
        "Q-BARRIER-BATCH",
        "exact_sturm",
        "serial_1t",
        1,
        1,
        1,
        b_sz,
        0.0,
        b1_ms,
        b1_ms,
        "cpu",
        0,
    );

    let t_br = Instant::now();
    let br_out: Vec<bool> = pool.install(|| {
        phis.par_iter()
            .map(|p| nra_decide_1(p).map_err(|e| format!("nra_decide_1 rayon: {e:?}")))
            .collect::<Result<Vec<_>, String>>()
    })?;
    let br_ms = t_br.elapsed().as_secs_f64() * 1000.0;
    let br_mis = br_out.iter().enumerate().filter(|(i, v)| **v != b_ref[*i]).count();
    push_row(
        "NRA",
        "Q-BARRIER-BATCH",
        "exact_sturm",
        "rayon_mt",
        cfg.threads,
        1,
        1,
        b_sz,
        0.0,
        br_ms,
        b1_ms,
        "cpu",
        br_mis,
    );

    let t_f1 = Instant::now();
    let mut f1_mis = 0usize;
    for (i, p) in phis.iter().enumerate() {
        let fv = filter_bool_nra_software(p, &grid).map_err(|e| format!("filter_sw: {e:?}"))?;
        let resolved = resolve_nra_filter_with_fallback(p, fv)
            .map_err(|e| format!("resolve_sw: {e:?}"))?;
        if resolved != b_ref[i] {
            f1_mis += 1;
        }
    }
    let f1_ms = t_f1.elapsed().as_secs_f64() * 1000.0;
    push_row(
        "NRA",
        "Q-BARRIER-BATCH",
        "filter_nra",
        "serial_1t",
        1,
        1,
        1,
        b_sz,
        0.0,
        f1_ms,
        f1_ms,
        "cpu",
        f1_mis,
    );

    let t_fg = Instant::now();
    let fg_out = if hw_avail {
        let disp = AdaptiveDispatcher::new(CudaHardwareBackend::new(GpuBoundsMode::BinarySearch), 1);
        disp.eval_nra_filter_batch(&phis, grid_cells).map_err(|e| format!("hw nra batch: {e:?}"))?.0
    } else {
        let disp = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
        disp.eval_nra_filter_batch(&phis, grid_cells).map_err(|e| format!("sim nra batch: {e:?}"))?.0
    };
    let fg_ms = t_fg.elapsed().as_secs_f64() * 1000.0;
    let fg_mis = fg_out.iter().enumerate().filter(|(i, v)| **v != b_ref[*i]).count();
    push_row(
        "NRA",
        "Q-BARRIER-BATCH",
        "filter_nra",
        "gpu_batch",
        1,
        1,
        1,
        b_sz,
        0.0,
        fg_ms,
        f1_ms,
        &gpu_name,
        fg_mis,
    );

    write_csv(
        &out_dir.join("rq6_qe_paradigm_compare.csv"),
        &[
            "theory",
            "workload",
            "rqc_paradigm",
            "exec_mode",
            "threads",
            "window_size",
            "tenants",
            "total_events",
            "compile_us",
            "eval_total_ms",
            "per_event_us",
            "throughput_ev_s",
            "speedup_vs_1t",
            "gpu_device",
            "parity_mismatch",
        ],
        &rows,
    )?;

    Ok(())
}
