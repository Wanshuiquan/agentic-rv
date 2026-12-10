use std::collections::{BTreeSet, VecDeque};
use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::compiler::{compile_lra, eval_plan};
use crv_core::formula::{ArithAtom, CoreFormula, Poly};
use crv_core::int_num::{BigIntVal, ExactInt};
use crv_core::interval::{Interval, RightBound};
use crv_core::lia_compiler::{
    IntArithAtom, IntFormula, IntIndexedTrace, IntPoly, IntSnapshot, LiaCompileError, compile_lia,
    eval_lia_plan,
};
use crv_core::num::ExactRat;
use crv_core::online_classifier::{
    OnlineLiaClass, OnlineLraClass, classify_lia_online, classify_lra_online,
};
use crv_core::rqc::{CmpOp, LowerBound, UpperBound};
use crv_core::trace::{IndexedTrace, Snapshot};
use crv_core::CompileError;

use crv_parallel::offline::{
    BoolView, ScanMode, TsView, co_rank, compute_bounds_bsearch, compute_bounds_merge,
    merge_ranks, parallel_since, parallel_since_with_mode, parallel_until,
    parallel_until_with_mode,
};
use crv_parallel::{HellyDeque, SinceQueue, SingleAnchor, WindowBuffer};
use crv_parallel::lia_online::{
    CongrSwagDeque, CrtState, LiaHellyContribution, LiaHellyDeque, crt_merge,
    euclid_min_congr_witness, lia_deque_new, lia_deque_step,
};
use crv_parallel::online_router::{
    LiaFallbackWindow, LraFallbackWindow, OnlineLiaRoute, OnlineLraRoute, OnlineStepError,
    compile_online_lia, compile_online_lra,
};
use crv_parallel::shared_since::{
    OneSidedInputError, OneSidedLowerInput, OneSidedSharedSinceDeque, OneSidedUpperInput,
    OneSidedUpperSharedSinceDeque, OnlineStepMonitor, SharedSinceInput, TwoSidedSharedSince,
    TwoSidedStepError, bounds_nonempty, two_sided_new, two_sided_step,
};
use vstd::prelude::Ghost;

struct Lcg(u64);

impl Lcg {
    fn next_u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 32) as u32
    }

    fn gen_bool(&mut self, num: u32, den: u32) -> bool {
        (self.next_u32() % den) < num
    }

    fn gen_range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + ((self.next_u32() as u64) % span) as i64
    }
}

fn run_z3_batch(logic: &str, assertions: &[String]) -> Vec<bool> {
    let mut script = format!("(set-logic {logic})\n");
    for a in assertions {
        script.push_str("(push 1)\n(assert ");
        script.push_str(a);
        script.push_str(")\n(check-sat)\n(pop 1)\n");
    }
    let mut child = Command::new("/usr/bin/z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("failed to spawn /usr/bin/z3");
    {
        let stdin = child.stdin.as_mut().expect("z3 stdin");
        stdin.write_all(script.as_bytes()).expect("write to z3");
    }
    let output = child.wait_with_output().expect("wait on z3");
    assert!(
        output.status.success(),
        "z3 exited with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut res = Vec::with_capacity(assertions.len());
    for line in stdout.lines().filter(|l| !l.trim().is_empty()) {
        match line.trim() {
            "sat" => res.push(true),
            "unsat" => res.push(false),
            other => panic!("unexpected z3 line: {other}"),
        }
    }
    assert_eq!(res.len(), assertions.len(), "z3 output count mismatch");
    res
}

fn lower_smt(lo: &Option<LowerBound>, var: &str) -> String {
    match lo {
        None | Some(LowerBound::NegInf) => "true".to_string(),
        Some(LowerBound::Finite { val, strict }) => {
            let op = if *strict { ">" } else { ">=" };
            format!("({op} {var} {})", val.to_smtlib_real())
        }
    }
}

fn upper_smt(hi: &Option<UpperBound>, var: &str) -> String {
    match hi {
        None | Some(UpperBound::PosInf) => "true".to_string(),
        Some(UpperBound::Finite { val, strict }) => {
            let op = if *strict { "<" } else { "<=" };
            format!("({op} {var} {})", val.to_smtlib_real())
        }
    }
}

fn shared_since_step_z3_query(
    iv: &Interval,
    hist: &[SharedSinceInput],
    const_upper: Option<&UpperBound>,
    excl: Option<&ExactRat>,
) -> String {
    let i = hist.len() - 1;
    let mut disjuncts = Vec::new();
    for j in 0..=i {
        let delta = hist[i].ts.sub(&hist[j].ts);
        if !iv.contains(&delta) || !hist[j].beta_guard {
            continue;
        }
        if ((j + 1)..=i).any(|k| !hist[k].alpha_guard) {
            continue;
        }
        let mut conj = vec![
            lower_smt(&hist[j].beta_lo, "x"),
            upper_smt(&hist[j].beta_hi, "x"),
        ];
        if let Some(cu) = const_upper {
            conj.push(upper_smt(&Some(cu.clone()), "x"));
        }
        if let Some(ex) = excl {
            conj.push(format!("(not (= x {}))", ex.to_smtlib_real()));
        }
        for k in (j + 1)..=i {
            conj.push(lower_smt(&hist[k].alpha_lo, "x"));
            conj.push(upper_smt(&hist[k].alpha_hi, "x"));
        }
        disjuncts.push(format!("(and {})", conj.join(" ")));
    }
    if disjuncts.is_empty() {
        "false".to_string()
    } else {
        format!("(exists ((x Real)) (or {}))", disjuncts.join(" "))
    }
}

fn shared_since_ref_eval(
    iv: &Interval,
    hist: &[SharedSinceInput],
    const_upper: Option<&UpperBound>,
) -> bool {
    let i = hist.len() - 1;
    (0..=i).any(|j| {
        let delta = hist[i].ts.sub(&hist[j].ts);
        if !iv.contains(&delta) || !hist[j].beta_guard {
            return false;
        }
        if ((j + 1)..=i).any(|k| !hist[k].alpha_guard) {
            return false;
        }
        let mut lo = hist[j].beta_lo.clone().unwrap_or(LowerBound::NegInf);
        let mut hi = hist[j].beta_hi.clone().unwrap_or(UpperBound::PosInf);
        if let Some(cu) = const_upper {
            hi = hi.min_bound(cu);
        }
        for k in (j + 1)..=i {
            if let Some(al) = &hist[k].alpha_lo {
                lo = lo.max_bound(al);
            }
            if let Some(ah) = &hist[k].alpha_hi {
                hi = hi.min_bound(ah);
            }
        }
        bounds_nonempty(&lo, &hi)
    })
}

fn shared_since_core_formula(
    iv: &Interval,
    const_upper: Option<&UpperBound>,
    extra_excl: Option<&ExactRat>,
) -> CoreFormula {
    // Var(0) is the outer ExR witness `x`.
    let alpha_lo_ge = CoreFormula::Disj(
        Box::new(CoreFormula::Rel {
            rel: "NoALoGe".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "ALoGe".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ge,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    );
    let alpha_lo_gt = CoreFormula::Disj(
        Box::new(CoreFormula::Rel {
            rel: "NoALoGt".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "ALoGt".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Gt,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    );
    let alpha_hi_le = CoreFormula::Disj(
        Box::new(CoreFormula::Rel {
            rel: "NoAHiLe".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "AHiLe".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Le,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    );
    let alpha_hi_lt = CoreFormula::Disj(
        Box::new(CoreFormula::Rel {
            rel: "NoAHiLt".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "AHiLt".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Lt,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    );
    let lhs = CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "AGuard".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::Conj(
            Box::new(alpha_lo_ge),
            Box::new(CoreFormula::Conj(
                Box::new(alpha_lo_gt),
                Box::new(CoreFormula::Conj(Box::new(alpha_hi_le), Box::new(alpha_hi_lt))),
            )),
        )),
    );

    let beta_lo_ge = CoreFormula::Disj(
        Box::new(CoreFormula::Rel {
            rel: "NoBLoGe".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "BLoGe".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ge,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    );
    let beta_lo_gt = CoreFormula::Disj(
        Box::new(CoreFormula::Rel {
            rel: "NoBLoGt".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "BLoGt".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Gt,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    );
    let beta_hi_le = CoreFormula::Disj(
        Box::new(CoreFormula::Rel {
            rel: "NoBHiLe".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "BHiLe".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Le,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    );
    let beta_hi_lt = CoreFormula::Disj(
        Box::new(CoreFormula::Rel {
            rel: "NoBHiLt".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "BHiLt".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Lt,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    );
    let rhs = CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "BGuard".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::Conj(
            Box::new(beta_lo_ge),
            Box::new(CoreFormula::Conj(
                Box::new(beta_lo_gt),
                Box::new(CoreFormula::Conj(Box::new(beta_hi_le), Box::new(beta_hi_lt))),
            )),
        )),
    );

    let mut body = CoreFormula::Since(iv.clone(), Box::new(lhs), Box::new(rhs));
    if let Some(UpperBound::Finite { val, strict }) = const_upper {
        let op = if *strict { CmpOp::Lt } else { CmpOp::Le };
        body = CoreFormula::Conj(
            Box::new(body),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                op,
                Poly::var(0),
                Poly::constant(val.clone()),
            ))),
        );
    }
    if let Some(ex) = extra_excl {
        body = CoreFormula::Conj(
            Box::new(body),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ne,
                Poly::var(0),
                Poly::constant(ex.clone()),
            ))),
        );
    }
    CoreFormula::ExR(Box::new(body))
}

fn shared_since_trace(inputs: &[SharedSinceInput]) -> IndexedTrace {
    let mut ts = Vec::with_capacity(inputs.len());
    let mut snaps = Vec::with_capacity(inputs.len());
    for e in inputs {
        ts.push(e.ts.clone());
        let mut snap = Snapshot::new();
        if e.alpha_guard {
            snap.insert("AGuard", vec![vec![]]);
        }
        if e.beta_guard {
            snap.insert("BGuard", vec![vec![]]);
        }
        match &e.alpha_lo {
            Some(LowerBound::Finite { val, strict: false }) => {
                snap.insert("ALoGe", vec![vec![val.clone()]]);
                snap.insert("NoALoGt", vec![vec![]]);
            }
            Some(LowerBound::Finite { val, strict: true }) => {
                snap.insert("NoALoGe", vec![vec![]]);
                snap.insert("ALoGt", vec![vec![val.clone()]]);
            }
            _ => {
                snap.insert("NoALoGe", vec![vec![]]);
                snap.insert("NoALoGt", vec![vec![]]);
            }
        }
        match &e.alpha_hi {
            Some(UpperBound::Finite { val, strict: false }) => {
                snap.insert("AHiLe", vec![vec![val.clone()]]);
                snap.insert("NoAHiLt", vec![vec![]]);
            }
            Some(UpperBound::Finite { val, strict: true }) => {
                snap.insert("NoAHiLe", vec![vec![]]);
                snap.insert("AHiLt", vec![vec![val.clone()]]);
            }
            _ => {
                snap.insert("NoAHiLe", vec![vec![]]);
                snap.insert("NoAHiLt", vec![vec![]]);
            }
        }
        match &e.beta_lo {
            Some(LowerBound::Finite { val, strict: false }) => {
                snap.insert("BLoGe", vec![vec![val.clone()]]);
                snap.insert("NoBLoGt", vec![vec![]]);
            }
            Some(LowerBound::Finite { val, strict: true }) => {
                snap.insert("NoBLoGe", vec![vec![]]);
                snap.insert("BLoGt", vec![vec![val.clone()]]);
            }
            _ => {
                snap.insert("NoBLoGe", vec![vec![]]);
                snap.insert("NoBLoGt", vec![vec![]]);
            }
        }
        match &e.beta_hi {
            Some(UpperBound::Finite { val, strict: false }) => {
                snap.insert("BHiLe", vec![vec![val.clone()]]);
                snap.insert("NoBHiLt", vec![vec![]]);
            }
            Some(UpperBound::Finite { val, strict: true }) => {
                snap.insert("NoBHiLe", vec![vec![]]);
                snap.insert("BHiLt", vec![vec![val.clone()]]);
            }
            _ => {
                snap.insert("NoBHiLe", vec![vec![]]);
                snap.insert("NoBHiLt", vec![vec![]]);
            }
        }
        snaps.push(snap);
    }
    IndexedTrace::from_parts(ts, snaps, 0).expect("valid trace")
}

fn lia_step_z3_query(
    window: &ExactRat,
    static_congr: &CrtState,
    hist: &[LiaHellyContribution],
) -> String {
    let now = &hist[hist.len() - 1].ts;
    let cutoff = now.sub(window);
    let mut conj = Vec::new();
    match static_congr {
        CrtState::Any => {}
        CrtState::Inconsistent => conj.push("false".to_string()),
        CrtState::Mod { modulus, rem } => {
            let m_s = modulus.to_smtlib_int();
            let r_s = rem.to_smtlib_int();
            conj.push(format!("(= (mod k {m_s}) (mod {r_s} {m_s}))"));
        }
    }
    for e in hist {
        if e.ts.lt_rat(&cutoff) {
            continue;
        }
        if !e.guard_ok {
            conj.push("false".to_string());
        }
        if let Some(l) = &e.opt_lower {
            conj.push(format!("(>= k {})", l.to_smtlib_int()));
        }
        if let Some(u) = &e.opt_upper {
            conj.push(format!("(<= k {})", u.to_smtlib_int()));
        }
        if let Some((m, r)) = &e.opt_congr {
            if *m == 0 {
                conj.push("false".to_string());
            } else {
                conj.push(format!("(= (mod k {m}) (mod {} {m}))", r.to_smtlib_int()));
            }
        }
        if let Some(x) = &e.opt_excl {
            conj.push(format!("(not (= k {}))", x.to_smtlib_int()));
        }
    }
    if conj.is_empty() {
        "true".to_string()
    } else {
        format!("(exists ((k Int)) (and {}))", conj.join(" "))
    }
}

fn lia_window_ref(
    window: &ExactRat,
    static_congr: &CrtState,
    hist: &[LiaHellyContribution],
) -> bool {
    let now = &hist[hist.len() - 1].ts;
    let cutoff = now.sub(window);
    let mut congr = static_congr.clone();
    let mut opt_l: Option<ExactInt> = None;
    let mut opt_u: Option<ExactInt> = None;
    let mut excls: BTreeSet<ExactInt> = BTreeSet::new();
    for e in hist {
        if e.ts.lt_rat(&cutoff) {
            continue;
        }
        if !e.guard_ok {
            return false;
        }
        if let Some(l) = &e.opt_lower {
            opt_l = Some(match opt_l {
                None => l.clone(),
                Some(prev) => if prev >= *l { prev } else { l.clone() },
            });
        }
        if let Some(u) = &e.opt_upper {
            opt_u = Some(match opt_u {
                None => u.clone(),
                Some(prev) => if prev <= *u { prev } else { u.clone() },
            });
        }
        if let Some((m, r)) = &e.opt_congr {
            if *m == 0 {
                return false;
            }
            let cs = CrtState::from_mod(&ExactInt::from_usize(*m), r);
            congr = crt_merge(&congr, &cs);
        }
        if let Some(x) = &e.opt_excl {
            excls.insert(x.clone());
        }
    }
    let (m, r) = match congr {
        CrtState::Inconsistent => return false,
        CrtState::Any => (ExactInt::one(), ExactInt::zero()),
        CrtState::Mod { modulus, rem } => (modulus, rem),
    };
    let (Some(l_max), Some(u_min)) = (opt_l, opt_u) else {
        return true;
    };
    let Some((k_star, count)) = euclid_min_congr_witness(&l_max, &u_min, &m, &r) else {
        return false;
    };
    if ExactInt::from_usize(excls.len()).lt_int(&count) {
        return true;
    }
    let c = count.try_to_usize().unwrap();
    for t in 0..c {
        let cand = k_star.add(&ExactInt::from_usize(t).mul(&m));
        if !excls.contains(&cand) {
            return true;
        }
    }
    false
}

#[test]
fn test1_tied_timestamps_one_and_two_sided_parity() {
    let ts_vals = [0i64, 0, 1, 1, 1, 2, 2];

    // Part A: One-sided tied timestamps where alpha_i is empty/conflicting while beta_i injects new anchor at same timestamp.
    let one_sided_inputs = vec![
        SharedSinceInput {
            ts: ExactRat::from_i64(ts_vals[0]),
            alpha_guard: false, // must NOT constrain beta_0!
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(100), strict: false }),
            alpha_hi: None,
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(3), strict: false }),
            beta_hi: None,
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(ts_vals[1]), // ts = 0 (tied with step 0!)
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(10), strict: false }), // elevates step 0 to >=10
            alpha_hi: None,
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(15), strict: false }), // dominated by >=10
            beta_hi: None,
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(ts_vals[2]), // ts = 1
            alpha_guard: false, // kills step 0 & 1!
            alpha_lo: None,
            alpha_hi: None,
            beta_guard: true, // step 2 still becomes valid anchor despite alpha_guard == false!
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(7), strict: false }),
            beta_hi: None,
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(ts_vals[3]), // ts = 1 (tied!)
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(20), strict: false }), // violates const_upper <= 12 -> kills step 2!
            alpha_hi: None,
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(8), strict: false }), // valid <= 12 -> survives!
            beta_hi: None,
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(ts_vals[4]), // ts = 1 (tied!)
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(12), strict: false }), // tight closed singleton [12, 12]
            alpha_hi: None,
            beta_guard: false,
            beta_lo: None,
            beta_hi: None,
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(ts_vals[5]), // ts = 2
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(12), strict: true }), // >12 conflicts with <=12 -> false!
            alpha_hi: None,
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(11), strict: false }), // step 5 survives despite step 5 alpha >12!
            beta_hi: None,
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(ts_vals[6]), // ts = 2 (tied!)
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(5), strict: false }),
            alpha_hi: None,
            beta_guard: false,
            beta_lo: None,
            beta_hi: None,
        },
    ];

    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(1));
    let const_upper = UpperBound::Finite {
        val: ExactRat::from_i64(12),
        strict: false,
    };
    let one_sided_formula = shared_since_core_formula(&iv, Some(&const_upper), None);
    let one_sided_plan = compile_lra(&one_sided_formula).expect("compile one-sided");
    let trace_one = shared_since_trace(&one_sided_inputs);

    let low_inputs: Vec<OneSidedLowerInput> = one_sided_inputs
        .iter()
        .map(|e| OneSidedLowerInput::try_from(e).expect("one-sided lower input"))
        .collect();
    let mut mon_1a = OneSidedSharedSinceDeque::new(iv.clone(), Some(const_upper.clone()));
    let mut pure_1a = OneSidedSharedSinceDeque::new(iv.clone(), Some(const_upper.clone()));
    let mut z3_queries = Vec::new();
    let mut mon_1a_out = Vec::new();
    let mut plan_out = Vec::new();

    for i in 0..one_sided_inputs.len() {
        let g1a = mon_1a.step(&low_inputs[i]);
        let (gpure, next_pure) = pure_1a.step_pure(&low_inputs[i], Ghost::assume_new());
        pure_1a = next_pure;
        assert_eq!(g1a, gpure, "1A step vs step_pure mismatch at step {i}");
        assert_eq!(mon_1a, pure_1a, "1A state vs step_pure state mismatch at step {i}");
        let gp = eval_plan(&one_sided_plan, &trace_one, i, &[]);
        assert_eq!(g1a, gp, "1A vs eval_plan mismatch at step {i}");
        mon_1a_out.push(g1a);
        plan_out.push(gp);
        z3_queries.push(shared_since_step_z3_query(
            &iv,
            &one_sided_inputs[..=i],
            Some(&const_upper),
            None,
        ));
    }
    let z3_out = run_z3_batch("LRA", &z3_queries);
    assert_eq!(mon_1a_out, z3_out);
    assert_eq!(mon_1a_out, vec![true, true, true, true, true, true, true]);

    // Check TwoSidedSharedSince on two-sided tied timestamps where step i's alpha conflicts with step i-1's beta and step i's alpha conflicts with step i's own beta!
    let two_sided_inputs = vec![
        SharedSinceInput {
            ts: ExactRat::from_i64(0),
            alpha_guard: false,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(50), strict: false }),
            alpha_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(-10), strict: false }),
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(0), strict: false }),
            beta_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(4), strict: false }),
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(0), // tied!
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(5), strict: false }), // kills [0,4] at step 0
            alpha_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(6), strict: false }),
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(10), strict: false }), // disjoint from alpha_1=[5,6], MUST SURVIVE!
            beta_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(12), strict: false }),
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(1),
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(10), strict: false }),
            alpha_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(11), strict: false }), // keeps step 1 alive
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(1), strict: false }),
            beta_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(2), strict: false }),
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(1), // tied!
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(11), strict: true }), // kills step 1 ([10,12] & [10,11] & >11 = empty) AND step 2 ([1,2])
            alpha_hi: None,
            beta_guard: false,
            beta_lo: None,
            beta_hi: None,
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(1), // tied!
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(99), strict: false }),
            alpha_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(90), strict: false }), // empty alpha!
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(7), strict: false }),
            beta_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(7), strict: false }), // singleton [7,7] must survive empty alpha_4!
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(2),
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(7), strict: false }),
            alpha_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(8), strict: false }),
            beta_guard: false,
            beta_lo: None,
            beta_hi: None,
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(2), // tied!
            alpha_guard: true,
            alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(7), strict: true }), // strictly >7 kills [7,7]!
            alpha_hi: None,
            beta_guard: false,
            beta_lo: None,
            beta_hi: None,
        },
    ];

    let two_formula = shared_since_core_formula(&iv, None, None);
    let two_plan = compile_lra(&two_formula).expect("compile two-sided");
    let trace_two = shared_since_trace(&two_sided_inputs);
    let mut mon_1b = TwoSidedSharedSince::new(iv.clone());
    let mut mon_1b_bridge = two_sided_new(iv.clone());
    let mut z3_q2 = Vec::new();
    let mut out_1b = Vec::new();
    for i in 0..two_sided_inputs.len() {
        let g = mon_1b.step(&two_sided_inputs[i]);
        let gb = two_sided_step(&mut mon_1b_bridge, &two_sided_inputs[i], Ghost::assume_new());
        assert_eq!(g, gb, "1B bridge mismatch at step {i}");
        let gp = eval_plan(&two_plan, &trace_two, i, &[]);
        let gr = shared_since_ref_eval(&iv, &two_sided_inputs[..=i], None);
        assert_eq!(g, gp, "1B vs eval_plan mismatch at step {i}");
        assert_eq!(g, gr, "1B vs ref mismatch at step {i}");
        out_1b.push(g);
        z3_q2.push(shared_since_step_z3_query(&iv, &two_sided_inputs[..=i], None, None));
    }
    let z3_out2 = run_z3_batch("LRA", &z3_q2);
    assert_eq!(out_1b, z3_out2);
    assert_eq!(out_1b, vec![true, true, true, false, true, true, false]);
}

#[test]
fn test2_open_closed_and_zero_excluded_intervals() {
    let intervals = vec![
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(2)),
            left_open: true,
            right_open: true, // (0, 2)
        },
        Interval {
            left: ExactRat::one(),
            right: RightBound::Finite(ExactRat::from_i64(3)),
            left_open: true,
            right_open: false, // (1, 3]
        },
        Interval::closed_point(ExactRat::zero()), // [0, 0]
        Interval::closed_point(ExactRat::one()),  // [1, 1]
        Interval::unbounded(ExactRat::zero(), false), // [0, inf)
    ];

    // Verify 0 not in (0, 2), (1, 3], [1, 1] rejects OneSidedSharedSinceDeque::try_new
    assert!(OneSidedSharedSinceDeque::try_new(intervals[0].clone(), None).is_none());
    assert!(OneSidedSharedSinceDeque::try_new(intervals[1].clone(), None).is_none());
    assert!(OneSidedSharedSinceDeque::try_new(intervals[3].clone(), None).is_none());

    let mut rng = Lcg(0xDEAD_BEEF_1234_5678);
    let mut t = ExactRat::zero();
    let mut inputs = Vec::new();
    for step in 0..80 {
        if step > 0 {
            let dt = match rng.gen_range(0, 3) {
                0 => ExactRat::zero(),
                1 => ExactRat::new(1, 2),
                _ => ExactRat::one(),
            };
            t = t.add(&dt);
        }
        let alpha_guard = rng.gen_bool(5, 6);
        let beta_guard = rng.gen_bool(1, 2);
        let al = if rng.gen_bool(2, 3) {
            Some(LowerBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(-3, 4)),
                strict: rng.gen_bool(1, 2),
            })
        } else {
            None
        };
        let ah = if rng.gen_bool(2, 3) {
            Some(UpperBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(0, 7)),
                strict: rng.gen_bool(1, 2),
            })
        } else {
            None
        };
        let bl = if rng.gen_bool(2, 3) {
            Some(LowerBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(-4, 5)),
                strict: rng.gen_bool(1, 2),
            })
        } else {
            None
        };
        let bh = if rng.gen_bool(2, 3) {
            Some(UpperBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(-1, 8)),
                strict: rng.gen_bool(1, 2),
            })
        } else {
            None
        };
        inputs.push(SharedSinceInput {
            ts: t.clone(),
            alpha_guard,
            alpha_lo: al,
            alpha_hi: ah,
            beta_guard,
            beta_lo: bl,
            beta_hi: bh,
        });
    }

    let trace = shared_since_trace(&inputs);
    for iv in &intervals {
        let mut mon = TwoSidedSharedSince::new(iv.clone());
        let compiled = compile_lra(&shared_since_core_formula(iv, None, None));
        let is_unbounded = matches!(iv.right, RightBound::Infinite);
        if is_unbounded {
            assert_eq!(compiled, Err(CompileError::UnboundedHorizon));
        }
        let plan = compiled.ok();

        let mut z3_queries = Vec::with_capacity(inputs.len());
        let mut got_vec = Vec::with_capacity(inputs.len());
        for i in 0..inputs.len() {
            let got = mon.step(&inputs[i]);
            let exp = shared_since_ref_eval(iv, &inputs[..=i], None);
            assert_eq!(got, exp, "ref mismatch on {iv:?} at step {i}");
            if let Some(p) = &plan {
                let eval_v = eval_plan(p, &trace, i, &[]);
                assert_eq!(got, eval_v, "eval_plan mismatch on {iv:?} at step {i}");
            }
            got_vec.push(got);
            z3_queries.push(shared_since_step_z3_query(iv, &inputs[..=i], None, None));
        }
        let z3_out = run_z3_batch("LRA", &z3_queries);
        assert_eq!(got_vec, z3_out, "Z3 mismatch on {iv:?}");
    }

    // Explicit [0, inf) check for OneSidedSharedSinceDeque
    let iv_inf = intervals[4].clone();
    let one_sided_inputs: Vec<SharedSinceInput> = inputs
        .iter()
        .map(|e| SharedSinceInput {
            alpha_hi: None,
            beta_hi: None,
            ..e.clone()
        })
        .collect();
    let low_inputs_inf: Vec<OneSidedLowerInput> = one_sided_inputs
        .iter()
        .map(|e| OneSidedLowerInput::try_from(e).expect("valid lower input"))
        .collect();
    let mut mon_1a = OneSidedSharedSinceDeque::new(iv_inf.clone(), None);
    let mut mon_1b = TwoSidedSharedSince::new(iv_inf.clone());
    let mut z3_q = Vec::new();
    let mut out_1a = Vec::new();
    for i in 0..one_sided_inputs.len() {
        let a = mon_1a.step(&low_inputs_inf[i]);
        let b = mon_1b.step(&one_sided_inputs[i]);
        assert_eq!(a, b, "1A vs 1B mismatch on [0, inf) at step {i}");
        out_1a.push(a);
        z3_q.push(shared_since_step_z3_query(&iv_inf, &one_sided_inputs[..=i], None, None));
    }
    assert_eq!(out_1a, run_z3_batch("LRA", &z3_q));
}

#[test]
fn test3_strict_vs_closed_singletons_and_lia_exclusions() {
    let l5_ge = LowerBound::Finite { val: ExactRat::from_i64(5), strict: false };
    let l5_gt = LowerBound::Finite { val: ExactRat::from_i64(5), strict: true };
    let u5_le = UpperBound::Finite { val: ExactRat::from_i64(5), strict: false };
    let u5_lt = UpperBound::Finite { val: ExactRat::from_i64(5), strict: true };

    assert!(!bounds_nonempty(&l5_ge, &u5_lt));
    assert!(!bounds_nonempty(&l5_gt, &u5_le));
    assert!(!bounds_nonempty(&l5_gt, &u5_lt));
    assert!(bounds_nonempty(&l5_ge, &u5_le));

    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    // OneSidedSharedSinceDeque with const_upper < 5 vs <= 5
    let ev = SharedSinceInput {
        ts: ExactRat::zero(),
        alpha_guard: true,
        alpha_lo: None,
        alpha_hi: None,
        beta_guard: true,
        beta_lo: Some(l5_ge.clone()),
        beta_hi: None,
    };
    let ev_low = OneSidedLowerInput::try_from(&ev).expect("valid lower input");
    let mut m_lt = OneSidedSharedSinceDeque::new(iv.clone(), Some(u5_lt.clone()));
    let mut m_le = OneSidedSharedSinceDeque::new(iv.clone(), Some(u5_le.clone()));
    assert!(!m_lt.step(&ev_low));
    assert!(m_le.step(&ev_low));

    // TwoSidedSharedSince + eval_plan + Z3 LRA
    let seq = vec![
        SharedSinceInput {
            ts: ExactRat::from_i64(0),
            alpha_guard: true,
            alpha_lo: None,
            alpha_hi: None,
            beta_guard: true,
            beta_lo: Some(l5_ge.clone()),
            beta_hi: Some(u5_lt.clone()), // x >= 5 /\ x < 5 -> false!
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(1),
            alpha_guard: true,
            alpha_lo: None,
            alpha_hi: None,
            beta_guard: true,
            beta_lo: Some(l5_ge.clone()),
            beta_hi: Some(u5_le.clone()), // x >= 5 /\ x <= 5 -> true!
        },
        SharedSinceInput {
            ts: ExactRat::from_i64(2),
            alpha_guard: true,
            alpha_lo: None,
            alpha_hi: Some(u5_lt.clone()), // x < 5 breaks [5,5] -> false!
            beta_guard: false,
            beta_lo: None,
            beta_hi: None,
        },
    ];
    let plan = compile_lra(&shared_since_core_formula(&iv, None, None)).unwrap();
    let trace = shared_since_trace(&seq);
    let mut m_2 = TwoSidedSharedSince::new(iv.clone());
    let mut z3_lra_q = Vec::new();
    let mut out_2 = Vec::new();
    for i in 0..seq.len() {
        let g = m_2.step(&seq[i]);
        assert_eq!(g, eval_plan(&plan, &trace, i, &[]));
        out_2.push(g);
        z3_lra_q.push(shared_since_step_z3_query(&iv, &seq[..=i], None, None));
    }
    assert_eq!(out_2, vec![false, true, false]);
    assert_eq!(out_2, run_z3_batch("LRA", &z3_lra_q));

    // LIA singleton x >= 5 /\ x <= 5 with x != 5 excluded, recovering once exclusion expires!
    let w = ExactRat::from_i64(3);
    let lia_seq = vec![
        LiaHellyContribution::new(
            ExactRat::from_i64(0),
            true,
            None,
            None,
            None,
            Some(ExactInt::from_i64(5)), // x != 5
        ),
        LiaHellyContribution::new(
            ExactRat::from_i64(1),
            true,
            Some(ExactInt::from_i64(5)),
            Some(ExactInt::from_i64(5)), // [5, 5] while x != 5 is still in window -> false
            None,
            None,
        ),
        LiaHellyContribution::new(
            ExactRat::from_i64(4), // cutoff = 4 - 3 = 1 -> t=0 exclusion (x != 5) expires! -> true!
            true,
            Some(ExactInt::from_i64(5)),
            None,
            None,
            None,
        ),
    ];

    // Compile equivalent IntFormula for eval_lia_plan:
    let lia_formula = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
        Interval::closed(ExactRat::zero(), w.clone()),
        Box::new(IntFormula::Disj(
            Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                Box::new(IntFormula::Rel { rel: "L".to_string(), args: vec![0] }),
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Lt,
                    IntPoly::var(1),
                    IntPoly::var(0),
                ))),
            )))),
            Box::new(IntFormula::Disj(
                Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                    Box::new(IntFormula::Rel { rel: "U".to_string(), args: vec![0] }),
                    Box::new(IntFormula::Atom(IntArithAtom::cmp(
                        CmpOp::Gt,
                        IntPoly::var(1),
                        IntPoly::var(0),
                    ))),
                )))),
                Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                    Box::new(IntFormula::Rel { rel: "Excl".to_string(), args: vec![0] }),
                    Box::new(IntFormula::Atom(IntArithAtom::cmp(
                        CmpOp::Eq,
                        IntPoly::var(1),
                        IntPoly::var(0),
                    ))),
                )))),
            )),
        )),
    )))));
    let lia_plan = compile_lia(&lia_formula).unwrap();
    let lia_trace = IntIndexedTrace::try_new(
        lia_seq.iter().map(|c| c.ts.clone()).collect(),
        lia_seq
            .iter()
            .map(|c| {
                let mut s = IntSnapshot::new();
                if let Some(l) = &c.opt_lower {
                    s.insert("L", vec![vec![l.clone()]]);
                }
                if let Some(u) = &c.opt_upper {
                    s.insert("U", vec![vec![u.clone()]]);
                }
                if let Some(x) = &c.opt_excl {
                    s.insert("Excl", vec![vec![x.clone()]]);
                }
                s
            })
            .collect(),
        0,
    )
    .unwrap();

    let mut dq = LiaHellyDeque::new(w.clone(), CrtState::Any);
    let mut z3_lia_q = Vec::new();
    let mut out_lia = Vec::new();
    let mut scanned_flags = Vec::new();
    for i in 0..lia_seq.len() {
        let g = dq.step(&lia_seq[i]);
        let gp = eval_lia_plan(&lia_plan, &lia_trace, i, &[]);
        assert_eq!(g, gp, "LiaHellyDeque vs eval_lia_plan at step {i}");
        out_lia.push(g);
        scanned_flags.push(dq.last_scanned_excl());
        z3_lia_q.push(lia_step_z3_query(&w, &CrtState::Any, &lia_seq[..=i]));
    }
    assert_eq!(out_lia, vec![true, false, true]);
    assert_eq!(scanned_flags, vec![false, true, false]);
    assert_eq!(out_lia, run_z3_batch("LIA", &z3_lia_q));
}

#[test]
fn test4_negative_euclid_congr_swag_and_pigeonhole() {
    // 1. Negative Euclidean minimum witness traps
    assert_eq!(
        euclid_min_congr_witness(
            &ExactInt::from_i64(-7),
            &ExactInt::from_i64(-3),
            &ExactInt::from_i64(2),
            &ExactInt::from_i64(1),
        ),
        Some((ExactInt::from_i64(-7), ExactInt::from_i64(3)))
    );
    assert_eq!(
        euclid_min_congr_witness(
            &ExactInt::from_i64(-7),
            &ExactInt::from_i64(-3),
            &ExactInt::from_i64(2),
            &ExactInt::from_i64(0),
        ),
        Some((ExactInt::from_i64(-6), ExactInt::from_i64(2)))
    );
    assert_eq!(
        euclid_min_congr_witness(
            &ExactInt::from_i64(-7),
            &ExactInt::from_i64(-7),
            &ExactInt::from_i64(2),
            &ExactInt::from_i64(0),
        ),
        None
    );
    assert_eq!(
        euclid_min_congr_witness(
            &ExactInt::from_i64(-9),
            &ExactInt::from_i64(-1),
            &ExactInt::from_i64(7),
            &ExactInt::from_i64(-3),
        ),
        Some((ExactInt::from_i64(-3), ExactInt::from_i64(1)))
    );

    // Arbitrary-precision BigInt CRT merge beyond i128::MAX
    let big_m1 = ExactInt::from_i128(1_000_000_000_000_000_000_000_000_000_000i128);
    let big_m2 = ExactInt::from_i128(1_000_000_000_000_000_000_000_000_000_007i128);
    let merged_big = crt_merge(
        &CrtState::from_mod(&big_m1, &ExactInt::from_i64(13)),
        &CrtState::from_mod(&big_m2, &ExactInt::from_i64(29)),
    );
    match merged_big {
        CrtState::Mod { modulus, rem } => {
            assert!(modulus.gt(&big_m1));
            assert!(CrtState::from_mod(&big_m1, &ExactInt::from_i64(13)).holds_int(&rem));
            assert!(CrtState::from_mod(&big_m2, &ExactInt::from_i64(29)).holds_int(&rem));
        }
        other => panic!("expected Mod, got {other:?}"),
    }

    // 2. Dynamic CongrSwagDeque conflict (x === 0 mod 2 vs x === 1 mod 4) & recovery on expiry
    let w = ExactRat::from_i64(3);
    let swag_seq = vec![
        LiaHellyContribution::new(
            ExactRat::from_i64(0),
            true,
            Some(ExactInt::from_i64(-7)),
            Some(ExactInt::from_i64(-3)),
            Some((2, ExactInt::from_i64(0))), // x === 0 mod 2 -> {-6, -4}
            None,
        ),
        LiaHellyContribution::new(
            ExactRat::from_i64(1),
            true,
            Some(ExactInt::from_i64(-7)),
            Some(ExactInt::from_i64(-3)),
            Some((4, ExactInt::from_i64(1))), // conflict with mod 2 -> false!
            None,
        ),
        LiaHellyContribution::new(
            ExactRat::from_i64(2),
            true,
            None,
            None,
            None,
            None, // still overlapping t=0 and t=1 -> false!
        ),
        LiaHellyContribution::new(
            ExactRat::from_i64(4), // expires t=0 -> x === 1 mod 4 on [-7, -3] gives {-7, -3}! -> true!
            true,
            Some(ExactInt::from_i64(-7)),
            Some(ExactInt::from_i64(-3)),
            None,
            None,
        ),
    ];

    // Equivalent IntFormula using explicit per-event congruence trigger relations
    let swag_formula = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
        Interval::closed(ExactRat::zero(), w.clone()),
        Box::new(IntFormula::Disj(
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Rel { rel: "M2_0".to_string(), args: vec![] }),
                Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(IntArithAtom::congr(
                    IntPoly::var(0),
                    2,
                    ExactInt::from_i64(0),
                ))))),
            )),
            Box::new(IntFormula::Disj(
                Box::new(IntFormula::Conj(
                    Box::new(IntFormula::Rel { rel: "M4_1".to_string(), args: vec![] }),
                    Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(IntArithAtom::congr(
                        IntPoly::var(0),
                        4,
                        ExactInt::from_i64(1),
                    ))))),
                )),
                Box::new(IntFormula::Disj(
                    Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                        Box::new(IntFormula::Rel { rel: "L".to_string(), args: vec![0] }),
                        Box::new(IntFormula::Atom(IntArithAtom::cmp(
                            CmpOp::Lt,
                            IntPoly::var(1),
                            IntPoly::var(0),
                        ))),
                    )))),
                    Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                        Box::new(IntFormula::Rel { rel: "U".to_string(), args: vec![0] }),
                        Box::new(IntFormula::Atom(IntArithAtom::cmp(
                            CmpOp::Gt,
                            IntPoly::var(1),
                            IntPoly::var(0),
                        ))),
                    )))),
                )),
            )),
        )),
    )))));
    let swag_plan = compile_lia(&swag_formula).unwrap();
    let swag_trace = IntIndexedTrace::try_new(
        swag_seq.iter().map(|c| c.ts.clone()).collect(),
        swag_seq
            .iter()
            .map(|c| {
                let mut s = IntSnapshot::new();
                if let Some(l) = &c.opt_lower {
                    s.insert("L", vec![vec![l.clone()]]);
                }
                if let Some(u) = &c.opt_upper {
                    s.insert("U", vec![vec![u.clone()]]);
                }
                if let Some((2, _)) = c.opt_congr {
                    s.insert("M2_0", vec![vec![]]);
                }
                if let Some((4, _)) = c.opt_congr {
                    s.insert("M4_1", vec![vec![]]);
                }
                s
            })
            .collect(),
        0,
    )
    .unwrap();

    let mut dq = LiaHellyDeque::new(w.clone(), CrtState::Any);
    let mut dq_bridge = lia_deque_new(w.clone(), CrtState::Any);
    let mut z3_q = Vec::new();
    let mut out = Vec::new();
    for i in 0..swag_seq.len() {
        let g = dq.step(&swag_seq[i]);
        let gb = lia_deque_step(&mut dq_bridge, &swag_seq[i], Ghost::assume_new());
        assert_eq!(g, gb, "lia_deque_step mismatch at {i}");
        assert_eq!(g, eval_lia_plan(&swag_plan, &swag_trace, i, &[]));
        out.push(g);
        z3_q.push(lia_step_z3_query(&w, &CrtState::Any, &swag_seq[..=i]));
    }
    assert_eq!(out, vec![true, false, false, true]);
    assert_eq!(out, run_z3_batch("LIA", &z3_q));

    // Also test with_exact_congr and step_with_crt with ExactInt modulus > usize::MAX
    let dyn_c = LiaHellyContribution::with_exact_congr(
        ExactRat::zero(),
        true,
        Some(ExactInt::zero()),
        Some(ExactInt::from_i64(10)),
        &ExactInt::from_i64(4),
        &ExactInt::from_i64(-3), // normalizes to 1 mod 4
        None,
    )
    .expect("fits usize");
    assert_eq!(dyn_c.opt_congr, Some((4usize, ExactInt::from_i64(1))));
    let mut dyn_dq = LiaHellyDeque::new(ExactRat::from_i64(2), CrtState::Any);
    assert!(dyn_dq.step(&dyn_c));
    let huge_mod = ExactInt::from_i128((usize::MAX as i128) + 100);
    let base_c = LiaHellyContribution::new(
        ExactRat::from_i64(1),
        true,
        Some(ExactInt::from_i64(0)),
        Some(ExactInt::from_i64(10)),
        None,
        None,
    );
    assert!(!dyn_dq.step_with_crt(&base_c, Some(CrtState::from_mod(&huge_mod, &ExactInt::from_i64(2)))));
    let base_c2 = LiaHellyContribution::new(
        ExactRat::from_i64(4),
        true,
        Some(ExactInt::from_i64(0)),
        Some(ExactInt::from_i64(10)),
        None,
        None,
    );
    assert!(dyn_dq.step_with_crt(&base_c2, Some(CrtState::from_mod(&huge_mod, &ExactInt::from_i64(7)))));

    // Also test CongrSwagDeque directly
    let mut swag = CongrSwagDeque::new();
    swag.push(ExactRat::from_i64(0), CrtState::from_mod(&ExactInt::from_i64(6), &ExactInt::from_i64(1)));
    swag.push(ExactRat::from_i64(1), CrtState::from_mod(&ExactInt::from_i64(10), &ExactInt::from_i64(3)));
    assert_eq!(
        swag.current(),
        CrtState::Mod {
            modulus: ExactInt::from_i64(30),
            rem: ExactInt::from_i64(13),
        }
    );
    swag.expire(&ExactRat::from_i64(1));
    assert_eq!(
        swag.current(),
        CrtState::Mod {
            modulus: ExactInt::from_i64(10),
            rem: ExactInt::from_i64(3),
        }
    );

    // 3. Pigeonhole skip vs exact short-circuit exhaustion
    let mut pig = LiaHellyDeque::with_static_congr(
        ExactRat::from_i64(100),
        &ExactInt::from_i64(2),
        &ExactInt::from_i64(0),
    );
    // [0, 100] even integers -> count = 51. Add 50 distinct even exclusions -> 50 < 51 -> skips excl scan!
    for k in 0..50i64 {
        let c = LiaHellyContribution::new(
            ExactRat::from_i64(k),
            true,
            if k == 0 { Some(ExactInt::from_i64(0)) } else { None },
            if k == 0 { Some(ExactInt::from_i64(100)) } else { None },
            None,
            Some(ExactInt::from_i64(2 * k)),
        );
        assert!(pig.step(&c));
        assert!(!pig.last_scanned_excl(), "pigeonhole must skip scan at {k} < 51");
    }
    // Add 51st even exclusion (100) -> 51 <= 51 -> scans excl and returns false!
    let c51 = LiaHellyContribution::new(
        ExactRat::from_i64(50),
        true,
        None,
        None,
        None,
        Some(ExactInt::from_i64(100)),
    );
    assert!(!pig.step(&c51));
    assert!(pig.last_scanned_excl());

    // Exact scan with short-circuit hit (all 6 exclusions are odd while we want even in [0, 10])
    let mut short_circuit = LiaHellyDeque::with_static_congr(
        ExactRat::from_i64(20),
        &ExactInt::from_i64(2),
        &ExactInt::from_i64(0),
    );
    for k in 0..6i64 {
        let c = LiaHellyContribution::new(
            ExactRat::from_i64(k),
            true,
            if k == 0 { Some(ExactInt::from_i64(0)) } else { None },
            if k == 0 { Some(ExactInt::from_i64(10)) } else { None },
            None,
            Some(ExactInt::from_i64(2 * k + 1)),
        );
        let ans = short_circuit.step(&c);
        assert!(ans);
    }
    assert!(short_circuit.last_scanned_excl());
}

#[test]
fn test4b_lia_congr_edge_cases() {
    // 1. with_exact_congr returns None for modulus <= 0 or modulus > usize::MAX.
    assert!(LiaHellyContribution::with_exact_congr(
        ExactRat::from_i64(0),
        true,
        None,
        None,
        &ExactInt::from_i64(0),
        &ExactInt::from_i64(1),
        None,
    )
    .is_none());
    assert!(LiaHellyContribution::with_exact_congr(
        ExactRat::from_i64(0),
        true,
        None,
        None,
        &ExactInt::from_i64(-5),
        &ExactInt::from_i64(1),
        None,
    )
    .is_none());
    let over_usize = ExactInt::from_i128((usize::MAX as i128) + 1);
    assert!(LiaHellyContribution::with_exact_congr(
        ExactRat::from_i64(0),
        true,
        None,
        None,
        &over_usize,
        &ExactInt::from_i64(3),
        None,
    )
    .is_none());

    // 2. Direct step_in_place with opt_congr = Some((0, _)): inconsistent while active, recovers after expiry.
    let mut dq_zero = LiaHellyDeque::new(ExactRat::from_i64(2), CrtState::Any);
    let zero_mod_c = LiaHellyContribution::new(
        ExactRat::from_i64(0),
        true,
        Some(ExactInt::from_i64(-10)),
        Some(ExactInt::from_i64(10)),
        Some((0, ExactInt::from_i64(7))),
        None,
    );
    assert!(!dq_zero.step_in_place(&zero_mod_c));
    let ok_mid = LiaHellyContribution::new(
        ExactRat::from_i64(2),
        true,
        Some(ExactInt::from_i64(0)),
        Some(ExactInt::from_i64(5)),
        None,
        None,
    );
    assert!(!dq_zero.step_in_place(&ok_mid));
    let ok_after_expiry = LiaHellyContribution::new(
        ExactRat::from_i64(3),
        true,
        Some(ExactInt::from_i64(0)),
        Some(ExactInt::from_i64(5)),
        None,
        None,
    );
    assert!(dq_zero.step_in_place(&ok_after_expiry));

    // 3. Direct step_in_place with unnormalized negative remainder (-3 mod 4 == 1 mod 4 under Euclidean semantics).
    let mut dq_neg_rem = LiaHellyDeque::new(ExactRat::from_i64(2), CrtState::Any);
    let neg_rem_c = LiaHellyContribution::new(
        ExactRat::from_i64(0),
        true,
        None,
        None,
        Some((4, ExactInt::from_i64(-3))),
        None,
    );
    assert!(dq_neg_rem.step_in_place(&neg_rem_c));
    let no_one_mod4 = LiaHellyContribution::new(
        ExactRat::from_i64(1),
        true,
        Some(ExactInt::from_i64(2)),
        Some(ExactInt::from_i64(4)),
        None,
        None,
    );
    assert!(!dq_neg_rem.step_in_place(&no_one_mod4));

    let neg_witness = LiaHellyContribution::new(
        ExactRat::from_i64(4),
        true,
        Some(ExactInt::from_i64(-3)),
        Some(ExactInt::from_i64(-3)),
        Some((4, ExactInt::from_i64(-3))),
        None,
    );
    assert!(dq_neg_rem.step_in_place(&neg_witness));

    let pos_witness = LiaHellyContribution::new(
        ExactRat::from_i64(7),
        true,
        Some(ExactInt::from_i64(5)),
        Some(ExactInt::from_i64(5)),
        Some((4, ExactInt::from_i64(-3))),
        None,
    );
    assert!(dq_neg_rem.step_in_place(&pos_witness));

    let one_witness = LiaHellyContribution::new(
        ExactRat::from_i64(10),
        true,
        Some(ExactInt::from_i64(1)),
        Some(ExactInt::from_i64(1)),
        Some((4, ExactInt::from_i64(-3))),
        None,
    );
    assert!(dq_neg_rem.step_in_place(&one_witness));

    let zero_excluded = LiaHellyContribution::new(
        ExactRat::from_i64(13),
        true,
        Some(ExactInt::from_i64(0)),
        Some(ExactInt::from_i64(0)),
        Some((4, ExactInt::from_i64(-3))),
        None,
    );
    assert!(!dq_neg_rem.step_in_place(&zero_excluded));
}

#[test]
fn test5_randomized_3way_parity_q_cross_and_q_split() {
    // 1. Exact q_cross_since.json formula shape:
    // ExR(Since([0, 10], ExAdom(Action(0) /\ Var(1) >= Var(0)), ExAdom(ExAdom(Auth(1, 0) /\ Var(2) >= Var(1) /\ Var(2) <= Var(0)))))
    let iv_10 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(10));
    let q_cross_formula = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv_10.clone(),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "Action".to_string(), args: vec![0] }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ge,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            CoreFormula::Conj(
                Box::new(CoreFormula::Rel { rel: "Auth".to_string(), args: vec![1, 0] }),
                Box::new(CoreFormula::Conj(
                    Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Ge,
                        Poly::var(2),
                        Poly::var(1),
                    ))),
                    Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Le,
                        Poly::var(2),
                        Poly::var(0),
                    ))),
                )),
            ),
        ))))),
    )));
    let q_cross_plan = compile_lra(&q_cross_formula).expect("compile q_cross_since");

    let mut rng = Lcg(0x1357_2468_9ACE_BDF0);
    let mut t = ExactRat::zero();
    let mut cross_inputs = Vec::new();
    let mut cross_snaps = Vec::new();
    for step in 0..90 {
        if step > 0 {
            let dt = match rng.gen_range(0, 3) {
                0 => ExactRat::zero(), // tied timestamp
                1 => ExactRat::from_i64(1),
                _ => ExactRat::from_i64(3),
            };
            t = t.add(&dt);
        }
        let mut snap = Snapshot::new();
        let has_action = rng.gen_bool(5, 6);
        let alpha_lo = if has_action {
            let a1 = ExactRat::from_i64(rng.gen_range(-4, 6));
            let a2 = ExactRat::from_i64(rng.gen_range(-4, 6));
            let min_a = if a1 <= a2 { a1.clone() } else { a2.clone() };
            snap.insert("Action", vec![vec![a1], vec![a2]]);
            Some(LowerBound::Finite { val: min_a, strict: false })
        } else {
            None
        };
        let has_auth = rng.gen_bool(1, 2);
        let (beta_lo, beta_hi) = if has_auth {
            let lo = ExactRat::from_i64(rng.gen_range(-5, 6));
            let hi = ExactRat::from_i64(rng.gen_range(-3, 7)); // intentionally allows lo > hi sometimes!
            snap.insert("Auth", vec![vec![lo.clone(), hi.clone()]]);
            (
                Some(LowerBound::Finite { val: lo, strict: false }),
                Some(UpperBound::Finite { val: hi, strict: false }),
            )
        } else {
            (None, None)
        };
        cross_snaps.push(snap);
        cross_inputs.push(SharedSinceInput {
            ts: t.clone(),
            alpha_guard: has_action,
            alpha_lo,
            alpha_hi: None,
            beta_guard: has_auth,
            beta_lo,
            beta_hi,
        });
    }
    let cross_trace = IndexedTrace::from_parts(
        cross_inputs.iter().map(|e| e.ts.clone()).collect(),
        cross_snaps,
        0,
    )
    .unwrap();

    let mut mon_cross = TwoSidedSharedSince::new(iv_10.clone());
    let mut z3_cross_q = Vec::new();
    let mut out_cross = Vec::new();
    for i in 0..cross_inputs.len() {
        let g = mon_cross.step(&cross_inputs[i]);
        let gp = eval_plan(&q_cross_plan, &cross_trace, i, &[]);
        assert_eq!(g, gp, "q_cross_since 1B vs eval_plan mismatch at step {i}");
        out_cross.push(g);
        z3_cross_q.push(shared_since_step_z3_query(&iv_10, &cross_inputs[..=i], None, None));
    }
    assert_eq!(out_cross, run_z3_batch("LRA", &z3_cross_q));

    // One-sided q_cross parity (when Auth gives lower bound only + optional const_upper)
    let cu_1a = UpperBound::Finite { val: ExactRat::from_i64(6), strict: false };
    let one_cross_inputs: Vec<SharedSinceInput> = cross_inputs
        .iter()
        .map(|e| SharedSinceInput {
            alpha_hi: None,
            beta_hi: None,
            ..e.clone()
        })
        .collect();
    let one_cross_trace = shared_since_trace(&one_cross_inputs);
    let one_cross_plan = compile_lra(&shared_since_core_formula(&iv_10, Some(&cu_1a), None)).unwrap();
    let one_cross_low: Vec<OneSidedLowerInput> = one_cross_inputs
        .iter()
        .map(|e| OneSidedLowerInput::try_from(e).expect("valid lower cross input"))
        .collect();
    let mut mon_1a = OneSidedSharedSinceDeque::new(iv_10.clone(), Some(cu_1a.clone()));
    let mut z3_1a_q = Vec::new();
    let mut out_1a = Vec::new();
    for i in 0..one_cross_inputs.len() {
        let g = mon_1a.step(&one_cross_low[i]);
        assert_eq!(g, eval_plan(&one_cross_plan, &one_cross_trace, i, &[]));
        out_1a.push(g);
        z3_1a_q.push(shared_since_step_z3_query(&iv_10, &one_cross_inputs[..=i], Some(&cu_1a), None));
    }
    assert_eq!(out_1a, run_z3_batch("LRA", &z3_1a_q));

    // 2. Exact q_split_lia.json formula shape:
    // ExZ(Conj(Congr(Var(0), 2, 0), Neg(Once([0, 10], ExAdom(ExAdom(Conj(Rel0(1, 0), Neg(Conj(Var(1) <= Var(2), Var(2) <= Var(0))))))))))
    let w_10 = ExactRat::from_i64(10);
    let q_split_formula = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Congr {
            expr: IntPoly::var(0),
            modulus: 2,
            rem: ExactInt::zero(),
        })),
        Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
            Interval::closed(ExactRat::zero(), w_10.clone()),
            Box::new(IntFormula::ExAdom(Box::new(IntFormula::ExAdom(Box::new(
                IntFormula::Conj(
                    Box::new(IntFormula::Rel { rel: "Rel0".to_string(), args: vec![1, 0] }),
                    Box::new(IntFormula::Neg(Box::new(IntFormula::Conj(
                        Box::new(IntFormula::Atom(IntArithAtom::cmp(
                            CmpOp::Le,
                            IntPoly::var(1),
                            IntPoly::var(2),
                        ))),
                        Box::new(IntFormula::Atom(IntArithAtom::cmp(
                            CmpOp::Le,
                            IntPoly::var(2),
                            IntPoly::var(0),
                        ))),
                    )))),
                ),
            ))))),
        )))),
    )));
    let q_split_plan = compile_lia(&q_split_formula).expect("compile q_split_lia");

    let mut t_lia = ExactRat::zero();
    let mut split_inputs = Vec::new();
    let mut split_snaps = Vec::new();
    for step in 0..90 {
        if step > 0 {
            let dt = match rng.gen_range(0, 3) {
                0 => ExactRat::zero(),
                1 => ExactRat::from_i64(1),
                _ => ExactRat::from_i64(3),
            };
            t_lia = t_lia.add(&dt);
        }
        let mut snap = IntSnapshot::new();
        let (opt_l, opt_u) = if rng.gen_bool(2, 3) {
            let l = ExactInt::from_i64(rng.gen_range(-8, 4));
            let u = ExactInt::from_i64(rng.gen_range(-2, 10));
            snap.insert("Rel0", vec![vec![l.clone(), u.clone()]]);
            (Some(l), Some(u))
        } else {
            (None, None)
        };
        split_snaps.push(snap);
        split_inputs.push(LiaHellyContribution::new(
            t_lia.clone(),
            true,
            opt_l,
            opt_u,
            None,
            None,
        ));
    }
    let split_trace = IntIndexedTrace::try_new(
        split_inputs.iter().map(|c| c.ts.clone()).collect(),
        split_snaps,
        0,
    )
    .unwrap();
    let static_mod2 = CrtState::Mod {
        modulus: ExactInt::from_i64(2),
        rem: ExactInt::zero(),
    };
    let mut mon_split = LiaHellyDeque::new(w_10.clone(), static_mod2.clone());
    let mut z3_split_q = Vec::new();
    let mut out_split = Vec::new();
    for i in 0..split_inputs.len() {
        let g = mon_split.step(&split_inputs[i]);
        let gp = eval_lia_plan(&q_split_plan, &split_trace, i, &[]);
        assert_eq!(g, gp, "q_split_lia LiaHellyDeque vs eval_lia_plan mismatch at step {i}");
        out_split.push(g);
        z3_split_q.push(lia_step_z3_query(&w_10, &static_mod2, &split_inputs[..=i]));
    }
    assert_eq!(out_split, run_z3_batch("LIA", &z3_split_q));
}

#[test]
fn test6_long_stream_50k_parity_and_bounded_memory() {
    const N: usize = 50_000;
    const WINDOW_UNITS: usize = 32;
    let iv_0_w = Interval::closed(ExactRat::zero(), ExactRat::from_i64(WINDOW_UNITS as i64));
    let iv_open_w = Interval {
        left: ExactRat::from_i64(2),
        right: RightBound::Finite(ExactRat::from_i64(WINDOW_UNITS as i64)),
        left_open: true,
        right_open: false, // (2, 32]
    };
    let cu = UpperBound::Finite {
        val: ExactRat::from_i64(25),
        strict: false,
    };
    let w_rat = ExactRat::from_i64(WINDOW_UNITS as i64);

    let mut rng = Lcg(0xCAFE_BABE_9876_5432);
    let mut mon_1a = OneSidedSharedSinceDeque::new(iv_0_w.clone(), Some(cu.clone()));
    let mut mon_1b_0 = TwoSidedSharedSince::new(iv_0_w.clone());
    let mut mon_1b_open = TwoSidedSharedSince::new(iv_open_w.clone());
    let mut mon_lia = LiaHellyDeque::with_static_congr(
        w_rat.clone(),
        &ExactInt::from_i64(2),
        &ExactInt::zero(),
    );

    let mut win_shared: VecDeque<SharedSinceInput> = VecDeque::with_capacity(64);
    let mut win_lia: VecDeque<LiaHellyContribution> = VecDeque::with_capacity(64);
    let mut t = ExactRat::zero();

    let mut max_window_events = 0usize;
    let mut max_1a_len = 0usize;
    let mut max_1b0_len = 0usize;
    let mut max_1bo_len = 0usize;
    let mut max_lia_len = 0usize;

    for step in 0..N {
        if step > 0 && rng.gen_bool(2, 3) {
            t = t.add(&ExactRat::one());
        }
        let cutoff = t.sub(&w_rat);

        let e = SharedSinceInput {
            ts: t.clone(),
            alpha_guard: rng.gen_bool(19, 20),
            alpha_lo: if rng.gen_bool(1, 2) {
                Some(LowerBound::Finite {
                    val: ExactRat::from_i64(rng.gen_range(-10, 15)),
                    strict: rng.gen_bool(1, 4),
                })
            } else {
                None
            },
            alpha_hi: if rng.gen_bool(1, 2) {
                Some(UpperBound::Finite {
                    val: ExactRat::from_i64(rng.gen_range(5, 30)),
                    strict: rng.gen_bool(1, 4),
                })
            } else {
                None
            },
            beta_guard: rng.gen_bool(2, 5),
            beta_lo: if rng.gen_bool(2, 3) {
                Some(LowerBound::Finite {
                    val: ExactRat::from_i64(rng.gen_range(-8, 18)),
                    strict: rng.gen_bool(1, 4),
                })
            } else {
                None
            },
            beta_hi: if rng.gen_bool(2, 3) {
                Some(UpperBound::Finite {
                    val: ExactRat::from_i64(rng.gen_range(2, 28)),
                    strict: rng.gen_bool(1, 4),
                })
            } else {
                None
            },
        };
        let e_1a = OneSidedLowerInput::new(
            e.ts.clone(),
            e.alpha_guard,
            e.alpha_lo.clone(),
            e.beta_guard,
            e.beta_lo.clone(),
        );
        let e_1a_shared = SharedSinceInput {
            alpha_hi: None,
            beta_hi: None,
            ..e.clone()
        };

        // Keep only events inside [now - WINDOW_UNITS, now] for sliding-window reference oracle
        while win_shared.front().is_some_and(|x| x.ts.lt_rat(&cutoff)) {
            win_shared.pop_front();
        }
        win_shared.push_back(e.clone());
        let window_events = win_shared.len();
        max_window_events = max_window_events.max(window_events);

        let win_slice: Vec<SharedSinceInput> = win_shared.iter().cloned().collect();
        let win_1a_slice: Vec<SharedSinceInput> = win_slice
            .iter()
            .map(|x| SharedSinceInput {
                alpha_hi: None,
                beta_hi: None,
                ..x.clone()
            })
            .collect();

        let _ = &e_1a_shared;
        let got_1a = mon_1a.step(&e_1a);
        let exp_1a = shared_since_ref_eval(&iv_0_w, &win_1a_slice, Some(&cu));
        assert_eq!(got_1a, exp_1a, "50k 1A mismatch at step {step}");

        let got_1b_0 = mon_1b_0.step(&e);
        let exp_1b_0 = shared_since_ref_eval(&iv_0_w, &win_slice, None);
        assert_eq!(got_1b_0, exp_1b_0, "50k 1B [0,W] mismatch at step {step}");

        let got_1b_o = mon_1b_open.step(&e);
        let exp_1b_o = shared_since_ref_eval(&iv_open_w, &win_slice, None);
        assert_eq!(got_1b_o, exp_1b_o, "50k 1B (2,W] mismatch at step {step}");

        assert!(
            mon_1a.active_len() <= window_events,
            "1A leaked at step {step}: {} > {window_events}",
            mon_1a.active_len()
        );
        assert!(
            mon_1b_0.active_len() <= window_events,
            "1B [0,W] leaked at step {step}: {} > {window_events}",
            mon_1b_0.active_len()
        );
        assert!(
            mon_1b_open.active_len() <= window_events,
            "1B (2,W] leaked at step {step}: {} > {window_events}",
            mon_1b_open.active_len()
        );
        assert!(
            mon_1b_0.heap_len() <= 6 * window_events.max(64),
            "1B [0,W] heap grew unbounded at step {step}: {}",
            mon_1b_0.heap_len()
        );
        assert!(
            mon_1b_open.heap_len() <= 6 * window_events.max(64),
            "1B (2,W] heap grew unbounded at step {step}: {}",
            mon_1b_open.heap_len()
        );

        max_1a_len = max_1a_len.max(mon_1a.active_len());
        max_1b0_len = max_1b0_len.max(mon_1b_0.active_len());
        max_1bo_len = max_1bo_len.max(mon_1b_open.active_len());

        // LIA 50k stream with dynamic CongrSwagDeque + exclusions
        let lc = LiaHellyContribution::new(
            t.clone(),
            rng.gen_bool(19, 20),
            if rng.gen_bool(1, 2) {
                Some(ExactInt::from_i64(rng.gen_range(-10, 6)))
            } else {
                None
            },
            if rng.gen_bool(1, 2) {
                Some(ExactInt::from_i64(rng.gen_range(2, 20)))
            } else {
                None
            },
            if rng.gen_bool(1, 6) {
                Some((
                    if rng.gen_bool(1, 2) { 3 } else { 4 },
                    ExactInt::from_i64(rng.gen_range(0, 3)),
                ))
            } else {
                None
            },
            if rng.gen_bool(1, 3) {
                Some(ExactInt::from_i64(rng.gen_range(-4, 12)))
            } else {
                None
            },
        );
        while win_lia.front().is_some_and(|x| x.ts.lt_rat(&cutoff)) {
            win_lia.pop_front();
        }
        win_lia.push_back(lc.clone());
        let lia_slice: Vec<LiaHellyContribution> = win_lia.iter().cloned().collect();
        let got_lia = mon_lia.step(&lc);
        let exp_lia = lia_window_ref(
            &w_rat,
            &CrtState::Mod {
                modulus: ExactInt::from_i64(2),
                rem: ExactInt::zero(),
            },
            &lia_slice,
        );
        assert_eq!(got_lia, exp_lia, "50k LiaHellyDeque mismatch at step {step}");
        assert!(
            mon_lia.active_len() <= window_events,
            "LiaHellyDeque leaked at step {step}: {} > {window_events}",
            mon_lia.active_len()
        );
        max_lia_len = max_lia_len.max(mon_lia.active_len());
    }

    assert!(max_1a_len <= max_window_events);
    assert!(max_1b0_len <= max_window_events);
    assert!(max_1bo_len <= max_window_events);
    assert!(max_lia_len <= max_window_events);
}

#[test]
fn test7_finding5_one_sided_rejection_and_upper_symmetry() {
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));

    // 1. Inverted beta interval [1, 0] (reviewer's Finding #5 counterexample!) MUST be rejected!
    let inverted_beta = SharedSinceInput {
        ts: ExactRat::zero(),
        alpha_guard: true,
        alpha_lo: None,
        alpha_hi: None,
        beta_guard: true,
        beta_lo: Some(LowerBound::Finite {
            val: ExactRat::from_i64(1),
            strict: false,
        }),
        beta_hi: Some(UpperBound::Finite {
            val: ExactRat::from_i64(0),
            strict: false,
        }),
    };
    assert_eq!(
        OneSidedLowerInput::try_from(&inverted_beta),
        Err(OneSidedInputError::InvertedBetaInterval)
    );
    let mut mon_1a = OneSidedSharedSinceDeque::new(iv.clone(), None);
    assert_eq!(
        mon_1a.try_step_shared(&inverted_beta),
        Err(OneSidedInputError::InvertedBetaInterval)
    );
    assert_eq!(mon_1a.active_len(), 0);

    // 2. Inverted alpha interval [1, 0] and finite upper bounds rejected cleanly without mutating state.
    let inverted_alpha = SharedSinceInput {
        ts: ExactRat::from_i64(1),
        alpha_guard: true,
        alpha_lo: Some(LowerBound::Finite {
            val: ExactRat::from_i64(1),
            strict: false,
        }),
        alpha_hi: Some(UpperBound::Finite {
            val: ExactRat::from_i64(0),
            strict: false,
        }),
        beta_guard: true,
        beta_lo: None,
        beta_hi: None,
    };
    assert_eq!(
        mon_1a.try_step_shared(&inverted_alpha),
        Err(OneSidedInputError::InvertedAlphaInterval)
    );

    let valid_lower = SharedSinceInput {
        ts: ExactRat::from_i64(2),
        alpha_guard: true,
        alpha_lo: Some(LowerBound::Finite {
            val: ExactRat::from_i64(3),
            strict: false,
        }),
        alpha_hi: None,
        beta_guard: true,
        beta_lo: Some(LowerBound::Finite {
            val: ExactRat::from_i64(5),
            strict: false,
        }),
        beta_hi: Some(UpperBound::PosInf),
    };
    assert_eq!(mon_1a.try_step_shared(&valid_lower), Ok(true));
    let snapshot_before_err = mon_1a.clone();

    let finite_alpha_upper = SharedSinceInput {
        ts: ExactRat::from_i64(3),
        alpha_guard: true,
        alpha_lo: Some(LowerBound::Finite {
            val: ExactRat::from_i64(1),
            strict: false,
        }),
        alpha_hi: Some(UpperBound::Finite {
            val: ExactRat::from_i64(10),
            strict: false,
        }),
        beta_guard: false,
        beta_lo: None,
        beta_hi: None,
    };
    assert_eq!(
        mon_1a.try_step_shared(&finite_alpha_upper),
        Err(OneSidedInputError::AlphaFiniteUpper)
    );
    assert_eq!(mon_1a, snapshot_before_err);

    let finite_beta_upper = SharedSinceInput {
        ts: ExactRat::from_i64(3),
        alpha_guard: true,
        alpha_lo: None,
        alpha_hi: None,
        beta_guard: true,
        beta_lo: Some(LowerBound::Finite {
            val: ExactRat::from_i64(2),
            strict: false,
        }),
        beta_hi: Some(UpperBound::Finite {
            val: ExactRat::from_i64(4),
            strict: true,
        }),
    };
    assert_eq!(
        mon_1a.try_step_shared(&finite_beta_upper),
        Err(OneSidedInputError::BetaFiniteUpper)
    );
    assert_eq!(mon_1a, snapshot_before_err);

    // 3. Symmetric OneSidedUpperSharedSinceDeque rejects finite lower bounds & inverted intervals,
    // and achieves exact parity against TwoSidedSharedSince on randomized upper-only streams.
    assert_eq!(
        OneSidedUpperInput::try_from(&inverted_beta),
        Err(OneSidedInputError::InvertedBetaInterval)
    );
    assert_eq!(
        OneSidedUpperInput::try_from(&valid_lower),
        Err(OneSidedInputError::AlphaFiniteLower)
    );

    let const_lower = LowerBound::Finite {
        val: ExactRat::from_i64(-3),
        strict: false,
    };
    let mut mon_upper = OneSidedUpperSharedSinceDeque::new(iv.clone(), Some(const_lower.clone()));
    let mut mon_2s = TwoSidedSharedSince::new(iv.clone());
    assert_eq!(
        mon_upper.try_step_shared(&valid_lower),
        Err(OneSidedInputError::AlphaFiniteLower)
    );

    let mut rng = Lcg(0x1357_2468_ABCD_EF01);
    let mut t = ExactRat::zero();
    for step in 0..200 {
        if step > 0 && rng.gen_bool(2, 3) {
            t = t.add(&ExactRat::from_i64(rng.gen_range(0, 3)));
        }
        let alpha_hi = if rng.gen_bool(2, 3) {
            Some(UpperBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(-6, 8)),
                strict: rng.gen_bool(1, 3),
            })
        } else {
            None
        };
        let beta_hi = if rng.gen_bool(2, 3) {
            Some(UpperBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(-6, 8)),
                strict: rng.gen_bool(1, 3),
            })
        } else {
            None
        };
        let up_in = OneSidedUpperInput::new(
            t.clone(),
            rng.gen_bool(5, 6),
            alpha_hi.clone(),
            rng.gen_bool(1, 2),
            beta_hi.clone(),
        );
        // Simulate global const_lower on TwoSidedSharedSince by folding `alpha_lo >= -3, beta_lo >= -3`.
        let two_in = SharedSinceInput {
            ts: t.clone(),
            alpha_guard: up_in.alpha_guard,
            alpha_lo: Some(const_lower.clone()),
            alpha_hi,
            beta_guard: up_in.beta_guard,
            beta_lo: Some(const_lower.clone()),
            beta_hi,
        };
        let got_up = mon_upper.step(&up_in);
        let got_2s = mon_2s.step(&two_in);
        assert_eq!(got_up, got_2s, "OneSidedUpper vs TwoSided mismatch at step {step}");
    }
}

#[test]
fn test8_finding7_two_sided_burst_shrink_and_rebase() {
    // 1. 10,000-event tied burst followed by expiry past window: allocated_capacity() must drop!
    let iv_delayed = Interval {
        left: ExactRat::from_i64(1),
        right: RightBound::Finite(ExactRat::from_i64(10)),
        left_open: false,
        right_open: false,
    };
    let mut mon = TwoSidedSharedSince::new(iv_delayed.clone());
    for k in 0..10_000i64 {
        let ev = SharedSinceInput {
            ts: ExactRat::zero(),
            alpha_guard: true,
            alpha_lo: None,
            alpha_hi: None,
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite {
                val: ExactRat::from_i64(k % 50),
                strict: false,
            }),
            beta_hi: Some(UpperBound::Finite {
                val: ExactRat::from_i64((k % 50) + 20),
                strict: false,
            }),
        };
        assert!(!mon.step(&ev));
    }
    let peak_cap = mon.allocated_capacity();
    assert!(peak_cap >= 40_000, "unexpected low peak capacity {peak_cap}");

    // Jump past window with empty alpha and false beta -> all queues clear, IDs zero-reset, capacity shrinks!
    let empty_jump = SharedSinceInput {
        ts: ExactRat::from_i64(50),
        alpha_guard: false,
        alpha_lo: None,
        alpha_hi: None,
        beta_guard: false,
        beta_lo: None,
        beta_hi: None,
    };
    assert!(!mon.step(&empty_jump));
    assert_eq!(mon.active_len(), 0);
    assert_eq!(mon.step_id(), 0);
    assert_eq!(mon.base_id(), 0);
    let after_cap = mon.allocated_capacity();
    assert!(
        after_cap <= 6 * 256,
        "after-expiry allocated_capacity {after_cap} exceeded hysteresis bound (peak {peak_cap})"
    );
    assert!(after_cap * 10 < peak_cap, "after_cap {after_cap} did not drop relative to peak {peak_cap}");

    // Also test burst expiration under alpha_guard == true leaving 1 surviving anchor.
    let mut mon_survive = TwoSidedSharedSince::new(iv_delayed);
    for _ in 0..10_000 {
        let ev = SharedSinceInput {
            ts: ExactRat::zero(),
            alpha_guard: true,
            alpha_lo: None,
            alpha_hi: None,
            beta_guard: true,
            beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(0), strict: false }),
            beta_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(10), strict: false }),
        };
        let _ = mon_survive.step(&ev);
    }
    let peak_surv = mon_survive.allocated_capacity();
    assert!(peak_surv >= 40_000);
    let jump_keep_one = SharedSinceInput {
        ts: ExactRat::from_i64(50),
        alpha_guard: true,
        alpha_lo: None,
        alpha_hi: None,
        beta_guard: true,
        beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(2), strict: false }),
        beta_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(8), strict: false }),
    };
    assert!(!mon_survive.step(&jump_keep_one));
    assert_eq!(mon_survive.active_len(), 1);
    assert!(mon_survive.allocated_capacity() <= 6 * 256);

    // 2. High-water ID rebase maintains exact parity across 1,500 sliding events.
    let iv_slide = Interval {
        left: ExactRat::from_i64(1),
        right: RightBound::Finite(ExactRat::from_i64(12)),
        left_open: true,
        right_open: false,
    };
    let mut mon_ref = TwoSidedSharedSince::new(iv_slide.clone());
    let mut mon_rebased = TwoSidedSharedSince::with_id_high_water(iv_slide, 16);
    let mut rng = Lcg(0x9E37_79B9_7F4A_7C15);
    let mut ts = ExactRat::zero();
    for step in 0..1_500 {
        if step > 0 && rng.gen_bool(3, 5) {
            ts = ts.add(&ExactRat::from_i64(rng.gen_range(1, 3)));
        }
        let ev = SharedSinceInput {
            ts: ts.clone(),
            alpha_guard: rng.gen_bool(9, 10),
            alpha_lo: if rng.gen_bool(1, 2) {
                Some(LowerBound::Finite {
                    val: ExactRat::from_i64(rng.gen_range(-5, 6)),
                    strict: rng.gen_bool(1, 3),
                })
            } else {
                None
            },
            alpha_hi: if rng.gen_bool(1, 2) {
                Some(UpperBound::Finite {
                    val: ExactRat::from_i64(rng.gen_range(4, 15)),
                    strict: rng.gen_bool(1, 3),
                })
            } else {
                None
            },
            beta_guard: rng.gen_bool(1, 2),
            beta_lo: Some(LowerBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(-4, 8)),
                strict: rng.gen_bool(1, 4),
            }),
            beta_hi: Some(UpperBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(2, 16)),
                strict: rng.gen_bool(1, 4),
            }),
        };
        let r1 = mon_ref.step(&ev);
        let r2 = mon_rebased.step(&ev);
        assert_eq!(r1, r2, "rebased TwoSidedSharedSince mismatch at step {step}");
    }
    assert!(mon_rebased.rebase_count() > 0, "expected repeated rebases with high_water=16");

    // 3. Explicit test near usize::MAX: normal rebase pulls IDs down; pinned non-empty overflow returns Err.
    let iv_open = Interval::closed(ExactRat::zero(), ExactRat::from_i64(10));
    let mut mon_max_rebase = TwoSidedSharedSince::new(iv_open.clone());
    let anchor_0 = SharedSinceInput {
        ts: ExactRat::zero(),
        alpha_guard: true,
        alpha_lo: None,
        alpha_hi: None,
        beta_guard: true,
        beta_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(0), strict: false }),
        beta_hi: Some(UpperBound::Finite { val: ExactRat::from_i64(10), strict: false }),
    };
    assert!(mon_max_rebase.step(&anchor_0));
    let anchor_1 = SharedSinceInput {
        ts: ExactRat::from_i64(1),
        ..anchor_0.clone()
    };
    assert!(mon_max_rebase.step(&anchor_1));
    // Jump past anchor_0 (at ts=11, anchor_0 expires, anchor_1 survives with shifted IDs) -> base_id=1.
    let expire_0 = SharedSinceInput {
        ts: ExactRat::from_i64(11),
        alpha_guard: true,
        alpha_lo: None,
        alpha_hi: None,
        beta_guard: false,
        beta_lo: None,
        beta_hi: None,
    };
    assert!(mon_max_rebase.step(&expire_0));
    // Trigger rebase directly by lowering high-water to current step_id (dense compression `1 -> 0`, `+1 -> 2`).
    mon_max_rebase.set_id_high_water(mon_max_rebase.step_id());
    assert!(mon_max_rebase.try_step_in_place(&expire_0).expect("rebase ok"));
    assert_eq!(mon_max_rebase.base_id(), 0);
    assert!(mon_max_rebase.step_id() <= 3);
    assert_eq!(mon_max_rebase.rebase_count(), 1);

    // 4. Live slot at step 0 with low id_high_water on tied timestamps + gaps compresses densely
    //    without pinning shift=0 and without panicking on EITHER `try_step_in_place` or `step_in_place`!
    let mut mon_pinned_try = TwoSidedSharedSince::with_id_high_water(iv_open.clone(), 8);
    let mut mon_pinned_step = TwoSidedSharedSince::with_id_high_water(iv_open.clone(), 8);
    assert!(mon_pinned_try.step(&anchor_0));
    assert!(mon_pinned_step.step(&anchor_0));
    for round in 0..80i64 {
        let ev = if round % 3 == 0 {
            SharedSinceInput {
                ts: ExactRat::zero(),
                alpha_guard: true,
                alpha_lo: Some(LowerBound::Finite {
                    val: ExactRat::from_i64(-(round % 5)),
                    strict: false,
                }),
                alpha_hi: Some(UpperBound::Finite {
                    val: ExactRat::from_i64(20),
                    strict: false,
                }),
                beta_guard: true,
                beta_lo: Some(LowerBound::Finite {
                    val: ExactRat::from_i64(30),
                    strict: false,
                }),
                beta_hi: Some(UpperBound::Finite {
                    val: ExactRat::from_i64(40),
                    strict: false,
                }),
            }
        } else {
            SharedSinceInput {
                ts: ExactRat::zero(),
                alpha_guard: true,
                alpha_lo: Some(LowerBound::Finite {
                    val: ExactRat::from_i64(0),
                    strict: false,
                }),
                alpha_hi: Some(UpperBound::Finite {
                    val: ExactRat::from_i64(15),
                    strict: false,
                }),
                beta_guard: false,
                beta_lo: None,
                beta_hi: None,
            }
        };
        assert_eq!(
            mon_pinned_try.try_step_in_place(&ev).expect("dense rebase must not overflow"),
            mon_pinned_step.step_in_place(&ev)
        );
        assert!(
            mon_pinned_try.step_id() <= 8,
            "live slot 0 pinned step_id above high_water: {}",
            mon_pinned_try.step_id()
        );
        assert!(mon_pinned_step.step_id() <= 8);
    }
    assert!(mon_pinned_try.rebase_count() > 0);
    assert!(mon_pinned_step.rebase_count() > 0);

    // 5. At `usize::MAX` with live slot 0: BOTH `try_step_in_place` and ordinary `step_in_place` /
    //    `OnlineStepMonitor::step` avoid premature overflow/panic (including when Step 4 expires slot 0!).
    let follow = SharedSinceInput {
        ts: ExactRat::zero(),
        alpha_guard: true,
        alpha_lo: Some(LowerBound::Finite { val: ExactRat::from_i64(2), strict: false }),
        alpha_hi: None,
        beta_guard: false,
        beta_lo: None,
        beta_hi: None,
    };
    let mut mon_max_try = TwoSidedSharedSince::with_id_high_water(iv_open.clone(), usize::MAX);
    assert!(mon_max_try.step(&anchor_0));
    assert!(mon_max_try.test_set_step_id_with_anchored_slot0(usize::MAX));
    let r: Result<bool, TwoSidedStepError> = mon_max_try.try_step_in_place(&follow);
    assert!(r.expect("dense rebase recovers from usize::MAX"));
    assert_eq!(mon_max_try.step_id(), 2);
    assert_eq!(mon_max_try.rebase_count(), 1);

    let mut mon_max_ord = TwoSidedSharedSince::with_id_high_water(iv_open.clone(), usize::MAX);
    assert!(mon_max_ord.step(&anchor_0));
    assert!(mon_max_ord.test_set_step_id_with_anchored_slot0(usize::MAX));
    assert!(OnlineStepMonitor::step(&mut mon_max_ord, &follow));
    assert_eq!(mon_max_ord.step_id(), 2);

    let mut mon_max_expire = TwoSidedSharedSince::with_id_high_water(iv_open, usize::MAX);
    assert!(mon_max_expire.step(&anchor_0));
    assert!(mon_max_expire.test_set_step_id_with_anchored_slot0(usize::MAX));
    assert!(!mon_max_expire.try_step_in_place(&expire_0).expect("Step 4 expiry resets cleanly"));
    assert_eq!(mon_max_expire.step_id(), 0);
}

#[test]
fn test9_finding8_swag_monotone_and_expire_suffix() {
    let mut swag = CongrSwagDeque::new();
    let m2_0 = CrtState::from_mod(&ExactInt::from_i64(2), &ExactInt::from_i64(0));
    let m3_1 = CrtState::from_mod(&ExactInt::from_i64(3), &ExactInt::from_i64(1));
    let m5_4 = CrtState::from_mod(&ExactInt::from_i64(5), &ExactInt::from_i64(4));

    assert!(swag.try_push(ExactRat::from_i64(10), m2_0.clone()).is_ok());
    // Regression timestamp `0 < 10` is explicitly rejected without mutating the queue!
    assert!(swag.try_push(ExactRat::from_i64(0), m3_1.clone()).is_err());
    assert_eq!(swag.len(), 1);
    assert_eq!(swag.current(), m2_0);

    swag.clear();
    assert!(swag.try_push(ExactRat::from_i64(0), m2_0).is_ok());
    assert!(swag.try_push(ExactRat::from_i64(5), m3_1).is_ok());
    assert!(swag.try_push(ExactRat::from_i64(10), m5_4.clone()).is_ok());
    // Combine {0 mod 2, 1 mod 3, 4 mod 5} = 4 mod 30
    assert_eq!(
        swag.current(),
        CrtState::Mod {
            modulus: ExactInt::from_i64(30),
            rem: ExactInt::from_i64(4),
        }
    );

    // Expire `< 5`: exact surviving suffix is {(5, 1 mod 3), (10, 4 mod 5)} -> 4 mod 15.
    swag.expire(&ExactRat::from_i64(5));
    assert_eq!(swag.len(), 2);
    assert_eq!(
        swag.current(),
        CrtState::Mod {
            modulus: ExactInt::from_i64(15),
            rem: ExactInt::from_i64(4),
        }
    );

    // Expire `< 10`: exact surviving suffix is {(10, 4 mod 5)}.
    swag.expire(&ExactRat::from_i64(10));
    assert_eq!(swag.len(), 1);
    assert_eq!(swag.current(), m5_4);

    // Expire `< 11`: empty suffix -> CrtState::Any.
    swag.expire(&ExactRat::from_i64(11));
    assert!(swag.is_empty());
    assert_eq!(swag.current(), CrtState::Any);
}

#[test]
fn test10_finding4_online_router_multi_row_switch_and_hull_trap() {
    // 1. Reviewer's Finding #4 counterexample:
    //    exists x. ((exists y in adom. A(y) /\ x = y) S_{[0, 5]} (exists y in adom. R(y) /\ x = y))
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let lhs_eq = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "A".to_string(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(1),
            Poly::var(0),
        ))),
    )));
    let rhs_eq = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "R".to_string(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(1),
            Poly::var(0),
        ))),
    )));
    let formula = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv.clone(),
        Box::new(lhs_eq),
        Box::new(rhs_eq),
    )));

    assert_eq!(classify_lra_online(&formula), OnlineLraClass::GeneralFallback);
    let plan = compile_lra(&formula).expect("compile_lra succeeds");
    let mut mon = compile_online_lra(&formula).expect("compile_online_lra succeeds");
    assert_eq!(mon.initial_route(), OnlineLraRoute::DynamicSharedSince);
    assert!(!mon.in_fallback());

    let mut snaps = Vec::new();
    let mut ts_list = Vec::new();

    // Step 0 (ts=0): convex single row R={0}, A={}
    let mut s0 = Snapshot::new();
    s0.insert("R", vec![vec![ExactRat::zero()]]);
    ts_list.push(ExactRat::zero());
    snaps.push(s0.clone());
    let g0 = mon.step(ExactRat::zero(), s0).unwrap();
    assert!(!mon.in_fallback());

    // Step 1 (ts=1): convex single row R={}, A={0}
    let mut s1 = Snapshot::new();
    s1.insert("A", vec![vec![ExactRat::zero()]]);
    ts_list.push(ExactRat::from_i64(1));
    snaps.push(s1.clone());
    let g1 = mon.step(ExactRat::from_i64(1), s1).unwrap();
    assert!(!mon.in_fallback());

    // Step 2 (ts=2): DISCONNECTED R={0, 2}, A={} -> dynamically switches to CTRAPlan fallback!
    let mut s2 = Snapshot::new();
    s2.insert(
        "R",
        vec![vec![ExactRat::zero()], vec![ExactRat::from_i64(2)]],
    );
    ts_list.push(ExactRat::from_i64(2));
    snaps.push(s2.clone());
    let g2 = mon.step(ExactRat::from_i64(2), s2).unwrap();
    assert!(mon.in_fallback(), "R={{0, 2}} must trigger CTRAPlan fallback");

    // Step 3 (ts=3): R={}, A={1} (x = 1 does NOT witness {0, 2}!) -> MUST be false!
    let mut s3 = Snapshot::new();
    s3.insert("A", vec![vec![ExactRat::from_i64(1)]]);
    ts_list.push(ExactRat::from_i64(3));
    snaps.push(s3.clone());
    let g3 = mon.step(ExactRat::from_i64(3), s3).unwrap();
    assert!(!g3, "no interval hull false positive on {{0, 2}} followed by x = 1");

    // Step 4 (ts=4): R={3}, A={3} (convex again) -> matches CTRAPlan after window shift too!
    let mut s4 = Snapshot::new();
    s4.insert("R", vec![vec![ExactRat::from_i64(3)]]);
    s4.insert("A", vec![vec![ExactRat::from_i64(3)]]);
    ts_list.push(ExactRat::from_i64(4));
    snaps.push(s4.clone());
    let g4 = mon.step(ExactRat::from_i64(4), s4).unwrap();

    // Step 5 (ts=12): window jumps past earlier events; stays consistent with full CTRAPlan.
    let mut s5 = Snapshot::new();
    s5.insert("R", vec![vec![ExactRat::from_i64(9)]]);
    s5.insert("A", vec![vec![ExactRat::from_i64(10)]]);
    ts_list.push(ExactRat::from_i64(12));
    snaps.push(s5.clone());
    let g5 = mon.step(ExactRat::from_i64(12), s5).unwrap();

    let full_trace = IndexedTrace::try_new(ts_list, snaps, 0).unwrap();
    let got_all = [g0, g1, g2, g3, g4, g5];
    for (idx, &got) in got_all.iter().enumerate() {
        let exp = eval_plan(&plan, &full_trace, idx, &[]);
        assert_eq!(got, exp, "multi-row switch mismatch vs CTRAPlan at step {idx}");
    }

    // 2. Convex multi-row union (`R={0,1}` interval touching/contained) stays in fast path until gap!
    //    beta(x) = ExAdom(ExAdom(Seg(1, 0) /\ x >= y_1 /\ x <= y_0))
    //    alpha(x) = ExAdom(ExAdom(SegA(1, 0) /\ x > y_1 /\ x < y_0))  (strict open boundaries too!)
    let alpha_seg = CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
        CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "SegA".to_string(),
                args: vec![1, 0],
            }),
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Gt,
                    Poly::var(2),
                    Poly::var(1),
                ))),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Lt,
                    Poly::var(2),
                    Poly::var(0),
                ))),
            )),
        ),
    ))));
    let beta_seg = CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
        CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "SegB".to_string(),
                args: vec![1, 0],
            }),
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Ge,
                    Poly::var(2),
                    Poly::var(1),
                ))),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Le,
                    Poly::var(2),
                    Poly::var(0),
                ))),
            )),
        ),
    ))));
    let seg_formula = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv,
        Box::new(alpha_seg),
        Box::new(beta_seg),
    )));
    let seg_plan = compile_lra(&seg_formula).unwrap();
    let mut seg_mon = compile_online_lra(&seg_formula).unwrap();
    assert_eq!(seg_mon.initial_route(), OnlineLraRoute::DynamicSharedSince);

    let mut seg_ts = Vec::new();
    let mut seg_snaps = Vec::new();
    // Step 0 (ts=0): SegB = {[0, 1]} (convex single row)
    let mut ss0 = Snapshot::new();
    ss0.insert("SegB", vec![vec![ExactRat::zero(), ExactRat::one()]]);
    // Step 1 (ts=1): SegB = {[0, 1], [1, 2]} (adjacent touching -> convex [0, 2]), SegA = {(0, 2)}
    let mut ss1 = Snapshot::new();
    ss1.insert(
        "SegB",
        vec![
            vec![ExactRat::zero(), ExactRat::one()],
            vec![ExactRat::one(), ExactRat::from_i64(2)],
        ],
    );
    ss1.insert("SegA", vec![vec![ExactRat::zero(), ExactRat::from_i64(2)]]);
    // Step 2 (ts=2): SegA = {(0, 3), (1, 2)} (contained -> convex (0, 3))
    let mut ss2 = Snapshot::new();
    ss2.insert(
        "SegA",
        vec![
            vec![ExactRat::zero(), ExactRat::from_i64(3)],
            vec![ExactRat::one(), ExactRat::from_i64(2)],
        ],
    );
    // Step 3 (ts=3): SegA = {(0, 1), (1, 2)} -> OPEN GAP AT 1! Disconnected -> triggers fallback!
    let mut ss3 = Snapshot::new();
    ss3.insert(
        "SegA",
        vec![
            vec![ExactRat::zero(), ExactRat::one()],
            vec![ExactRat::one(), ExactRat::from_i64(2)],
        ],
    );
    // Step 4 (ts=4): SegB = {[1, 1]}, SegA = {(0, 2)}
    let mut ss4 = Snapshot::new();
    ss4.insert("SegB", vec![vec![ExactRat::one(), ExactRat::one()]]);
    ss4.insert("SegA", vec![vec![ExactRat::zero(), ExactRat::from_i64(2)]]);

    for (idx, snap) in [ss0, ss1, ss2, ss3, ss4].into_iter().enumerate() {
        let t = ExactRat::from_i64(idx as i64);
        seg_ts.push(t.clone());
        seg_snaps.push(snap.clone());
        let got = seg_mon.step(t, snap).unwrap();
        if idx < 3 {
            assert!(!seg_mon.in_fallback(), "convex multi-row at step {idx} must stay on fast path");
        } else {
            assert!(seg_mon.in_fallback(), "open-gap split at step {idx} must trigger CTRAPlan fallback");
        }
        let tr = IndexedTrace::try_new(seg_ts.clone(), seg_snaps.clone(), 0).unwrap();
        let exp = eval_plan(&seg_plan, &tr, idx, &[]);
        assert_eq!(got, exp, "Seg multi-row mismatch at step {idx}");
    }
}

#[test]
fn test11_finding4_online_router_q_cross_since_and_all_lra_routes() {
    // 1. Exact q_cross_since.json formula shape routed through `compile_online_lra`
    //    with randomized multi-row Action & Auth snapshots (including disconnected Auth intervals).
    let iv_10 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(10));
    let q_cross = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv_10.clone(),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "Action".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ge,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            CoreFormula::Conj(
                Box::new(CoreFormula::Rel {
                    rel: "Auth".to_string(),
                    args: vec![1, 0],
                }),
                Box::new(CoreFormula::Conj(
                    Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Ge,
                        Poly::var(2),
                        Poly::var(1),
                    ))),
                    Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Le,
                        Poly::var(2),
                        Poly::var(0),
                    ))),
                )),
            ),
        ))))),
    )));

    let plan = compile_lra(&q_cross).expect("compile q_cross");
    let mut mon = compile_online_lra(&q_cross).expect("compile_online_lra q_cross");
    assert_eq!(mon.initial_route(), OnlineLraRoute::DynamicSharedSince);
    assert!(!mon.in_fallback());

    let mut rng = Lcg(0xDEAD_BEEF_1234_5678);
    let mut t = ExactRat::zero();
    let mut ts_list = Vec::new();
    let mut snaps = Vec::new();
    for step in 0..120 {
        if step > 0 {
            let dt = match rng.gen_range(0, 3) {
                0 => ExactRat::zero(),
                1 => ExactRat::from_i64(1),
                _ => ExactRat::from_i64(3),
            };
            t = t.add(&dt);
        }
        let mut snap = Snapshot::new();
        let n_act = rng.gen_range(0, 3) as usize;
        if n_act > 0 {
            let rows: Vec<Vec<ExactRat>> = (0..n_act)
                .map(|_| vec![ExactRat::from_i64(rng.gen_range(-5, 6))])
                .collect();
            snap.insert("Action", rows);
        }
        let n_auth = rng.gen_range(0, 4) as usize;
        if n_auth > 0 {
            let rows: Vec<Vec<ExactRat>> = (0..n_auth)
                .map(|_| {
                    let lo = ExactRat::from_i64(rng.gen_range(-4, 6));
                    let hi = ExactRat::from_i64(rng.gen_range(-2, 8));
                    vec![lo, hi]
                })
                .collect();
            snap.insert("Auth", rows);
        }
        ts_list.push(t.clone());
        snaps.push(snap.clone());
        let got = mon.step(t.clone(), snap).unwrap();
        let tr = IndexedTrace::try_new(ts_list.clone(), snaps.clone(), 0).unwrap();
        let exp = eval_plan(&plan, &tr, step, &[]);
        assert_eq!(got, exp, "q_cross_since compile_online_lra mismatch at step {step}");
    }
    assert!(mon.in_fallback(), "expected multi-row disconnected Auth intervals to trigger fallback");

    // 2. Verify OneSidedLower, OneSidedUpper, PropSinceZeroIn, PropSinceGeneral, and LraHellyWindow routes!
    let lower_only_f = CoreFormula::ExR(Box::new(CoreFormula::Since(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(4)),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "A".to_string(), args: vec![] }),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Ge, Poly::var(0), Poly::constant(ExactRat::from_i64(2))))),
        )),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "B".to_string(), args: vec![] }),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Gt, Poly::var(0), Poly::constant(ExactRat::from_i64(5))))),
        )),
    )));
    let upper_only_f = CoreFormula::ExR(Box::new(CoreFormula::Since(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(4)),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "A".to_string(), args: vec![] }),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Le, Poly::var(0), Poly::constant(ExactRat::from_i64(6))))),
        )),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "B".to_string(), args: vec![] }),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Lt, Poly::var(0), Poly::constant(ExactRat::from_i64(4))))),
        )),
    )));
    let prop_zero_in = CoreFormula::Since(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(3)),
        Box::new(CoreFormula::Rel { rel: "A".to_string(), args: vec![] }),
        Box::new(CoreFormula::Rel { rel: "B".to_string(), args: vec![] }),
    );
    let prop_general = CoreFormula::Since(
        Interval {
            left: ExactRat::one(),
            right: RightBound::Finite(ExactRat::from_i64(4)),
            left_open: false,
            right_open: true,
        },
        Box::new(CoreFormula::Rel { rel: "A".to_string(), args: vec![] }),
        Box::new(CoreFormula::Rel { rel: "B".to_string(), args: vec![] }),
    );

    let mut m_lo = compile_online_lra(&lower_only_f).unwrap();
    let mut m_up = compile_online_lra(&upper_only_f).unwrap();
    let mut m_p0 = compile_online_lra(&prop_zero_in).unwrap();
    let mut m_pg = compile_online_lra(&prop_general).unwrap();
    assert_eq!(m_lo.initial_route(), OnlineLraRoute::OneSidedLower);
    assert_eq!(m_up.initial_route(), OnlineLraRoute::OneSidedUpper);
    assert_eq!(m_p0.initial_route(), OnlineLraRoute::PropSinceZeroIn);
    assert_eq!(m_pg.initial_route(), OnlineLraRoute::PropSinceGeneral);

    let p_lo = compile_lra(&lower_only_f).unwrap();
    let p_up = compile_lra(&upper_only_f).unwrap();
    let p_p0 = compile_lra(&prop_zero_in).unwrap();
    let p_pg = compile_lra(&prop_general).unwrap();

    let mut ts_p = Vec::new();
    let mut snaps_p = Vec::new();
    for step in 0..40 {
        let mut s = Snapshot::new();
        if rng.gen_bool(3, 4) {
            s.insert("A", vec![vec![]]);
        }
        if rng.gen_bool(1, 3) {
            s.insert("B", vec![vec![]]);
        }
        let ti = ExactRat::from_i64(step);
        ts_p.push(ti.clone());
        snaps_p.push(s.clone());
        let tr = IndexedTrace::try_new(ts_p.clone(), snaps_p.clone(), 0).unwrap();
        assert_eq!(m_lo.step(ti.clone(), s.clone()).unwrap(), eval_plan(&p_lo, &tr, step as usize, &[]));
        assert_eq!(m_up.step(ti.clone(), s.clone()).unwrap(), eval_plan(&p_up, &tr, step as usize, &[]));
        assert_eq!(m_p0.step(ti.clone(), s.clone()).unwrap(), eval_plan(&p_p0, &tr, step as usize, &[]));
        assert_eq!(m_pg.step(ti, s).unwrap(), eval_plan(&p_pg, &tr, step as usize, &[]));
    }
    assert!(!m_lo.in_fallback());
    assert!(!m_up.in_fallback());
}

#[test]
fn test12_finding4_online_lia_router_negated_congr_and_q_split() {
    // 1. Negated congruence inside Once window: `k !≡ 0 mod 3` when `Flag` holds inside [0, 4]:
    //    ExZ(Conj(k ≡ 0 mod 2, Conj(0 <= k, Conj(k <= 3, Neg(Once([0, 4], Conj(Flag(), Congr(k, 3, 0))))))))
    //    Valid k in {0, 1, 2, 3} with k ≡ 0 mod 2 are {0, 2}.
    //    When Flag held recently, `k ≡ 0 mod 3` is forbidden (i.e. `k !≡ 0 mod 3`), leaving k = 2 (true)!
    //    And when BOTH `Flag` (`k !≡ 0 mod 3`) and `Block2` (`k != 2` inside Once) hold, NO witness exists (false)!
    let iv_4 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(4));
    let neg_congr_policy = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Congr {
            expr: IntPoly::var(0),
            modulus: 2,
            rem: ExactInt::zero(),
        })),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::var(0),
                IntPoly::constant(ExactInt::zero()),
            ))),
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Le,
                    IntPoly::var(0),
                    IntPoly::constant(ExactInt::from_i64(3)),
                ))),
                Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
                    iv_4.clone(),
                    Box::new(IntFormula::Disj(
                        Box::new(IntFormula::Conj(
                            Box::new(IntFormula::Rel {
                                rel: "Flag".to_string(),
                                args: vec![],
                            }),
                            Box::new(IntFormula::Atom(IntArithAtom::Congr {
                                expr: IntPoly::var(0),
                                modulus: 3,
                                rem: ExactInt::zero(),
                            })),
                        )),
                        Box::new(IntFormula::Conj(
                            Box::new(IntFormula::Rel {
                                rel: "Block2".to_string(),
                                args: vec![],
                            }),
                            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                                CmpOp::Eq,
                                IntPoly::var(0),
                                IntPoly::constant(ExactInt::from_i64(2)),
                            ))),
                        )),
                    )),
                )))),
            )),
        )),
    )));

    assert_eq!(
        classify_lia_online(&neg_congr_policy),
        OnlineLiaClass::GeneralFallback
    );
    let plan = compile_lia(&neg_congr_policy).expect("compile neg_congr_policy");
    let mut mon = compile_online_lia(&neg_congr_policy).expect("compile_online_lia");
    assert_eq!(mon.initial_route(), OnlineLiaRoute::GeneralFallback);
    assert!(mon.in_fallback());

    // Direct top-level negated congruence `k !≡ 0 mod 3` also classifies as GeneralFallback.
    let direct_neg_congr = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(IntArithAtom::Congr {
            expr: IntPoly::var(0),
            modulus: 3,
            rem: ExactInt::zero(),
        })))),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::from_i64(3)),
        ))),
    )));
    assert_eq!(
        classify_lia_online(&direct_neg_congr),
        OnlineLiaClass::GeneralFallback
    );
    let mut direct_mon = compile_online_lia(&direct_neg_congr).unwrap();
    assert_eq!(direct_mon.initial_route(), OnlineLiaRoute::GeneralFallback);
    assert!(!direct_mon.step(ExactRat::zero(), IntSnapshot::new()).unwrap());

    let mut ts_list = Vec::new();
    let mut snaps = Vec::new();
    // Sequence exercises Flag (`k != 0`), Block2 (`k != 2`), overlap (`false`), and expiry (`true`!).
    let events = [
        (0, true, false),  // Flag -> k=2 survives -> true
        (2, false, true),  // Block2 overlaps Flag -> {0,2} blocked -> false
        (5, false, false), // Flag (t=0) expired (5-0=5>4), Block2 (t=2) active -> k=0 survives -> true!
        (6, true, false),  // Flag active, Block2 expired on next step...
        (7, false, false), // Block2 (t=2) expired (7-2=5>4) -> k=2 survives -> true!
    ];
    for (idx, &(t_i, flag, block2)) in events.iter().enumerate() {
        let mut s = IntSnapshot::new();
        if flag {
            s.insert("Flag", vec![vec![]]);
        }
        if block2 {
            s.insert("Block2", vec![vec![]]);
        }
        let ti = ExactRat::from_i64(t_i);
        ts_list.push(ti.clone());
        snaps.push(s.clone());
        let tr = IntIndexedTrace::try_new(ts_list.clone(), snaps.clone(), 0).unwrap();
        let got = mon.step(ti, s).unwrap();
        let exp = eval_lia_plan(&plan, &tr, idx, &[]);
        assert_eq!(got, exp, "negated congr compile_online_lia mismatch at step {idx}");
    }
}


#[test]
fn test13_finding4_lra_helly_spec_deque_and_static_guards() {
    // Policy with outer static constraint (5 <= x <= 5) + Once window [0, 3] containing:
    //   1) relational guard `Bad()` (must hold false at some past event -> recovers after window),
    //   2) single exclusion `ExAdom(Block(y) /\ x == y)`.
    let iv_3 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(3));
    let helly_singleton = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Ge,
            Poly::var(0),
            Poly::constant(ExactRat::from_i64(5)),
        ))),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Le,
                Poly::var(0),
                Poly::constant(ExactRat::from_i64(5)),
            ))),
            Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
                iv_3.clone(),
                Box::new(CoreFormula::Disj(
                    Box::new(CoreFormula::Rel {
                        rel: "Bad".to_string(),
                        args: vec![],
                    }),
                    Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                        Box::new(CoreFormula::Rel {
                            rel: "Block".to_string(),
                            args: vec![0],
                        }),
                        Box::new(CoreFormula::Atom(ArithAtom::new(
                            CmpOp::Eq,
                            Poly::var(1),
                            Poly::var(0),
                        ))),
                    )))),
                )),
            )))),
        )),
    )));

    assert_eq!(classify_lra_online(&helly_singleton), OnlineLraClass::LraHellyWindow);
    let plan = compile_lra(&helly_singleton).unwrap();
    let mut mon = compile_online_lra(&helly_singleton).unwrap();
    assert_eq!(mon.initial_route(), OnlineLraRoute::LraHellyWindow);
    assert!(!mon.in_fallback());

    // Step-by-step parity with 0 exclusions, guard_ok=false -> true recovery, 1 exclusion (5),
    // expiry recovery, and finally >=2 simultaneous exclusions triggering seamless fallback.
    let mut ts_list = Vec::new();
    let mut snaps = Vec::new();
    let mut events: Vec<(i64, bool, Vec<i64>)> = vec![
        (0, true, vec![]),     // Bad at t=0 -> guard_ok=false -> false
        (2, false, vec![4]),   // Block(4), t=0 still in [0,3] -> false
        (4, false, vec![]),    // Bad (t=0) expired (4-0=4>3), Block(4) active != 5 -> true!
        (5, false, vec![5]),   // Block(5) blocks singleton 5 -> false
        (7, false, vec![]),    // Block(5) still in [4, 7] -> false
        (9, false, vec![6]),   // Block(5) expired (9-5=4>3) -> true!
        (10, false, vec![4, 6]), // >=2 exclusions at same event -> eval_event None -> dynamic fallback!
        (11, false, vec![5]),  // Still matches CTRAPlan inside fallback
    ];
    for (idx, (t_i, bad, blocks)) in events.drain(..).enumerate() {
        let mut s = Snapshot::new();
        if bad {
            s.insert("Bad", vec![vec![]]);
        }
        if !blocks.is_empty() {
            s.insert(
                "Block",
                blocks.into_iter().map(|v| vec![ExactRat::from_i64(v)]).collect(),
            );
        }
        let ti = ExactRat::from_i64(t_i);
        ts_list.push(ti.clone());
        snaps.push(s.clone());
        let tr = IndexedTrace::try_new(ts_list.clone(), snaps.clone(), 0).unwrap();
        let got = mon.step(ti, s).unwrap();
        let exp = eval_plan(&plan, &tr, idx, &[]);
        assert_eq!(got, exp, "LraHelly singleton mismatch at step {idx}");
        if idx < 6 {
            assert!(!mon.in_fallback(), "0/1 exclusions must stay on HellyDeque at step {idx}");
        } else {
            assert!(mon.in_fallback(), ">=2 exclusions must transition to fallback at step {idx}");
        }
    }

    // Randomized 120-step parity with dynamic lower/upper/strict/1-excl staying on HellyDeque!
    // ExR((x > 0) /\ !Once_[0, 4](ExAdom(L(y) /\ x < y) \/ ExAdom(U(y) /\ x >= y) \/ ExAdom(Block(y) /\ x == y) \/ Bad()))
    let iv_4 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(4));
    let helly_open_or_tight = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Gt,
            Poly::var(0),
            Poly::constant(ExactRat::zero()),
        ))),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_4,
            Box::new(CoreFormula::Disj(
                Box::new(CoreFormula::Rel {
                    rel: "Bad".to_string(),
                    args: vec![],
                }),
                Box::new(CoreFormula::Disj(
                    Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                        Box::new(CoreFormula::Rel {
                            rel: "L".to_string(),
                            args: vec![0],
                        }),
                        Box::new(CoreFormula::Atom(ArithAtom::new(
                            CmpOp::Lt,
                            Poly::var(1),
                            Poly::var(0),
                        ))),
                    )))),
                    Box::new(CoreFormula::Disj(
                        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                            Box::new(CoreFormula::Rel {
                                rel: "U".to_string(),
                                args: vec![0],
                            }),
                            Box::new(CoreFormula::Atom(ArithAtom::new(
                                CmpOp::Ge,
                                Poly::var(1),
                                Poly::var(0),
                            ))),
                        )))),
                        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                            Box::new(CoreFormula::Rel {
                                rel: "Block".to_string(),
                                args: vec![0],
                            }),
                            Box::new(CoreFormula::Atom(ArithAtom::new(
                                CmpOp::Eq,
                                Poly::var(1),
                                Poly::var(0),
                            ))),
                        )))),
                    )),
                )),
            )),
        )))),
    )));
    assert_eq!(
        classify_lra_online(&helly_open_or_tight),
        OnlineLraClass::LraHellyWindow
    );
    let plan2 = compile_lra(&helly_open_or_tight).unwrap();
    let mut mon2 = compile_online_lra(&helly_open_or_tight).unwrap();
    assert_eq!(mon2.initial_route(), OnlineLraRoute::LraHellyWindow);

    let mut rng = Lcg(0x1357_2468_9ABC_DEF0);
    let mut t2 = ExactRat::zero();
    let mut ts2 = Vec::new();
    let mut snaps2 = Vec::new();
    for step in 0..120 {
        if step > 0 {
            t2 = t2.add(&ExactRat::from_i64(rng.gen_range(0, 3)));
        }
        let mut s = Snapshot::new();
        if rng.gen_bool(1, 10) {
            s.insert("Bad", vec![vec![]]);
        }
        if rng.gen_bool(1, 2) {
            s.insert("L", vec![vec![ExactRat::from_i64(rng.gen_range(-2, 7))]]);
        }
        if rng.gen_bool(1, 2) {
            s.insert("U", vec![vec![ExactRat::from_i64(rng.gen_range(2, 10))]]);
        }
        if rng.gen_bool(1, 3) {
            s.insert("Block", vec![vec![ExactRat::from_i64(rng.gen_range(0, 8))]]);
        }
        ts2.push(t2.clone());
        snaps2.push(s.clone());
        let tr = IndexedTrace::try_new(ts2.clone(), snaps2.clone(), 0).unwrap();
        let got = mon2.step(t2.clone(), s).unwrap();
        let exp = eval_plan(&plan2, &tr, step, &[]);
        assert_eq!(got, exp, "LraHelly randomized mismatch at step {step}");
    }
    assert!(!mon2.in_fallback(), "0/1-excl LraHelly randomized trace stays on HellyDeque");
}

#[test]
fn test14_finding4_lia_helly_spec_deque_congr_and_exclusions() {
    // Policy: ExZ( x ≡ 1 mod 2 /\ 0 <= x /\ x <= 10 /\ !Once_[0, 3](
    //   Bad() \/ (DynMod() /\ !(x ≡ 2 mod 3)) \/ ExAdom(L(y) /\ x < y) \/ ExAdom(U(y) /\ x > y) \/ ExAdom(Block(y) /\ x == y)
    // ))
    let iv_3 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(3));
    let dyn_congr = IntFormula::Conj(
        Box::new(IntFormula::Rel {
            rel: "DynMod".to_string(),
            args: vec![],
        }),
        Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(IntArithAtom::Congr {
            expr: IntPoly::var(0),
            modulus: 3,
            rem: ExactInt::from_i64(2),
        })))),
    );
    let body = IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Congr {
            expr: IntPoly::var(0),
            modulus: 2,
            rem: ExactInt::one(),
        })),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::var(0),
                IntPoly::constant(ExactInt::zero()),
            ))),
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Le,
                    IntPoly::var(0),
                    IntPoly::constant(ExactInt::from_i64(10)),
                ))),
                Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
                    iv_3,
                    Box::new(IntFormula::Disj(
                        Box::new(IntFormula::Rel {
                            rel: "Bad".to_string(),
                            args: vec![],
                        }),
                        Box::new(IntFormula::Disj(
                            Box::new(dyn_congr),
                            Box::new(IntFormula::Disj(
                                Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                                    Box::new(IntFormula::Rel {
                                        rel: "L".to_string(),
                                        args: vec![0],
                                    }),
                                    Box::new(IntFormula::Atom(IntArithAtom::cmp(
                                        CmpOp::Lt,
                                        IntPoly::var(1),
                                        IntPoly::var(0),
                                    ))),
                                )))),
                                Box::new(IntFormula::Disj(
                                    Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                                        Box::new(IntFormula::Rel {
                                            rel: "U".to_string(),
                                            args: vec![0],
                                        }),
                                        Box::new(IntFormula::Atom(IntArithAtom::cmp(
                                            CmpOp::Gt,
                                            IntPoly::var(1),
                                            IntPoly::var(0),
                                        ))),
                                    )))),
                                    Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                                        Box::new(IntFormula::Rel {
                                            rel: "Block".to_string(),
                                            args: vec![0],
                                        }),
                                        Box::new(IntFormula::Atom(IntArithAtom::cmp(
                                            CmpOp::Eq,
                                            IntPoly::var(1),
                                            IntPoly::var(0),
                                        ))),
                                    )))),
                                )),
                            )),
                        )),
                    )),
                )))),
            )),
        )),
    );
    let formula = IntFormula::ExZ(Box::new(body));
    assert_eq!(classify_lia_online(&formula), OnlineLiaClass::LiaHellyWindow);

    let plan = compile_lia(&formula).unwrap();
    let mut mon = compile_online_lia(&formula).unwrap();
    assert_eq!(mon.initial_route(), OnlineLiaRoute::LiaHellyWindow);
    assert!(!mon.in_fallback());

    // Deterministic check: DynMod forces x ≡ 2 mod 3 + static 1 mod 2 => 5 mod 6 => only {5} in [0, 10]!
    // Block(5) makes it false, expiry recovers true; then 120 randomized steps against LiaCTRAPlan!
    let mut ts_list = Vec::new();
    let mut snaps = Vec::new();
    let det_events: Vec<(i64, bool, bool, Vec<i64>)> = vec![
        (0, false, true, vec![]),     // DynMod -> x == 5 -> true
        (1, false, false, vec![5]),   // Block(5) blocks 5 -> false
        (5, false, false, vec![]),    // DynMod(t=0) & Block(5)(t=1) expired (5-1=4>3) -> true
        (6, true, false, vec![]),     // Bad -> false
        (10, false, false, vec![]),   // Bad expired -> true
        (11, false, false, vec![1, 3]), // 2 exclusions in one snap -> seamless fallback!
        (12, false, false, vec![5]),  // fallback parity check
    ];
    for (idx, (ti, bad, dyn_mod, blocks)) in det_events.into_iter().enumerate() {
        let mut s = IntSnapshot::new();
        if bad {
            s.insert("Bad", vec![vec![]]);
        }
        if dyn_mod {
            s.insert("DynMod", vec![vec![]]);
        }
        if !blocks.is_empty() {
            s.insert(
                "Block",
                blocks.into_iter().map(|v| vec![ExactInt::from_i64(v)]).collect(),
            );
        }
        let t = ExactRat::from_i64(ti);
        ts_list.push(t.clone());
        snaps.push(s.clone());
        let tr = IntIndexedTrace::try_new(ts_list.clone(), snaps.clone(), 0).unwrap();
        let got = mon.step(t, s).unwrap();
        let exp = eval_lia_plan(&plan, &tr, idx, &[]);
        assert_eq!(got, exp, "LiaHelly deterministic mismatch at step {idx}");
        if idx < 5 {
            assert!(!mon.in_fallback(), "0/1-excl LIA step {idx} must run on LiaHellyDeque");
        } else {
            assert!(mon.in_fallback(), ">=2-excl LIA step {idx} must enter fallback");
        }
    }

    // Randomized 120-step parity staying strictly on `LiaHellyDeque` (`!in_fallback()`).
    let mut mon_rand = compile_online_lia(&formula).unwrap();
    let mut rng = Lcg(0xCAFE_BABE_1122_3344);
    let mut t = ExactRat::zero();
    let mut ts_r = Vec::new();
    let mut snaps_r = Vec::new();
    for step in 0..120 {
        if step > 0 {
            t = t.add(&ExactRat::from_i64(rng.gen_range(0, 3)));
        }
        let mut s = IntSnapshot::new();
        if rng.gen_bool(1, 12) {
            s.insert("Bad", vec![vec![]]);
        }
        if rng.gen_bool(1, 3) {
            s.insert("DynMod", vec![vec![]]);
        }
        if rng.gen_bool(1, 2) {
            s.insert("L", vec![vec![ExactInt::from_i64(rng.gen_range(-1, 6))]]);
        }
        if rng.gen_bool(1, 2) {
            s.insert("U", vec![vec![ExactInt::from_i64(rng.gen_range(4, 12))]]);
        }
        if rng.gen_bool(1, 2) {
            s.insert("Block", vec![vec![ExactInt::from_i64(rng.gen_range(0, 11))]]);
        }
        ts_r.push(t.clone());
        snaps_r.push(s.clone());
        let tr = IntIndexedTrace::try_new(ts_r.clone(), snaps_r.clone(), 0).unwrap();
        let got = mon_rand.step(t.clone(), s).unwrap();
        let exp = eval_lia_plan(&plan, &tr, step, &[]);
        assert_eq!(got, exp, "LiaHelly randomized mismatch at step {step}");
    }
    assert!(!mon_rand.in_fallback());
}

#[test]
fn test15_finding4_prop_single_anchor_and_since_queue_parity() {
    // Verify PropSinceZeroIn (`SingleAnchor`, active_len <= 1) vs PropSinceGeneral (`SinceQueue`)
    // across both LRA and LIA nested boolean/Prev/Once/Since expressions against batch plans.
    let iv_zero = Interval::closed(ExactRat::zero(), ExactRat::from_i64(4));
    let iv_gen = Interval {
        left: ExactRat::from_i64(2),
        right: RightBound::Finite(ExactRat::from_i64(5)),
        left_open: true,
        right_open: false,
    };

    let lra_zero = CoreFormula::Conj(
        Box::new(CoreFormula::Since(
            iv_zero.clone(),
            Box::new(CoreFormula::Rel { rel: "A".to_string(), args: vec![] }),
            Box::new(CoreFormula::Rel { rel: "B".to_string(), args: vec![] }),
        )),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_zero.clone(),
            Box::new(CoreFormula::Rel { rel: "C".to_string(), args: vec![] }),
        )))),
    );
    let lra_gen = CoreFormula::Since(
        iv_gen.clone(),
        Box::new(CoreFormula::Rel { rel: "A".to_string(), args: vec![] }),
        Box::new(CoreFormula::Rel { rel: "B".to_string(), args: vec![] }),
    );
    let lia_zero = IntFormula::Since(
        iv_zero,
        Box::new(IntFormula::Rel { rel: "A".to_string(), args: vec![] }),
        Box::new(IntFormula::Rel { rel: "B".to_string(), args: vec![] }),
    );
    let lia_gen = IntFormula::Once(
        iv_gen,
        Box::new(IntFormula::Rel { rel: "B".to_string(), args: vec![] }),
    );

    assert_eq!(classify_lra_online(&lra_zero), OnlineLraClass::PropSinceZeroIn);
    assert_eq!(classify_lra_online(&lra_gen), OnlineLraClass::PropSinceGeneral);
    assert_eq!(classify_lia_online(&lia_zero), OnlineLiaClass::PropSinceZeroIn);
    assert_eq!(classify_lia_online(&lia_gen), OnlineLiaClass::PropSinceGeneral);

    let p_lz = compile_lra(&lra_zero).unwrap();
    let p_lg = compile_lra(&lra_gen).unwrap();
    let p_iz = compile_lia(&lia_zero).unwrap();
    let p_ig = compile_lia(&lia_gen).unwrap();

    let mut m_lz = compile_online_lra(&lra_zero).unwrap();
    let mut m_lg = compile_online_lra(&lra_gen).unwrap();
    let mut m_iz = compile_online_lia(&lia_zero).unwrap();
    let mut m_ig = compile_online_lia(&lia_gen).unwrap();

    assert_eq!(m_lz.initial_route(), OnlineLraRoute::PropSinceZeroIn);
    assert_eq!(m_lg.initial_route(), OnlineLraRoute::PropSinceGeneral);
    assert_eq!(m_iz.initial_route(), OnlineLiaRoute::PropSinceZeroIn);
    assert_eq!(m_ig.initial_route(), OnlineLiaRoute::PropSinceGeneral);

    let mut rng = Lcg(0x9988_7766_5544_3322);
    let mut t = ExactRat::zero();
    let mut ts_list = Vec::new();
    let mut snaps_r = Vec::new();
    let mut snaps_i = Vec::new();
    for step in 0..200 {
        if step > 0 {
            t = t.add(&ExactRat::from_i64(rng.gen_range(0, 3))); // includes tied timestamps!
        }
        let mut sr = Snapshot::new();
        let mut si = IntSnapshot::new();
        for name in ["A", "B", "C"] {
            if rng.gen_bool(1, 2) {
                sr.insert(name, vec![vec![]]);
                si.insert(name, vec![vec![]]);
            }
        }
        ts_list.push(t.clone());
        snaps_r.push(sr.clone());
        snaps_i.push(si.clone());
        let tr_r = IndexedTrace::try_new(ts_list.clone(), snaps_r.clone(), 0).unwrap();
        let tr_i = IntIndexedTrace::try_new(ts_list.clone(), snaps_i.clone(), 0).unwrap();

        assert_eq!(m_lz.step(t.clone(), sr.clone()).unwrap(), eval_plan(&p_lz, &tr_r, step, &[]));
        assert_eq!(m_lg.step(t.clone(), sr).unwrap(), eval_plan(&p_lg, &tr_r, step, &[]));
        assert_eq!(m_iz.step(t.clone(), si.clone()).unwrap(), eval_lia_plan(&p_iz, &tr_i, step, &[]));
        assert_eq!(m_ig.step(t.clone(), si).unwrap(), eval_lia_plan(&p_ig, &tr_i, step, &[]));

        // `SingleAnchor` strictly stores at most 1 anchor at all times (even on tied timestamps)!
        assert!(m_lz.active_len() <= 1);
        assert!(m_iz.active_len() <= 1);
    }
}

#[test]
fn test16_future_horizon_delayed_verdicts_and_bounded_prefix() {
    // 1. Round-2 exact reproducer: Next_[0, 1] P on ts=[0, 1], snaps=[{}, {P}] -> verdicts [true, false].
    let iv_0_1 = Interval::closed(ExactRat::zero(), ExactRat::one());
    let next_lra = CoreFormula::Next(
        iv_0_1.clone(),
        Box::new(CoreFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    let next_lia = IntFormula::Next(
        iv_0_1.clone(),
        Box::new(IntFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );

    let mut ml = compile_online_lra(&next_lra).unwrap();
    let mut mi = compile_online_lia(&next_lia).unwrap();
    assert_eq!(ml.future_horizon(), ExactRat::one());
    assert_eq!(mi.future_horizon(), ExactRat::one());
    assert_eq!(
        ml.step(ExactRat::zero(), Snapshot::new()),
        Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor)
    );
    assert_eq!(
        mi.step(ExactRat::zero(), IntSnapshot::new()),
        Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor)
    );

    let mut sp_r = Snapshot::new();
    sp_r.insert("P", vec![vec![]]);
    let mut sp_i = IntSnapshot::new();
    sp_i.insert("P", vec![vec![]]);

    let mut out_r = ml.step_delayed(ExactRat::zero(), Snapshot::new()).unwrap();
    out_r.extend(ml.step_delayed(ExactRat::one(), sp_r).unwrap());
    assert!(out_r.is_empty(), "anchor 0 must wait strictly for ts > 0 + 1");
    out_r.extend(ml.flush_delayed().unwrap());
    assert_eq!(out_r, vec![(0, true), (1, false)]);
    assert_eq!(ml.active_len(), 0);

    let mut out_i = mi.step_delayed(ExactRat::zero(), IntSnapshot::new()).unwrap();
    out_i.extend(mi.step_delayed(ExactRat::one(), sp_i).unwrap());
    assert!(out_i.is_empty());
    out_i.extend(mi.flush_delayed().unwrap());
    assert_eq!(out_i, vec![(0, true), (1, false)]);
    assert_eq!(mi.active_len(), 0);

    // 2. Tied boundary Next_[0, 0] P: waits strictly for ts > anchor_ts + 0.
    let next_0_0 = CoreFormula::Next(
        Interval::closed(ExactRat::zero(), ExactRat::zero()),
        Box::new(CoreFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    let mut m00 = compile_online_lra(&next_0_0).unwrap();
    assert_eq!(
        m00.step(ExactRat::zero(), Snapshot::new()),
        Err(OnlineStepError::FutureHorizonRequiresDelayedMonitor)
    );
    let mut sp_p = Snapshot::new();
    sp_p.insert("P", vec![vec![]]);
    let mut got00 = Vec::new();
    got00.extend(m00.step_delayed(ExactRat::zero(), Snapshot::new()).unwrap());
    got00.extend(m00.step_delayed(ExactRat::zero(), sp_p).unwrap());
    assert!(got00.is_empty(), "tied timestamp ts=0 == 0+0 must wait");
    got00.extend(m00.step_delayed(ExactRat::one(), Snapshot::new()).unwrap());
    got00.extend(m00.flush_delayed().unwrap());
    assert_eq!(got00, vec![(0, true), (1, false), (2, false)]);

    // 3. Long 3,000-event stream with nested past+future: Once_[0, 2](Eventually_[0, 3] P)
    //    verifying 100% full-trace parity AND strictly bounded prefix memory!
    let nested = CoreFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(2)),
        Box::new(CoreFormula::Eventually(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(3)),
            Box::new(CoreFormula::Rel {
                rel: "P".to_string(),
                args: vec![],
            }),
        )),
    );
    let plan_nested = compile_lra(&nested).unwrap();
    let mut mon_nested = compile_online_lra(&nested).unwrap();
    assert_eq!(mon_nested.future_horizon(), ExactRat::from_i64(3));

    let mut rng = Lcg(0x55AA_55AA_1234_9876);
    let mut ts_all = Vec::new();
    let mut snaps_all = Vec::new();
    let mut emitted = Vec::new();
    for step in 0..3_000i64 {
        let mut s = Snapshot::new();
        if rng.gen_bool(1, 5) {
            s.insert("P", vec![vec![]]);
        }
        let ti = ExactRat::from_i64(step);
        ts_all.push(ti.clone());
        snaps_all.push(s.clone());
        emitted.extend(mon_nested.step_delayed(ti, s).unwrap());
        // Maximum prefix span: past(2) + future(3) + 2 = 7 events!
        assert!(
            mon_nested.active_len() <= 10,
            "future monitor failed bounded prefix eviction at step {step}: len={}",
            mon_nested.active_len()
        );
    }
    emitted.extend(mon_nested.flush_delayed().unwrap());
    assert_eq!(emitted.len(), 3_000);
    assert_eq!(mon_nested.active_len(), 0);
    assert!(mon_nested.allocated_capacity() <= 256);

    let full_tr = IndexedTrace::try_new(ts_all, snaps_all, 0).unwrap();
    for (idx, verdict) in emitted {
        assert_eq!(
            verdict,
            eval_plan(&plan_nested, &full_tr, idx, &[]),
            "nested past+future delayed verdict mismatch at anchor {idx}"
        );
    }
}

#[test]
fn test17_dynamic_fallback_drop_and_boundary_safety() {
    // 1. Round-2 abandoned deque retention check:
    //    Insert 260 tied convex anchors at ts=0 (>255 so VecDeque cap=512 > 4*64 hysteresis),
    //    trigger fallback via R={0, 2}, advance past horizon=5, and assert drop + hysteresis shrink.
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let lhs_eq = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "A".to_string(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(1),
            Poly::var(0),
        ))),
    )));
    let rhs_eq = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "R".to_string(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(1),
            Poly::var(0),
        ))),
    )));
    let formula = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv,
        Box::new(lhs_eq),
        Box::new(rhs_eq),
    )));
    let plan = compile_lra(&formula).unwrap();
    let mut mon = compile_online_lra(&formula).unwrap();
    assert_eq!(mon.initial_route(), OnlineLraRoute::DynamicSharedSince);

    let mut ts_all = Vec::new();
    let mut snaps_all = Vec::new();
    let mut s_conv = Snapshot::new();
    s_conv.insert("R", vec![vec![ExactRat::zero()]]);
    s_conv.insert("A", vec![vec![ExactRat::zero()]]);
    for _ in 0..260 {
        ts_all.push(ExactRat::zero());
        snaps_all.push(s_conv.clone());
        assert!(mon.step(ExactRat::zero(), s_conv.clone()).unwrap());
    }
    assert!(!mon.in_fallback());
    assert_eq!(mon.active_len(), 260);
    let pre_cap = mon.allocated_capacity();
    assert!(pre_cap >= 1_500);

    // Disconnected event drops TwoSidedSharedSince immediately (`in_fallback == true`).
    let mut s_disc = Snapshot::new();
    s_disc.insert("R", vec![vec![ExactRat::zero()], vec![ExactRat::from_i64(2)]]);
    ts_all.push(ExactRat::zero());
    snaps_all.push(s_disc.clone());
    let v_disc = mon.step(ExactRat::zero(), s_disc).unwrap();
    assert!(mon.in_fallback());
    // Abandoned deque is dropped right away (only LraFallbackWindow capacity remains).
    assert!(mon.allocated_capacity() < pre_cap);

    // Advance past entire old [0, 5] horizon -> LraFallbackWindow evicts the 260 old events & shrinks!
    let mut s_after = Snapshot::new();
    s_after.insert("A", vec![vec![ExactRat::from_i64(1)]]);
    ts_all.push(ExactRat::from_i64(10));
    snaps_all.push(s_after.clone());
    let v_after = mon.step(ExactRat::from_i64(10), s_after).unwrap();
    let tr = IndexedTrace::try_new(ts_all, snaps_all, 0).unwrap();
    assert_eq!(v_disc, eval_plan(&plan, &tr, 260, &[]));
    assert_eq!(v_after, eval_plan(&plan, &tr, 261, &[]));
    assert_eq!(mon.active_len(), 1);
    assert!(
        mon.allocated_capacity() <= 256,
        "post-fallback hysteresis shrink left oversized capacity: {}",
        mon.allocated_capacity()
    );

    // 2. Round-2 unbounded one-sided timestamp regression (`10, 0` must fail with `TimestampRegression`).
    let unb_lower = CoreFormula::ExR(Box::new(CoreFormula::Since(
        Interval::unbounded(ExactRat::zero(), false),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Ge,
            Poly::var(0),
            Poly::constant(ExactRat::zero()),
        ))),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Ge,
            Poly::var(0),
            Poly::constant(ExactRat::one()),
        ))),
    )));
    let mut m_unb = compile_online_lra(&unb_lower).unwrap();
    assert_eq!(m_unb.initial_route(), OnlineLraRoute::OneSidedLower);
    assert!(m_unb.step(ExactRat::from_i64(10), Snapshot::new()).unwrap());
    assert_eq!(
        m_unb.step(ExactRat::zero(), Snapshot::new()),
        Err(OnlineStepError::TimestampRegression)
    );

    // Corrupt denominator timestamp rejected safely without panic.
    let bad_ts = ExactRat::Small { num: 1, den: 0 };
    assert!(matches!(
        m_unb.step(bad_ts, Snapshot::new()),
        Err(OnlineStepError::InvalidTraceState(_))
    ));

    // 3. Empty `LraFallbackWindow::current_global_idx()` & `LiaFallbackWindow::current_global_idx()` return None without panic.
    let lra_fb = LraFallbackWindow::new(compile_lra(&formula).unwrap());
    assert_eq!(lra_fb.current_global_idx(), None);
    let lia_prop = IntFormula::Rel {
        rel: "P".to_string(),
        args: vec![],
    };
    let mut lia_fb = LiaFallbackWindow::new(compile_lia(&lia_prop).unwrap());
    assert_eq!(lia_fb.current_global_idx(), None);
    lia_fb.push_event(ExactRat::zero(), IntSnapshot::new()).unwrap();
    assert_eq!(lia_fb.current_global_idx(), Some(0));
}



#[test]
fn test18_wave5_finding1_finding3_finding4_regressions() {
    use crv_parallel::online::HellyDeque;

    // 1. Finding #1: Encapsulated `HellyDeque` read-only accessors work without exposing mutating fields.
    let mut dq = HellyDeque::new(ExactRat::from_i64(5));
    assert_eq!(dq.window(), &ExactRat::from_i64(5));
    assert_eq!(dq.queue_lens(), (0, 0, 0, 0, 0));
    assert!(dq.step_in_place(&crv_parallel::online::HellyContribution {
        ts: ExactRat::zero(),
        guard_ok: true,
        opt_lower: Some(LowerBound::Finite {
            val: ExactRat::one(),
            strict: false,
        }),
        opt_upper: None,
        opt_excl: None,
    }));
    assert_eq!(dq.deque_l_len(), 1);
    assert_eq!(dq.deque_u_len(), 0);
    assert_eq!(dq.false_guards_len(), 0);
    assert_eq!(dq.excl_queue_len(), 0);
    assert_eq!(dq.excl_counts_len(), 0);
    assert!(!dq.step_in_place(&crv_parallel::online::HellyContribution {
        ts: ExactRat::zero(),
        guard_ok: true,
        opt_lower: None,
        opt_upper: Some(UpperBound::Finite {
            val: ExactRat::zero(),
            strict: false,
        }),
        opt_excl: None,
    }));
    assert_eq!(dq.deque_u_len(), 1);
    assert!(dq.allocated_capacity() > 0);

    // 2. Finding #3a: Direct `LraFallbackWindow::new` and `LiaFallbackWindow::new` on `Next_[0,0] P`
    //    must detect future operators (`requires_delayed() == true`), wait on tied ts `0, 0`,
    //    emit `[(0, true), (1, false)]` on flush, and yield `current_global_idx() == None` after flush!
    let next_0_0_lra = CoreFormula::Next(
        Interval::closed(ExactRat::zero(), ExactRat::zero()),
        Box::new(CoreFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    let next_0_0_lia = IntFormula::Next(
        Interval::closed(ExactRat::zero(), ExactRat::zero()),
        Box::new(IntFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );

    let mut lra_fb = LraFallbackWindow::new(compile_lra(&next_0_0_lra).unwrap());
    assert!(lra_fb.requires_delayed());
    assert_eq!(lra_fb.current_global_idx(), None);
    let mut sp_r = Snapshot::new();
    sp_r.insert("P", vec![vec![]]);
    assert!(lra_fb.step_delayed(ExactRat::zero(), Snapshot::new()).unwrap().is_empty());
    assert_eq!(lra_fb.current_global_idx(), Some(0));
    assert!(lra_fb.step_delayed(ExactRat::zero(), sp_r).unwrap().is_empty());
    assert_eq!(lra_fb.current_global_idx(), Some(1));
    assert_eq!(lra_fb.flush_delayed().unwrap(), vec![(0, true), (1, false)]);
    assert_eq!(lra_fb.active_len(), 0);
    assert_eq!(lra_fb.current_global_idx(), None);

    let mut lia_fb = LiaFallbackWindow::new(compile_lia(&next_0_0_lia).unwrap());
    assert!(lia_fb.requires_delayed());
    assert_eq!(lia_fb.current_global_idx(), None);
    let mut sp_i = IntSnapshot::new();
    sp_i.insert("P", vec![vec![]]);
    assert!(lia_fb.step_delayed(ExactRat::zero(), IntSnapshot::new()).unwrap().is_empty());
    assert!(lia_fb.step_delayed(ExactRat::zero(), sp_i).unwrap().is_empty());
    assert_eq!(lia_fb.flush_delayed().unwrap(), vec![(0, true), (1, false)]);
    assert_eq!(lia_fb.active_len(), 0);
    assert_eq!(lia_fb.current_global_idx(), None);

    // 3. Finding #3b: Unbounded `Once_[0, inf) P` reports `past_horizon() == None` (not `Some(0)`),
    //    while bounded `Once_[0, 5] P` reports `Some(5)`.
    let once_inf_lra = CoreFormula::Once(
        Interval::unbounded(ExactRat::zero(), false),
        Box::new(CoreFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    let once_5_lra = CoreFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(5)),
        Box::new(CoreFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    let once_inf_lia = IntFormula::Once(
        Interval::unbounded(ExactRat::zero(), false),
        Box::new(IntFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    let once_5_lia = IntFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(5)),
        Box::new(IntFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    assert_eq!(compile_online_lra(&once_inf_lra).unwrap().past_horizon(), None);
    assert_eq!(
        compile_online_lra(&once_5_lra).unwrap().past_horizon(),
        Some(ExactRat::from_i64(5))
    );
    assert_eq!(compile_online_lia(&once_inf_lia).unwrap().past_horizon(), None);
    assert_eq!(
        compile_online_lia(&once_5_lia).unwrap().past_horizon(),
        Some(ExactRat::from_i64(5))
    );

    // 4. Finding #4: Malformed rationals inside snapshot or timestamp are rejected BEFORE mutating state,
    //    so retry and `flush_delayed()` stay intact on delayed LRA monitors.
    let next_0_1_lra = CoreFormula::Next(
        Interval::closed(ExactRat::zero(), ExactRat::one()),
        Box::new(CoreFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    let mut delayed = compile_online_lra(&next_0_1_lra).unwrap();
    let mut bad_snap = Snapshot::new();
    bad_snap.insert("R", vec![vec![ExactRat::Small { num: 1, den: 0 }]]);
    assert!(matches!(
        delayed.step_delayed(ExactRat::zero(), bad_snap),
        Err(OnlineStepError::InvalidTraceState(_))
    ));
    assert_eq!(delayed.active_len(), 0);

    // Valid event at ts=0, followed by invalid timestamp/snapshot regression retry, then valid ts=2 + flush.
    assert!(delayed.step_delayed(ExactRat::zero(), Snapshot::new()).unwrap().is_empty());
    let mut bad_snap_neg = Snapshot::new();
    bad_snap_neg.insert("R", vec![vec![ExactRat::Small { num: 1, den: -2 }]]);
    assert!(matches!(
        delayed.step_delayed(ExactRat::from_i64(2), bad_snap_neg),
        Err(OnlineStepError::InvalidTraceState(_))
    ));
    assert_eq!(delayed.active_len(), 1);

    let mut good_p = Snapshot::new();
    good_p.insert("P", vec![vec![]]);
    assert_eq!(
        delayed.step_delayed(ExactRat::from_i64(2), good_p).unwrap(),
        vec![(0, false)]
    );
    assert_eq!(delayed.flush_delayed().unwrap(), vec![(1, false)]);
}

#[test]
fn test19_wave6_finding4_finding7_finding9_regressions() {
    // 1. Finding #4: Malformed intervals (`Once_[0, 1/0] Tp(0)`) and malformed atom rationals
    //    inside unbounded formulas must return `Err(MalformedInterval)` cleanly without panicking
    //    in `ExactRat::add` inside `core_past_horizon`/`int_past_horizon`.
    let bad_iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::Small { num: 1, den: 0 }),
        left_open: false,
        right_open: false,
    };
    let once_bad_lra = CoreFormula::Once(bad_iv.clone(), Box::new(CoreFormula::Tp(0)));
    assert!(matches!(
        compile_online_lra(&once_bad_lra),
        Err(CompileError::MalformedInterval)
    ));

    let once_inf_bad_atom_lra = CoreFormula::Once(
        Interval::unbounded(ExactRat::zero(), false),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::constant(ExactRat::Small { num: 1, den: 0 }),
            Poly::constant(ExactRat::zero()),
        ))),
    );
    assert!(matches!(
        compile_online_lra(&once_inf_bad_atom_lra),
        Err(CompileError::MalformedInterval)
    ));

    let once_bad_lia = IntFormula::Once(bad_iv, Box::new(IntFormula::Tp(0)));
    assert!(matches!(
        compile_online_lia(&once_bad_lia),
        Err(LiaCompileError::MalformedInterval)
    ));

    let once_inf_bad_mod_lia = IntFormula::Once(
        Interval::unbounded(ExactRat::zero(), false),
        Box::new(IntFormula::Atom(IntArithAtom::congr(
            IntPoly::var(0),
            0,
            ExactInt::zero(),
        ))),
    );
    assert!(matches!(
        compile_online_lia(&once_inf_bad_mod_lia),
        Err(LiaCompileError::InvalidModulus)
    ));

    // 2. Finding #7: `LiaHellyDeque` private encapsulation, `try_new` well-formedness guards,
    //    read-only accessors, and normalization of `Mod { modulus: Small(2), rem: Big(1) }`.
    assert!(LiaHellyDeque::try_new(ExactRat::Small { num: 1, den: 0 }, CrtState::Any).is_none());
    assert!(LiaHellyDeque::try_new(ExactRat::from_i64(-1), CrtState::Any).is_none());

    let static_unnorm = CrtState::Mod {
        modulus: ExactInt::Small(2),
        rem: ExactInt::Big(BigIntVal::from_i128(1)),
    };
    let mut ldq = LiaHellyDeque::new(ExactRat::from_i64(5), static_unnorm);
    assert!(ldq.window().eq_rat(&ExactRat::from_i64(5)));
    assert_eq!(
        ldq.static_congr(),
        &CrtState::Mod {
            modulus: ExactInt::Small(2),
            rem: ExactInt::Small(1),
        }
    );
    assert!(matches!(
        ldq.static_congr(),
        CrtState::Mod {
            modulus: ExactInt::Small(2),
            rem: ExactInt::Small(1),
        }
    ));
    assert_eq!(ldq.queue_lens(), (0, 0, 0, 0, 0));
    assert!(!ldq.step_in_place(&LiaHellyContribution::new(
        ExactRat::zero(),
        true,
        Some(ExactInt::from_i64(4)),
        Some(ExactInt::from_i64(4)),
        None,
        None,
    )));
    assert_eq!(ldq.deque_l_len(), 1);
    assert_eq!(ldq.deque_u_len(), 1);
    assert_eq!(ldq.false_guards_len(), 0);
    assert_eq!(ldq.congr_swag_len(), 0);
    assert_eq!(ldq.excl_queue_len(), 0);
    assert_eq!(ldq.excl_counts_len(), 0);
    assert!(ldq.allocated_capacity() > 0);
    assert!(ldq.step_in_place(&LiaHellyContribution::new(
        ExactRat::from_i64(10),
        true,
        Some(ExactInt::from_i64(3)),
        Some(ExactInt::from_i64(3)),
        None,
        None,
    )));

    // 3. Finding #9a: Verified `HellyDeque::window()` accessor inside `verus!`.
    let hdq = HellyDeque::new(ExactRat::from_i64(7));
    assert!(hdq.window().eq_rat(&ExactRat::from_i64(7)));
}

#[test]
fn test20_wave7_regressions() {
    // 1. Finding #2: Failure atomicity across `LraFallbackWindow::step_past_only_atomic`,
    //    `LiaFallbackWindow::step_past_only_atomic`, `PropSince` (`PropLraNode`/`PropLiaNode`),
    //    and `CompiledOnlineLraMonitor` / `CompiledOnlineLiaMonitor` dynamic fallback (`fallback.as_mut()`
    //    before `take()`). Retrying ts=0 after `Err` on a closed dependent `P()` nested query
    //    must match a fresh monitor 100% identically!

    // 1a. LRA closed dependent `P()` nested query (`Disj(Prev_[0, 5](P()), Once_[0, 2](Q))` / malformed rat err)
    let p_nested_lra = CoreFormula::Disj(
        Box::new(CoreFormula::Prev(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(5)),
            Box::new(CoreFormula::Rel {
                rel: "P".to_string(),
                args: vec![],
            }),
        )),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Rel {
            rel: "Q".to_string(),
            args: vec![0],
        }))),
    );
    let plan_lra = compile_lra(&p_nested_lra).unwrap();
    let mut fb_lra = LraFallbackWindow::new(plan_lra.clone());
    let mut fresh_fb_lra = LraFallbackWindow::new(plan_lra);
    let mut mon_lra = compile_online_lra(&p_nested_lra).unwrap();
    let mut fresh_mon_lra = compile_online_lra(&p_nested_lra).unwrap();

    let mut snap_lra_err = Snapshot::new();
    snap_lra_err.insert("P", vec![vec![]]);
    snap_lra_err.insert("Q", vec![vec![ExactRat::Small { num: 1, den: 0 }]]);
    assert!(matches!(
        fb_lra.step_past_only_atomic(ExactRat::zero(), snap_lra_err.clone()),
        Err(OnlineStepError::InvalidTraceState(_))
    ));
    assert!(matches!(
        mon_lra.step(ExactRat::zero(), snap_lra_err),
        Err(OnlineStepError::InvalidTraceState(_))
    ));
    assert_eq!(fb_lra.active_len(), 0);
    assert_eq!(fb_lra.current_global_idx(), None);
    assert_eq!(mon_lra.active_len(), 0);

    // Retry at ts = 0 with valid `P = false, Q = empty`: must return `false`, NOT `true` from leaked P!
    let mut snap_p = Snapshot::new();
    snap_p.insert("P", vec![vec![]]);
    let steps_lra = [
        (0, Snapshot::new()),
        (1, snap_p),
        (2, Snapshot::new()),
        (9, Snapshot::new()),
    ];
    for (t_raw, sp) in steps_lra {
        let t = ExactRat::from_i64(t_raw);
        let got_fb = fb_lra.step_past_only_atomic(t.clone(), sp.clone()).unwrap();
        let exp_fb = fresh_fb_lra.step_past_only_atomic(t.clone(), sp.clone()).unwrap();
        assert_eq!(got_fb, exp_fb, "LraFallbackWindow parity mismatch at t={t_raw}");

        let got_m = mon_lra.step(t.clone(), sp.clone()).unwrap();
        let exp_m = fresh_mon_lra.step(t, sp).unwrap();
        assert_eq!(got_m, exp_m, "CompiledOnlineLraMonitor parity mismatch at t={t_raw}");
        assert_eq!(got_fb, got_m);
    }

    // 1b. LIA closed dependent `P()` nested query (`Disj(Prev_[0, 5](P()), Once_[1, 5](P()))`)
    //     failing at step 0 (`bad_ts = 1/0`), plus delayed `Next_[0, 2](Prev_[0, 2](P()))` failing
    //     at step 0: retrying `ts = 0` must leave 0 polluted state and match fresh monitors 100%!
    let p_nested_lia = IntFormula::Disj(
        Box::new(IntFormula::Prev(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(5)),
            Box::new(IntFormula::Rel {
                rel: "P".to_string(),
                args: vec![],
            }),
        )),
        Box::new(IntFormula::Once(
            Interval::closed(ExactRat::one(), ExactRat::from_i64(5)),
            Box::new(IntFormula::Rel {
                rel: "P".to_string(),
                args: vec![],
            }),
        )),
    );
    let plan_lia = compile_lia(&p_nested_lia).unwrap();
    let mut fb_lia = LiaFallbackWindow::new(plan_lia.clone());
    let mut fresh_fb_lia = LiaFallbackWindow::new(plan_lia);
    let mut mon_lia = compile_online_lia(&p_nested_lia).unwrap();
    let mut fresh_mon_lia = compile_online_lia(&p_nested_lia).unwrap();

    let mut snap_lia_err = IntSnapshot::new();
    snap_lia_err.insert("P", vec![vec![]]);
    let bad_ts = ExactRat::Small { num: 1, den: 0 };
    assert!(matches!(
        fb_lia.step_past_only_atomic(bad_ts.clone(), snap_lia_err.clone()),
        Err(OnlineStepError::InvalidTraceState(_))
    ));
    assert!(matches!(
        mon_lia.step(bad_ts.clone(), snap_lia_err.clone()),
        Err(OnlineStepError::InvalidTraceState(_))
    ));
    assert_eq!(fb_lia.active_len(), 0);
    assert_eq!(fb_lia.current_global_idx(), None);
    assert_eq!(mon_lia.active_len(), 0);

    let mut snap_ip = IntSnapshot::new();
    snap_ip.insert("P", vec![vec![]]);
    for (t_raw, si) in [
        (0, IntSnapshot::new()),
        (1, snap_ip.clone()),
        (2, IntSnapshot::new()),
        (10, IntSnapshot::new()),
    ] {
        let t = ExactRat::from_i64(t_raw);
        let got_fb = fb_lia.step_past_only_atomic(t.clone(), si.clone()).unwrap();
        let exp_fb = fresh_fb_lia.step_past_only_atomic(t.clone(), si.clone()).unwrap();
        assert_eq!(got_fb, exp_fb, "LiaFallbackWindow retry parity mismatch at t={t_raw}");

        let got_m = mon_lia.step(t.clone(), si.clone()).unwrap();
        let exp_m = fresh_mon_lia.step(t, si).unwrap();
        assert_eq!(got_m, exp_m, "CompiledOnlineLiaMonitor retry parity mismatch at t={t_raw}");
        assert_eq!(got_fb, got_m);
    }

    // Delayed LIA nested `Next_[0, 2](Prev_[0, 2](P()))` error atomicity at ts=0 + retry parity
    let next_prev_lia = IntFormula::Next(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(2)),
        Box::new(IntFormula::Prev(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(2)),
            Box::new(IntFormula::Rel {
                rel: "P".to_string(),
                args: vec![],
            }),
        )),
    );
    let mut del_lia = compile_online_lia(&next_prev_lia).unwrap();
    let mut fresh_del_lia = compile_online_lia(&next_prev_lia).unwrap();
    assert!(matches!(
        del_lia.step_delayed(bad_ts, snap_lia_err),
        Err(OnlineStepError::InvalidTraceState(_))
    ));
    assert_eq!(del_lia.active_len(), 0);
    for (t_raw, si) in [
        (0, IntSnapshot::new()),
        (1, snap_ip),
        (2, IntSnapshot::new()),
    ] {
        let t = ExactRat::from_i64(t_raw);
        assert_eq!(
            del_lia.step_delayed(t.clone(), si.clone()).unwrap(),
            fresh_del_lia.step_delayed(t, si).unwrap()
        );
    }
    assert_eq!(
        del_lia.flush_delayed().unwrap(),
        fresh_del_lia.flush_delayed().unwrap()
    );

    // 1c. Unbounded `OneSidedLower` (`fallback: None`) + bounded `DynamicSharedSince` error atomicity
    let lower_unbounded = CoreFormula::ExR(Box::new(CoreFormula::Since(
        Interval::unbounded(ExactRat::zero(), false),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "A".to_string(), args: vec![] }),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Ge, Poly::var(0), Poly::constant(ExactRat::from_i64(2))))),
        )),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "B".to_string(), args: vec![] }),
            Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Gt, Poly::var(0), Poly::constant(ExactRat::from_i64(5))))),
        )),
    )));
    let mut one_mon = compile_online_lra(&lower_unbounded).unwrap();
    let mut fresh_one = compile_online_lra(&lower_unbounded).unwrap();
    assert_eq!(one_mon.initial_route(), OnlineLraRoute::OneSidedLower);
    assert_eq!(one_mon.past_horizon(), None);
    let mut snap_ab = Snapshot::new();
    snap_ab.insert("A", vec![vec![]]);
    snap_ab.insert("B", vec![vec![]]);
    assert!(matches!(
        one_mon.step(ExactRat::Small { num: 1, den: 0 }, snap_ab.clone()),
        Err(OnlineStepError::InvalidTraceState(_))
    ));
    assert_eq!(one_mon.active_len(), 0);
    assert_eq!(
        one_mon.step(ExactRat::zero(), snap_ab.clone()).unwrap(),
        fresh_one.step(ExactRat::zero(), snap_ab).unwrap()
    );

    // DynamicSharedSince: error at step 0 (`bad_rat` inside snapshot) then disconnected fallback step + retry
    let dyn_f = CoreFormula::ExR(Box::new(CoreFormula::Since(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(4)),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            CoreFormula::Conj(
                Box::new(CoreFormula::Rel { rel: "SegA".to_string(), args: vec![1, 0] }),
                Box::new(CoreFormula::Conj(
                    Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Gt, Poly::var(2), Poly::var(1)))),
                    Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Lt, Poly::var(2), Poly::var(0)))),
                )),
            ),
        ))))),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            CoreFormula::Conj(
                Box::new(CoreFormula::Rel { rel: "SegB".to_string(), args: vec![1, 0] }),
                Box::new(CoreFormula::Conj(
                    Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Ge, Poly::var(2), Poly::var(1)))),
                    Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Le, Poly::var(2), Poly::var(0)))),
                )),
            ),
        ))))),
    )));
    let mut dyn_mon = compile_online_lra(&dyn_f).unwrap();
    let mut fresh_dyn = compile_online_lra(&dyn_f).unwrap();
    let mut bad_seg = Snapshot::new();
    bad_seg.insert(
        "SegB",
        vec![vec![ExactRat::zero(), ExactRat::Small { num: 1, den: 0 }]],
    );
    assert!(matches!(
        dyn_mon.step(ExactRat::zero(), bad_seg),
        Err(OnlineStepError::InvalidTraceState(_))
    ));
    assert!(!dyn_mon.in_fallback());
    assert_eq!(dyn_mon.active_len(), 0);
    let mut split_seg = Snapshot::new();
    split_seg.insert(
        "SegB",
        vec![
            vec![ExactRat::zero(), ExactRat::one()],
            vec![ExactRat::from_i64(3), ExactRat::from_i64(4)],
        ],
    );
    assert_eq!(
        dyn_mon.step(ExactRat::zero(), split_seg.clone()).unwrap(),
        fresh_dyn.step(ExactRat::zero(), split_seg).unwrap()
    );
    assert!(dyn_mon.in_fallback());

    // 2. Finding #4: Verify read-only accessors across all 6 privatized structures
    let iv_pos = Interval::closed(ExactRat::one(), ExactRat::from_i64(5));
    let mut sq = SinceQueue::new(iv_pos.clone());
    assert_eq!(sq.interval(), &iv_pos);
    assert_eq!(sq.anchors_len(), 0);
    assert!(sq.anchors_vec().is_empty());
    assert!(!sq.step_in_place(ExactRat::zero(), true, true));
    assert_eq!(sq.anchors_len(), 1);
    assert_eq!(sq.anchors_vec(), vec![ExactRat::zero()]);
    assert!(sq.step_in_place(ExactRat::one(), true, false));
    assert!(sq.allocated_capacity() >= 1);

    let iv_zero = Interval::closed(ExactRat::zero(), ExactRat::from_i64(4));
    let mut sa = SingleAnchor::new(iv_zero.clone()).unwrap();
    assert_eq!(sa.interval(), &iv_zero);
    assert!(!sa.has_anchor());
    assert_eq!(sa.latest(), &None);
    assert!(sa.step(ExactRat::from_i64(2), true, true));
    assert!(sa.has_anchor());
    assert_eq!(sa.latest(), &Some(ExactRat::from_i64(2)));

    let mut wb = WindowBuffer::new();
    assert!(wb.is_empty());
    assert_eq!(wb.len(), 0);
    assert_eq!(wb.base_idx(), 0);
    wb.push(ExactRat::from_i64(1), 10);
    wb.push(ExactRat::from_i64(6), 20);
    assert!(!wb.is_empty());
    assert_eq!(wb.len(), 2);
    assert_eq!(wb.ts_vec(), vec![ExactRat::from_i64(1), ExactRat::from_i64(6)]);
    assert_eq!(wb.payloads(), &[10, 20]);
    assert_eq!(
        wb.evict(&ExactRat::from_i64(3), &ExactRat::from_i64(6), &ExactRat::from_i64(3)),
        1
    );
    assert_eq!(wb.base_idx(), 1);
    assert_eq!(wb.ts_vec(), vec![ExactRat::from_i64(6)]);
    assert_eq!(wb.payloads(), &[20]);
    assert!(wb.allocated_capacity() >= 2);

    let mut os_lo = OneSidedSharedSinceDeque::try_new(iv_zero.clone(), None).unwrap();
    assert_eq!(os_lo.interval(), &iv_zero);
    assert_eq!(os_lo.const_upper(), &None);
    assert!(os_lo.is_empty());
    assert_eq!(os_lo.len(), 0);
    assert!(os_lo.step(&OneSidedLowerInput {
        ts: ExactRat::zero(),
        alpha_guard: true,
        alpha_lo: None,
        beta_guard: true,
        beta_lo: Some(LowerBound::Finite {
            val: ExactRat::one(),
            strict: false,
        }),
    }));
    assert!(!os_lo.is_empty());
    assert_eq!(os_lo.len(), 1);
    assert!(os_lo.allocated_capacity() >= 1);

    let mut os_hi = OneSidedUpperSharedSinceDeque::try_new(iv_zero.clone(), None).unwrap();
    assert_eq!(os_hi.interval(), &iv_zero);
    assert_eq!(os_hi.const_lower(), &None);
    assert!(os_hi.is_empty());
    assert_eq!(os_hi.len(), 0);
    assert!(os_hi.step(&OneSidedUpperInput {
        ts: ExactRat::zero(),
        alpha_guard: true,
        alpha_hi: None,
        beta_guard: true,
        beta_hi: Some(UpperBound::Finite {
            val: ExactRat::from_i64(3),
            strict: false,
        }),
    }));
    assert!(!os_hi.is_empty());
    assert_eq!(os_hi.len(), 1);
    assert!(os_hi.allocated_capacity() >= 1);

    let mut swag = CongrSwagDeque::new();
    assert!(swag.is_empty());
    assert_eq!(swag.len(), 0);
    assert_eq!(swag.front_len(), 0);
    assert_eq!(swag.back_len(), 0);
    assert_eq!(swag.current(), CrtState::Any);
    swag.push(
        ExactRat::zero(),
        CrtState::from_mod(&ExactInt::from_i64(4), &ExactInt::from_i64(1)),
    );
    assert!(!swag.is_empty());
    assert_eq!(swag.len(), 1);
    assert_eq!(swag.back_len(), 1);
    assert_eq!(swag.front_len(), 0);
    assert_eq!(swag.to_seq_vec().len(), 1);
    assert!(swag.allocated_capacity() >= 1);

    // 3. Finding #6: Parallel Co-Ranked Block Merge (`O(n)` work, `O(log n)` span) + parallel
    //    `try_scale_i128` LCM scaling vs naive sequential `partition_point` oracle.
    let mut xs = Vec::with_capacity(2200);
    let mut ys = Vec::with_capacity(1900);
    for i in 0..2200usize {
        xs.push((i / 3) * 2);
    }
    for j in 0..1900usize {
        ys.push((j / 2) * 2 + (j % 3));
    }
    ys.sort();

    for right_first in [false, true] {
        let got = merge_ranks(right_first, &xs, &ys);
        let expected: Vec<usize> = ys
            .iter()
            .map(|y| {
                xs.partition_point(|x| if right_first { x < y } else { x <= y })
            })
            .collect();
        assert_eq!(got, expected, "merge_ranks mismatch for right_first={right_first}");

        for probe in [0, 1, 7, 255, 512, 1999, xs.len() + ys.len()] {
            let (i, j) = co_rank(right_first, probe, &xs, &ys);
            assert_eq!(i + j, probe.min(xs.len() + ys.len()));
            assert!(i <= xs.len() && j <= ys.len());
            if i > 0 && j < ys.len() {
                assert!(if right_first { xs[i - 1] < ys[j] } else { xs[i - 1] <= ys[j] });
            }
            if j > 0 && i < xs.len() {
                assert!(!if right_first { xs[i] < ys[j - 1] } else { xs[i] <= ys[j - 1] });
            }
        }
    }

    // Parallel LCM scaling + `compute_bounds_merge` / `parallel_since` parity across >256 non-integer rationals
    let mut rng = Lcg(0xBEEF_CAFE_2026_0707);
    let mut rat_ts = Vec::with_capacity(1200);
    let mut theta = Vec::with_capacity(1200);
    let mut eta = Vec::with_capacity(1200);
    let mut cur = ExactRat::zero();
    for _ in 0..1200 {
        if !rng.gen_bool(1, 5) {
            cur = cur.add(&ExactRat::new(rng.gen_range(1, 7) as i128, 6));
        }
        rat_ts.push(cur.clone());
        theta.push(rng.gen_bool(4, 5));
        eta.push(rng.gen_bool(1, 4));
    }
    let iv_mix = Interval {
        left: ExactRat::new(1, 3),
        right: RightBound::Finite(ExactRat::new(17, 4)),
        left_open: true,
        right_open: false,
    };
    let merged_bounds = compute_bounds_merge(&rat_ts, &iv_mix);
    let bsearch_bounds = crv_parallel::compute_bounds_bsearch(&rat_ts, &iv_mix);
    assert_eq!(merged_bounds, bsearch_bounds);

    let out_merge = parallel_since(&rat_ts, &theta, &eta, &iv_mix);
    let out_bsearch =
        crv_parallel::parallel_since_with_mode(&rat_ts, &theta, &eta, &iv_mix, ScanMode::BinarySearch);
    assert_eq!(out_merge, out_bsearch);
}

fn seq_since_oracle(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    let mut out = Vec::with_capacity(ts.len());
    for i in 0..ts.len() {
        let mut ok = false;
        for j in (0..=i).rev() {
            if j < i && !theta[j + 1] {
                break;
            }
            let d = ts[i].sub(&ts[j]);
            if eta[j] && iv.contains(&d) {
                ok = true;
                break;
            }
        }
        out.push(ok);
    }
    out
}

fn seq_until_oracle(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    let mut out = Vec::with_capacity(ts.len());
    for i in 0..ts.len() {
        let mut ok = false;
        for j in i..ts.len() {
            if j > i && !theta[j - 1] {
                break;
            }
            let d = ts[j].sub(&ts[i]);
            if eta[j] && iv.contains(&d) {
                ok = true;
                break;
            }
        }
        out.push(ok);
    }
    out
}

#[test]
fn test21_wave14_offline_zero_copy_and_lia_allocated_capacity() {
    // 1. Major #2: verify zero-copy views & all intermediate/output Vec element types have no drop glue.
    const _: () = {
        assert!(!std::mem::needs_drop::<TsView<'static>>());
        assert!(!std::mem::needs_drop::<BoolView<'static>>());
        assert!(!std::mem::needs_drop::<i128>());
        assert!(!std::mem::needs_drop::<usize>());
        assert!(!std::mem::needs_drop::<(usize, usize)>());
        assert!(!std::mem::needs_drop::<bool>());
    };
    assert!(!std::mem::needs_drop::<TsView<'_>>());
    assert!(!std::mem::needs_drop::<BoolView<'_>>());

    let seq_until_ref = seq_until_oracle;
    let seq_since_ref = seq_since_oracle;

    let big_step = ExactRat::new(1, i128::MAX).mul(&ExactRat::new(1, 7));
    let big_hi = ExactRat::new(4, i128::MAX).mul(&ExactRat::new(1, 7));
    assert!(matches!(big_step, ExactRat::Big(_)));

    let big_trace: Vec<ExactRat> = (0..520usize)
        .scan(ExactRat::zero(), |acc, i| {
            if i % 4 != 0 {
                *acc = acc.add(&big_step);
            }
            Some(acc.clone())
        })
        .collect();
    let big_theta: Vec<bool> = (0..520usize).map(|i| i % 19 != 0).collect();
    let big_eta: Vec<bool> = (0..520usize).map(|i| i % 6 == 0).collect();

    let tied_ts = vec![
        ExactRat::zero(),
        ExactRat::zero(),
        ExactRat::new(1, 2),
        ExactRat::new(1, 2),
        ExactRat::from_i64(2),
        ExactRat::from_i64(2),
        ExactRat::from_i64(2),
    ];
    let tied_theta = vec![true, true, true, true, false, true, true];
    let tied_eta = vec![false, true, false, true, true, false, true];

    let single_ts = vec![ExactRat::new(3, 5)];
    let single_th = vec![true];
    let single_et = vec![true];

    let intervals = [
        Interval::closed(ExactRat::zero(), ExactRat::zero()),
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(2)),
        Interval {
            left: ExactRat::new(1, 2),
            right: RightBound::Finite(ExactRat::from_i64(2)),
            left_open: true,
            right_open: true,
        },
        Interval::unbounded(ExactRat::from_i64(1), false),
        Interval::unbounded(ExactRat::zero(), true),
        Interval::closed(big_step, big_hi),
    ];

    let traces: [(&[ExactRat], &[bool], &[bool]); 4] = [
        (&[], &[], &[]),
        (&single_ts, &single_th, &single_et),
        (&tied_ts, &tied_theta, &tied_eta),
        (&big_trace, &big_theta, &big_eta),
    ];

    for (ts, th, et) in traces {
        for iv in &intervals {
            let s_merge = parallel_since(ts, th, et, iv);
            let s_bsearch = parallel_since_with_mode(ts, th, et, iv, ScanMode::BinarySearch);
            let s_ref = seq_since_ref(ts, th, et, iv);
            assert_eq!(s_merge, s_ref);
            assert_eq!(s_bsearch, s_ref);

            let u_merge = parallel_until(ts, th, et, iv);
            let u_bsearch = parallel_until_with_mode(ts, th, et, iv, ScanMode::BinarySearch);
            let u_ref = seq_until_ref(ts, th, et, iv);
            assert_eq!(u_merge, u_ref);
            assert_eq!(u_bsearch, u_ref);

            let b_m = compute_bounds_merge(ts, iv);
            let b_b = compute_bounds_bsearch(ts, iv);
            assert_eq!(b_m, b_b);
        }
    }

    // 2. Minor #7: `LiaHellyDeque::allocated_capacity()` includes `congr_swag.allocated_capacity()`,
    //    not just live `congr_swag.len()`.
    let mut deque = LiaHellyDeque::new(ExactRat::from_i64(5), CrtState::Any);
    for _ in 0..1024 {
        let c = LiaHellyContribution {
            ts: ExactRat::zero(),
            guard_ok: true,
            opt_lower: None,
            opt_upper: None,
            opt_congr: Some((4, ExactInt::from_i64(1))),
            opt_excl: None,
        };
        assert!(deque.step_in_place(&c));
    }
    assert_eq!(deque.congr_swag_len(), 1024);
    assert!(deque.congr_swag_allocated_capacity() >= 1024);
    assert_eq!(deque.allocated_capacity(), deque.congr_swag_allocated_capacity());

    // Advance past window expiration so all 1,024 tied contributions expire (`congr_swag_len() == 0`).
    let expire_c = LiaHellyContribution {
        ts: ExactRat::from_i64(100),
        guard_ok: true,
        opt_lower: None,
        opt_upper: None,
        opt_congr: None,
        opt_excl: None,
    };
    assert!(deque.step_in_place(&expire_c));
    assert_eq!(deque.congr_swag_len(), 0);
    assert!(deque.congr_swag_allocated_capacity() >= 1024);
    assert_eq!(deque.allocated_capacity(), deque.congr_swag_allocated_capacity());
    assert!(deque.allocated_capacity() >= 1024);
}

#[test]
fn test22_wave15_deep_32768_online_router_open_vars_and_small_interval_parity() {
    // 1. Round-13 Major #1: verify 32,768-deep Neg / Disj / Conj online monitors compile,
    //    step, clone, Debug-format, query metrics, and drop safely on a bounded 2 MiB stack.
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            use crv_core::{ArithAtom, CmpOp, IntArithAtom, IntPoly, Poly};

            let lra_true = CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::Const(ExactRat::zero()),
                Poly::Const(ExactRat::zero()),
            ));
            let lra_false = CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::Const(ExactRat::zero()),
                Poly::Const(ExactRat::from_i64(1)),
            ));
            let lra_prev = CoreFormula::Prev(
                Interval::closed_point(ExactRat::zero()),
                Box::new(lra_true.clone()),
            );

            let mut lra_neg = lra_prev.clone();
            let mut lra_disj = lra_prev.clone();
            let mut lra_conj = lra_prev;
            for _ in 0..32_768usize {
                lra_neg = CoreFormula::Neg(Box::new(lra_neg));
                lra_disj = CoreFormula::Disj(Box::new(lra_disj), Box::new(lra_false.clone()));
                lra_conj = CoreFormula::Conj(Box::new(lra_conj), Box::new(lra_true.clone()));
            }

            for deep_lra in [lra_neg, lra_disj, lra_conj] {
                let mut m = compile_online_lra(&deep_lra)
                    .expect("32,768-deep closed LRA monitor must compile on 2 MiB stack");
                let _cap0 = m.allocated_capacity();
                let _len0 = m.active_len();
                let mut m_clone = m.clone();
                let dbg = format!("{m_clone:?}");
                assert!(!dbg.is_empty());

                assert_eq!(m.step(ExactRat::zero(), Snapshot::new()), Ok(false));
                assert_eq!(m.step(ExactRat::zero(), Snapshot::new()), Ok(true));
                assert_eq!(m_clone.step(ExactRat::zero(), Snapshot::new()), Ok(false));
                assert_eq!(m_clone.step(ExactRat::zero(), Snapshot::new()), Ok(true));
                assert!(m.active_len() >= 1);
                assert!(m.allocated_capacity() >= m.active_len());
                drop(m);
                drop(m_clone);
                drop(deep_lra);
            }

            let lia_true = IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::constant(ExactInt::zero()),
                IntPoly::constant(ExactInt::zero()),
            ));
            let lia_false = IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::constant(ExactInt::zero()),
                IntPoly::constant(ExactInt::from_i64(1)),
            ));
            let lia_prev = IntFormula::Prev(
                Interval::closed_point(ExactRat::zero()),
                Box::new(lia_true.clone()),
            );

            let mut lia_neg = lia_prev.clone();
            let mut lia_disj = lia_prev.clone();
            let mut lia_conj = lia_prev;
            for _ in 0..32_768usize {
                lia_neg = IntFormula::Neg(Box::new(lia_neg));
                lia_disj = IntFormula::Disj(Box::new(lia_disj), Box::new(lia_false.clone()));
                lia_conj = IntFormula::Conj(Box::new(lia_conj), Box::new(lia_true.clone()));
            }

            for deep_lia in [lia_neg, lia_disj, lia_conj] {
                let mut m = compile_online_lia(&deep_lia)
                    .expect("32,768-deep closed LIA monitor must compile on 2 MiB stack");
                let _cap0 = m.allocated_capacity();
                let _len0 = m.active_len();
                let mut m_clone = m.clone();
                let dbg = format!("{m_clone:?}");
                assert!(!dbg.is_empty());

                assert_eq!(m.step(ExactRat::zero(), IntSnapshot::new()), Ok(false));
                assert_eq!(m.step(ExactRat::zero(), IntSnapshot::new()), Ok(true));
                assert_eq!(m_clone.step(ExactRat::zero(), IntSnapshot::new()), Ok(false));
                assert_eq!(m_clone.step(ExactRat::zero(), IntSnapshot::new()), Ok(true));
                assert!(m.active_len() >= 1);
                assert!(m.allocated_capacity() >= m.active_len());
                drop(m);
                drop(m_clone);
                drop(deep_lia);
            }

            // Round-14 Minor `m2`: verify O(N) compilation (no Theta(N^2) temporal rescanning)
            // on 65,536-deep LRA & LIA Neg chains and mixed temporal + deep temporal-free subtrees.
            let mut lra_neg_65k = CoreFormula::Prev(
                Interval::closed_point(ExactRat::zero()),
                Box::new(lra_true.clone()),
            );
            let mut lra_pure_32k = lra_true.clone();
            for i in 0..65_536usize {
                lra_neg_65k = CoreFormula::Neg(Box::new(lra_neg_65k));
                if i < 32_768usize {
                    lra_pure_32k = CoreFormula::Neg(Box::new(lra_pure_32k));
                }
            }
            let lra_mixed = CoreFormula::Conj(
                Box::new(CoreFormula::Prev(
                    Interval::closed_point(ExactRat::zero()),
                    Box::new(lra_true.clone()),
                )),
                Box::new(lra_pure_32k),
            );
            for fast_lra in [lra_neg_65k, lra_mixed] {
                let t0 = std::time::Instant::now();
                let mut m = compile_online_lra(&fast_lra)
                    .expect("65k/32k LRA monitor compiles in O(N) on 2 MiB stack");
                assert!(
                    t0.elapsed() < std::time::Duration::from_secs(5),
                    "compile_online_lra took {:?}",
                    t0.elapsed()
                );
                assert_eq!(m.step(ExactRat::zero(), Snapshot::new()), Ok(false));
                assert_eq!(m.step(ExactRat::zero(), Snapshot::new()), Ok(true));
                drop(m);
                drop(fast_lra);
            }

            let mut lia_neg_65k = IntFormula::Prev(
                Interval::closed_point(ExactRat::zero()),
                Box::new(lia_true.clone()),
            );
            let mut lia_pure_32k = lia_true.clone();
            for i in 0..65_536usize {
                lia_neg_65k = IntFormula::Neg(Box::new(lia_neg_65k));
                if i < 32_768usize {
                    lia_pure_32k = IntFormula::Neg(Box::new(lia_pure_32k));
                }
            }
            let lia_mixed = IntFormula::Conj(
                Box::new(IntFormula::Prev(
                    Interval::closed_point(ExactRat::zero()),
                    Box::new(lia_true.clone()),
                )),
                Box::new(lia_pure_32k),
            );
            for fast_lia in [lia_neg_65k, lia_mixed] {
                let t0 = std::time::Instant::now();
                let mut m = compile_online_lia(&fast_lia)
                    .expect("65k/32k LIA monitor compiles in O(N) on 2 MiB stack");
                assert!(
                    t0.elapsed() < std::time::Duration::from_secs(5),
                    "compile_online_lia took {:?}",
                    t0.elapsed()
                );
                assert_eq!(m.step(ExactRat::zero(), IntSnapshot::new()), Ok(false));
                assert_eq!(m.step(ExactRat::zero(), IntSnapshot::new()), Ok(true));
                drop(m);
                drop(fast_lia);
            }
        })
        .expect("spawn 2 MiB test thread");
    handle.join().expect("2 MiB stack thread panicked/overflowed");

    // 2. Round-13 Minor #4: open formulas with unbound variables (Var / Tp) must be rejected at
    //    online router compilation time rather than zero-extended at evaluation time.
    let open_lra_cases = [
        CoreFormula::Atom(crv_core::ArithAtom::new(
            crv_core::CmpOp::Eq,
            crv_core::Poly::Var(1),
            crv_core::Poly::Const(ExactRat::zero()),
        )),
        CoreFormula::Tp(1),
        CoreFormula::ExR(Box::new(CoreFormula::Atom(crv_core::ArithAtom::new(
            crv_core::CmpOp::Eq,
            crv_core::Poly::Var(1),
            crv_core::Poly::Const(ExactRat::zero()),
        )))),
    ];
    for f in &open_lra_cases {
        assert!(
            compile_online_lra(f).is_err(),
            "open LRA formula must be rejected by compile_online_lra"
        );
    }

    let open_lia_cases = [
        IntFormula::Atom(crv_core::IntArithAtom::cmp(
            crv_core::CmpOp::Eq,
            crv_core::IntPoly::var(1),
            crv_core::IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Tp(1),
        IntFormula::ExZ(Box::new(IntFormula::Tp(1))),
    ];
    for f in &open_lia_cases {
        assert!(
            compile_online_lia(f).is_err(),
            "open LIA formula must be rejected by compile_online_lia"
        );
    }

    // 3. Round-13 Minor #2: closed [1/i128::MAX, 2/(i128::MAX - 2)] (n = 2, 128, 257) and extreme
    //    i128::MIN / i128::MAX timestamps remain exact across MergeRank and BinarySearch.
    let small_overflow_iv = Interval::closed(
        ExactRat::new(1, i128::MAX),
        ExactRat::new(2, i128::MAX - 2),
    );
    let step_lo = ExactRat::new(1, i128::MAX);
    let step_hi = ExactRat::new(1, i128::MAX - 2);
    for n in [2usize, 128, 257] {
        let mut ts = Vec::with_capacity(n);
        let mut theta = Vec::with_capacity(n);
        let mut eta = Vec::with_capacity(n);
        let mut cur = ExactRat::zero();
        for idx in 0..n {
            if idx > 0 {
                cur = cur.add(if idx % 2 == 1 { &step_lo } else { &step_hi });
            }
            ts.push(cur.clone());
            theta.push(idx % 9 != 4);
            eta.push(idx % 4 == 0 || idx + 1 == n);
        }
        assert_eq!(
            compute_bounds_merge(&ts, &small_overflow_iv),
            compute_bounds_bsearch(&ts, &small_overflow_iv)
        );
        let s_m = parallel_since_with_mode(&ts, &theta, &eta, &small_overflow_iv, ScanMode::MergeRank);
        let s_b =
            parallel_since_with_mode(&ts, &theta, &eta, &small_overflow_iv, ScanMode::BinarySearch);
        let s_r = seq_since_oracle(&ts, &theta, &eta, &small_overflow_iv);
        assert_eq!(s_m, s_r);
        assert_eq!(s_b, s_r);

        let u_m = parallel_until_with_mode(&ts, &theta, &eta, &small_overflow_iv, ScanMode::MergeRank);
        let u_b =
            parallel_until_with_mode(&ts, &theta, &eta, &small_overflow_iv, ScanMode::BinarySearch);
        let u_r = seq_until_oracle(&ts, &theta, &eta, &small_overflow_iv);
        assert_eq!(u_m, u_r);
        assert_eq!(u_b, u_r);
    }

    let extreme_ts = [
        ExactRat::Small {
            num: i128::MIN,
            den: 1,
        },
        ExactRat::new(-3, 4),
        ExactRat::zero(),
        ExactRat::new(3, 4),
        ExactRat::Small {
            num: i128::MAX,
            den: 1,
        },
    ];
    let extreme_th = [true, true, false, true, true];
    let extreme_et = [true, false, true, false, true];
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(2));
    assert_eq!(
        parallel_since_with_mode(&extreme_ts, &extreme_th, &extreme_et, &iv, ScanMode::MergeRank),
        parallel_since_with_mode(&extreme_ts, &extreme_th, &extreme_et, &iv, ScanMode::BinarySearch)
    );
    assert_eq!(
        parallel_until_with_mode(&extreme_ts, &extreme_th, &extreme_et, &iv, ScanMode::MergeRank),
        parallel_until_with_mode(&extreme_ts, &extreme_th, &extreme_et, &iv, ScanMode::BinarySearch)
    );
}
