// Included in an isolated copy of lia_compiler.rs by lia-resource-regression.sh.
verus! {

#[derive(Clone, Copy)]
enum ProjectionCase {
    OneSided,
    MixedOnZero,
    MixedOffZero,
    Alternating,
}

spec fn witness_z(case: ProjectionCase) -> int {
    match case {
        ProjectionCase::MixedOffZero | ProjectionCase::Alternating => 0,
        _ => 1,
    }
}

spec fn witness_y(case: ProjectionCase) -> int {
    match case {
        ProjectionCase::MixedOffZero | ProjectionCase::Alternating => 254,
        _ => 0,
    }
}

fn resource_witness_clause(
    bound: i64,
    case: ProjectionCase,
    Ghost(trace): Ghost<IntIndexedTrace>,
) -> (p: LiaQueryPlan)
    requires
        bound <= 255,
    ensures
        presburger_query_env_len(2, p) == 0,
        presburger_eval_affine_query(p, trace, 0, 0, 1, seq![witness_z(case), witness_y(case)]),
        case == ProjectionCase::Alternating ==> forall|z: int|
            #[trigger] presburger_eval_affine_query(p, trace, 0, 0, 1, seq![z] + seq![0int]) ==>
            if bound == 255 { 16_384 * z <= 16383 } else { 16_384 * z >= bound },
{
    let lhs = ConstIntAffineExpr::Add(
        Box::new(ConstIntAffineExpr::Smul(
            ExactInt::from_i64(16_384),
            Box::new(ConstIntAffineExpr::Var(0)),
        )),
        Box::new(ConstIntAffineExpr::Var(1)),
    );
    let (op, constant) = match case {
        ProjectionCase::MixedOnZero if bound == 255 => (CmpOp::Le, 16_384),
        ProjectionCase::MixedOffZero if bound == 255 => (CmpOp::Le, 16_383),
        ProjectionCase::Alternating if bound == 255 => (CmpOp::Le, 16_383),
        _ => (CmpOp::Ge, bound),
    };
    let rhs = ConstIntAffineExpr::Const(ExactInt::from_i64(constant));
    proof {
        reveal_with_fuel(presburger_affine_env_len, 4);
        assert(presburger_affine_env_len(2, lhs) == 0);
        assert(presburger_affine_env_len(2, rhs) == 0);
        reveal_with_fuel(presburger_eval_affine, 4);
        let bindings = seq![witness_z(case), witness_y(case)];
        assert(presburger_env_at(bindings, 0) == witness_z(case));
        assert(presburger_env_at(bindings, 1) == witness_y(case));
        let value = 16_384 * witness_z(case) + witness_y(case);
        assert(presburger_eval_affine(lhs, bindings) == value);
        assert(presburger_eval_affine(rhs, bindings) == constant);
        assert(cmp_eval_int_spec(op, value, constant as int));
    }
    let node = LiaQueryPlan::Atom(ConstIntAtom::Cmp { op, lhs, rhs });
    proof {
        if case == ProjectionCase::Alternating {
            assert forall|z: int| #[trigger] presburger_eval_affine_query(node, trace, 0, 0, 1, seq![z] + seq![0int]) implies
                if bound == 255 { 16_384 * z <= 16383 } else { 16_384 * z >= bound } by {
                reveal_with_fuel(presburger_eval_affine, 4);
                let e = seq![z] + seq![0int];
                assert(presburger_env_at(e, 0) == z);
                assert(presburger_env_at(e, 1) == 0);
                assert(presburger_eval_affine(lhs, e) == 16_384 * z);
            }
        }
    }
    node
}

#[verifier::spinoff_prover]
proof fn no_satisfying_integer(clauses: LiaQueryPlan, trace: IntIndexedTrace, env: Seq<int>)
    requires
        forall|z: int| !(#[trigger] presburger_eval_affine_query(clauses, trace, 0, 0, 1, seq![z] + env)),
    ensures
        !presburger_eval_affine_query(LiaQueryPlan::Project(Box::new(clauses)), trace, 0, 0, 1, env),
{
    // The recursive projection uses the singleton sequence as its trigger.
    // Match it here so the solver can rule out its symbolic witness.
    assert forall|z: int| !presburger_eval_affine_query(
        clauses, trace, 0, 0, 1, (#[trigger] Seq::<int>::empty().push(z)) + env
    ) by {
        assert(!presburger_eval_affine_query(clauses, trace, 0, 0, 1, seq![z] + env));
    }
}

// The first three cases test two nested existential projections. Each clause
// gives a lower bound except the last clause in the mixed cases, which gives
// an upper bound. The alternating case negates the inner mixed projection
// and uses y = 0 to witness that no z satisfies all the clauses.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn resource_witness(case: ProjectionCase) -> (result: Result<bool, LiaEvalError>)
    ensures
        result == Err(LiaEvalError::InvalidPlan) || result == Ok(true),
{
    let snapshot = IntSnapshot { relations: Arc::new(Vec::new()) };
    let trace = IntIndexedTrace {
        range: None,
        ts: vec![ExactRat::zero()],
        snapshots: vec![snapshot],
        base_idx: 0,
    };
    let mut clauses = resource_witness_clause(0, case, Ghost(trace));
    let mut k: i64 = 1;
    while k < 256
        invariant
            1 <= k <= 256,
            case == ProjectionCase::Alternating ==> forall|z: int|
                #[trigger] presburger_eval_affine_query(clauses, trace, 0, 0, 1, seq![z] + seq![0int]) ==> (k < 255 || (k == 255 && z >= 1)),
            presburger_query_env_len(2, clauses) == 0,
            presburger_eval_affine_query(clauses, trace, 0, 0, 1, seq![witness_z(case), witness_y(case)]),
            int_trace_wf_spec(trace),
            int_trace_len_spec(trace) == 1,
            trace.ts_spec()[0].view_rat() == (0int, 1int),
        decreases 256 - k,
    {
        let next = resource_witness_clause(k, case, Ghost(trace));
        let ghost prior = clauses;
        clauses = LiaQueryPlan::Conj(Box::new(clauses), Box::new(next));
        proof {
            if case == ProjectionCase::Alternating {
                assert forall|z: int| #[trigger] presburger_eval_affine_query(clauses, trace, 0, 0, 1, seq![z] + seq![0int])
                    implies (k + 1 < 255 || (k + 1 == 255 && z >= 1)) by {
                    let v = seq![z] + seq![0int];
                    assert(presburger_eval_affine_query(prior, trace, 0, 0, 1, v));
                    assert(presburger_eval_affine_query(next, trace, 0, 0, 1, v));
                    if k == 255 {
                        assert(z >= 1);
                        assert(16_384 * z <= 16383);
                    } else if k == 254 {
                        assert(16_384 * z >= 254);
                    }
                }
            }
        }
        k += 1;
    }
    let inner = LiaQueryPlan::Project(Box::new(clauses));
    let outer = if matches!(case, ProjectionCase::Alternating) {
        LiaQueryPlan::Project(Box::new(LiaQueryPlan::Neg(Box::new(inner))))
    } else {
        LiaQueryPlan::Project(Box::new(inner))
    };
    let body = LiaExecutableQuery::Affine(outer);
    proof {
        reveal_with_fuel(presburger_query_env_len, 6);
        assert(lia_query_min_env_spec(body) == 0);
    }
    let plan = LiaCTRAPlan { body, past: ExactRat::zero(), future: ExactRat::zero() };
    if !lia_query_is_wf(&plan.body) {
        return Err(LiaEvalError::InvalidPlan);
    }
    let env = Vec::<ExactInt>::new();
    proof {
        assert(plan.wf());
        assert(int_trace_wf_spec(trace));
        assert(int_trace_len_spec(trace) == 1);
        if case == ProjectionCase::Alternating {
            let y = 0int;
            assert(seq![y] + Seq::<int>::empty() =~= seq![y]);
            assert(k == 256);
            assert forall|z: int| !(#[trigger] presburger_eval_affine_query(clauses, trace, 0, 0, 1, seq![z] + seq![0int])) by {
                assert(presburger_eval_affine_query(clauses, trace, 0, 0, 1, seq![z] + seq![0int]) ==> (k < 255 || (k == 255 && z >= 1)));
            }
            no_satisfying_integer(clauses, trace, seq![0int]);
            assert(!presburger_eval_affine_query(inner, trace, 0, 0, 1, seq![y]));
            assert(presburger_eval_affine_query(LiaQueryPlan::Neg(Box::new(inner)), trace, 0, 0, 1, seq![y]));
        } else {
            let z = witness_z(case);
            let y = witness_y(case);
            assert(seq![z] + seq![y] =~= seq![z, y]);
            assert(seq![y] + Seq::<int>::empty() =~= seq![y]);
            assert(presburger_eval_affine_query(inner, trace, 0, 0, 1, seq![y]));
        }
        assert(presburger_eval_affine_query(outer, trace, 0, 0, 1, Seq::<int>::empty()));
        assert(window_bounds(trace.ts_spec(), 0, plan.past_spec(), plan.future_spec(), 0, 1));
        assert(env@.map_values(|v: ExactInt| v.view_int()).len() == 0);
        assert(eval_lia_plan_spec(plan, trace, 0, env@));
    }
    let result = try_eval_lia_plan(&plan, &trace, 0, env.as_slice());
    proof {
        assert(result == Ok(true));
    }
    result
}

} // verus!

#[cfg(test)]
mod resource_regression {
    use super::*;

    #[test]
    fn one_sided_projection_succeeds_under_memory_limit() {
        assert_eq!(resource_witness(ProjectionCase::OneSided), Ok(true));
    }

    #[test]
    fn mixed_projection_on_zero_slice_succeeds_under_memory_limit() {
        assert_eq!(resource_witness(ProjectionCase::MixedOnZero), Ok(true));
    }

    #[test]
    fn mixed_projection_off_zero_slice_succeeds_under_memory_limit() {
        assert_eq!(resource_witness(ProjectionCase::MixedOffZero), Ok(true));
    }

    #[test]
    fn alternating_projection_succeeds_under_memory_limit() {
        assert_eq!(resource_witness(ProjectionCase::Alternating), Ok(true));
    }

    #[test]
    fn longer_existential_blocks_succeed_under_memory_limit() {
        let trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::default()], 0).unwrap();
        let literal = |x| IntPoly::Const(ExactInt::from_i64(x));
        for variables in [3, 4, 8, 17, 32] {
            let lhs = (1..variables).fold(literal(16_384).mul(IntPoly::Var(0)),
                |lhs, v| lhs.add(IntPoly::Var(v)));
            let clauses = (0..256).map(|bound| {
                let (op, threshold) =
                    if bound == 255 { (CmpOp::Le, 16_383) } else { (CmpOp::Ge, bound) };
                IntFormula::Atom(IntArithAtom::Cmp {
                    op, lhs: lhs.clone(), rhs: literal(threshold),
                })
            });
            let body = clauses.reduce(|p, q| IntFormula::Conj(Box::new(p), Box::new(q))).unwrap();
            let formula = (0..variables).fold(body, |body, _| IntFormula::ExZ(Box::new(body)));
            let plan = compile_lia(&formula).unwrap();
            // The assignment z=0, y=254 and all other coordinates zero
            // satisfies these inequalities. Every variable occurs syntactically.
            assert_eq!(try_eval_lia_plan(&plan, &trace, 0, &[]), Ok(true));
        }
    }

    #[test]
    fn compare_bounded_projections_with_exhaustive_search() {
        use ConstIntAffineExpr::{Add, Const, Smul, Var};
        use LiaQueryPlan::{Atom, Conj, Disj, Neg, Project};
        let trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::default()], 0).unwrap();
        let and = |p, q| Conj(Box::new(p), Box::new(q));
        let or = |p, q| Disj(Box::new(p), Box::new(q));
        let no = |p| Neg(Box::new(p));
        let int_lit = |v| Const(ExactInt::from_i64(v));
        let cmp = |lhs, op, rhs| {
            Atom(ConstIntAtom::Cmp {
                op,
                lhs,
                rhs: int_lit(rhs),
            })
        };
        let range = |i| and(cmp(Var(i), CmpOp::Ge, -3), cmp(Var(i), CmpOp::Le, 3));
        let scale = |i, k| Smul(ExactInt::from_i64(k), Box::new(Var(i)));
        let mut n = 0;
        // Both coordinates are bounded to [-3, 3]. Under negation the guard
        // ensures a witness exists for every y outside that domain.
        for a in [-3i64, -2, 1, 2] {
            for b in [-2i64, -1, 1, 3] {
                for c in [-4i64, -1, 0, 1, 5, 7] {
                    for neg in [false, true] {
                        let lhs = Add(Box::new(scale(0, a)), Box::new(scale(1, b)));
                        let band = and(cmp(lhs.clone(), CmpOp::Ge, c), cmp(lhs, CmpOp::Le, c + 3));
                        let residue = Atom(ConstIntAtom::Congr {
                            expr: Add(Box::new(Var(0)), Box::new(scale(1, -1))),
                            modulus: 3,
                            rem: ExactInt::from_i64(c),
                        });
                        let allowed = and(band, or(residue, cmp(Var(0), CmpOp::Eq, 0)));
                        let guarded = if neg {
                            or(no(range(1)), allowed)
                        } else {
                            and(range(1), allowed)
                        };
                        let inside = Project(Box::new(and(range(0), guarded)));
                        let query = Project(Box::new(if neg { no(inside) } else { inside }));
                        let expected = (-3i64..=3).any(|y| {
                            let found = (-3i64..=3).any(|z| {
                                (c..=c + 3).contains(&(a * z + b * y))
                                    && (z == 0 || (z - y - c).rem_euclid(3) == 0)
                            });
                            found != neg
                        });
                        // Force both candidate storage policies.
                        for threshold in [0, usize::MAX] {
                            let got = query.eval_project(&trace, 0, &[], threshold).unwrap().0;
                            assert_eq!(
                                got, expected,
                                "a={a} b={b} c={c} neg={neg} threshold={threshold}"
                            );
                        }
                        n += 1;
                    }
                }
            }
        }
        assert_eq!(n, 192);
    }
}
