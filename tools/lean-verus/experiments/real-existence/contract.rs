
// Appended only to the isolated copy of nra_rqc.rs. This never calls the
// decision procedure, whose residual contract would beg the question.
verus! {
spec fn sqrt2_model(z: real) -> bool {
    z*z == 2real && z > 1real
}

#[verifier::spinoff_prover]
fn sqrt2_contract_probe() -> (phi: BoolNRA)
    ensures
        bool_nra_wf_spec(phi),
        nra_decide_1_spec(phi) == (exists|z: real| sqrt2_model(z)),
{
    let a = vec![ExactRat::from_i64(-2), ExactRat::zero(), ExactRat::one()];
    let b = vec![ExactRat::from_i64(-1), ExactRat::one()];
    let left = BoolNRA::Atom { poly: UniPolyRat { coeffs: a }, op: CmpOp::Eq };
    let right = BoolNRA::Atom { poly: UniPolyRat { coeffs: b }, op: CmpOp::Gt };
    let phi = BoolNRA::Conj(Box::new(left), Box::new(right));
    proof {
        assert forall|i: int| 0 <= i < a@.len() implies (#[trigger] a@[i]).wf() by {
            assert(i == 0 || i == 1 || i == 2);
        }
        assert forall|i: int| 0 <= i < b@.len() implies (#[trigger] b@[i]).wf() by {
            assert(i == 0 || i == 1);
        }
        assert(bool_nra_wf_spec(left) && bool_nra_wf_spec(right));
        assert forall|q: ExactRat| #[trigger] q.view_rat().1 == 1
            implies real_value(q) == q.view_rat().0 as real by {
            assert(real_value(q) == q.view_rat().0 as real) by (nonlinear_arith)
                requires q.view_rat().1 == 1;
        }
        assert(real_value(a@[0]) == -2real && real_value(a@[1]) == 0real && real_value(a@[2]) == 1real);
        assert(real_value(b@[0]) == -1real && real_value(b@[1]) == 1real);
        assert forall|z: real| #[trigger] bool_nra_eval_spec(phi,z) == sqrt2_model(z) by {
            lemma_quadratic_value(a@,z);
            lemma_affine_poly_eval(b@,z);
            assert(nra_eval_poly_spec(a@,z) == z*z - 2real) by (nonlinear_arith)
                requires nra_eval_poly_spec(a@,z) ==
                         real_value(a@[0]) + real_value(a@[1])*z + real_value(a@[2])*z*z,
                    real_value(a@[0]) == -2real, real_value(a@[1]) == 0real, real_value(a@[2]) == 1real;
            assert(nra_eval_poly_spec(b@,z) == z - 1real) by (nonlinear_arith)
                requires nra_eval_poly_spec(b@,z) == real_value(b@[0]) + z*real_value(b@[1]),
                    real_value(b@[0]) == -1real, real_value(b@[1]) == 1real;
            assert(bool_nra_eval_spec(left,z) == (z*z == 2real));
            assert(bool_nra_eval_spec(right,z) == (z > 1real));
        }
        if nra_decide_1_spec(phi) {
            let z = choose|z: real| bool_nra_eval_spec(phi,z);
            assert(sqrt2_model(z));
        }
        if exists|z: real| sqrt2_model(z) {
            let z = choose|z: real| sqrt2_model(z);
            assert(bool_nra_eval_spec(phi,z));
        }
    }
    phi
}
}

verus! {
/// The input and result are rational. The postcondition refers to the same
/// real-valued Horner semantics as the generated one-dimensional predicate.
#[verifier::spinoff_prover]
fn sqrt2_contract_check_bracket(p: &UniPolyRat, a: &ExactRat, b: &ExactRat) -> (ok: bool)
    requires
        a.wf(),
        b.wf(),
        forall|i: int| 0 <= i < p.coeffs@.len() ==> (#[trigger] p.coeffs@[i]).wf(),
    ensures
        ok == (real_value(*a) <= real_value(*b)
            && nra_eval_poly_spec(p.coeffs@, real_value(*a)) <= 0real
            && 0real <= nra_eval_poly_spec(p.coeffs@, real_value(*b))),
{
    let va = p.eval_rat(a);
    let vb = p.eval_rat(b);
    let zero = ExactRat::zero();
    proof {
        lemma_affine_rat_eq(a.view_rat(),b.view_rat());
        lemma_affine_rat_eq(va.view_rat(),zero.view_rat());
        lemma_affine_rat_eq(zero.view_rat(),vb.view_rat());
        assert(real_value(zero) == 0real) by (nonlinear_arith)
            requires zero.view_rat() == (0int,1int);
    }
    a.le_rat(b) && va.le_rat(&zero) && zero.le_rat(&vb)
}
}
