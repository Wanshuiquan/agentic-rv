use vstd::prelude::*;

verus! {

spec fn is_square_two(x: real) -> bool {
    x * x == 2real
}

#[verifier::spinoff_prover]
proof fn fixed_wrapped()
    ensures exists|x: real| #![trigger is_square_two(x)] is_square_two(x),
{
    reveal(is_square_two);
}

#[verifier::spinoff_prover]
proof fn fixed_nonlinear()
    ensures exists|x: real| #![trigger Seq::<real>::empty().push(x)] x * x == 2real,
{
    assert(exists|x: real| #![trigger Seq::<real>::empty().push(x)] x * x == 2real)
        by (nonlinear_arith);
}

}

fn main() {}
