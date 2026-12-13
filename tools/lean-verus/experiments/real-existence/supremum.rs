use vstd::prelude::*;
verus! {
spec fn in_square_set(x: real) -> bool { 0real <= x && x*x <= 2real }
spec fn upper_square_set(y: real) -> bool {
    forall|x: real| #[trigger] in_square_set(x) ==> x <= y
}
spec fn supremum_square_set(y: real) -> bool {
    upper_square_set(y) && (forall|b: real| #[trigger] upper_square_set(b) ==> y <= b)
}

proof fn square_set_nonempty_and_bounded()
    ensures in_square_set(0real), upper_square_set(2real),
{
    assert(in_square_set(0real)) by (nonlinear_arith);
    assert forall|x: real| #[trigger] in_square_set(x) implies x <= 2real by {
        assert(x <= 2real) by (nonlinear_arith) requires 0real <= x, x*x <= 2real;
    }
}

proof fn a_square_set_supremum_squares_to_two(y: real)
    requires supremum_square_set(y),
    ensures y*y == 2real,
{
    square_set_nonempty_and_bounded();
    assert(0real <= y <= 2real);
    if y*y < 2real {
        let d = (2real-y*y)/(2real*y+2real);
        assert(0real < d <= 1real && (2real*y+2real)*d == 2real-y*y) by (nonlinear_arith)
            requires d == (2real-y*y)/(2real*y+2real), 0real <= y, y*y < 2real;
        let x = y+d;
        assert(x > y && x*x < 2real) by (nonlinear_arith)
            requires x == y+d, 0real < d <= 1real, (2real*y+2real)*d == 2real-y*y;
        assert(in_square_set(x));
        assert(x <= y);
    } else if y*y > 2real {
        let d = (y*y-2real)/(2real*y+1real);
        assert(0real < d < y && (2real*y+1real)*d == y*y-2real) by (nonlinear_arith)
            requires d == (y*y-2real)/(2real*y+1real), 0real <= y, y*y > 2real;
        let b = y-d;
        assert(0real <= b < y && b*b > 2real) by (nonlinear_arith)
            requires b == y-d, 0real < d < y, (2real*y+1real)*d == y*y-2real;
        assert forall|x: real| #[trigger] in_square_set(x) implies x <= b by {
            assert(x <= b) by (nonlinear_arith) requires 0real <= b, b*b > 2real, 0real <= x, x*x <= 2real;
        }
        assert(upper_square_set(b));
        assert(y <= b);
    }
}
}
fn main() {}
