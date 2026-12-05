//! Fork-join combinators and parallel inclusive prefix-max scan tree
//! extracted from `crv-lean/CrvBlock4/ScanTree.lean` and `CrvBlock4/DualScan.lean`.

use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub fn par_join<A: Send, B: Send, FA: FnOnce() -> A + Send, FB: FnOnce() -> B + Send>(
    a: FA,
    b: FB,
) -> (res: (A, B))
    requires
        a.requires(()),
        b.requires(()),
    ensures
        call_ensures(a, (), res.0),
        call_ensures(b, (), res.1),
{
    rayon::join(a, b)
}

pub open spec fn prefix_max_spec(codes: Seq<usize>, i: int) -> usize
    decreases i,
{
    if i <= 0 {
        if codes.len() > 0 { codes[0] } else { 0 }
    } else {
        let prev = prefix_max_spec(codes, i - 1);
        if prev >= codes[i] { prev } else { codes[i] }
    }
}

/// Parallel divide-and-conquer inclusive prefix-max scan over `usize` witness codes
/// (`O(n)` work, `O(log n)` span above leaf threshold).
#[verifier::external_body]
pub fn prefix_max_scan(codes: &[usize]) -> (res: Vec<usize>)
    ensures
        res@.len() == codes@.len(),
        forall|i: int| 0 <= i < res@.len() ==> (#[trigger] res@[i]) == prefix_max_spec(codes@, i),
{
    let n = codes.len();
    if n == 0 {
        return Vec::new();
    }
    let mut out = vec![0usize; n];
    scan_max_par(codes, &mut out, 0);
    out
}

} // verus!

const PAR_THRESHOLD: usize = 256;

fn reduce_max_par(codes: &[usize]) -> usize {
    if codes.len() <= PAR_THRESHOLD {
        let mut acc = 0usize;
        for &c in codes {
            if c > acc {
                acc = c;
            }
        }
        return acc;
    }
    let mid = codes.len() / 2;
    let (left, right) = codes.split_at(mid);
    let (lmax, rmax) = rayon::join(|| reduce_max_par(left), || reduce_max_par(right));
    lmax.max(rmax)
}

fn scan_max_par(codes: &[usize], out: &mut [usize], incoming: usize) {
    if codes.len() <= PAR_THRESHOLD {
        let mut acc = incoming;
        for (dst, &src) in out.iter_mut().zip(codes.iter()) {
            if src > acc {
                acc = src;
            }
            *dst = acc;
        }
        return;
    }
    let mid = codes.len() / 2;
    let (c_left, c_right) = codes.split_at(mid);
    let (o_left, o_right) = out.split_at_mut(mid);
    let left_total = incoming.max(reduce_max_par(c_left));
    rayon::join(
        || scan_max_par(c_left, o_left, incoming),
        || scan_max_par(c_right, o_right, left_total),
    );
}
