//! Fork-join combinators and parallel inclusive prefix-max scan tree
//! extracted from `crv-lean/CrvBlock4/ScanTree.lean` and `CrvBlock4/DualScan.lean`.

use rayon::prelude::*;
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

/// Verified sequential inclusive prefix-max scan for `codes.len() <= PAR_THRESHOLD`.
pub fn prefix_max_seq(codes: &[usize]) -> (res: Vec<usize>)
    ensures
        res@.len() == codes@.len(),
        forall|i: int| 0 <= i < res@.len() ==> (#[trigger] res@[i]) == prefix_max_spec(codes@, i),
{
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let mut acc: usize = 0;
    while i < codes.len()
        invariant
            0 <= i <= codes@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]) == prefix_max_spec(codes@, k),
            i > 0 ==> acc == prefix_max_spec(codes@, i - 1),
        decreases codes@.len() - i,
    {
        let c = codes[i];
        let next = if i == 0 || c > acc { c } else { acc };
        acc = next;
        out.push(next);
        i += 1;
    }
    out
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
    if n <= PAR_THRESHOLD {
        return prefix_max_seq(codes);
    }
    let mut out = vec![0usize; n];
    scan_max_par(codes, &mut out, 0);
    out
}

} // verus!

const PAR_THRESHOLD: usize = 256;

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
    // Two-pass chunked parallel scan: O(n) work and O(log n) span without redundant left reductions.
    let chunk_maxes: Vec<usize> = codes
        .par_chunks(PAR_THRESHOLD)
        .map(|chunk| chunk.iter().copied().max().unwrap_or(0))
        .collect();
    let mut chunk_prefixes = vec![0usize; chunk_maxes.len()];
    scan_max_par(&chunk_maxes, &mut chunk_prefixes, incoming);
    out.par_chunks_mut(PAR_THRESHOLD)
        .zip(codes.par_chunks(PAR_THRESHOLD))
        .enumerate()
        .for_each(|(cid, (o_chunk, c_chunk))| {
            let mut acc = if cid == 0 {
                incoming
            } else {
                chunk_prefixes[cid - 1]
            };
            for (dst, &src) in o_chunk.iter_mut().zip(c_chunk.iter()) {
                if src > acc {
                    acc = src;
                }
                *dst = acc;
            }
        });
}
