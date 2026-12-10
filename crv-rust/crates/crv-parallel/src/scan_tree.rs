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
    scan_max_par_alloc(codes)
}

} // verus!

const PAR_THRESHOLD: usize = 256;

fn scan_max_par_alloc(codes: &[usize]) -> Vec<usize> {
    let n = codes.len();
    let mut out = Vec::with_capacity(n);
    (0..n).into_par_iter().map(|_| 0usize).collect_into_vec(&mut out);
    scan_max_par(codes, &mut out, 0);
    out
}

enum ScanTree<T: Send> {
    Leaf {
        max: usize,
        tag: Option<T>,
    },
    Branch {
        max: usize,
        split: usize,
        left: Option<Box<ScanTree<T>>>,
        right: Option<Box<ScanTree<T>>>,
        tag: Option<T>,
    },
}

impl<T: Send> Drop for ScanTree<T> {
    fn drop(&mut self) {
        #[inline]
        fn drain_node<T: Send>(node: &mut ScanTree<T>, stack: &mut Vec<Box<ScanTree<T>>>) {
            match node {
                ScanTree::Leaf { tag, .. } => {
                    drop(tag.take());
                }
                ScanTree::Branch {
                    left, right, tag, ..
                } => {
                    drop(tag.take());
                    if let Some(r) = right.take() {
                        stack.push(r);
                    }
                    if let Some(l) = left.take() {
                        stack.push(l);
                    }
                }
            }
        }
        if matches!(self, ScanTree::Leaf { .. }) {
            return;
        }
        if let ScanTree::Branch { left, right, .. } = self {
            if left.is_none() && right.is_none() {
                return;
            }
        }
        let mut stack: Vec<Box<ScanTree<T>>> = Vec::new();
        drain_node(self, &mut stack);
        while let Some(mut boxed) = stack.pop() {
            drain_node(&mut boxed, &mut stack);
        }
    }
}

impl<T: Send + Clone> Clone for ScanTree<T> {
    fn clone(&self) -> Self {
        enum Op<'a, T: Send> {
            Enter(&'a ScanTree<T>),
            ExitBranch {
                max: usize,
                split: usize,
                has_left: bool,
                has_right: bool,
                tag: Option<T>,
            },
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ScanTree<T>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ScanTree::Leaf { max, tag } => vals.push(ScanTree::Leaf {
                        max: *max,
                        tag: tag.clone(),
                    }),
                    ScanTree::Branch {
                        max,
                        split,
                        left,
                        right,
                        tag,
                    } => {
                        ops.push(Op::ExitBranch {
                            max: *max,
                            split: *split,
                            has_left: left.is_some(),
                            has_right: right.is_some(),
                            tag: tag.clone(),
                        });
                        if let Some(r) = right.as_deref() {
                            ops.push(Op::Enter(r));
                        }
                        if let Some(l) = left.as_deref() {
                            ops.push(Op::Enter(l));
                        }
                    }
                },
                Op::ExitBranch {
                    max,
                    split,
                    has_left,
                    has_right,
                    tag,
                } => {
                    let right = if has_right {
                        Some(Box::new(vals.pop().unwrap()))
                    } else {
                        None
                    };
                    let left = if has_left {
                        Some(Box::new(vals.pop().unwrap()))
                    } else {
                        None
                    };
                    vals.push(ScanTree::Branch {
                        max,
                        split,
                        left,
                        right,
                        tag,
                    });
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl<T: Send + core::fmt::Debug> core::fmt::Debug for ScanTree<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a, T: Send> {
            Enter(&'a ScanTree<T>),
            Str(&'static str),
            Usize(usize),
            OptTag(&'a Option<T>),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Usize(v) => write!(f, "{v}")?,
                Tok::OptTag(t) => core::fmt::Debug::fmt(t, f)?,
                Tok::Enter(node) => match node {
                    ScanTree::Leaf { max, tag } => {
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::OptTag(tag));
                        stack.push(Tok::Str(", tag: "));
                        stack.push(Tok::Usize(*max));
                        stack.push(Tok::Str("Leaf { max: "));
                    }
                    ScanTree::Branch {
                        max,
                        split,
                        left,
                        right,
                        tag,
                    } => {
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::OptTag(tag));
                        stack.push(Tok::Str(", tag: "));
                        if let Some(r) = right.as_deref() {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Enter(r));
                            stack.push(Tok::Str("Some("));
                        } else {
                            stack.push(Tok::Str("None"));
                        }
                        stack.push(Tok::Str(", right: "));
                        if let Some(l) = left.as_deref() {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Enter(l));
                            stack.push(Tok::Str("Some("));
                        } else {
                            stack.push(Tok::Str("None"));
                        }
                        stack.push(Tok::Str(", left: "));
                        stack.push(Tok::Usize(*split));
                        stack.push(Tok::Str(", split: "));
                        stack.push(Tok::Usize(*max));
                        stack.push(Tok::Str("Branch { max: "));
                    }
                },
            }
        }
        Ok(())
    }
}

impl<T: Send> ScanTree<T> {
    fn max(&self) -> usize {
        match self {
            ScanTree::Leaf { max, .. } | ScanTree::Branch { max, .. } => *max,
        }
    }
}

fn scan_leaf_seq(codes: &[usize], out: &mut [usize], incoming: usize) {
    let mut acc = incoming;
    for (dst, &src) in out.iter_mut().zip(codes.iter()) {
        if src > acc {
            acc = src;
        }
        *dst = acc;
    }
}

fn build_scan_tree_with<T: Send, F: Fn() -> T + Sync>(codes: &[usize], make_tag: &F) -> Box<ScanTree<T>> {
    if codes.len() <= PAR_THRESHOLD {
        return Box::new(ScanTree::Leaf {
            max: codes.iter().copied().max().unwrap_or(0),
            tag: Some(make_tag()),
        });
    }
    let mid_chunks = codes.len().div_ceil(PAR_THRESHOLD) / 2;
    let split = mid_chunks * PAR_THRESHOLD;
    let (left_c, right_c) = codes.split_at(split);
    let (left, right) = rayon::join(
        || build_scan_tree_with(left_c, make_tag),
        || build_scan_tree_with(right_c, make_tag),
    );
    let max = left.max().max(right.max());
    Box::new(ScanTree::Branch {
        max,
        split,
        left: Some(left),
        right: Some(right),
        tag: Some(make_tag()),
    })
}

fn down_sweep_scan_tree<T: Send>(
    mut tree: Box<ScanTree<T>>,
    codes: &[usize],
    out: &mut [usize],
    incoming: usize,
) {
    match &mut *tree {
        ScanTree::Leaf { tag, .. } => {
            let taken_tag = tag.take();
            drop(tree);
            drop(taken_tag);
            scan_leaf_seq(codes, out, incoming);
        }
        ScanTree::Branch {
            max: _,
            split,
            left,
            right,
            tag,
        } => {
            let split = *split;
            let left_tree = left.take();
            let right_tree = right.take();
            let taken_tag = tag.take();
            let left_max = left_tree.as_deref().map_or(0, ScanTree::max);
            let right_incoming = incoming.max(left_max);
            drop(tree);
            let (left_c, right_c) = codes.split_at(split);
            let (left_o, right_o) = out.split_at_mut(split);
            rayon::join(
                || {
                    drop(taken_tag);
                    if let Some(l) = left_tree {
                        down_sweep_scan_tree(l, left_c, left_o, incoming);
                    } else {
                        scan_leaf_seq(left_c, left_o, incoming);
                    }
                },
                || {
                    if let Some(r) = right_tree {
                        down_sweep_scan_tree(r, right_c, right_o, right_incoming);
                    } else {
                        scan_leaf_seq(right_c, right_o, right_incoming);
                    }
                },
            );
        }
    }
}

/// Binary-tree Blelloch up-sweep/down-sweep parallel inclusive prefix-max scan
/// (`O(n)` total work and `O(log n)` Fork-Join DAG span in pure safe Rust;
/// `Box<ScanTree>` nodes are consumed by value and dropped in parallel during `down_sweep_scan_tree`).
fn scan_max_par(codes: &[usize], out: &mut [usize], incoming: usize) {
    if codes.len() <= PAR_THRESHOLD {
        scan_leaf_seq(codes, out, incoming);
        return;
    }
    let tree = build_scan_tree_with(codes, &|| ());
    down_sweep_scan_tree(tree, codes, out, incoming);
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    struct DropCounter(Arc<AtomicUsize>);

    impl Drop for DropCounter {
        fn drop(&mut self) {
            self.0.fetch_sub(1, Ordering::SeqCst);
        }
    }

    #[test]
    fn down_sweep_drops_all_scan_tree_nodes_in_parallel_before_return() {
        let mut codes = Vec::with_capacity(262_144usize);
        (0..262_144usize)
            .into_par_iter()
            .map(|i| (i.wrapping_mul(2654435761) >> 16) & 0xffff)
            .collect_into_vec(&mut codes);
        let live = Arc::new(AtomicUsize::new(0));
        let created = Arc::new(AtomicUsize::new(0));

        let tree = build_scan_tree_with(&codes, &|| {
            live.fetch_add(1, Ordering::SeqCst);
            created.fetch_add(1, Ordering::SeqCst);
            DropCounter(Arc::clone(&live))
        });

        let total_nodes = created.load(Ordering::SeqCst);
        assert_eq!(total_nodes, 2047);
        assert_eq!(live.load(Ordering::SeqCst), total_nodes);

        let mut out = vec![0usize; codes.len()];
        down_sweep_scan_tree(tree, &codes, &mut out, 0);

        // All 2047 Box<ScanTree> nodes must already be dropped across the parallel sweep
        // before `down_sweep_scan_tree` returns, leaving zero sequential cleanup.
        assert_eq!(live.load(Ordering::SeqCst), 0);

        let mut acc = 0usize;
        for (i, &c) in codes.iter().enumerate() {
            acc = acc.max(c);
            assert_eq!(out[i], acc, "mismatch at index {i}");
        }
    }

    #[test]
    fn scan_tree_deep_iterative_clone_debug_and_drop_on_small_stack() {
        let handle = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut tree = Box::new(ScanTree::Leaf {
                    max: 42,
                    tag: Some(0usize),
                });
                for step in 1..40_000usize {
                    let right = if step % 2 == 0 {
                        Some(Box::new(ScanTree::Leaf {
                            max: step,
                            tag: Some(step),
                        }))
                    } else {
                        None
                    };
                    tree = Box::new(ScanTree::Branch {
                        max: 42 + step,
                        split: step,
                        left: Some(tree),
                        right,
                        tag: Some(step),
                    });
                }
                let cloned = tree.clone();
                let dbg = format!("{cloned:?}");
                assert!(dbg.contains("Branch"));
                assert_eq!(cloned.max(), 42 + 39_999);
                drop(cloned);
                drop(tree);
            })
            .expect("spawn 2 MiB thread");
        handle.join().expect("deep ScanTree clone/debug/drop overflowed");
    }
}
