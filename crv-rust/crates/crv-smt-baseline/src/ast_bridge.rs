use std::collections::HashSet;
use std::fs::File;
use std::io::Read;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use crv_bench::z3_oracle::{
    collect_smtlib_tokens, future_window_index_range, past_window_index_range,
};
use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{
    CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, Interval, Poly, RightBound, Snapshot,
};
use crv_cuda::HellyEventInput;
use num_bigint::BigInt;
use z3::ast::{Ast, Bool, Dynamic, Int, Real, exists_const};

static FRESH_SYMBOL_NONCE: AtomicU64 = AtomicU64::new(0);
static URANDOM: Mutex<Option<File>> = Mutex::new(None);
static FALLBACK_EPOCH: OnceLock<Instant> = OnceLock::new();

#[derive(Default)]
struct EnvAvoidSet {
    decl_names: HashSet<String>,
    raw_non_app_blobs: Vec<String>,
}

impl EnvAvoidSet {
    fn contains_symbol(&self, cand: &str) -> bool {
        self.decl_names.contains(cand)
            || self.raw_non_app_blobs.iter().any(|blob| blob.contains(cand))
    }
}

fn try_read_random_bytes_with<R, F>(
    slot: &Mutex<Option<R>>,
    mut opener: F,
    bytes: &mut [u8; 16],
) -> bool
where
    R: Read,
    F: FnMut() -> std::io::Result<R>,
{
    let mut guard = match slot.lock() {
        Ok(g) => g,
        Err(poisoned) => {
            // Discard any potentially corrupted handle if a prior holder panicked,
            // and clear the poison bit so subsequent healthy cached handles stay intact.
            let mut g = poisoned.into_inner();
            *g = None;
            slot.clear_poison();
            g
        }
    };

    let was_cached = guard.is_some();
    if guard.is_none() {
        match opener() {
            Ok(file) => *guard = Some(file),
            Err(_) => return false,
        }
    }

    if guard
        .as_mut()
        .is_some_and(|file| file.read_exact(bytes).is_ok())
    {
        return true;
    }

    // Discard broken or short-reading handle so subsequent calls can re-open cleanly.
    *guard = None;

    if was_cached {
        if let Ok(mut fresh) = opener() {
            if fresh.read_exact(bytes).is_ok() {
                *guard = Some(fresh);
                return true;
            }
        }
    }

    false
}

fn random_hex32_with<R, F>(slot: &Mutex<Option<R>>, opener: F) -> (String, bool)
where
    R: Read,
    F: FnMut() -> std::io::Result<R>,
{
    let mut bytes = [0u8; 16];
    if try_read_random_bytes_with(slot, opener, &mut bytes) {
        let val = u128::from_be_bytes(bytes);
        return (format!("{val:032x}"), true);
    }

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let inst_nanos = FALLBACK_EPOCH.get_or_init(Instant::now).elapsed().as_nanos();
    let stack_addr = (&bytes as *const [u8; 16] as usize) as u64;
    let nonce = FRESH_SYMBOL_NONCE.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id() as u64;

    let s1 = (nanos as u64)
        ^ ((nanos >> 64) as u64).rotate_left(17)
        ^ pid.rotate_left(7)
        ^ stack_addr;
    let s2 = (inst_nanos as u64)
        ^ ((inst_nanos >> 64) as u64).rotate_left(29)
        ^ nonce.wrapping_mul(0x9e37_79b9_7f4a_7c15);

    let splitmix64 = |mut z: u64| -> u64 {
        z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    let lo = splitmix64(s1 ^ splitmix64(s2));
    let hi = splitmix64(s2 ^ splitmix64(lo));
    let combined = ((hi as u128) << 64) | (lo as u128);
    (format!("{combined:032x}"), false)
}

fn random_hex32() -> String {
    random_hex32_with(&URANDOM, || File::open("/dev/urandom")).0
}

/// Collects all Z3 declaration names and non-App AST printouts reachable in
/// `roots` using safe DAG traversal.
fn collect_env_avoid_set<T: Ast>(roots: &[T]) -> EnvAvoidSet {
    let mut avoid = EnvAvoidSet::default();
    if roots.is_empty() {
        return avoid;
    }
    let mut visited: HashSet<Dynamic> = HashSet::new();
    let mut stack: Vec<Dynamic> = roots.iter().map(|r| Dynamic::from_ast(r)).collect();

    while let Some(node) = stack.pop() {
        if !visited.insert(node.clone()) {
            continue;
        }
        if let Ok(decl) = node.safe_decl() {
            avoid.decl_names.insert(decl.name());
            stack.extend(node.children());
        } else {
            let s = node.to_string();
            collect_smtlib_tokens(&s, &mut avoid.decl_names);
            avoid.raw_non_app_blobs.push(s);
        }
    }
    avoid
}

fn next_collision_free_name(prefix: &str, avoid: &mut EnvAvoidSet) -> String {
    loop {
        let id = FRESH_SYMBOL_NONCE.fetch_add(1, Ordering::Relaxed);
        let hex32 = random_hex32();
        let name = format!("__crv_b_{prefix}_{hex32}_{id}");
        if !avoid.contains_symbol(&name) {
            avoid.decl_names.insert(name.clone());
            return name;
        }
    }
}

fn mint_fresh_real(prefix: &str, avoid: &mut EnvAvoidSet) -> Real {
    let name = next_collision_free_name(prefix, avoid);
    Real::new_const(name)
}

fn mint_fresh_int(prefix: &str, avoid: &mut EnvAvoidSet) -> Int {
    let name = next_collision_free_name(prefix, avoid);
    Int::new_const(name)
}

/// Converts an `ExactRat` to an exact `z3::ast::Real` without `i64` truncation.
pub fn exact_rat_to_real(r: &ExactRat) -> Real {
    match r {
        ExactRat::Small { num, den } => {
            Real::from_rational_str(&num.to_string(), &den.to_string())
                .expect("ExactRat::Small must be a valid rational")
        }
        ExactRat::Big(big) => Real::from_big_rational(&big.0),
    }
}

/// Converts an `ExactInt` to an exact `z3::ast::Int` without `i64` truncation.
pub fn exact_int_to_int(v: &ExactInt) -> Int {
    match v {
        ExactInt::Small(i) => Int::from_i128(*i),
        ExactInt::Big(big) => Int::from_big_int(&big.0),
    }
}

pub fn cmp_op_real(op: CmpOp, lhs: &Real, rhs: &Real) -> Bool {
    match op {
        CmpOp::Eq => lhs.eq(rhs),
        CmpOp::Ne => lhs.eq(rhs).not(),
        CmpOp::Lt => lhs.lt(rhs),
        CmpOp::Le => lhs.le(rhs),
        CmpOp::Gt => lhs.gt(rhs),
        CmpOp::Ge => lhs.ge(rhs),
    }
}

pub fn cmp_op_int(op: CmpOp, lhs: &Int, rhs: &Int) -> Bool {
    match op {
        CmpOp::Eq => lhs.eq(rhs),
        CmpOp::Ne => lhs.eq(rhs).not(),
        CmpOp::Lt => lhs.lt(rhs),
        CmpOp::Le => lhs.le(rhs),
        CmpOp::Gt => lhs.gt(rhs),
        CmpOp::Ge => lhs.ge(rhs),
    }
}

pub fn bool_and(items: &[Bool]) -> Bool {
    match items.len() {
        0 => Bool::from_bool(true),
        1 => items[0].clone(),
        _ => {
            let refs: Vec<&Bool> = items.iter().collect();
            Bool::and(&refs)
        }
    }
}

pub fn bool_or(items: &[Bool]) -> Bool {
    match items.len() {
        0 => Bool::from_bool(false),
        1 => items[0].clone(),
        _ => {
            let refs: Vec<&Bool> = items.iter().collect();
            Bool::or(&refs)
        }
    }
}

fn real_add(items: &[Real]) -> Real {
    match items.len() {
        0 => Real::from_rational(0, 1),
        1 => items[0].clone(),
        _ => Real::add(items),
    }
}

fn real_mul(items: &[Real]) -> Real {
    match items.len() {
        0 => Real::from_rational(1, 1),
        1 => items[0].clone(),
        _ => Real::mul(items),
    }
}

fn int_add(items: &[Int]) -> Int {
    match items.len() {
        0 => Int::from_i64(0),
        1 => items[0].clone(),
        _ => Int::add(items),
    }
}

fn int_mul(items: &[Int]) -> Int {
    match items.len() {
        0 => Int::from_i64(1),
        1 => items[0].clone(),
        _ => Int::mul(items),
    }
}

fn exact_rat_is_wf(r: &ExactRat) -> bool {
    match r {
        ExactRat::Small { den, .. } => *den > 0,
        ExactRat::Big(big) => big.den_bigint() > &BigInt::from(0),
    }
}

fn interval_is_wf(iv: &Interval) -> bool {
    exact_rat_is_wf(&iv.left)
        && match &iv.right {
            RightBound::Finite(u) => exact_rat_is_wf(u),
            RightBound::Infinite => true,
        }
        && iv.is_well_formed()
}

fn try_exact_rat_to_real(r: &ExactRat) -> Result<Real, String> {
    if !exact_rat_is_wf(r) {
        return Err("non-well-formed ExactRat".to_string());
    }
    match r {
        ExactRat::Small { num, den } => {
            Real::from_rational_str(&num.to_string(), &den.to_string())
                .ok_or_else(|| format!("invalid ExactRat::Small {num}/{den}"))
        }
        ExactRat::Big(big) => Ok(Real::from_big_rational(&big.0)),
    }
}

enum EnvSlice<'a, T> {
    Forward(&'a [T]),
    Reversed(&'a [T]),
}

impl<T> Clone for EnvSlice<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for EnvSlice<'_, T> {}

impl<'a, T> EnvSlice<'a, T> {
    fn len(self) -> usize {
        match self {
            EnvSlice::Forward(s) | EnvSlice::Reversed(s) => s.len(),
        }
    }

    fn get(self, idx: usize) -> Result<&'a T, String> {
        let len = self.len();
        let opt = match self {
            EnvSlice::Forward(s) => s.get(idx),
            EnvSlice::Reversed(s) => len.checked_sub(1 + idx).and_then(|pos| s.get(pos)),
        };
        opt.ok_or_else(|| format!("de Bruijn variable index {idx} out of bounds for env len {len}"))
    }
}

fn validate_poly_with_len(p: &Poly, env_len: usize) -> Result<(), String> {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            Poly::Const(q) => {
                if !exact_rat_is_wf(q) {
                    return Err("non-well-formed rational constant in Poly".to_string());
                }
            }
            Poly::Var(v) => {
                if *v >= env_len {
                    return Err(format!(
                        "Poly variable index {v} out of bounds for env len {env_len}"
                    ));
                }
            }
            Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    Ok(())
}

fn validate_int_poly_with_len(p: &IntPoly, env_len: usize) -> Result<(), String> {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            IntPoly::Const(_) => {}
            IntPoly::Var(v) => {
                if *v >= env_len {
                    return Err(format!(
                        "IntPoly variable index {v} out of bounds for env len {env_len}"
                    ));
                }
            }
            IntPoly::Add(a, b) | IntPoly::Sub(a, b) | IntPoly::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    Ok(())
}

fn validate_core_formula(f: &CoreFormula, env_len: usize) -> Result<(), String> {
    let mut stack = vec![(f, env_len)];
    while let Some((node, cur_len)) = stack.pop() {
        match node {
            CoreFormula::Atom(a) => {
                validate_poly_with_len(&a.lhs, cur_len)?;
                validate_poly_with_len(&a.rhs, cur_len)?;
            }
            CoreFormula::Rel { args, .. } => {
                for &v in args {
                    if v >= cur_len {
                        return Err(format!(
                            "CoreFormula::Rel variable index {v} out of bounds for env len {cur_len}"
                        ));
                    }
                }
            }
            CoreFormula::Tp(v) => {
                if *v >= cur_len {
                    return Err(format!(
                        "CoreFormula::Tp variable index {v} out of bounds for env len {cur_len}"
                    ));
                }
            }
            CoreFormula::Neg(p) => stack.push((p, cur_len)),
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push((q, cur_len));
                stack.push((p, cur_len));
            }
            CoreFormula::Prev(iv, p)
            | CoreFormula::Once(iv, p)
            | CoreFormula::Next(iv, p)
            | CoreFormula::Eventually(iv, p) => {
                if !interval_is_wf(iv) {
                    return Err("non-well-formed interval in CoreFormula".to_string());
                }
                stack.push((p, cur_len));
            }
            CoreFormula::Since(iv, p, q) | CoreFormula::Until(iv, p, q) => {
                if !interval_is_wf(iv) {
                    return Err("non-well-formed interval in CoreFormula".to_string());
                }
                stack.push((q, cur_len));
                stack.push((p, cur_len));
            }
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                stack.push((p, cur_len.saturating_add(1)));
            }
        }
    }
    Ok(())
}

fn validate_int_formula(f: &IntFormula, env_len: usize) -> Result<(), String> {
    let mut stack = vec![(f, env_len)];
    while let Some((node, cur_len)) = stack.pop() {
        match node {
            IntFormula::Atom(IntArithAtom::Cmp { lhs, rhs, .. }) => {
                validate_int_poly_with_len(lhs, cur_len)?;
                validate_int_poly_with_len(rhs, cur_len)?;
            }
            IntFormula::Atom(IntArithAtom::Congr { expr, modulus, .. }) => {
                if *modulus == 0 {
                    return Err("zero modulus in IntArithAtom::Congr".to_string());
                }
                validate_int_poly_with_len(expr, cur_len)?;
            }
            IntFormula::Rel { args, .. } => {
                for &v in args {
                    if v >= cur_len {
                        return Err(format!(
                            "IntFormula::Rel variable index {v} out of bounds for env len {cur_len}"
                        ));
                    }
                }
            }
            IntFormula::Tp(v) => {
                if *v >= cur_len {
                    return Err(format!(
                        "IntFormula::Tp variable index {v} out of bounds for env len {cur_len}"
                    ));
                }
            }
            IntFormula::Neg(p) => stack.push((p, cur_len)),
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                stack.push((q, cur_len));
                stack.push((p, cur_len));
            }
            IntFormula::Prev(iv, p)
            | IntFormula::Once(iv, p)
            | IntFormula::Next(iv, p)
            | IntFormula::Eventually(iv, p) => {
                if !interval_is_wf(iv) {
                    return Err("non-well-formed interval in IntFormula".to_string());
                }
                stack.push((p, cur_len));
            }
            IntFormula::Since(iv, p, q) | IntFormula::Until(iv, p, q) => {
                if !interval_is_wf(iv) {
                    return Err("non-well-formed interval in IntFormula".to_string());
                }
                stack.push((q, cur_len));
                stack.push((p, cur_len));
            }
            IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                stack.push((p, cur_len.saturating_add(1)));
            }
        }
    }
    Ok(())
}

pub fn poly_to_real(p: &Poly, env: &[Real]) -> Result<Real, String> {
    poly_to_real_env(p, EnvSlice::Forward(env))
}

fn poly_to_real_env(p: &Poly, env: EnvSlice<'_, Real>) -> Result<Real, String> {
    validate_poly_with_len(p, env.len())?;
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd(usize),
        ExitMul(usize),
        ExitSubChain(usize),
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<Real> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(q) => vals.push(try_exact_rat_to_real(q)?),
                Poly::Var(v) => vals.push(env.get(*v)?.clone()),
                Poly::Add(_, _) => {
                    let mut pending = vec![node];
                    let mut terms = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let Poly::Add(a, b) = cur {
                            pending.push(b);
                            pending.push(a);
                        } else {
                            terms.push(cur);
                        }
                    }
                    ops.push(Op::ExitAdd(terms.len()));
                    for t in terms.into_iter().rev() {
                        ops.push(Op::Enter(t));
                    }
                }
                Poly::Mul(_, _) => {
                    let mut pending = vec![node];
                    let mut factors = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let Poly::Mul(a, b) = cur {
                            pending.push(b);
                            pending.push(a);
                        } else {
                            factors.push(cur);
                        }
                    }
                    ops.push(Op::ExitMul(factors.len()));
                    for fac in factors.into_iter().rev() {
                        ops.push(Op::Enter(fac));
                    }
                }
                Poly::Sub(_, _) => {
                    let mut sub_rhs = Vec::new();
                    let mut head = node;
                    while let Poly::Sub(l, r) = head {
                        sub_rhs.push(r);
                        head = l;
                    }
                    sub_rhs.reverse();
                    ops.push(Op::ExitSubChain(sub_rhs.len()));
                    for r in sub_rhs.into_iter().rev() {
                        ops.push(Op::Enter(r));
                    }
                    ops.push(Op::Enter(head));
                }
            },
            Op::ExitAdd(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(real_add(&items));
            }
            Op::ExitMul(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(real_mul(&items));
            }
            Op::ExitSubChain(sub_len) => {
                let start = vals.len() - (1 + sub_len);
                let items = vals.split_off(start);
                if sub_len == 1 {
                    vals.push(&items[0] - &items[1]);
                } else {
                    let mut sum_terms = Vec::with_capacity(items.len());
                    sum_terms.push(items[0].clone());
                    for r in &items[1..] {
                        sum_terms.push(r.unary_minus());
                    }
                    vals.push(real_add(&sum_terms));
                }
            }
        }
    }
    vals.pop()
        .ok_or_else(|| "internal error: empty Real polynomial stack".to_string())
}

pub fn int_poly_to_int(p: &IntPoly, env: &[Int]) -> Result<Int, String> {
    int_poly_to_int_env(p, EnvSlice::Forward(env))
}

fn int_poly_to_int_env(p: &IntPoly, env: EnvSlice<'_, Int>) -> Result<Int, String> {
    validate_int_poly_with_len(p, env.len())?;
    enum Op<'a> {
        Enter(&'a IntPoly),
        ExitAdd(usize),
        ExitMul(usize),
        ExitSubChain(usize),
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<Int> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntPoly::Const(c) => vals.push(exact_int_to_int(c)),
                IntPoly::Var(v) => vals.push(env.get(*v)?.clone()),
                IntPoly::Add(_, _) => {
                    let mut pending = vec![node];
                    let mut terms = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let IntPoly::Add(a, b) = cur {
                            pending.push(b);
                            pending.push(a);
                        } else {
                            terms.push(cur);
                        }
                    }
                    ops.push(Op::ExitAdd(terms.len()));
                    for t in terms.into_iter().rev() {
                        ops.push(Op::Enter(t));
                    }
                }
                IntPoly::Mul(_, _) => {
                    let mut pending = vec![node];
                    let mut factors = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let IntPoly::Mul(a, b) = cur {
                            pending.push(b);
                            pending.push(a);
                        } else {
                            factors.push(cur);
                        }
                    }
                    ops.push(Op::ExitMul(factors.len()));
                    for fac in factors.into_iter().rev() {
                        ops.push(Op::Enter(fac));
                    }
                }
                IntPoly::Sub(_, _) => {
                    let mut sub_rhs = Vec::new();
                    let mut head = node;
                    while let IntPoly::Sub(l, r) = head {
                        sub_rhs.push(r);
                        head = l;
                    }
                    sub_rhs.reverse();
                    ops.push(Op::ExitSubChain(sub_rhs.len()));
                    for r in sub_rhs.into_iter().rev() {
                        ops.push(Op::Enter(r));
                    }
                    ops.push(Op::Enter(head));
                }
            },
            Op::ExitAdd(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(int_add(&items));
            }
            Op::ExitMul(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(int_mul(&items));
            }
            Op::ExitSubChain(sub_len) => {
                let start = vals.len() - (1 + sub_len);
                let items = vals.split_off(start);
                if sub_len == 1 {
                    vals.push(&items[0] - &items[1]);
                } else {
                    let mut sum_terms = Vec::with_capacity(items.len());
                    sum_terms.push(items[0].clone());
                    for r in &items[1..] {
                        sum_terms.push(r.unary_minus());
                    }
                    vals.push(int_add(&sum_terms));
                }
            }
        }
    }
    vals.pop()
        .ok_or_else(|| "internal error: empty Int polynomial stack".to_string())
}

pub fn int_atom_to_bool(atom: &IntArithAtom, env: &[Int]) -> Result<Bool, String> {
    int_atom_to_bool_env(atom, EnvSlice::Forward(env))
}

fn int_atom_to_bool_env(atom: &IntArithAtom, env: EnvSlice<'_, Int>) -> Result<Bool, String> {
    match atom {
        IntArithAtom::Cmp { op, lhs, rhs } => Ok(cmp_op_int(
            *op,
            &int_poly_to_int_env(lhs, env)?,
            &int_poly_to_int_env(rhs, env)?,
        )),
        IntArithAtom::Congr { expr, modulus, rem } => {
            if *modulus == 0 {
                return Err("zero modulus in IntArithAtom::Congr".to_string());
            }
            let e = int_poly_to_int_env(expr, env)?;
            let r = exact_int_to_int(rem);
            let m = Int::from_big_int(&BigInt::from(*modulus));
            Ok((e - r).modulo(&m).eq(&Int::from_i64(0)))
        }
    }
}

/// Translates a `HellyEventInput` 1D interval + excluded points constraint over `z` into a Z3 `Bool`.
pub fn helly_event_to_bool(ev: &HellyEventInput, z: &Real) -> Bool {
    if !ev.guard_ok {
        return Bool::from_bool(false);
    }
    let mut conjs = Vec::with_capacity(ev.lowers.len() + ev.uppers.len() + ev.excluded.len());
    for lb in &ev.lowers {
        if let LowerBound::Finite { val, strict } = lb {
            let v = exact_rat_to_real(val);
            conjs.push(if *strict { z.gt(&v) } else { z.ge(&v) });
        }
    }
    for ub in &ev.uppers {
        if let UpperBound::Finite { val, strict } = ub {
            let v = exact_rat_to_real(val);
            conjs.push(if *strict { z.lt(&v) } else { z.le(&v) });
        }
    }
    for ex in &ev.excluded {
        let v = exact_rat_to_real(ex);
        conjs.push(z.eq(&v).not());
    }
    bool_and(&conjs)
}

fn strip_even_negs_core(mut cur: &CoreFormula) -> &CoreFormula {
    while let CoreFormula::Neg(inner) = cur {
        if let CoreFormula::Neg(inner2) = inner.as_ref() {
            cur = inner2;
        } else {
            break;
        }
    }
    cur
}

fn strip_even_negs_int(mut cur: &IntFormula) -> &IntFormula {
    while let IntFormula::Neg(inner) = cur {
        if let IntFormula::Neg(inner2) = inner.as_ref() {
            cur = inner2;
        } else {
            break;
        }
    }
    cur
}

/// Translates `(CoreFormula, IndexedTrace, i, env)` directly into an in-process Z3 `Bool` AST,
/// preserving exact `ExR` quantifier scoping under `Neg` and nesting, rejecting out-of-bounds
/// free variables, invalid intervals/rationals, and invalid trace anchors with explicit `Err`.
pub fn translate_core_formula(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env: &[Real],
    depth: &mut usize,
) -> Result<Bool, String> {
    let mut avoid = collect_env_avoid_set(env);
    translate_core_formula_inner(f, trace, i, env, depth, &mut avoid)
}

fn translate_core_formula_inner(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env: &[Real],
    depth: &mut usize,
    used: &mut EnvAvoidSet,
) -> Result<Bool, String> {
    if i >= trace.ts().len() || i >= trace.snapshots().len() || !trace.is_wf() {
        return Err(format!("invalid or out-of-range trace anchor {i} in translate_core_formula"));
    }
    validate_core_formula(f, env.len())?;
    translate_core_formula_inner_prevalidated(f, trace, i, env, depth, used)
}

fn translate_core_formula_inner_prevalidated(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env: &[Real],
    depth: &mut usize,
    used: &mut EnvAvoidSet,
) -> Result<Bool, String> {

    enum Op<'a> {
        Enter { node: &'a CoreFormula, idx: usize },
        ExitNeg,
        ExitAnd(usize),
        ExitOr(usize),
        PushEnv(Real),
        ExitPopEnv,
        ExitExR(Real),
    }

    let mut env_stack: Vec<Real> = env.iter().rev().cloned().collect();
    let mut ops = vec![Op::Enter { node: f, idx: i }];
    let mut vals: Vec<Bool> = Vec::new();

    while let Some(op) = ops.pop() {
        match op {
            Op::PushEnv(r) => env_stack.push(r),
            Op::ExitPopEnv => {
                let _ = env_stack.pop();
            }
            Op::ExitNeg => {
                let v = vals
                    .pop()
                    .ok_or_else(|| "internal error: ExitNeg on empty stack".to_string())?;
                vals.push(v.not());
            }
            Op::ExitAnd(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(bool_and(&items));
            }
            Op::ExitOr(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(bool_or(&items));
            }
            Op::ExitExR(var) => {
                let _ = env_stack.pop();
                let inner = vals
                    .pop()
                    .ok_or_else(|| "internal error: ExitExR on empty stack".to_string())?;
                vals.push(exists_const(&[&var], &[], &inner));
            }
            Op::Enter { mut node, idx } => {
                let mut neg_parity = false;
                while let CoreFormula::Neg(p) = node {
                    neg_parity = !neg_parity;
                    node = p;
                }
                if neg_parity {
                    ops.push(Op::ExitNeg);
                }
                match node {
                    CoreFormula::Neg(_) => unreachable!("stripped above"),
                    CoreFormula::Atom(a) => {
                        let lhs = poly_to_real_env(&a.lhs, EnvSlice::Reversed(&env_stack))?;
                        let rhs = poly_to_real_env(&a.rhs, EnvSlice::Reversed(&env_stack))?;
                        vals.push(cmp_op_real(a.op, &lhs, &rhs));
                    }
                    CoreFormula::Rel { rel, args } => {
                        let env_view = EnvSlice::Reversed(&env_stack);
                        let mut arg_vars = Vec::with_capacity(args.len());
                        for &v in args {
                            arg_vars.push(env_view.get(v)?.clone());
                        }
                        let tuples = trace.snapshots()[idx].tuples_for(rel);
                        let mut branches = Vec::new();
                        for t in tuples {
                            if t.len() == arg_vars.len() {
                                let mut eqs = Vec::with_capacity(arg_vars.len());
                                for (var, val) in arg_vars.iter().zip(t.iter()) {
                                    eqs.push(var.eq(&try_exact_rat_to_real(val)?));
                                }
                                branches.push(bool_and(&eqs));
                            }
                        }
                        vals.push(bool_or(&branches));
                    }
                    CoreFormula::Tp(v) => {
                        let var = EnvSlice::Reversed(&env_stack).get(*v)?.clone();
                        let global_i = trace.base_idx() + idx;
                        let idx_real = Real::from_rational_str(&global_i.to_string(), "1")
                            .ok_or_else(|| "trace index exceeds Z3 rational formatting".to_string())?;
                        vals.push(var.eq(&idx_real));
                    }
                    CoreFormula::Conj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_core(cur);
                            if let CoreFormula::Conj(p, q) = stripped {
                                pending.push(q);
                                pending.push(p);
                            } else {
                                leaves.push(stripped);
                            }
                        }
                        ops.push(Op::ExitAnd(leaves.len()));
                        for leaf in leaves.into_iter().rev() {
                            ops.push(Op::Enter { node: leaf, idx });
                        }
                    }
                    CoreFormula::Disj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_core(cur);
                            if let CoreFormula::Disj(p, q) = stripped {
                                pending.push(q);
                                pending.push(p);
                            } else {
                                leaves.push(stripped);
                            }
                        }
                        ops.push(Op::ExitOr(leaves.len()));
                        for leaf in leaves.into_iter().rev() {
                            ops.push(Op::Enter { node: leaf, idx });
                        }
                    }
                    CoreFormula::Prev(iv, p) => {
                        if idx > 0 && iv.contains(&trace.ts()[idx].sub(&trace.ts()[idx - 1])) {
                            ops.push(Op::Enter {
                                node: p,
                                idx: idx - 1,
                            });
                        } else {
                            vals.push(Bool::from_bool(false));
                        }
                    }
                    CoreFormula::Next(iv, p) => {
                        if idx + 1 < trace.ts().len()
                            && iv.contains(&trace.ts()[idx + 1].sub(&trace.ts()[idx]))
                        {
                            ops.push(Op::Enter {
                                node: p,
                                idx: idx + 1,
                            });
                        } else {
                            vals.push(Bool::from_bool(false));
                        }
                    }
                    CoreFormula::Once(iv, p) => {
                        let range = past_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                ops.push(Op::Enter { node: p, idx: j });
                            }
                        }
                    }
                    CoreFormula::Eventually(iv, p) => {
                        let range = future_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                ops.push(Op::Enter { node: p, idx: j });
                            }
                        }
                    }
                    CoreFormula::Since(iv, p, q) => {
                        let range = past_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                let p_count = idx - j;
                                ops.push(Op::ExitAnd(1 + p_count));
                                for k in ((j + 1)..=idx).rev() {
                                    ops.push(Op::Enter { node: p, idx: k });
                                }
                                ops.push(Op::Enter { node: q, idx: j });
                            }
                        }
                    }
                    CoreFormula::Until(iv, p, q) => {
                        let range = future_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                let p_count = j - idx;
                                ops.push(Op::ExitAnd(1 + p_count));
                                for k in (idx..j).rev() {
                                    ops.push(Op::Enter { node: p, idx: k });
                                }
                                ops.push(Op::Enter { node: q, idx: j });
                            }
                        }
                    }
                    CoreFormula::ExAdom(p) => {
                        let adom_vals = trace.active_domain_values();
                        if adom_vals.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(adom_vals.len()));
                            for v in adom_vals.iter().rev() {
                                let r = try_exact_rat_to_real(v)?;
                                ops.push(Op::ExitPopEnv);
                                ops.push(Op::Enter { node: p, idx });
                                ops.push(Op::PushEnv(r));
                            }
                        }
                    }
                    CoreFormula::ExR(p) => {
                        let var = mint_fresh_real("z", used);
                        *depth = depth.saturating_add(1);
                        ops.push(Op::ExitExR(var.clone()));
                        ops.push(Op::Enter { node: p, idx });
                        env_stack.push(var);
                    }
                }
            }
        }
    }

    vals.pop()
        .ok_or_else(|| "internal error: empty CoreFormula translation stack".to_string())
}

fn poly_snapshot_wf(p: &Poly, env_len: usize, _depth: usize) -> bool {
    validate_poly_with_len(p, env_len).is_ok()
}

/// Pure structural validation matching `translate_core_snapshot`: iteratively enforces
/// rational well-formedness, de Bruijn bounds (`idx < env_len`), and rejects nested temporal
/// operators even when `ExAdom` is instantiated with an empty active domain.
pub fn validate_core_snapshot_shape(
    formula: &CoreFormula,
    env_len: usize,
    _depth: usize,
) -> bool {
    let mut stack = vec![(formula, env_len)];
    while let Some((node, cur_len)) = stack.pop() {
        match node {
            CoreFormula::Atom(a) => {
                if !poly_snapshot_wf(&a.lhs, cur_len, 0) || !poly_snapshot_wf(&a.rhs, cur_len, 0) {
                    return false;
                }
            }
            CoreFormula::Rel { args, .. } => {
                if !args.iter().all(|&v| v < cur_len) {
                    return false;
                }
            }
            CoreFormula::Tp(v) => {
                if *v >= cur_len {
                    return false;
                }
            }
            CoreFormula::Neg(p) => stack.push((p, cur_len)),
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push((q, cur_len));
                stack.push((p, cur_len));
            }
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                stack.push((p, cur_len.saturating_add(1)));
            }
            CoreFormula::Prev(_, _)
            | CoreFormula::Once(_, _)
            | CoreFormula::Since(_, _, _)
            | CoreFormula::Next(_, _)
            | CoreFormula::Eventually(_, _)
            | CoreFormula::Until(_, _, _) => return false,
        }
    }
    true
}

/// Checked variant of [`translate_core_snapshot`] returning `Result<Bool, String>` with
/// explicit errors for temporal operators, non-well-formed rationals, or out-of-bounds variables.
pub fn try_translate_core_snapshot(
    f: &CoreFormula,
    snap: &Snapshot,
    global_idx: usize,
    adom: &[ExactRat],
    env: &[Real],
    depth: &mut usize,
) -> Result<Bool, String> {
    if !validate_core_snapshot_shape(f, env.len(), 0) {
        return Err("invalid snapshot AST shape, non-well-formed rational, or out-of-bounds variable".to_string());
    }
    if !snap.is_wf() {
        return Err("non-well-formed rational in Snapshot".to_string());
    }
    if !adom.iter().all(exact_rat_is_wf) {
        return Err("non-well-formed rational in active domain".to_string());
    }
    let mut avoid = collect_env_avoid_set(env);
    translate_core_snapshot_inner(f, snap, global_idx, adom, env, depth, &mut avoid)
}

/// Translates a snapshot-local (non-temporal) `CoreFormula` at a single `Snapshot`.
/// Returns `None` if a temporal operator or invalid AST shape is encountered.
pub fn translate_core_snapshot(
    f: &CoreFormula,
    snap: &Snapshot,
    global_idx: usize,
    adom: &[ExactRat],
    env: &[Real],
    depth: &mut usize,
) -> Option<Bool> {
    try_translate_core_snapshot(f, snap, global_idx, adom, env, depth).ok()
}

fn translate_core_snapshot_inner(
    f: &CoreFormula,
    snap: &Snapshot,
    global_idx: usize,
    adom: &[ExactRat],
    env: &[Real],
    depth: &mut usize,
    used: &mut EnvAvoidSet,
) -> Result<Bool, String> {
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitNeg,
        ExitAnd(usize),
        ExitOr(usize),
        PushEnv(Real),
        ExitPopEnv,
        ExitExR(Real),
    }

    let idx_real = Real::from_rational_str(&global_idx.to_string(), "1")
        .ok_or_else(|| "global index exceeds Z3 rational formatting".to_string())?;
    let mut env_stack: Vec<Real> = env.iter().rev().cloned().collect();
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<Bool> = Vec::new();

    while let Some(op) = ops.pop() {
        match op {
            Op::PushEnv(r) => env_stack.push(r),
            Op::ExitPopEnv => {
                let _ = env_stack.pop();
            }
            Op::ExitNeg => {
                let v = vals
                    .pop()
                    .ok_or_else(|| "internal error: ExitNeg on empty stack".to_string())?;
                vals.push(v.not());
            }
            Op::ExitAnd(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(bool_and(&items));
            }
            Op::ExitOr(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(bool_or(&items));
            }
            Op::ExitExR(var) => {
                let _ = env_stack.pop();
                let inner = vals
                    .pop()
                    .ok_or_else(|| "internal error: ExitExR on empty stack".to_string())?;
                vals.push(exists_const(&[&var], &[], &inner));
            }
            Op::Enter(mut node) => {
                let mut neg_parity = false;
                while let CoreFormula::Neg(p) = node {
                    neg_parity = !neg_parity;
                    node = p;
                }
                if neg_parity {
                    ops.push(Op::ExitNeg);
                }
                match node {
                    CoreFormula::Neg(_) => unreachable!("stripped above"),
                    CoreFormula::Atom(a) => {
                        let lhs = poly_to_real_env(&a.lhs, EnvSlice::Reversed(&env_stack))?;
                        let rhs = poly_to_real_env(&a.rhs, EnvSlice::Reversed(&env_stack))?;
                        vals.push(cmp_op_real(a.op, &lhs, &rhs));
                    }
                    CoreFormula::Rel { rel, args } => {
                        let env_view = EnvSlice::Reversed(&env_stack);
                        let mut arg_vars = Vec::with_capacity(args.len());
                        for &v in args {
                            arg_vars.push(env_view.get(v)?.clone());
                        }
                        let tuples = snap.tuples_for(rel);
                        let mut branches = Vec::new();
                        for t in tuples {
                            if t.len() == arg_vars.len() {
                                let mut eqs = Vec::with_capacity(arg_vars.len());
                                for (var, val) in arg_vars.iter().zip(t.iter()) {
                                    eqs.push(var.eq(&try_exact_rat_to_real(val)?));
                                }
                                branches.push(bool_and(&eqs));
                            }
                        }
                        vals.push(bool_or(&branches));
                    }
                    CoreFormula::Tp(v) => {
                        let var = EnvSlice::Reversed(&env_stack).get(*v)?;
                        vals.push(var.eq(&idx_real));
                    }
                    CoreFormula::Conj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_core(cur);
                            if let CoreFormula::Conj(p, q) = stripped {
                                pending.push(q);
                                pending.push(p);
                            } else {
                                leaves.push(stripped);
                            }
                        }
                        ops.push(Op::ExitAnd(leaves.len()));
                        for leaf in leaves.into_iter().rev() {
                            ops.push(Op::Enter(leaf));
                        }
                    }
                    CoreFormula::Disj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_core(cur);
                            if let CoreFormula::Disj(p, q) = stripped {
                                pending.push(q);
                                pending.push(p);
                            } else {
                                leaves.push(stripped);
                            }
                        }
                        ops.push(Op::ExitOr(leaves.len()));
                        for leaf in leaves.into_iter().rev() {
                            ops.push(Op::Enter(leaf));
                        }
                    }
                    CoreFormula::ExAdom(p) => {
                        if adom.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(adom.len()));
                            for v in adom.iter().rev() {
                                let r = try_exact_rat_to_real(v)?;
                                ops.push(Op::ExitPopEnv);
                                ops.push(Op::Enter(p));
                                ops.push(Op::PushEnv(r));
                            }
                        }
                    }
                    CoreFormula::ExR(p) => {
                        let var = mint_fresh_real("zs", used);
                        *depth = depth.saturating_add(1);
                        ops.push(Op::ExitExR(var.clone()));
                        ops.push(Op::Enter(p));
                        env_stack.push(var);
                    }
                    CoreFormula::Prev(_, _)
                    | CoreFormula::Once(_, _)
                    | CoreFormula::Since(_, _, _)
                    | CoreFormula::Next(_, _)
                    | CoreFormula::Eventually(_, _)
                    | CoreFormula::Until(_, _, _) => {
                        return Err("temporal operator encountered inside snapshot translation".to_string());
                    }
                }
            }
        }
    }

    vals.pop()
        .ok_or_else(|| "internal error: empty snapshot translation stack".to_string())
}

/// Top-level `CoreFormula` -> `(skolem_vars, Bool)` helper.
/// When `skolemize_outer_exists` is `true` (`IncQf` mode), peels strictly consecutive
/// outermost positive `ExR` quantifiers into free `Real` constants.
pub fn core_formula_to_z3_ast(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env: &[ExactRat],
    skolemize_outer_exists: bool,
) -> Result<(Vec<Real>, Bool), String> {
    if i >= trace.ts().len() || i >= trace.snapshots().len() || !trace.is_wf() {
        return Err(format!("invalid or out-of-range trace anchor {i} in core_formula_to_z3_ast"));
    }
    validate_core_formula(f, env.len())?;
    core_formula_to_z3_ast_prevalidated(f, trace, i, env, skolemize_outer_exists)
}

pub(crate) fn core_formula_to_z3_ast_prevalidated(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env: &[ExactRat],
    skolemize_outer_exists: bool,
) -> Result<(Vec<Real>, Bool), String> {
    let mut env_z3 = Vec::with_capacity(env.len());
    for r in env {
        env_z3.push(try_exact_rat_to_real(r)?);
    }

    let mut skolem_vars = Vec::new();
    let mut cur = f;
    let mut depth = 0usize;
    let mut used = EnvAvoidSet::default();
    if skolemize_outer_exists {
        while let CoreFormula::ExR(inner) = cur {
            let var = mint_fresh_real("sk", &mut used);
            depth = depth.saturating_add(1);
            skolem_vars.push(var);
            cur = inner;
        }
    }
    let combined_env = if skolem_vars.is_empty() {
        env_z3
    } else {
        let mut combined = Vec::with_capacity(skolem_vars.len() + env_z3.len());
        combined.extend(skolem_vars.iter().rev().cloned());
        combined.extend(env_z3);
        combined
    };
    let body =
        translate_core_formula_inner_prevalidated(cur, trace, i, &combined_env, &mut depth, &mut used)?;
    Ok((skolem_vars, body))
}

/// Translates `(IntFormula, IntIndexedTrace, i, env)` directly into an in-process Z3 `Bool` AST,
/// rejecting out-of-bounds variables, zero-modulus congruences, malformed intervals, and
/// out-of-range trace anchors with explicit `Err`.
pub fn translate_int_formula(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[Int],
    depth: &mut usize,
) -> Result<Bool, String> {
    let mut avoid = collect_env_avoid_set(env);
    translate_int_formula_inner(f, trace, i, env, depth, &mut avoid)
}

fn translate_int_formula_inner(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[Int],
    depth: &mut usize,
    used: &mut EnvAvoidSet,
) -> Result<Bool, String> {
    if i >= trace.ts().len() || i >= trace.snapshots().len() || !trace.is_wf() {
        return Err(format!("invalid or out-of-range trace anchor {i} in translate_int_formula"));
    }
    validate_int_formula(f, env.len())?;
    translate_int_formula_inner_prevalidated(f, trace, i, env, depth, used)
}

fn translate_int_formula_inner_prevalidated(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[Int],
    depth: &mut usize,
    used: &mut EnvAvoidSet,
) -> Result<Bool, String> {

    enum Op<'a> {
        Enter { node: &'a IntFormula, idx: usize },
        ExitNeg,
        ExitAnd(usize),
        ExitOr(usize),
        PushEnv(Int),
        ExitPopEnv,
        ExitExZ(Int),
    }

    let mut env_stack: Vec<Int> = env.iter().rev().cloned().collect();
    let mut ops = vec![Op::Enter { node: f, idx: i }];
    let mut vals: Vec<Bool> = Vec::new();

    while let Some(op) = ops.pop() {
        match op {
            Op::PushEnv(v) => env_stack.push(v),
            Op::ExitPopEnv => {
                let _ = env_stack.pop();
            }
            Op::ExitNeg => {
                let v = vals
                    .pop()
                    .ok_or_else(|| "internal error: ExitNeg on empty stack".to_string())?;
                vals.push(v.not());
            }
            Op::ExitAnd(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(bool_and(&items));
            }
            Op::ExitOr(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(bool_or(&items));
            }
            Op::ExitExZ(var) => {
                let _ = env_stack.pop();
                let inner = vals
                    .pop()
                    .ok_or_else(|| "internal error: ExitExZ on empty stack".to_string())?;
                vals.push(exists_const(&[&var], &[], &inner));
            }
            Op::Enter { mut node, idx } => {
                let mut neg_parity = false;
                while let IntFormula::Neg(p) = node {
                    neg_parity = !neg_parity;
                    node = p;
                }
                if neg_parity {
                    ops.push(Op::ExitNeg);
                }
                match node {
                    IntFormula::Neg(_) => unreachable!("stripped above"),
                    IntFormula::Atom(a) => {
                        vals.push(int_atom_to_bool_env(a, EnvSlice::Reversed(&env_stack))?);
                    }
                    IntFormula::Rel { rel, args } => {
                        let env_view = EnvSlice::Reversed(&env_stack);
                        let mut arg_vars = Vec::with_capacity(args.len());
                        for &v in args {
                            arg_vars.push(env_view.get(v)?.clone());
                        }
                        let tuples = trace.snapshots()[idx].tuples_for(rel);
                        let mut branches = Vec::new();
                        for t in tuples {
                            if t.len() == arg_vars.len() {
                                let eqs: Vec<Bool> = arg_vars
                                    .iter()
                                    .zip(t.iter())
                                    .map(|(var, val)| var.eq(&exact_int_to_int(val)))
                                    .collect();
                                branches.push(bool_and(&eqs));
                            }
                        }
                        vals.push(bool_or(&branches));
                    }
                    IntFormula::Tp(v) => {
                        let var = EnvSlice::Reversed(&env_stack).get(*v)?;
                        let global_i = trace.base_idx() + idx;
                        let idx_int = Int::from_big_int(&BigInt::from(global_i));
                        vals.push(var.eq(&idx_int));
                    }
                    IntFormula::Conj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_int(cur);
                            if let IntFormula::Conj(p, q) = stripped {
                                pending.push(q);
                                pending.push(p);
                            } else {
                                leaves.push(stripped);
                            }
                        }
                        ops.push(Op::ExitAnd(leaves.len()));
                        for leaf in leaves.into_iter().rev() {
                            ops.push(Op::Enter { node: leaf, idx });
                        }
                    }
                    IntFormula::Disj(_, _) => {
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_int(cur);
                            if let IntFormula::Disj(p, q) = stripped {
                                pending.push(q);
                                pending.push(p);
                            } else {
                                leaves.push(stripped);
                            }
                        }
                        ops.push(Op::ExitOr(leaves.len()));
                        for leaf in leaves.into_iter().rev() {
                            ops.push(Op::Enter { node: leaf, idx });
                        }
                    }
                    IntFormula::Prev(iv, p) => {
                        if idx > 0 && iv.contains(&trace.ts()[idx].sub(&trace.ts()[idx - 1])) {
                            ops.push(Op::Enter {
                                node: p,
                                idx: idx - 1,
                            });
                        } else {
                            vals.push(Bool::from_bool(false));
                        }
                    }
                    IntFormula::Next(iv, p) => {
                        if idx + 1 < trace.ts().len()
                            && iv.contains(&trace.ts()[idx + 1].sub(&trace.ts()[idx]))
                        {
                            ops.push(Op::Enter {
                                node: p,
                                idx: idx + 1,
                            });
                        } else {
                            vals.push(Bool::from_bool(false));
                        }
                    }
                    IntFormula::Once(iv, p) => {
                        let range = past_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                ops.push(Op::Enter { node: p, idx: j });
                            }
                        }
                    }
                    IntFormula::Eventually(iv, p) => {
                        let range = future_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                ops.push(Op::Enter { node: p, idx: j });
                            }
                        }
                    }
                    IntFormula::Since(iv, p, q) => {
                        let range = past_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                let p_count = idx - j;
                                ops.push(Op::ExitAnd(1 + p_count));
                                for k in ((j + 1)..=idx).rev() {
                                    ops.push(Op::Enter { node: p, idx: k });
                                }
                                ops.push(Op::Enter { node: q, idx: j });
                            }
                        }
                    }
                    IntFormula::Until(iv, p, q) => {
                        let range = future_window_index_range(trace.ts(), idx, iv);
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                let p_count = j - idx;
                                ops.push(Op::ExitAnd(1 + p_count));
                                for k in (idx..j).rev() {
                                    ops.push(Op::Enter { node: p, idx: k });
                                }
                                ops.push(Op::Enter { node: q, idx: j });
                            }
                        }
                    }
                    IntFormula::ExAdom(p) => {
                        let adom_vals = trace.active_domain_values();
                        if adom_vals.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(adom_vals.len()));
                            for v in adom_vals.iter().rev() {
                                ops.push(Op::ExitPopEnv);
                                ops.push(Op::Enter { node: p, idx });
                                ops.push(Op::PushEnv(exact_int_to_int(v)));
                            }
                        }
                    }
                    IntFormula::ExZ(p) => {
                        let var = mint_fresh_int("iz", used);
                        *depth = depth.saturating_add(1);
                        ops.push(Op::ExitExZ(var.clone()));
                        ops.push(Op::Enter { node: p, idx });
                        env_stack.push(var);
                    }
                }
            }
        }
    }

    vals.pop()
        .ok_or_else(|| "internal error: empty IntFormula translation stack".to_string())
}

/// Top-level `IntFormula` -> `(skolem_vars, Bool)` helper.
pub fn int_formula_to_z3_ast(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[ExactInt],
    skolemize_outer_exists: bool,
) -> Result<(Vec<Int>, Bool), String> {
    if i >= trace.ts().len() || i >= trace.snapshots().len() || !trace.is_wf() {
        return Err(format!("invalid or out-of-range trace anchor {i} in int_formula_to_z3_ast"));
    }
    validate_int_formula(f, env.len())?;
    int_formula_to_z3_ast_prevalidated(f, trace, i, env, skolemize_outer_exists)
}

pub(crate) fn int_formula_to_z3_ast_prevalidated(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[ExactInt],
    skolemize_outer_exists: bool,
) -> Result<(Vec<Int>, Bool), String> {
    let env_z3: Vec<Int> = env.iter().map(exact_int_to_int).collect();
    let mut skolem_vars = Vec::new();
    let mut cur = f;
    let mut depth = 0usize;
    let mut used = EnvAvoidSet::default();
    if skolemize_outer_exists {
        while let IntFormula::ExZ(inner) = cur {
            let var = mint_fresh_int("isk", &mut used);
            depth = depth.saturating_add(1);
            skolem_vars.push(var);
            cur = inner;
        }
    }
    let combined_env = if skolem_vars.is_empty() {
        env_z3
    } else {
        let mut combined = Vec::with_capacity(skolem_vars.len() + env_z3.len());
        combined.extend(skolem_vars.iter().rev().cloned());
        combined.extend(env_z3);
        combined
    };
    let body = translate_int_formula_inner_prevalidated(
        cur,
        trace,
        i,
        &combined_env,
        &mut depth,
        &mut used,
    )?;
    Ok((skolem_vars, body))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collect_smtlib_tokens_handles_escaped_pipes_and_quotes_before_semicolon() {
        let mut tokens = HashSet::new();
        collect_smtlib_tokens(
            r#"(exists ((w Real)) (and (> w |a\|;decor|) (distinct c_after_pipe 0) (= s "a"";not_comment") (= d d_after_quote)))"#,
            &mut tokens,
        );
        assert!(tokens.contains("a|;decor"));
        assert!(tokens.contains("c_after_pipe"));
        assert!(tokens.contains("d_after_quote"));

        // SMT-LIB 2.6 §3.1: backslash is NOT an escape inside string literals ("\" closes the string).
        let mut s_real = HashSet::new();
        collect_smtlib_tokens(r#"(let ((unused "\")) z_0)"#, &mut s_real);
        assert!(s_real.contains("z_0"));

        let mut s_int = HashSet::new();
        collect_smtlib_tokens(r#"(let ((unused "\")) iz_0)"#, &mut s_int);
        assert!(s_int.contains("iz_0"));
    }

    #[test]
    fn smtlib_backslash_string_cannot_hide_outer_z3_variables() {
        use crv_core::IntSnapshot;
        use z3::{SatResult, Solver};

        let trace_r =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");
        let trace_i = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
            .expect("int_trace");

        let one_r = Real::from_rational(1, 1);
        let z_0_r = Real::new_const("z_0");
        let crv_b_r = Real::new_const("__crv_b_z_deadbeef_0");
        let weird_r = Real::new_const(r#"unused\"#);
        let w_r = Real::new_const("r16_ast_w_r");
        let q_r = exists_const(
            &[&w_r],
            &[],
            &bool_and(&[w_r.gt(&weird_r), crv_b_r.eq(&one_r)]),
        );
        let avoid_r = collect_env_avoid_set(&[q_r.clone()]);
        assert!(avoid_r.contains_symbol("__crv_b_z_deadbeef_0"));
        let env_r = q_r.ite(&z_0_r, &one_r);
        let f_r = CoreFormula::ExR(Box::new(CoreFormula::Atom(crv_core::ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(1),
            rhs: Poly::constant(ExactRat::zero()),
        })));
        let mut d_r = 0usize;
        let ast_r = translate_core_formula(&f_r, &trace_r, 0, &[env_r], &mut d_r).expect("core ast");
        let sr = Solver::new();
        sr.assert(&z_0_r.eq(&one_r));
        sr.assert(&ast_r);
        assert_eq!(sr.check(), SatResult::Unsat);

        let one_i = Int::from_i64(1);
        let iz_0_i = Int::new_const("iz_0");
        let crv_b_i = Int::new_const("__crv_b_iz_deadbeef_0");
        let weird_i = Int::new_const(r#"unused\"#);
        let w_i = Int::new_const("r16_ast_w_i");
        let q_i = exists_const(
            &[&w_i],
            &[],
            &bool_and(&[w_i.gt(&weird_i), crv_b_i.eq(&one_i)]),
        );
        let avoid_i = collect_env_avoid_set(&[q_i.clone()]);
        assert!(avoid_i.contains_symbol("__crv_b_iz_deadbeef_0"));
        let env_i = q_i.ite(&iz_0_i, &one_i);
        let f_i = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::var(1),
            rhs: IntPoly::constant(ExactInt::zero()),
        })));
        let mut d_i = 0usize;
        let ast_i = translate_int_formula(&f_i, &trace_i, 0, &[env_i], &mut d_i).expect("int ast");
        let si = Solver::new();
        si.assert(&iz_0_i.eq(&one_i));
        si.assert(&ast_i);
        assert_eq!(si.check(), SatResult::Unsat);
    }

    #[test]
    fn collect_env_avoid_set_records_raw_blobs_and_escaped_quantifier_free_vars() {
        let w = Real::new_const("q_escape_w");
        let zero = Real::from_rational(0, 1);
        let one = Real::from_rational(1, 1);
        for name in ["a|;decor", "a\\|;decor", "a\";decor"] {
            let a = Real::new_const(name);
            let c = Real::new_const("c_after_escaped_decor");
            let secret = Real::new_const("__crv_b_z_00000000000000000000000000000000_999");
            let q = exists_const(
                &[&w],
                &[],
                &bool_and(&[w.gt(&a), c.eq(&zero).not(), secret.eq(&zero).not()]),
            );
            let expr = q.ite(&one, &zero);
            let avoid = collect_env_avoid_set(&[expr]);
            assert!(
                avoid.contains_symbol("c_after_escaped_decor"),
                "failed to extract trailing symbol for `{name}`"
            );
            assert!(
                avoid.contains_symbol("__crv_b_z_00000000000000000000000000000000_999"),
                "raw blob fallback failed for `{name}`"
            );
        }
    }

    enum MockRandomReader {
        Failing,
        Short(Vec<u8>),
        Fixed([u8; 16]),
    }

    impl Read for MockRandomReader {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            match self {
                MockRandomReader::Failing => Err(std::io::Error::new(
                    std::io::ErrorKind::Other,
                    "simulated read failure",
                )),
                MockRandomReader::Short(bytes) => {
                    let n = buf.len().min(bytes.len());
                    buf[..n].copy_from_slice(&bytes[..n]);
                    bytes.clear();
                    Ok(n)
                }
                MockRandomReader::Fixed(bytes) => {
                    let n = buf.len().min(bytes.len());
                    buf[..n].copy_from_slice(&bytes[..n]);
                    Ok(n)
                }
            }
        }
    }

    #[test]
    fn random_hex32_recovers_after_transient_open_emfile_and_caches_handle() {
        let slot: Mutex<Option<File>> = Mutex::new(None);
        let emfile = || Err(std::io::Error::from_raw_os_error(24));

        // 1. Transient open failure falls back safely without bricking the slot.
        let (h1, ok1) = random_hex32_with(&slot, emfile);
        assert!(!ok1);
        assert_eq!(h1.len(), 32);
        assert!(h1.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f')));
        assert!(slot.lock().unwrap().is_none());

        let (h2, ok2) = random_hex32_with(&slot, emfile);
        assert!(!ok2);
        assert_eq!(h2.len(), 32);
        assert_ne!(h1, h2);
        assert!(slot.lock().unwrap().is_none());

        // 2. Transient EMFILE clears: lazily opens real /dev/urandom and caches the File.
        let (h3, ok3) = random_hex32_with(&slot, || File::open("/dev/urandom"));
        assert!(ok3);
        assert_eq!(h3.len(), 32);
        assert!(h3.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f')));
        assert!(slot.lock().unwrap().is_some());

        // 3. Cached handle serves subsequent reads without needing the opener.
        let (h4, ok4) = random_hex32_with(&slot, emfile);
        assert!(ok4);
        assert_eq!(h4.len(), 32);
        assert_ne!(h3, h4);
    }

    #[test]
    fn random_hex32_discards_failing_or_short_reader_and_recovers_on_reopen() {
        // Case A: fresh open returns a short reader -> discards handle cleanly, then recovers.
        let slot: Mutex<Option<MockRandomReader>> = Mutex::new(None);
        let (h_short, ok_short) =
            random_hex32_with(&slot, || Ok(MockRandomReader::Short(vec![1, 2, 3])));
        assert!(!ok_short);
        assert_eq!(h_short.len(), 32);
        assert!(slot.lock().unwrap().is_none());

        let (h_ok, ok_recovered) =
            random_hex32_with(&slot, || Ok(MockRandomReader::Fixed([0xab; 16])));
        assert!(ok_recovered);
        assert_eq!(h_ok, "abababababababababababababababab");
        assert!(slot.lock().unwrap().is_some());

        // Case B: cached reader fails while EMFILE blocks immediate re-open, then recovers cleanly.
        let cached_fail: Mutex<Option<MockRandomReader>> =
            Mutex::new(Some(MockRandomReader::Failing));
        let (h_fallback, ok_fail) = random_hex32_with(&cached_fail, || {
            Err(std::io::Error::from_raw_os_error(24))
        });
        assert!(!ok_fail);
        assert_eq!(h_fallback.len(), 32);
        assert!(cached_fail.lock().unwrap().is_none());

        let (h_healed, ok_healed) =
            random_hex32_with(&cached_fail, || Ok(MockRandomReader::Fixed([0xcd; 16])));
        assert!(ok_healed);
        assert_eq!(h_healed, "cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd");

        // Case C: cached reader fails while healthy opener recovers immediately on same call.
        let cached_stale: Mutex<Option<MockRandomReader>> =
            Mutex::new(Some(MockRandomReader::Failing));
        let (h_same_call, ok_same_call) =
            random_hex32_with(&cached_stale, || Ok(MockRandomReader::Fixed([0xef; 16])));
        assert!(ok_same_call);
        assert_eq!(h_same_call, "efefefefefefefefefefefefefefefef");
        assert!(cached_stale.lock().unwrap().is_some());
    }

    #[test]
    fn random_hex32_recovers_gracefully_from_poisoned_mutex() {
        let slot: Mutex<Option<File>> = Mutex::new(None);
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut g = slot.lock().unwrap();
            *g = File::open("/dev/urandom").ok();
            panic!("simulated panic while holding URANDOM lock");
        }));
        assert!(slot.is_poisoned());

        let (hex, ok) = random_hex32_with(&slot, || File::open("/dev/urandom"));
        assert!(ok);
        assert_eq!(hex.len(), 32);
        assert!(hex.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f')));
        assert!(!slot.is_poisoned());
    }

    #[test]
    fn random_hex32_clear_poison_keeps_subsequent_cached_handle_across_four_calls() {
        let mut payload = Vec::with_capacity(64);
        payload.extend_from_slice(&[0x11; 16]);
        payload.extend_from_slice(&[0x22; 16]);
        payload.extend_from_slice(&[0x33; 16]);
        payload.extend_from_slice(&[0x44; 16]);

        let slot: Mutex<Option<std::io::Cursor<Vec<u8>>>> = Mutex::new(None);
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut g = slot.lock().unwrap();
            *g = Some(std::io::Cursor::new(vec![0xff; 16]));
            panic!("poison slot before recovery");
        }));
        assert!(slot.is_poisoned());

        // Call 1: recovers poison, discards stale handle, clears poison, opens 64-byte cursor, consumes 16 bytes.
        let mut opens = 0usize;
        let (h1, ok1) = random_hex32_with(&slot, || {
            opens += 1;
            Ok(std::io::Cursor::new(payload.clone()))
        });
        assert!(ok1);
        assert_eq!(opens, 1);
        assert_eq!(h1, "11111111111111111111111111111111");
        assert!(!slot.is_poisoned());

        // Calls 2, 3, 4: subsequent openers always return EMFILE; all 3 must consume the cached 48 bytes cleanly.
        let emfile = || Err(std::io::Error::from_raw_os_error(24));
        let (h2, ok2) = random_hex32_with(&slot, emfile);
        assert!(ok2);
        assert_eq!(h2, "22222222222222222222222222222222");

        let (h3, ok3) = random_hex32_with(&slot, emfile);
        assert!(ok3);
        assert_eq!(h3, "33333333333333333333333333333333");

        let (h4, ok4) = random_hex32_with(&slot, emfile);
        assert!(ok4);
        assert_eq!(h4, "44444444444444444444444444444444");
    }
}
