use std::collections::HashSet;
use std::fs::File;
use std::io::Read;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use crv_bench::z3_oracle::{
    EnvSlice, collect_smtlib_tokens, exact_rat_is_wf, future_window_index_range,
    past_window_index_range, strip_even_negs_core,
};
use crv_core::nra_rqc::{BoolNRA, UniPolyRat};
use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{
    CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, Poly, Snapshot,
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

macro_rules! impl_cmp_op {
    ($name:ident, $ty:ty) => {
        pub fn $name(op: CmpOp, lhs: &$ty, rhs: &$ty) -> Bool {
            match op {
                CmpOp::Eq => lhs.eq(rhs),
                CmpOp::Ne => lhs.eq(rhs).not(),
                CmpOp::Lt => lhs.lt(rhs),
                CmpOp::Le => lhs.le(rhs),
                CmpOp::Gt => lhs.gt(rhs),
                CmpOp::Ge => lhs.ge(rhs),
            }
        }
    };
}

impl_cmp_op!(cmp_op_real, Real);
impl_cmp_op!(cmp_op_int, Int);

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

fn validate_core_formula(f: &CoreFormula, env_len: usize) -> Result<(), String> {
    if !f.all_intervals_well_formed() {
        return Err("non-well-formed interval in CoreFormula".to_string());
    }
    if !f.all_rats_wf() {
        return Err("non-well-formed rational constant in Poly".to_string());
    }
    if f.min_env_len() > env_len {
        return Err(format!(
            "CoreFormula variable index out of bounds for env len {env_len}"
        ));
    }
    Ok(())
}

fn validate_int_formula(f: &IntFormula, env_len: usize) -> Result<(), String> {
    if !f.all_moduli_valid() {
        return Err("zero modulus in IntArithAtom::Congr".to_string());
    }
    if !f.all_intervals_well_formed() {
        return Err("non-well-formed interval in IntFormula".to_string());
    }
    if f.min_env_len() > env_len {
        return Err(format!(
            "IntFormula variable index out of bounds for env len {env_len}"
        ));
    }
    Ok(())
}

enum PolyKind<'a, P, V> {
    Const(Result<V, String>),
    Var(usize),
    Add(&'a P, &'a P),
    Sub(&'a P, &'a P),
    Mul(&'a P, &'a P),
}

trait Z3Poly: Sized {
    type Val: Clone;
    fn validate_len(&self, env_len: usize) -> Result<(), String>;
    fn kind(&self) -> PolyKind<'_, Self, Self::Val>;
    fn add_vals(items: &[Self::Val]) -> Self::Val;
    fn mul_vals(items: &[Self::Val]) -> Self::Val;
    fn sub_pair(lhs: &Self::Val, rhs: &Self::Val) -> Self::Val;
    fn neg_val(val: &Self::Val) -> Self::Val;
    fn empty_err() -> &'static str;
}

impl Z3Poly for Poly {
    type Val = Real;

    fn validate_len(&self, env_len: usize) -> Result<(), String> {
        if !self.all_rats_wf() {
            return Err("non-well-formed rational constant in Poly".to_string());
        }
        if self.min_env_len() > env_len {
            return Err(format!(
                "Poly variable index out of bounds for env len {env_len}"
            ));
        }
        Ok(())
    }

    fn kind(&self) -> PolyKind<'_, Self, Real> {
        match self {
            Poly::Const(q) => PolyKind::Const(try_exact_rat_to_real(q)),
            Poly::Var(v) => PolyKind::Var(*v),
            Poly::Add(a, b) => PolyKind::Add(a, b),
            Poly::Sub(a, b) => PolyKind::Sub(a, b),
            Poly::Mul(a, b) => PolyKind::Mul(a, b),
        }
    }

    fn add_vals(items: &[Real]) -> Real {
        match items.len() {
            0 => Real::from_rational(0, 1),
            1 => items[0].clone(),
            _ => Real::add(items),
        }
    }

    fn mul_vals(items: &[Real]) -> Real {
        match items.len() {
            0 => Real::from_rational(1, 1),
            1 => items[0].clone(),
            _ => Real::mul(items),
        }
    }

    fn sub_pair(lhs: &Real, rhs: &Real) -> Real {
        lhs - rhs
    }

    fn neg_val(val: &Real) -> Real {
        val.unary_minus()
    }

    fn empty_err() -> &'static str {
        "internal error: empty Real polynomial stack"
    }
}

impl Z3Poly for IntPoly {
    type Val = Int;

    fn validate_len(&self, env_len: usize) -> Result<(), String> {
        if self.min_env_len() > env_len {
            return Err(format!(
                "IntPoly variable index out of bounds for env len {env_len}"
            ));
        }
        Ok(())
    }

    fn kind(&self) -> PolyKind<'_, Self, Int> {
        match self {
            IntPoly::Const(c) => PolyKind::Const(Ok(exact_int_to_int(c))),
            IntPoly::Var(v) => PolyKind::Var(*v),
            IntPoly::Add(a, b) => PolyKind::Add(a, b),
            IntPoly::Sub(a, b) => PolyKind::Sub(a, b),
            IntPoly::Mul(a, b) => PolyKind::Mul(a, b),
        }
    }

    fn add_vals(items: &[Int]) -> Int {
        match items.len() {
            0 => Int::from_i64(0),
            1 => items[0].clone(),
            _ => Int::add(items),
        }
    }

    fn mul_vals(items: &[Int]) -> Int {
        match items.len() {
            0 => Int::from_i64(1),
            1 => items[0].clone(),
            _ => Int::mul(items),
        }
    }

    fn sub_pair(lhs: &Int, rhs: &Int) -> Int {
        lhs - rhs
    }

    fn neg_val(val: &Int) -> Int {
        val.unary_minus()
    }

    fn empty_err() -> &'static str {
        "internal error: empty Int polynomial stack"
    }
}

pub fn poly_to_real(p: &Poly, env: &[Real]) -> Result<Real, String> {
    poly_to_z3_env(p, EnvSlice::Forward(env))
}

pub fn int_poly_to_int(p: &IntPoly, env: &[Int]) -> Result<Int, String> {
    poly_to_z3_env(p, EnvSlice::Forward(env))
}

fn poly_to_z3_env<P: Z3Poly>(p: &P, env: EnvSlice<'_, P::Val>) -> Result<P::Val, String> {
    p.validate_len(env.len())?;
    enum Op<'a, P> {
        Enter(&'a P),
        ExitAdd(usize),
        ExitMul(usize),
        ExitSubChain(usize),
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<P::Val> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node.kind() {
                PolyKind::Const(res) => vals.push(res?),
                PolyKind::Var(v) => vals.push(env.get(v)?.clone()),
                PolyKind::Add(_, _) => {
                    let mut pending = vec![node];
                    let mut terms = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let PolyKind::Add(a, b) = cur.kind() {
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
                PolyKind::Mul(_, _) => {
                    let mut pending = vec![node];
                    let mut factors = Vec::new();
                    while let Some(cur) = pending.pop() {
                        if let PolyKind::Mul(a, b) = cur.kind() {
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
                PolyKind::Sub(_, _) => {
                    let mut sub_rhs = Vec::new();
                    let mut head = node;
                    while let PolyKind::Sub(l, r) = head.kind() {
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
                vals.push(P::add_vals(&items));
            }
            Op::ExitMul(k) => {
                let start = vals.len() - k;
                let items = vals.split_off(start);
                vals.push(P::mul_vals(&items));
            }
            Op::ExitSubChain(sub_len) => {
                let start = vals.len() - (1 + sub_len);
                let items = vals.split_off(start);
                if sub_len == 1 {
                    vals.push(P::sub_pair(&items[0], &items[1]));
                } else {
                    let mut sum_terms = Vec::with_capacity(items.len());
                    sum_terms.push(items[0].clone());
                    for r in &items[1..] {
                        sum_terms.push(P::neg_val(r));
                    }
                    vals.push(P::add_vals(&sum_terms));
                }
            }
        }
    }
    vals.pop().ok_or_else(|| P::empty_err().to_string())
}

pub fn int_atom_to_bool(atom: &IntArithAtom, env: &[Int]) -> Result<Bool, String> {
    int_atom_to_bool_env(atom, EnvSlice::Forward(env))
}

fn int_atom_to_bool_env(atom: &IntArithAtom, env: EnvSlice<'_, Int>) -> Result<Bool, String> {
    match atom {
        IntArithAtom::Cmp { op, lhs, rhs } => Ok(cmp_op_int(
            *op,
            &poly_to_z3_env(lhs, env)?,
            &poly_to_z3_env(rhs, env)?,
        )),
        IntArithAtom::Congr { expr, modulus, rem } => {
            if *modulus == 0 {
                return Err("zero modulus in IntArithAtom::Congr".to_string());
            }
            let e = poly_to_z3_env(expr, env)?;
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

fn prepend_skolems<T: Clone>(skolem_vars: &[T], env_z3: Vec<T>) -> Vec<T> {
    if skolem_vars.is_empty() {
        env_z3
    } else {
        let mut combined = Vec::with_capacity(skolem_vars.len() + env_z3.len());
        combined.extend(skolem_vars.iter().rev().cloned());
        combined.extend(env_z3);
        combined
    }
}

#[derive(Clone, Copy)]
enum CoreTranslationTarget<'a> {
    Trace(&'a IndexedTrace),
    Snapshot {
        snap: &'a Snapshot,
        global_idx: usize,
        adom: &'a [ExactRat],
    },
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
    if i >= trace.ts().len() || i >= trace.snapshots().len() || !trace.is_wf() {
        return Err(format!("invalid or out-of-range trace anchor {i} in translate_core_formula"));
    }
    validate_core_formula(f, env.len())?;
    let mut avoid = collect_env_avoid_set(env);
    translate_core_formula_inner_prevalidated(
        f,
        CoreTranslationTarget::Trace(trace),
        i,
        env,
        depth,
        &mut avoid,
    )
}

fn translate_core_formula_inner_prevalidated(
    f: &CoreFormula,
    target: CoreTranslationTarget<'_>,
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

    let exr_prefix = match target {
        CoreTranslationTarget::Trace(_) => "z",
        CoreTranslationTarget::Snapshot { .. } => "zs",
    };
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
                        let lhs = poly_to_z3_env(&a.lhs, EnvSlice::Reversed(&env_stack))?;
                        let rhs = poly_to_z3_env(&a.rhs, EnvSlice::Reversed(&env_stack))?;
                        vals.push(cmp_op_real(a.op, &lhs, &rhs));
                    }
                    CoreFormula::Rel { rel, args } => {
                        let env_view = EnvSlice::Reversed(&env_stack);
                        let mut arg_vars = Vec::with_capacity(args.len());
                        for &v in args {
                            arg_vars.push(env_view.get(v)?.clone());
                        }
                        let tuples = match target {
                            CoreTranslationTarget::Trace(trace) => {
                                trace.snapshots()[idx].tuples_for(rel)
                            }
                            CoreTranslationTarget::Snapshot { snap, .. } => snap.tuples_for(rel),
                        };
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
                        let global_i = match target {
                            CoreTranslationTarget::Trace(trace) => trace.base_idx() + idx,
                            CoreTranslationTarget::Snapshot { global_idx, .. } => global_idx,
                        };
                        let idx_real = Real::from_rational_str(&global_i.to_string(), "1")
                            .ok_or_else(|| "trace index exceeds Z3 rational formatting".to_string())?;
                        vals.push(var.eq(&idx_real));
                    }
                    CoreFormula::Conj(_, _) | CoreFormula::Disj(_, _) => {
                        let is_conj = matches!(node, CoreFormula::Conj(_, _));
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_core(cur);
                            match (is_conj, stripped) {
                                (true, CoreFormula::Conj(p, q))
                                | (false, CoreFormula::Disj(p, q)) => {
                                    pending.push(q);
                                    pending.push(p);
                                }
                                _ => leaves.push(stripped),
                            }
                        }
                        ops.push(if is_conj {
                            Op::ExitAnd(leaves.len())
                        } else {
                            Op::ExitOr(leaves.len())
                        });
                        for leaf in leaves.into_iter().rev() {
                            ops.push(Op::Enter { node: leaf, idx });
                        }
                    }
                    CoreFormula::Prev(iv, p) | CoreFormula::Next(iv, p) => {
                        let CoreTranslationTarget::Trace(trace) = target else {
                            return Err(
                                "temporal operator encountered inside snapshot translation"
                                    .to_string(),
                            );
                        };
                        let is_next = matches!(node, CoreFormula::Next(_, _));
                        let adj = if is_next {
                            (idx + 1 < trace.ts().len()).then(|| idx + 1)
                        } else {
                            idx.checked_sub(1)
                        };
                        let valid = adj.filter(|&j| {
                            let dt = if is_next {
                                trace.ts()[j].sub(&trace.ts()[idx])
                            } else {
                                trace.ts()[idx].sub(&trace.ts()[j])
                            };
                            iv.contains(&dt)
                        });
                        if let Some(next_idx) = valid {
                            ops.push(Op::Enter {
                                node: p,
                                idx: next_idx,
                            });
                        } else {
                            vals.push(Bool::from_bool(false));
                        }
                    }
                    CoreFormula::Once(iv, p) | CoreFormula::Eventually(iv, p) => {
                        let CoreTranslationTarget::Trace(trace) = target else {
                            return Err(
                                "temporal operator encountered inside snapshot translation"
                                    .to_string(),
                            );
                        };
                        let range = if matches!(node, CoreFormula::Once(_, _)) {
                            past_window_index_range(trace.ts(), idx, iv)
                        } else {
                            future_window_index_range(trace.ts(), idx, iv)
                        };
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                ops.push(Op::Enter { node: p, idx: j });
                            }
                        }
                    }
                    CoreFormula::Since(iv, p, q) | CoreFormula::Until(iv, p, q) => {
                        let CoreTranslationTarget::Trace(trace) = target else {
                            return Err(
                                "temporal operator encountered inside snapshot translation"
                                    .to_string(),
                            );
                        };
                        let is_since = matches!(node, CoreFormula::Since(_, _, _));
                        let range = if is_since {
                            past_window_index_range(trace.ts(), idx, iv)
                        } else {
                            future_window_index_range(trace.ts(), idx, iv)
                        };
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                let (p_start, p_end) =
                                    if is_since { (j + 1, idx + 1) } else { (idx, j) };
                                ops.push(Op::ExitAnd(1 + (p_end - p_start)));
                                for k in (p_start..p_end).rev() {
                                    ops.push(Op::Enter { node: p, idx: k });
                                }
                                ops.push(Op::Enter { node: q, idx: j });
                            }
                        }
                    }
                    CoreFormula::ExAdom(p) => {
                        let owned_adom;
                        let adom_vals = match target {
                            CoreTranslationTarget::Trace(trace) => {
                                owned_adom = trace.active_domain_values();
                                owned_adom.as_slice()
                            }
                            CoreTranslationTarget::Snapshot { adom, .. } => adom,
                        };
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
                        let var = mint_fresh_real(exr_prefix, used);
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

fn is_non_temporal_core(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                stack.push(p);
            }
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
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

/// Pure structural validation matching `translate_core_snapshot`: iteratively enforces
/// rational well-formedness, de Bruijn bounds (`idx < env_len`), and rejects nested temporal
/// operators even when `ExAdom` is instantiated with an empty active domain.
pub fn validate_core_snapshot_shape(
    formula: &CoreFormula,
    env_len: usize,
    _depth: usize,
) -> bool {
    formula.all_rats_wf() && formula.min_env_len() <= env_len && is_non_temporal_core(formula)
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
    translate_core_formula_inner_prevalidated(
        f,
        CoreTranslationTarget::Snapshot {
            snap,
            global_idx,
            adom,
        },
        0,
        env,
        depth,
        &mut avoid,
    )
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
    let combined_env = prepend_skolems(&skolem_vars, env_z3);
    let body = translate_core_formula_inner_prevalidated(
        cur,
        CoreTranslationTarget::Trace(trace),
        i,
        &combined_env,
        &mut depth,
        &mut used,
    )?;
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
    if i >= trace.ts().len() || i >= trace.snapshots().len() || !trace.is_wf() {
        return Err(format!("invalid or out-of-range trace anchor {i} in translate_int_formula"));
    }
    validate_int_formula(f, env.len())?;
    let mut avoid = collect_env_avoid_set(env);
    translate_int_formula_inner_prevalidated(f, trace, i, env, depth, &mut avoid)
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
                    IntFormula::Conj(_, _) | IntFormula::Disj(_, _) => {
                        let is_conj = matches!(node, IntFormula::Conj(_, _));
                        let mut pending = vec![node];
                        let mut leaves = Vec::new();
                        while let Some(cur) = pending.pop() {
                            let stripped = strip_even_negs_int(cur);
                            match (is_conj, stripped) {
                                (true, IntFormula::Conj(p, q))
                                | (false, IntFormula::Disj(p, q)) => {
                                    pending.push(q);
                                    pending.push(p);
                                }
                                _ => leaves.push(stripped),
                            }
                        }
                        ops.push(if is_conj {
                            Op::ExitAnd(leaves.len())
                        } else {
                            Op::ExitOr(leaves.len())
                        });
                        for leaf in leaves.into_iter().rev() {
                            ops.push(Op::Enter { node: leaf, idx });
                        }
                    }
                    IntFormula::Prev(iv, p) | IntFormula::Next(iv, p) => {
                        let is_next = matches!(node, IntFormula::Next(_, _));
                        let adj = if is_next {
                            (idx + 1 < trace.ts().len()).then(|| idx + 1)
                        } else {
                            idx.checked_sub(1)
                        };
                        let valid = adj.filter(|&j| {
                            let dt = if is_next {
                                trace.ts()[j].sub(&trace.ts()[idx])
                            } else {
                                trace.ts()[idx].sub(&trace.ts()[j])
                            };
                            iv.contains(&dt)
                        });
                        if let Some(next_idx) = valid {
                            ops.push(Op::Enter {
                                node: p,
                                idx: next_idx,
                            });
                        } else {
                            vals.push(Bool::from_bool(false));
                        }
                    }
                    IntFormula::Once(iv, p) | IntFormula::Eventually(iv, p) => {
                        let range = if matches!(node, IntFormula::Once(_, _)) {
                            past_window_index_range(trace.ts(), idx, iv)
                        } else {
                            future_window_index_range(trace.ts(), idx, iv)
                        };
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                ops.push(Op::Enter { node: p, idx: j });
                            }
                        }
                    }
                    IntFormula::Since(iv, p, q) | IntFormula::Until(iv, p, q) => {
                        let is_since = matches!(node, IntFormula::Since(_, _, _));
                        let range = if is_since {
                            past_window_index_range(trace.ts(), idx, iv)
                        } else {
                            future_window_index_range(trace.ts(), idx, iv)
                        };
                        if range.is_empty() {
                            vals.push(Bool::from_bool(false));
                        } else {
                            ops.push(Op::ExitOr(range.len()));
                            for j in range.rev() {
                                let (p_start, p_end) =
                                    if is_since { (j + 1, idx + 1) } else { (idx, j) };
                                ops.push(Op::ExitAnd(1 + (p_end - p_start)));
                                for k in (p_start..p_end).rev() {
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
    let combined_env = prepend_skolems(&skolem_vars, env_z3);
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

/// Translates a univariate `UniPolyRat` at `z` into an exact `z3::ast::Real` via Horner's method.
pub fn uni_poly_to_z3_real(p: &UniPolyRat, z: &Real) -> Real {
    if p.coeffs.is_empty() {
        return Real::from_rational(0, 1);
    }
    let mut iter = p.coeffs.iter().rev();
    let mut acc = exact_rat_to_real(iter.next().expect("non-empty"));
    for c in iter {
        acc = acc * z + exact_rat_to_real(c);
    }
    acc
}

/// Translates a 1D `BoolNRA` formula at `z` into an exact `z3::ast::Bool`.
pub fn bool_nra_to_z3_ast(phi: &BoolNRA, z: &Real) -> Bool {
    match phi {
        BoolNRA::Guard(b) => Bool::from_bool(*b),
        BoolNRA::Atom { poly, op } => {
            let lhs = uni_poly_to_z3_real(poly, z);
            let zero = Real::from_rational(0, 1);
            cmp_op_real(*op, &lhs, &zero)
        }
        BoolNRA::Neg(p) => bool_nra_to_z3_ast(p, z).not(),
        BoolNRA::Conj(p, q) => bool_and(&[bool_nra_to_z3_ast(p, z), bool_nra_to_z3_ast(q, z)]),
        BoolNRA::Disj(p, q) => bool_or(&[bool_nra_to_z3_ast(p, z), bool_nra_to_z3_ast(q, z)]),
    }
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
