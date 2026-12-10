module

public import CrvBase
public import CrvBlock2.SignSplit

@[expose] public section

namespace CRV

/-!
# Computable Rational Univariate Polynomials, `Sign3`, and Signed Pseudo-Remainders

Provides the denominator-free algebraic kernel for Stage B (pure real-algebraic quantifier
elimination in Restricted Quantifier Collapse, replacing Tarski's procedure in `fmt.pdf` Ch. 13
§13.4 Theorem 13.19): little-endian univariate rational polynomials `UniPolyQ := List ℚ`,
bridge to `Polynomial ℝ` (`toRealPoly`), 3-valued signs (`Sign3`) and comparison checks
(`CmpOp.holdsSign`), and computable `signedPseudoRemQ` with exact root-evaluation and
root-sign identities (`eval_signedPseudoRemQ_at_root`, `sign_eval_signedPseudoRemQ_at_root`).
-/

/-- Little-endian univariate rational polynomial (`[a₀, a₁, ...] ↦ a₀ + a₁ X + ...`). -/
abbrev UniPolyQ := List ℚ

def consTrimQ (a : ℚ) : List ℚ → List ℚ
  | [] => if a = 0 then [] else [a]
  | b :: bs => a :: b :: bs

/-- Strip trailing zeros from a little-endian rational polynomial. -/
def trimPolyQ : List ℚ → List ℚ
  | [] => []
  | a :: as => consTrimQ a (trimPolyQ as)

private theorem consTrimQ_ne_nil_getLast (a : ℚ) (t : List ℚ)
    (ht : ∀ hne : t ≠ [], t.getLast hne ≠ 0) (h : consTrimQ a t ≠ []) :
    (consTrimQ a t).getLast h ≠ 0 := by
  cases t with
  | nil =>
      dsimp only [consTrimQ] at h ⊢
      by_cases ha : a = 0
      · simp [ha] at h
      · simp [ha]
  | cons b bs =>
      have hne : b :: bs ≠ [] := by simp
      have hlast := ht hne
      dsimp only [consTrimQ] at ⊢
      rw [List.getLast_cons hne]
      exact hlast

theorem trimPolyQ_ne_nil_getLast :
    ∀ {p : List ℚ} (h : trimPolyQ p ≠ []), (trimPolyQ p).getLast h ≠ 0
  | [], h => absurd rfl h
  | a :: as, h =>
      consTrimQ_ne_nil_getLast a (trimPolyQ as) (fun hne => trimPolyQ_ne_nil_getLast hne) h

theorem trimPolyQ_idem (p : List ℚ) : trimPolyQ (trimPolyQ p) = trimPolyQ p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [trimPolyQ]
      cases ht : trimPolyQ as with
      | nil =>
          by_cases ha : a = 0 <;> simp [consTrimQ, ha, trimPolyQ]
      | cons b bs =>
          have h1 : trimPolyQ (b :: bs) = b :: bs := by rw [← ht, ih]
          change trimPolyQ (a :: b :: bs) = a :: b :: bs
          conv_lhs => rw [trimPolyQ, h1]
          rfl

theorem trimPolyQ_length_le (p : List ℚ) : (trimPolyQ p).length ≤ p.length := by
  induction p with
  | nil => simp [trimPolyQ]
  | cons a as ih =>
      rw [trimPolyQ]
      cases ht : trimPolyQ as with
      | nil =>
          by_cases ha : a = 0 <;> simp [consTrimQ, ha]
      | cons b bs =>
          have hle : (b :: bs).length ≤ as.length := by rw [← ht]; exact ih
          simp only [consTrimQ, List.length_cons] at hle ⊢
          omega

theorem trimPolyQ_eq_self_of_getLast_ne_zero :
    ∀ {p : List ℚ} (h : p ≠ []), p.getLast h ≠ 0 → trimPolyQ p = p
  | [], h, _ => absurd rfl h
  | [a], _, ha => by
      have ha' : a ≠ 0 := by simpa using ha
      simp [trimPolyQ, consTrimQ, ha']
  | a :: b :: bs, _, hlast => by
      have hne : b :: bs ≠ [] := by simp
      have hlast' : (b :: bs).getLast hne ≠ 0 := by
        simpa [List.getLast_cons hne] using hlast
      have ih := trimPolyQ_eq_self_of_getLast_ne_zero hne hlast'
      change trimPolyQ (a :: b :: bs) = a :: b :: bs
      conv_lhs => rw [trimPolyQ, ih]
      rfl

theorem trimPolyQ_append_zero (p : List ℚ) : trimPolyQ (p ++ [0]) = trimPolyQ p := by
  induction p with
  | nil => simp [trimPolyQ, consTrimQ]
  | cons a as ih =>
      change trimPolyQ (a :: (as ++ [0])) = trimPolyQ (a :: as)
      simp only [trimPolyQ, ih]

/-- Evaluate a little-endian rational polynomial at a real `x` via Horner's rule. -/
noncomputable def evalPolyR (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: as => (a : ℝ) + x * evalPolyR x as

@[simp] theorem evalPolyR_nil (x : ℝ) : evalPolyR x [] = 0 := rfl

@[simp] theorem evalPolyR_cons (x : ℝ) (a : ℚ) (as : List ℚ) :
    evalPolyR x (a :: as) = (a : ℝ) + x * evalPolyR x as := rfl

theorem evalPolyR_trimPolyQ (x : ℝ) (p : List ℚ) :
    evalPolyR x (trimPolyQ p) = evalPolyR x p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [trimPolyQ]
      cases ht : trimPolyQ as with
      | nil =>
          have has : evalPolyR x as = 0 := by rw [← ih, ht]; rfl
          by_cases ha : a = 0 <;> simp [consTrimQ, ha, has]
      | cons b bs =>
          have has : evalPolyR x as = (b : ℝ) + x * evalPolyR x bs := by
            rw [← ih, ht]; rfl
          simp [consTrimQ, has]

theorem evalPolyR_append_singleton (x : ℝ) (p : List ℚ) (c : ℚ) :
    evalPolyR x (p ++ [c]) = evalPolyR x p + (c : ℝ) * x ^ p.length := by
  induction p with
  | nil => simp
  | cons a as ih =>
      simp [ih, pow_succ']
      ring

theorem evalPolyR_eq_dropLast_add (x : ℝ) {p : List ℚ} (h : p ≠ []) :
    evalPolyR x p = evalPolyR x p.dropLast + (p.getLast h : ℝ) * x ^ (p.length - 1) := by
  have hlen : p.dropLast.length = p.length - 1 := by simp
  conv_lhs => rw [← List.dropLast_append_getLast h]
  rw [evalPolyR_append_singleton, hlen]

/-- Polynomial addition on little-endian rational lists. -/
def addPolyQ : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addPolyQ as bs

/-- Polynomial subtraction on little-endian rational lists. -/
def subPolyQ : List ℚ → List ℚ → List ℚ
  | [], q => q.map (fun b => -b)
  | p, [] => p
  | a :: as, b :: bs => (a - b) :: subPolyQ as bs

/-- Scalar multiplication on little-endian rational lists. -/
def smulPolyQ (c : ℚ) (p : List ℚ) : List ℚ :=
  p.map (fun a => c * a)

/-- Multiplication by `X^n` on little-endian rational lists. -/
def mulMonomialQ (n : Nat) (p : List ℚ) : List ℚ :=
  List.replicate n 0 ++ p

def derivPolyAuxQ (k : Nat) : List ℚ → List ℚ
  | [] => []
  | a :: as => ((k : ℚ) * a) :: derivPolyAuxQ (k + 1) as

/-- Formal derivative on little-endian rational polynomials, trimmed cleanly. -/
def derivPolyQ : List ℚ → List ℚ
  | [] => []
  | _ :: as => trimPolyQ (derivPolyAuxQ 1 as)

theorem addPolyQ_length (p q : List ℚ) :
    (addPolyQ p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addPolyQ]
  | cons a as ih =>
      cases q with
      | nil => simp [addPolyQ]
      | cons b bs => simp [addPolyQ, ih, Nat.succ_max_succ]

theorem subPolyQ_length (p q : List ℚ) :
    (subPolyQ p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [subPolyQ]
  | cons a as ih =>
      cases q with
      | nil => simp [subPolyQ]
      | cons b bs => simp [subPolyQ, ih, Nat.succ_max_succ]

@[simp] theorem smulPolyQ_length (c : ℚ) (p : List ℚ) :
    (smulPolyQ c p).length = p.length := by
  simp [smulPolyQ]

@[simp] theorem mulMonomialQ_length (n : Nat) (p : List ℚ) :
    (mulMonomialQ n p).length = n + p.length := by
  simp [mulMonomialQ]

theorem derivPolyAuxQ_length (k : Nat) (p : List ℚ) :
    (derivPolyAuxQ k p).length = p.length := by
  induction p generalizing k with
  | nil => rfl
  | cons a as ih => simp [derivPolyAuxQ, ih]

theorem derivPolyAuxQ_succ (k : Nat) (p : List ℚ) :
    derivPolyAuxQ (k + 1) p = addPolyQ p (derivPolyAuxQ k p) := by
  induction p generalizing k with
  | nil => rfl
  | cons a as ih =>
      simp only [derivPolyAuxQ, addPolyQ, ih (k + 1)]
      congr 1
      push_cast
      ring

theorem derivPolyQ_length_lt {p : List ℚ} (h : 2 ≤ (trimPolyQ p).length) :
    (derivPolyQ (trimPolyQ p)).length < (trimPolyQ p).length := by
  cases ht : trimPolyQ p with
  | nil => simp [ht] at h
  | cons a as =>
      simp only [derivPolyQ]
      have hle := trimPolyQ_length_le (derivPolyAuxQ 1 as)
      rw [derivPolyAuxQ_length] at hle
      simp only [List.length_cons]
      omega

theorem derivPolyQ_trimmed (p : List ℚ) :
    trimPolyQ (derivPolyQ p) = derivPolyQ p := by
  cases p with
  | nil => rfl
  | cons _ as => exact trimPolyQ_idem _

/-- Bridge from little-endian rational lists to Mathlib's `Polynomial ℝ`. -/
noncomputable def toRealPoly : List ℚ → Polynomial ℝ
  | [] => 0
  | a :: as => Polynomial.C (a : ℝ) + Polynomial.X * toRealPoly as

@[simp] theorem toRealPoly_nil : toRealPoly [] = 0 := rfl

@[simp] theorem toRealPoly_cons (a : ℚ) (as : List ℚ) :
    toRealPoly (a :: as) = Polynomial.C (a : ℝ) + Polynomial.X * toRealPoly as := rfl

theorem toRealPoly_eval (x : ℝ) (p : List ℚ) :
    (toRealPoly p).eval x = evalPolyR x p := by
  induction p with
  | nil => simp
  | cons a as ih => simp [ih]

theorem toRealPoly_trimPolyQ (p : List ℚ) :
    toRealPoly (trimPolyQ p) = toRealPoly p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [trimPolyQ]
      cases ht : trimPolyQ as with
      | nil =>
          have has : toRealPoly as = 0 := by rw [← ih, ht]; rfl
          by_cases ha : a = 0 <;> simp [consTrimQ, ha, has]
      | cons b bs =>
          have has : toRealPoly as = toRealPoly (b :: bs) := by rw [← ih, ht]
          simp [consTrimQ, has]

theorem toRealPoly_addPolyQ (p q : List ℚ) :
    toRealPoly (addPolyQ p q) = toRealPoly p + toRealPoly q := by
  induction p generalizing q with
  | nil => simp [addPolyQ]
  | cons a as ih =>
      cases q with
      | nil => simp [addPolyQ]
      | cons b bs =>
          simp only [addPolyQ, toRealPoly_cons, Rat.cast_add, map_add, ih]
          ring

theorem toRealPoly_subPolyQ (p q : List ℚ) :
    toRealPoly (subPolyQ p q) = toRealPoly p - toRealPoly q := by
  induction p generalizing q with
  | nil =>
      simp only [subPolyQ, toRealPoly_nil, zero_sub]
      induction q with
      | nil => simp only [List.map_nil, toRealPoly_nil, neg_zero]
      | cons b bs ihq =>
          simp only [List.map_cons, toRealPoly_cons, Rat.cast_neg, map_neg, ihq]
          ring
  | cons a as ih =>
      cases q with
      | nil => simp only [subPolyQ, toRealPoly_nil, sub_zero]
      | cons b bs =>
          simp only [subPolyQ, toRealPoly_cons, Rat.cast_sub, map_sub, ih]
          ring

theorem toRealPoly_smulPolyQ (c : ℚ) (p : List ℚ) :
    toRealPoly (smulPolyQ c p) = Polynomial.C (c : ℝ) * toRealPoly p := by
  induction p with
  | nil => simp [smulPolyQ]
  | cons a as ih =>
      simp only [smulPolyQ, List.map_cons, toRealPoly_cons, Rat.cast_mul, map_mul]
      change Polynomial.C (c : ℝ) * Polynomial.C (a : ℝ) +
        Polynomial.X * toRealPoly (smulPolyQ c as) = _
      rw [ih]
      ring

theorem toRealPoly_mulMonomialQ (n : Nat) (p : List ℚ) :
    toRealPoly (mulMonomialQ n p) = Polynomial.X ^ n * toRealPoly p := by
  induction n with
  | zero => simp [mulMonomialQ]
  | succ n ih =>
      change toRealPoly (0 :: mulMonomialQ n p) = _
      simp only [toRealPoly_cons, Rat.cast_zero, map_zero, zero_add, ih, pow_succ']
      ring

private theorem toRealPoly_derivPolyAuxQ_one (p : List ℚ) :
    toRealPoly (derivPolyAuxQ 1 p) = toRealPoly p + Polynomial.X * (toRealPoly p).derivative := by
  induction p with
  | nil => simp [derivPolyAuxQ]
  | cons a as ih =>
      have hderiv : derivPolyAuxQ 1 (a :: as) = a :: derivPolyAuxQ 2 as := by
        simp [derivPolyAuxQ]
      rw [hderiv, derivPolyAuxQ_succ 1 as]
      simp only [toRealPoly_cons, toRealPoly_addPolyQ, ih, map_add,
        Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
      ring

theorem toRealPoly_derivPolyQ (p : List ℚ) :
    toRealPoly (derivPolyQ p) = (toRealPoly p).derivative := by
  cases p with
  | nil => simp [derivPolyQ]
  | cons a as =>
      simp only [derivPolyQ, toRealPoly_trimPolyQ, toRealPoly_derivPolyAuxQ_one,
        toRealPoly_cons, map_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]

@[simp] theorem evalPolyR_addPolyQ (x : ℝ) (p q : List ℚ) :
    evalPolyR x (addPolyQ p q) = evalPolyR x p + evalPolyR x q := by
  simp only [← toRealPoly_eval, toRealPoly_addPolyQ, Polynomial.eval_add]

@[simp] theorem evalPolyR_subPolyQ (x : ℝ) (p q : List ℚ) :
    evalPolyR x (subPolyQ p q) = evalPolyR x p - evalPolyR x q := by
  simp only [← toRealPoly_eval, toRealPoly_subPolyQ, Polynomial.eval_sub]

@[simp] theorem evalPolyR_smulPolyQ (x : ℝ) (c : ℚ) (p : List ℚ) :
    evalPolyR x (smulPolyQ c p) = (c : ℝ) * evalPolyR x p := by
  simp only [← toRealPoly_eval, toRealPoly_smulPolyQ, Polynomial.eval_mul, Polynomial.eval_C]

@[simp] theorem evalPolyR_mulMonomialQ (x : ℝ) (n : Nat) (p : List ℚ) :
    evalPolyR x (mulMonomialQ n p) = x ^ n * evalPolyR x p := by
  simp only [← toRealPoly_eval, toRealPoly_mulMonomialQ, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]

/-! ## Three-valued sign algebra (`Sign3`) -/

inductive Sign3 where
  | neg | zero | pos
  deriving DecidableEq, Repr

namespace Sign3

def mul : Sign3 → Sign3 → Sign3
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos, s => s
  | s, .pos => s
  | .neg, .neg => .pos

def pow : Sign3 → Nat → Sign3
  | _, 0 => .pos
  | s, n + 1 => mul s (pow s n)

def ofRat (q : ℚ) : Sign3 :=
  if q < 0 then .neg else if q = 0 then .zero else .pos

noncomputable def ofReal (x : ℝ) : Sign3 :=
  if x < 0 then .neg else if x = 0 then .zero else .pos

@[simp] theorem mul_pos_left (s : Sign3) : mul .pos s = s := by cases s <;> rfl
@[simp] theorem mul_pos_right (s : Sign3) : mul s .pos = s := by cases s <;> rfl
@[simp] theorem mul_zero_left (s : Sign3) : mul .zero s = .zero := by cases s <;> rfl
@[simp] theorem mul_zero_right (s : Sign3) : mul s .zero = .zero := by cases s <;> rfl

theorem mul_comm (a b : Sign3) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : Sign3) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_self_of_ne_zero {s : Sign3} (hs : s ≠ .zero) : mul s s = .pos := by
  cases s with
  | neg => rfl
  | zero => exact (hs rfl).elim
  | pos => rfl

theorem pow_ne_zero {s : Sign3} (hs : s ≠ .zero) (n : Nat) : pow s n ≠ .zero := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
      cases s with
      | zero => exact (hs rfl).elim
      | pos =>
          have ih' : pow .pos n ≠ .zero := ih
          cases hp : pow .pos n <;> simp [pow, mul, hp] at ih' ⊢
      | neg =>
          have ih' : pow .neg n ≠ .zero := ih
          cases hp : pow .neg n <;> simp [pow, mul, hp] at ih' ⊢

@[simp] theorem ofReal_zero : ofReal 0 = .zero := by
  simp [ofReal]

@[simp] theorem ofReal_ratCast (q : ℚ) : ofReal (q : ℝ) = ofRat q := by
  by_cases hneg : q < 0
  · have hr : (q : ℝ) < 0 := by exact_mod_cast hneg
    simp [ofReal, ofRat, hneg, hr]
  · by_cases hzero : q = 0
    · subst q
      simp [ofReal, ofRat]
    · have hr1 : ¬ (q : ℝ) < 0 := by exact_mod_cast hneg
      have hr2 : (q : ℝ) ≠ 0 := by exact_mod_cast hzero
      simp [ofReal, ofRat, hneg, hzero, hr1, hr2]

theorem ofReal_eq_zero_iff (x : ℝ) : ofReal x = .zero ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [ofReal, h, h.ne]
  · simp [ofReal]
  · simp [ofReal, h.not_gt, h.ne']

theorem ofReal_eq_pos_iff (x : ℝ) : ofReal x = .pos ↔ 0 < x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [ofReal, h, h.not_gt]
  · simp [ofReal]
  · simp [ofReal, h.not_gt, h.ne', h]

theorem ofReal_eq_neg_iff (x : ℝ) : ofReal x = .neg ↔ x < 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [ofReal, h]
  · simp [ofReal]
  · simp [ofReal, h.not_gt, h.ne']

theorem ofRat_ne_zero_iff (q : ℚ) : ofRat q ≠ .zero ↔ q ≠ 0 := by
  rw [← ofReal_ratCast, ne_eq, ofReal_eq_zero_iff]
  exact Rat.cast_ne_zero

theorem ofReal_mul (x y : ℝ) : ofReal (x * y) = mul (ofReal x) (ofReal y) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hp : 0 < x * y := mul_pos_of_neg_of_neg hx hy
    simp [ofReal, hx, hy, hp.not_gt, hp.ne', mul]
  · simp [ofReal]
  · have hn : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    simp [ofReal, hx, hy.not_gt, hy.ne', hn, mul]
  · simp [ofReal]
  · simp [ofReal]
  · simp [ofReal]
  · have hn : x * y < 0 := mul_neg_of_pos_of_neg hx hy
    simp [ofReal, hx.not_gt, hx.ne', hy, hn, mul]
  · simp [ofReal]
  · have hp : 0 < x * y := mul_pos hx hy
    simp [ofReal, hx.not_gt, hx.ne', hy.not_gt, hy.ne', hp.not_gt, hp.ne', mul]

theorem ofReal_pow (x : ℝ) (n : Nat) : ofReal (x ^ n) = pow (ofReal x) n := by
  induction n with
  | zero => simp [pow, ofReal]
  | succ n ih => rw [pow_succ', ofReal_mul, ih, pow]

theorem ofReal_neg (x : ℝ) : ofReal (-x) = mul .neg (ofReal x) := by
  have hm := ofReal_mul (-1) x
  have h1 : ofReal (-1) = .neg := by simp [ofReal]
  rw [neg_one_mul] at hm
  rw [hm, h1]

end Sign3

def CmpOp.holdsSign (op : CmpOp) (s : Sign3) : Bool :=
  match op, s with
  | .eq, .zero => true
  | .eq, _ => false
  | .ne, .zero => false
  | .ne, _ => true
  | .lt, .neg => true
  | .lt, _ => false
  | .le, .pos => false
  | .le, _ => true
  | .gt, .pos => true
  | .gt, _ => false
  | .ge, .neg => false
  | .ge, _ => true

theorem holdsSign_iff (op : CmpOp) (x : ℝ) :
    op.holdsSign (Sign3.ofReal x) = true ↔ op.eval x 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hs : Sign3.ofReal x = .neg := (Sign3.ofReal_eq_neg_iff x).mpr h
    rw [hs]
    cases op <;> simp [CmpOp.holdsSign, CmpOp.eval, h, h.ne, h.le, h.not_gt, h.not_ge]
  · simp only [Sign3.ofReal_zero]
    cases op <;> simp [CmpOp.holdsSign, CmpOp.eval]
  · have hs : Sign3.ofReal x = .pos := (Sign3.ofReal_eq_pos_iff x).mpr h
    rw [hs]
    cases op <;> simp [CmpOp.holdsSign, CmpOp.eval, h, h.ne', h.le, h.not_gt, h.not_ge]

/-! ## Computable Signed Pseudo-Remainder -/

/-- One denominator-free leading-term cancellation step of `p` by `q`. -/
def pseudoStepQ (p q : List ℚ) : List ℚ :=
  let pt := trimPolyQ p
  let qt := trimPolyQ q
  if hq : qt = [] then pt
  else if hlen : qt.length ≤ pt.length then
    let a := pt.getLast (by
      intro h
      have h0 : pt.length = 0 := by simp [h]
      have hpos : 0 < qt.length := List.length_pos_of_ne_nil hq
      omega)
    let b := qt.getLast hq
    let d := pt.length - qt.length
    trimPolyQ (subPolyQ (smulPolyQ b pt) (mulMonomialQ d (smulPolyQ a qt)))
  else pt

private theorem pseudoStepQ_eq_dropLast (p q : List ℚ)
    (hq : trimPolyQ q ≠ []) (hlen : (trimPolyQ q).length ≤ (trimPolyQ p).length) :
    let pt := trimPolyQ p
    let qt := trimPolyQ q
    let a := pt.getLast (by
      intro h
      have h0 : pt.length = 0 := by simp [h]
      have hpos : 0 < qt.length := List.length_pos_of_ne_nil hq
      change qt.length ≤ pt.length at hlen
      omega)
    let b := qt.getLast hq
    let d := pt.length - qt.length
    pseudoStepQ p q = trimPolyQ (subPolyQ (smulPolyQ b pt.dropLast) (mulMonomialQ d (smulPolyQ a qt.dropLast))) := by
  intro pt qt a b d
  have hpt : pt ≠ [] := by
    intro h
    have h0 : pt.length = 0 := by simp [h]
    have hpos : 0 < qt.length := List.length_pos_of_ne_nil hq
    change qt.length ≤ pt.length at hlen
    omega
  have hqt : qt ≠ [] := hq
  have h1 : pt.dropLast.length = pt.length - 1 := by simp
  have h2 : (mulMonomialQ d (smulPolyQ a qt.dropLast)).length = pt.length - 1 := by
    have hqtlen : 1 ≤ qt.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hqt)
    simp only [mulMonomialQ_length, smulPolyQ_length, List.length_dropLast, d]
    change qt.length ≤ pt.length at hlen
    omega
  have hsubAppend : ∀ (u v : List ℚ) (x y : ℚ), u.length = v.length →
      subPolyQ (u ++ [x]) (v ++ [y]) = subPolyQ u v ++ [x - y] := by
    intro u v x y huv
    induction u generalizing v with
    | nil =>
        cases v with
        | nil => rfl
        | cons _ _ => simp at huv
    | cons u0 us ih =>
        cases v with
        | nil => simp at huv
        | cons v0 vs =>
            simp only [List.cons_append, subPolyQ, List.length_cons, Nat.succ.injEq] at huv ⊢
            congr 1
            exact ih vs huv
  have hsmulPt : smulPolyQ b pt = smulPolyQ b pt.dropLast ++ [b * a] := by
    conv_lhs => rw [← List.dropLast_append_getLast hpt]
    simp [smulPolyQ, a]
  have hmulQt : mulMonomialQ d (smulPolyQ a qt) =
      mulMonomialQ d (smulPolyQ a qt.dropLast) ++ [a * b] := by
    conv_lhs => rw [← List.dropLast_append_getLast hqt]
    simp [mulMonomialQ, smulPolyQ, b, List.append_assoc]
  have hlenEq : (smulPolyQ b pt.dropLast).length = (mulMonomialQ d (smulPolyQ a qt.dropLast)).length := by
    simp [h1, h2]
  simp only [pseudoStepQ, hq, ↓reduceDIte, hlen]
  rw [hsmulPt, hmulQt, hsubAppend _ _ (b * a) (a * b) hlenEq]
  have hzero : b * a - a * b = 0 := by ring
  rw [hzero, trimPolyQ_append_zero]

theorem pseudoStepQ_trimmed (p q : List ℚ) :
    trimPolyQ (pseudoStepQ p q) = pseudoStepQ p q := by
  dsimp only [pseudoStepQ]
  split
  · exact trimPolyQ_idem p
  · split
    · exact trimPolyQ_idem _
    · exact trimPolyQ_idem p

theorem pseudoStepQ_trim_length_lt {p q : List ℚ}
    (hq : 2 ≤ (trimPolyQ q).length) (hlen : (trimPolyQ q).length ≤ (trimPolyQ p).length) :
    (trimPolyQ (pseudoStepQ p q)).length < (trimPolyQ p).length := by
  have hqne : trimPolyQ q ≠ [] := by intro h; simp [h] at hq
  rw [pseudoStepQ_trimmed, pseudoStepQ_eq_dropLast p q hqne hlen]
  have hptne : trimPolyQ p ≠ [] := by
    intro h
    have h0 : (trimPolyQ p).length = 0 := by simp [h]
    omega
  have hle := trimPolyQ_length_le
    (subPolyQ (smulPolyQ ((trimPolyQ q).getLast hqne) (trimPolyQ p).dropLast)
      (mulMonomialQ ((trimPolyQ p).length - (trimPolyQ q).length)
        (smulPolyQ ((trimPolyQ p).getLast hptne) (trimPolyQ q).dropLast)))
  rw [subPolyQ_length, smulPolyQ_length, mulMonomialQ_length, smulPolyQ_length,
    List.length_dropLast, List.length_dropLast] at hle
  omega

theorem evalPolyR_pseudoStepQ_at_root {p q : List ℚ} {x : ℝ}
    (hq : 2 ≤ (trimPolyQ q).length) (hlen : (trimPolyQ q).length ≤ (trimPolyQ p).length)
    (hroot : evalPolyR x (trimPolyQ q) = 0) :
    evalPolyR x (pseudoStepQ p q) =
      (((trimPolyQ q).getLast (by intro h; simp [h] at hq) : ℚ) : ℝ) * evalPolyR x p := by
  have hqne : trimPolyQ q ≠ [] := by intro h; simp [h] at hq
  simp only [pseudoStepQ, hqne, ↓reduceDIte, hlen]
  rw [evalPolyR_trimPolyQ, evalPolyR_subPolyQ, evalPolyR_smulPolyQ,
    evalPolyR_mulMonomialQ, evalPolyR_smulPolyQ, hroot, mul_zero, mul_zero, sub_zero,
    evalPolyR_trimPolyQ]

/-- Iterated signed pseudo-remainder `(r, k)` of `p` modulo `q`, recording step count `k`. -/
def signedPseudoRemQ (p q : List ℚ) : List ℚ × Nat :=
  let pt := trimPolyQ p
  let qt := trimPolyQ q
  if hq : 2 ≤ qt.length then
    if hlen : qt.length ≤ pt.length then
      let step := pseudoStepQ pt qt
      let res := signedPseudoRemQ step qt
      (res.1, res.2 + 1)
    else
      (pt, 0)
  else
    (pt, 0)
termination_by (trimPolyQ p).length
decreasing_by
  have hqt : trimPolyQ (trimPolyQ q) = trimPolyQ q := trimPolyQ_idem q
  have hpt : trimPolyQ (trimPolyQ p) = trimPolyQ p := trimPolyQ_idem p
  have h1 := pseudoStepQ_trim_length_lt (p := trimPolyQ p) (q := trimPolyQ q)
    (by simpa [hqt] using hq) (by simpa [hpt, hqt] using hlen)
  simpa [hpt] using h1

private theorem signedPseudoRemQ_of_le (p q : List ℚ)
    (hq : 2 ≤ (trimPolyQ q).length) (hlen : (trimPolyQ q).length ≤ (trimPolyQ p).length) :
    signedPseudoRemQ p q =
      let res := signedPseudoRemQ (pseudoStepQ (trimPolyQ p) (trimPolyQ q)) (trimPolyQ q)
      (res.1, res.2 + 1) := by
  conv_lhs => rw [signedPseudoRemQ]
  simp only [hq, ↓reduceDIte, hlen]

private theorem signedPseudoRemQ_of_lt (p q : List ℚ)
    (hq : 2 ≤ (trimPolyQ q).length) (hlt : (trimPolyQ p).length < (trimPolyQ q).length) :
    signedPseudoRemQ p q = (trimPolyQ p, 0) := by
  conv_lhs => rw [signedPseudoRemQ]
  simp only [hq, ↓reduceDIte, Nat.not_le_of_lt hlt]

theorem signedPseudoRemQ_trimmed (p q : List ℚ) :
    trimPolyQ (signedPseudoRemQ p q).1 = (signedPseudoRemQ p q).1 := by
  induction hn : (trimPolyQ p).length using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
      by_cases hq : 2 ≤ (trimPolyQ q).length
      · by_cases hlen : (trimPolyQ q).length ≤ (trimPolyQ p).length
        · rw [signedPseudoRemQ_of_le p q hq hlen]
          have hqt : trimPolyQ (trimPolyQ q) = trimPolyQ q := trimPolyQ_idem q
          have hpt : trimPolyQ (trimPolyQ p) = trimPolyQ p := trimPolyQ_idem p
          have hlt : (trimPolyQ (pseudoStepQ (trimPolyQ p) (trimPolyQ q))).length < n := by
            rw [← hn]
            simpa [hpt, hqt] using pseudoStepQ_trim_length_lt (p := trimPolyQ p) (q := trimPolyQ q)
              (by simpa [hqt] using hq) (by simpa [hpt, hqt] using hlen)
          exact ih _ hlt (pseudoStepQ (trimPolyQ p) (trimPolyQ q)) (trimPolyQ q) rfl
        · rw [signedPseudoRemQ_of_lt p q hq (Nat.lt_of_not_ge hlen)]
          exact trimPolyQ_idem p
      · conv_lhs => rw [signedPseudoRemQ]; simp only [hq, ↓reduceDIte]
        conv_rhs => rw [signedPseudoRemQ]; simp only [hq, ↓reduceDIte]
        exact trimPolyQ_idem p

theorem signedPseudoRemQ_trimmed_len_lt {p q : List ℚ}
    (hq : 2 ≤ (trimPolyQ q).length) :
    let r := (signedPseudoRemQ p q).1
    trimPolyQ r = [] ∨ (trimPolyQ r).length < (trimPolyQ q).length := by
  right
  revert hq
  induction hn : (trimPolyQ p).length using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
      intro hq
      by_cases hlen : (trimPolyQ q).length ≤ (trimPolyQ p).length
      · rw [signedPseudoRemQ_of_le p q hq hlen]
        have hqt : trimPolyQ (trimPolyQ q) = trimPolyQ q := trimPolyQ_idem q
        have hpt : trimPolyQ (trimPolyQ p) = trimPolyQ p := trimPolyQ_idem p
        have hlt : (trimPolyQ (pseudoStepQ (trimPolyQ p) (trimPolyQ q))).length < n := by
          rw [← hn]
          simpa [hpt, hqt] using pseudoStepQ_trim_length_lt (p := trimPolyQ p) (q := trimPolyQ q)
            (by simpa [hqt] using hq) (by simpa [hpt, hqt] using hlen)
        have hrec := ih _ hlt rfl (p := pseudoStepQ (trimPolyQ p) (trimPolyQ q)) (q := trimPolyQ q)
          (by simpa [hqt] using hq)
        simpa [signedPseudoRemQ_trimmed, hqt] using hrec
      · rw [signedPseudoRemQ_of_lt p q hq (Nat.lt_of_not_ge hlen), trimPolyQ_idem]
        exact Nat.lt_of_not_ge hlen

theorem eval_signedPseudoRemQ_at_root {p q : List ℚ} {x : ℝ}
    (hq : 2 ≤ (trimPolyQ q).length)
    (hroot : evalPolyR x (trimPolyQ q) = 0) :
    evalPolyR x (signedPseudoRemQ p q).1 =
      (((trimPolyQ q).getLast (by intro h; simp [h] at hq) : ℚ) : ℝ) ^ (signedPseudoRemQ p q).2 *
        evalPolyR x p := by
  revert hq hroot
  induction hn : (trimPolyQ p).length using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
      intro hq hroot
      by_cases hlen : (trimPolyQ q).length ≤ (trimPolyQ p).length
      · rw [signedPseudoRemQ_of_le p q hq hlen]
        have hqt : trimPolyQ (trimPolyQ q) = trimPolyQ q := trimPolyQ_idem q
        have hpt : trimPolyQ (trimPolyQ p) = trimPolyQ p := trimPolyQ_idem p
        let step := pseudoStepQ (trimPolyQ p) (trimPolyQ q)
        have hlt : (trimPolyQ step).length < n := by
          rw [← hn]
          simpa [step, hpt, hqt] using pseudoStepQ_trim_length_lt (p := trimPolyQ p) (q := trimPolyQ q)
            (by simpa [hqt] using hq) (by simpa [hpt, hqt] using hlen)
        have hrec := ih (trimPolyQ step).length hlt rfl (p := step) (q := trimPolyQ q)
          (by simpa [hqt] using hq) (by simpa [hqt] using hroot)
        have hstep : evalPolyR x step =
            (((trimPolyQ q).getLast (by intro h; simp [h] at hq) : ℚ) : ℝ) * evalPolyR x p := by
          have hstep0 := evalPolyR_pseudoStepQ_at_root (p := trimPolyQ p) (q := trimPolyQ q)
            (by simpa [hqt] using hq) (by simpa [hpt, hqt] using hlen) (by simpa [hqt] using hroot)
          simpa [step, hqt, evalPolyR_trimPolyQ] using hstep0
        dsimp only
        simp only [hqt] at hrec
        rw [hrec, hstep, pow_succ]
        ring
      · rw [signedPseudoRemQ_of_lt p q hq (Nat.lt_of_not_ge hlen)]
        simp [evalPolyR_trimPolyQ]

/-- Exact root-sign identity: at any root `x` of `qt = trimPolyQ q` (`qt.length ≥ 2`),
`Sign3.ofReal (evalPolyR x p)` equals `sgn(lc qt)^k * sgn(evalPolyR x r)`. -/
theorem sign_eval_signedPseudoRemQ_at_root {p q : List ℚ} {x : ℝ}
    (hq : 2 ≤ (trimPolyQ q).length)
    (hroot : evalPolyR x (trimPolyQ q) = 0) :
    let qt := trimPolyQ q
    let hne : qt ≠ [] := by intro h; simp [qt, h] at hq
    Sign3.ofReal (evalPolyR x p) =
      ((Sign3.ofRat (qt.getLast hne)).pow (signedPseudoRemQ p q).2).mul
        (Sign3.ofReal (evalPolyR x (signedPseudoRemQ p q).1)) := by
  intro qt hne
  have heval := eval_signedPseudoRemQ_at_root (p := p) hq hroot
  have hsign := congrArg Sign3.ofReal heval
  rw [Sign3.ofReal_mul, Sign3.ofReal_pow, Sign3.ofReal_ratCast] at hsign
  have hqt_ne : trimPolyQ q ≠ [] := by intro h; simp [h] at hq
  have hlc_ne : qt.getLast hne ≠ 0 := trimPolyQ_ne_nil_getLast hqt_ne
  have hs_ne : Sign3.ofRat (qt.getLast hne) ≠ .zero :=
    (Sign3.ofRat_ne_zero_iff _).mpr hlc_ne
  have hpow_ne : (Sign3.ofRat (qt.getLast hne)).pow (signedPseudoRemQ p q).2 ≠ .zero :=
    Sign3.pow_ne_zero hs_ne _
  calc
    Sign3.ofReal (evalPolyR x p)
        = Sign3.mul .pos (Sign3.ofReal (evalPolyR x p)) := (Sign3.mul_pos_left _).symm
    _ = Sign3.mul (Sign3.mul ((Sign3.ofRat (qt.getLast hne)).pow (signedPseudoRemQ p q).2)
          ((Sign3.ofRat (qt.getLast hne)).pow (signedPseudoRemQ p q).2))
          (Sign3.ofReal (evalPolyR x p)) := by rw [Sign3.mul_self_of_ne_zero hpow_ne]
    _ = Sign3.mul ((Sign3.ofRat (qt.getLast hne)).pow (signedPseudoRemQ p q).2)
          (Sign3.mul ((Sign3.ofRat (qt.getLast hne)).pow (signedPseudoRemQ p q).2)
            (Sign3.ofReal (evalPolyR x p))) := Sign3.mul_assoc ..
    _ = Sign3.mul ((Sign3.ofRat (qt.getLast hne)).pow (signedPseudoRemQ p q).2)
          (Sign3.ofReal (evalPolyR x (signedPseudoRemQ p q).1)) := by
          rw [← hsign]

end CRV
