module

public import CrvBase
public import CrvBlock2.SignSplit
public import CrvBlock6.SignedPseudoRem
public import CrvBlock6.Hormander1D

@[expose] public section

namespace CRV

/-!
# Certified 1D NRA Interval Filtering and Cauchy Tail Closure

Implements and proves sound the GPU-friendly 3-valued outward-rounded interval
filtering layer for univariate `BoolNRA` formulas over unbounded `ℝ`, backed by
exact Cauchy root bounds and Cohen–Hörmander fallback (`Hormander1D.nraDecide1`):

1. **Rational closed intervals and parameterized outward rounding** (zero global axioms):
   `RatInterval`, `ExtInterval` (`bounded I | unknown`), and `OutwardIntervalOps`
   carrying explicit conservative inclusion fields (instantiated by `exactOutwardOps`
   over `ℚ`, and modelling CUDA `__dadd_rd/__dadd_ru/__dsub_rd/__dsub_ru/__dmul_rd/__dmul_ru`
   widening to `unknown` on overflow/non-finite results).
2. **Conservative Horner polynomial evaluation and Kleene 3-valued formulas**:
   `evalPolyInterval` + `evalPolyInterval_sound`, `IntervalBool3`, `evalAtom3`,
   `evalBoolNRA3`, `evalBoolNRA3_true_sound`, and `evalBoolNRA3_false_sound`.
3. **Unbounded `ℝ` Cauchy tail closure**:
   `cauchyBoundPolyQ`, `cauchyBoundQ`, `tailPosSignQ`, `tailNegSignQ`,
   `evalTailSignPos` / `evalTailSignNeg` + `tail_sign_pos_sound` / `tail_sign_neg_sound`,
   `CoversBox`, computable `coversBoxB` + `coversBoxB_sound`, `FilterVerdict`,
   `filterBoolNRA`, `filter_definiteTrue_sound`, and `filter_definiteFalse_sound`.
4. **End-to-end Filter-then-Fallback (single formula and batch)**:
   `filterThenDecide` + `filterThenDecide_sound` (`↔ ∃ z : ℝ, φ.eval z`),
   `filterThenDecide_eq_nraDecide1`, `filterBatchThenFallback` + `filterBatchThenFallback_sound`.
-/

/-! ## 1. Rational Closed Intervals and Parameterized Outward-Rounded Arithmetic -/

/-- Non-empty rational closed interval `[lo, hi]`. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi
  deriving DecidableEq, Repr

namespace RatInterval

def mem (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def singleton (q : ℚ) : RatInterval :=
  ⟨q, q, le_rfl⟩

theorem mem_singleton (q : ℚ) : (singleton q).mem (q : ℝ) :=
  ⟨le_rfl, le_rfl⟩

theorem mem_lo (I : RatInterval) : I.mem (I.lo : ℝ) := by
  exact ⟨le_rfl, by exact_mod_cast I.valid⟩

def add (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.valid J.valid⟩

def sub (I J : RatInterval) : RatInterval :=
  ⟨I.lo - J.hi, I.hi - J.lo, sub_le_sub I.valid J.valid⟩

def mulBounds (I J : RatInterval) : List ℚ :=
  [I.lo * J.lo, I.lo * J.hi, I.hi * J.lo, I.hi * J.hi]

def mulMin4 (a b c d : ℚ) : ℚ :=
  min (min a b) (min c d)

def mulMax4 (a b c d : ℚ) : ℚ :=
  max (max a b) (max c d)

def mul (I J : RatInterval) : RatInterval :=
  ⟨mulMin4 (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi),
   mulMax4 (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi),
   by
     unfold mulMin4 mulMax4
     exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))⟩

theorem add_mem {I J : RatInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (add I J).mem (x + y) := by
  change ((I.lo + J.lo : ℚ) : ℝ) ≤ x + y ∧ x + y ≤ ((I.hi + J.hi : ℚ) : ℝ)
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : RatInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (sub I J).mem (x - y) := by
  change ((I.lo - J.hi : ℚ) : ℝ) ≤ x - y ∧ x - y ≤ ((I.hi - J.lo : ℚ) : ℝ)
  push_cast
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem mul_mem_of_corners {a b c d x y lo hi : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d)
    (hac : lo ≤ a * c ∧ a * c ≤ hi) (had : lo ≤ a * d ∧ a * d ≤ hi)
    (hbc : lo ≤ b * c ∧ b * c ≤ hi) (hbd : lo ≤ b * d ∧ b * d ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  have atEndpoint {u : ℝ} (hc : lo ≤ u * c ∧ u * c ≤ hi)
      (hd : lo ≤ u * d ∧ u * d ≤ hi) : lo ≤ u * y ∧ u * y ≤ hi := by
    rcases le_total 0 u with hu | hu
    · exact ⟨hc.1.trans (mul_le_mul_of_nonneg_left hcy hu),
        (mul_le_mul_of_nonneg_left hyd hu).trans hd.2⟩
    · exact ⟨hd.1.trans (mul_le_mul_of_nonpos_left hyd hu),
        (mul_le_mul_of_nonpos_left hcy hu).trans hc.2⟩
  have ha := atEndpoint hac had
  have hb := atEndpoint hbc hbd
  rcases le_total 0 y with hy | hy
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hax hy),
      (mul_le_mul_of_nonneg_right hxb hy).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hxb hy),
      (mul_le_mul_of_nonpos_right hax hy).trans ha.2⟩

theorem mul_mem {I J : RatInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (mul I J).mem (x * y) := by
  unfold mem mul mulMin4 mulMax4
  push_cast
  apply mul_mem_of_corners hx.1 hx.2 hy.1 hy.2
  all_goals simp [min_le_iff, le_max_iff]

end RatInterval

/-- Extended outward-rounded interval, widening to `unknown` (`ℝ`) on overflow / `NaN`. -/
inductive ExtInterval where
  | bounded : RatInterval → ExtInterval
  | unknown : ExtInterval
  deriving DecidableEq, Repr

namespace ExtInterval

def mem : ExtInterval → ℝ → Prop
  | .bounded I, x => I.mem x
  | .unknown, _ => True

@[simp] theorem mem_bounded (I : RatInterval) (x : ℝ) :
    (ExtInterval.bounded I).mem x ↔ I.mem x := Iff.rfl

@[simp] theorem mem_unknown (x : ℝ) :
    ExtInterval.unknown.mem x ↔ True := Iff.rfl

end ExtInterval

/-- Abstract outward-rounded interval operations (no global axioms; instantiated cleanly by
both exact rational arithmetic and hardware-directed rounding widening to `.unknown`). -/
structure OutwardIntervalOps where
  ofRat : ℚ → ExtInterval
  add : ExtInterval → ExtInterval → ExtInterval
  sub : ExtInterval → ExtInterval → ExtInterval
  mul : ExtInterval → ExtInterval → ExtInterval
  ofRat_sound : ∀ q : ℚ, (ofRat q).mem (q : ℝ)
  add_sound : ∀ {I J : ExtInterval} {x y : ℝ}, I.mem x → J.mem y → (add I J).mem (x + y)
  sub_sound : ∀ {I J : ExtInterval} {x y : ℝ}, I.mem x → J.mem y → (sub I J).mem (x - y)
  mul_sound : ∀ {I J : ExtInterval} {x y : ℝ}, I.mem x → J.mem y → (mul I J).mem (x * y)

def exactOutwardOps : OutwardIntervalOps where
  ofRat q := .bounded (RatInterval.singleton q)
  add I J :=
    match I, J with
    | .bounded a, .bounded b => .bounded (RatInterval.add a b)
    | _, _ => .unknown
  sub I J :=
    match I, J with
    | .bounded a, .bounded b => .bounded (RatInterval.sub a b)
    | _, _ => .unknown
  mul I J :=
    match I, J with
    | .bounded a, .bounded b => .bounded (RatInterval.mul a b)
    | _, _ => .unknown
  ofRat_sound := RatInterval.mem_singleton
  add_sound := by
    intro I J x y hx hy
    cases I <;> cases J
    all_goals first | exact RatInterval.add_mem hx hy | trivial
  sub_sound := by
    intro I J x y hx hy
    cases I <;> cases J
    all_goals first | exact RatInterval.sub_mem hx hy | trivial
  mul_sound := by
    intro I J x y hx hy
    cases I <;> cases J
    all_goals first | exact RatInterval.mul_mem hx hy | trivial

/-! ## 2. Conservative Horner Evaluation & Kleene 3-Valued Formulas -/

/-- Conservative Horner polynomial evaluation over `ExtInterval`. -/
def evalPolyInterval (ops : OutwardIntervalOps) (ix : ExtInterval) : UniPolyQ → ExtInterval
  | [] => ops.ofRat 0
  | a :: as => ops.add (ops.ofRat a) (ops.mul ix (evalPolyInterval ops ix as))

theorem evalPolyInterval_sound (ops : OutwardIntervalOps) {ix : ExtInterval} {x : ℝ}
    (hx : ix.mem x) (p : UniPolyQ) :
    (evalPolyInterval ops ix p).mem (evalPolyR x p) := by
  induction p with
  | nil => simpa only [evalPolyInterval, evalPolyR_nil, Rat.cast_zero] using ops.ofRat_sound 0
  | cons a as ih =>
      exact ops.add_sound (ops.ofRat_sound a) (ops.mul_sound hx ih)

/-- Kleene 3-valued truth verdict for interval evaluation. -/
inductive IntervalBool3 where
  | certFalse
  | unknown
  | certTrue
  deriving DecidableEq, Repr

namespace IntervalBool3

def neg : IntervalBool3 → IntervalBool3
  | .certFalse => .certTrue
  | .unknown => .unknown
  | .certTrue => .certFalse

def and : IntervalBool3 → IntervalBool3 → IntervalBool3
  | .certFalse, _ => .certFalse
  | _, .certFalse => .certFalse
  | .certTrue, .certTrue => .certTrue
  | _, _ => .unknown

def or : IntervalBool3 → IntervalBool3 → IntervalBool3
  | .certTrue, _ => .certTrue
  | _, .certTrue => .certTrue
  | .certFalse, .certFalse => .certFalse
  | _, _ => .unknown

end IntervalBool3

/-- Conservative comparison test against `0` over an `ExtInterval`. -/
def evalAtom3 (op : CmpOp) : ExtInterval → IntervalBool3
  | .unknown => .unknown
  | .bounded I =>
      match op with
      | .eq =>
          if I.lo = 0 ∧ I.hi = 0 then .certTrue
          else if I.hi < 0 ∨ 0 < I.lo then .certFalse
          else .unknown
      | .ne =>
          if I.hi < 0 ∨ 0 < I.lo then .certTrue
          else if I.lo = 0 ∧ I.hi = 0 then .certFalse
          else .unknown
      | .lt =>
          if I.hi < 0 then .certTrue
          else if 0 ≤ I.lo then .certFalse
          else .unknown
      | .le =>
          if I.hi ≤ 0 then .certTrue
          else if 0 < I.lo then .certFalse
          else .unknown
      | .gt =>
          if 0 < I.lo then .certTrue
          else if I.hi ≤ 0 then .certFalse
          else .unknown
      | .ge =>
          if 0 ≤ I.lo then .certTrue
          else if I.hi < 0 then .certFalse
          else .unknown

private theorem boundedAtom_sound (op : CmpOp) {I : RatInterval} {y : ℝ}
    (hy : I.mem y) :
    (evalAtom3 op (.bounded I) = .certTrue → op.eval y 0) ∧
    (evalAtom3 op (.bounded I) = .certFalse → ¬ op.eval y 0) := by
  have neg (h : I.hi < 0) : y < 0 := hy.2.trans_lt (by exact_mod_cast h)
  have nonpos (h : I.hi ≤ 0) : y ≤ 0 := hy.2.trans (by exact_mod_cast h)
  have pos (h : 0 < I.lo) : 0 < y := lt_of_lt_of_le (by exact_mod_cast h) hy.1
  have nonneg (h : 0 ≤ I.lo) : 0 ≤ y := le_trans (by exact_mod_cast h) hy.1
  have zero (h : I.lo = 0 ∧ I.hi = 0) : y = 0 :=
    le_antisymm (nonpos h.2.le) (nonneg h.1.ge)
  have nonzero (h : I.hi < 0 ∨ 0 < I.lo) : y ≠ 0 :=
    h.elim (fun h => (neg h).ne) (fun h => (pos h).ne')
  cases op <;> simp only [evalAtom3, CmpOp.eval] <;> split <;> (try split) <;> simp_all

theorem evalAtom3_true_sound (op : CmpOp) {iv : ExtInterval} {y : ℝ}
    (hy : iv.mem y) (h : evalAtom3 op iv = .certTrue) :
    op.eval y 0 := by
  cases iv with
  | unknown => cases h
  | bounded I => exact (boundedAtom_sound op hy).1 h

theorem evalAtom3_false_sound (op : CmpOp) {iv : ExtInterval} {y : ℝ}
    (hy : iv.mem y) (h : evalAtom3 op iv = .certFalse) :
    ¬ op.eval y 0 := by
  cases iv with
  | unknown => cases h
  | bounded I => exact (boundedAtom_sound op hy).2 h

/-- Kleene 3-valued conservative evaluation of `BoolNRA` over an interval `ix`. -/
def evalBoolNRA3 (ops : OutwardIntervalOps) (ix : ExtInterval) : BoolNRA → IntervalBool3
  | .guard b => if b then .certTrue else .certFalse
  | .atom p op => evalAtom3 op (evalPolyInterval ops ix p)
  | .neg φ => (evalBoolNRA3 ops ix φ).neg
  | .conj φ ψ => (evalBoolNRA3 ops ix φ).and (evalBoolNRA3 ops ix ψ)
  | .disj φ ψ => (evalBoolNRA3 ops ix φ).or (evalBoolNRA3 ops ix ψ)

private theorem evalBoolNRA3_sound (ops : OutwardIntervalOps) {ix : ExtInterval} {z : ℝ}
    (φ : BoolNRA) (hz : ix.mem z) :
    (evalBoolNRA3 ops ix φ = .certTrue → φ.eval z) ∧
    (evalBoolNRA3 ops ix φ = .certFalse → ¬ φ.eval z) := by
  induction φ with
  | guard b => cases b <;> simp [evalBoolNRA3, BoolNRA.eval]
  | atom p op =>
      exact ⟨evalAtom3_true_sound op (evalPolyInterval_sound ops hz p),
        evalAtom3_false_sound op (evalPolyInterval_sound ops hz p)⟩
  | neg φ ih =>
      cases hφ : evalBoolNRA3 ops ix φ <;>
        simp [evalBoolNRA3, IntervalBool3.neg, BoolNRA.eval, hφ] at ih ⊢ <;> tauto
  | conj φ ψ ihφ ihψ =>
      cases hφ : evalBoolNRA3 ops ix φ <;> cases hψ : evalBoolNRA3 ops ix ψ <;>
        simp [evalBoolNRA3, IntervalBool3.and, BoolNRA.eval, hφ, hψ] at ihφ ihψ ⊢ <;> tauto
  | disj φ ψ ihφ ihψ =>
      cases hφ : evalBoolNRA3 ops ix φ <;> cases hψ : evalBoolNRA3 ops ix ψ <;>
        simp [evalBoolNRA3, IntervalBool3.or, BoolNRA.eval, hφ, hψ] at ihφ ihψ ⊢ <;> tauto

theorem evalBoolNRA3_true_sound (ops : OutwardIntervalOps) {ix : ExtInterval} {z : ℝ}
    (φ : BoolNRA) (hz : ix.mem z) (h : evalBoolNRA3 ops ix φ = .certTrue) :
    φ.eval z :=
  (evalBoolNRA3_sound ops φ hz).1 h

theorem evalBoolNRA3_false_sound (ops : OutwardIntervalOps) {ix : ExtInterval} {z : ℝ}
    (φ : BoolNRA) (hz : ix.mem z) (h : evalBoolNRA3 ops ix φ = .certFalse) :
    ¬ φ.eval z :=
  (evalBoolNRA3_sound ops φ hz).2 h

/-! ## 3. Cauchy Tail Closure over Unbounded `ℝ` -/

def maxRatioAux (lc : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs => max (|c| / |lc|) (maxRatioAux lc cs)

/-- Strict Cauchy root bound `B ≥ 1` matching `crv-core/src/nra_rqc.rs` (`2 + max_{i < n} |c_i / lc|`). -/
def cauchyBoundPolyQ (p : UniPolyQ) : ℚ :=
  let pt := trimPolyQ p
  match hpt : pt with
  | [] => 1
  | [_] => 1
  | _ :: _ :: _ =>
      let lc := pt.getLast (by simp [hpt])
      2 + maxRatioAux lc pt.dropLast

private theorem maxRatioAux_nonneg (lc : ℚ) (qs : List ℚ) : 0 ≤ maxRatioAux lc qs := by
  induction qs with
  | nil => exact le_rfl
  | cons a as ih => exact ih.trans (le_max_right _ _)

private theorem abs_coeff_le (lc : ℚ) (hlc : lc ≠ 0) {qs : List ℚ} {q : ℚ}
    (hq : q ∈ qs) : |q| ≤ maxRatioAux lc qs * |lc| := by
  have hr : |q| / |lc| ≤ maxRatioAux lc qs := by
    induction qs with
    | nil => simp at hq
    | cons a as ih =>
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_max_left _ _
        · exact (ih hq).trans (le_max_right _ _)
  exact (div_le_iff₀ (abs_pos.mpr hlc)).mp hr

theorem cauchyBoundPolyQ_ge_one (p : UniPolyQ) : 1 ≤ cauchyBoundPolyQ p := by
  dsimp only [cauchyBoundPolyQ]
  split
  · exact le_rfl
  · exact le_rfl
  · linarith [maxRatioAux_nonneg ((trimPolyQ p).getLast (by simp_all)) (trimPolyQ p).dropLast]

/-- Global strict Cauchy bound covering every polynomial appearing in `φ`. -/
def cauchyBoundQ (φ : BoolNRA) : ℚ :=
  (φ.polysOf.map cauchyBoundPolyQ).foldl max 1

private theorem le_foldl_max (qs : List ℚ) (b : ℚ) : b ≤ qs.foldl max b := by
  induction qs generalizing b with
  | nil => exact le_rfl
  | cons q qs ih => exact (le_max_left b q).trans (ih (max b q))

theorem cauchyBoundQ_ge_one (φ : BoolNRA) : 1 ≤ cauchyBoundQ φ :=
  le_foldl_max _ _

theorem cauchyBoundPolyQ_le_cauchyBoundQ {φ : BoolNRA} {p : UniPolyQ}
    (hp : p ∈ φ.polysOf) :
    cauchyBoundPolyQ p ≤ cauchyBoundQ φ := by
  have hm := List.mem_map_of_mem (f := cauchyBoundPolyQ) hp
  unfold cauchyBoundQ
  generalize (1 : ℚ) = b
  revert hm
  induction (φ.polysOf.map cauchyBoundPolyQ) generalizing b with
  | nil => simp
  | cons q qs ih =>
      intro hm
      rcases List.mem_cons.mp hm with heq | hm
      · rw [heq]
        exact (le_max_right b q).trans (le_foldl_max qs (max b q))
      · exact ih (max b q) hm

/-- Exact sign of `p(x)` for all `x ≥ cauchyBoundPolyQ p`. -/
def tailPosSignQ (p : UniPolyQ) : Sign3 :=
  let pt := trimPolyQ p
  if h : pt = [] then .zero else Sign3.ofRat (pt.getLast h)

/-- Exact sign of `p(x)` for all `x ≤ -cauchyBoundPolyQ p` (by leading sign & degree parity). -/
def tailNegSignQ (p : UniPolyQ) : Sign3 :=
  let pt := trimPolyQ p
  if h : pt = [] then .zero
  else
    let lcSign := Sign3.ofRat (pt.getLast h)
    if (pt.length - 1) % 2 = 0 then lcSign else Sign3.mul .neg lcSign

-- Multiplying by the radial gap turns the geometric sum into a difference of powers.
private theorem horner_abs_bound (x : ℝ) (qs : List ℚ) {C : ℝ}
    (hx : 1 ≤ |x|) (hcoeff : ∀ q ∈ qs, |(q : ℝ)| ≤ C) :
    |evalPolyR x qs| * (|x| - 1) ≤ (|x| ^ qs.length - 1) * C := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
      have hq := hcoeff q (List.mem_cons_self)
      have htail := ih (fun a ha => hcoeff a (List.mem_cons_of_mem q ha))
      have hx' : 0 ≤ |x| - 1 := sub_nonneg.mpr hx
      simp only [evalPolyR_cons, List.length_cons]
      calc
        |(q : ℝ) + x * evalPolyR x qs| * (|x| - 1)
            ≤ (|(q : ℝ)| + |x| * |evalPolyR x qs|) * (|x| - 1) := by
                apply mul_le_mul_of_nonneg_right _ hx'
                simpa only [abs_mul] using abs_add_le (q : ℝ) (x * evalPolyR x qs)
        _ = |(q : ℝ)| * (|x| - 1) + |x| * (|evalPolyR x qs| * (|x| - 1)) := by ring
        _ ≤ C * (|x| - 1) + |x| * ((|x| ^ qs.length - 1) * C) :=
            add_le_add (mul_le_mul_of_nonneg_right hq hx')
              (mul_le_mul_of_nonneg_left htail (abs_nonneg x))
        _ = (|x| ^ (qs.length + 1) - 1) * C := by rw [pow_succ]; ring

private theorem horner_abs_lt_lead (x : ℝ) (qs : List ℚ) {lc : ℚ}
    (hlc : lc ≠ 0) (hx : ((2 + maxRatioAux lc qs : ℚ) : ℝ) ≤ |x|) :
    |evalPolyR x qs| < |(lc : ℝ) * x ^ qs.length| := by
  let M : ℝ := (maxRatioAux lc qs : ℝ)
  let C : ℝ := M * |(lc : ℝ)|
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact_mod_cast maxRatioAux_nonneg lc qs
  have hC : 0 ≤ C := mul_nonneg hM (abs_nonneg _)
  have hR : 2 + M ≤ |x| := by simpa [M] using hx
  have hR' : 0 < |x| - 1 := by linarith
  have hlc' : 0 < |(lc : ℝ)| := abs_pos.mpr (by exact_mod_cast hlc)
  have hsmall : C < (|x| - 1) * |(lc : ℝ)| :=
    mul_lt_mul_of_pos_right (by linarith) hlc'
  have hcoeff : ∀ q ∈ qs, |(q : ℝ)| ≤ C := by
    intro q hq
    dsimp [C, M]
    exact_mod_cast abs_coeff_le lc hlc hq
  rw [abs_mul, abs_pow]
  apply lt_of_mul_lt_mul_right _ hR'.le
  calc
    |evalPolyR x qs| * (|x| - 1) ≤ (|x| ^ qs.length - 1) * C :=
      horner_abs_bound x qs (by linarith) hcoeff
    _ ≤ |x| ^ qs.length * C := mul_le_mul_of_nonneg_right (by linarith) hC
    _ < |x| ^ qs.length * ((|x| - 1) * |(lc : ℝ)|) :=
      mul_lt_mul_of_pos_left hsmall (pow_pos (by linarith) _)
    _ = (|(lc : ℝ)| * |x| ^ qs.length) * (|x| - 1) := by ring

private theorem sign_add_of_abs_lt {a b : ℝ} (h : |a| < |b|) :
    Sign3.ofReal (a + b) = Sign3.ofReal b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [abs_of_neg hb] at h
    rw [(Sign3.ofReal_eq_neg_iff b).2 hb, Sign3.ofReal_eq_neg_iff]
    linarith [(abs_lt.mp h).2]
  · exact (not_lt_of_ge (abs_nonneg a) (by simpa only [abs_zero] using h)).elim
  · rw [abs_of_pos hb] at h
    rw [(Sign3.ofReal_eq_pos_iff b).2 hb, Sign3.ofReal_eq_pos_iff]
    linarith [(abs_lt.mp h).1]

private theorem cauchyBoundPolyQ_eq_of_dropLast_ne_nil (p : UniPolyQ)
    (h : trimPolyQ p ≠ []) (hs : (trimPolyQ p).dropLast ≠ []) :
    cauchyBoundPolyQ p = 2 + maxRatioAux ((trimPolyQ p).getLast h) (trimPolyQ p).dropLast := by
  dsimp only [cauchyBoundPolyQ]
  split
  · contradiction
  · simp_all
  · rfl

private theorem tail_leading_sign (p : UniPolyQ) {x : ℝ}
    (hx : (cauchyBoundPolyQ p : ℝ) ≤ |x|) (h : trimPolyQ p ≠ []) :
    Sign3.ofReal (evalPolyR x p) =
      Sign3.ofReal (((trimPolyQ p).getLast h : ℝ) * x ^ ((trimPolyQ p).length - 1)) := by
  rw [← evalPolyR_trimPolyQ x p, evalPolyR_eq_dropLast_add x h]
  by_cases hs : (trimPolyQ p).dropLast = []
  · simp [hs]
  · have hb := cauchyBoundPolyQ_eq_of_dropLast_ne_nil p h hs
    rw [hb] at hx
    apply sign_add_of_abs_lt
    simpa only [List.length_dropLast] using
      horner_abs_lt_lead x (trimPolyQ p).dropLast (trimPolyQ_ne_nil_getLast h) hx

private theorem sign_pow_pos (n : Nat) : Sign3.pow .pos n = .pos := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Sign3.pow, ih]

private theorem sign_pow_neg (n : Nat) :
    Sign3.pow .neg n = if n % 2 = 0 then .pos else .neg := by
  induction n with
  | zero => rfl
  | succ n ih =>
      by_cases h : n % 2 = 0
      · have hs : (n + 1) % 2 ≠ 0 := by omega
        simp [Sign3.pow, ih, h, hs, Sign3.mul]
      · have hs : (n + 1) % 2 = 0 := by omega
        simp [Sign3.pow, ih, h, hs, Sign3.mul]

theorem tailPosSignQ_sound (p : UniPolyQ) {x : ℝ}
    (hx : (cauchyBoundPolyQ p : ℝ) ≤ x) :
    Sign3.ofReal (evalPolyR x p) = tailPosSignQ p := by
  have hb : (1 : ℝ) ≤ (cauchyBoundPolyQ p : ℝ) := by
    exact_mod_cast cauchyBoundPolyQ_ge_one p
  have hx' : 0 < x := by linarith
  by_cases h : trimPolyQ p = []
  · simp [tailPosSignQ, h, ← evalPolyR_trimPolyQ x p]
  · rw [tail_leading_sign p (hx.trans (le_abs_self x)) h]
    simp [tailPosSignQ, h, Sign3.ofReal_mul, Sign3.ofReal_pow,
      (Sign3.ofReal_eq_pos_iff x).2 hx', sign_pow_pos]

theorem tailNegSignQ_sound (p : UniPolyQ) {x : ℝ}
    (hx : x ≤ -(cauchyBoundPolyQ p : ℝ)) :
    Sign3.ofReal (evalPolyR x p) = tailNegSignQ p := by
  have hb : (1 : ℝ) ≤ (cauchyBoundPolyQ p : ℝ) := by
    exact_mod_cast cauchyBoundPolyQ_ge_one p
  have hx' : x < 0 := by linarith
  by_cases h : trimPolyQ p = []
  · simp [tailNegSignQ, h, ← evalPolyR_trimPolyQ x p]
  · have habs : (cauchyBoundPolyQ p : ℝ) ≤ |x| := by rw [abs_of_neg hx']; linarith
    rw [tail_leading_sign p habs h]
    by_cases he : ((trimPolyQ p).length - 1) % 2 = 0
    · simp [tailNegSignQ, h, he, Sign3.ofReal_mul, Sign3.ofReal_pow,
        (Sign3.ofReal_eq_neg_iff x).2 hx', sign_pow_neg]
    · simp [tailNegSignQ, h, he, Sign3.ofReal_mul, Sign3.ofReal_pow,
        (Sign3.ofReal_eq_neg_iff x).2 hx', sign_pow_neg,
        Sign3.mul_comm (Sign3.ofRat ((trimPolyQ p).getLast h)) .neg]

/-- Exact Boolean evaluation of `φ` on the `+∞` tail `[cauchyBoundQ φ, +∞)`. -/
def evalTailSignPos : BoolNRA → Bool
  | .guard b => b
  | .atom p op => op.holdsSign (tailPosSignQ p)
  | .neg φ => !(evalTailSignPos φ)
  | .conj φ ψ => evalTailSignPos φ && evalTailSignPos ψ
  | .disj φ ψ => evalTailSignPos φ || evalTailSignPos ψ

/-- Exact Boolean evaluation of `φ` on the `-∞` tail `(-∞, -cauchyBoundQ φ]`. -/
def evalTailSignNeg : BoolNRA → Bool
  | .guard b => b
  | .atom p op => op.holdsSign (tailNegSignQ p)
  | .neg φ => !(evalTailSignNeg φ)
  | .conj φ ψ => evalTailSignNeg φ && evalTailSignNeg ψ
  | .disj φ ψ => evalTailSignNeg φ || evalTailSignNeg ψ

private theorem evalTailSignPos_sound_of_bounds (φ : BoolNRA) {z : ℝ}
    (hz : ∀ p ∈ φ.polysOf, (cauchyBoundPolyQ p : ℝ) ≤ z) :
    evalTailSignPos φ = true ↔ φ.eval z := by
  induction φ with
  | guard b => rfl
  | atom p op =>
      simpa only [evalTailSignPos, BoolNRA.eval, tailPosSignQ_sound p (hz p (by simp [BoolNRA.polysOf]))]
        using holdsSign_iff op (evalPolyR z p)
  | neg φ ih =>
      have hφ := ih hz
      simp [evalTailSignPos, BoolNRA.eval, ← hφ]
  | conj φ ψ ihφ ihψ =>
      have hφ := ihφ (fun p hp => hz p (List.mem_append_left _ hp))
      have hψ := ihψ (fun p hp => hz p (List.mem_append_right _ hp))
      simp [evalTailSignPos, BoolNRA.eval, hφ, hψ]
  | disj φ ψ ihφ ihψ =>
      have hφ := ihφ (fun p hp => hz p (List.mem_append_left _ hp))
      have hψ := ihψ (fun p hp => hz p (List.mem_append_right _ hp))
      simp [evalTailSignPos, BoolNRA.eval, hφ, hψ]

theorem tail_sign_pos_sound (φ : BoolNRA) {z : ℝ}
    (hz : (cauchyBoundQ φ : ℝ) ≤ z) :
    evalTailSignPos φ = true ↔ φ.eval z := by
  apply evalTailSignPos_sound_of_bounds
  intro p hp
  have hcast : (cauchyBoundPolyQ p : ℝ) ≤ (cauchyBoundQ φ : ℝ) := by
    exact_mod_cast cauchyBoundPolyQ_le_cauchyBoundQ hp
  exact hcast.trans hz

private theorem evalTailSignNeg_sound_of_bounds (φ : BoolNRA) {z : ℝ}
    (hz : ∀ p ∈ φ.polysOf, z ≤ -(cauchyBoundPolyQ p : ℝ)) :
    evalTailSignNeg φ = true ↔ φ.eval z := by
  induction φ with
  | guard b => rfl
  | atom p op =>
      simpa only [evalTailSignNeg, BoolNRA.eval, tailNegSignQ_sound p (hz p (by simp [BoolNRA.polysOf]))]
        using holdsSign_iff op (evalPolyR z p)
  | neg φ ih =>
      have hφ := ih hz
      simp [evalTailSignNeg, BoolNRA.eval, ← hφ]
  | conj φ ψ ihφ ihψ =>
      have hφ := ihφ (fun p hp => hz p (List.mem_append_left _ hp))
      have hψ := ihψ (fun p hp => hz p (List.mem_append_right _ hp))
      simp [evalTailSignNeg, BoolNRA.eval, hφ, hψ]
  | disj φ ψ ihφ ihψ =>
      have hφ := ihφ (fun p hp => hz p (List.mem_append_left _ hp))
      have hψ := ihψ (fun p hp => hz p (List.mem_append_right _ hp))
      simp [evalTailSignNeg, BoolNRA.eval, hφ, hψ]

theorem tail_sign_neg_sound (φ : BoolNRA) {z : ℝ}
    (hz : z ≤ -(cauchyBoundQ φ : ℝ)) :
    evalTailSignNeg φ = true ↔ φ.eval z := by
  apply evalTailSignNeg_sound_of_bounds
  intro p hp
  have hcast : (cauchyBoundPolyQ p : ℝ) ≤ (cauchyBoundQ φ : ℝ) := by
    exact_mod_cast cauchyBoundPolyQ_le_cauchyBoundQ hp
  exact hz.trans (neg_le_neg hcast)

/-- Semantic coverage of the closed real box `[lo, hi]` by `grid`. -/
def CoversBox (grid : List RatInterval) (lo hi : ℚ) : Prop :=
  ∀ z : ℝ, (lo : ℝ) ≤ z → z ≤ (hi : ℝ) → ∃ I ∈ grid, I.mem z

def coversSweep (lo : ℚ) : Option ℚ → List RatInterval → Option ℚ
  | st, [] => st
  | none, I :: rest =>
      if I.lo ≤ lo ∧ lo ≤ I.hi then coversSweep lo (some I.hi) rest
      else coversSweep lo none rest
  | some cur, I :: rest =>
      if I.lo ≤ cur then coversSweep lo (some (max cur I.hi)) rest
      else coversSweep lo (some cur) rest

/-- Computable sweep checking `grid` covers `[lo, hi]` without gaps. -/
def coversBoxB (grid : List RatInterval) (lo hi : ℚ) : Bool :=
  decide (lo ≤ hi) &&
    match coversSweep lo none grid with
    | none => false
    | some cur => decide (hi ≤ cur)

-- A point reached by the sweep is either already covered by the incoming frontier
-- or lies in an interval processed by this call.
private theorem coversSweep_sound {lo : ℚ} {z : ℝ} (hzlo : (lo : ℝ) ≤ z)
    {grid : List RatInterval} {st : Option ℚ} {fin : ℚ}
    (h : coversSweep lo st grid = some fin) (hzfin : z ≤ (fin : ℝ)) :
    (∃ cur : ℚ, st = some cur ∧ z ≤ (cur : ℝ)) ∨ ∃ I ∈ grid, I.mem z := by
  induction grid generalizing st fin with
  | nil => exact Or.inl ⟨fin, h, hzfin⟩
  | cons I rest ih =>
      cases st with
      | none =>
          simp only [coversSweep] at h
          split at h
          · rename_i hstart
            rcases ih h hzfin with ⟨cur, hcur, hzcur⟩ | ⟨J, hJ, hzJ⟩
            · cases hcur
              exact Or.inr ⟨I, List.mem_cons_self,
                ⟨(show (I.lo : ℝ) ≤ (lo : ℝ) by exact_mod_cast hstart.1).trans hzlo, hzcur⟩⟩
            · exact Or.inr ⟨J, List.mem_cons_of_mem _ hJ, hzJ⟩
          · rcases ih h hzfin with ⟨_, hcur, _⟩ | ⟨J, hJ, hzJ⟩
            · cases hcur
            · exact Or.inr ⟨J, List.mem_cons_of_mem _ hJ, hzJ⟩
      | some cur =>
          simp only [coversSweep] at h
          split at h
          · rename_i htouch
            rcases ih h hzfin with ⟨endpt, hend, hzend⟩ | ⟨J, hJ, hzJ⟩
            · cases hend
              push_cast at hzend
              rcases le_max_iff.mp hzend with hzcur | hzhi
              · exact Or.inl ⟨cur, rfl, hzcur⟩
              · by_cases hzcur : z ≤ (cur : ℝ)
                · exact Or.inl ⟨cur, rfl, hzcur⟩
                · exact Or.inr ⟨I, List.mem_cons_self,
                    ⟨(show (I.lo : ℝ) ≤ (cur : ℝ) by exact_mod_cast htouch).trans
                      (le_of_not_ge hzcur), hzhi⟩⟩
            · exact Or.inr ⟨J, List.mem_cons_of_mem _ hJ, hzJ⟩
          · rcases ih h hzfin with hcur | ⟨J, hJ, hzJ⟩
            · exact Or.inl hcur
            · exact Or.inr ⟨J, List.mem_cons_of_mem _ hJ, hzJ⟩

theorem coversBoxB_sound {grid : List RatInterval} {lo hi : ℚ}
    (h : coversBoxB grid lo hi = true) :
    CoversBox grid lo hi := by
  intro z hzlo hzhi
  simp only [coversBoxB, Bool.and_eq_true] at h
  have hs := h.2
  cases hcur : coversSweep lo none grid with
  | none => simp [hcur] at hs
  | some cur =>
      have hic : hi ≤ cur := by simpa [hcur] using hs
      have hzcur := hzhi.trans (show (hi : ℝ) ≤ (cur : ℝ) by exact_mod_cast hic)
      rcases coversSweep_sound hzlo hcur hzcur with ⟨_, hc, _⟩ | hmem
      · cases hc
      · exact hmem

private theorem uniformGrid_start (lo step : ℚ) (k : Nat) :
    (if k = 0 then lo else lo + (k : ℚ) * step) = lo + (k : ℚ) * step := by
  by_cases hk : k = 0 <;> simp [hk]

private theorem uniformGrid_last (lo hi : ℚ) (m : Nat) (hm : m ≠ 0) :
    lo + (m : ℚ) * ((hi - lo) / (m : ℚ)) = hi := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  field_simp
  ring

private theorem uniformGrid_end (lo hi : ℚ) (m : Nat) (hm : m ≠ 0) (j : Nat) :
    (if j = m then hi else lo + (j : ℚ) * ((hi - lo) / (m : ℚ))) =
      lo + (j : ℚ) * ((hi - lo) / (m : ℚ)) := by
  by_cases hj : j = m
  · simp [hj, uniformGrid_last lo hi m hm]
  · simp [hj]

/-- Deterministic equal-width box partition of `[lo, hi]` into `max 1 n` subintervals. -/
def uniformGrid (n : Nat) (lo hi : ℚ) (h : lo ≤ hi) : List RatInterval :=
  let m := max 1 n
  let step := (hi - lo) / (m : ℚ)
  (List.range m).map fun (k : Nat) =>
    let a : ℚ := if k = 0 then lo else lo + (k : ℚ) * step
    let b : ℚ := if k + 1 = m then hi else lo + ((k + 1 : Nat) : ℚ) * step
    ⟨a, b, by
      have hm : m ≠ 0 := by dsimp [m]; omega
      have hstep : 0 ≤ step := div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg m)
      dsimp only [a, b, step]
      rw [uniformGrid_start, uniformGrid_end lo hi m hm]
      have hk : (k : ℚ) ≤ ((k + 1 : Nat) : ℚ) := by exact_mod_cast Nat.le_succ k
      exact add_le_add_right (mul_le_mul_of_nonneg_right hk hstep) lo⟩

private theorem adjacent_points_cover (f : Nat → ℝ) {z : ℝ} (hz : f 0 ≤ z)
    (n : Nat) (hn : z ≤ f (n + 1)) :
    ∃ k < n + 1, f k ≤ z ∧ z ≤ f (k + 1) := by
  induction n with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hz, hn⟩
  | succ n ih =>
      by_cases hmid : z ≤ f (n + 1)
      · obtain ⟨k, hk, ha, hb⟩ := ih hmid
        exact ⟨k, Nat.lt_succ_of_lt hk, ha, hb⟩
      · exact ⟨n + 1, Nat.lt_succ_self _, le_of_not_ge hmid, hn⟩

theorem uniformGrid_coversBox (n : Nat) (lo hi : ℚ) (h : lo ≤ hi) :
    CoversBox (uniformGrid n lo hi h) lo hi := by
  intro z hzlo hzhi
  let m := max 1 n
  have hm : m ≠ 0 := by dsimp [m]; omega
  let f (k : Nat) : ℝ := ((lo + (k : ℚ) * ((hi - lo) / (m : ℚ)) : ℚ) : ℝ)
  have hfirst : f 0 ≤ z := by simpa [f] using hzlo
  have hlast : z ≤ f m := by simpa only [f, uniformGrid_last lo hi m hm] using hzhi
  have hseg : ∃ k < m, f k ≤ z ∧ z ≤ f (k + 1) := by
    have hj : m = (m - 1) + 1 := by omega
    rw [hj] at hlast ⊢
    exact adjacent_points_cover f hfirst (m - 1) hlast
  obtain ⟨k, hk, hka, hkb⟩ := hseg
  unfold uniformGrid
  refine ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
  simp only [RatInterval.mem, uniformGrid_start]
  rw [uniformGrid_end lo hi (max 1 n) hm (k + 1)]
  exact ⟨hka, hkb⟩

/-- Result of certified unbounded 1D interval filtering. -/
inductive FilterVerdict where
  | definiteTrue
  | definiteFalse
  | unknown
  deriving DecidableEq, Repr

/-- Certified unbounded 1D NRA filter checking Cauchy tails + grid witnesses/coverage. -/
def filterBoolNRA (ops : OutwardIntervalOps) (grid : List RatInterval) (φ : BoolNRA) :
    FilterVerdict :=
  let b := cauchyBoundQ φ
  if evalTailSignPos φ || evalTailSignNeg φ then
    .definiteTrue
  else if grid.any (fun I => evalBoolNRA3 ops (.bounded I) φ == .certTrue) then
    .definiteTrue
  else if coversBoxB grid (-b) b &&
      grid.all (fun I => evalBoolNRA3 ops (.bounded I) φ == .certFalse) then
    .definiteFalse
  else
    .unknown

theorem filter_definiteTrue_sound (ops : OutwardIntervalOps) (grid : List RatInterval)
    (φ : BoolNRA) (h : filterBoolNRA ops grid φ = .definiteTrue) :
    ∃ z : ℝ, φ.eval z := by
  simp only [filterBoolNRA] at h
  split at h
  · rename_i htail
    simp only [Bool.or_eq_true] at htail
    rcases htail with hpos | hneg
    · exact ⟨_, (tail_sign_pos_sound φ le_rfl).mp hpos⟩
    · exact ⟨_, (tail_sign_neg_sound φ le_rfl).mp hneg⟩
  · split at h
    · rename_i hany
      obtain ⟨I, _, hI⟩ := List.any_eq_true.mp hany
      exact ⟨_, evalBoolNRA3_true_sound ops φ (ExtInterval.mem_bounded I _ |>.mpr I.mem_lo)
        (beq_iff_eq.mp hI)⟩
    · split at h <;> cases h

theorem filter_of_coversBox_false_sound (ops : OutwardIntervalOps) (grid : List RatInterval)
    (φ : BoolNRA)
    (hpos : evalTailSignPos φ = false)
    (hneg : evalTailSignNeg φ = false)
    (hcov : CoversBox grid (-(cauchyBoundQ φ)) (cauchyBoundQ φ))
    (hall : ∀ I ∈ grid, evalBoolNRA3 ops (.bounded I) φ = .certFalse) :
    ¬ ∃ z : ℝ, φ.eval z := by
  rintro ⟨z, hz⟩
  by_cases hright : (cauchyBoundQ φ : ℝ) ≤ z
  · have := (tail_sign_pos_sound φ hright).mpr hz
    simp [hpos] at this
  by_cases hleft : z ≤ -(cauchyBoundQ φ : ℝ)
  · have := (tail_sign_neg_sound φ hleft).mpr hz
    simp [hneg] at this
  have hlo : ((-(cauchyBoundQ φ) : ℚ) : ℝ) ≤ z := by
    rw [Rat.cast_neg]
    exact le_of_not_ge hleft
  obtain ⟨I, hI, hzI⟩ := hcov z hlo (le_of_not_ge hright)
  exact evalBoolNRA3_false_sound ops φ (ExtInterval.mem_bounded I z |>.mpr hzI) (hall I hI) hz

theorem filter_definiteFalse_sound (ops : OutwardIntervalOps) (grid : List RatInterval)
    (φ : BoolNRA) (h : filterBoolNRA ops grid φ = .definiteFalse) :
    ¬ ∃ z : ℝ, φ.eval z := by
  simp only [filterBoolNRA] at h
  split at h
  · cases h
  · rename_i htail
    split at h
    · cases h
    · split at h
      · rename_i hgrid
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hgrid
        obtain ⟨hcov, hall⟩ := hgrid
        have ⟨hpos, hneg⟩ : evalTailSignPos φ = false ∧ evalTailSignNeg φ = false := by
          simpa using htail
        exact filter_of_coversBox_false_sound ops grid φ hpos hneg (coversBoxB_sound hcov)
          hall
      · cases h

/-! ## 4. End-to-End Filter-then-Fallback (Single Formula and Batch) -/

/-- Fast certified interval filter with exact Cohen–Hörmander (`nraDecide1`) fallback on `unknown`. -/
def filterThenDecide (ops : OutwardIntervalOps) (grid : List RatInterval) (φ : BoolNRA) : Bool :=
  match filterBoolNRA ops grid φ with
  | .definiteTrue => true
  | .definiteFalse => false
  | .unknown => nraDecide1 φ

theorem filterThenDecide_sound (ops : OutwardIntervalOps) (grid : List RatInterval) (φ : BoolNRA) :
    filterThenDecide ops grid φ = true ↔ ∃ z : ℝ, φ.eval z := by
  cases h : filterBoolNRA ops grid φ with
  | definiteTrue => simp [filterThenDecide, h, filter_definiteTrue_sound ops grid φ h]
  | definiteFalse => simp [filterThenDecide, h, filter_definiteFalse_sound ops grid φ h]
  | unknown => simpa only [filterThenDecide, h] using nraDecide1_sound φ

theorem filterThenDecide_eq_nraDecide1 (ops : OutwardIntervalOps) (grid : List RatInterval)
    (φ : BoolNRA) :
    filterThenDecide ops grid φ = nraDecide1 φ := by
  have h := (filterThenDecide_sound ops grid φ).trans (nraDecide1_sound φ).symm
  cases ha : filterThenDecide ops grid φ <;> cases hb : nraDecide1 φ <;> simp_all

/-- Batch filter-then-fallback over a fixed grid. -/
def filterBatchThenFallback (ops : OutwardIntervalOps) (grid : List RatInterval)
    (batch : List BoolNRA) : List Bool :=
  batch.map (filterThenDecide ops grid)

/-- Batch filter-then-fallback using a per-formula box grid builder `mkGrid`. -/
def filterBatchWithGridThenFallback (ops : OutwardIntervalOps) (mkGrid : BoolNRA → List RatInterval)
    (batch : List BoolNRA) : List Bool :=
  batch.map (fun φ => filterThenDecide ops (mkGrid φ) φ)

theorem filterBatchThenFallback_sound (ops : OutwardIntervalOps) (grid : List RatInterval)
    (batch : List BoolNRA) :
    (filterBatchThenFallback ops grid batch).length = batch.length ∧
    (∀ i (hi : i < batch.length),
      (filterBatchThenFallback ops grid batch)[i]'(by simp [filterBatchThenFallback, hi]) = true ↔
        ∃ z : ℝ, batch[i].eval z) := by
  simp only [filterBatchThenFallback, List.length_map, List.getElem_map, true_and]
  intro i hi
  exact filterThenDecide_sound ops grid batch[i]

theorem filterBatchThenFallback_eq_map_nraDecide1 (ops : OutwardIntervalOps)
    (grid : List RatInterval) (batch : List BoolNRA) :
    filterBatchThenFallback ops grid batch = batch.map nraDecide1 := by
  simp [filterBatchThenFallback, filterThenDecide_eq_nraDecide1]

theorem filterBatchWithGridThenFallback_sound (ops : OutwardIntervalOps)
    (mkGrid : BoolNRA → List RatInterval) (batch : List BoolNRA) :
    (filterBatchWithGridThenFallback ops mkGrid batch).length = batch.length ∧
    (∀ i (hi : i < batch.length),
      (filterBatchWithGridThenFallback ops mkGrid batch)[i]'(by
        simp [filterBatchWithGridThenFallback, hi]) = true ↔
        ∃ z : ℝ, batch[i].eval z) := by
  simp only [filterBatchWithGridThenFallback, List.length_map, List.getElem_map, true_and]
  intro i hi
  exact filterThenDecide_sound ops (mkGrid batch[i]) batch[i]

end CRV
