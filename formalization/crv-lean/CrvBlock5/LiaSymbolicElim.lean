module

public import CrvBlock5.LiaCutSampling

@[expose] public section

namespace CRV

/-! # Symbolic Presburger Quantifier Elimination (`philly.pdf` §1.6.6)

Eliminates existential integer quantifiers `∃ z ∈ ℤ` over arbitrary quantifier-free
Boolean combinations of linear comparisons and modulo congruences symbolically in `V`,
using coefficient-LCM unit scaling + single-cut `±M` neighborhood substitution (zero
pairwise midpoints).
-/

inductive ConstIntAffineExpr (V : Type) where
  | const : Int → ConstIntAffineExpr V
  | var : V → ConstIntAffineExpr V
  | add : ConstIntAffineExpr V → ConstIntAffineExpr V → ConstIntAffineExpr V
  | sub : ConstIntAffineExpr V → ConstIntAffineExpr V → ConstIntAffineExpr V
  | smul : Int → ConstIntAffineExpr V → ConstIntAffineExpr V
  deriving Repr, DecidableEq

namespace ConstIntAffineExpr

def eval (ν : V → Int) : ConstIntAffineExpr V → Int
  | .const z => z
  | .var v => ν v
  | .add a b => eval ν a + eval ν b
  | .sub a b => eval ν a - eval ν b
  | .smul c a => c * eval ν a

def map (f : V → W) : ConstIntAffineExpr V → ConstIntAffineExpr W
  | .const z => .const z
  | .var v => .var (f v)
  | .add a b => .add (map f a) (map f b)
  | .sub a b => .sub (map f a) (map f b)
  | .smul c a => .smul c (map f a)

def subst (z : ConstIntAffineExpr V) : ConstIntAffineExpr (Option V) → ConstIntAffineExpr V
  | .const c => .const c
  | .var none => z
  | .var (some v) => .var v
  | .add a b => .add (subst z a) (subst z b)
  | .sub a b => .sub (subst z a) (subst z b)
  | .smul c a => .smul c (subst z a)

theorem eval_map (f : V → W) (ν : W → Int) (a : ConstIntAffineExpr V) :
    eval ν (map f a) = eval (fun v => ν (f v)) a := by
  induction a <;> simp [map, eval, *]

theorem eval_subst (z : ConstIntAffineExpr V) (ν : V → Int)
    (a : ConstIntAffineExpr (Option V)) :
    eval ν (subst z a) = eval (intExtend ν (eval ν z)) a := by
  induction a with
  | const c => rfl
  | var v => cases v <;> simp [subst, eval, intExtend]
  | add a b ia ib => simp [subst, eval, ia, ib]
  | sub a b ia ib => simp [subst, eval, ia, ib]
  | smul c a ia => simp [subst, eval, ia]

def split : ConstIntAffineExpr (Option V) → Int × ConstIntAffineExpr V
  | .const c => (0, .const c)
  | .var none => (1, .const 0)
  | .var (some v) => (0, .var v)
  | .add a b =>
      let sa := split a; let sb := split b
      (sa.1 + sb.1, .add sa.2 sb.2)
  | .sub a b =>
      let sa := split a; let sb := split b
      (sa.1 - sb.1, .sub sa.2 sb.2)
  | .smul c a =>
      let sa := split a
      (c * sa.1, .smul c sa.2)

theorem split_reconstruct (a : ConstIntAffineExpr (Option V)) (z : Int) (ν : V → Int) :
    eval (intExtend ν z) a = (split a).1 * z + eval ν (split a).2 := by
  induction a with
  | const c => simp [split, eval]
  | var v => cases v <;> simp [split, eval, intExtend]
  | add a b ia ib =>
      simp only [split, eval, ia, ib]
      ring
  | sub a b ia ib =>
      simp only [split, eval, ia, ib]
      ring
  | smul c a ia =>
      simp only [split, eval, ia]
      ring

end ConstIntAffineExpr

inductive ConstIntAtom (V : Type) where
  | cmp : CmpOp → ConstIntAffineExpr V → ConstIntAffineExpr V → ConstIntAtom V
  | congr : ConstIntAffineExpr V → (modulus : Nat) → (0 < modulus) → Int → ConstIntAtom V

namespace ConstIntAtom

def eval (ν : V → Int) : ConstIntAtom V → Prop
  | .cmp op a b => op.eval (ConstIntAffineExpr.eval ν a) (ConstIntAffineExpr.eval ν b)
  | .congr e m _ r => (ConstIntAffineExpr.eval ν e) % (m : Int) = r % (m : Int)

def evalBool (ν : V → Int) : ConstIntAtom V → Bool
  | .cmp op a b => decide (op.eval (ConstIntAffineExpr.eval ν a) (ConstIntAffineExpr.eval ν b))
  | .congr e m _ r => decide ((ConstIntAffineExpr.eval ν e) % (m : Int) = r % (m : Int))

theorem evalBool_iff (ν : V → Int) (a : ConstIntAtom V) :
    a.evalBool ν = true ↔ a.eval ν := by
  cases a <;> simp [evalBool, eval]

def subst (z : ConstIntAffineExpr V) : ConstIntAtom (Option V) → ConstIntAtom V
  | .cmp op a b => .cmp op (ConstIntAffineExpr.subst z a) (ConstIntAffineExpr.subst z b)
  | .congr e m hm r => .congr (ConstIntAffineExpr.subst z e) m hm r

theorem eval_subst (z : ConstIntAffineExpr V) (ν : V → Int) (a : ConstIntAtom (Option V)) :
    eval ν (subst z a) ↔ eval (intExtend ν (ConstIntAffineExpr.eval ν z)) a := by
  cases a <;> simp [subst, eval, ConstIntAffineExpr.eval_subst]

end ConstIntAtom

inductive QFIntFormula (V : Type) : Type where
  | atom : ConstIntAtom V → QFIntFormula V
  | neg : QFIntFormula V → QFIntFormula V
  | conj : QFIntFormula V → QFIntFormula V → QFIntFormula V
  | disj : QFIntFormula V → QFIntFormula V → QFIntFormula V

namespace QFIntFormula

def sat (ν : V → Int) : QFIntFormula V → Prop
  | .atom a => a.eval ν
  | .neg p => ¬ sat ν p
  | .conj p q => sat ν p ∧ sat ν q
  | .disj p q => sat ν p ∨ sat ν q

def evalBool (ν : V → Int) : QFIntFormula V → Bool
  | .atom a => a.evalBool ν
  | .neg p => !evalBool ν p
  | .conj p q => evalBool ν p && evalBool ν q
  | .disj p q => evalBool ν p || evalBool ν q

theorem evalBool_iff (ν : V → Int) (p : QFIntFormula V) :
    p.evalBool ν = true ↔ p.sat ν := by
  induction p with
  | atom a => exact a.evalBool_iff ν
  | neg p ih => cases h : evalBool ν p <;> simp [evalBool, sat, ← ih, h]
  | conj p q ihp ihq => simp [evalBool, sat, ihp, ihq]
  | disj p q ihp ihq => simp [evalBool, sat, ihp, ihq]

def subst (z : ConstIntAffineExpr V) : QFIntFormula (Option V) → QFIntFormula V
  | .atom a => .atom (ConstIntAtom.subst z a)
  | .neg p => .neg (subst z p)
  | .conj p q => .conj (subst z p) (subst z q)
  | .disj p q => .disj (subst z p) (subst z q)

theorem sat_subst (z : ConstIntAffineExpr V) (ν : V → Int) (p : QFIntFormula (Option V)) :
    sat ν (subst z p) ↔ sat (intExtend ν (ConstIntAffineExpr.eval ν z)) p := by
  induction p with
  | atom a => exact ConstIntAtom.eval_subst z ν a
  | neg p ih => exact not_congr ih
  | conj p q ihp ihq => exact and_congr ihp ihq
  | disj p q ihp ihq => exact or_congr ihp ihq

def falsum : QFIntFormula V := .atom (.cmp .eq (.const 0) (.const 1))

def verum : QFIntFormula V := .atom (.cmp .eq (.const 0) (.const 0))

@[simp] theorem sat_falsum (ν : V → Int) : ¬ sat ν (falsum : QFIntFormula V) := by
  simp [falsum, sat, ConstIntAtom.eval, ConstIntAffineExpr.eval, CmpOp.eval]

@[simp] theorem sat_verum (ν : V → Int) : sat ν (verum : QFIntFormula V) := by
  simp [verum, sat, ConstIntAtom.eval, ConstIntAffineExpr.eval, CmpOp.eval]

def orAll (ps : List (QFIntFormula V)) : QFIntFormula V := ps.foldr .disj falsum

def andAll (ps : List (QFIntFormula V)) : QFIntFormula V := ps.foldr .conj verum

@[simp] theorem sat_orAll (ν : V → Int) (ps : List (QFIntFormula V)) :
    sat ν (orAll ps) ↔ ∃ p ∈ ps, sat ν p := by
  induction ps with
  | nil => simp [orAll]
  | cons p ps ih =>
      change (sat ν p ∨ sat ν (orAll ps)) ↔ _
      simp [ih]

@[simp] theorem sat_andAll (ν : V → Int) (ps : List (QFIntFormula V)) :
    sat ν (andAll ps) ↔ ∀ p ∈ ps, sat ν p := by
  induction ps with
  | nil => simp [andAll]
  | cons p ps ih =>
      change (sat ν p ∧ sat ν (andAll ps)) ↔ _
      simp [ih]

def nonzeroNat (k : Nat) : Nat := if k = 0 then 1 else k

def atomCoeffNat : ConstIntAtom (Option V) → Nat
  | .cmp _ a b => (ConstIntAffineExpr.split a).1 - (ConstIntAffineExpr.split b).1 |>.natAbs
  | .congr e _ _ _ => (ConstIntAffineExpr.split e).1.natAbs

def coeffLcm : QFIntFormula (Option V) → Nat
  | .atom a => nonzeroNat (atomCoeffNat a)
  | .neg p => coeffLcm p
  | .conj p q => Nat.lcm (coeffLcm p) (coeffLcm q)
  | .disj p q => Nat.lcm (coeffLcm p) (coeffLcm q)

theorem coeffLcm_pos (p : QFIntFormula (Option V)) : 0 < coeffLcm p := by
  induction p with
  | atom a =>
      unfold coeffLcm nonzeroNat
      split_ifs <;> omega
  | neg p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq => exact Nat.lcm_pos ihp ihq

/-! Normalized unit-coefficient form in `(Option V)` where `var none` appears at most
as `.add (.var none) (map some g)`! Keeping `VarId = none` explicit avoids `Option`
confusion while keeping all symbolic boundaries cleanly separated in `V`. -/

inductive UnitIntAtom (V : Type) where
  | unitCmp : CmpOp → ConstIntAffineExpr V → UnitIntAtom V -- represents `(z + g) op 0`
  | freeCmp : CmpOp → ConstIntAffineExpr V → UnitIntAtom V -- represents `g op 0`
  | unitCongr : ConstIntAffineExpr V → (m : Nat) → 0 < m → Int → UnitIntAtom V -- `(z + g) ≡ r (mod m)`
  | freeCongr : ConstIntAffineExpr V → (m : Nat) → 0 < m → Int → UnitIntAtom V -- `g ≡ r (mod m)`

namespace UnitIntAtom

def eval (ν : V → Int) (z : Int) : UnitIntAtom V → Prop
  | .unitCmp op g => op.eval (z + g.eval ν) 0
  | .freeCmp op g => op.eval (g.eval ν) 0
  | .unitCongr g m _ r => (z + g.eval ν) % (m : Int) = r % (m : Int)
  | .freeCongr g m _ r => (g.eval ν) % (m : Int) = r % (m : Int)

def subst (t : ConstIntAffineExpr V) : UnitIntAtom V → ConstIntAtom V
  | .unitCmp op g => .cmp op (.add t g) (.const 0)
  | .freeCmp op g => .cmp op g (.const 0)
  | .unitCongr g m hm r => .congr (.add t g) m hm r
  | .freeCongr g m hm r => .congr g m hm r

theorem subst_eval (t : ConstIntAffineExpr V) (ν : V → Int) (u : UnitIntAtom V) :
    (u.subst t).eval ν ↔ u.eval ν (t.eval ν) := by
  cases u <;> simp [subst, ConstIntAtom.eval, eval, ConstIntAffineExpr.eval]

def cutExpr? : UnitIntAtom V → Option (ConstIntAffineExpr V)
  | .unitCmp _ g => some (.sub (.const 0) g)
  | _ => none

def congrPeriod : UnitIntAtom V → Nat
  | .unitCongr _ m _ _ => m
  | _ => 1

theorem congrPeriod_pos (u : UnitIntAtom V) : 0 < u.congrPeriod := by
  cases u with
  | unitCongr _ m hm _ => exact hm
  | _ => exact Nat.zero_lt_one

end UnitIntAtom

inductive UnitIntFormula (V : Type) where
  | atom : UnitIntAtom V → UnitIntFormula V
  | neg : UnitIntFormula V → UnitIntFormula V
  | conj : UnitIntFormula V → UnitIntFormula V → UnitIntFormula V
  | disj : UnitIntFormula V → UnitIntFormula V → UnitIntFormula V

namespace UnitIntFormula

def sat (ν : V → Int) (z : Int) : UnitIntFormula V → Prop
  | .atom u => u.eval ν z
  | .neg p => ¬ sat ν z p
  | .conj p q => sat ν z p ∧ sat ν z q
  | .disj p q => sat ν z p ∨ sat ν z q

def subst (t : ConstIntAffineExpr V) : UnitIntFormula V → QFIntFormula V
  | .atom u => .atom (u.subst t)
  | .neg p => .neg (subst t p)
  | .conj p q => .conj (subst t p) (subst t q)
  | .disj p q => .disj (subst t p) (subst t q)

theorem subst_sat (t : ConstIntAffineExpr V) (ν : V → Int) (p : UnitIntFormula V) :
    (p.subst t).sat ν ↔ p.sat ν (t.eval ν) := by
  induction p with
  | atom u => exact UnitIntAtom.subst_eval t ν u
  | neg p ih => exact not_congr ih
  | conj p q ihp ihq => exact and_congr ihp ihq
  | disj p q ihp ihq => exact or_congr ihp ihq

def cuts (p : UnitIntFormula V) : List (ConstIntAffineExpr V) :=
  match p with
  | .atom u => u.cutExpr?.toList
  | .neg p => cuts p
  | .conj p q => cuts p ++ cuts q
  | .disj p q => cuts p ++ cuts q

def period (p : UnitIntFormula V) : Nat :=
  match p with
  | .atom u => u.congrPeriod
  | .neg p => period p
  | .conj p q => Nat.lcm (period p) (period q)
  | .disj p q => Nat.lcm (period p) (period q)

theorem period_pos (p : UnitIntFormula V) : 0 < p.period := by
  induction p with
  | atom u => exact u.congrPeriod_pos
  | neg p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq => exact Nat.lcm_pos ihp ihq

private theorem cmp_zero_scale_pos (op : CmpOp) {q X : Int} (hq : 0 < q) :
    op.eval (q * X) 0 ↔ op.eval X 0 := by
  cases op with
  | eq => exact mul_eq_zero_iff_left hq.ne'
  | ne => exact not_congr (mul_eq_zero_iff_left hq.ne')
  | lt | le | gt | ge =>
      simp only [CmpOp.eval]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

private theorem cmp_zero_scale_neg (op : CmpOp) {q X : Int} (hq : 0 < q) :
    op.rev.eval ((-q) * X) 0 ↔ op.eval X 0 := by
  have hneg : (-q) ≠ 0 := by omega
  cases op with
  | eq => simp only [CmpOp.eval, CmpOp.rev]; exact mul_eq_zero_iff_left hneg
  | ne => simp only [CmpOp.eval, CmpOp.rev]; exact not_congr (mul_eq_zero_iff_left hneg)
  | lt | le | gt | ge =>
      simp only [CmpOp.eval, CmpOp.rev]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

private theorem congr_scale_mul {q m : Nat} (hq : 0 < q) (_hm : 0 < m) (k X r : Int)
    (hk : k = (q : Int) ∨ k = -(q : Int)) :
    (k * X) % ((q * m : Nat) : Int) = (k * r) % ((q * m : Nat) : Int) ↔
      X % (m : Int) = r % (m : Int) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  have heq : k * X - k * r = k * (X - r) := by ring
  rw [heq]
  have hk_dvd : (↑(q * m) : Int) ∣ k * (X - r) ↔ (q : Int) * (m : Int) ∣ (q : Int) * (X - r) := by
    rcases hk with rfl | rfl
    · simp [Nat.cast_mul]
    · rw [neg_mul, dvd_neg, Nat.cast_mul]
  rw [hk_dvd]
  exact mul_dvd_mul_iff_left (by positivity : (q : Int) ≠ 0)

def scaleAtom (L : Nat) (a : ConstIntAtom (Option V)) : UnitIntAtom V :=
  match a with
  | .cmp op lhs rhs =>
      let sl := ConstIntAffineExpr.split lhs
      let sr := ConstIntAffineExpr.split rhs
      let c := sl.1 - sr.1
      let rest := ConstIntAffineExpr.sub sl.2 sr.2
      if c = 0 then
        .freeCmp op rest
      else if 0 < c then
        let q : Int := (L : Int) / c
        .unitCmp op (.smul q rest)
      else
        let q : Int := (L : Int) / (-c)
        .unitCmp op.rev (.smul (-q) rest)
  | .congr e m hm r =>
      let se := ConstIntAffineExpr.split e
      let c := se.1
      let rest := se.2
      if c = 0 then
        .freeCongr rest m hm r
      else if 0 < c then
        let q : Nat := L / c.natAbs
        if hq : 0 < q then
          .unitCongr (.smul (q : Int) rest) (q * m) (Nat.mul_pos hq hm) ((q : Int) * r)
        else
          .freeCongr rest m hm r
      else
        let q : Nat := L / c.natAbs
        if hq : 0 < q then
          .unitCongr (.smul (-(q : Int)) rest) (q * m) (Nat.mul_pos hq hm) (-(q : Int) * r)
        else
          .freeCongr rest m hm r

theorem scaleAtom_sound (L : Nat) (hL : 0 < L) (a : ConstIntAtom (Option V))
    (hdvd : QFIntFormula.atomCoeffNat a ≠ 0 → QFIntFormula.atomCoeffNat a ∣ L)
    (ν : V → Int) (z : Int) :
    (scaleAtom L a).eval ν ((L : Int) * z) ↔ a.eval (intExtend ν z) := by
  cases a with
  | cmp op lhs rhs =>
      simp only [scaleAtom, ConstIntAtom.eval, ConstIntAffineExpr.split_reconstruct]
      set sl := ConstIntAffineExpr.split lhs
      set sr := ConstIntAffineExpr.split rhs
      set c := sl.1 - sr.1
      set rest := ConstIntAffineExpr.sub sl.2 sr.2
      have hre : ConstIntAffineExpr.eval ν rest = sl.2.eval ν - sr.2.eval ν := rfl
      have hdiff : sl.1 * z + sl.2.eval ν - (sr.1 * z + sr.2.eval ν) =
          c * z + rest.eval ν := by
        rw [hre]; ring
      by_cases hc0 : c = 0
      · have h0 : sl.1 = sr.1 := by omega
        simp only [hc0, ↓reduceIte, UnitIntAtom.eval, hre]
        rw [h0]
        cases op <;> simp [CmpOp.eval] <;> omega
      · have hd : c.natAbs ∣ L := hdvd (by simpa [QFIntFormula.atomCoeffNat] using hc0)
        have hd_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
        have hqNat : 0 < L / c.natAbs :=
          Nat.div_pos (Nat.le_of_dvd hL hd) hd_pos
        by_cases hcp : 0 < c
        · have hc_abs : (c.natAbs : Int) = c := Int.natAbs_of_nonneg hcp.le
          have hq_eq : (L : Int) / c = ((L / c.natAbs : Nat) : Int) := by
            rw [Int.natCast_ediv, hc_abs]
          have hmul : c * ((L : Int) / c) = (L : Int) := by
            rw [hq_eq, ← hc_abs]
            exact_mod_cast Nat.mul_div_cancel' hd
          have hq_pos : 0 < (L : Int) / c := by rw [hq_eq]; omega
          simp only [hc0, ↓reduceIte, hcp, UnitIntAtom.eval, ConstIntAffineExpr.eval]
          have hmul' : (L : Int) * z + (L : Int) / c * rest.eval ν =
              ((L : Int) / c) * (c * z + rest.eval ν) := by
            calc
              (L : Int) * z + (L : Int) / c * rest.eval ν
                  = (c * ((L : Int) / c)) * z + (L : Int) / c * rest.eval ν := by rw [hmul]
              _ = ((L : Int) / c) * (c * z + rest.eval ν) := by ring
          rw [hmul', cmp_zero_scale_pos op hq_pos]
          cases op <;> simp [CmpOp.eval] <;> omega
        · have hcn : 0 < -c := by omega
          have hc_abs : (c.natAbs : Int) = -c := by omega
          have hq_eq : (L : Int) / (-c) = ((L / c.natAbs : Nat) : Int) := by
            rw [Int.natCast_ediv, hc_abs]
          have hmul : (-c) * ((L : Int) / (-c)) = (L : Int) := by
            rw [hq_eq, ← hc_abs]
            exact_mod_cast Nat.mul_div_cancel' hd
          have hq_pos : 0 < (L : Int) / (-c) := by rw [hq_eq]; omega
          simp only [hc0, ↓reduceIte, hcp, UnitIntAtom.eval, ConstIntAffineExpr.eval]
          have hmul' : (L : Int) * z + (-((L : Int) / (-c))) * rest.eval ν =
              (-((L : Int) / (-c))) * (c * z + rest.eval ν) := by
            calc
              (L : Int) * z + (-((L : Int) / (-c))) * rest.eval ν
                  = ((-c) * ((L : Int) / (-c))) * z + (-((L : Int) / (-c))) * rest.eval ν := by
                      rw [hmul]
              _ = (-((L : Int) / (-c))) * (c * z + rest.eval ν) := by ring
          rw [hmul', cmp_zero_scale_neg op hq_pos]
          cases op <;> simp [CmpOp.eval] <;> omega
  | congr e m hm r =>
      simp only [scaleAtom, ConstIntAtom.eval, ConstIntAffineExpr.split_reconstruct]
      set se := ConstIntAffineExpr.split e
      set c := se.1
      set rest := se.2
      by_cases hc0 : c = 0
      · simp [hc0, UnitIntAtom.eval]
      · have hd : c.natAbs ∣ L := hdvd (by simpa [QFIntFormula.atomCoeffNat] using hc0)
        have hd_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
        have hqNat : 0 < L / c.natAbs := Nat.div_pos (Nat.le_of_dvd hL hd) hd_pos
        have hmul_nat : c.natAbs * (L / c.natAbs) = L := Nat.mul_div_cancel' hd
        by_cases hcp : 0 < c
        · have hc_abs : (c.natAbs : Int) = c := Int.natAbs_of_nonneg hcp.le
          have hmul : c * ((L / c.natAbs : Nat) : Int) = (L : Int) := by
            rw [← hc_abs]; exact_mod_cast hmul_nat
          simp only [hc0, ↓reduceIte, hcp, hqNat, ↓reduceDIte, UnitIntAtom.eval, ConstIntAffineExpr.eval]
          have hmul' : (L : Int) * z + ((L / c.natAbs : Nat) : Int) * rest.eval ν =
              ((L / c.natAbs : Nat) : Int) * (c * z + rest.eval ν) := by
            calc
              (L : Int) * z + ((L / c.natAbs : Nat) : Int) * rest.eval ν
                  = (c * ((L / c.natAbs : Nat) : Int)) * z + ((L / c.natAbs : Nat) : Int) * rest.eval ν := by rw [hmul]
              _ = ((L / c.natAbs : Nat) : Int) * (c * z + rest.eval ν) := by ring
          rw [hmul']
          exact congr_scale_mul hqNat hm ((L / c.natAbs : Nat) : Int) (c * z + rest.eval ν) r (Or.inl rfl)
        · have hcn : 0 < -c := by omega
          have hc_abs : (c.natAbs : Int) = -c := by omega
          have hmul : (-c) * ((L / c.natAbs : Nat) : Int) = (L : Int) := by
            rw [← hc_abs]; exact_mod_cast hmul_nat
          simp only [hc0, ↓reduceIte, hcp, hqNat, ↓reduceDIte, UnitIntAtom.eval, ConstIntAffineExpr.eval]
          have hmul' : (L : Int) * z + (-((L / c.natAbs : Nat) : Int)) * rest.eval ν =
              (-((L / c.natAbs : Nat) : Int)) * (c * z + rest.eval ν) := by
            calc
              (L : Int) * z + (-((L / c.natAbs : Nat) : Int)) * rest.eval ν
                  = ((-c) * ((L / c.natAbs : Nat) : Int)) * z + (-((L / c.natAbs : Nat) : Int)) * rest.eval ν := by rw [hmul]
              _ = (-((L / c.natAbs : Nat) : Int)) * (c * z + rest.eval ν) := by ring
          rw [hmul']
          exact congr_scale_mul hqNat hm (-((L / c.natAbs : Nat) : Int)) (c * z + rest.eval ν) r (Or.inr rfl)

def scaleFormula (L : Nat) : QFIntFormula (Option V) → UnitIntFormula V
  | .atom a => .atom (scaleAtom L a)
  | .neg p => .neg (scaleFormula L p)
  | .conj p q => .conj (scaleFormula L p) (scaleFormula L q)
  | .disj p q => .disj (scaleFormula L p) (scaleFormula L q)

theorem scaleFormula_sound (L : Nat) (hL : 0 < L) (p : QFIntFormula (Option V))
    (hdvd : p.coeffLcm ∣ L) (ν : V → Int) (z : Int) :
    (scaleFormula L p).sat ν ((L : Int) * z) ↔ p.sat (intExtend ν z) := by
  induction p with
  | atom a =>
      refine scaleAtom_sound L hL a ?_ ν z
      intro hne
      have ha : QFIntFormula.atomCoeffNat a = QFIntFormula.nonzeroNat (QFIntFormula.atomCoeffNat a) := by
        simp [QFIntFormula.nonzeroNat, hne]
      rw [ha]
      exact hdvd
  | neg p ih =>
      exact not_congr (ih hdvd)
  | conj p q ihp ihq =>
      have hp : p.coeffLcm ∣ L := dvd_trans (Nat.dvd_lcm_left _ _) hdvd
      have hq : q.coeffLcm ∣ L := dvd_trans (Nat.dvd_lcm_right _ _) hdvd
      exact and_congr (ihp hp) (ihq hq)
  | disj p q ihp ihq =>
      have hp : p.coeffLcm ∣ L := dvd_trans (Nat.dvd_lcm_left _ _) hdvd
      have hq : q.coeffLcm ∣ L := dvd_trans (Nat.dvd_lcm_right _ _) hdvd
      exact or_congr (ihp hp) (ihq hq)

private theorem unit_sat_congr_of_period_multiple (p : UnitIntFormula V) {M : Nat} (_hM : 0 < M)
    (hpM : p.period ∣ M) (ν : V → Int) {x y : Int}
    (hcut : SameIntCutOrder ((p.cuts).map (ConstIntAffineExpr.eval ν)) x y)
    (hmod : y % (M : Int) = x % (M : Int)) :
    p.sat ν x ↔ p.sat ν y := by
  induction p with
  | atom u =>
      cases u with
      | unitCmp op g =>
          have hc := hcut (-(g.eval ν)) (by simp [cuts, UnitIntAtom.cutExpr?, ConstIntAffineExpr.eval])
          have hxle := (le_iff_of_lt_eq_congr hc)
          have hrew : ∀ w : Int, sat ν w (.atom (.unitCmp op g)) ↔ op.eval w (-(g.eval ν)) := by
            intro w
            cases op <;> simp [sat, UnitIntAtom.eval, CmpOp.eval] <;> omega
          rw [hrew x, hrew y]
          cases op with
          | eq => exact hc.2
          | ne => exact not_congr hc.2
          | lt => exact hc.1
          | le => exact hxle.1
          | gt => simp only [CmpOp.eval, ← not_le]; exact not_congr hxle.1
          | ge => exact hxle.2
      | freeCmp _ _ => rfl
      | freeCongr _ _ _ _ => rfl
      | unitCongr g m hm r =>
          have hmM : (m : Int) ∣ (M : Int) := by
            exact_mod_cast (show m ∣ M from hpM)
          have hMsub : (M : Int) ∣ y - x := by
            rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
            exact hmod
          have hmSub : (m : Int) ∣ (y + g.eval ν) - (x + g.eval ν) := by
            have heq : (y + g.eval ν) - (x + g.eval ν) = y - x := by ring
            rw [heq]
            exact dvd_trans hmM hMsub
          have heqmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr ((Int.dvd_iff_emod_eq_zero).mp hmSub)
          simp [sat, UnitIntAtom.eval, heqmod]
  | neg p ih => exact not_congr (ih hpM hcut)
  | conj p q ihp ihq =>
      have hcP : SameIntCutOrder (p.cuts.map (ConstIntAffineExpr.eval ν)) x y :=
        fun c hc => hcut c (by simp [cuts, hc])
      have hcQ : SameIntCutOrder (q.cuts.map (ConstIntAffineExpr.eval ν)) x y :=
        fun c hc => hcut c (by simp [cuts, hc])
      exact and_congr (ihp (dvd_trans (Nat.dvd_lcm_left _ _) hpM) hcP)
        (ihq (dvd_trans (Nat.dvd_lcm_right _ _) hpM) hcQ)
  | disj p q ihp ihq =>
      have hcP : SameIntCutOrder (p.cuts.map (ConstIntAffineExpr.eval ν)) x y :=
        fun c hc => hcut c (by simp [cuts, hc])
      have hcQ : SameIntCutOrder (q.cuts.map (ConstIntAffineExpr.eval ν)) x y :=
        fun c hc => hcut c (by simp [cuts, hc])
      exact or_congr (ihp (dvd_trans (Nat.dvd_lcm_left _ _) hpM) hcP)
        (ihq (dvd_trans (Nat.dvd_lcm_right _ _) hpM) hcQ)

end UnitIntFormula

def symbolicElimLia1 (p : QFIntFormula (Option V)) : QFIntFormula V :=
  let L := p.coeffLcm
  let hL := p.coeffLcm_pos
  let divCond : UnitIntFormula V := .atom (.unitCongr (.const 0) L hL 0)
  let psi : UnitIntFormula V := .conj divCond (UnitIntFormula.scaleFormula L p)
  let M := psi.period
  let baseSamples := (List.range M).map (fun r : Nat => ConstIntAffineExpr.const (r : Int))
  let cutOffsets := psi.cuts.flatMap (fun g =>
    (List.range (2 * M + 1)).map (fun k : Nat =>
      ConstIntAffineExpr.add g (.const ((k : Int) - (M : Int)))))
  orAll ((baseSamples ++ cutOffsets).map (fun t => psi.subst t))

private theorem unitSamples_cover (cuts : List (ConstIntAffineExpr V)) (ν : V → Int)
    {M : Nat} (hM : 0 < M) {w : Int}
    (hw : w ∈ buildLiaSamples (cuts.map (ConstIntAffineExpr.eval ν)) M) :
    ∃ t ∈ ((List.range M).map (fun r : Nat => ConstIntAffineExpr.const (r : Int)) ++
      cuts.flatMap (fun g => (List.range (2 * M + 1)).map (fun k : Nat =>
        ConstIntAffineExpr.add g (.const ((k : Int) - (M : Int)))))),
      t.eval ν = w := by
  let evalCuts := sortDedup (cuts.map (ConstIntAffineExpr.eval ν))
  have locate (c : Int) (hc : c ∈ evalCuts) :
      ∃ g ∈ cuts, g.eval ν = c := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (mem_sortDedup.mp hc)
    exact ⟨g, hg, rfl⟩
  unfold buildLiaSamples at hw
  cases hs : sortDedup (cuts.map (ConstIntAffineExpr.eval ν)) with
  | nil =>
      rw [hs] at hw
      simp only [List.mem_map, List.mem_range] at hw
      rcases hw with ⟨r, hr, rfl⟩
      exact ⟨.const (r : Int), List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩), rfl⟩
  | cons b₀ rest =>
      rw [hs] at hw
      rcases List.mem_append.mp hw with hleft | hblocks
      · simp only [List.mem_map, List.mem_range] at hleft
        rcases hleft with ⟨k, hk, rfl⟩
        have hb0_mem : b₀ ∈ evalCuts := by simp [evalCuts, hs]
        obtain ⟨g, hg, hgb⟩ := locate b₀ hb0_mem
        refine ⟨.add g (.const ((k : Int) - (M : Int))), List.mem_append_right _ ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩⟩
        · simp [ConstIntAffineExpr.eval, hgb]; ring
      · have hpair := sortDedup_pairwise (cuts.map (ConstIntAffineExpr.eval ν))
        rw [hs] at hpair
        have in_blocks : ∀ (cur : Int) (tl : List Int), (cur :: tl).Pairwise (· < ·) →
            cur ∈ evalCuts → (∀ x ∈ tl, x ∈ evalCuts) → w ∈ liaBlocks M cur tl →
            ∃ c ∈ evalCuts, ∃ k ≤ M, w = c + (k : Int) := by
          intro cur tl hpr hcur htl hw'
          induction tl generalizing cur with
          | nil =>
              simp only [liaBlocks, List.mem_map, List.mem_range] at hw'
              rcases hw' with ⟨k, hk, rfl⟩
              exact ⟨cur, hcur, k, by omega, rfl⟩
          | cons nxt tl' ih =>
              simp only [liaBlocks, List.mem_append, List.mem_map, List.mem_range] at hw'
              rcases hw' with ⟨k, hk, rfl⟩ | hrec
              · exact ⟨cur, hcur, k, by omega, rfl⟩
              · exact ih nxt (List.pairwise_cons.mp hpr).2 (htl nxt (by simp))
                  (fun x hx => htl x (by simp [hx])) hrec
        have hall : ∀ x ∈ b₀ :: rest, x ∈ evalCuts := fun x hx => by simp [evalCuts, hs, hx]
        obtain ⟨c, hc, k, hk, rfl⟩ :=
          in_blocks b₀ rest hpair (hall b₀ (by simp)) (fun x hx => hall x (by simp [hx])) hblocks
        obtain ⟨g, hg, hgc⟩ := locate c hc
        refine ⟨.add g (.const ((k + M : Nat) - (M : Int))), List.mem_append_right _ ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨k + M, List.mem_range.mpr (by omega), rfl⟩⟩
        · simp [ConstIntAffineExpr.eval, hgc]

theorem symbolicElimLia1_sound (p : QFIntFormula (Option V)) (ν : V → Int) :
    (symbolicElimLia1 p).sat ν ↔ ∃ z : Int, p.sat (intExtend ν z) := by
  unfold symbolicElimLia1
  set L := p.coeffLcm
  have hL := p.coeffLcm_pos
  set divCond : UnitIntFormula V := .atom (.unitCongr (.const 0) L hL 0)
  set psi : UnitIntFormula V := .conj divCond (UnitIntFormula.scaleFormula L p)
  set M := psi.period
  have hM := psi.period_pos
  simp only [sat_orAll, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, _, rfl⟩, ht⟩
    rw [UnitIntFormula.subst_sat] at ht
    rcases ht with ⟨hdiv, hscale⟩
    change ((t.eval ν + 0) % (L : Int) = 0 % (L : Int)) at hdiv
    simp only [add_zero, Int.zero_emod, ← Int.dvd_iff_emod_eq_zero] at hdiv
    rcases hdiv with ⟨z, hz⟩
    rw [hz] at hscale
    exact ⟨z, (UnitIntFormula.scaleFormula_sound L hL p dvd_rfl ν z).mp hscale⟩
  · rintro ⟨z, hz⟩
    have hdiv : divCond.sat ν ((L : Int) * z) := by
      simp [divCond, UnitIntFormula.sat, UnitIntAtom.eval, ConstIntAffineExpr.eval]
    have hscale : (UnitIntFormula.scaleFormula L p).sat ν ((L : Int) * z) :=
      (UnitIntFormula.scaleFormula_sound L hL p dvd_rfl ν z).mpr hz
    have hpsi : psi.sat ν ((L : Int) * z) := ⟨hdiv, hscale⟩
    obtain ⟨w, hw, hmod, hcut⟩ :=
      exists_buildLiaSamples_witness (psi.cuts.map (ConstIntAffineExpr.eval ν)) hM ((L : Int) * z)
    obtain ⟨t, ht, hte⟩ := unitSamples_cover psi.cuts ν hM hw
    have hpsiW : psi.sat ν w :=
      (UnitIntFormula.unit_sat_congr_of_period_multiple psi hM dvd_rfl ν hcut hmod).mp hpsi
    refine ⟨psi.subst t, ⟨t, ht, rfl⟩, (UnitIntFormula.subst_sat t ν psi).mpr ?_⟩
    simpa [hte] using hpsiW

abbrev IntBind (V : Type) : Nat → Type
  | 0 => V
  | n + 1 => Option (IntBind V n)

def symbolicElimLiaMany : (n : Nat) → QFIntFormula (IntBind V n) → QFIntFormula V
  | 0, p => p
  | n + 1, p => symbolicElimLiaMany n (symbolicElimLia1 p)

def IntExistsMany : (n : Nat) → (V → Int) → ((IntBind V n → Int) → Prop) → Prop
  | 0, ν, p => p ν
  | n + 1, ν, p => IntExistsMany n ν (fun ρ => ∃ z : Int, p (intExtend ρ z))

private theorem intExistsMany_congr (n : Nat) (ν : V → Int) {a b : (IntBind V n → Int) → Prop}
    (h : ∀ ρ, a ρ ↔ b ρ) : IntExistsMany n ν a ↔ IntExistsMany n ν b := by
  induction n with
  | zero => exact h ν
  | succ n ih =>
      dsimp [IntExistsMany]
      apply ih
      intro ρ
      exact exists_congr (fun z => h (intExtend ρ z))

theorem symbolicElimLiaMany_sound (n : Nat) (p : QFIntFormula (IntBind V n)) (ν : V → Int) :
    (symbolicElimLiaMany n p).sat ν ↔ IntExistsMany n ν (fun ρ => sat ρ p) := by
  induction n with
  | zero => simp [symbolicElimLiaMany, IntExistsMany]
  | succ n ih =>
      exact (ih (symbolicElimLia1 p)).trans (intExistsMany_congr n ν (symbolicElimLia1_sound p))

end QFIntFormula

end CRV
