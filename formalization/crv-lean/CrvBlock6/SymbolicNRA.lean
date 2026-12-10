module

public import CrvBase
public import CrvBlock2.SignSplit
public import CrvBlock6.SignedPseudoRem
public import CrvBlock6.Hormander1D

@[expose] public section

namespace CRV

open RV

/-!
# Stage B: Parametric Cohen–Hörmander Real-Algebraic Quantifier Elimination (`SymbolicNRA`)

Implements the pure real-algebraic quantifier-elimination engine (Stage B of
Restricted Quantifier Collapse over `(ℝ, +, ·, <)`, replacing Tarski's procedure
in `fmt.pdf` Ch. 13 §13.4 Theorem 13.19):
- `QFPolyFormula V`: quantifier-free polynomial Boolean combinations over arbitrary-degree
  `RV.ArithAtom V`,
- `PureNRA V`: pure existential polynomial arithmetic over arbitrary-degree atoms,
- `ParamPoly V := List (RV.Poly V)`: little-endian univariate polynomials in `none : Option V`
  with parametric `RV.Poly V` coefficients and denominator-free `signedPseudoRemParam`,
- Computable `stratifyPending` (`lc = 0 / < 0 / > 0` leading-coefficient stratification,
  handling degree drops uniformly) and `hormanderActive` (position-indexed projection,
  requiring no `DecidableEq V` — compatible with both rational and `Sum W ℝ` traces),
- `QFPolyFormula.symbolicElimNra1` / `symbolicElimNra1_sound`,
  `QFPolyFormula.symbolicElimNraMany` / `symbolicElimNraMany_sound`, and
  `elimPureNRA` / `elimPureNRA_sound`.
-/

/-! ## Polynomial Substitution and Quantifier-Free Polynomial Formulas (`QFPolyFormula`) -/

def substPoly {V W : Type} (σs : V → RV.Poly W) : RV.Poly V → RV.Poly W
  | .var v => σs v
  | .const q => .const q
  | .add a b => .add (substPoly σs a) (substPoly σs b)
  | .sub a b => .sub (substPoly σs a) (substPoly σs b)
  | .mul a b => .mul (substPoly σs a) (substPoly σs b)

theorem eval_substPoly {V W : Type} (σs : V → RV.Poly W) (ν : W → ℝ) (p : RV.Poly V) :
    (substPoly σs p).eval ν = p.eval (fun v => (σs v).eval ν) := by
  induction p <;> simp [substPoly, RV.Poly.eval, *]

def substArithAtom {V W : Type} (σs : V → RV.Poly W) : RV.ArithAtom V → RV.ArithAtom W
  | .eq a b => .eq (substPoly σs a) (substPoly σs b)
  | .ne a b => .ne (substPoly σs a) (substPoly σs b)
  | .lt a b => .lt (substPoly σs a) (substPoly σs b)
  | .le a b => .le (substPoly σs a) (substPoly σs b)
  | .gt a b => .gt (substPoly σs a) (substPoly σs b)
  | .ge a b => .ge (substPoly σs a) (substPoly σs b)

theorem eval_substArithAtom {V W : Type} (σs : V → RV.Poly W) (ν : W → ℝ) (a : RV.ArithAtom V) :
    (substArithAtom σs a).eval ν ↔ a.eval (fun v => (σs v).eval ν) := by
  cases a <;> simp [substArithAtom, RV.ArithAtom.eval, eval_substPoly]

def polyEvalQ {V : Type} (ν : V → ℚ) : RV.Poly V → ℚ
  | .var v => ν v
  | .const q => q
  | .add a b => polyEvalQ ν a + polyEvalQ ν b
  | .sub a b => polyEvalQ ν a - polyEvalQ ν b
  | .mul a b => polyEvalQ ν a * polyEvalQ ν b

theorem polyEvalQ_cast {V : Type} (ν : V → ℚ) (p : RV.Poly V) :
    (polyEvalQ ν p : ℝ) = p.eval (fun v => (ν v : ℝ)) := by
  induction p <;> simp [polyEvalQ, RV.Poly.eval, *]

def arithAtomEvalQ {V : Type} (ν : V → ℚ) : RV.ArithAtom V → Bool
  | .eq a b => decide (polyEvalQ ν a = polyEvalQ ν b)
  | .ne a b => decide (polyEvalQ ν a ≠ polyEvalQ ν b)
  | .lt a b => decide (polyEvalQ ν a < polyEvalQ ν b)
  | .le a b => decide (polyEvalQ ν a ≤ polyEvalQ ν b)
  | .gt a b => decide (polyEvalQ ν b < polyEvalQ ν a)
  | .ge a b => decide (polyEvalQ ν b ≤ polyEvalQ ν a)

theorem arithAtomEvalQ_iff {V : Type} (ν : V → ℚ) (a : RV.ArithAtom V) :
    arithAtomEvalQ ν a = true ↔ a.eval (fun v => (ν v : ℝ)) := by
  cases a <;>
    simp [arithAtomEvalQ, RV.ArithAtom.eval, ← polyEvalQ_cast]

inductive QFPolyFormula (V : Type) : Type where
  | atom : RV.ArithAtom V → QFPolyFormula V
  | neg : QFPolyFormula V → QFPolyFormula V
  | conj : QFPolyFormula V → QFPolyFormula V → QFPolyFormula V
  | disj : QFPolyFormula V → QFPolyFormula V → QFPolyFormula V

namespace QFPolyFormula

def sat {V : Type} (ν : V → ℝ) : QFPolyFormula V → Prop
  | .atom a => a.eval ν
  | .neg φ => ¬ φ.sat ν
  | .conj φ ψ => φ.sat ν ∧ ψ.sat ν
  | .disj φ ψ => φ.sat ν ∨ ψ.sat ν

def verum {V : Type} : QFPolyFormula V :=
  .atom (.eq (.const 0) (.const 0))

def falsum {V : Type} : QFPolyFormula V :=
  .atom (.lt (.const 0) (.const 0))

def orAll {V : Type} : List (QFPolyFormula V) → QFPolyFormula V
  | [] => falsum
  | [φ] => φ
  | φ :: rest => .disj φ (orAll rest)

def andAll {V : Type} : List (QFPolyFormula V) → QFPolyFormula V
  | [] => verum
  | [φ] => φ
  | φ :: rest => .conj φ (andAll rest)

def rename {V W : Type} (f : V → W) : QFPolyFormula V → QFPolyFormula W
  | .atom a => .atom (RV.ArithAtom.rename f a)
  | .neg φ => .neg (rename f φ)
  | .conj φ ψ => .conj (rename f φ) (rename f ψ)
  | .disj φ ψ => .disj (rename f φ) (rename f ψ)

def substitute {V W : Type} (σs : V → RV.Poly W) : QFPolyFormula V → QFPolyFormula W
  | .atom a => .atom (substArithAtom σs a)
  | .neg φ => .neg (substitute σs φ)
  | .conj φ ψ => .conj (substitute σs φ) (substitute σs ψ)
  | .disj φ ψ => .disj (substitute σs φ) (substitute σs ψ)

def evalQ {V : Type} (ν : V → ℚ) : QFPolyFormula V → Bool
  | .atom a => arithAtomEvalQ ν a
  | .neg φ => !(evalQ ν φ)
  | .conj φ ψ => evalQ ν φ && evalQ ν ψ
  | .disj φ ψ => evalQ ν φ || evalQ ν ψ

noncomputable def evalBool {V : Type} (ν : V → ℝ) (φ : QFPolyFormula V) : Bool :=
  @decide (φ.sat ν) (Classical.propDecidable _)

@[simp] theorem sat_verum {V : Type} (ν : V → ℝ) : (verum : QFPolyFormula V).sat ν := by
  simp [verum, sat, RV.ArithAtom.eval, RV.Poly.eval]

@[simp] theorem sat_falsum {V : Type} (ν : V → ℝ) : ¬ (falsum : QFPolyFormula V).sat ν := by
  simp [falsum, sat, RV.ArithAtom.eval, RV.Poly.eval]

@[simp] theorem sat_orAll {V : Type} (ν : V → ℝ) :
    ∀ fs : List (QFPolyFormula V), (orAll fs).sat ν ↔ ∃ φ ∈ fs, φ.sat ν
  | [] => by simp [orAll]
  | [φ] => by simp [orAll]
  | φ :: a :: rest => by
      have ih := sat_orAll ν (a :: rest)
      simp only [orAll, sat, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨ψ, hmem, hsat⟩)
        · exact ⟨φ, Or.inl rfl, h⟩
        · exact ⟨ψ, Or.inr hmem, hsat⟩
      · rintro ⟨ψ, rfl | hmem, hsat⟩
        · exact Or.inl hsat
        · exact Or.inr ⟨ψ, hmem, hsat⟩

@[simp] theorem sat_andAll {V : Type} (ν : V → ℝ) :
    ∀ fs : List (QFPolyFormula V), (andAll fs).sat ν ↔ ∀ φ ∈ fs, φ.sat ν
  | [] => by simp [andAll]
  | [φ] => by simp [andAll]
  | φ :: a :: rest => by
      have ih := sat_andAll ν (a :: rest)
      simp only [andAll, sat, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩ ψ (rfl | hmem)
        · exact h1
        · exact h2 ψ hmem
      · intro h
        exact ⟨h φ (Or.inl rfl), fun ψ hmem => h ψ (Or.inr hmem)⟩

@[simp] theorem sat_rename {V W : Type} (f : V → W) (ν : W → ℝ) (φ : QFPolyFormula V) :
    (φ.rename f).sat ν ↔ φ.sat (fun v => ν (f v)) := by
  induction φ <;> simp [rename, sat, RV.ArithAtom.eval_rename, *]

@[simp] theorem sat_substitute {V W : Type} (σs : V → RV.Poly W) (ν : W → ℝ) (φ : QFPolyFormula V) :
    (φ.substitute σs).sat ν ↔ φ.sat (fun v => (σs v).eval ν) := by
  induction φ <;> simp [substitute, sat, eval_substArithAtom, *]

theorem evalQ_iff {V : Type} (ν : V → ℚ) (φ : QFPolyFormula V) :
    φ.evalQ ν = true ↔ φ.sat (fun v => (ν v : ℝ)) := by
  induction φ with
  | atom a => exact arithAtomEvalQ_iff ν a
  | neg _ ih => simp [evalQ, sat, Bool.eq_false_iff, ih]
  | conj _ _ ih1 ih2 => simp [evalQ, sat, ih1, ih2]
  | disj _ _ ih1 ih2 => simp [evalQ, sat, ih1, ih2]

theorem evalBool_iff {V : Type} (ν : V → ℝ) (φ : QFPolyFormula V) :
    φ.evalBool ν = true ↔ φ.sat ν := by
  simp [evalBool]

end QFPolyFormula

/-! ## Pure Existential Real-Arithmetic Formulas (`PureNRA`) -/

inductive PureNRA : Type → Type 1 where
  | atom {V : Type} : RV.ArithAtom V → PureNRA V
  | neg {V : Type} : PureNRA V → PureNRA V
  | conj {V : Type} : PureNRA V → PureNRA V → PureNRA V
  | disj {V : Type} : PureNRA V → PureNRA V → PureNRA V
  | ex {V : Type} : PureNRA (Option V) → PureNRA V

namespace PureNRA

def sat {V : Type} (ν : V → ℝ) : PureNRA V → Prop
  | .atom a => a.eval ν
  | .neg φ => ¬ φ.sat ν
  | .conj φ ψ => φ.sat ν ∧ ψ.sat ν
  | .disj φ ψ => φ.sat ν ∨ ψ.sat ν
  | .ex φ => ∃ z : ℝ, φ.sat (RV.extend ν z)

def verum {V : Type} : PureNRA V := .atom (.eq (.const 0) (.const 0))

def falsum {V : Type} : PureNRA V := .atom (.lt (.const 0) (.const 0))

def rename {V W : Type} (f : V → W) : PureNRA V → PureNRA W
  | .atom a => .atom (RV.ArithAtom.rename f a)
  | .neg φ => .neg (rename f φ)
  | .conj φ ψ => .conj (rename f φ) (rename f ψ)
  | .disj φ ψ => .disj (rename f φ) (rename f ψ)
  | .ex φ => .ex (rename (Option.map f) φ)

def ofQFPoly {V : Type} : QFPolyFormula V → PureNRA V
  | .atom a => .atom a
  | .neg φ => .neg (ofQFPoly φ)
  | .conj φ ψ => .conj (ofQFPoly φ) (ofQFPoly ψ)
  | .disj φ ψ => .disj (ofQFPoly φ) (ofQFPoly ψ)

@[simp] theorem sat_ofQFPoly {V : Type} (ν : V → ℝ) (φ : QFPolyFormula V) :
    (ofQFPoly φ).sat ν ↔ φ.sat ν := by
  induction φ <;> simp [ofQFPoly, sat, QFPolyFormula.sat, *]

@[simp] theorem sat_rename {V W : Type} (f : V → W) (ν : W → ℝ) (φ : PureNRA V) :
    (φ.rename f).sat ν ↔ φ.sat (fun v => ν (f v)) := by
  induction φ generalizing W with
  | atom a => exact RV.ArithAtom.eval_rename f ν a
  | neg φ ih => exact not_congr (ih f ν)
  | conj φ ψ ihp ihq => exact and_congr (ihp f ν) (ihq f ν)
  | disj φ ψ ihp ihq => exact or_congr (ihp f ν) (ihq f ν)
  | ex φ ih =>
      simp only [rename, sat]
      apply exists_congr
      intro z
      have hmap : (fun o => RV.extend ν z (Option.map f o)) = RV.extend (fun v => ν (f v)) z := by
        funext o; cases o <;> rfl
      rw [ih (Option.map f) (RV.extend ν z), hmap]

end PureNRA

/-! ## Difference-Form Atoms & Sign-Split Branches -/

def arithAtomToDiffOp {V : Type} : RV.ArithAtom V → RV.Poly V × CmpOp
  | .eq a b => (.sub a b, .eq)
  | .ne a b => (.sub a b, .ne)
  | .lt a b => (.sub a b, .lt)
  | .le a b => (.sub a b, .le)
  | .gt a b => (.sub a b, .gt)
  | .ge a b => (.sub a b, .ge)

theorem arithAtomToDiffOp_eval {V : Type} (ν : V → ℝ) (a : RV.ArithAtom V) :
    (arithAtomToDiffOp a).2.eval ((arithAtomToDiffOp a).1.eval ν) 0 ↔ a.eval ν := by
  cases a with
  | eq _ _ => simp only [arithAtomToDiffOp, CmpOp.eval, RV.ArithAtom.eval, RV.Poly.eval, sub_eq_zero]
  | ne _ _ => simp only [arithAtomToDiffOp, CmpOp.eval, RV.ArithAtom.eval, RV.Poly.eval, sub_ne_zero]
  | lt _ _ => simp only [arithAtomToDiffOp, CmpOp.eval, RV.ArithAtom.eval, RV.Poly.eval, sub_lt_zero]
  | le _ _ => simp only [arithAtomToDiffOp, CmpOp.eval, RV.ArithAtom.eval, RV.Poly.eval, sub_nonpos]
  | gt _ _ => simp only [arithAtomToDiffOp, CmpOp.eval, RV.ArithAtom.eval, RV.Poly.eval, sub_pos]
  | ge _ _ => simp only [arithAtomToDiffOp, CmpOp.eval, RV.ArithAtom.eval, RV.Poly.eval, sub_nonneg]

def signCondBranches {V : Type} (p : RV.Poly V) : List (QFPolyFormula V × Sign3) :=
  [(.atom (.lt p (.const 0)), .neg),
   (.atom (.eq p (.const 0)), .zero),
   (.atom (.gt p (.const 0)), .pos)]

theorem signCondBranches_covers {V : Type} (ν : V → ℝ) (p : RV.Poly V) :
    ∃ b ∈ signCondBranches p, b.1.sat ν := by
  rcases lt_trichotomy (p.eval ν) 0 with hlt | heq | hgt
  · exact ⟨(.atom (.lt p (.const 0)), .neg), by simp [signCondBranches],
      by simp [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, hlt]⟩
  · exact ⟨(.atom (.eq p (.const 0)), .zero), by simp [signCondBranches],
      by simp [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, heq]⟩
  · exact ⟨(.atom (.gt p (.const 0)), .pos), by simp [signCondBranches],
      by simp [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, hgt]⟩

theorem signCondBranches_sound {V : Type} (ν : V → ℝ) (p : RV.Poly V)
    {b : QFPolyFormula V × Sign3} (hb : b ∈ signCondBranches p) (hsat : b.1.sat ν) :
    Sign3.ofReal (p.eval ν) = b.2 := by
  simp only [signCondBranches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
    simp only [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, Rat.cast_zero] at hsat
  · exact (Sign3.ofReal_eq_neg_iff _).mpr hsat
  · exact (Sign3.ofReal_eq_zero_iff _).mpr hsat
  · exact (Sign3.ofReal_eq_pos_iff _).mpr hsat

/-! ## Parametric Univariate Polynomials (`ParamPoly V`) -/

abbrev ParamPoly (V : Type) := List (RV.Poly V)

def evalParamCoeffs {V : Type} (ν : V → ℝ) (p : ParamPoly V) : List ℝ :=
  p.map (fun c => c.eval ν)

def evalParam {V : Type} (ν : V → ℝ) (z : ℝ) : ParamPoly V → ℝ
  | [] => 0
  | c :: cs => c.eval ν + z * evalParam ν z cs

@[simp] theorem evalParam_nil {V : Type} (ν : V → ℝ) (z : ℝ) :
    evalParam ν z ([] : ParamPoly V) = 0 := rfl

@[simp] theorem evalParam_cons {V : Type} (ν : V → ℝ) (z : ℝ) (c : RV.Poly V) (cs : ParamPoly V) :
    evalParam ν z (c :: cs) = c.eval ν + z * evalParam ν z cs := rfl

theorem evalParam_eq_evalPolyRR {V : Type} (ν : V → ℝ) (z : ℝ) (p : ParamPoly V) :
    evalParam ν z p = evalPolyRR z (evalParamCoeffs ν p) := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [evalParamCoeffs, ih]

@[simp] theorem evalParamCoeffs_length {V : Type} (ν : V → ℝ) (p : ParamPoly V) :
    (evalParamCoeffs ν p).length = p.length := by
  simp [evalParamCoeffs]

def addParam {V : Type} : ParamPoly V → ParamPoly V → ParamPoly V
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => .add a b :: addParam as bs

def subParam {V : Type} : ParamPoly V → ParamPoly V → ParamPoly V
  | [], q => q.map (fun c => .sub (.const 0) c)
  | p, [] => p
  | a :: as, b :: bs => .sub a b :: subParam as bs

def smulParam {V : Type} (c : RV.Poly V) : ParamPoly V → ParamPoly V
  | [] => []
  | a :: as => .mul c a :: smulParam c as

def mulMonomialParam {V : Type} : Nat → ParamPoly V → ParamPoly V
  | 0, p => p
  | d + 1, p => .const 0 :: mulMonomialParam d p

def mulParam {V : Type} : ParamPoly V → ParamPoly V → ParamPoly V
  | [], _ => []
  | a :: as, q => addParam (smulParam a q) (.const 0 :: mulParam as q)

@[simp] theorem smulParam_length {V : Type} (c : RV.Poly V) (p : ParamPoly V) :
    (smulParam c p).length = p.length := by
  induction p <;> simp [smulParam, *]

@[simp] theorem mulMonomialParam_length {V : Type} (d : Nat) (p : ParamPoly V) :
    (mulMonomialParam d p).length = d + p.length := by
  induction d with
  | zero => simp [mulMonomialParam]
  | succ d ih => simp [mulMonomialParam, ih]; omega

theorem subParam_length_of_eq {V : Type} {p q : ParamPoly V} (h : p.length = q.length) :
    (subParam p q).length = p.length := by
  induction p generalizing q with
  | nil =>
      cases q with
      | nil => rfl
      | cons _ _ => simp at h
  | cons a as ih =>
      cases q with
      | nil => simp at h
      | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp [subParam, ih h]

theorem evalParam_addParam {V : Type} (ν : V → ℝ) (z : ℝ) (p q : ParamPoly V) :
    evalParam ν z (addParam p q) = evalParam ν z p + evalParam ν z q := by
  induction p generalizing q with
  | nil => cases q <;> simp [addParam]
  | cons a as ih =>
      cases q with
      | nil => simp [addParam]
      | cons b bs =>
          simp only [addParam, evalParam_cons, RV.Poly.eval, ih bs]
          ring

theorem evalParam_subParam {V : Type} (ν : V → ℝ) (z : ℝ) (p q : ParamPoly V) :
    evalParam ν z (subParam p q) = evalParam ν z p - evalParam ν z q := by
  induction p generalizing q with
  | nil =>
      simp only [evalParam_nil, zero_sub]
      induction q with
      | nil => simp [subParam]
      | cons b bs ihb =>
          simp only [subParam, List.map_cons, evalParam_cons, RV.Poly.eval] at ihb ⊢
          rw [ihb]; ring
  | cons a as ih =>
      cases q with
      | nil => simp [subParam]
      | cons b bs =>
          simp only [subParam, evalParam_cons, RV.Poly.eval, ih bs]
          ring

theorem evalParam_smulParam {V : Type} (ν : V → ℝ) (z : ℝ) (c : RV.Poly V) (p : ParamPoly V) :
    evalParam ν z (smulParam c p) = c.eval ν * evalParam ν z p := by
  induction p with
  | nil => simp [smulParam]
  | cons a as ih =>
      simp only [smulParam, evalParam_cons, RV.Poly.eval, ih]
      ring

theorem evalParam_mulMonomialParam {V : Type} (ν : V → ℝ) (z : ℝ) (d : Nat) (p : ParamPoly V) :
    evalParam ν z (mulMonomialParam d p) = z ^ d * evalParam ν z p := by
  induction d with
  | zero => simp [mulMonomialParam]
  | succ d ih =>
      simp only [mulMonomialParam, evalParam_cons, RV.Poly.eval, Rat.cast_zero, zero_add, ih]
      rw [pow_succ']
      ring

theorem evalParam_mulParam {V : Type} (ν : V → ℝ) (z : ℝ) (p q : ParamPoly V) :
    evalParam ν z (mulParam p q) = evalParam ν z p * evalParam ν z q := by
  induction p with
  | nil => simp [mulParam]
  | cons a as ih =>
      simp only [mulParam, evalParam_addParam, evalParam_smulParam, evalParam_cons,
        RV.Poly.eval, Rat.cast_zero, zero_add, ih]
      ring

theorem toRealPolyR_evalParamCoeffs_append_singleton {V : Type} (ν : V → ℝ) (p : ParamPoly V) (c : RV.Poly V) :
    toRealPolyR (evalParamCoeffs ν (p ++ [c])) =
      toRealPolyR (evalParamCoeffs ν p) + Polynomial.C (c.eval ν) * Polynomial.X ^ p.length := by
  induction p with
  | nil => simp [evalParamCoeffs]
  | cons a as ih =>
      simp only [List.cons_append, evalParamCoeffs, List.map_cons, toRealPolyR_cons, List.length_cons]
      change Polynomial.C (a.eval ν) + Polynomial.X * toRealPolyR (evalParamCoeffs ν (as ++ [c])) =
        Polynomial.C (a.eval ν) + Polynomial.X * toRealPolyR (evalParamCoeffs ν as) +
          Polynomial.C (c.eval ν) * Polynomial.X ^ (as.length + 1)
      rw [ih, pow_succ']
      ring

theorem toRealPolyR_evalParamCoeffs_smul {V : Type} (ν : V → ℝ) (c : RV.Poly V) (p : ParamPoly V) :
    toRealPolyR (evalParamCoeffs ν (smulParam c p)) =
      Polynomial.C (c.eval ν) * toRealPolyR (evalParamCoeffs ν p) := by
  induction p with
  | nil => simp [smulParam, evalParamCoeffs]
  | cons a as ih =>
      simp only [smulParam, evalParamCoeffs, List.map_cons, toRealPolyR_cons, RV.Poly.eval] at ih ⊢
      rw [ih, map_mul]
      ring

theorem toRealPolyR_evalParamCoeffs_mulMonomial {V : Type} (ν : V → ℝ) (d : Nat) (p : ParamPoly V) :
    toRealPolyR (evalParamCoeffs ν (mulMonomialParam d p)) =
      Polynomial.X ^ d * toRealPolyR (evalParamCoeffs ν p) := by
  induction d with
  | zero => simp [mulMonomialParam]
  | succ d ih =>
      simp only [mulMonomialParam, evalParamCoeffs, List.map_cons, toRealPolyR_cons,
        RV.Poly.eval, Rat.cast_zero, map_zero, zero_add] at ih ⊢
      rw [ih, pow_succ']
      ring

theorem toRealPolyR_evalParamCoeffs_sub_eq_len {V : Type} (ν : V → ℝ) {p q : ParamPoly V}
    (h : p.length = q.length) :
    toRealPolyR (evalParamCoeffs ν (subParam p q)) =
      toRealPolyR (evalParamCoeffs ν p) - toRealPolyR (evalParamCoeffs ν q) := by
  induction p generalizing q with
  | nil =>
      cases q with
      | nil => simp [subParam, evalParamCoeffs]
      | cons _ _ => simp at h
  | cons a as ih =>
      cases q with
      | nil => simp at h
      | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp only [subParam, evalParamCoeffs, List.map_cons, toRealPolyR_cons, RV.Poly.eval,
            map_sub] at ih ⊢
          rw [ih h]
          ring

def ofPolyOption {V : Type} : RV.Poly (Option V) → ParamPoly V
  | .var none => [.const 0, .const 1]
  | .var (some v) => [.var v]
  | .const q => [.const q]
  | .add a b => addParam (ofPolyOption a) (ofPolyOption b)
  | .sub a b => subParam (ofPolyOption a) (ofPolyOption b)
  | .mul a b => mulParam (ofPolyOption a) (ofPolyOption b)

theorem evalParam_ofPolyOption {V : Type} (ν : V → ℝ) (z : ℝ) (p : RV.Poly (Option V)) :
    evalParam ν z (ofPolyOption p) = p.eval (RV.extend ν z) := by
  induction p with
  | var o =>
      cases o <;> simp [ofPolyOption, evalParam, RV.Poly.eval, RV.extend]
  | const q => simp [ofPolyOption, evalParam, RV.Poly.eval]
  | add a b iha ihb => simp [ofPolyOption, evalParam_addParam, RV.Poly.eval, iha, ihb]
  | sub a b iha ihb => simp [ofPolyOption, evalParam_subParam, RV.Poly.eval, iha, ihb]
  | mul a b iha ihb => simp [ofPolyOption, evalParam_mulParam, RV.Poly.eval, iha, ihb]

/-! ## Parametric Derivative & Signed Pseudo-Remainder -/

def derivAuxParam {V : Type} (k : Nat) : ParamPoly V → ParamPoly V
  | [] => []
  | c :: cs => .mul (.const (k : ℚ)) c :: derivAuxParam (k + 1) cs

def derivParam {V : Type} : ParamPoly V → ParamPoly V
  | [] => []
  | _ :: cs => derivAuxParam 1 cs

@[simp] theorem derivAuxParam_length {V : Type} (k : Nat) (p : ParamPoly V) :
    (derivAuxParam k p).length = p.length := by
  induction p generalizing k <;> simp [derivAuxParam, *]

@[simp] theorem derivParam_length {V : Type} (p : ParamPoly V) :
    (derivParam p).length = p.length - 1 := by
  cases p <;> simp [derivParam]

theorem evalParamCoeffs_derivAuxParam {V : Type} (ν : V → ℝ) (k : Nat) (p : ParamPoly V) :
    evalParamCoeffs ν (derivAuxParam k p) = derivPolyAuxR k (evalParamCoeffs ν p) := by
  induction p generalizing k with
  | nil => rfl
  | cons a as ih =>
      simp only [derivAuxParam, evalParamCoeffs, List.map_cons, derivPolyAuxR, RV.Poly.eval]
      exact congrArg _ (ih (k + 1))

theorem evalParamCoeffs_derivParam {V : Type} (ν : V → ℝ) (p : ParamPoly V) :
    evalParamCoeffs ν (derivParam p) = derivPolyR (evalParamCoeffs ν p) := by
  cases p with
  | nil => rfl
  | cons _ as =>
      simp only [derivParam, derivPolyR, evalParamCoeffs, List.map_cons]
      exact evalParamCoeffs_derivAuxParam ν 1 as

theorem derivAuxParam_getLast_eval {V : Type} (ν : V → ℝ) :
    ∀ (k : Nat) {p : ParamPoly V} (h : p ≠ []),
      ((derivAuxParam k p).getLast (by
        intro he
        have := derivAuxParam_length k p
        rw [he] at this
        exact h (List.eq_nil_of_length_eq_zero this.symm))).eval ν =
        ((k + p.length - 1 : Nat) : ℝ) * (p.getLast h).eval ν
  | _, [], h => absurd rfl h
  | k, [a], _ => by
      simp [derivAuxParam, RV.Poly.eval]
  | k, a :: b :: bs, _ => by
      have hne : b :: bs ≠ [] := by simp
      have ih := derivAuxParam_getLast_eval ν (k + 1) hne
      have hd_ne : derivAuxParam (k + 1) (b :: bs) ≠ [] := by
        intro he
        have hlen := derivAuxParam_length (k + 1) (b :: bs)
        rw [he] at hlen
        simp at hlen
      have hcons : derivAuxParam k (a :: b :: bs) =
          .mul (.const (k : ℚ)) a :: derivAuxParam (k + 1) (b :: bs) := rfl
      simpa only [hcons, List.getLast_cons hne, List.getLast_cons hd_ne, List.length_cons,
        show k + 1 + (bs.length + 1) - 1 = k + (bs.length + 1 + 1) - 1 by omega] using ih

theorem derivParam_getLast_eval {V : Type} (ν : V → ℝ) {p : ParamPoly V} (hp3 : 3 ≤ p.length) :
    let dp := derivParam p
    have hdp : dp ≠ [] := by
      intro h
      have hlen := derivParam_length p
      change dp.length = p.length - 1 at hlen
      rw [h] at hlen
      simp at hlen
      omega
    have hp : p ≠ [] := by intro h; simp [h] at hp3
    (dp.getLast hdp).eval ν = ((p.length - 1 : Nat) : ℝ) * (p.getLast hp).eval ν := by
  cases p with
  | nil => simp at hp3
  | cons a as =>
      cases as with
      | nil => simp at hp3
      | cons b bs =>
          have hne : b :: bs ≠ [] := by simp
          simpa [derivParam, List.getLast_cons hne,
            show 1 + (b :: bs).length - 1 = (b :: bs).length by omega]
            using derivAuxParam_getLast_eval ν 1 hne

theorem derivParam_len1_getLast {V : Type} (ν : V → ℝ) {p : ParamPoly V} (hp2 : p.length = 2) :
    have hp : p ≠ [] := by intro h; simp [h] at hp2
    ∃ d : RV.Poly V, derivParam p = [d] ∧ d.eval ν = (p.getLast hp).eval ν := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · simp at hp2
  · simp at hp2
  · exact ⟨.mul (.const 1) b, rfl, by simp [RV.Poly.eval]⟩
  · simp at hp2

def pseudoStepParam {V : Type} (p q : ParamPoly V) : ParamPoly V :=
  match p.getLast?, q.getLast? with
  | some a, some b =>
      if q.length ≤ p.length then
        let d := p.length - q.length
        subParam (smulParam b p.dropLast) (mulMonomialParam d (smulParam a q.dropLast))
      else p
  | _, _ => p

theorem pseudoStepParam_length {V : Type} {p q : ParamPoly V}
    (hq : q ≠ []) (hlen : q.length ≤ p.length) :
    (pseudoStepParam p q).length = p.length - 1 := by
  have hp : p ≠ [] := by
    intro h
    have hq0 : 0 < q.length := List.length_pos_of_ne_nil hq
    rw [h] at hlen
    exact Nat.not_lt_zero _ (lt_of_lt_of_le hq0 hlen)
  simp only [pseudoStepParam, List.getLast?_eq_getLast_of_ne_nil hp,
    List.getLast?_eq_getLast_of_ne_nil hq, hlen, ↓reduceIte]
  rw [subParam_length_of_eq]
  · simp
  · have hq1 : 1 ≤ q.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hq)
    simp only [smulParam_length, mulMonomialParam_length, List.length_dropLast]
    omega

theorem toRealPolyR_pseudoStepParam {V : Type} (ν : V → ℝ) {p q : ParamPoly V}
    (hq : q ≠ []) (hlen : q.length ≤ p.length) :
    have hp : p ≠ [] := by
      intro h
      have hq0 : 0 < q.length := List.length_pos_of_ne_nil hq
      rw [h] at hlen
      exact Nat.not_lt_zero _ (lt_of_lt_of_le hq0 hlen)
    toRealPolyR (evalParamCoeffs ν (pseudoStepParam p q)) =
      Polynomial.C ((q.getLast hq).eval ν) * toRealPolyR (evalParamCoeffs ν p) -
      Polynomial.C ((p.getLast hp).eval ν) * Polynomial.X ^ (p.length - q.length) *
        toRealPolyR (evalParamCoeffs ν q) := by
  intro hp
  have h1 : (smulParam (q.getLast hq) p.dropLast).length =
      (mulMonomialParam (p.length - q.length) (smulParam (p.getLast hp) q.dropLast)).length := by
    have hq1 : 1 ≤ q.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hq)
    simp only [smulParam_length, mulMonomialParam_length, List.length_dropLast]
    omega
  simp only [pseudoStepParam, List.getLast?_eq_getLast_of_ne_nil hp,
    List.getLast?_eq_getLast_of_ne_nil hq, hlen, ↓reduceIte]
  rw [toRealPolyR_evalParamCoeffs_sub_eq_len ν h1, toRealPolyR_evalParamCoeffs_smul,
    toRealPolyR_evalParamCoeffs_mulMonomial, toRealPolyR_evalParamCoeffs_smul]
  have hpSplit : toRealPolyR (evalParamCoeffs ν p) =
      toRealPolyR (evalParamCoeffs ν p.dropLast) +
      Polynomial.C ((p.getLast hp).eval ν) * Polynomial.X ^ (p.length - 1) := by
    conv_lhs => rw [← List.dropLast_append_getLast hp]
    rw [toRealPolyR_evalParamCoeffs_append_singleton, List.length_dropLast]
  have hqSplit : toRealPolyR (evalParamCoeffs ν q) =
      toRealPolyR (evalParamCoeffs ν q.dropLast) +
      Polynomial.C ((q.getLast hq).eval ν) * Polynomial.X ^ (q.length - 1) := by
    conv_lhs => rw [← List.dropLast_append_getLast hq]
    rw [toRealPolyR_evalParamCoeffs_append_singleton, List.length_dropLast]
  rw [hpSplit, hqSplit]
  have hq1 : 1 ≤ q.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hq)
  have hexp : Polynomial.X ^ (p.length - q.length) * Polynomial.X ^ (q.length - 1) =
      (Polynomial.X : Polynomial ℝ) ^ (p.length - 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    Polynomial.C ((q.getLast hq).eval ν) * toRealPolyR (evalParamCoeffs ν p.dropLast) -
        Polynomial.X ^ (p.length - q.length) *
          (Polynomial.C ((p.getLast hp).eval ν) * toRealPolyR (evalParamCoeffs ν q.dropLast))
      = Polynomial.C ((q.getLast hq).eval ν) * toRealPolyR (evalParamCoeffs ν p.dropLast) +
          Polynomial.C ((q.getLast hq).eval ν) * Polynomial.C ((p.getLast hp).eval ν) *
            Polynomial.X ^ (p.length - 1) -
          (Polynomial.C ((p.getLast hp).eval ν) * Polynomial.X ^ (p.length - q.length) *
              toRealPolyR (evalParamCoeffs ν q.dropLast) +
            Polynomial.C ((q.getLast hq).eval ν) * Polynomial.C ((p.getLast hp).eval ν) *
              (Polynomial.X ^ (p.length - q.length) * Polynomial.X ^ (q.length - 1))) := by
        rw [hexp]; ring
    _ = Polynomial.C ((q.getLast hq).eval ν) *
          (toRealPolyR (evalParamCoeffs ν p.dropLast) +
            Polynomial.C ((p.getLast hp).eval ν) * Polynomial.X ^ (p.length - 1)) -
        Polynomial.C ((p.getLast hp).eval ν) * Polynomial.X ^ (p.length - q.length) *
          (toRealPolyR (evalParamCoeffs ν q.dropLast) +
            Polynomial.C ((q.getLast hq).eval ν) * Polynomial.X ^ (q.length - 1)) := by ring

def signedPseudoRemParamAux {V : Type} (k : Nat) (p q : ParamPoly V) : ParamPoly V × Nat :=
  if h : q ≠ [] ∧ q.length ≤ p.length then
    signedPseudoRemParamAux (k + 1) (pseudoStepParam p q) q
  else (p, k)
termination_by p.length
decreasing_by
  have hpos : 0 < q.length := List.length_pos_of_ne_nil h.1
  rw [pseudoStepParam_length h.1 h.2]
  omega

def signedPseudoRemParam {V : Type} (p q : ParamPoly V) : ParamPoly V × Nat :=
  signedPseudoRemParamAux 0 p q

theorem signedPseudoRemParam_len_lt {V : Type} (p q : ParamPoly V) (hq : q ≠ []) :
    (signedPseudoRemParam p q).1.length < q.length := by
  have haux : ∀ k p, (signedPseudoRemParamAux k p q).1.length < q.length := by
    intro k p
    induction hn : p.length using Nat.strong_induction_on generalizing k p with
    | ind n ih =>
        rw [signedPseudoRemParamAux]
        by_cases hlen : q.length ≤ p.length
        · have hcond : q ≠ [] ∧ q.length ≤ p.length := ⟨hq, hlen⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
          have hstep : (pseudoStepParam p q).length < n := by
            rw [pseudoStepParam_length hq hlen, ← hn]
            have := List.length_pos_of_ne_nil hq
            omega
          exact ih (pseudoStepParam p q).length hstep (k + 1) (pseudoStepParam p q) rfl
        · have hcond : ¬ (q ≠ [] ∧ q.length ≤ p.length) := fun h => hlen h.2
          rw [dite_eq_right_of_eq_false (eq_false hcond)]
          exact Nat.lt_of_not_ge hlen
  exact haux 0 p

theorem eval_signedPseudoRemParam_at_root {V : Type} (ν : V → ℝ) {z : ℝ} {p q : ParamPoly V}
    (hq : q ≠ []) (hroot : evalParam ν z q = 0) :
    evalParam ν z (signedPseudoRemParam p q).1 =
      ((q.getLast hq).eval ν) ^ (signedPseudoRemParam p q).2 * evalParam ν z p := by
  have hqR : (toRealPolyR (evalParamCoeffs ν q)).eval z = 0 := by
    rwa [toRealPolyR_eval, ← evalParam_eq_evalPolyRR]
  have haux : ∀ (k : Nat) (p : ParamPoly V),
      let r := signedPseudoRemParamAux k p q
      evalParam ν z r.1 = ((q.getLast hq).eval ν) ^ (r.2 - k) * evalParam ν z p ∧ k ≤ r.2 := by
    intro k p
    induction hn : p.length using Nat.strong_induction_on generalizing k p with
    | ind n ih =>
        rw [signedPseudoRemParamAux]
        by_cases hlen : q.length ≤ p.length
        · have hcond : q ≠ [] ∧ q.length ≤ p.length := ⟨hq, hlen⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
          have hstep : (pseudoStepParam p q).length < n := by
            rw [pseudoStepParam_length hq hlen, ← hn]
            have := List.length_pos_of_ne_nil hq
            omega
          obtain ⟨heval, hk⟩ := ih (pseudoStepParam p q).length hstep (k + 1) (pseudoStepParam p q) rfl
          have hstepEval : evalParam ν z (pseudoStepParam p q) =
              ((q.getLast hq).eval ν) * evalParam ν z p := by
            rw [evalParam_eq_evalPolyRR, ← toRealPolyR_eval, toRealPolyR_pseudoStepParam ν hq hlen]
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
              toRealPolyR_eval, ← evalParam_eq_evalPolyRR, hroot, mul_zero, sub_zero]
          have hsub : (signedPseudoRemParamAux (k + 1) (pseudoStepParam p q) q).2 - k =
              ((signedPseudoRemParamAux (k + 1) (pseudoStepParam p q) q).2 - (k + 1)) + 1 := by omega
          refine ⟨?_, by omega⟩
          rw [heval, hstepEval, hsub, pow_succ']
          ring
        · have hcond : ¬ (q ≠ [] ∧ q.length ≤ p.length) := fun h => hlen h.2
          rw [dite_eq_right_of_eq_false (eq_false hcond)]
          simp
  simpa [signedPseudoRemParam] using (haux 0 p).1

theorem sign_eval_signedPseudoRemParam_at_root {V : Type} (ν : V → ℝ) {z : ℝ} {p q : ParamPoly V}
    (hq : q ≠ []) (hlc : (q.getLast hq).eval ν ≠ 0) (hroot : evalParam ν z q = 0) :
    Sign3.ofReal (evalParam ν z p) =
      ((Sign3.ofReal ((q.getLast hq).eval ν)).pow (signedPseudoRemParam p q).2).mul
        (Sign3.ofReal (evalParam ν z (signedPseudoRemParam p q).1)) := by
  have hev := eval_signedPseudoRemParam_at_root ν (p := p) hq hroot
  have hs := congrArg Sign3.ofReal hev
  rw [Sign3.ofReal_mul, Sign3.ofReal_pow] at hs
  let k := (signedPseudoRemParam p q).2
  let s := (Sign3.ofReal ((q.getLast hq).eval ν)).pow k
  have hs0 : Sign3.ofReal ((q.getLast hq).eval ν) ≠ .zero :=
    mt (Sign3.ofReal_eq_zero_iff _).mp hlc
  have hsk0 : s ≠ .zero := Sign3.pow_ne_zero hs0 k
  have hs_eq : s.mul (Sign3.ofReal (evalParam ν z p)) =
      Sign3.ofReal (evalParam ν z (signedPseudoRemParam p q).1) := hs.symm
  calc
    Sign3.ofReal (evalParam ν z p)
      = Sign3.mul .pos (Sign3.ofReal (evalParam ν z p)) := (Sign3.mul_pos_left _).symm
    _ = Sign3.mul (Sign3.mul s s) (Sign3.ofReal (evalParam ν z p)) := by rw [Sign3.mul_self_of_ne_zero hsk0]
    _ = Sign3.mul s (Sign3.mul s (Sign3.ofReal (evalParam ν z p))) := Sign3.mul_assoc _ _ _
    _ = Sign3.mul s (Sign3.ofReal (evalParam ν z (signedPseudoRemParam p q).1)) := by rw [hs_eq]

/-! ## Leading-Coefficient Stratification (`stratifyPending`) & Parametric Cohen–Hörmander -/

structure ParamEntry (V : Type) where
  poly : ParamPoly V
  lcPos : Bool

def lcCond {V : Type} (e : ParamEntry V) (ν : V → ℝ) : Prop :=
  match e.poly.getLast? with
  | none => False
  | some lc => if e.lcPos then 0 < lc.eval ν else lc.eval ν < 0

theorem lcCond_ne_zero {V : Type} {e : ParamEntry V} {ν : V → ℝ} (hc : lcCond e ν)
    (hne : e.poly ≠ []) : (e.poly.getLast hne).eval ν ≠ 0 := by
  simp only [lcCond, List.getLast?_eq_getLast_of_ne_nil hne] at hc
  split at hc <;> linarith

theorem lcCond_pos_iff {V : Type} {e : ParamEntry V} {ν : V → ℝ} (hc : lcCond e ν)
    (hne : e.poly ≠ []) : 0 < (e.poly.getLast hne).eval ν ↔ e.lcPos = true := by
  simp only [lcCond, List.getLast?_eq_getLast_of_ne_nil hne] at hc
  cases hpos : e.lcPos <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hc ⊢
  · exact ⟨fun h => absurd h (not_lt.mpr hc.le), fun h => by simp at h⟩
  · exact ⟨fun _ => True.intro, fun _ => hc⟩

inductive SlotLoc where
  | const (s : Sign3)
  | active (pos : Nat)
  deriving DecidableEq, Repr

def SlotLoc.eval (row : List Sign3) : SlotLoc → Sign3
  | .const s => s
  | .active pos => row.getD pos .zero

def stratifyPending {V : Type} (baseLen : Nat) :
    List (ParamPoly V) → List (QFPolyFormula V × List (ParamEntry V) × List SlotLoc)
  | [] => [(.verum, [], [])]
  | [] :: rest =>
      (stratifyPending baseLen rest).map fun (g, act, locs) => (g, act, .const .zero :: locs)
  | [c] :: rest =>
      (signCondBranches c).flatMap fun (g, s) =>
        (stratifyPending baseLen rest).map fun (g', act, locs) =>
          (.conj g g', act, .const s :: locs)
  | (a :: b :: bs) :: rest =>
      let r : ParamPoly V := a :: b :: bs
      let lc := r.getLast (by simp)
      let br0 := (stratifyPending baseLen (r.dropLast :: rest)).map fun (g', act, locs) =>
        (.conj (.atom (.eq lc (.const 0))) g', act, locs)
      let brNeg := (stratifyPending (baseLen + 1) rest).map fun (g', act, locs) =>
        (.conj (.atom (.lt lc (.const 0))) g', ⟨r, false⟩ :: act, .active baseLen :: locs)
      let brPos := (stratifyPending (baseLen + 1) rest).map fun (g', act, locs) =>
        (.conj (.atom (.gt lc (.const 0))) g', ⟨r, true⟩ :: act, .active baseLen :: locs)
      br0 ++ brNeg ++ brPos
termination_by todo => (todo.map List.length).sum + todo.length
decreasing_by
  all_goals first | (simp; done) | (simp; omega)

private theorem stratifyPending_covers {V : Type} (ν : V → ℝ) :
    ∀ (baseLen : Nat) (todo : List (ParamPoly V)),
      ∃ br ∈ stratifyPending baseLen todo, br.1.sat ν := by
  intro baseLen todo
  induction hn : (todo.map List.length).sum + todo.length using Nat.strong_induction_on
      generalizing baseLen todo with
  | ind n ih =>
      cases todo with
      | nil =>
          exact ⟨(.verum, [], []), by simp [stratifyPending], QFPolyFormula.sat_verum ν⟩
      | cons hd tl =>
          cases hd with
          | nil =>
              have hlt : (tl.map List.length).sum + tl.length < n := by simp [← hn]
              obtain ⟨br, hbr, hsat⟩ := ih _ hlt baseLen tl rfl
              refine ⟨(br.1, br.2.1, .const .zero :: br.2.2), ?_, hsat⟩
              simp only [stratifyPending, List.mem_map]
              exact ⟨br, hbr, rfl⟩
          | cons a as =>
              cases as with
              | nil =>
                  have hlt : (tl.map List.length).sum + tl.length < n := by simp [← hn]; omega
                  obtain ⟨⟨g, s⟩, hgs, hgsSat⟩ := signCondBranches_covers ν a
                  obtain ⟨br, hbr, hbrSat⟩ := ih _ hlt baseLen tl rfl
                  refine ⟨(.conj g br.1, br.2.1, .const s :: br.2.2), ?_, ⟨hgsSat, hbrSat⟩⟩
                  simp only [stratifyPending, List.mem_flatMap, List.mem_map]
                  exact ⟨(g, s), hgs, br, hbr, rfl⟩
              | cons b bs =>
                  let r : ParamPoly V := a :: b :: bs
                  let lc := r.getLast (by simp)
                  rcases lt_trichotomy (lc.eval ν) 0 with hlt0 | heq0 | hgt0
                  · have hlt : (tl.map List.length).sum + tl.length < n := by
                      rw [← hn]; simp; first | done | omega
                    obtain ⟨br, hbr, hbrSat⟩ := ih _ hlt (baseLen + 1) tl rfl
                    refine ⟨(.conj (.atom (.lt lc (.const 0))) br.1,
                        ⟨r, false⟩ :: br.2.1, .active baseLen :: br.2.2), ?_,
                      ⟨by simp [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, hlt0], hbrSat⟩⟩
                    simp only [stratifyPending, List.mem_append, List.mem_map]
                    exact Or.inl (Or.inr ⟨br, hbr, rfl⟩)
                  · have hlt : ((r.dropLast :: tl).map List.length).sum + (r.dropLast :: tl).length < n := by
                      rw [← hn]; simp [r]
                    obtain ⟨br, hbr, hbrSat⟩ := ih _ hlt baseLen (r.dropLast :: tl) rfl
                    refine ⟨(.conj (.atom (.eq lc (.const 0))) br.1, br.2.1, br.2.2), ?_,
                      ⟨by simp [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, heq0], hbrSat⟩⟩
                    simp only [stratifyPending, List.mem_append, List.mem_map]
                    exact Or.inl (Or.inl ⟨br, hbr, rfl⟩)
                  · have hlt : (tl.map List.length).sum + tl.length < n := by
                      rw [← hn]; simp; first | done | omega
                    obtain ⟨br, hbr, hbrSat⟩ := ih _ hlt (baseLen + 1) tl rfl
                    refine ⟨(.conj (.atom (.gt lc (.const 0))) br.1,
                        ⟨r, true⟩ :: br.2.1, .active baseLen :: br.2.2), ?_,
                      ⟨by simp [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, hgt0], hbrSat⟩⟩
                    simp only [stratifyPending, List.mem_append, List.mem_map]
                    exact Or.inr ⟨br, hbr, rfl⟩

private theorem evalParam_dropLast_of_getLast_eq_zero {V : Type} (ν : V → ℝ) (z : ℝ)
    {r : ParamPoly V} (hr : r ≠ []) (hlc : (r.getLast hr).eval ν = 0) :
    evalParam ν z r.dropLast = evalParam ν z r := by
  rw [evalParam_eq_evalPolyRR, evalParam_eq_evalPolyRR, ← toRealPolyR_eval, ← toRealPolyR_eval]
  conv_rhs => rw [← List.dropLast_append_getLast hr]
  rw [toRealPolyR_evalParamCoeffs_append_singleton]
  simp [hlc]

private theorem stratifyPending_spec {V : Type} (ν : V → ℝ) :
    ∀ (baseLen : Nat) (todo : List (ParamPoly V))
      {br : QFPolyFormula V × List (ParamEntry V) × List SlotLoc},
      br ∈ stratifyPending baseLen todo →
      br.2.2.length = todo.length ∧
      (∀ e ∈ br.2.1, 2 ≤ e.poly.length ∧ e.poly.length ≤ maxPolyLen todo) ∧
      (br.1.sat ν →
        (∀ e ∈ br.2.1, lcCond e ν) ∧
        ∀ (prefixPolys suffixPolys : List (List ℝ)),
          prefixPolys.length = baseLen →
          ∀ k (hk : k < todo.length), ∀ z : ℝ,
            let row := (prefixPolys ++ br.2.1.map (fun e => evalParamCoeffs ν e.poly) ++ suffixPolys).map
              (fun f => Sign3.ofReal (evalPolyRR z f))
            (br.2.2.getD k (.const .zero)).eval row = Sign3.ofReal (evalParam ν z todo[k])) := by
  intro baseLen todo
  induction hn : (todo.map List.length).sum + todo.length using Nat.strong_induction_on
      generalizing baseLen todo with
  | ind n ih =>
      intro br hbr
      cases todo with
      | nil =>
          simp only [stratifyPending, List.mem_singleton] at hbr
          subst br
          refine ⟨rfl, fun _ h => by simp at h, fun _ => ⟨fun _ h => by simp at h, fun _ _ _ k hk => by simp at hk⟩⟩
      | cons hd tl =>
          cases hd with
          | nil =>
              have hlt : (tl.map List.length).sum + tl.length < n := by simp [← hn]
              simp only [stratifyPending, List.mem_map] at hbr
              obtain ⟨br', hbr', rfl⟩ := hbr
              obtain ⟨hlen, hact, hsound⟩ := ih _ hlt baseLen tl rfl hbr'
              refine ⟨by simp [hlen], fun e he => ?_, fun hsat => ?_⟩
              · have he' := hact e he
                refine ⟨he'.1, he'.2.trans (maxPolyLen_le_of_forall fun p hp =>
                  length_le_maxPolyLen_of_mem (List.mem_cons_of_mem _ hp))⟩
              · obtain ⟨hlc, hrow⟩ := hsound hsat
                refine ⟨hlc, fun prefixPolys suffixPolys hpre k hk z => ?_⟩
                cases k with
                | zero => simp [SlotLoc.eval]
                | succ k' =>
                    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
                    simpa using hrow prefixPolys suffixPolys hpre k' hk z
          | cons a as =>
              cases as with
              | nil =>
                  have hlt : (tl.map List.length).sum + tl.length < n := by simp [← hn]; omega
                  simp only [stratifyPending, List.mem_flatMap, List.mem_map] at hbr
                  obtain ⟨⟨g, s⟩, hgs, br', hbr', rfl⟩ := hbr
                  obtain ⟨hlen, hact, hsound⟩ := ih _ hlt baseLen tl rfl hbr'
                  refine ⟨by simp [hlen], fun e he => ?_, fun hsat => ?_⟩
                  · have he' := hact e he
                    refine ⟨he'.1, he'.2.trans (maxPolyLen_le_of_forall fun p hp =>
                      length_le_maxPolyLen_of_mem (List.mem_cons_of_mem _ hp))⟩
                  · rcases hsat with ⟨hgSat, hbrSat⟩
                    obtain ⟨hlc, hrow⟩ := hsound hbrSat
                    refine ⟨hlc, fun prefixPolys suffixPolys hpre k hk z => ?_⟩
                    cases k with
                    | zero =>
                        have hsEq := signCondBranches_sound ν a hgs hgSat
                        simp [SlotLoc.eval, evalParam, hsEq]
                    | succ k' =>
                        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
                        simpa using hrow prefixPolys suffixPolys hpre k' hk z
              | cons b bs =>
                  let r : ParamPoly V := a :: b :: bs
                  have hr2 : 2 ≤ r.length := by simp [r]
                  have hrne : r ≠ [] := by simp [r]
                  let lc := r.getLast hrne
                  simp only [stratifyPending, List.mem_append, List.mem_map] at hbr
                  rcases hbr with (⟨br', hbr', rfl⟩ | ⟨br', hbr', rfl⟩) | ⟨br', hbr', rfl⟩
                  · have hlt : ((r.dropLast :: tl).map List.length).sum + (r.dropLast :: tl).length < n := by
                      rw [← hn]; simp [r]
                    obtain ⟨hlen, hact, hsound⟩ := ih _ hlt baseLen (r.dropLast :: tl) rfl hbr'
                    refine ⟨by simp [hlen], fun e he => ?_, fun hsat => ?_⟩
                    · obtain ⟨h2, hle⟩ := hact e he
                      refine ⟨h2, hle.trans (maxPolyLen_le_of_forall fun p hp => ?_)⟩
                      rcases List.mem_cons.mp hp with rfl | hp
                      · have hle' : r.dropLast.length ≤ r.length := by simp
                        exact hle'.trans (length_le_maxPolyLen_of_mem (by simp [r]))
                      · exact length_le_maxPolyLen_of_mem (List.mem_cons_of_mem _ hp)
                    · rcases hsat with ⟨hlc0, hbrSat⟩
                      have hlc0' : (r.getLast hrne).eval ν = 0 := by
                        simpa [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, r] using hlc0
                      obtain ⟨hlc, hrow⟩ := hsound hbrSat
                      refine ⟨hlc, fun prefixPolys suffixPolys hpre k hk z => ?_⟩
                      have hrw := hrow prefixPolys suffixPolys hpre k hk z
                      cases k with
                      | zero =>
                          dsimp only
                          simp only [List.getElem_cons_zero] at hrw ⊢
                          rw [← evalParam_dropLast_of_getLast_eq_zero ν z hrne hlc0']
                          exact hrw
                      | succ _ => exact hrw
                  · have hlt : (tl.map List.length).sum + tl.length < n := by rw [← hn]; simp; omega
                    obtain ⟨hlen, hact, hsound⟩ := ih _ hlt (baseLen + 1) tl rfl hbr'
                    refine ⟨by simp [hlen], fun e he => ?_, fun hsat => ?_⟩
                    · rcases List.mem_cons.mp he with rfl | he
                      · exact ⟨hr2, length_le_maxPolyLen_of_mem (by simp)⟩
                      · obtain ⟨h2, hle⟩ := hact e he
                        exact ⟨h2, hle.trans (maxPolyLen_le_of_forall fun p hp =>
                          length_le_maxPolyLen_of_mem (List.mem_cons_of_mem _ hp))⟩
                    · rcases hsat with ⟨hlcLt, hbrSat⟩
                      have hlcLt' : (r.getLast hrne).eval ν < 0 := by
                        simpa [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, r] using hlcLt
                      obtain ⟨hlc, hrow⟩ := hsound hbrSat
                      constructor
                      · intro e he
                        rcases List.mem_cons.mp he with rfl | he
                        · simp only [lcCond, Bool.false_eq_true, ↓reduceIte]
                          exact hlcLt'
                        · exact hlc e he
                      · intro prefixPolys suffixPolys hpre k hk z
                        cases k with
                        | zero =>
                            have hget? : ((prefixPolys ++ (⟨r, false⟩ :: br'.2.1).map (fun e => evalParamCoeffs ν e.poly) ++
                                suffixPolys).map (fun f => Sign3.ofReal (evalPolyRR z f)))[baseLen]? =
                                some (Sign3.ofReal (evalPolyRR z (evalParamCoeffs ν r))) := by
                              rw [List.getElem?_map, List.append_assoc, List.getElem?_append_right (by omega),
                                hpre, Nat.sub_self]
                              rfl
                            have hslot : (SlotLoc.active baseLen :: br'.2.2).getD 0 (.const .zero) = .active baseLen := rfl
                            rw [hslot]
                            dsimp only [SlotLoc.eval]
                            rw [List.getD_eq_getElem?_getD]
                            dsimp only [r] at hget?
                            rw [hget?, Option.getD_some, evalParam_eq_evalPolyRR]
                            rfl
                        | succ k' =>
                            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
                            have hrow' := hrow (prefixPolys ++ [evalParamCoeffs ν r]) suffixPolys
                              (by simp [hpre]) k' hk z
                            simpa [List.append_assoc] using hrow'
                  · have hlt : (tl.map List.length).sum + tl.length < n := by rw [← hn]; simp; omega
                    obtain ⟨hlen, hact, hsound⟩ := ih _ hlt (baseLen + 1) tl rfl hbr'
                    refine ⟨by simp [hlen], fun e he => ?_, fun hsat => ?_⟩
                    · rcases List.mem_cons.mp he with rfl | he
                      · exact ⟨hr2, length_le_maxPolyLen_of_mem (by simp)⟩
                      · obtain ⟨h2, hle⟩ := hact e he
                        exact ⟨h2, hle.trans (maxPolyLen_le_of_forall fun p hp =>
                          length_le_maxPolyLen_of_mem (List.mem_cons_of_mem _ hp))⟩
                    · rcases hsat with ⟨hlcGt, hbrSat⟩
                      have hlcGt' : 0 < (r.getLast hrne).eval ν := by
                        simpa [QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, r] using hlcGt
                      obtain ⟨hlc, hrow⟩ := hsound hbrSat
                      constructor
                      · intro e he
                        rcases List.mem_cons.mp he with rfl | he
                        · simp only [lcCond, ↓reduceIte]
                          exact hlcGt'
                        · exact hlc e he
                      · intro prefixPolys suffixPolys hpre k hk z
                        cases k with
                        | zero =>
                            have hget? : ((prefixPolys ++ (⟨r, true⟩ :: br'.2.1).map (fun e => evalParamCoeffs ν e.poly) ++
                                suffixPolys).map (fun f => Sign3.ofReal (evalPolyRR z f)))[baseLen]? =
                                some (Sign3.ofReal (evalPolyRR z (evalParamCoeffs ν r))) := by
                              rw [List.getElem?_map, List.append_assoc, List.getElem?_append_right (by omega),
                                hpre, Nat.sub_self]
                              rfl
                            have hslot : (SlotLoc.active baseLen :: br'.2.2).getD 0 (.const .zero) = .active baseLen := rfl
                            rw [hslot]
                            dsimp only [SlotLoc.eval]
                            rw [List.getD_eq_getElem?_getD]
                            dsimp only [r] at hget?
                            rw [hget?, Option.getD_some, evalParam_eq_evalPolyRR]
                            rfl
                        | succ k' =>
                            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
                            have hrow' := hrow (prefixPolys ++ [evalParamCoeffs ν r]) suffixPolys
                              (by simp [hpre]) k' hk z
                            simpa [List.append_assoc] using hrow'

private theorem countPolyLen_eraseIdx_eq' {α : Type*} (m : Nat) (L : List (List α)) {idx : Nat}
    (hidx : idx < L.length) (hlen : L[idx].length = m) :
    countPolyLen m (L.eraseIdx idx) + 1 = countPolyLen m L := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons a as ih =>
      cases idx with
      | zero =>
          simp only [List.getElem_cons_zero] at hlen
          simp only [List.eraseIdx_zero, List.tail_cons, countPolyLen, List.filter_cons, hlen,
            beq_self_eq_true, ↓reduceIte, List.length_cons]
      | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
          simp only [List.getElem_cons_succ] at hlen
          have ih' := ih hidx hlen
          simp only [List.eraseIdx_cons_succ, countPolyLen, List.filter_cons] at ih' ⊢
          by_cases ha : a.length == m
          · simp only [ha, ↓reduceIte, List.length_cons] at ih' ⊢; omega
          · simp only [ha, Bool.false_eq_true, ↓reduceIte] at ih' ⊢; exact ih'

private theorem countPolyLen_append' {α : Type*} (m : Nat) (xs ys : List (List α)) :
    countPolyLen m (xs ++ ys) = countPolyLen m xs + countPolyLen m ys := by
  simp [countPolyLen, List.filter_append]

private theorem countPolyLen_eq_zero_of_lt' {α : Type*} {m : Nat} {xs : List (List α)}
    (h : ∀ p ∈ xs, p.length < m) : countPolyLen m xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      have hlt : a.length < m := h a (by simp)
      have hne : (a.length == m) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
      simp only [countPolyLen, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem map_eraseIdx_param {α β : Type*} (f : α → β) :
    ∀ (xs : List α) (i : Nat), (xs.eraseIdx i).map f = (xs.map f).eraseIdx i
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: as, i + 1 => by simp [map_eraseIdx_param f as i]

def maxActiveLen {V : Type} (Active : List (ParamEntry V)) : Nat :=
  maxPolyLen (Active.map ParamEntry.poly)

def countActiveMax {V : Type} (Active : List (ParamEntry V)) : Nat :=
  countPolyLen (maxActiveLen Active) (Active.map ParamEntry.poly)

def pickMaxLenEntryAux {V : Type} (m idx : Nat) : List (ParamEntry V) → Option (Nat × ParamEntry V)
  | [] => none
  | e :: es => if e.poly.length == m then some (idx, e) else pickMaxLenEntryAux m (idx + 1) es

def pickMaxLenEntry {V : Type} (Active : List (ParamEntry V)) :
    Nat × ParamEntry V × List (ParamEntry V) :=
  let m := maxActiveLen Active
  match pickMaxLenEntryAux m 0 Active with
  | some (idx, e) => (idx, e, Active.eraseIdx idx)
  | none => (0, ⟨[], true⟩, Active)

private theorem pickMaxLenEntryAux_some {V : Type} {m idx k : Nat} {L : List (ParamEntry V)} {e : ParamEntry V}
    (h : pickMaxLenEntryAux m idx L = some (k, e)) :
    idx ≤ k ∧ L[k - idx]? = some e ∧ e.poly.length = m := by
  induction L generalizing idx with
  | nil => simp [pickMaxLenEntryAux] at h
  | cons a as ih =>
      simp only [pickMaxLenEntryAux] at h
      by_cases ha : a.poly.length == m
      · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨le_rfl, by simp, beq_iff_eq.mp ha⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hle, hget, hlen⟩ := ih h
        refine ⟨by omega, ?_, hlen⟩
        have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget

private theorem pickMaxLenEntryAux_ne_none {V : Type} {m idx : Nat} {L : List (ParamEntry V)}
    (h : ∃ e ∈ L, e.poly.length = m) : pickMaxLenEntryAux m idx L ≠ none := by
  induction L generalizing idx with
  | nil => obtain ⟨e, he, _⟩ := h; simp at he
  | cons a as ih =>
      simp only [pickMaxLenEntryAux]
      by_cases ha : a.poly.length == m
      · simp [ha]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        apply ih
        obtain ⟨e, he, helen⟩ := h
        rcases List.mem_cons.mp he with rfl | he
        · simp [helen] at ha
        · exact ⟨e, he, helen⟩

theorem pickMaxLenEntry_spec {V : Type} {Active : List (ParamEntry V)} (hne : Active ≠ []) :
    let res := pickMaxLenEntry Active
    ∃ (hidx : res.1 < Active.length),
      res.2.1 = Active[res.1] ∧
      res.2.1.poly.length = maxActiveLen Active ∧
      res.2.2 = Active.eraseIdx res.1 := by
  have hmapNe : Active.map ParamEntry.poly ≠ [] := by simp [hne]
  obtain ⟨p, hp, hplen⟩ := exists_mem_length_eq_maxPolyLen hmapNe
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  have hneAux := pickMaxLenEntryAux_ne_none (idx := 0) ⟨e, he, hplen⟩
  cases h : pickMaxLenEntryAux (maxActiveLen Active) 0 Active with
  | none => exact (hneAux h).elim
  | some ke =>
      obtain ⟨idx, e'⟩ := ke
      obtain ⟨_, hget, hlen⟩ := pickMaxLenEntryAux_some h
      simp only [Nat.sub_zero] at hget
      obtain ⟨hk, hget'⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [pickMaxLenEntry, h]
      exact ⟨hk, hget'.symm, hlen, trivial⟩

def evalPAtRootParam {V : Type} (S : List (ParamEntry V)) (locs : List SlotLoc)
    (rems : List (ParamPoly V × Nat)) (j : Nat) (row : List Sign3) : Sign3 :=
  match S[j]?, locs[j]?, rems[j]? with
  | some gEntry, some loc, some rem =>
      let lcSign := if gEntry.lcPos then Sign3.pos else Sign3.neg
      (lcSign.pow rem.2).mul (loc.eval row)
  | _, _, _ => .zero

private theorem extra_rems_maxLen_lt {V : Type} {m : Nat} (hm2 : 2 ≤ m) {pEntry : ParamEntry V}
    (hp_len : pEntry.poly.length = m) {Q : List (ParamEntry V)}
    (hQ_le : ∀ q ∈ Q, q.poly.length ≤ m) :
    let dp := derivParam pEntry.poly
    let dpList : List (ParamEntry V) := if 2 ≤ dp.length then [⟨dp, pEntry.lcPos⟩] else []
    let S := Q ++ dpList
    let rems := S.map (fun sEntry =>
      if 2 ≤ sEntry.poly.length then signedPseudoRemParam pEntry.poly sEntry.poly else ([], 0))
    ∀ r ∈ rems.map Prod.fst, r.length < m := by
  intro dp dpList S rems r hr
  simp only [rems, List.mem_map] at hr
  obtain ⟨rem, hremMem, rfl⟩ := hr
  obtain ⟨sEntry, hsEntry, hrem⟩ := hremMem
  rw [← hrem]
  by_cases hs2 : 2 ≤ sEntry.poly.length
  · simp only [hs2, ↓reduceIte]
    have hsne : sEntry.poly ≠ [] := by intro h; simp [h] at hs2
    have hlt := signedPseudoRemParam_len_lt pEntry.poly sEntry.poly hsne
    rcases List.mem_append.mp hsEntry with hq | hdp
    · exact hlt.trans_le (hQ_le sEntry hq)
    · dsimp only [dpList] at hdp
      split at hdp
      · simp only [List.mem_singleton] at hdp
        have hsEq : sEntry.poly = dp := congrArg ParamEntry.poly hdp
        have hdp_lt : dp.length < m := by simp [dp, derivParam_length, hp_len]; omega
        rw [← hsEq] at hdp_lt
        exact hlt.trans hdp_lt
      · simp at hdp
  · simp only [hs2, ↓reduceIte]
    simpa using Nat.lt_of_lt_of_le (by decide : 0 < 2) hm2

def hormanderActive {V : Type} (Active : List (ParamEntry V)) : List (QFPolyFormula V × SignTable) :=
  if hnil : Active = [] then
    [(.verum, [[]])]
  else
    let m := maxActiveLen Active
    if hm : m < 2 then
      [(.verum, [List.replicate Active.length .zero])]
    else
      let pick := pickMaxLenEntry Active
      let idx := pick.1
      let pEntry := pick.2.1
      let Q := pick.2.2
      let dp := derivParam pEntry.poly
      let dpList : List (ParamEntry V) := if 2 ≤ dp.length then [⟨dp, pEntry.lcPos⟩] else []
      let S := Q ++ dpList
      let rems := S.map (fun sEntry =>
        if 2 ≤ sEntry.poly.length then signedPseudoRemParam pEntry.poly sEntry.poly else ([], 0))
      let strata := stratifyPending S.length (rems.map Prod.fst)
      strata.attach.flatMap fun ⟨(gStratum, extraActive, locs), _⟩ =>
        let L' := S ++ extraActive
        let recBranches := hormanderActive L'
        let degPEven := decide (Even (pEntry.poly.length - 1))
        let projQ (row : List Sign3) : List Sign3 := row.take Q.length
        let projDp (row : List Sign3) : Sign3 :=
          if 2 ≤ dp.length then row.getD Q.length .zero
          else if pEntry.lcPos then .pos else .neg
        let projS (row : List Sign3) : List Sign3 := row.take S.length
        let evalP (j : Nat) (row : List Sign3) : Sign3 := evalPAtRootParam S locs rems j row
        recBranches.map fun (gRec, tbl') =>
          (.conj gStratum gRec,
            splitInsertTable idx degPEven pEntry.lcPos projQ projDp projS evalP tbl')
termination_by (maxActiveLen Active, countActiveMax Active)
decreasing_by
  have hspec := pickMaxLenEntry_spec hnil
  set pick := pickMaxLenEntry Active
  set m := maxActiveLen Active
  have hidx : pick.1 < Active.length := hspec.1
  have hp_eq : pick.2.1 = Active[pick.1] := hspec.2.1
  have hp_len : pick.2.1.poly.length = m := hspec.2.2.1
  have hQ_eq : pick.2.2 = Active.eraseIdx pick.1 := hspec.2.2.2
  have hm2 : 2 ≤ m := Nat.le_of_not_lt hm
  set dp := derivParam pick.2.1.poly
  set dpList : List (ParamEntry V) := if 2 ≤ dp.length then [⟨dp, pick.2.1.lcPos⟩] else []
  set S := pick.2.2 ++ dpList
  set rems := S.map (fun sEntry =>
    if 2 ≤ sEntry.poly.length then signedPseudoRemParam pick.2.1.poly sEntry.poly else ([], 0))
  have hdp_lt : dp.length < m := by
    simp only [dp, derivParam_length, hp_len]; omega
  have hQ_le : ∀ q ∈ pick.2.2, q.poly.length ≤ m := fun q hq => by
    rw [hQ_eq] at hq
    exact length_le_maxPolyLen_of_mem (List.mem_map_of_mem (List.mem_of_mem_eraseIdx hq))
  have hrems_lt : ∀ r ∈ rems.map Prod.fst, r.length < m :=
    extra_rems_maxLen_lt hm2 hp_len hQ_le
  have hbr := (stratifyPending_spec (fun _ => (0 : ℝ)) S.length (rems.map Prod.fst)
    (by assumption)).2.1
  set extraPolys : List (ParamPoly V) := (dpList ++ extraActive).map ParamEntry.poly
  have hextra_lt : ∀ r ∈ extraPolys, r.length < m := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp he with hdp | hex
    · dsimp only [dpList] at hdp
      split at hdp
      · simp only [List.mem_singleton] at hdp; rw [hdp]; exact hdp_lt
      · simp at hdp
    · have hrems_le : ∀ r ∈ rems.map Prod.fst, r.length ≤ m - 1 :=
        fun r hr => Nat.le_sub_one_of_lt (hrems_lt r hr)
      exact Nat.lt_of_le_of_lt ((hbr e hex).2.trans (maxPolyLen_le_of_forall hrems_le)) (by omega)
  have hL'_le : maxActiveLen (S ++ extraActive) ≤ m := by
    dsimp only [maxActiveLen, S]
    rw [List.append_assoc, List.map_append]
    apply maxPolyLen_le_of_forall
    intro r hr
    rcases List.mem_append.mp hr with hq | hex
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
      exact hQ_le q hq'
    · exact (hextra_lt r hex).le
  change Prod.Lex (· < ·) (· < ·)
    (maxActiveLen (S ++ extraActive), countActiveMax (S ++ extraActive))
    (m, countActiveMax Active)
  by_cases hlt : maxActiveLen (S ++ extraActive) < m
  · exact Prod.Lex.left _ _ hlt
  · have heq : maxActiveLen (S ++ extraActive) = m := Nat.le_antisymm hL'_le (Nat.le_of_not_lt hlt)
    have hcnt : countPolyLen m ((S ++ extraActive).map ParamEntry.poly) <
        countPolyLen m (Active.map ParamEntry.poly) := by
      dsimp only [S]
      rw [List.append_assoc, List.map_append, List.map_append]
      rw [show dpList.map ParamEntry.poly ++ extraActive.map ParamEntry.poly = extraPolys from
        (List.map_append ..).symm]
      rw [countPolyLen_append', countPolyLen_eq_zero_of_lt' hextra_lt, Nat.add_zero,
        hQ_eq, map_eraseIdx_param]
      have hidxMap : pick.1 < (Active.map ParamEntry.poly).length := by simpa using hidx
      have hlenMap : (Active.map ParamEntry.poly)[pick.1].length = m := by
        simp [← hp_eq, hp_len]
      have hc := countPolyLen_eraseIdx_eq' m (Active.map ParamEntry.poly) hidxMap hlenMap
      omega
    dsimp only [countActiveMax]
    rw [heq]
    exact Prod.Lex.right m hcnt

private theorem hormanderActive_covers {V : Type} (ν : V → ℝ) :
    ∀ (Active : List (ParamEntry V)),
      (∀ e ∈ Active, 2 ≤ e.poly.length ∧ lcCond e ν) →
      ∃ br ∈ hormanderActive Active, br.1.sat ν := by
  intro Active
  induction hn : (maxActiveLen Active, countActiveMax Active) using
      WellFounded.induction (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf generalizing Active with
  | h pair ih =>
      intro hAct
      by_cases hnil : Active = []
      · subst Active
        simp only [hormanderActive, ↓reduceDIte]
        exact ⟨(.verum, [[]]), by simp, QFPolyFormula.sat_verum ν⟩
      · have hm2 : ¬ maxActiveLen Active < 2 := by
          rcases Active with _ | ⟨e0, tail0⟩
          · exact (hnil rfl).elim
          · have h2 := (hAct e0 (by simp)).1
            have hle := length_le_maxPolyLen_of_mem
              (List.mem_map_of_mem (f := ParamEntry.poly) (show e0 ∈ e0 :: tail0 from by simp))
            exact Nat.not_lt.mpr (h2.trans hle)
        have hspec := pickMaxLenEntry_spec hnil
        set pick := pickMaxLenEntry Active
        set idx := pick.1
        set pEntry := pick.2.1
        set Q := pick.2.2
        have hidx : idx < Active.length := hspec.1
        have hp_eq : pEntry = Active[idx] := hspec.2.1
        have hp_mem : pEntry ∈ Active := by rw [hp_eq]; exact List.getElem_mem hidx
        have hp_len : pEntry.poly.length = maxActiveLen Active := hspec.2.2.1
        have hQ_eq : Q = Active.eraseIdx idx := hspec.2.2.2
        have hp_prop := hAct pEntry hp_mem
        have hp2 : 2 ≤ pEntry.poly.length := hp_prop.1
        have hQ_prop : ∀ q ∈ Q, 2 ≤ q.poly.length ∧ lcCond q ν := fun q hq => by
          rw [hQ_eq] at hq
          exact hAct q (List.mem_of_mem_eraseIdx hq)
        set dp := derivParam pEntry.poly
        set dpList : List (ParamEntry V) := if 2 ≤ dp.length then [⟨dp, pEntry.lcPos⟩] else []
        set S := Q ++ dpList
        set rems := S.map (fun sEntry =>
          if 2 ≤ sEntry.poly.length then signedPseudoRemParam pEntry.poly sEntry.poly else ([], 0))
        obtain ⟨⟨gStratum, extraActive, locs⟩, hStratumMem, hStratumSat⟩ :=
          stratifyPending_covers ν S.length (rems.map Prod.fst)
        have hStratSpec := stratifyPending_spec ν S.length (rems.map Prod.fst) hStratumMem
        obtain ⟨hlcExtra, _⟩ := hStratSpec.2.2 hStratumSat
        have hS_prop : ∀ s ∈ S, 2 ≤ s.poly.length ∧ lcCond s ν := by
          intro s hs
          rcases List.mem_append.mp hs with hq | hdp
          · exact hQ_prop s hq
          · dsimp only [dpList] at hdp
            split at hdp
            · next hdp2 =>
                simp only [List.mem_singleton] at hdp
                subst s
                refine ⟨hdp2, ?_⟩
                have hp3 : 3 ≤ pEntry.poly.length := by
                  have : dp.length = pEntry.poly.length - 1 := derivParam_length pEntry.poly
                  omega
                have hpne : pEntry.poly ≠ [] := by intro h; simp [h] at hp2
                have hdpne : dp ≠ [] := by intro h; simp [h] at hdp2
                have hgl := derivParam_getLast_eval ν hp3
                change (dp.getLast hdpne).eval ν = ((pEntry.poly.length - 1 : Nat) : ℝ) * (pEntry.poly.getLast hpne).eval ν at hgl
                have hdegpos : (0 : ℝ) < ((pEntry.poly.length - 1 : Nat) : ℝ) := by
                  exact_mod_cast (by omega : 0 < pEntry.poly.length - 1)
                simp only [lcCond, List.getLast?_eq_getLast_of_ne_nil hdpne]
                have hplc := hp_prop.2
                simp only [lcCond, List.getLast?_eq_getLast_of_ne_nil hpne] at hplc
                split at hplc <;> rename_i hpos
                · simp only [hpos, ↓reduceIte]
                  rw [hgl]
                  exact mul_pos hdegpos hplc
                · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
                  rw [hgl]
                  exact mul_neg_of_pos_of_neg hdegpos hplc
            · simp at hdp
        have hL'_prop : ∀ e ∈ S ++ extraActive, 2 ≤ e.poly.length ∧ lcCond e ν := by
          intro e he
          rcases List.mem_append.mp he with hs | hex
          · exact hS_prop e hs
          · exact ⟨(hStratSpec.2.1 e hex).1, hlcExtra e hex⟩
        have hdec : Prod.Lex (· < ·) (· < ·)
            (maxActiveLen (S ++ extraActive), countActiveMax (S ++ extraActive)) pair := by
          rw [← hn]
          have hdp_lt : dp.length < maxActiveLen Active := by
            simp only [dp, derivParam_length, hp_len]; omega
          have hQ_le : ∀ q ∈ Q, q.poly.length ≤ maxActiveLen Active := fun q hq => by
            rw [hQ_eq] at hq
            exact length_le_maxPolyLen_of_mem (List.mem_map_of_mem (List.mem_of_mem_eraseIdx hq))
          have hrems_lt : ∀ r ∈ rems.map Prod.fst, r.length < maxActiveLen Active :=
            extra_rems_maxLen_lt (Nat.le_of_not_lt hm2) hp_len hQ_le
          set extraPolys : List (ParamPoly V) := (dpList ++ extraActive).map ParamEntry.poly
          have hextra_lt : ∀ r ∈ extraPolys, r.length < maxActiveLen Active := by
            intro r hr
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
            rcases List.mem_append.mp he with hdp | hex
            · dsimp only [dpList] at hdp
              split at hdp
              · simp only [List.mem_singleton] at hdp; rw [hdp]; exact hdp_lt
              · simp at hdp
            · have hrems_le : ∀ r ∈ rems.map Prod.fst, r.length ≤ maxActiveLen Active - 1 :=
                fun r hr => Nat.le_sub_one_of_lt (hrems_lt r hr)
              have hm_pos : 0 < maxActiveLen Active := lt_of_lt_of_le (by omega) (Nat.le_of_not_lt hm2)
              exact Nat.lt_of_le_of_lt ((hStratSpec.2.1 e hex).2.trans (maxPolyLen_le_of_forall hrems_le))
                (by omega)
          have hL'_le : maxActiveLen (S ++ extraActive) ≤ maxActiveLen Active := by
            dsimp only [maxActiveLen, S]
            rw [List.append_assoc, List.map_append]
            apply maxPolyLen_le_of_forall
            intro r hr
            rcases List.mem_append.mp hr with hq | hex
            · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
              exact hQ_le q hq'
            · exact (hextra_lt r hex).le
          by_cases hlt : maxActiveLen (S ++ extraActive) < maxActiveLen Active
          · exact Prod.Lex.left _ _ hlt
          · have heq : maxActiveLen (S ++ extraActive) = maxActiveLen Active :=
              Nat.le_antisymm hL'_le (Nat.le_of_not_lt hlt)
            have hcnt : countPolyLen (maxActiveLen Active) ((S ++ extraActive).map ParamEntry.poly) <
                countPolyLen (maxActiveLen Active) (Active.map ParamEntry.poly) := by
              dsimp only [S]
              rw [List.append_assoc, List.map_append, List.map_append]
              rw [show dpList.map ParamEntry.poly ++ extraActive.map ParamEntry.poly = extraPolys from
                (List.map_append ..).symm]
              rw [countPolyLen_append', countPolyLen_eq_zero_of_lt' hextra_lt, Nat.add_zero,
                hQ_eq, map_eraseIdx_param]
              have hidxMap : idx < (Active.map ParamEntry.poly).length := by simpa using hidx
              have hlenMap : (Active.map ParamEntry.poly)[idx].length = maxActiveLen Active := by
                simp [← hp_eq, hp_len]
              have hc := countPolyLen_eraseIdx_eq' (maxActiveLen Active)
                (Active.map ParamEntry.poly) hidxMap hlenMap
              omega
            dsimp only [countActiveMax]
            rw [heq]
            exact Prod.Lex.right (maxActiveLen Active) hcnt
        obtain ⟨⟨gRec, tbl'⟩, hRecMem, hRecSat⟩ := ih _ hdec (S ++ extraActive) rfl hL'_prop
        refine ⟨(.conj gStratum gRec,
            splitInsertTable idx (decide (Even (pEntry.poly.length - 1))) pEntry.lcPos
              (fun row => row.take Q.length)
              (fun row => if 2 ≤ dp.length then row.getD Q.length .zero
                else if pEntry.lcPos then .pos else .neg)
              (fun row => row.take S.length)
              (fun j row => evalPAtRootParam S locs rems j row) tbl'),
          ?_, ⟨hStratumSat, hRecSat⟩⟩
        conv in hormanderActive Active => rw [hormanderActive]
        simp only [hnil, ↓reduceDIte, hm2, List.mem_flatMap, List.mem_attach, true_and,
          Subtype.exists, List.mem_map]
        exact ⟨⟨gStratum, extraActive, locs⟩, hStratumMem, (gRec, tbl'), hRecMem, rfl⟩

private theorem evalParamCoeffs_getLast {V : Type} (ν : V → ℝ) {p : ParamPoly V} (hne : p ≠ []) :
    (evalParamCoeffs ν p).getLast (by simp [evalParamCoeffs, hne]) = (p.getLast hne).eval ν := by
  induction p with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
      cases as with
      | nil => simp [evalParamCoeffs]
      | cons b bs =>
          have hne' : b :: bs ≠ [] := by simp
          simp only [evalParamCoeffs, List.map_cons]
          rw [List.getLast_cons hne', List.getLast_cons (by simp)]
          exact ih hne'

private theorem hormanderActive_valid {V : Type} (ν : V → ℝ) :
    ∀ (Active : List (ParamEntry V)),
      (∀ e ∈ Active, 2 ≤ e.poly.length ∧ lcCond e ν) →
      ∀ br ∈ hormanderActive Active,
        br.1.sat ν → ValidSignTableR (Active.map (fun e => evalParamCoeffs ν e.poly)) br.2 := by
  intro Active
  induction hn : (maxActiveLen Active, countActiveMax Active) using
      WellFounded.induction (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf generalizing Active with
  | h pair ih =>
      intro hAct br hbrMem hbrSat
      by_cases hnil : Active = []
      · subst Active
        simp only [hormanderActive, ↓reduceDIte, List.mem_singleton] at hbrMem
        subst br
        exact ⟨[], List.Pairwise.nil, rfl, fun c hc _ _ => by
          have hc0 : c = 0 := by simp at hc; exact hc
          subst c; rfl⟩
      · have hm2 : ¬ maxActiveLen Active < 2 := by
          rcases Active with _ | ⟨e0, tail0⟩
          · exact (hnil rfl).elim
          · have h2 := (hAct e0 (by simp)).1
            have hle := length_le_maxPolyLen_of_mem
              (List.mem_map_of_mem (f := ParamEntry.poly) (show e0 ∈ e0 :: tail0 from by simp))
            exact Nat.not_lt.mpr (h2.trans hle)
        conv at hbrMem in hormanderActive Active => rw [hormanderActive]
        simp only [hnil, ↓reduceDIte, hm2, List.mem_flatMap, List.mem_attach, true_and,
          Subtype.exists, List.mem_map] at hbrMem
        obtain ⟨⟨gStratum, extraActive, locs⟩, hStratumMem, ⟨gRec, tbl'⟩, hRecMem, rfl⟩ := hbrMem
        rcases hbrSat with ⟨hStratumSat, hRecSat⟩
        have hspec := pickMaxLenEntry_spec hnil
        set pick := pickMaxLenEntry Active
        set idx := pick.1
        set pEntry := pick.2.1
        set Q := pick.2.2
        have hidx : idx < Active.length := hspec.1
        have hp_eq : pEntry = Active[idx] := hspec.2.1
        have hp_mem : pEntry ∈ Active := by rw [hp_eq]; exact List.getElem_mem hidx
        have hp_len : pEntry.poly.length = maxActiveLen Active := hspec.2.2.1
        have hQ_eq : Q = Active.eraseIdx idx := hspec.2.2.2
        have hp_prop := hAct pEntry hp_mem
        have hp2 : 2 ≤ pEntry.poly.length := hp_prop.1
        have hpne : pEntry.poly ≠ [] := by intro h; simp [h] at hp2
        have hQ_prop : ∀ q ∈ Q, 2 ≤ q.poly.length ∧ lcCond q ν := fun q hq => by
          rw [hQ_eq] at hq
          exact hAct q (List.mem_of_mem_eraseIdx hq)
        set dp := derivParam pEntry.poly
        set dpList : List (ParamEntry V) := if 2 ≤ dp.length then [⟨dp, pEntry.lcPos⟩] else []
        set S := Q ++ dpList
        set rems := S.map (fun sEntry =>
          if 2 ≤ sEntry.poly.length then signedPseudoRemParam pEntry.poly sEntry.poly else ([], 0))
        have hStratSpec := stratifyPending_spec ν S.length (rems.map Prod.fst) hStratumMem
        obtain ⟨hlcExtra, hLocRow⟩ := hStratSpec.2.2 hStratumSat
        have hS_prop : ∀ s ∈ S, 2 ≤ s.poly.length ∧ lcCond s ν := by
          intro s hs
          rcases List.mem_append.mp hs with hq | hdp
          · exact hQ_prop s hq
          · dsimp only [dpList] at hdp
            split at hdp
            · next hdp2 =>
                simp only [List.mem_singleton] at hdp
                subst s
                refine ⟨hdp2, ?_⟩
                have hp3 : 3 ≤ pEntry.poly.length := by
                  have : dp.length = pEntry.poly.length - 1 := derivParam_length pEntry.poly
                  omega
                have hdpne : dp ≠ [] := by intro h; simp [h] at hdp2
                have hgl := derivParam_getLast_eval ν hp3
                change (dp.getLast hdpne).eval ν = ((pEntry.poly.length - 1 : Nat) : ℝ) * (pEntry.poly.getLast hpne).eval ν at hgl
                have hdegpos : (0 : ℝ) < ((pEntry.poly.length - 1 : Nat) : ℝ) := by
                  exact_mod_cast (by omega : 0 < pEntry.poly.length - 1)
                simp only [lcCond, List.getLast?_eq_getLast_of_ne_nil hdpne]
                have hplc := hp_prop.2
                simp only [lcCond, List.getLast?_eq_getLast_of_ne_nil hpne] at hplc
                split at hplc <;> rename_i hpos
                · simp only [hpos, ↓reduceIte]; rw [hgl]; exact mul_pos hdegpos hplc
                · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
                  rw [hgl]
                  exact mul_neg_of_pos_of_neg hdegpos hplc
            · simp at hdp
        have hL'_prop : ∀ e ∈ S ++ extraActive, 2 ≤ e.poly.length ∧ lcCond e ν := by
          intro e he
          rcases List.mem_append.mp he with hs | hex
          · exact hS_prop e hs
          · exact ⟨(hStratSpec.2.1 e hex).1, hlcExtra e hex⟩
        have hdec : Prod.Lex (· < ·) (· < ·)
            (maxActiveLen (S ++ extraActive), countActiveMax (S ++ extraActive)) pair := by
          rw [← hn]
          have hdp_lt : dp.length < maxActiveLen Active := by
            simp only [dp, derivParam_length, hp_len]; omega
          have hQ_le : ∀ q ∈ Q, q.poly.length ≤ maxActiveLen Active := fun q hq => by
            rw [hQ_eq] at hq
            exact length_le_maxPolyLen_of_mem (List.mem_map_of_mem (List.mem_of_mem_eraseIdx hq))
          have hrems_lt : ∀ r ∈ rems.map Prod.fst, r.length < maxActiveLen Active :=
            extra_rems_maxLen_lt (Nat.le_of_not_lt hm2) hp_len hQ_le
          set extraPolys : List (ParamPoly V) := (dpList ++ extraActive).map ParamEntry.poly
          have hextra_lt : ∀ r ∈ extraPolys, r.length < maxActiveLen Active := by
            intro r hr
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
            rcases List.mem_append.mp he with hdp | hex
            · dsimp only [dpList] at hdp
              split at hdp
              · simp only [List.mem_singleton] at hdp; rw [hdp]; exact hdp_lt
              · simp at hdp
            · have hrems_le : ∀ r ∈ rems.map Prod.fst, r.length ≤ maxActiveLen Active - 1 :=
                fun r hr => Nat.le_sub_one_of_lt (hrems_lt r hr)
              have hm_pos : 0 < maxActiveLen Active := lt_of_lt_of_le (by omega) (Nat.le_of_not_lt hm2)
              exact Nat.lt_of_le_of_lt ((hStratSpec.2.1 e hex).2.trans (maxPolyLen_le_of_forall hrems_le))
                (by omega)
          have hL'_le : maxActiveLen (S ++ extraActive) ≤ maxActiveLen Active := by
            dsimp only [maxActiveLen, S]
            rw [List.append_assoc, List.map_append]
            apply maxPolyLen_le_of_forall
            intro r hr
            rcases List.mem_append.mp hr with hq | hex
            · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
              exact hQ_le q hq'
            · exact (hextra_lt r hex).le
          by_cases hlt : maxActiveLen (S ++ extraActive) < maxActiveLen Active
          · exact Prod.Lex.left _ _ hlt
          · have heq : maxActiveLen (S ++ extraActive) = maxActiveLen Active :=
              Nat.le_antisymm hL'_le (Nat.le_of_not_lt hlt)
            have hcnt : countPolyLen (maxActiveLen Active) ((S ++ extraActive).map ParamEntry.poly) <
                countPolyLen (maxActiveLen Active) (Active.map ParamEntry.poly) := by
              dsimp only [S]
              rw [List.append_assoc, List.map_append, List.map_append]
              rw [show dpList.map ParamEntry.poly ++ extraActive.map ParamEntry.poly = extraPolys from
                (List.map_append ..).symm]
              rw [countPolyLen_append', countPolyLen_eq_zero_of_lt' hextra_lt, Nat.add_zero,
                hQ_eq, map_eraseIdx_param]
              have hidxMap : idx < (Active.map ParamEntry.poly).length := by simpa using hidx
              have hlenMap : (Active.map ParamEntry.poly)[idx].length = maxActiveLen Active := by
                simp [← hp_eq, hp_len]
              have hc := countPolyLen_eraseIdx_eq' (maxActiveLen Active)
                (Active.map ParamEntry.poly) hidxMap hlenMap
              omega
            dsimp only [countActiveMax]
            rw [heq]
            exact Prod.Lex.right (maxActiveLen Active) hcnt
        have hrecR := ih _ hdec (S ++ extraActive) rfl hL'_prop (gRec, tbl') hRecMem hRecSat
        let PR := evalParamCoeffs ν pEntry.poly
        let QR := Q.map (fun e => evalParamCoeffs ν e.poly)
        let SR := S.map (fun e => evalParamCoeffs ν e.poly)
        let LR := (S ++ extraActive).map (fun e => evalParamCoeffs ν e.poly)
        have hPR2 : 2 ≤ PR.length := by simpa [PR] using hp2
        have hPRne : PR ≠ [] := by intro h; simp [h] at hPR2
        have hPRlast : PR.getLast hPRne ≠ 0 := by
          dsimp only [PR]
          rw [evalParamCoeffs_getLast ν hpne]
          exact lcCond_ne_zero hp_prop.2 hpne
        have hLcPos : pEntry.lcPos = true ↔ 0 < PR.getLast hPRne := by
          dsimp only [PR]
          rw [evalParamCoeffs_getLast ν hpne]
          exact (lcCond_pos_iff hp_prop.2 hpne).symm
        have hdp_map : derivPolyR PR = evalParamCoeffs ν dp := by
          dsimp only [PR, dp]
          exact (evalParamCoeffs_derivParam ν pEntry.poly).symm
        have hDpS : derivPolyR PR ∈ SR ∨ ∃ s_dp : Sign3,
            ∀ z, Sign3.ofReal (evalPolyRR z (derivPolyR PR)) = s_dp := by
          by_cases hdp2 : 2 ≤ dp.length
          · left
            rw [hdp_map]
            exact List.mem_map.mpr ⟨⟨dp, pEntry.lcPos⟩, by simp [S, dpList, hdp2], rfl⟩
          · right
            have hp_len2 : pEntry.poly.length = 2 := by
              have : dp.length = pEntry.poly.length - 1 := derivParam_length pEntry.poly
              omega
            obtain ⟨d, hd_eq, hd_eval⟩ := derivParam_len1_getLast ν hp_len2
            refine ⟨if pEntry.lcPos then .pos else .neg, fun z => ?_⟩
            change dp = [d] at hd_eq
            rw [hdp_map, hd_eq]
            simp only [evalParamCoeffs, List.map_cons, List.map_nil, evalPolyRR_cons, evalPolyRR_nil,
              mul_zero, add_zero, hd_eval]
            by_cases hpos : pEntry.lcPos = true
            · simp only [hpos, ↓reduceIte, Sign3.ofReal_eq_pos_iff]
              exact (lcCond_pos_iff hp_prop.2 hpne).mpr hpos
            · have hf : pEntry.lcPos = false := Bool.eq_false_iff.mpr hpos
              simp only [hf, Bool.false_eq_true, ↓reduceIte, Sign3.ofReal_eq_neg_iff]
              have hne0 := lcCond_ne_zero hp_prop.2 hpne
              have hnot := mt (lcCond_pos_iff hp_prop.2 hpne).mp hpos
              exact lt_of_le_of_ne (le_of_not_gt hnot) hne0
        have hQS : ∀ q ∈ QR, q ∈ SR := fun q hq => by
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact List.mem_map.mpr ⟨q₀, by simp [S, hq₀], rfl⟩
        have hQ_fn : ∀ z row, row = LR.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
            row.take Q.length = QR.map (fun q => Sign3.ofReal (evalPolyRR z q)) := by
          intro z row hrow
          rw [hrow]
          dsimp only [LR, QR, S]
          rw [List.append_assoc, List.map_append, List.map_append, List.take_left' (by simp)]
        have hDp_fn : ∀ z row, row = LR.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
            (if 2 ≤ dp.length then row.getD Q.length .zero
             else if pEntry.lcPos then .pos else .neg) =
            Sign3.ofReal (evalPolyRR z (derivPolyR PR)) := by
          intro z row hrow
          rw [hdp_map]
          by_cases hdp2 : 2 ≤ dp.length
          · simp only [hdp2, ↓reduceIte, hrow]
            have hget_dp : (LR.map (fun f => Sign3.ofReal (evalPolyRR z f)))[Q.length]? =
                some (Sign3.ofReal (evalPolyRR z (evalParamCoeffs ν dp))) := by
              dsimp only [LR, S, dpList]
              simp only [hdp2, ↓reduceIte, List.append_assoc, List.map_append]
              rw [List.getElem?_append_right (by simp), List.length_map, List.length_map, Nat.sub_self]
              rfl
            simp [List.getD_eq_getElem?_getD, hget_dp]
          · simp only [hdp2, ↓reduceIte]
            have hp_len2 : pEntry.poly.length = 2 := by
              have : dp.length = pEntry.poly.length - 1 := derivParam_length pEntry.poly
              omega
            obtain ⟨d, hd_eq, hd_eval⟩ := derivParam_len1_getLast ν hp_len2
            change dp = [d] at hd_eq
            rw [hd_eq]
            simp only [evalParamCoeffs, List.map_cons, List.map_nil, evalPolyRR_cons, evalPolyRR_nil,
              mul_zero, add_zero, hd_eval]
            by_cases hpos : pEntry.lcPos = true
            · simp only [hpos, ↓reduceIte]
              exact ((Sign3.ofReal_eq_pos_iff _).mpr ((lcCond_pos_iff hp_prop.2 hpne).mpr hpos)).symm
            · have hf : pEntry.lcPos = false := Bool.eq_false_iff.mpr hpos
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              have hne0 := lcCond_ne_zero hp_prop.2 hpne
              have hnot := mt (lcCond_pos_iff hp_prop.2 hpne).mp hpos
              exact ((Sign3.ofReal_eq_neg_iff _).mpr (lt_of_le_of_ne (le_of_not_gt hnot) hne0)).symm
        have hS_fn : ∀ z row, row = LR.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
            row.take S.length = SR.map (fun g => Sign3.ofReal (evalPolyRR z g)) := by
          intro z row hrow
          rw [hrow]
          dsimp only [LR, SR]
          rw [List.map_append, List.map_append, List.take_left' (by simp)]
        have hEvalP_fn : ∀ z row j (hj : j < (row.take S.length).length),
            row = LR.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
            (row.take S.length)[j] = .zero →
            evalPAtRootParam S locs rems j row = Sign3.ofReal (evalPolyRR z PR) := by
          intro z row j hj hrow hjZero
          have hjS : j < S.length := by
            have hle : (row.take S.length).length ≤ S.length := by simp [List.length_take]
            omega
          set gEntry := S[j]
          have hgS : gEntry ∈ S := List.getElem_mem hjS
          have hgProp := hS_prop gEntry hgS
          have hgne : gEntry.poly ≠ [] := by intro h; simp [h] at hgProp
          have hgZero : evalParam ν z gEntry.poly = 0 := by
            rw [evalParam_eq_evalPolyRR, ← Sign3.ofReal_eq_zero_iff]
            have htake : (row.take S.length)[j] = row[j]'(by rw [hrow]; simp [LR]; omega) := by
              simp
            rw [htake] at hjZero
            simp only [hrow, List.getElem_map] at hjZero
            have hgetL : LR[j]'(by simp [LR]; omega) = evalParamCoeffs ν gEntry.poly := by
              dsimp only [LR]
              rw [List.getElem_map, List.getElem_append_left hjS]
            simpa [hgetL] using hjZero
          have hlcNe := lcCond_ne_zero hgProp.2 hgne
          have hsign_id := sign_eval_signedPseudoRemParam_at_root ν (p := pEntry.poly) hgne hlcNe hgZero
          have hjRems : j < (rems.map Prod.fst).length := by simpa [rems] using hjS
          have hjLocs : j < locs.length := by rw [hStratSpec.1]; exact hjRems
          have hLocEval := hLocRow (S.map (fun e => evalParamCoeffs ν e.poly)) [] (by simp) j hjRems z
          have hrow_eq : ((S.map (fun e : ParamEntry V => evalParamCoeffs ν e.poly)) ++
              extraActive.map (fun e : ParamEntry V => evalParamCoeffs ν e.poly) ++ []).map
              (fun f => Sign3.ofReal (evalPolyRR z f)) = row := by
            rw [hrow]; dsimp only [LR]; simp [List.map_append]
          rw [hrow_eq] at hLocEval
          have hremGet : (rems.map Prod.fst)[j] = (signedPseudoRemParam pEntry.poly gEntry.poly).1 := by
            simp [rems, gEntry, hgProp.1]
          have hremGet2 : rems[j]? = some (signedPseudoRemParam pEntry.poly gEntry.poly) := by
            simp [rems, hjS, gEntry, hgProp.1]
          have hsGet : S[j]? = some gEntry := List.getElem?_eq_getElem hjS
          have hlGet : locs[j]? = some locs[j] := List.getElem?_eq_getElem hjLocs
          have hlcSign : (if gEntry.lcPos then Sign3.pos else Sign3.neg) =
              Sign3.ofReal ((gEntry.poly.getLast hgne).eval ν) := by
            by_cases hpos : gEntry.lcPos = true
            · simp only [hpos, ↓reduceIte]
              exact ((Sign3.ofReal_eq_pos_iff _).mpr ((lcCond_pos_iff hgProp.2 hgne).mpr hpos)).symm
            · have hf : gEntry.lcPos = false := Bool.eq_false_iff.mpr hpos
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              have hnot := mt (lcCond_pos_iff hgProp.2 hgne).mp hpos
              exact ((Sign3.ofReal_eq_neg_iff _).mpr (lt_of_le_of_ne (le_of_not_gt hnot) hlcNe)).symm
          dsimp only [evalPAtRootParam]
          rw [hsGet, hlGet, hremGet2]
          dsimp only
          have hLocEval' := hLocEval
          simp only [List.getD_eq_getElem?_getD, hlGet, Option.getD_some] at hLocEval'
          rw [hLocEval', hremGet, hlcSign, ← hsign_id, evalParam_eq_evalPolyRR]
        have hres := splitInsertTable_validR idx LR QR SR PR hPR2 hPRne hPRlast
          (decide (Even (pEntry.poly.length - 1))) pEntry.lcPos (by simp [PR]) hLcPos hQS hDpS
          (fun row => row.take Q.length)
          (fun row => if 2 ≤ dp.length then row.getD Q.length .zero
            else if pEntry.lcPos then .pos else .neg)
          (fun row => row.take S.length)
          (fun j row => evalPAtRootParam S locs rems j row)
          hQ_fn hDp_fn hS_fn hEvalP_fn (by simpa [LR] using hrecR)
        have hins_eq : insertAt idx PR QR = Active.map (fun e => evalParamCoeffs ν e.poly) := by
          dsimp only [PR, QR]
          rw [hQ_eq, hp_eq, ← map_insertAt (fun e : ParamEntry V => evalParamCoeffs ν e.poly) idx
            Active[idx] (Active.eraseIdx idx), insertAt_eraseIdx Active hidx]
        rw [hins_eq] at hres
        exact hres

/-! ## Top-Level Parametric Table & Quantifier Elimination (`symbolicElimNra1`, `symbolicElimNraMany`, `elimPureNRA`) -/

def hormanderParam {V : Type} (ps : List (ParamPoly V)) : List (QFPolyFormula V × SignTable) :=
  (stratifyPending 0 ps).flatMap fun (gStratum, active0, locs0) =>
    (hormanderActive active0).map fun (gActive, tbl) =>
      (.conj gStratum gActive, tbl.map (fun row => locs0.map (fun loc => loc.eval row)))

theorem hormanderParam_covers {V : Type} (ν : V → ℝ) (ps : List (ParamPoly V)) :
    ∃ br ∈ hormanderParam ps, br.1.sat ν := by
  obtain ⟨⟨gS, act0, locs0⟩, hSMem, hSSat⟩ := stratifyPending_covers ν 0 ps
  have hS := stratifyPending_spec ν 0 ps hSMem
  obtain ⟨hlc0, _⟩ := hS.2.2 hSSat
  have hAct0 : ∀ e ∈ act0, 2 ≤ e.poly.length ∧ lcCond e ν := fun e he =>
    ⟨(hS.2.1 e he).1, hlc0 e he⟩
  obtain ⟨⟨gA, tbl⟩, hAMem, hASat⟩ := hormanderActive_covers ν act0 hAct0
  refine ⟨(.conj gS gA, tbl.map (fun row => locs0.map (fun loc => loc.eval row))), ?_, ⟨hSSat, hASat⟩⟩
  simp only [hormanderParam, List.mem_flatMap, List.mem_map]
  exact ⟨(gS, act0, locs0), hSMem, (gA, tbl), hAMem, rfl⟩

theorem hormanderParam_valid {V : Type} (ν : V → ℝ) (ps : List (ParamPoly V))
    {br : QFPolyFormula V × SignTable} (hbr : br ∈ hormanderParam ps) (hsat : br.1.sat ν) :
    ValidSignTableR (ps.map (evalParamCoeffs ν)) br.2 := by
  simp only [hormanderParam, List.mem_flatMap, List.mem_map] at hbr
  obtain ⟨⟨gS, act0, locs0⟩, hSMem, ⟨gA, tbl⟩, hAMem, rfl⟩ := hbr
  rcases hsat with ⟨hSSat, hASat⟩
  have hS := stratifyPending_spec ν 0 ps hSMem
  obtain ⟨hlc0, hLocRow⟩ := hS.2.2 hSSat
  have hAct0 : ∀ e ∈ act0, 2 ≤ e.poly.length ∧ lcCond e ν := fun e he =>
    ⟨(hS.2.1 e he).1, hlc0 e he⟩
  obtain ⟨pts, hpts, hlen, hrow⟩ := hormanderActive_valid ν act0 hAct0 (gA, tbl) hAMem hASat
  refine ⟨pts, hpts, by simpa using hlen, ?_⟩
  intro c hc z hz
  have hc' : c < tbl.length := by simpa using hc
  have hcell := hrow c hc' z hz
  simp only [List.getElem_map]
  apply List.ext_getElem
  · simp [hS.1]
  · intro k hk1 hk2
    have hkps : k < ps.length := by simpa [hS.1] using hk1
    have hLoc := hLocRow [] [] rfl k hkps z
    have htbl : tbl[c] = ([] ++ act0.map (fun e : ParamEntry V => evalParamCoeffs ν e.poly) ++ []).map
        (fun f => Sign3.ofReal (evalPolyRR z f)) := by
      simpa [List.map_map, Function.comp_def] using hcell
    have hgetL : locs0[k]'(by simpa [hS.1] using hk1) = locs0.getD k (.const .zero) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hS.1] using hk1),
        Option.getD_some]
    calc (locs0.map (fun loc => SlotLoc.eval tbl[c] loc))[k]
        = SlotLoc.eval tbl[c] (locs0[k]'(by simpa [hS.1] using hk1)) := by simp
      _ = SlotLoc.eval tbl[c] (locs0.getD k (.const .zero)) := by rw [hgetL]
      _ = SlotLoc.eval (([] ++ act0.map (fun e : ParamEntry V => evalParamCoeffs ν e.poly) ++ []).map
            (fun f => Sign3.ofReal (evalPolyRR z f))) (locs0.getD k (.const .zero)) := by rw [htbl]
      _ = Sign3.ofReal (evalPolyRR z (evalParamCoeffs ν ps[k])) := by
            simpa [evalParam_eq_evalPolyRR] using hLoc
      _ = ((ps.map (evalParamCoeffs ν)).map (fun p => Sign3.ofReal (evalPolyRR z p)))[k] := by
            simp

namespace QFPolyFormula

def atomsOf {W : Type} : QFPolyFormula W → List (RV.ArithAtom W)
  | .atom a => [a]
  | .neg φ => atomsOf φ
  | .conj φ ψ => atomsOf φ ++ atomsOf ψ
  | .disj φ ψ => atomsOf φ ++ atomsOf ψ

def evalFromOffset {W : Type} (signs : List Sign3) (off : Nat) : QFPolyFormula W → Bool
  | .atom a => (arithAtomToDiffOp a).2.holdsSign (signs.getD off .zero)
  | .neg φ => !(evalFromOffset signs off φ)
  | .conj φ ψ => evalFromOffset signs off φ && evalFromOffset signs (off + (atomsOf φ).length) ψ
  | .disj φ ψ => evalFromOffset signs off φ || evalFromOffset signs (off + (atomsOf φ).length) ψ

private theorem evalFromOffset_iff_aux {W : Type} (μ : W → ℝ) :
    ∀ (φ : QFPolyFormula W) (pref suf : List Sign3),
      let signs := pref ++ (φ.atomsOf.map (fun a => Sign3.ofReal ((arithAtomToDiffOp a).1.eval μ))) ++ suf
      evalFromOffset signs pref.length φ = true ↔ φ.sat μ
  | .atom a, pref, suf => by
      simp only [atomsOf, evalFromOffset, sat, List.map_cons, List.map_nil]
      have hget : (pref ++ [Sign3.ofReal ((arithAtomToDiffOp a).1.eval μ)] ++ suf)[pref.length]? =
          some (Sign3.ofReal ((arithAtomToDiffOp a).1.eval μ)) := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.sub_self]
        rfl
      rw [List.getD_eq_getElem?_getD, hget, Option.getD_some, holdsSign_iff, arithAtomToDiffOp_eval]
  | .neg φ, pref, suf => by
      simpa [atomsOf, evalFromOffset, sat] using not_congr (evalFromOffset_iff_aux μ φ pref suf)
  | .conj φ ψ, pref, suf => by
      let mφ := φ.atomsOf.map (fun a => Sign3.ofReal ((arithAtomToDiffOp a).1.eval μ))
      let mψ := ψ.atomsOf.map (fun a => Sign3.ofReal ((arithAtomToDiffOp a).1.eval μ))
      have ih1 := evalFromOffset_iff_aux μ φ pref (mψ ++ suf)
      have ih2 := evalFromOffset_iff_aux μ ψ (pref ++ mφ) suf
      have hlen : (pref ++ mφ).length = pref.length + φ.atomsOf.length := by simp [mφ]
      have hcat1 : pref ++ mφ ++ (mψ ++ suf) = pref ++ (mφ ++ mψ) ++ suf := by
        simp [List.append_assoc]
      have hcat2 : pref ++ mφ ++ mψ ++ suf = pref ++ (mφ ++ mψ) ++ suf := by
        simp [List.append_assoc]
      rw [hcat1] at ih1
      rw [hlen, hcat2] at ih2
      simpa [atomsOf, evalFromOffset, sat, mφ, mψ, List.map_append, Bool.and_eq_true] using
        and_congr ih1 ih2
  | .disj φ ψ, pref, suf => by
      let mφ := φ.atomsOf.map (fun a => Sign3.ofReal ((arithAtomToDiffOp a).1.eval μ))
      let mψ := ψ.atomsOf.map (fun a => Sign3.ofReal ((arithAtomToDiffOp a).1.eval μ))
      have ih1 := evalFromOffset_iff_aux μ φ pref (mψ ++ suf)
      have ih2 := evalFromOffset_iff_aux μ ψ (pref ++ mφ) suf
      have hlen : (pref ++ mφ).length = pref.length + φ.atomsOf.length := by simp [mφ]
      have hcat1 : pref ++ mφ ++ (mψ ++ suf) = pref ++ (mφ ++ mψ) ++ suf := by
        simp [List.append_assoc]
      have hcat2 : pref ++ mφ ++ mψ ++ suf = pref ++ (mφ ++ mψ) ++ suf := by
        simp [List.append_assoc]
      rw [hcat1] at ih1
      rw [hlen, hcat2] at ih2
      simpa [atomsOf, evalFromOffset, sat, mφ, mψ, List.map_append, Bool.or_eq_true] using
        or_congr ih1 ih2

theorem evalFromOffset_iff {W : Type} (μ : W → ℝ) (φ : QFPolyFormula W) :
    evalFromOffset (φ.atomsOf.map (fun a => Sign3.ofReal ((arithAtomToDiffOp a).1.eval μ))) 0 φ = true ↔
      φ.sat μ := by
  simpa using evalFromOffset_iff_aux μ φ [] []

/-- Single-variable parametric Cohen–Hörmander real quantifier elimination (`Stage B`). -/
def symbolicElimNra1 {V : Type} (φ : QFPolyFormula (Option V)) : QFPolyFormula V :=
  let ps := φ.atomsOf.map (fun a => ofPolyOption (arithAtomToDiffOp a).1)
  let branches := hormanderParam ps
  orAll (branches.filterMap fun (g, tbl) =>
    if tbl.any (fun row => φ.evalFromOffset row 0) then some g else none)

private theorem row_eq_atomsSigns {V : Type} (ν : V → ℝ) (z : ℝ) (φ : QFPolyFormula (Option V)) :
    (φ.atomsOf.map (fun a => evalParamCoeffs ν (ofPolyOption (arithAtomToDiffOp a).1))).map
        (fun f => Sign3.ofReal (evalPolyRR z f)) =
      φ.atomsOf.map (fun a => Sign3.ofReal ((arithAtomToDiffOp a).1.eval (RV.extend ν z))) := by
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro a _
  rw [← evalParam_eq_evalPolyRR, evalParam_ofPolyOption]

theorem symbolicElimNra1_sound {V : Type} (ν : V → ℝ) (φ : QFPolyFormula (Option V)) :
    (symbolicElimNra1 φ).sat ν ↔ ∃ z : ℝ, φ.sat (RV.extend ν z) := by
  let ps := φ.atomsOf.map (fun a => ofPolyOption (arithAtomToDiffOp a).1)
  constructor
  · intro hsat
    simp only [symbolicElimNra1, sat_orAll] at hsat
    obtain ⟨g0, hg0Mem, hg0Sat⟩ := hsat
    rw [List.mem_filterMap] at hg0Mem
    obtain ⟨⟨g, tbl⟩, hbrMem, hkeep⟩ := hg0Mem
    split at hkeep
    · next hany =>
        injection hkeep with hgEq
        rw [← hgEq] at hg0Sat
        obtain ⟨row, hrowMem, hrowOk⟩ := List.any_eq_true.mp hany
        obtain ⟨pts, hpts, hlen, hcell⟩ := hormanderParam_valid ν ps hbrMem hg0Sat
        obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hrowMem
        obtain ⟨z, hz⟩ := cellAt_nonempty pts hpts (hlen ▸ hc)
        refine ⟨z, ?_⟩
        have hrowZ := hcell c hc z hz
        have hrowEq : tbl[c] = φ.atomsOf.map
            (fun a => Sign3.ofReal ((arithAtomToDiffOp a).1.eval (RV.extend ν z))) := by
          rw [hrowZ]
          simpa [ps, List.map_map, Function.comp_def] using row_eq_atomsSigns ν z φ
        rw [hrowEq] at hrowOk
        exact (evalFromOffset_iff (RV.extend ν z) φ).mp hrowOk
    · contradiction
  · rintro ⟨z, hz⟩
    obtain ⟨⟨g, tbl⟩, hbrMem, hgSat⟩ := hormanderParam_covers ν ps
    obtain ⟨pts, hpts, hlen, hcell⟩ := hormanderParam_valid ν ps hbrMem hgSat
    obtain ⟨c, hc, hzc⟩ := exists_cellAt_mem pts hpts z
    have hc' : c < tbl.length := hlen ▸ hc
    have hrowZ := hcell c hc' z hzc
    have hrowEq : tbl[c] = φ.atomsOf.map
        (fun a => Sign3.ofReal ((arithAtomToDiffOp a).1.eval (RV.extend ν z))) := by
      rw [hrowZ]
      simpa [ps, List.map_map, Function.comp_def] using row_eq_atomsSigns ν z φ
    have hok : φ.evalFromOffset tbl[c] 0 = true := by
      rw [hrowEq]
      exact (evalFromOffset_iff (RV.extend ν z) φ).mpr hz
    have hany : tbl.any (fun row => φ.evalFromOffset row 0) = true :=
      List.any_eq_true.mpr ⟨tbl[c], List.getElem_mem hc', hok⟩
    simp only [symbolicElimNra1, sat_orAll, List.mem_filterMap]
    exact ⟨g, ⟨(g, tbl), hbrMem, by simp [hany]⟩, hgSat⟩

def IterOption (V : Type) : Nat → Type
  | 0 => V
  | n + 1 => Option (IterOption V n)

def extendMany {V : Type} (ν : V → ℝ) : {n : Nat} → (Fin n → ℝ) → IterOption V n → ℝ
  | 0, _ => ν
  | _ + 1, xs => RV.extend (extendMany ν (fun i => xs i.succ)) (xs 0)

/-- Multi-variable existential elimination over `QFPolyFormula`, iterating `symbolicElimNra1`. -/
def symbolicElimNraMany {V : Type} : {n : Nat} → QFPolyFormula (IterOption V n) → QFPolyFormula V
  | 0, φ => φ
  | _ + 1, φ => symbolicElimNraMany (symbolicElimNra1 φ)

theorem symbolicElimNraMany_sound {V : Type} (ν : V → ℝ) :
    ∀ {n : Nat} (φ : QFPolyFormula (IterOption V n)),
      (symbolicElimNraMany φ).sat ν ↔ ∃ xs : Fin n → ℝ, φ.sat (extendMany ν xs)
  | 0, φ => by
      simp only [symbolicElimNraMany, extendMany]
      constructor
      · intro h; exact ⟨Fin.elim0, h⟩
      · rintro ⟨_, h⟩; exact h
  | n + 1, φ => by
      have ih := symbolicElimNraMany_sound ν (n := n) (symbolicElimNra1 φ)
      simp only [symbolicElimNraMany]
      rw [ih]
      constructor
      · rintro ⟨tail, h⟩
        obtain ⟨head, hsat⟩ := (symbolicElimNra1_sound _ φ).mp h
        refine ⟨(Fin.cons head tail : Fin (n + 1) → ℝ), ?_⟩
        have hfun : RV.extend (extendMany ν (fun i => (Fin.cons head tail : Fin (n + 1) → ℝ) i.succ))
            ((Fin.cons head tail : Fin (n + 1) → ℝ) 0) = RV.extend (extendMany ν tail) head := by
          funext o
          cases o with
          | none => rfl
          | some x =>
              change extendMany ν (fun i => tail i) x = extendMany ν tail x
              rfl
        change φ.sat (RV.extend (extendMany ν (fun i => (Fin.cons head tail : Fin (n + 1) → ℝ) i.succ))
          ((Fin.cons head tail : Fin (n + 1) → ℝ) 0))
        rw [hfun]
        exact hsat
      · rintro ⟨xs, hsat⟩
        refine ⟨fun i => xs i.succ, (symbolicElimNra1_sound _ φ).mpr ⟨xs 0, ?_⟩⟩
        exact hsat

end QFPolyFormula

/-- Bottom-up real quantifier elimination on arbitrary pure nested existential polynomial formulas. -/
def elimPureNRA : {V : Type} → PureNRA V → QFPolyFormula V
  | _, .atom a => .atom a
  | _, .neg φ => .neg (elimPureNRA φ)
  | _, .conj φ ψ => .conj (elimPureNRA φ) (elimPureNRA ψ)
  | _, .disj φ ψ => .disj (elimPureNRA φ) (elimPureNRA ψ)
  | _, .ex φ => QFPolyFormula.symbolicElimNra1 (elimPureNRA φ)

theorem elimPureNRA_sound {V : Type} (ν : V → ℝ) (φ : PureNRA V) :
    (elimPureNRA φ).sat ν ↔ φ.sat ν := by
  induction φ with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih ν)
  | conj _ _ ih1 ih2 => exact and_congr (ih1 ν) (ih2 ν)
  | disj _ _ ih1 ih2 => exact or_congr (ih1 ν) (ih2 ν)
  | ex ψ ih =>
      simp only [elimPureNRA, PureNRA.sat, QFPolyFormula.symbolicElimNra1_sound]
      exact exists_congr (fun z => ih (RV.extend ν z))

end CRV
