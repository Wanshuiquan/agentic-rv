module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.SortedCells

@[expose] public section

namespace CRV

/-! A deliberately small, executable affine language.  Coefficients are
 rationals; consequently solving an atom for the distinguished variable never
 introduces a division by a run-time expression. -/
inductive ConstAffineExpr (V : Type) where
  | const : ℚ → ConstAffineExpr V
  | var : V → ConstAffineExpr V
  | add : ConstAffineExpr V → ConstAffineExpr V → ConstAffineExpr V
  | sub : ConstAffineExpr V → ConstAffineExpr V → ConstAffineExpr V
  | smul : ℚ → ConstAffineExpr V → ConstAffineExpr V
  deriving Repr, DecidableEq

namespace ConstAffineExpr

def eval (ν : V → ℝ) : ConstAffineExpr V → ℝ
  | .const q => q
  | .var v => ν v
  | .add a b => eval ν a + eval ν b
  | .sub a b => eval ν a - eval ν b
  | .smul q a => q * eval ν a

def map (f : V → W) : ConstAffineExpr V → ConstAffineExpr W
  | .const q => .const q
  | .var v => .var (f v)
  | .add a b => .add (map f a) (map f b)
  | .sub a b => .sub (map f a) (map f b)
  | .smul q a => .smul q (map f a)

def subst (z : ConstAffineExpr V) : ConstAffineExpr (Option V) → ConstAffineExpr V
  | .const q => .const q
  | .var none => z
  | .var (some v) => .var v
  | .add a b => .add (subst z a) (subst z b)
  | .sub a b => .sub (subst z a) (subst z b)
  | .smul q a => .smul q (subst z a)

theorem eval_map (f : V → W) (ν : W → ℝ) (a : ConstAffineExpr V) :
    eval ν (map f a) = eval (fun v => ν (f v)) a := by
  induction a <;> simp [map, eval, *]

theorem eval_subst (z : ConstAffineExpr V) (ν : V → ℝ)
    (a : ConstAffineExpr (Option V)) :
    eval ν (subst z a) = eval (RV.extend ν (eval ν z)) a := by
  induction a with
  | const q => rfl
  | var a => cases a <;> simp [subst, eval, RV.extend]
  | add a b ia ib => simp [subst, eval, ia, ib]
  | sub a b ia ib => simp [subst, eval, ia, ib]
  | smul q a ia => simp [subst, eval, ia]

end ConstAffineExpr

inductive ConstAffineAtom (V : Type) where
  | cmp : CmpOp → ConstAffineExpr V → ConstAffineExpr V → ConstAffineAtom V
  deriving Repr, DecidableEq

namespace ConstAffineAtom

def eval (ν : V → ℝ) : ConstAffineAtom V → Prop
  | .cmp op a b => op.eval (ConstAffineExpr.eval ν a) (ConstAffineExpr.eval ν b)

def subst (z : ConstAffineExpr V) : ConstAffineAtom (Option V) → ConstAffineAtom V
  | .cmp op a b => .cmp op (ConstAffineExpr.subst z a) (ConstAffineExpr.subst z b)

end ConstAffineAtom

inductive QFLinearFormula (V : Type) : Type where
  | atom : ConstAffineAtom V → QFLinearFormula V
  | neg : QFLinearFormula V → QFLinearFormula V
  | conj : QFLinearFormula V → QFLinearFormula V → QFLinearFormula V
  | disj : QFLinearFormula V → QFLinearFormula V → QFLinearFormula V

namespace QFLinearFormula

def sat (ν : V → ℝ) : QFLinearFormula V → Prop
  | .atom a => a.eval ν
  | .neg p => ¬ sat ν p
  | .conj p q => sat ν p ∧ sat ν q
  | .disj p q => sat ν p ∨ sat ν q

def subst (z : ConstAffineExpr V) : QFLinearFormula (Option V) → QFLinearFormula V
  | .atom a => .atom (ConstAffineAtom.subst z a)
  | .neg p => .neg (subst z p)
  | .conj p q => .conj (subst z p) (subst z q)
  | .disj p q => .disj (subst z p) (subst z q)

def split (a : ConstAffineExpr (Option V)) : ℚ × ConstAffineExpr V :=
  match a with
  | .const q => (0, .const q)
  | .var none => (1, .const 0)
  | .var (some v) => (0, .var v)
  | .add a b => let x := split a; let y := split b; (x.1+y.1, .add x.2 y.2)
  | .sub a b => let x := split a; let y := split b; (x.1-y.1, .sub x.2 y.2)
  | .smul q a => let x := split a; (q*x.1, .smul q x.2)

theorem split_reconstruct (a : ConstAffineExpr (Option V)) (z : ℝ) (ν : V → ℝ) :
    ConstAffineExpr.eval (RV.extend ν z) a =
      (split a).1 * z + ConstAffineExpr.eval ν (split a).2 := by
  induction a with
  | const q => simp [split, ConstAffineExpr.eval]
  | var a => cases a <;> simp [split, ConstAffineExpr.eval, RV.extend]
  | add a b ia ib => simp [split, ConstAffineExpr.eval, ia, ib]; ring
  | sub a b ia ib => simp [split, ConstAffineExpr.eval, ia, ib]; ring
  | smul q a ia => simp [split, ConstAffineExpr.eval, ia]; ring

def boundary (a : ConstAffineAtom (Option V)) : Option (ConstAffineExpr V) :=
  match a with
  | .cmp _ l r =>
    let x := split l; let y := split r
    if x.1 - y.1 = 0 then none else some ((y.2.sub x.2).smul ((x.1-y.1)⁻¹))

def boundaries : QFLinearFormula (Option V) → List (ConstAffineExpr V)
  | .atom a => (boundary a).toList
  | .neg p => boundaries p
  | .conj p q | .disj p q => boundaries p ++ boundaries q
def evalQ (ν : V → ℚ) : ConstAffineExpr V → ℚ
  | .const q => q | .var v => ν v | .add a b => evalQ ν a + evalQ ν b
  | .sub a b => evalQ ν a - evalQ ν b | .smul q a => q * evalQ ν a

theorem evalQ_cast_local (ν : V → ℚ) (a : ConstAffineExpr V) :
    (evalQ ν a : ℝ) = ConstAffineExpr.eval (fun v => (ν v : ℝ)) a := by
  induction a <;> simp [evalQ, ConstAffineExpr.eval, *]

def evalQAtom (ν : V → ℚ) : ConstAffineAtom V → Bool
  | .cmp op a b => decide (op.eval (evalQ ν a) (evalQ ν b))

def evalQFormula (ν : V → ℚ) : QFLinearFormula V → Bool
  | .atom a => evalQAtom ν a
  | .neg p => !evalQFormula ν p
  | .conj p q => evalQFormula ν p && evalQFormula ν q
  | .disj p q => evalQFormula ν p || evalQFormula ν q

theorem evalQAtom_iff (ν : V → ℚ) (a : ConstAffineAtom V) :
    evalQAtom ν a = true ↔ a.eval (fun v => (ν v : ℝ)) := by
  cases a with
  | cmp op l r =>
    simp only [evalQAtom, ConstAffineAtom.eval, decide_eq_true_eq, ← evalQ_cast_local,
      CmpOp.ratCast_eval]

theorem evalQ_iff (ν : V → ℚ) (p : QFLinearFormula V) :
    evalQFormula ν p = true ↔ sat (fun v => (ν v : ℝ)) p := by
  induction p <;> simp [evalQFormula, sat, Bool.eq_false_iff, evalQAtom_iff, *]

theorem sat_subst (ν : V → ℝ) (z : ConstAffineExpr V) (p : QFLinearFormula (Option V)) :
    sat ν (subst z p) ↔ sat (RV.extend ν (z.eval ν)) p := by
  induction p with
  | atom a =>
      cases a
      simp [subst, sat, ConstAffineAtom.subst, ConstAffineAtom.eval, ConstAffineExpr.eval_subst]
  | neg p ih => simp [subst, sat, ih]
  | conj p q ihp ihq => simp [subst, sat, ihp, ihq]
  | disj p q ihp ihq => simp [subst, sat, ihp, ihq]

theorem cmp_rearrange (op : CmpOp) (a b l r z : ℝ) :
    op.eval (a * z + l) (b * z + r) ↔ op.eval ((a - b) * z) (r - l) := by
  have he : a * z + l = b * z + r ↔ (a - b) * z = r - l := by
    constructor <;> intro h <;> linarith
  cases op <;> simp only [CmpOp.eval]
  · exact he
  · exact not_congr he
  all_goals constructor <;> intro h <;> linarith

private theorem atom_sat_congr (ν : V → ℝ) (a : ConstAffineAtom (Option V)) {x y : ℝ}
    (h : ∀ b ∈ (boundary a).toList,
      (x < b.eval ν ↔ y < b.eval ν) ∧ (b.eval ν < x ↔ b.eval ν < y)) :
    a.eval (RV.extend ν x) ↔ a.eval (RV.extend ν y) := by
  cases a with
  | cmp op l r =>
    let k : ℚ := (split l).1 - (split r).1
    let d := ConstAffineExpr.eval ν (split r).2 - ConstAffineExpr.eval ν (split l).2
    have normalize (z : ℝ) :
        (ConstAffineAtom.cmp op l r).eval (RV.extend ν z) ↔
          (LinearAtom1D.mk (k : ℝ) d op).eval z := by
      simp only [ConstAffineAtom.eval, LinearAtom1D.eval, split_reconstruct,
        k, d, Rat.cast_sub]
      exact cmp_rearrange ..
    rw [normalize x, normalize y]
    apply sorted_cell_sign_invariant _ (((boundary (.cmp op l r)).toList).map (ConstAffineExpr.eval ν))
    · intro hk
      change (k : ℝ) ≠ 0 at hk
      have hkq : k ≠ 0 := by exact_mod_cast hk
      have he : boundary (.cmp op l r) =
          some (.smul k⁻¹ (.sub (split r).2 (split l).2)) := by
        simpa [boundary, k] using hkq
      simp [he, ConstAffineExpr.eval, d, div_eq_mul_inv, mul_comm]
    · intro b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact h e he

theorem sat_congr_boundaries (ν : V → ℝ) (p : QFLinearFormula (Option V)) {x y : ℝ}
    (h : ∀ b ∈ boundaries p,
      (x < b.eval ν ↔ y < b.eval ν) ∧ (b.eval ν < x ↔ b.eval ν < y)) :
    sat (RV.extend ν x) p ↔ sat (RV.extend ν y) p := by
  induction p with
  | atom a => exact atom_sat_congr ν a h
  | neg p ih => exact not_congr (ih h)
  | conj p q ihp ihq =>
      exact and_congr (ihp (fun a ha => h a (List.mem_append_left _ ha)))
        (ihq (fun a ha => h a (List.mem_append_right _ ha)))
  | disj p q ihp ihq =>
      exact or_congr (ihp (fun a ha => h a (List.mem_append_left _ ha)))
        (ihq (fun a ha => h a (List.mem_append_right _ ha)))

def falsum : QFLinearFormula V := .atom (.cmp .eq (.const 0) (.const 1))

def verum : QFLinearFormula V := .atom (.cmp .eq (.const 0) (.const 0))

@[simp] theorem sat_falsum (ν : V → ℝ) : ¬ sat ν (falsum : QFLinearFormula V) := by
  norm_num [falsum, sat, ConstAffineAtom.eval, ConstAffineExpr.eval, CmpOp.eval]

@[simp] theorem sat_verum (ν : V → ℝ) : sat ν (verum : QFLinearFormula V) := by
  rfl

def orAll (ps : List (QFLinearFormula V)) : QFLinearFormula V := ps.foldr .disj falsum

def andAll (ps : List (QFLinearFormula V)) : QFLinearFormula V := ps.foldr .conj verum

@[simp] theorem sat_orAll (ν : V → ℝ) (ps : List (QFLinearFormula V)) :
    sat ν (orAll ps) ↔ ∃ p ∈ ps, sat ν p := by
  induction ps with
  | nil => simp [orAll]
  | cons p ps ih =>
    change (sat ν p ∨ sat ν (orAll ps)) ↔ _
    simp [ih]

@[simp] theorem sat_andAll (ν : V → ℝ) (ps : List (QFLinearFormula V)) :
    sat ν (andAll ps) ↔ ∀ p ∈ ps, sat ν p := by
  induction ps with
  | nil => simp [andAll]
  | cons p ps ih =>
    change (sat ν p ∧ sat ν (andAll ps)) ↔ _
    simp [ih]

/-- Atom count of a quantifier-free linear formula. -/
def atomCount : QFLinearFormula W → Nat
  | .atom _ => 1
  | .neg p => p.atomCount
  | .conj p q | .disj p q => p.atomCount + q.atomCount

/-- Normalized 1D linear atom relative to the bound variable `none` after splitting
and pushing negations inward. -/
inductive NormAtom1D (V : Type) where
  | free : ConstAffineAtom V → NormAtom1D V
  | unit : CmpOp → ConstAffineExpr V → NormAtom1D V
  deriving Repr, DecidableEq

namespace NormAtom1D

def eval (ν : V → ℝ) (z : ℝ) : NormAtom1D V → Prop
  | .free a => a.eval ν
  | .unit θ t => θ.eval z (t.eval ν)

def isUnit : NormAtom1D V → Bool
  | .free _ => false
  | .unit _ _ => true

def boundary? : NormAtom1D V → Option (ConstAffineExpr V)
  | .free _ => none
  | .unit _ t => some t

def lowerObstacle? : NormAtom1D V → Option (ConstAffineExpr V × Bool)
  | .free _ => none
  | .unit .lt _ | .unit .le _ => none
  | .unit .eq t | .unit .ge t => some (t, true)
  | .unit .gt t | .unit .ne t => some (t, false)

end NormAtom1D

def normAtom1D (pos : Bool) (a : ConstAffineAtom (Option V)) : NormAtom1D V :=
  match a with
  | .cmp op l r =>
      let effOp := if pos then op else op.neg
      let xl := split l
      let xr := split r
      let k : ℚ := xl.1 - xr.1
      if k = 0 then
        .free (.cmp effOp xl.2 xr.2)
      else
        let θ := if 0 < k then effOp else effOp.rev
        let t := (xr.2.sub xl.2).smul k⁻¹
        .unit θ t

private theorem normAtom1D_eval (pos : Bool) (ν : V → ℝ) (z : ℝ)
    (a : ConstAffineAtom (Option V)) :
    (normAtom1D pos a).eval ν z ↔
      (if pos then a.eval (RV.extend ν z) else ¬ a.eval (RV.extend ν z)) := by
  cases a with
  | cmp op l r =>
    let effOp : CmpOp := if pos then op else op.neg
    have hEff (x y : ℝ) : effOp.eval x y ↔ (if pos then op.eval x y else ¬ op.eval x y) := by
      cases pos <;> simp [effOp, CmpOp.eval_neg]
    dsimp only [normAtom1D]
    rw [ConstAffineAtom.eval, ← hEff]
    have hsl := split_reconstruct l z ν
    have hsr := split_reconstruct r z ν
    by_cases hk : (split l).1 - (split r).1 = 0
    · simp only [hk, ↓reduceIte, NormAtom1D.eval, ConstAffineAtom.eval]
      have heq : (split l).1 = (split r).1 := sub_eq_zero.mp hk
      rw [hsl, hsr, heq]
      have hadd (c x y : ℝ) : effOp.eval (c + x) (c + y) ↔ effOp.eval x y := by
        cases effOp <;> simp only [CmpOp.eval]
        · constructor <;> intro h <;> linarith
        · exact not_congr ⟨fun h => by linarith, fun h => by linarith⟩
        all_goals constructor <;> intro h <;> linarith
      exact (hadd (((split r).1 : ℝ) * z) ((split l).2.eval ν) ((split r).2.eval ν)).symm
    · have hne : ((split l).1 - (split r).1 : ℝ) ≠ 0 := by exact_mod_cast hk
      have hne' : ((split l).1 : ℝ) - ((split r).1 : ℝ) ≠ 0 := by
        simpa [Rat.cast_sub] using hne
      have h1 :
          effOp.eval (ConstAffineExpr.eval (RV.extend ν z) l)
            (ConstAffineExpr.eval (RV.extend ν z) r) ↔
          effOp.eval (((split l).1 - (split r).1 : ℚ) * z)
            (ConstAffineExpr.eval ν ((split r).2.sub (split l).2)) := by
        rw [hsl, hsr]
        simpa [ConstAffineExpr.eval, Rat.cast_sub, sub_mul] using
          cmp_rearrange effOp ((split l).1 : ℝ) ((split r).1 : ℝ)
            ((split l).2.eval ν) ((split r).2.eval ν) z
      rw [h1, ← signSplit_sound (((split l).1 - (split r).1 : ℚ) : ℝ)
        (ConstAffineExpr.eval ν ((split r).2.sub (split l).2)) effOp z]
      have hd :
          ((ConstAffineExpr.smul ((split l).1 - (split r).1)⁻¹
            (ConstAffineExpr.sub (split r).2 (split l).2)).eval ν) =
          ConstAffineExpr.eval ν (ConstAffineExpr.sub (split r).2 (split l).2) /
            (((split l).1 - (split r).1 : ℚ) : ℝ) := by
        simp [ConstAffineExpr.eval, div_eq_mul_inv, mul_comm]
      by_cases hpos : 0 < (split l).1 - (split r).1
      · have hltR : ((split r).1 : ℝ) < ((split l).1 : ℝ) :=
          Rat.cast_lt.mpr (sub_pos.mp hpos)
        simp [effOp, hk, hpos, hltR, NormAtom1D.eval, signSplitEval, hd]
      · have hnltQ : ¬ ((split r).1 < (split l).1) := fun h => hpos (sub_pos.mpr h)
        have hnltR : ¬ (((split r).1 : ℝ) < ((split l).1 : ℝ)) := by
          intro h
          exact hnltQ (Rat.cast_lt.mp h)
        simp [effOp, hk, hpos, hnltR, NormAtom1D.eval, signSplitEval, hne', hd]

/-- Normalized Negation-Normal-Form formula relative to quantifier variable `none`. -/
inductive NormNNF (V : Type) : Type where
  | atom : NormAtom1D V → NormNNF V
  | conj : NormNNF V → NormNNF V → NormNNF V
  | disj : NormNNF V → NormNNF V → NormNNF V
  deriving Repr

namespace NormNNF

def sat (ν : V → ℝ) (z : ℝ) : NormNNF V → Prop
  | .atom a => a.eval ν z
  | .conj p q => p.sat ν z ∧ q.sat ν z
  | .disj p q => p.sat ν z ∨ q.sat ν z

def zDepAtomCount : NormNNF V → Nat
  | .atom a => if a.isUnit then 1 else 0
  | .conj p q | .disj p q => p.zDepAtomCount + q.zDepAtomCount

def allBoundaries : NormNNF V → List (ConstAffineExpr V)
  | .atom a => a.boundary?.toList
  | .conj p q | .disj p q => p.allBoundaries ++ q.allBoundaries

def AtomsHoldFrom (ν : V → ℝ) (z₀ z₁ : ℝ) : NormNNF V → Prop
  | .atom a => a.eval ν z₀ → a.eval ν z₁
  | .conj p q | .disj p q => p.AtomsHoldFrom ν z₀ z₁ ∧ q.AtomsHoldFrom ν z₀ z₁

theorem sat_of_atomsHoldFrom {q : NormNNF V} {ν : V → ℝ} {z₀ z₁ : ℝ}
    (h : q.AtomsHoldFrom ν z₀ z₁) (hs : q.sat ν z₀) : q.sat ν z₁ := by
  induction q with
  | atom a => exact h hs
  | conj p r ihp ihr => exact ⟨ihp h.1 hs.1, ihr h.2 hs.2⟩
  | disj p r ihp ihr => exact Or.imp (ihp h.1) (ihr h.2) hs

end NormNNF

def normNNF (pos : Bool) : QFLinearFormula (Option V) → NormNNF V
  | .atom a => .atom (normAtom1D pos a)
  | .neg p => normNNF (!pos) p
  | .conj p q =>
      if pos then .conj (normNNF true p) (normNNF true q)
      else .disj (normNNF false p) (normNNF false q)
  | .disj p q =>
      if pos then .disj (normNNF true p) (normNNF true q)
      else .conj (normNNF false p) (normNNF false q)

theorem normNNF_sat (pos : Bool) (ν : V → ℝ) (z : ℝ) (p : QFLinearFormula (Option V)) :
    (normNNF pos p).sat ν z ↔
      (if pos then p.sat (RV.extend ν z) else ¬ p.sat (RV.extend ν z)) := by
  induction p generalizing pos with
  | atom a =>
      simpa [normNNF, NormNNF.sat, QFLinearFormula.sat] using normAtom1D_eval pos ν z a
  | neg p ih =>
      cases pos <;> simp [normNNF, QFLinearFormula.sat, ih]
  | conj p q ihp ihq =>
      cases pos
      · simp only [normNNF, NormNNF.sat, QFLinearFormula.sat, Bool.false_eq_true, ↓reduceIte,
          ihp false, ihq false]
        exact not_and_or.symm
      · simp [normNNF, NormNNF.sat, QFLinearFormula.sat, ihp true, ihq true]
  | disj p q ihp ihq =>
      cases pos
      · simp [normNNF, NormNNF.sat, QFLinearFormula.sat, ihp false, ihq false, not_or]
      · simp [normNNF, NormNNF.sat, QFLinearFormula.sat, ihp true, ihq true]

theorem zDepAtomCount_le_atomCount (pos : Bool) (p : QFLinearFormula (Option V)) :
    (normNNF pos p).zDepAtomCount ≤ p.atomCount := by
  induction p generalizing pos with
  | atom a =>
      cases h : (normAtom1D pos a).isUnit <;> simp [normNNF, NormNNF.zDepAtomCount, atomCount, h]
  | neg p ih =>
      simpa [normNNF, atomCount] using ih (!pos)
  | conj p q ihp ihq =>
      cases pos <;> simpa [normNNF, NormNNF.zDepAtomCount, atomCount] using
        Nat.add_le_add (ihp _) (ihq _)
  | disj p q ihp ihq =>
      cases pos <;> simpa [normNNF, NormNNF.zDepAtomCount, atomCount] using
        Nat.add_le_add (ihp _) (ihq _)

/-- Virtual substitution test term over `NormNNF` (never introduces `ε` or `-∞` in AST). -/
inductive LraVTerm (V : Type) : Type where
  | negInf : LraVTerm V
  | exact : ConstAffineExpr V → LraVTerm V
  | after : ConstAffineExpr V → LraVTerm V
  deriving Repr

def vsubstAtomExact (b : ConstAffineExpr V) : NormAtom1D V → QFLinearFormula V
  | .free a => .atom a
  | .unit θ t => .atom (.cmp θ b t)

def vsubstAtomNegInf : NormAtom1D V → QFLinearFormula V
  | .free a => .atom a
  | .unit .lt _ | .unit .le _ | .unit .ne _ => verum
  | .unit .gt _ | .unit .ge _ | .unit .eq _ => falsum

def vsubstAtomAfter (b : ConstAffineExpr V) : NormAtom1D V → QFLinearFormula V
  | .free a => .atom a
  | .unit .eq _ => falsum
  | .unit .ne _ => verum
  | .unit .lt t | .unit .le t => .atom (.cmp .lt b t)
  | .unit .gt t | .unit .ge t => .atom (.cmp .ge b t)

def vsubstTerm (τ : LraVTerm V) : NormNNF V → QFLinearFormula V
  | .atom a =>
      match τ with
      | .negInf => vsubstAtomNegInf a
      | .exact b => vsubstAtomExact b a
      | .after b => vsubstAtomAfter b a
  | .conj p q => .conj (vsubstTerm τ p) (vsubstTerm τ q)
  | .disj p q => .disj (vsubstTerm τ p) (vsubstTerm τ q)

def NormNNF.lowerObstacles : NormNNF V → List (LraVTerm V)
  | .atom (.free _) => []
  | .atom (.unit .lt _) | .atom (.unit .le _) => []
  | .atom (.unit .eq t) | .atom (.unit .ge t) => [.exact t]
  | .atom (.unit .gt t) | .atom (.unit .ne t) => [.after t]
  | .conj p q | .disj p q => p.lowerObstacles ++ q.lowerObstacles

/-- One-sided NNF Loos–Weispfenning candidate terms: `negInf` plus lower obstacles only
(no upper-bound candidates and zero pairwise midpoints). -/
def vsubstCandidates (q : NormNNF V) : List (LraVTerm V) :=
  .negInf :: q.lowerObstacles

theorem NormNNF.lowerObstacles_length_le (q : NormNNF V) :
    q.lowerObstacles.length ≤ q.zDepAtomCount := by
  induction q with
  | atom a =>
      cases a with
      | free _ => simp [lowerObstacles, zDepAtomCount, NormAtom1D.isUnit]
      | unit op t =>
          cases op <;> simp [lowerObstacles, zDepAtomCount, NormAtom1D.isUnit]
  | conj p q ihp ihq =>
      simpa [lowerObstacles, zDepAtomCount] using Nat.add_le_add ihp ihq
  | disj p q ihp ihq =>
      simpa [lowerObstacles, zDepAtomCount] using Nat.add_le_add ihp ihq

theorem vsubstCandidates_length_le (p : QFLinearFormula (Option V)) :
    (vsubstCandidates (normNNF true p)).length ≤ (normNNF true p).zDepAtomCount + 1 := by
  simpa [vsubstCandidates] using Nat.succ_le_succ (NormNNF.lowerObstacles_length_le (normNNF true p))

theorem vsubstCandidates_length_le_atomCount (p : QFLinearFormula (Option V)) :
    (vsubstCandidates (normNNF true p)).length ≤ p.atomCount + 1 :=
  (vsubstCandidates_length_le p).trans (Nat.succ_le_succ (zDepAtomCount_le_atomCount true p))

private theorem vsubstExact_iff (b : ConstAffineExpr V) (q : NormNNF V) (ν : V → ℝ) :
    sat ν (vsubstTerm (.exact b) q) ↔ q.sat ν (b.eval ν) := by
  induction q with
  | atom a =>
      cases a with
      | free _ => simp [vsubstTerm, vsubstAtomExact, NormNNF.sat, NormAtom1D.eval, sat]
      | unit θ t =>
          cases θ <;> simp [vsubstTerm, vsubstAtomExact, NormNNF.sat, NormAtom1D.eval, sat,
            ConstAffineAtom.eval, CmpOp.eval]
  | conj p r ihp ihr => simp [vsubstTerm, NormNNF.sat, sat, ihp, ihr]
  | disj p r ihp ihr => simp [vsubstTerm, NormNNF.sat, sat, ihp, ihr]

private theorem vsubstNegInf_iff_of_lt (q : NormNNF V) (ν : V → ℝ) {z : ℝ}
    (hz : ∀ t ∈ q.allBoundaries, z < t.eval ν) :
    sat ν (vsubstTerm .negInf q) ↔ q.sat ν z := by
  induction q with
  | atom a =>
      cases a with
      | free _ => simp [vsubstTerm, vsubstAtomNegInf, NormNNF.sat, NormAtom1D.eval, sat]
      | unit θ t =>
          have hlt : z < t.eval ν := hz t (by simp [NormNNF.allBoundaries, NormAtom1D.boundary?])
          cases θ <;> simp [vsubstTerm, vsubstAtomNegInf, NormNNF.sat, NormAtom1D.eval, CmpOp.eval,
            hlt, le_of_lt hlt, ne_of_lt hlt, not_lt_of_gt hlt, not_le_of_gt hlt]
  | conj p r ihp ihr =>
      simp only [vsubstTerm, NormNNF.sat, sat]
      exact and_congr
        (ihp (fun t ht => hz t (List.mem_append_left _ ht)))
        (ihr (fun t ht => hz t (List.mem_append_right _ ht)))
  | disj p r ihp ihr =>
      simp only [vsubstTerm, NormNNF.sat, sat]
      exact or_congr
        (ihp (fun t ht => hz t (List.mem_append_left _ ht)))
        (ihr (fun t ht => hz t (List.mem_append_right _ ht)))

private theorem vsubstAfter_iff_of_gap (b : ConstAffineExpr V) (q : NormNNF V) (ν : V → ℝ)
    {z : ℝ} (hgt : b.eval ν < z)
    (hgap : ∀ t ∈ q.allBoundaries, b.eval ν < t.eval ν → z < t.eval ν) :
    sat ν (vsubstTerm (.after b) q) ↔ q.sat ν z := by
  induction q with
  | atom a =>
      cases a with
      | free _ => simp [vsubstTerm, vsubstAtomAfter, NormNNF.sat, NormAtom1D.eval, sat]
      | unit θ t =>
          have htMem : t ∈ (NormNNF.atom (.unit θ t)).allBoundaries := by
            simp [NormNNF.allBoundaries, NormAtom1D.boundary?]
          have hg := hgap t htMem
          cases θ
          · have hne : z ≠ t.eval ν := by
              by_cases hbt : b.eval ν < t.eval ν
              · exact ne_of_lt (hg hbt)
              · have hle : t.eval ν ≤ b.eval ν := le_of_not_gt hbt
                exact ne_of_gt (lt_of_le_of_lt hle hgt)
            simp [vsubstTerm, vsubstAtomAfter, NormNNF.sat, NormAtom1D.eval, CmpOp.eval, hne]
          · have hne : z ≠ t.eval ν := by
              by_cases hbt : b.eval ν < t.eval ν
              · exact ne_of_lt (hg hbt)
              · have hle : t.eval ν ≤ b.eval ν := le_of_not_gt hbt
                exact ne_of_gt (lt_of_le_of_lt hle hgt)
            simp [vsubstTerm, vsubstAtomAfter, NormNNF.sat, NormAtom1D.eval, CmpOp.eval, hne]
          · simp only [vsubstTerm, vsubstAtomAfter, NormNNF.sat, NormAtom1D.eval, sat,
              ConstAffineAtom.eval, CmpOp.eval]
            exact ⟨fun h => hg h, fun h => by
              by_contra hnb
              linarith⟩
          · simp only [vsubstTerm, vsubstAtomAfter, NormNNF.sat, NormAtom1D.eval, sat,
              ConstAffineAtom.eval, CmpOp.eval]
            exact ⟨fun h => le_of_lt (hg h), fun h => by
              by_contra hnb
              linarith⟩
          · simp only [vsubstTerm, vsubstAtomAfter, NormNNF.sat, NormAtom1D.eval, sat,
              ConstAffineAtom.eval, CmpOp.eval]
            exact ⟨fun h => by linarith, fun h => by
              by_contra hnb
              have := hg (lt_of_not_ge hnb)
              linarith⟩
          · simp only [vsubstTerm, vsubstAtomAfter, NormNNF.sat, NormAtom1D.eval, sat,
              ConstAffineAtom.eval, CmpOp.eval]
            exact ⟨fun h => by linarith, fun h => by
              by_contra hnb
              have := hg (lt_of_not_ge hnb)
              linarith⟩
  | conj p r ihp ihr =>
      simp only [vsubstTerm, NormNNF.sat, sat]
      exact and_congr
        (ihp (fun t ht => hgap t (List.mem_append_left _ ht)))
        (ihr (fun t ht => hgap t (List.mem_append_right _ ht)))
  | disj p r ihp ihr =>
      simp only [vsubstTerm, NormNNF.sat, sat]
      exact or_congr
        (ihp (fun t ht => hgap t (List.mem_append_left _ ht)))
        (ihr (fun t ht => hgap t (List.mem_append_right _ ht)))

private theorem exists_lt_all (rs : List ℝ) : ∃ z : ℝ, ∀ r ∈ rs, z < r := by
  induction rs with
  | nil => exact ⟨0, by simp⟩
  | cons r rs ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨min (r - 1) w, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · linarith [min_le_left (x - 1) w]
      · exact lt_of_le_of_lt (min_le_right (r - 1) w) (hw x hx)

private theorem exists_gt_in_gap (x : ℝ) (rs : List ℝ) :
    ∃ z : ℝ, x < z ∧ ∀ r ∈ rs, x < r → z < r := by
  induction rs with
  | nil => exact ⟨x + 1, by linarith, by simp⟩
  | cons r rs ih =>
      obtain ⟨w, hxw, hw⟩ := ih
      by_cases hr : x < r
      · refine ⟨min ((x + r) / 2) w, lt_min (by linarith) hxw, ?_⟩
        intro y hy hxy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        · exact lt_of_le_of_lt (min_le_right _ _) (hw y hy hxy)
      · refine ⟨w, hxw, ?_⟩
        intro y hy hxy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact (hr hxy).elim
        · exact hw y hy hxy

private theorem vsubstTerm_sound (τ : LraVTerm V) (q : NormNNF V) (ν : V → ℝ) :
    sat ν (vsubstTerm τ q) → ∃ z : ℝ, q.sat ν z := by
  cases τ with
  | negInf =>
      intro h
      obtain ⟨z, hz⟩ := exists_lt_all (q.allBoundaries.map (ConstAffineExpr.eval ν))
      refine ⟨z, (vsubstNegInf_iff_of_lt q ν ?_).mp h⟩
      intro t ht
      exact hz (t.eval ν) (List.mem_map.mpr ⟨t, ht, rfl⟩)
  | exact b =>
      intro h
      exact ⟨b.eval ν, (vsubstExact_iff b q ν).mp h⟩
  | after b =>
      intro h
      obtain ⟨z, hgt, hgap⟩ := exists_gt_in_gap (b.eval ν) (q.allBoundaries.map (ConstAffineExpr.eval ν))
      refine ⟨z, (vsubstAfter_iff_of_gap b q ν hgt ?_).mp h⟩
      intro t ht hbt
      exact hgap (t.eval ν) (List.mem_map.mpr ⟨t, ht, rfl⟩) hbt

private noncomputable def NormNNF.actObstacles (ν : V → ℝ) (z₀ : ℝ) :
    NormNNF V → List (ConstAffineExpr V × Bool)
  | .atom (.free _) => []
  | .atom (.unit .lt _) | .atom (.unit .le _) => []
  | .atom (.unit .eq t) | .atom (.unit .ge t) =>
      if t.eval ν ≤ z₀ then [(t, true)] else []
  | .atom (.unit .gt t) | .atom (.unit .ne t) =>
      if t.eval ν < z₀ then [(t, false)] else []
  | .conj p q | .disj p q => p.actObstacles ν z₀ ++ q.actObstacles ν z₀

private theorem mem_lowerObstacles_of_mem_actObstacles {ν : V → ℝ} {z₀ : ℝ} {q : NormNNF V}
    {t : ConstAffineExpr V} {isExact : Bool} (h : (t, isExact) ∈ q.actObstacles ν z₀) :
    (if isExact then LraVTerm.exact t else LraVTerm.after t) ∈ q.lowerObstacles ∧
      (if isExact then t.eval ν ≤ z₀ else t.eval ν < z₀) := by
  induction q with
  | atom a =>
      cases a with
      | free _ => simp [NormNNF.actObstacles] at h
      | unit θ s =>
          cases θ <;> simp [NormNNF.actObstacles, NormNNF.lowerObstacles] at h ⊢
          · rcases h with ⟨hle, rfl, rfl⟩; exact ⟨rfl, hle⟩
          · rcases h with ⟨hlt, rfl, rfl⟩; exact ⟨rfl, hlt⟩
          · rcases h with ⟨hlt, rfl, rfl⟩; exact ⟨rfl, hlt⟩
          · rcases h with ⟨hle, rfl, rfl⟩; exact ⟨rfl, hle⟩
  | conj p r ihp ihr =>
      simp only [NormNNF.actObstacles, NormNNF.lowerObstacles, List.mem_append] at h ⊢
      rcases h with hp | hr
      · obtain ⟨hm, hb⟩ := ihp hp
        exact ⟨Or.inl hm, hb⟩
      · obtain ⟨hm, hb⟩ := ihr hr
        exact ⟨Or.inr hm, hb⟩
  | disj p r ihp ihr =>
      simp only [NormNNF.actObstacles, NormNNF.lowerObstacles, List.mem_append] at h ⊢
      rcases h with hp | hr
      · obtain ⟨hm, hb⟩ := ihp hp
        exact ⟨Or.inl hm, hb⟩
      · obtain ⟨hm, hb⟩ := ihr hr
        exact ⟨Or.inr hm, hb⟩

private theorem atomsHoldFrom_of_act_nil {q : NormNNF V} {ν : V → ℝ} {z₀ z₁ : ℝ}
    (hnil : q.actObstacles ν z₀ = []) (hlt : z₁ < z₀)
    (hz₁ : ∀ b ∈ q.allBoundaries, z₁ < b.eval ν) :
    q.AtomsHoldFrom ν z₀ z₁ := by
  induction q with
  | atom a =>
      cases a with
      | free _ => exact id
      | unit θ t =>
          have htb : z₁ < t.eval ν := hz₁ t (by simp [NormNNF.allBoundaries, NormAtom1D.boundary?])
          intro ha
          cases θ <;> simp only [NormAtom1D.eval, CmpOp.eval] at ha ⊢
          · have : t.eval ν ≤ z₀ := ha.ge
            simp [NormNNF.actObstacles, this] at hnil
          · exact ne_of_lt htb
          · exact lt_trans hlt ha
          · exact le_of_lt (lt_of_lt_of_le hlt ha)
          · have : t.eval ν < z₀ := ha
            simp [NormNNF.actObstacles, this] at hnil
          · have : t.eval ν ≤ z₀ := ha
            simp [NormNNF.actObstacles, this] at hnil
  | conj p r ihp ihr =>
      simp only [NormNNF.actObstacles, List.append_eq_nil_iff] at hnil
      exact ⟨ihp hnil.1 (fun b hb => hz₁ b (List.mem_append_left _ hb)),
        ihr hnil.2 (fun b hb => hz₁ b (List.mem_append_right _ hb))⟩
  | disj p r ihp ihr =>
      simp only [NormNNF.actObstacles, List.append_eq_nil_iff] at hnil
      exact ⟨ihp hnil.1 (fun b hb => hz₁ b (List.mem_append_left _ hb)),
        ihr hnil.2 (fun b hb => hz₁ b (List.mem_append_right _ hb))⟩

private theorem atomsHoldFrom_of_best_after {q : NormNNF V} {ν : V → ℝ}
    {tstar : ConstAffineExpr V} {z₀ z₁ : ℝ}
    (htz : tstar.eval ν < z₁) (hz₀ : z₁ < z₀)
    (hgap : ∀ b ∈ q.allBoundaries, tstar.eval ν < b.eval ν → z₁ < b.eval ν)
    (hmax : ∀ x ∈ q.actObstacles ν z₀, x.1.eval ν ≤ tstar.eval ν) :
    q.AtomsHoldFrom ν z₀ z₁ := by
  induction q with
  | atom a =>
      cases a with
      | free _ => exact id
      | unit θ t =>
          intro ha
          cases θ <;> simp only [NormAtom1D.eval, CmpOp.eval] at ha ⊢
          · have hle : t.eval ν ≤ tstar.eval ν :=
              hmax (t, true) (by simp [NormNNF.actObstacles, ha.ge])
            linarith
          · by_cases hlt : t.eval ν < z₀
            · have hle : t.eval ν ≤ tstar.eval ν :=
                hmax (t, false) (by simp [NormNNF.actObstacles, hlt])
              exact ne_of_gt (lt_of_le_of_lt hle htz)
            · have hgt : z₀ < t.eval ν := lt_of_le_of_ne (le_of_not_gt hlt) ha
              exact ne_of_lt (lt_trans hz₀ hgt)
          · exact lt_trans hz₀ ha
          · exact le_of_lt (lt_of_lt_of_le hz₀ ha)
          · have hle : t.eval ν ≤ tstar.eval ν :=
              hmax (t, false) (by simp [NormNNF.actObstacles, ha])
            exact lt_of_le_of_lt hle htz
          · have hle : t.eval ν ≤ tstar.eval ν :=
              hmax (t, true) (by simp [NormNNF.actObstacles, ha])
            exact le_of_lt (lt_of_le_of_lt hle htz)
  | conj p r ihp ihr =>
      exact ⟨ihp (fun b hb => hgap b (List.mem_append_left _ hb))
          (fun x hx => hmax x (List.mem_append_left _ hx)),
        ihr (fun b hb => hgap b (List.mem_append_right _ hb))
          (fun x hx => hmax x (List.mem_append_right _ hx))⟩
  | disj p r ihp ihr =>
      exact ⟨ihp (fun b hb => hgap b (List.mem_append_left _ hb))
          (fun x hx => hmax x (List.mem_append_left _ hx)),
        ihr (fun b hb => hgap b (List.mem_append_right _ hb))
          (fun x hx => hmax x (List.mem_append_right _ hx))⟩

private theorem atomsHoldFrom_of_best_exact {q : NormNNF V} {ν : V → ℝ} {z₀ z₁ : ℝ}
    (hz₀ : z₁ ≤ z₀)
    (hmax : ∀ x ∈ q.actObstacles ν z₀, x.1.eval ν ≤ z₁)
    (hstrict : ∀ x ∈ q.actObstacles ν z₀, x.2 = false → x.1.eval ν < z₁) :
    q.AtomsHoldFrom ν z₀ z₁ := by
  induction q with
  | atom a =>
      cases a with
      | free _ => exact id
      | unit θ t =>
          intro ha
          cases θ <;> simp only [NormAtom1D.eval, CmpOp.eval] at ha ⊢
          · have hle : t.eval ν ≤ z₁ :=
              hmax (t, true) (by simp [NormNNF.actObstacles, ha.ge])
            linarith
          · by_cases hlt : t.eval ν < z₀
            · have hslt : t.eval ν < z₁ :=
                hstrict (t, false) (by simp [NormNNF.actObstacles, hlt]) rfl
              exact ne_of_gt hslt
            · have hgt : z₀ < t.eval ν := lt_of_le_of_ne (le_of_not_gt hlt) ha
              exact ne_of_lt (lt_of_le_of_lt hz₀ hgt)
          · exact lt_of_le_of_lt hz₀ ha
          · exact le_trans hz₀ ha
          · exact hstrict (t, false) (by simp [NormNNF.actObstacles, ha]) rfl
          · exact hmax (t, true) (by simp [NormNNF.actObstacles, ha])
  | conj p r ihp ihr =>
      exact ⟨ihp (fun x hx => hmax x (List.mem_append_left _ hx))
          (fun x hx => hstrict x (List.mem_append_left _ hx)),
        ihr (fun x hx => hmax x (List.mem_append_right _ hx))
          (fun x hx => hstrict x (List.mem_append_right _ hx))⟩
  | disj p r ihp ihr =>
      exact ⟨ihp (fun x hx => hmax x (List.mem_append_left _ hx))
          (fun x hx => hstrict x (List.mem_append_left _ hx)),
        ihr (fun x hx => hmax x (List.mem_append_right _ hx))
          (fun x hx => hstrict x (List.mem_append_right _ hx))⟩

private theorem exists_best_obstacle (ν : V → ℝ) :
    ∀ xs : List (ConstAffineExpr V × Bool), xs ≠ [] →
      ∃ best ∈ xs, ∀ x ∈ xs,
        x.1.eval ν ≤ best.1.eval ν ∧ (x.1.eval ν = best.1.eval ν → x.2 = false → best.2 = false)
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton.mpr rfl, fun x hx => by
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨le_rfl, fun _ hfalse => hfalse⟩⟩
  | a :: b :: xs, _ => by
      obtain ⟨tailBest, hmem, htail⟩ := exists_best_obstacle ν (b :: xs) (by simp)
      rcases lt_trichotomy (a.1.eval ν) (tailBest.1.eval ν) with hlt | heq | hgt
      · refine ⟨tailBest, List.mem_cons_of_mem _ hmem, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
        · exact htail x hx
      · by_cases ha : a.2 = false
        · refine ⟨a, List.mem_cons_self, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨le_rfl, fun _ _ => ha⟩
          · obtain ⟨hle, _⟩ := htail x hx
            exact ⟨hle.trans heq.symm.le, fun _ _ => ha⟩
        · refine ⟨tailBest, List.mem_cons_of_mem _ hmem, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨heq.le, fun _ hfalse => (ha hfalse).elim⟩
          · exact htail x hx
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨le_rfl, fun _ hfalse => hfalse⟩
        · obtain ⟨hle, _⟩ := htail x hx
          have hxlt : x.1.eval ν < a.1.eval ν := lt_of_le_of_lt hle hgt
          exact ⟨hxlt.le, fun he => (hxlt.ne he).elim⟩

private theorem exists_vsubstCandidate_of_sat (q : NormNNF V) (ν : V → ℝ) {z₀ : ℝ}
    (hsat : q.sat ν z₀) :
    ∃ τ ∈ vsubstCandidates q, sat ν (vsubstTerm τ q) := by
  by_cases hnil : q.actObstacles ν z₀ = []
  · obtain ⟨z₁, hz₁⟩ := exists_lt_all (z₀ :: q.allBoundaries.map (ConstAffineExpr.eval ν))
    have hlt0 : z₁ < z₀ := hz₁ z₀ (by simp)
    have hbd : ∀ t ∈ q.allBoundaries, z₁ < t.eval ν :=
      fun t ht => hz₁ (t.eval ν) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    have hsat1 : q.sat ν z₁ :=
      NormNNF.sat_of_atomsHoldFrom (atomsHoldFrom_of_act_nil hnil hlt0 hbd) hsat
    exact ⟨.negInf, List.mem_cons_self, (vsubstNegInf_iff_of_lt q ν hbd).mpr hsat1⟩
  · obtain ⟨best, hbestMem, hbestProp⟩ := exists_best_obstacle ν (q.actObstacles ν z₀) hnil
    obtain ⟨hmLower, hbound⟩ := mem_lowerObstacles_of_mem_actObstacles hbestMem
    rcases best with ⟨bstar, isExact⟩
    cases isExact
    · obtain ⟨z₁, hgt1, hgap1⟩ :=
        exists_gt_in_gap (bstar.eval ν) (z₀ :: q.allBoundaries.map (ConstAffineExpr.eval ν))
      have hz₀ : z₁ < z₀ := hgap1 z₀ (by simp) hbound
      have hgapBd : ∀ t ∈ q.allBoundaries, bstar.eval ν < t.eval ν → z₁ < t.eval ν :=
        fun t ht hbt =>
          hgap1 (t.eval ν) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) hbt
      have hmax : ∀ x ∈ q.actObstacles ν z₀, x.1.eval ν ≤ bstar.eval ν :=
        fun x hx => (hbestProp x hx).1
      have hsat1 : q.sat ν z₁ :=
        NormNNF.sat_of_atomsHoldFrom (atomsHoldFrom_of_best_after hgt1 hz₀ hgapBd hmax) hsat
      refine ⟨.after bstar, List.mem_cons_of_mem _ ?_,
        (vsubstAfter_iff_of_gap bstar q ν hgt1 hgapBd).mpr hsat1⟩
      simpa using hmLower
    · have hmax : ∀ x ∈ q.actObstacles ν z₀, x.1.eval ν ≤ bstar.eval ν :=
        fun x hx => (hbestProp x hx).1
      have hstrict : ∀ x ∈ q.actObstacles ν z₀, x.2 = false → x.1.eval ν < bstar.eval ν := by
        intro x hx hxf
        rcases lt_or_eq_of_le (hmax x hx) with hlt | heq
        · exact hlt
        · have hf : true = false := (hbestProp x hx).2 heq hxf
          cases hf
      have hsat1 : q.sat ν (bstar.eval ν) :=
        NormNNF.sat_of_atomsHoldFrom (atomsHoldFrom_of_best_exact hbound hmax hstrict) hsat
      refine ⟨.exact bstar, List.mem_cons_of_mem _ ?_,
        (vsubstExact_iff bstar q ν).mpr hsat1⟩
      simpa using hmLower

def symbolicElim1 (p : QFLinearFormula (Option V)) : QFLinearFormula V :=
  let q := normNNF true p
  orAll ((vsubstCandidates q).map (fun τ => vsubstTerm τ q))

theorem symbolicElim1_sound (p : QFLinearFormula (Option V)) (ν : V → ℝ) :
    (∃ z : ℝ, sat (RV.extend ν z) p) ↔ sat ν (symbolicElim1 p) := by
  simp only [symbolicElim1, sat_orAll, List.mem_map]
  constructor
  · rintro ⟨z, hz⟩
    have hqz : (normNNF true p).sat ν z := (normNNF_sat true ν z p).mpr hz
    obtain ⟨τ, hτ, hsub⟩ := exists_vsubstCandidate_of_sat (normNNF true p) ν hqz
    exact ⟨vsubstTerm τ (normNNF true p), ⟨τ, hτ, rfl⟩, hsub⟩
  · rintro ⟨_, ⟨τ, _, rfl⟩, hsub⟩
    obtain ⟨z, hz⟩ := vsubstTerm_sound τ (normNNF true p) ν hsub
    exact ⟨z, (normNNF_sat true ν z p).mp hz⟩

/-- The variable type of a matrix under n successive Option binders. -/
abbrev Bind (V : Type) : Nat → Type
  | 0 => V
  | n + 1 => Option (Bind V n)

def symbolicElimMany : (n : Nat) → QFLinearFormula (Bind V n) → QFLinearFormula V
  | 0, p => p
  | n + 1, p => symbolicElimMany n (symbolicElim1 p)

def ExistsMany : (n : Nat) → (V → ℝ) → ((Bind V n → ℝ) → Prop) → Prop
  | 0, ν, p => p ν
  | n + 1, ν, p => ExistsMany n ν (fun ρ => ∃ z : ℝ, p (RV.extend ρ z))

private theorem existsMany_congr (n : Nat) (ν : V → ℝ) {a b : (Bind V n → ℝ) → Prop}
    (h : ∀ ρ, a ρ ↔ b ρ) : ExistsMany n ν a ↔ ExistsMany n ν b := by
  induction n with
  | zero => exact h ν
  | succ n ih =>
      apply ih
      intro ρ
      exact exists_congr (fun z => h (RV.extend ρ z))

theorem symbolicElimMany_sound (n : Nat) (p : QFLinearFormula (Bind V n)) (ν : V → ℝ) :
    ExistsMany n ν (fun ρ => sat ρ p) ↔ sat ν (symbolicElimMany n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact (existsMany_congr n ν (symbolicElim1_sound p)).trans (ih (symbolicElim1 p))

end QFLinearFormula

open QFLinearFormula in
def m1Matrix : QFLinearFormula (Bind Empty 2) :=
  .conj (.atom (.cmp .eq (.var none) (.var (some none))))
    (.atom (.cmp .eq (.var none) (.sub (.const 4) (.var (some none)))))

open QFLinearFormula in
theorem nested_example_m1 :
    (∀ x : ℝ, sat (RV.extend (fun v : Empty => nomatch v) x) (symbolicElim1 m1Matrix) ↔ x = 2) ∧
    evalQFormula (fun v : Empty => nomatch v) (symbolicElimMany 2 m1Matrix) = true := by
  have inner (x : ℝ) :
      sat (RV.extend (fun v : Empty => nomatch v) x) (symbolicElim1 m1Matrix) ↔ x = 2 := by
    rw [← symbolicElim1_sound]
    change (∃ y : ℝ, y = x ∧ y = (↑(4 : ℚ) : ℝ) - x) ↔ x = 2
    constructor
    · rintro ⟨y, hy, hy'⟩
      norm_num at hy'
      linarith
    · rintro rfl
      exact ⟨2, rfl, by norm_num⟩
  refine ⟨inner, ?_⟩
  rw [evalQ_iff, ← symbolicElimMany_sound]
  change ∃ x y : ℝ, y = x ∧ y = (↑(4 : ℚ) : ℝ) - x
  exact ⟨2, 2, rfl, by norm_num⟩

abbrev evalQF (ν : V → ℝ) (p : QFLinearFormula V) : Prop := p.sat ν

export QFLinearFormula (symbolicElim1 symbolicElim1_sound symbolicElimMany symbolicElimMany_sound)

end CRV
