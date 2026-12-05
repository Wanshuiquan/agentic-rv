module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.SortedCells

@[expose] public section
namespace CRV

open RV

structure ParamSplit (V : Type) where
  slope : Option (RV.Poly V)
  intercept : RV.Poly V

def addSplit (a b : ParamSplit V) : ParamSplit V :=
  { slope := match a.slope, b.slope with
      | none, s => s
      | s, none => s
      | some p, some q => some (.add p q)
    intercept := .add a.intercept b.intercept }

def subSplit (a b : ParamSplit V) : ParamSplit V :=
  { slope := match a.slope, b.slope with
      | none, none => none
      | some p, none => some p
      | none, some q => some (.sub (.const 0) q)
      | some p, some q => some (.sub p q)
    intercept := .sub a.intercept b.intercept }

def scaleSplit (a : RV.Poly V) (b : ParamSplit V) : ParamSplit V :=
  { slope := b.slope.map (.mul a)
    intercept := .mul a b.intercept }

def decompose : RV.Poly (Option V) → Option (ParamSplit V)
  | .var none => some { slope := some (.const 1), intercept := .const 0 }
  | .var (some v) => some { slope := none, intercept := .var v }
  | .const q => some { slope := none, intercept := .const q }
  | .add p q => do
      let a ← decompose p
      let b ← decompose q
      pure (addSplit a b)
  | .sub p q => do
      let a ← decompose p
      let b ← decompose q
      pure (subSplit a b)
  | .mul p q => do
      let a ← decompose p
      let b ← decompose q
      match a.slope, b.slope with
      | some _, some _ => none
      | none, _ => pure (scaleSplit a.intercept b)
      | _, none => pure (scaleSplit b.intercept a)

theorem decompose_sound (p : RV.Poly (Option V)) (ν : V → ℝ) (z : ℝ)
    (s : ParamSplit V) (h : decompose p = some s) :
    RV.Poly.eval (RV.extend ν z) p =
      (s.slope.map (fun q => RV.Poly.eval ν q)).getD 0 * z + RV.Poly.eval ν s.intercept := by
  induction p generalizing s with
  | var x => cases x <;> simp [decompose] at h ⊢ <;> subst s <;> simp [RV.Poly.eval]
  | const q => simp [decompose] at h ⊢; subst s; simp [RV.Poly.eval]
  | add p q ihp ihq =>
      simp only [decompose, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [RV.Poly.eval]
      rw [ihp a ha, ihq b hb]
      cases haS : a.slope <;> cases hbS : b.slope <;>
        simp [haS, hbS, addSplit, RV.Poly.eval] <;> ring
  | sub p q ihp ihq =>
      simp only [decompose, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [RV.Poly.eval]
      rw [ihp a ha, ihq b hb]
      cases haS : a.slope <;> cases hbS : b.slope <;>
        simp [haS, hbS, subSplit, RV.Poly.eval] <;> ring
  | mul p q ihp ihq =>
      simp only [decompose, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def] at h
      obtain ⟨a, ha, b, hb, hab⟩ := h
      simp only [RV.Poly.eval]
      rw [ihp a ha, ihq b hb]
      cases haS : a.slope <;> cases hbS : b.slope <;>
        simp [haS, hbS] at hab <;> cases hab <;>
          simp [haS, hbS, scaleSplit, RV.Poly.eval] <;> ring

structure ParametricAtom (V : Type) where
  coefficient : Option (RV.Poly V)
  bound : RV.Poly V
  op : CmpOp

def evalRat (ν : V → ℚ) : RV.Poly V → ℚ
  | .var v => ν v
  | .const q => q
  | .add p q => evalRat ν p + evalRat ν q
  | .sub p q => evalRat ν p - evalRat ν q
  | .mul p q => evalRat ν p * evalRat ν q

theorem evalRat_cast (ν : V → ℚ) (p : RV.Poly V) :
    (evalRat ν p : ℝ) = RV.Poly.eval (fun v => (ν v : ℝ)) p := by
  induction p <;> simp [evalRat, RV.Poly.eval, *]

def compileParamCmp (op : CmpOp) (p q : RV.Poly (Option V)) : Option (ParametricAtom V) :=
  (decompose (.sub p q)).map (fun a => ⟨a.slope, .sub (.const 0) a.intercept, op⟩)

def compileParamAtom : ArithAtom (Option V) → Option (ParametricAtom V)
  | .eq p q => compileParamCmp .eq p q
  | .ne p q => compileParamCmp .ne p q
  | .lt p q => compileParamCmp .lt p q
  | .le p q => compileParamCmp .le p q
  | .gt p q => compileParamCmp .gt p q
  | .ge p q => compileParamCmp .ge p q

def ParametricAtom.instantiate (a : ParametricAtom V) (ν : V → ℚ) : LinearAtom1D ℚ :=
  { A := a.coefficient.map (fun p => evalRat ν p) |>.getD 0
    B := evalRat ν a.bound
    op := a.op }

private theorem cmp_sub_zero (op : CmpOp) (x y : ℝ) :
    op.eval x y ↔ op.eval (x - y) 0 := by
  cases op <;> simp only [CmpOp.eval]
  · constructor <;> intro h <;> linarith
  · constructor
    · intro h e; apply h; linarith
    · intro h e; apply h; linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

private theorem cmp_shift (op : CmpOp) (a i z : ℝ) :
    op.eval (a * z + i) 0 ↔ op.eval (a * z) (-i) := by
  cases op <;> simp only [CmpOp.eval]
  · constructor <;> intro h <;> linarith
  · constructor
    · intro h e; apply h; linarith
    · intro h e; apply h; linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

def ParametricAtom.holds (a : ParametricAtom V) (ν : V → ℝ) (z : ℝ) : Prop :=
  a.op.eval ((a.coefficient.map (fun q => q.eval ν)).getD 0 * z) (a.bound.eval ν)

private theorem compileParamCmp_sound (op : CmpOp) (p q : RV.Poly (Option V))
    (ν : V → ℝ) (z : ℝ) {a : ParametricAtom V} (h : compileParamCmp op p q = some a) :
    op.eval (p.eval (RV.extend ν z)) (q.eval (RV.extend ν z)) ↔ a.holds ν z := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hd := decompose_sound (.sub p q) ν z s hs
  calc
    _ ↔ op.eval ((RV.Poly.sub p q).eval (RV.extend ν z)) 0 := cmp_sub_zero ..
    _ ↔ _ := by
      rw [hd]
      simpa [ParametricAtom.holds, RV.Poly.eval] using
        cmp_shift op ((s.slope.map (RV.Poly.eval ν)).getD 0) (s.intercept.eval ν) z

theorem compileParamAtom_sound (a : ArithAtom (Option V)) (ν : V → ℝ) (z : ℝ)
    (pa : ParametricAtom V) (h : compileParamAtom a = some pa) :
    a.eval (RV.extend ν z) ↔ pa.holds ν z := by
  cases a <;> exact compileParamCmp_sound _ _ _ ν z h

theorem ParametricAtom.instantiate_sound (a : ParametricAtom V) (ν : V → ℚ) (z : ℝ) :
    (BoolLRA.atom (V := V) (a.instantiate ν)).evalR z ↔
      a.holds (fun v => (ν v : ℝ)) z := by
  obtain ⟨coefficient, bound, op⟩ := a
  cases coefficient <;> simp [ParametricAtom.instantiate, ParametricAtom.holds, BoolLRA.evalR, evalRat_cast]

end CRV
