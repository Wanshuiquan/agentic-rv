import PresburgerModel

namespace LeanVerus.Presburger

/-- De Bruijn environment capacity used by the Rust checks. The final bound
models the intentional saturation of the usize-sized result. -/
def varReq (limit depth v : Nat) : Nat := min limit (v + 1 - depth)

theorem varReq_below_depth {limit depth v : Nat} (h : v < depth) : varReq limit depth v = 0 := by
  unfold varReq
  omega

theorem varReq_above_depth {limit depth v : Nat} (h : depth ≤ v) :
    varReq limit depth v = min limit (v - depth + 1) := by
  unfold varReq
  omega

def polyEnvLen (limit depth : Nat) (ix : V → Nat) : CRV.IntPoly V → Nat
  | .const _ => 0
  | .var v => varReq limit depth (ix v)
  | .add a b | .sub a b | .mul a b => max (polyEnvLen limit depth ix a) (polyEnvLen limit depth ix b)

def affineEnvLen (limit depth : Nat) (ix : V → Nat) : CRV.ConstIntAffineExpr V → Nat
  | .const _ => 0
  | .var v => varReq limit depth (ix v)
  | .add a b | .sub a b => max (affineEnvLen limit depth ix a) (affineEnvLen limit depth ix b)
  | .smul _ p => affineEnvLen limit depth ix p

def atomEnvLen (limit depth : Nat) (ix : V → Nat) : CRV.IntArithAtom V → Nat
  | .cmp _ a b => max (polyEnvLen limit depth ix a) (polyEnvLen limit depth ix b)
  | .congr p _ _ _ => polyEnvLen limit depth ix p

def constAtomEnvLen (limit depth : Nat) (ix : V → Nat) : CRV.ConstIntAtom V → Nat
  | .cmp _ a b => max (affineEnvLen limit depth ix a) (affineEnvLen limit depth ix b)
  | .congr p _ _ _ => affineEnvLen limit depth ix p

def slopeEnvLen (limit depth : Nat) (ix : V → Nat) (p : Option (CRV.IntPoly V)) : Nat :=
  p.elim 0 (polyEnvLen limit depth ix)

def parametricAtomEnvLen (limit depth : Nat) (ix : V → Nat) : CRV.ParametricLiaAtom V → Nat
  | .cmp slope bound _ => max (slopeEnvLen limit depth ix slope) (polyEnvLen limit depth ix bound)
  | .congr slope intercept _ _ _ =>
      max (slopeEnvLen limit depth ix slope) (polyEnvLen limit depth ix intercept)

def parametricEnvLen (limit depth : Nat) (ix : V → Nat) : CRV.ParametricLiaMatrix V → Nat
  | .atom a => parametricAtomEnvLen limit depth ix a
  | .neg p => parametricEnvLen limit depth ix p
  | .conj p q | .disj p q => max (parametricEnvLen limit depth ix p) (parametricEnvLen limit depth ix q)

def tupleEnvLen (required : A → Nat) {n : Nat} (tuple : Fin n → A) : Nat :=
  (List.finRange n).foldl (fun acc k => max acc (required (tuple k))) 0

def formulaEnvLen {σ : RV.Vocabulary} (limit : Nat) :
    {V : Type} → Nat → (V → Nat) → CRV.IntFormula σ V → Nat
  | _, depth, ix, .atom a => atomEnvLen limit depth ix a
  | _, depth, ix, .rel _ xs => tupleEnvLen (fun v => varReq limit depth (ix v)) xs
  | _, depth, ix, .tp v => varReq limit depth (ix v)
  | _, depth, ix, .neg p | _, depth, ix, .prev _ p | _, depth, ix, .once _ p
  | _, depth, ix, .next _ p | _, depth, ix, .eventually _ p => formulaEnvLen limit depth ix p
  | _, depth, ix, .conj p q | _, depth, ix, .disj p q | _, depth, ix, .since _ p q
  | _, depth, ix, .until _ p q => max (formulaEnvLen limit depth ix p) (formulaEnvLen limit depth ix q)
  | _, depth, ix, .exAdom p | _, depth, ix, .exZ p =>
      formulaEnvLen limit (depth + 1) (binderIndex ix) p

def queryEnvLen {σ : RV.Vocabulary} (limit : Nat) :
    {V : Type} → Nat → (V → Nat) → CRV.LiaQueryPlan σ V → Nat
  | _, depth, ix, .atom a => constAtomEnvLen limit depth ix a
  | _, depth, ix, .rel _ xs => tupleEnvLen (affineEnvLen limit depth ix) xs
  | _, depth, ix, .tp v => varReq limit depth (ix v)
  | _, depth, ix, .neg p | _, depth, ix, .prev _ p | _, depth, ix, .once _ p
  | _, depth, ix, .next _ p | _, depth, ix, .eventually _ p => queryEnvLen limit depth ix p
  | _, depth, ix, .conj p q | _, depth, ix, .disj p q | _, depth, ix, .since _ p q
  | _, depth, ix, .until _ p q => max (queryEnvLen limit depth ix p) (queryEnvLen limit depth ix q)
  | _, depth, ix, .adom p | _, depth, ix, .project p =>
      queryEnvLen limit (depth + 1) (binderIndex ix) p

def executableEnvLen {σ : RV.Vocabulary} (limit : Nat) :
    {V : Type} → Nat → (V → Nat) → CRV.LiaExecutableQuery σ V → Nat
  | _, depth, ix, .affine p => queryEnvLen limit depth ix p
  | _, depth, ix, .parametric p => parametricEnvLen limit depth ix p
  | _, depth, ix, .neg p | _, depth, ix, .prev _ p | _, depth, ix, .once _ p
  | _, depth, ix, .next _ p | _, depth, ix, .eventually _ p => executableEnvLen limit depth ix p
  | _, depth, ix, .conj p q | _, depth, ix, .disj p q | _, depth, ix, .since _ p q
  | _, depth, ix, .until _ p q => max (executableEnvLen limit depth ix p) (executableEnvLen limit depth ix q)
  | _, depth, ix, .adom p => executableEnvLen limit (depth + 1) (binderIndex ix) p

def formulaMinEnvLen {σ : RV.Vocabulary} {V : Type} (limit : Nat) (ix : V → Nat)
    (f : CRV.IntFormula σ V) : Nat := formulaEnvLen limit 0 ix f

def executableMinEnvLen {σ : RV.Vocabulary} {V : Type} (limit : Nat) (ix : V → Nat)
    (f : CRV.LiaExecutableQuery σ V) : Nat := executableEnvLen limit 0 ix f

end LeanVerus.Presburger
