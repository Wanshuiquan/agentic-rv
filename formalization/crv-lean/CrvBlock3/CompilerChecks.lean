module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.SymbolicNested

@[expose] public section

namespace CRV

open RV

def polyConstant : RV.Poly V → Option ℚ
  | .const q => some q
  | .var _ => none
  | .add a b => return (← polyConstant a) + (← polyConstant b)
  | .sub a b => return (← polyConstant a) - (← polyConstant b)
  | .mul a b => return (← polyConstant a) * (← polyConstant b)

private theorem polyConstant_sound (ν : V → ℝ) {p : RV.Poly V} {q : ℚ}
    (h : polyConstant p = some q) : p.eval ν = q := by
  induction p generalizing q <;> simp only [polyConstant, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
  case const r => exact h ▸ rfl
  all_goals
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [RV.Poly.eval, *, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]

/-- Linearize sums, differences and multiplication by a closed rational expression. -/
def compileAffineExpr : RV.Poly V → Option (ConstAffineExpr V)
  | .const q => some (.const q)
  | .var v => some (.var v)
  | .add a b => return .add (← compileAffineExpr a) (← compileAffineExpr b)
  | .sub a b => return .sub (← compileAffineExpr a) (← compileAffineExpr b)
  | .mul a b =>
      match polyConstant a with
      | some q => return .smul q (← compileAffineExpr b)
      | none => do
        let q ← polyConstant b
        return .smul q (← compileAffineExpr a)

theorem compileAffineExpr_sound (ν : V → ℝ) {p : RV.Poly V} {a : ConstAffineExpr V}
    (h : compileAffineExpr p = some a) : a.eval ν = p.eval ν := by
  induction p generalizing a with
  | const q => cases h; rfl
  | var v => cases h; rfl
  | add p q hp hq =>
      simp only [compileAffineExpr, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [ConstAffineExpr.eval, RV.Poly.eval, hp ha, hq hb]
  | sub p q hp hq =>
      simp only [compileAffineExpr, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [ConstAffineExpr.eval, RV.Poly.eval, hp ha, hq hb]
  | mul p q hp hq =>
      cases hr : polyConstant p with
      | some r =>
          rw [compileAffineExpr, hr] at h
          simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨b, hb, rfl⟩ := h
          simp [ConstAffineExpr.eval, RV.Poly.eval, hq hb, polyConstant_sound ν hr]
      | none =>
          rw [compileAffineExpr, hr] at h
          simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨r, hr', b, hb, rfl⟩ := h
          simp [ConstAffineExpr.eval, RV.Poly.eval, hp hb, polyConstant_sound ν hr', mul_comm]

def compileComparison (op : CmpOp) (a b : RV.Poly V) : Option (ConstAffineAtom V) :=
  return .cmp op (← compileAffineExpr a) (← compileAffineExpr b)

def compileAffineAtom : ArithAtom V → Option (ConstAffineAtom V)
  | .eq a b => compileComparison .eq a b
  | .ne a b => compileComparison .ne a b
  | .lt a b => compileComparison .lt a b
  | .le a b => compileComparison .le a b
  | .gt a b => compileComparison .gt a b
  | .ge a b => compileComparison .ge a b

theorem compileAffineAtom_sound (ν : V → ℝ) {p : ArithAtom V} {a : ConstAffineAtom V}
    (h : compileAffineAtom p = some a) : a.eval ν ↔ p.eval ν := by
  cases p <;> simp only [compileAffineAtom, compileComparison, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  all_goals
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [ConstAffineAtom.eval, ArithAtom.eval, CmpOp.eval,
      compileAffineExpr_sound ν ha, compileAffineExpr_sound ν hb]

def intervalWellFormedQ (I : Interval) : Bool :=
  decide (0 ≤ I.left) && match I.right with
    | .infinite => true
    | .finite u => decide (I.left < u) ||
        (decide (I.left = u) && I.leftOpen == .closed && I.rightOpen == .closed)

theorem intervalWellFormedQ_iff (I : Interval) :
    intervalWellFormedQ I = true ↔ I.WellFormed := by
  obtain ⟨l, lo, u, uo⟩ := I
  cases u with
  | infinite =>
      cases lo <;> cases uo <;>
        simp [intervalWellFormedQ, Interval.WellFormed, Interval.Nonnegative,
          Interval.Nonempty, Interval.Contains] <;> intro _ <;>
        exact ⟨(l : ℝ) + 1, by linarith⟩
  | finite r =>
      cases lo <;> cases uo <;>
        simp [intervalWellFormedQ, Interval.WellFormed, Interval.Nonnegative,
          Interval.Nonempty, Interval.Contains, and_congr_right_iff] <;> intro _
      all_goals
        constructor
        · intro h
          first
          | have hh : (l : ℝ) < (r : ℝ) := by exact_mod_cast h
            exact ⟨((l : ℝ) + r) / 2, by constructor <;> linarith⟩
          | have hq : l ≤ r := h.elim le_of_lt le_of_eq
            have hh : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hq
            exact ⟨((l : ℝ) + r) / 2, by constructor <;> linarith⟩
        · rintro ⟨x, hl, hr⟩
          first
          | exact_mod_cast (show (l : ℝ) < (r : ℝ) by linarith)
          | exact lt_or_eq_of_le (by exact_mod_cast (show (l : ℝ) ≤ (r : ℝ) by linarith))

def wellFormedQ : CoreFormula σ V → Bool
  | .atom _ | .rel _ _ | .tp _ => true
  | .neg p => wellFormedQ p
  | .exR p => wellFormedQ p
  | .exAdom p => wellFormedQ p
  | .conj p q | .disj p q => wellFormedQ p && wellFormedQ q
  | .prev I p | .once I p | .next I p | .eventually I p =>
      intervalWellFormedQ I && wellFormedQ p
  | .since I p q | .until I p q => intervalWellFormedQ I && (wellFormedQ p && wellFormedQ q)

theorem wellFormedQ_iff (p : CoreFormula σ V) : wellFormedQ p = true ↔ p.AllWellFormed := by
  induction p <;> simp [wellFormedQ, CoreFormula.AllWellFormed, intervalWellFormedQ_iff, *]

def bindsWhere (test : V → Bool) : CoreFormula σ V → Bool
  | .atom _ | .tp _ | .neg _ => false
  | .rel r xs => (List.finRange (σ.arity r)).any (fun i => test (xs i))
  | .conj p q => bindsWhere test p || bindsWhere test q
  | .disj p q => bindsWhere test p && bindsWhere test q
  | .prev _ p | .once _ p | .next _ p | .eventually _ p => bindsWhere test p
  | .since _ _ q | .until _ _ q => bindsWhere test q
  | .exR p => bindsWhere (Option.elim · false test) p
  | .exAdom p => bindsWhere (Option.elim · false test) p

private theorem mem_unbindVars_compiler [DecidableEq V] {xs : Finset (Option V)} {v : V} :
    v ∈ unbindVars xs ↔ some v ∈ xs := by
  simp only [unbindVars, Finset.mem_filterMap]
  constructor
  · rintro ⟨o, ho, he⟩
    cases o <;> simp_all
  · intro h
    exact ⟨some v, h, rfl⟩

private theorem bindsWhere_iff (p : CoreFormula σ V) :
    ∀ [DecidableEq V] {x : V} {test : V → Bool},
      (∀ v, test v = true ↔ v = x) → (bindsWhere test p = true ↔ x ∈ guaranteedBoundVars p) := by
  induction p <;> intro inst x test h
  all_goals try solve
    | simp [bindsWhere, guaranteedBoundVars, *, List.any_eq_true]
  case exR p ih =>
    simp only [bindsWhere, guaranteedBoundVars, mem_unbindVars_compiler]
    apply ih
    intro v
    cases v <;> simp [h]
  case exAdom p ih =>
    simp only [bindsWhere, guaranteedBoundVars, mem_unbindVars_compiler]
    apply ih
    intro v
    cases v <;> simp [h]

def guardedAdomQ : CoreFormula σ V → Bool
  | .atom _ | .rel _ _ | .tp _ => true
  | .neg p => guardedAdomQ p
  | .exR p => guardedAdomQ p
  | .exAdom p => guardedAdomQ p && bindsWhere Option.isNone p
  | .conj p q | .disj p q | .since _ p q | .until _ p q => guardedAdomQ p && guardedAdomQ q
  | .prev _ p | .once _ p | .next _ p | .eventually _ p => guardedAdomQ p

theorem guardedAdomQ_iff (p : CoreFormula σ V) :
    ∀ [DecidableEq V], guardedAdomQ p = true ↔ EventGuardedAdom p := by
  induction p <;> intro inst
  all_goals try solve
    | simp [guardedAdomQ, EventGuardedAdom, *]
  case exAdom p ih =>
    simp only [guardedAdomQ, EventGuardedAdom, Bool.and_eq_true, ih]
    apply and_congr_right
    intro _
    apply bindsWhere_iff
    intro v
    cases v <;> simp

end CRV
