module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.SortedCells
public import CrvBlock3.SymbolicNested
public import CrvBlock3.CompilerChecks
public import CrvBlock3.CompiledRuntime
public import CrvBlock3.ScopeTightening
public import CrvBlock3.CompilerSoundness

@[expose] public section

namespace CRV

open RV

/-!
# Philly-Style Active-Domain Restricted Quantifier Collapse for Two-Sided LRA

This module formalizes active-domain Restricted Quantifier Collapse (RQC) for
two-sided temporal LRA (`philly.pdf`) over `CoreFormula`, using constant-coefficient
linear-target normalization, Lemma 1.12 DB separation (`separateLraRel`,
`separateLraTp`, `separateLraDBWith`), and 1-slot Loos–Weispfenning virtual
substitution (`negInf | exact t | after t`) across all temporal and active-domain
connectives.
-/

/-! ## Basic Targetings, Erasures, and Linear-Target Normalization -/

structure LraTargeting (W : Type) where
  test : W → Bool

namespace LraTargeting

def none {W : Type} : LraTargeting W := ⟨fun _ => false⟩

def here {V : Type} : LraTargeting (Option V) := ⟨Option.isNone⟩

def lift {W : Type} (D : LraTargeting W) : LraTargeting (Option W) :=
  ⟨fun | Option.none => false | Option.some w => D.test w⟩

def liftOrHere {W : Type} (D : LraTargeting W) : LraTargeting (Option W) :=
  ⟨fun | Option.none => true | Option.some w => D.test w⟩

end LraTargeting

def lraNoExR {σ : Vocabulary} : {W : Type} → CoreFormula σ W → Bool
  | _, .atom _ | _, .rel _ _ | _, .tp _ => true
  | _, .neg p | _, .prev _ p | _, .once _ p | _, .next _ p
  | _, .eventually _ p | _, .exAdom p => lraNoExR p
  | _, .conj p q | _, .disj p q | _, .since _ p q | _, .until _ p q =>
      lraNoExR p && lraNoExR q
  | _, .exR _ => false

def lraCoreFalsum {σ : Vocabulary} {W : Type} : CoreFormula σ W :=
  .atom (.eq (.const 0) (.const 1))

def lraCoreVerum {σ : Vocabulary} {W : Type} : CoreFormula σ W :=
  .atom (.eq (.const 0) (.const 0))

def lraDisjoinCore {σ : Vocabulary} {W : Type} (xs : List (CoreFormula σ W)) :
    CoreFormula σ W :=
  xs.foldr .disj lraCoreFalsum

def arithAtomParts {W : Type} : RV.ArithAtom W → CmpOp × RV.Poly W × RV.Poly W
  | .eq a b => (.eq, a, b)
  | .ne a b => (.ne, a, b)
  | .lt a b => (.lt, a, b)
  | .le a b => (.le, a, b)
  | .gt a b => (.gt, a, b)
  | .ge a b => (.ge, a, b)

def mkArithAtom {W : Type} (op : CmpOp) (a b : RV.Poly W) : RV.ArithAtom W :=
  match op with
  | .eq => .eq a b
  | .ne => .ne a b
  | .lt => .lt a b
  | .le => .le a b
  | .gt => .gt a b
  | .ge => .ge a b

theorem eval_mkArithAtom {W : Type} (ν : W → ℝ) (op : CmpOp) (a b : RV.Poly W) :
    (mkArithAtom op a b).eval ν ↔ op.eval (a.eval ν) (b.eval ν) := by
  cases op <;> rfl

theorem eval_arithAtomParts {W : Type} (ν : W → ℝ) (a : RV.ArithAtom W) :
    let (op, l, r) := arithAtomParts a
    a.eval ν ↔ op.eval (l.eval ν) (r.eval ν) := by
  cases a <;> rfl

def lraPolyNoTarget {W : Type} (D : LraTargeting W) : RV.Poly W → Bool
  | .const _ => true
  | .var w => !D.test w
  | .add a b | .sub a b | .mul a b => lraPolyNoTarget D a && lraPolyNoTarget D b

def lraAtomNoTarget {W : Type} (D : LraTargeting W) (a : RV.ArithAtom W) : Bool :=
  let (_, l, r) := arithAtomParts a
  lraPolyNoTarget D l && lraPolyNoTarget D r

theorem lraPolyNoTarget_eval_congr {W : Type} (D : LraTargeting W) :
    ∀ (p : RV.Poly W) {ν₁ ν₂ : W → ℝ},
      lraPolyNoTarget D p = true →
      (∀ w, D.test w = false → ν₁ w = ν₂ w) →
      p.eval ν₁ = p.eval ν₂ := by
  intro p
  induction p with
  | const => intros; rfl
  | var w =>
      intro ν₁ ν₂ hp h
      exact h w (by simpa [lraPolyNoTarget] using hp)
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
      intro ν₁ ν₂ hp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hp
      simp only [RV.Poly.eval, ia ha h, ib hb h]

theorem lraAtomNoTarget_eval_congr {W : Type} (D : LraTargeting W) (a : RV.ArithAtom W)
    {ν₁ ν₂ : W → ℝ} (ha : lraAtomNoTarget D a = true)
    (h : ∀ w, D.test w = false → ν₁ w = ν₂ w) :
    a.eval ν₁ ↔ a.eval ν₂ := by
  cases a <;>
    (obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ha
     simp only [RV.ArithAtom.eval, lraPolyNoTarget_eval_congr D _ hl h,
       lraPolyNoTarget_eval_congr D _ hr h])

/-- Extract `(coeff, rest)` from a polynomial in target `D`, returning `none` if
any nonlinear cross term (`y_i * z`) or quadratic `z * z` appears. -/
def extractLinearPoly {W : Type} (D : LraTargeting W) :
    RV.Poly W → Option (ℚ × RV.Poly W)
  | .const q => some (0, .const q)
  | .var w => if D.test w then some (1, .const 0) else some (0, .var w)
  | .add a b => do
      let (ca, ra) ← extractLinearPoly D a
      let (cb, rb) ← extractLinearPoly D b
      pure (ca + cb, .add ra rb)
  | .sub a b => do
      let (ca, ra) ← extractLinearPoly D a
      let (cb, rb) ← extractLinearPoly D b
      pure (ca - cb, .sub ra rb)
  | .mul a b => do
      let (ca, ra) ← extractLinearPoly D a
      let (cb, rb) ← extractLinearPoly D b
      if ca = 0 then
        if cb = 0 then
          pure (0, .mul ra rb)
        else
          let q ← polyConstant ra
          pure (q * cb, .mul (.const q) rb)
      else
        if cb = 0 then
          let q ← polyConstant rb
          pure (ca * q, .mul ra (.const q))
        else
          Option.none

inductive LinearTargetAtom (W : Type) where
  | free : RV.ArithAtom W → LinearTargetAtom W
  | unit : CmpOp → RV.Poly W → LinearTargetAtom W

namespace LinearTargetAtom

def eval {W : Type} (ν : W → ℝ) (z : ℝ) : LinearTargetAtom W → Prop
  | .free a => a.eval ν
  | .unit θ t => θ.eval z (t.eval ν)

def noTarget {W : Type} (D : LraTargeting W) : LinearTargetAtom W → Bool
  | .free a => lraAtomNoTarget D a
  | .unit _ t => lraPolyNoTarget D t

end LinearTargetAtom

/-- Normalize an arithmetic atom with respect to constant-coefficient linear target `D`.
Rejects nonlinear cross terms (`y_i * z`) and higher-degree terms in the target. -/
def extractLinearTargetAtom {W : Type} (D : LraTargeting W) (a : RV.ArithAtom W) :
    Option (LinearTargetAtom W) := do
  let (op, l, r) := arithAtomParts a
  let (cl, rl) ← extractLinearPoly D l
  let (cr, rr) ← extractLinearPoly D r
  let k : ℚ := cl - cr
  if k = 0 then
    pure (.free (mkArithAtom op rl rr))
  else
    let θ := if 0 < k then op else op.rev
    let bound : RV.Poly W := .mul (.const k⁻¹) (.sub rr rl)
    pure (.unit θ bound)

def isLinearTargetFormula {σ : Vocabulary} :
    {W : Type} → LraTargeting W → CoreFormula σ W → Bool
  | _, D, .atom a => (extractLinearTargetAtom D a).isSome
  | _, _, .rel _ _ | _, _, .tp _ => true
  | _, D, .neg p | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p => isLinearTargetFormula D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q =>
      isLinearTargetFormula D p && isLinearTargetFormula D q
  | _, D, .exAdom p => isLinearTargetFormula D.lift p
  | _, D, .exR p => isLinearTargetFormula D.lift p && isLinearTargetFormula LraTargeting.here p

def hasLinearExRTargets {σ : Vocabulary} {V : Type} (φ : CoreFormula σ V) : Bool :=
  isLinearTargetFormula LraTargeting.none φ

private theorem lraPolyConstant_eval {W : Type} (ν : W → ℝ)
    {p : RV.Poly W} {q : ℚ} (h : polyConstant p = some q) : p.eval ν = q := by
  induction p generalizing q <;>
    simp only [polyConstant, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, reduceCtorEq] at h
  case const r => exact h ▸ rfl
  all_goals
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [RV.Poly.eval, *, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]

private theorem extractLinearPoly_spec {W : Type} (D : LraTargeting W) (p : RV.Poly W)
    {c : ℚ} {r : RV.Poly W} (h : extractLinearPoly D p = some (c, r)) :
    lraPolyNoTarget D r = true ∧
      ∀ (ν : W → ℝ) (z : ℝ), (∀ w, D.test w = true → ν w = z) →
        p.eval ν = (c : ℝ) * z + r.eval ν := by
  induction p generalizing c r with
  | const q =>
      cases h
      simp [lraPolyNoTarget, RV.Poly.eval]
  | var w =>
      by_cases hw : D.test w = true
      · simp only [extractLinearPoly, hw, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, fun ν z hz => by simpa [RV.Poly.eval] using hz w hw⟩
      · have hw' := Bool.eq_false_iff.mpr hw
        simp [extractLinearPoly, hw'] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [lraPolyNoTarget, RV.Poly.eval, Bool.eq_false_iff.mpr hw]
  | add a b ia ib | sub a b ia ib =>
      simp only [extractLinearPoly, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def] at h
      obtain ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, h⟩ := h
      cases h
      obtain ⟨hra, ea⟩ := ia ha
      obtain ⟨hrb, eb⟩ := ib hb
      refine ⟨by simp [lraPolyNoTarget, hra, hrb], fun ν z hz => ?_⟩
      simp only [RV.Poly.eval, ea ν z hz, eb ν z hz, Rat.cast_add, Rat.cast_sub]
      ring
  | mul a b ia ib =>
      simp only [extractLinearPoly, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, h⟩ := h
      obtain ⟨hra, ea⟩ := ia ha
      obtain ⟨hrb, eb⟩ := ib hb
      dsimp only at h
      by_cases hca : ca = 0 <;> by_cases hcb : cb = 0
      · subst ca cb
        simp only [ite_true, Option.pure_def] at h
        cases h
        exact ⟨by simp [lraPolyNoTarget, hra, hrb], fun ν z hz => by
          simp [RV.Poly.eval, ea ν z hz, eb ν z hz]⟩
      · subst ca
        simp only [ite_true, hcb, ite_false,
          Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨q, hq, h⟩ := h
        cases h
        refine ⟨by simp [lraPolyNoTarget, hrb], fun ν z hz => ?_⟩
        simp [RV.Poly.eval, ea ν z hz, eb ν z hz, lraPolyConstant_eval ν hq, Rat.cast_mul]
        ring
      · subst cb
        simp only [hca, ite_false, ite_true,
          Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨q, hq, h⟩ := h
        cases h
        refine ⟨by simp [lraPolyNoTarget, hra], fun ν z hz => ?_⟩
        simp [RV.Poly.eval, ea ν z hz, eb ν z hz, lraPolyConstant_eval ν hq, Rat.cast_mul]
        ring
      · simp [hca, hcb] at h

theorem extractLinearPoly_noTarget {W : Type} (D : LraTargeting W) (p : RV.Poly W)
    {c : ℚ} {r : RV.Poly W} (h : extractLinearPoly D p = some (c, r)) :
    lraPolyNoTarget D r = true := by
  exact (extractLinearPoly_spec D p h).1

theorem extractLinearTargetAtom_noTarget {W : Type} (D : LraTargeting W)
    (a : RV.ArithAtom W) {na : LinearTargetAtom W}
    (h : extractLinearTargetAtom D a = some na) :
    na.noTarget D = true := by
  unfold extractLinearTargetAtom at h
  generalize arithAtomParts a = parts at h
  obtain ⟨op, l, r⟩ := parts
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨cl, rl⟩, hl, ⟨cr, rr⟩, hr, h⟩ := h
  have hrl := extractLinearPoly_noTarget D l hl
  have hrr := extractLinearPoly_noTarget D r hr
  dsimp only at h
  split at h
  · cases h
    cases op <;> simp [LinearTargetAtom.noTarget, mkArithAtom, lraAtomNoTarget,
      arithAtomParts, hrl, hrr]
  · cases h
    simp [LinearTargetAtom.noTarget, lraPolyNoTarget, hrl, hrr]

theorem eval_extractLinearTarget_iff {W : Type} (D : LraTargeting W)
    (a : RV.ArithAtom W) {na : LinearTargetAtom W}
    (h : extractLinearTargetAtom D a = some na)
    (ν : W → ℝ) (z : ℝ) (hz : ∀ w, D.test w = true → ν w = z) :
    na.eval ν z ↔ a.eval ν := by
  have ha := eval_arithAtomParts ν a
  unfold extractLinearTargetAtom at h
  generalize arithAtomParts a = parts at h ha
  obtain ⟨op, l, r⟩ := parts
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨cl, rl⟩, hl, ⟨cr, rr⟩, hr, h⟩ := h
  dsimp only at h ha
  rw [ha, (extractLinearPoly_spec D l hl).2 ν z hz,
    (extractLinearPoly_spec D r hr).2 ν z hz]
  rw [QFLinearFormula.cmp_rearrange, ← Rat.cast_sub]
  rcases lt_trichotomy (cl - cr) 0 with hk | hk | hk
  · simp only [ne_of_lt hk, ite_false, not_lt_of_ge hk.le] at h
    cases h
    have hkR : ((cl - cr : ℚ) : ℝ) < 0 := by exact_mod_cast hk
    simp only [LinearTargetAtom.eval, RV.Poly.eval, Rat.cast_inv, ← div_eq_inv_mul]
    cases op <;> simp only [CmpOp.rev, CmpOp.eval] <;>
      first
      | rw [eq_div_iff (ne_of_lt hkR), mul_comm z]
      | rw [ne_eq, eq_div_iff (ne_of_lt hkR), mul_comm z]
      | rw [div_lt_iff_of_neg hkR, mul_comm z]
      | rw [div_le_iff_of_neg hkR, mul_comm z]
      | rw [lt_div_iff_of_neg hkR, mul_comm z]
      | rw [le_div_iff_of_neg hkR, mul_comm z]
  · simp only [hk, ite_true] at h
    cases h
    rw [LinearTargetAtom.eval, eval_mkArithAtom, hk, Rat.cast_zero, zero_mul]
    have he : rl.eval ν = rr.eval ν ↔ 0 = rr.eval ν - rl.eval ν := by
      constructor <;> intro hh <;> linarith
    cases op <;> simp only [CmpOp.eval]
    · exact he
    · exact not_congr he
    all_goals constructor <;> intro hh <;> linarith
  · simp only [ne_of_gt hk, ite_false, hk, ite_true] at h
    cases h
    have hkR : 0 < ((cl - cr : ℚ) : ℝ) := by exact_mod_cast hk
    simp only [LinearTargetAtom.eval, RV.Poly.eval, Rat.cast_inv, ← div_eq_inv_mul]
    cases op <;> simp only [CmpOp.eval] <;>
      first
      | rw [eq_div_iff (ne_of_gt hkR), mul_comm z]
      | rw [ne_eq, eq_div_iff (ne_of_gt hkR), mul_comm z]
      | rw [div_lt_iff₀ hkR, mul_comm z]
      | rw [div_le_iff₀ hkR, mul_comm z]
      | rw [lt_div_iff₀ hkR, mul_comm z]
      | rw [le_div_iff₀ hkR, mul_comm z]

/-! ## Lemma 1.12 DB Separation (`separateLraRel`, `separateLraTp`, `separateLraDBWith`) -/

def NoTargetLraRel {σ : Vocabulary} :
    {W : Type} → LraTargeting W → CoreFormula σ W → Bool
  | _, _, .atom _ | _, _, .tp _ => true
  | _, D, .rel _ xs => (List.finRange _).all fun k => !D.test (xs k)
  | _, D, .neg p | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p => NoTargetLraRel D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q => NoTargetLraRel D p && NoTargetLraRel D q
  | _, D, .exAdom p | _, D, .exR p => NoTargetLraRel D.lift p

def NoTargetLraTp {σ : Vocabulary} :
    {W : Type} → LraTargeting W → CoreFormula σ W → Bool
  | _, _, .atom _ | _, _, .rel _ _ => true
  | _, D, .tp v => !D.test v
  | _, D, .neg p | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p => NoTargetLraTp D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q => NoTargetLraTp D p && NoTargetLraTp D q
  | _, D, .exAdom p | _, D, .exR p => NoTargetLraTp D.lift p

def NoTargetLraDB {σ : Vocabulary} {W : Type} (D : LraTargeting W)
    (φ : CoreFormula σ W) : Bool :=
  NoTargetLraRel D φ && NoTargetLraTp D φ

def separateLraRelGo {σ : Vocabulary} (r : σ.Rel) :
    Nat → {W : Type} → LraTargeting W → (Fin (σ.arity r) → W) → CoreFormula σ W
  | 0, _, _, ys => .rel r ys
  | k + 1, _, D, ys =>
      if hk : k < σ.arity r then
        let idx : Fin (σ.arity r) := ⟨k, hk⟩
        if D.test (ys idx) then
          .exAdom (.conj
            (.atom (.eq (.var Option.none) (.var (Option.some (ys idx)))))
            (separateLraRelGo r k D.lift
              (fun j => if j.val = k then Option.none else Option.some (ys j))))
        else
          separateLraRelGo r k D ys
      else
        separateLraRelGo r k D ys

def separateLraRel {σ : Vocabulary} {W : Type} (D : LraTargeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) : CoreFormula σ W :=
  separateLraRelGo r (σ.arity r) D xs

def separateLraTp {σ : Vocabulary} {W : Type} (D : LraTargeting W) (v : W) :
    CoreFormula σ W :=
  if D.test v then
    .exAdom (.conj (.atom (.eq (.var Option.none) (.var (Option.some v)))) (.tp Option.none))
  else
    .tp v

def LraTimesInDataDomain {σ : Vocabulary} (τ : IndexedTrace σ) : Prop :=
  ∀ i : Fin τ.len, ((τ.baseIdx + i.val : Nat) : ℝ) ∈ τ.dataDomain

def separateLraDBWith {σ : Vocabulary} (sepTp : Bool) :
    {W : Type} → LraTargeting W → CoreFormula σ W → CoreFormula σ W
  | _, _, .atom a => .atom a
  | _, D, .rel r xs => separateLraRel D r xs
  | _, D, .tp v => if sepTp then separateLraTp D v else .tp v
  | _, D, .neg p => .neg (separateLraDBWith sepTp D p)
  | _, D, .conj p q => .conj (separateLraDBWith sepTp D p) (separateLraDBWith sepTp D q)
  | _, D, .disj p q => .disj (separateLraDBWith sepTp D p) (separateLraDBWith sepTp D q)
  | _, D, .prev I p => .prev I (separateLraDBWith sepTp D p)
  | _, D, .once I p => .once I (separateLraDBWith sepTp D p)
  | _, D, .since I p q =>
      .since I (separateLraDBWith sepTp D p) (separateLraDBWith sepTp D q)
  | _, D, .next I p => .next I (separateLraDBWith sepTp D p)
  | _, D, .eventually I p => .eventually I (separateLraDBWith sepTp D p)
  | _, D, .until I p q =>
      .until I (separateLraDBWith sepTp D p) (separateLraDBWith sepTp D q)
  | _, D, .exAdom p => .exAdom (separateLraDBWith sepTp D.lift p)
  | _, D, .exR p => .exR (separateLraDBWith sepTp D.lift p)

private theorem lraMkAtom_linear {W : Type} (D : LraTargeting W) (op : CmpOp)
    {l r : RV.Poly W} (hl : (extractLinearPoly D l).isSome = true)
    (hr : (extractLinearPoly D r).isSome = true) :
    (extractLinearTargetAtom D (mkArithAtom op l r)).isSome = true := by
  have hp : arithAtomParts (mkArithAtom op l r) = (op, l, r) := by cases op <;> rfl
  obtain ⟨⟨cl, rl⟩, hcl⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨⟨cr, rr⟩, hcr⟩ := Option.isSome_iff_exists.mp hr
  simp only [extractLinearTargetAtom, hp, hcl, hcr, Option.bind_eq_bind, Option.bind_some]
  split <;> rfl

private theorem lraEqVars_linear {W : Type} (D : LraTargeting W) (v w : W) :
    (extractLinearTargetAtom D (.eq (.var v) (.var w))).isSome = true := by
  exact lraMkAtom_linear D .eq (by simp [extractLinearPoly, apply_ite Option.isSome])
    (by simp [extractLinearPoly, apply_ite Option.isSome])

private theorem separateRelGo_noExR {σ : Vocabulary} (r : σ.Rel) (n : Nat)
    {W : Type} (D : LraTargeting W) (xs : Fin (σ.arity r) → W) :
    lraNoExR (separateLraRelGo r n D xs) = true := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
      rw [separateLraRelGo]
      split
      · dsimp only
        split
        · exact ih _ _
        · exact ih _ _
      · exact ih _ _

private theorem separateRelGo_noTp {σ : Vocabulary} (r : σ.Rel) (n : Nat)
    {W : Type} (D D' : LraTargeting W) (xs : Fin (σ.arity r) → W) :
    NoTargetLraTp D' (separateLraRelGo r n D xs) = true := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
      rw [separateLraRelGo]
      split
      · dsimp only
        split
        · exact ih _ _ _
        · exact ih _ _ _
      · exact ih _ _ _

private theorem separateRelGo_noRel {σ : Vocabulary} (r : σ.Rel) (n : Nat)
    {W : Type} (D : LraTargeting W) (xs : Fin (σ.arity r) → W)
    (h : ∀ j, n ≤ j.val → D.test (xs j) = false) :
    NoTargetLraRel D (separateLraRelGo r n D xs) = true := by
  induction n generalizing W with
  | zero =>
      simp [separateLraRelGo, NoTargetLraRel, List.all_eq_true, h]
  | succ n ih =>
      rw [separateLraRelGo]
      split
      · rename_i hn
        dsimp only
        split
        · change NoTargetLraRel D.lift (separateLraRelGo r n D.lift _) = true
          apply ih
          intro j hj
          by_cases he : j.val = n
          · simp [he, LraTargeting.lift]
          · simp [he, LraTargeting.lift, h j (by omega)]
        · rename_i hf
          apply ih
          intro j hj
          by_cases he : j.val = n
          · have hj' : j = ⟨n, hn⟩ := Fin.ext he
            exact hj' ▸ Bool.eq_false_iff.mpr hf
          · exact h j (by omega)
      · rename_i hn
        exact ih D xs (fun j _ => False.elim (hn (by have := j.isLt; omega)))

private theorem separateRelGo_linear {σ : Vocabulary} (r : σ.Rel) (n : Nat)
    {W : Type} (D D' : LraTargeting W) (xs : Fin (σ.arity r) → W) :
    isLinearTargetFormula D' (separateLraRelGo r n D xs) = true := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
      rw [separateLraRelGo]
      split
      · dsimp only
        split
        · exact Bool.and_eq_true_iff.mpr ⟨lraEqVars_linear D'.lift _ _, ih _ _ _⟩
        · exact ih _ _ _
      · exact ih _ _ _

private theorem separateRelGo_sound {σ : Vocabulary} (r : σ.Rel) (n : Nat)
    {W : Type} (D : LraTargeting W) (xs : Fin (σ.arity r) → W)
    (τ : IndexedTrace σ) (i : Fin τ.len) (ν : W → ℝ) :
    (separateLraRelGo r n D xs).sat τ i ν ↔ τ.Holds i r (fun j => ν (xs j)) := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
      rw [separateLraRelGo]
      split
      · rename_i hn
        dsimp only
        split
        · simp only [CoreFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, RV.extend, ih]
          have he (j : Fin (σ.arity r)) :
              RV.extend ν (ν (xs ⟨n, hn⟩))
                (if j.val = n then none else some (xs j)) = ν (xs j) := by
            by_cases hj : j.val = n
            · have hje : j = ⟨n, hn⟩ := Fin.ext hj
              simp [RV.extend, hje]
            · simp [hj, RV.extend]
          have he' := funext he
          constructor
          · rintro ⟨x, _, rfl, hx⟩
            exact he' ▸ hx
          · intro hx
            have hd := (IndexedTrace.mem_dataDomain τ _).mpr ⟨i, r, _, hx, ⟨n, hn⟩, rfl⟩
            exact ⟨_, hd, rfl, he'.symm ▸ hx⟩
        · exact ih _ _ _
      · exact ih _ _ _

private theorem separateTp_sound {σ : Vocabulary} {W : Type} (D : LraTargeting W)
    (v : W) (τ : IndexedTrace σ) (i : Fin τ.len) (ν : W → ℝ)
    (hd : LraTimesInDataDomain τ) :
    (separateLraTp (σ := σ) D v).sat τ i ν ↔ (CoreFormula.tp v).sat τ i ν := by
  unfold separateLraTp
  split
  · simp only [CoreFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, RV.extend]
    constructor
    · rintro ⟨x, _, rfl, hx⟩
      exact hx
    · intro hx
      exact ⟨_, hd i, hx, rfl⟩
  · rfl

theorem separateLraDBWith_noExR {σ : Vocabulary} (sepTp : Bool) :
    ∀ {W : Type} (D : LraTargeting W) (φ : CoreFormula σ W),
      lraNoExR φ = true → lraNoExR (separateLraDBWith sepTp D φ) = true := by
  intro W D φ
  induction φ with
  | rel r xs => exact fun _ => separateRelGo_noExR r _ D xs
  | tp v =>
      cases sepTp <;> simp only [separateLraDBWith, Bool.false_eq_true, ite_false, ite_true]
      · exact id
      · unfold separateLraTp
        split <;> exact id
  | exR p ih => simp [lraNoExR]
  | _ =>
      simp only [separateLraDBWith, lraNoExR, Bool.and_eq_true] at *
      aesop

theorem separateLraDBWith_noTargetRel {σ : Vocabulary} (sepTp : Bool) :
    ∀ {W : Type} (D : LraTargeting W) (φ : CoreFormula σ W),
      NoTargetLraRel D (separateLraDBWith sepTp D φ) = true := by
  intro W D φ
  induction φ with
  | rel r xs => exact separateRelGo_noRel r _ D xs (fun j hj => by have := j.isLt; omega)
  | tp v => cases sepTp <;> simp [separateLraDBWith, separateLraTp, NoTargetLraRel,
      apply_ite (NoTargetLraRel D)]
  | _ => simp [separateLraDBWith, NoTargetLraRel, *]

theorem separateLraDBWith_noTargetTp_of_true {σ : Vocabulary} :
    ∀ {W : Type} (D : LraTargeting W) (φ : CoreFormula σ W),
      NoTargetLraTp D (separateLraDBWith true D φ) = true := by
  intro W D φ
  induction φ with
  | rel r xs => exact separateRelGo_noTp r _ D D xs
  | tp v =>
      by_cases hv : D.test v = true
      · simp [separateLraDBWith, separateLraTp, NoTargetLraTp, hv, LraTargeting.lift]
      · simp [separateLraDBWith, separateLraTp, NoTargetLraTp, Bool.eq_false_iff.mpr hv]
  | _ => simp [separateLraDBWith, NoTargetLraTp, *]

theorem separateLraDBWith_preserves_noTargetTp {σ : Vocabulary} (sepTp : Bool) :
    ∀ {W : Type} (D D' : LraTargeting W) (φ : CoreFormula σ W),
      NoTargetLraTp D' φ = true →
      NoTargetLraTp D' (separateLraDBWith sepTp D φ) = true := by
  intro W D D' φ
  induction φ with
  | rel r xs => exact fun _ => separateRelGo_noTp r _ D D' xs
  | tp v =>
      cases sepTp
      · exact id
      · by_cases hv : D.test v = true
        · simp [separateLraDBWith, separateLraTp, NoTargetLraTp, hv, LraTargeting.lift]
        · simp [separateLraDBWith, separateLraTp, Bool.eq_false_iff.mpr hv]
  | _ =>
      simp only [separateLraDBWith, NoTargetLraTp, Bool.and_eq_true] at *
      aesop

theorem separateLraDBWith_sound {σ : Vocabulary} (sepTp : Bool) (τ : IndexedTrace σ)
    (hdom : sepTp = true → LraTimesInDataDomain τ) :
    ∀ {W : Type} (D : LraTargeting W) (φ : CoreFormula σ W) (i : Fin τ.len) (ν : W → ℝ),
      (separateLraDBWith sepTp D φ).sat τ i ν ↔ φ.sat τ i ν := by
  intro W D φ
  induction φ with
  | rel r xs => exact separateRelGo_sound r _ D xs τ
  | tp v =>
      intro i ν
      cases sepTp
      · rfl
      · exact separateTp_sound D v τ i ν (hdom rfl)
  | _ => simp [separateLraDBWith, CoreFormula.sat, *]

theorem separateLraDBWith_preserves_linearTarget {σ : Vocabulary} (sepTp : Bool) :
    ∀ {W : Type} (D D' : LraTargeting W) (φ : CoreFormula σ W),
      isLinearTargetFormula D' φ = true →
      isLinearTargetFormula D' (separateLraDBWith sepTp D φ) = true := by
  intro W D D' φ
  induction φ with
  | rel r xs => exact fun _ => separateRelGo_linear r _ D D' xs
  | tp v =>
      cases sepTp
      · exact id
      · by_cases hv : D.test v = true
        · simpa [separateLraDBWith, separateLraTp, hv, isLinearTargetFormula] using
            lraEqVars_linear D'.lift none (some v)
        · simp [separateLraDBWith, separateLraTp, Bool.eq_false_iff.mpr hv, isLinearTargetFormula]
  | _ =>
      simp only [separateLraDBWith, isLinearTargetFormula, Bool.and_eq_true] at *
      aesop

/-! ## 1-Slot Loos–Weispfenning Virtual Substitution Context Collapse -/

structure LraErasure (W U : Type) where
  target : LraTargeting W
  project : (w : W) → target.test w = false → U

namespace LraErasure

def opt (V : Type) : LraErasure (Option V) V where
  target := LraTargeting.here
  project := fun
    | Option.none, h => False.elim (by cases h)
    | Option.some v, _ => v

def lift {W U : Type} (E : LraErasure W U) : LraErasure (Option W) (Option U) where
  target := E.target.lift
  project := fun
    | Option.none, _ => Option.none
    | Option.some w, hw => Option.some (E.project w hw)

def sourceVal {W U : Type} (E : LraErasure W U) (μ : U → ℝ) (z : ℝ) : W → ℝ :=
  fun w =>
    if hw : E.target.test w = true then z
    else μ (E.project w (Bool.eq_false_iff.mpr hw))

theorem lift_sourceVal {W U : Type} (E : LraErasure W U) (μ : U → ℝ) (a z : ℝ) :
    E.lift.sourceVal (RV.extend μ a) z = RV.extend (E.sourceVal μ z) a := by
  funext w
  cases w <;> rfl

def projectPoly {W U : Type} (E : LraErasure W U) :
    (p : RV.Poly W) → lraPolyNoTarget E.target p = true → RV.Poly U
  | .const q, _ => .const q
  | .var w, hw =>
      .var (E.project w (by simpa [lraPolyNoTarget] using hw))
  | .add a b, hab =>
      .add (E.projectPoly a ((Bool.and_eq_true _ _).mp hab).1)
           (E.projectPoly b ((Bool.and_eq_true _ _).mp hab).2)
  | .sub a b, hab =>
      .sub (E.projectPoly a ((Bool.and_eq_true _ _).mp hab).1)
           (E.projectPoly b ((Bool.and_eq_true _ _).mp hab).2)
  | .mul a b, hab =>
      .mul (E.projectPoly a ((Bool.and_eq_true _ _).mp hab).1)
           (E.projectPoly b ((Bool.and_eq_true _ _).mp hab).2)

theorem projectPoly_eval {W U : Type} (E : LraErasure W U) (p : RV.Poly W)
    (hp : lraPolyNoTarget E.target p = true) (μ : U → ℝ) (z : ℝ) :
    (E.projectPoly p hp).eval μ = p.eval (E.sourceVal μ z) := by
  induction p with
  | const => rfl
  | var w =>
      have hw : E.target.test w = false := by simpa [lraPolyNoTarget] using hp
      simp [projectPoly, RV.Poly.eval, sourceVal, hw]
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
      simp only [projectPoly, RV.Poly.eval, ia, ib]

def projectAtom {W U : Type} (E : LraErasure W U) (a : RV.ArithAtom W)
    (ha : lraAtomNoTarget E.target a = true) : RV.ArithAtom U :=
  match a with
  | .eq l r =>
      let h := (Bool.and_eq_true _ _).mp (by simpa [lraAtomNoTarget, arithAtomParts] using ha)
      .eq (E.projectPoly l h.1) (E.projectPoly r h.2)
  | .ne l r =>
      let h := (Bool.and_eq_true _ _).mp (by simpa [lraAtomNoTarget, arithAtomParts] using ha)
      .ne (E.projectPoly l h.1) (E.projectPoly r h.2)
  | .lt l r =>
      let h := (Bool.and_eq_true _ _).mp (by simpa [lraAtomNoTarget, arithAtomParts] using ha)
      .lt (E.projectPoly l h.1) (E.projectPoly r h.2)
  | .le l r =>
      let h := (Bool.and_eq_true _ _).mp (by simpa [lraAtomNoTarget, arithAtomParts] using ha)
      .le (E.projectPoly l h.1) (E.projectPoly r h.2)
  | .gt l r =>
      let h := (Bool.and_eq_true _ _).mp (by simpa [lraAtomNoTarget, arithAtomParts] using ha)
      .gt (E.projectPoly l h.1) (E.projectPoly r h.2)
  | .ge l r =>
      let h := (Bool.and_eq_true _ _).mp (by simpa [lraAtomNoTarget, arithAtomParts] using ha)
      .ge (E.projectPoly l h.1) (E.projectPoly r h.2)

theorem projectAtom_eval {W U : Type} (E : LraErasure W U) (a : RV.ArithAtom W)
    (ha : lraAtomNoTarget E.target a = true) (μ : U → ℝ) (z : ℝ) :
    (E.projectAtom a ha).eval μ ↔ a.eval (E.sourceVal μ z) := by
  cases a <;> simp only [projectAtom, RV.ArithAtom.eval, projectPoly_eval _ _ _ _ z]

end LraErasure

/-- Parametric boundary term generated by one target-linear atom under `slots`
active-domain binders. -/
structure LraTemplate (U : Type) : Type 1 where
  slots : Nat
  poly : RV.Poly (Sum (Fin slots) U)

namespace LraTemplate

def eval {U : Type} (t : LraTemplate U) (μ : U → ℝ) (a : Fin t.slots → ℝ) : ℝ :=
  t.poly.eval (Sum.elim a μ)

def bind {U : Type} (t : LraTemplate (Option U)) : LraTemplate U where
  slots := t.slots + 1
  poly := t.poly.rename fun
    | Sum.inl s => Sum.inl s.succ
    | Sum.inr Option.none => Sum.inl 0
    | Sum.inr (Option.some u) => Sum.inr u

theorem eval_bind_cons {U : Type} (t : LraTemplate (Option U))
    (μ : U → ℝ) (x : ℝ) (a : Fin t.slots → ℝ) :
    t.bind.eval μ (Fin.cons x a) = t.eval (RV.extend μ x) a := by
  unfold eval bind
  rw [RV.Poly.eval_rename]
  congr 1
  funext v
  rcases v with v | (_ | v) <;> rfl

end LraTemplate

def collectLraTemplates {σ : Vocabulary} :
    {W U : Type} → LraErasure W U → CoreFormula σ W → List (LraTemplate U)
  | _, _, E, .atom a =>
      match extractLinearTargetAtom E.target a with
      | some (.unit _ b) =>
          if hb : lraPolyNoTarget E.target b = true then
            [⟨0, (E.projectPoly b hb).rename Sum.inr⟩]
          else []
      | _ => []
  | _, _, _, .rel _ _ | _, _, _, .tp _ | _, _, _, .exR _ => []
  | _, _, E, .neg p | _, _, E, .prev _ p | _, _, E, .once _ p
  | _, _, E, .next _ p | _, _, E, .eventually _ p => collectLraTemplates E p
  | _, _, E, .conj p q | _, _, E, .disj p q
  | _, _, E, .since _ p q | _, _, E, .until _ p q =>
      collectLraTemplates E p ++ collectLraTemplates E q
  | _, _, E, .exAdom p => (collectLraTemplates E.lift p).map LraTemplate.bind

inductive LraVirtualPt (U : Type) where
  | negInf : LraVirtualPt U
  | exact : RV.Poly U → LraVirtualPt U
  | after : RV.Poly U → LraVirtualPt U

namespace LraVirtualPt

def lift {U : Type} : LraVirtualPt U → LraVirtualPt (Option U)
  | .negInf => .negInf
  | .exact t => .exact (t.rename Option.some)
  | .after t => .after (t.rename Option.some)

end LraVirtualPt

def lraVSubstNegInfAtom {σ : Vocabulary} {U : Type} : CmpOp → CoreFormula σ U
  | .lt | .le | .ne => lraCoreVerum
  | .eq | .gt | .ge => lraCoreFalsum

def lraVSubstAfterAtom {σ : Vocabulary} {U : Type} (θ : CmpOp)
    (tStar t : RV.Poly U) : CoreFormula σ U :=
  match θ with
  | .eq => lraCoreFalsum
  | .ne => lraCoreVerum
  | .lt | .le => .atom (.lt tStar t)
  | .gt | .ge => .atom (.le t tStar)

def substLraVirtualPt {σ : Vocabulary} :
    {W U : Type} → LraErasure W U → LraVirtualPt U → CoreFormula σ W → CoreFormula σ U
  | _, _, E, pt, .atom a =>
      match extractLinearTargetAtom E.target a with
      | some (.free a') =>
          if ha' : lraAtomNoTarget E.target a' = true then
            .atom (E.projectAtom a' ha')
          else lraCoreFalsum
      | some (.unit θ b) =>
          if hb : lraPolyNoTarget E.target b = true then
            let t := E.projectPoly b hb
            match pt with
            | .negInf => lraVSubstNegInfAtom θ
            | .exact tStar => .atom (mkArithAtom θ tStar t)
            | .after tStar => lraVSubstAfterAtom θ tStar t
          else lraCoreFalsum
      | Option.none => lraCoreFalsum
  | _, _, E, _, .rel r xs =>
      if hxs : ∀ k, E.target.test (xs k) = false then
        .rel r (fun k => E.project (xs k) (hxs k))
      else lraCoreFalsum
  | _, _, E, _, .tp v =>
      if hv : E.target.test v = false then
        .tp (E.project v hv)
      else lraCoreFalsum
  | _, _, E, pt, .neg p => .neg (substLraVirtualPt E pt p)
  | _, _, E, pt, .conj p q => .conj (substLraVirtualPt E pt p) (substLraVirtualPt E pt q)
  | _, _, E, pt, .disj p q => .disj (substLraVirtualPt E pt p) (substLraVirtualPt E pt q)
  | _, _, E, pt, .prev I p => .prev I (substLraVirtualPt E pt p)
  | _, _, E, pt, .once I p => .once I (substLraVirtualPt E pt p)
  | _, _, E, pt, .since I p q =>
      .since I (substLraVirtualPt E pt p) (substLraVirtualPt E pt q)
  | _, _, E, pt, .next I p => .next I (substLraVirtualPt E pt p)
  | _, _, E, pt, .eventually I p => .eventually I (substLraVirtualPt E pt p)
  | _, _, E, pt, .until I p q =>
      .until I (substLraVirtualPt E pt p) (substLraVirtualPt E pt q)
  | _, _, E, pt, .exAdom p => .exAdom (substLraVirtualPt E.lift pt.lift p)
  | _, _, _, _, .exR _ => lraCoreFalsum

theorem substLraVirtualPt_noExR {σ : Vocabulary} :
    ∀ {W U : Type} (E : LraErasure W U) (pt : LraVirtualPt U) (φ : CoreFormula σ W),
      lraNoExR (substLraVirtualPt E pt φ) = true := by
  intro W U E pt φ
  induction φ generalizing U with
  | atom a =>
      rw [substLraVirtualPt]
      split
      · split <;> rfl
      · split
        · cases pt with
          | negInf => cases ‹CmpOp› <;> rfl
          | exact => rfl
          | after => cases ‹CmpOp› <;> rfl
        · rfl
      · rfl
  | rel _ _ | tp _ =>
      rw [substLraVirtualPt]
      split <;> rfl
  | exR => rfl
  | _ => simp [substLraVirtualPt, lraNoExR, *]

private theorem lraFalsum_false {σ : Vocabulary} {U : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (μ : U → ℝ) : ¬ (lraCoreFalsum : CoreFormula σ U).sat τ i μ := by
  norm_num [lraCoreFalsum, CoreFormula.sat, RV.ArithAtom.eval, RV.Poly.eval]

private theorem lraVerum_true {σ : Vocabulary} {U : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (μ : U → ℝ) : (lraCoreVerum : CoreFormula σ U).sat τ i μ := by
  rfl

private def LraPointReady {U : Type} (pt : LraVirtualPt U) (μ : U → ℝ) (z : ℝ) : Prop :=
  match pt with
  | .negInf => True
  | .exact t => z = t.eval μ
  | .after t => t.eval μ < z

private def LraPointBound {U : Type} (pt : LraVirtualPt U) (μ : U → ℝ) (z b : ℝ) : Prop :=
  match pt with
  | .negInf => z < b
  | .exact _ => True
  | .after t => t.eval μ < b → z < b

private theorem lraLiftPoly_eval {U : Type} (p : RV.Poly U) (μ : U → ℝ) (x : ℝ) :
    (p.rename Option.some).eval (RV.extend μ x) = p.eval μ := by
  rw [RV.Poly.eval_rename]
  rfl

private theorem lraPointReady_lift {U : Type} (pt : LraVirtualPt U) (μ : U → ℝ)
    (z x : ℝ) (h : LraPointReady pt μ z) : LraPointReady pt.lift (RV.extend μ x) z := by
  cases pt <;> first | exact h | simpa only [LraPointReady, LraVirtualPt.lift, lraLiftPoly_eval] using h

private theorem lraPointBound_lift {U : Type} (pt : LraVirtualPt U) (μ : U → ℝ)
    (z b x : ℝ) :
    LraPointBound pt.lift (RV.extend μ x) z b ↔ LraPointBound pt μ z b := by
  cases pt <;> simp [LraPointBound, LraVirtualPt.lift, lraLiftPoly_eval]

private theorem lraUnit_subst_eval {σ : Vocabulary} {U : Type} (pt : LraVirtualPt U)
    (θ : CmpOp) (b : RV.Poly U) (τ : IndexedTrace σ) (i : Fin τ.len) (μ : U → ℝ)
    (z : ℝ) (hr : LraPointReady pt μ z) (hb : LraPointBound pt μ z (b.eval μ)) :
    (match pt with
      | .negInf => lraVSubstNegInfAtom θ
      | .exact t => .atom (mkArithAtom θ t b)
      | .after t => lraVSubstAfterAtom θ t b).sat τ i μ ↔ θ.eval z (b.eval μ) := by
  cases pt with
  | negInf =>
      change z < b.eval μ at hb
      cases θ <;> simp [lraVSubstNegInfAtom, CmpOp.eval, lraFalsum_false, lraVerum_true,
        hb, hb.le, hb.ne, not_le_of_gt hb, not_lt_of_ge hb.le]
  | exact t =>
      change z = t.eval μ at hr
      rw [hr]
      exact eval_mkArithAtom μ θ t b
  | after t =>
      change t.eval μ < z at hr
      change t.eval μ < b.eval μ → z < b.eval μ at hb
      by_cases h : t.eval μ < b.eval μ
      · have hz := hb h
        cases θ <;>
          simp [lraVSubstAfterAtom, CmpOp.eval, CoreFormula.sat, RV.ArithAtom.eval,
            lraFalsum_false, lraVerum_true, h, hz, hz.le, hz.ne,
            not_le_of_gt h, not_le_of_gt hz, not_lt_of_ge hz.le]
      · have ht := le_of_not_gt h
        have hz := ht.trans_lt hr
        cases θ <;>
          simp [lraVSubstAfterAtom, CmpOp.eval, CoreFormula.sat, RV.ArithAtom.eval,
            lraFalsum_false, lraVerum_true, h, ht, hz, hz.le, hz.ne', not_le_of_gt hz]

private theorem lraTemplate_zero_eval {W U : Type} (E : LraErasure W U) (b : RV.Poly W)
    (hb : lraPolyNoTarget E.target b = true) (μ : U → ℝ) (a : Fin 0 → ℝ) :
    LraTemplate.eval ⟨0, (E.projectPoly b hb).rename Sum.inr⟩ μ a = (E.projectPoly b hb).eval μ := by
  simp [LraTemplate.eval, RV.Poly.eval_rename]

private theorem lraSourceVal_target {W U : Type} (E : LraErasure W U) (μ : U → ℝ) (z : ℝ)
    (w : W) (hw : E.target.test w = true) : E.sourceVal μ z w = z := by
  simp [LraErasure.sourceVal, hw]

private theorem lraSourceVal_other {W U : Type} (E : LraErasure W U) (μ : U → ℝ) (z : ℝ)
    (w : W) (hw : E.target.test w = false) : E.sourceVal μ z w = μ (E.project w hw) := by
  simp [LraErasure.sourceVal, hw]

private theorem eval_lraVirtualPt {σ : Vocabulary} {W U : Type}
    (E : LraErasure W U) (pt : LraVirtualPt U) (φ : CoreFormula σ W)
    (hno : lraNoExR φ = true) (hrel : NoTargetLraRel E.target φ = true)
    (htp : NoTargetLraTp E.target φ = true) (hlin : isLinearTargetFormula E.target φ = true)
    (τ : IndexedTrace σ) (μ : U → ℝ) (z : ℝ) (hr : LraPointReady pt μ z)
    (hz : ∀ t ∈ collectLraTemplates E φ, ∀ (a : Fin t.slots → ℝ),
      (∀ s, a s ∈ τ.dataDomain) → LraPointBound pt μ z (t.eval μ a)) :
    ∀ i : Fin τ.len,
      (substLraVirtualPt E pt φ).sat τ i μ ↔ φ.sat τ i (E.sourceVal μ z) := by
  induction φ generalizing U with
  | atom a =>
      obtain ⟨na, hna⟩ := Option.isSome_iff_exists.mp hlin
      have hnt := extractLinearTargetAtom_noTarget E.target a hna
      intro i
      rw [substLraVirtualPt, hna, CoreFormula.sat]
      rw [← eval_extractLinearTarget_iff E.target a hna _ _ (lraSourceVal_target E μ z)]
      cases na with
      | free a' =>
          change lraAtomNoTarget E.target a' = true at hnt
          simp only [dite_eq_left hnt]
          exact E.projectAtom_eval a' hnt μ z
      | unit θ b =>
          change lraPolyNoTarget E.target b = true at hnt
          simp only [dite_eq_left hnt]
          have hb := hz ⟨0, (E.projectPoly b hnt).rename Sum.inr⟩
            (by simp [collectLraTemplates, hna, hnt]) Fin.elim0 (fun s => s.elim0)
          rw [lraTemplate_zero_eval] at hb
          rw [LinearTargetAtom.eval, ← E.projectPoly_eval b hnt μ z]
          exact lraUnit_subst_eval pt θ _ τ i μ z hr hb
  | rel r xs =>
      have hxs : ∀ k, E.target.test (xs k) = false := by
        simpa [NoTargetLraRel, List.all_eq_true] using hrel
      intro i
      simp only [substLraVirtualPt, dite_eq_left hxs, CoreFormula.sat, lraSourceVal_other E μ z _ (hxs _)]
  | tp v =>
      have hv : E.target.test v = false := by simpa [NoTargetLraTp] using htp
      intro i
      simp only [substLraVirtualPt, dite_eq_left hv, CoreFormula.sat, lraSourceVal_other E μ z v hv]
  | exR p ih => simp [lraNoExR] at hno
  | exAdom p ih =>
      intro i
      have he (x : ℝ) (hx : x ∈ τ.dataDomain) :
          (substLraVirtualPt E.lift pt.lift p).sat τ i (RV.extend μ x) ↔
            p.sat τ i (RV.extend (E.sourceVal μ z) x) := by
        rw [← E.lift_sourceVal μ x z]
        apply ih E.lift pt.lift hno hrel htp hlin (RV.extend μ x) (lraPointReady_lift pt μ z x hr) _
        intro t ht a ha
        apply (lraPointBound_lift pt μ z _ x).2
        rw [← LraTemplate.eval_bind_cons t μ x a]
        exact hz t.bind (List.mem_map_of_mem ht) (Fin.cons x a) (by
          intro s
          refine Fin.cases ?_ (fun j => ?_) s
          · exact hx
          · exact ha j)
      simp only [substLraVirtualPt, CoreFormula.sat]
      exact exists_congr fun x => and_congr_right (he x)
  | conj p q ip iq | disj p q ip iq | since _ p q ip iq | «until» _ p q ip iq =>
      obtain ⟨hnp, hnq⟩ := Bool.and_eq_true_iff.mp hno
      obtain ⟨hrp, hrq⟩ := Bool.and_eq_true_iff.mp hrel
      obtain ⟨htp', htq⟩ := Bool.and_eq_true_iff.mp htp
      obtain ⟨hlp, hlq⟩ := Bool.and_eq_true_iff.mp hlin
      have ep := ip E pt hnp hrp htp' hlp μ hr (fun t ht => hz t (List.mem_append_left _ ht))
      have eq := iq E pt hnq hrq htq hlq μ hr (fun t ht => hz t (List.mem_append_right _ ht))
      simp [substLraVirtualPt, CoreFormula.sat, ep, eq]
  | neg p ih | prev _ p ih | once _ p ih | next _ p ih | eventually _ p ih =>
      simp [substLraVirtualPt, CoreFormula.sat, ih E pt hno hrel htp hlin μ hr hz]

theorem eval_substLraVirtualPt_negInf {σ : Vocabulary} {W U : Type}
    (E : LraErasure W U) (φ : CoreFormula σ W)
    (hno : lraNoExR φ = true) (hrel : NoTargetLraRel E.target φ = true)
    (htp : NoTargetLraTp E.target φ = true)
    (hlin : isLinearTargetFormula E.target φ = true)
    (τ : IndexedTrace σ) (μ : U → ℝ) (z : ℝ)
    (hz : ∀ t ∈ collectLraTemplates E φ, ∀ (a : Fin t.slots → ℝ),
      (∀ s, a s ∈ τ.dataDomain) → z < t.eval μ a) :
    ∀ i : Fin τ.len,
      (substLraVirtualPt E .negInf φ).sat τ i μ ↔ φ.sat τ i (E.sourceVal μ z) := by
  exact eval_lraVirtualPt E .negInf φ hno hrel htp hlin τ μ z trivial hz

theorem eval_substLraVirtualPt_exact {σ : Vocabulary} {W U : Type}
    (E : LraErasure W U) (tStar : RV.Poly U) (φ : CoreFormula σ W)
    (hno : lraNoExR φ = true) (hrel : NoTargetLraRel E.target φ = true)
    (htp : NoTargetLraTp E.target φ = true)
    (hlin : isLinearTargetFormula E.target φ = true)
    (τ : IndexedTrace σ) (μ : U → ℝ) :
    ∀ i : Fin τ.len,
      (substLraVirtualPt E (.exact tStar) φ).sat τ i μ ↔
        φ.sat τ i (E.sourceVal μ (tStar.eval μ)) := by
  exact eval_lraVirtualPt E (.exact tStar) φ hno hrel htp hlin τ μ _ rfl
    (fun _ _ _ _ => trivial)

theorem eval_substLraVirtualPt_after {σ : Vocabulary} {W U : Type}
    (E : LraErasure W U) (tStar : RV.Poly U) (φ : CoreFormula σ W)
    (hno : lraNoExR φ = true) (hrel : NoTargetLraRel E.target φ = true)
    (htp : NoTargetLraTp E.target φ = true)
    (hlin : isLinearTargetFormula E.target φ = true)
    (τ : IndexedTrace σ) (μ : U → ℝ) (z : ℝ)
    (hz_gt : tStar.eval μ < z)
    (hz_gap : ∀ t ∈ collectLraTemplates E φ, ∀ (a : Fin t.slots → ℝ),
      (∀ s, a s ∈ τ.dataDomain) → tStar.eval μ < t.eval μ a → z < t.eval μ a) :
    ∀ i : Fin τ.len,
      (substLraVirtualPt E (.after tStar) φ).sat τ i μ ↔ φ.sat τ i (E.sourceVal μ z) := by
  exact eval_lraVirtualPt E (.after tStar) φ hno hrel htp hlin τ μ z hz_gt hz_gap

/-! ## Single-Quantifier Elimination, Bottom-Up Collapse, and Compiler Integration -/

def lraPeelSlot {k : Nat} {V : Type} : Sum (Fin (k + 1)) V → Option (Sum (Fin k) V)
  | Sum.inl i => Fin.cases Option.none (fun j => Option.some (Sum.inl j)) i
  | Sum.inr v => Option.some (Sum.inr v)

def lraBindActiveSlots {σ : Vocabulary} :
    (k : Nat) → {V : Type} → CoreFormula σ (Sum (Fin k) V) → CoreFormula σ V
  | 0, _, φ => φ.rename (Sum.elim Fin.elim0 id)
  | k + 1, _, φ => lraBindActiveSlots k (.exAdom (φ.rename lraPeelSlot))

def initialLraSlotErasure (k : Nat) (V : Type) : LraErasure (Option V) (Sum (Fin k) V) where
  target := LraTargeting.here
  project := fun
    | Option.none, h => False.elim (by cases h)
    | Option.some v, _ => Sum.inr v

def lraCandidatesCore {σ : Vocabulary} {V : Type} (ψ : CoreFormula σ (Option V)) :
    List (CoreFormula σ V) :=
  let templates := collectLraTemplates (LraErasure.opt V) ψ
  let negInfCand := substLraVirtualPt (LraErasure.opt V) .negInf ψ
  let exactCands := templates.map fun t =>
    lraBindActiveSlots t.slots
      (substLraVirtualPt (initialLraSlotErasure t.slots V) (.exact t.poly) ψ)
  let afterCands := templates.map fun t =>
    lraBindActiveSlots t.slots
      (substLraVirtualPt (initialLraSlotErasure t.slots V) (.after t.poly) ψ)
  negInfCand :: exactCands ++ afterCands

def elimOneExR_philly (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (ψ : CoreFormula σ (Option V)) : CoreFormula σ V :=
  lraDisjoinCore (lraCandidatesCore (separateLraDBWith sepTp LraTargeting.here ψ))

private theorem lraNoExR_rename {σ : Vocabulary} {V U : Type}
    (φ : CoreFormula σ V) (f : V → U) : lraNoExR (φ.rename f) = lraNoExR φ := by
  induction φ generalizing U <;> simp [CoreFormula.rename, lraNoExR, *]

private theorem lraBindActiveSlots_noExR {σ : Vocabulary} (k : Nat) {V : Type}
    (φ : CoreFormula σ (Sum (Fin k) V)) (h : lraNoExR φ = true) :
    lraNoExR (lraBindActiveSlots k φ) = true := by
  induction k with
  | zero => simpa [lraBindActiveSlots, lraNoExR_rename] using h
  | succ k ih =>
      apply ih
      simpa only [lraNoExR, lraNoExR_rename] using h

private theorem lraDisjoinCore_noExR {σ : Vocabulary} {V : Type} (xs : List (CoreFormula σ V))
    (h : ∀ φ ∈ xs, lraNoExR φ = true) : lraNoExR (lraDisjoinCore xs) = true := by
  induction xs with
  | nil => rfl
  | cons φ xs ih =>
      exact Bool.and_eq_true_iff.mpr ⟨h φ (List.mem_cons_self ..),
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

private theorem lraDisjoinCore_sat {σ : Vocabulary} {V : Type} (xs : List (CoreFormula σ V))
    (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ) :
    (lraDisjoinCore xs).sat τ i ν ↔ ∃ φ ∈ xs, φ.sat τ i ν := by
  induction xs with
  | nil => simp [lraDisjoinCore, lraFalsum_false]
  | cons φ xs ih =>
      change (φ.sat τ i ν ∨ (lraDisjoinCore xs).sat τ i ν) ↔ _
      rw [ih]
      simp only [List.mem_cons]
      aesop

private theorem lraBindActiveSlots_sat {σ : Vocabulary} (k : Nat) {V : Type}
    (φ : CoreFormula σ (Sum (Fin k) V)) (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ) :
    (lraBindActiveSlots k φ).sat τ i ν ↔
      ∃ a : Fin k → ℝ, (∀ s, a s ∈ τ.dataDomain) ∧ φ.sat τ i (Sum.elim a ν) := by
  induction k with
  | zero =>
      rw [lraBindActiveSlots, CoreFormula.sat_rename]
      have he (a : Fin 0 → ℝ) :
          (fun v => ν (Sum.elim (Fin.elim0 : Fin 0 → V) id v)) = Sum.elim a ν := by
        funext x
        rcases x with x | x
        · exact x.elim0
        · rfl
      exact ⟨fun h => ⟨Fin.elim0, fun j => j.elim0, he _ ▸ h⟩,
        fun ⟨a, _, h⟩ => (he a).symm ▸ h⟩
  | succ k ih =>
      rw [lraBindActiveSlots, ih]
      have he (a : Fin k → ℝ) (x : ℝ) :
          (fun v => RV.extend (Sum.elim a ν) x (lraPeelSlot v)) = Sum.elim (Fin.cons x a) ν := by
        funext v
        rcases v with v | v
        · exact Fin.cases rfl (fun _ => rfl) v
        · rfl
      simp only [CoreFormula.sat, CoreFormula.sat_rename, he]
      constructor
      · rintro ⟨a, ha, x, hx, h⟩
        exact ⟨Fin.cons x a, fun s => Fin.cases hx (fun j => ha j) s, h⟩
      · rintro ⟨a, ha, h⟩
        refine ⟨fun j => a j.succ, fun j => ha j.succ, a 0, ha 0, ?_⟩
        have hcons : Fin.cons (a 0) (fun j => a j.succ) = a := by
          funext j
          exact Fin.cases rfl (fun _ => rfl) j
        rwa [hcons]

private theorem lraOptVal {V : Type} (ν : V → ℝ) (z : ℝ) :
    (LraErasure.opt V).sourceVal ν z = RV.extend ν z := by
  funext v
  cases v <;> rfl

private theorem lraSlotVal {V : Type} {k : Nat} (a : Fin k → ℝ) (ν : V → ℝ) (z : ℝ) :
    (initialLraSlotErasure k V).sourceVal (Sum.elim a ν) z = RV.extend ν z := by
  funext v
  cases v <;> rfl

private theorem lraTemplate_bounds_transfer {σ : Vocabulary} {W U V : Type}
    (φ : CoreFormula σ W) (E : LraErasure W U) (F : LraErasure W V)
    (ht : E.target = F.target) (μ : U → ℝ) (ν : V → ℝ)
    (hv : E.sourceVal μ 0 = F.sourceVal ν 0) (dom : Finset ℝ) (Q : ℝ → Prop)
    (h : ∀ t ∈ collectLraTemplates E φ, ∀ (a : Fin t.slots → ℝ),
      (∀ j, a j ∈ dom) → Q (t.eval μ a)) :
    ∀ t ∈ collectLraTemplates F φ, ∀ (a : Fin t.slots → ℝ),
      (∀ j, a j ∈ dom) → Q (t.eval ν a) := by
  induction φ generalizing U V with
  | atom a =>
      simp only [collectLraTemplates] at h ⊢
      split
      · rename_i θ b he
        have hf : lraPolyNoTarget F.target b = true :=
          extractLinearTargetAtom_noTarget F.target a he
        have hb : lraPolyNoTarget E.target b = true := ht.symm ▸ hf
        have he' : extractLinearTargetAtom E.target a = some (.unit θ b) := ht.symm ▸ he
        simp only [he', dite_eq_left hb] at h
        simp only [dite_eq_left hf, List.mem_singleton]
        rintro t rfl f hf'
        rw [lraTemplate_zero_eval, F.projectPoly_eval _ _ _ 0, ← hv,
          ← E.projectPoly_eval _ hb _ 0, ← lraTemplate_zero_eval E b hb μ Fin.elim0]
        apply h _ (List.mem_singleton_self _) Fin.elim0 (fun j => j.elim0)
      · simp
  | rel | tp | exR => simp [collectLraTemplates]
  | neg p ih | prev _ p ih | once _ p ih | next _ p ih | eventually _ p ih =>
      exact ih E F ht μ ν hv h
  | conj p q ip iq | disj p q ip iq | since _ p q ip iq | «until» _ p q ip iq =>
      intro t ht' a ha
      rcases List.mem_append.mp ht' with hp | hq
      · exact ip E F ht μ ν hv (fun t ht => h t (List.mem_append_left _ ht)) t hp a ha
      · exact iq E F ht μ ν hv (fun t ht => h t (List.mem_append_right _ ht)) t hq a ha
  | exAdom p ih =>
      intro t ht' a ha
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht'
      change Fin (t.slots + 1) → ℝ at a
      change ∀ j : Fin (t.slots + 1), a j ∈ dom at ha
      let x : ℝ := a 0
      let tail : Fin t.slots → ℝ := fun j => a j.succ
      have hcons : Fin.cons x tail = a := by
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      have he : t.bind.eval ν a = t.eval (RV.extend ν x) tail :=
        (congrArg (t.bind.eval ν) hcons).symm.trans (LraTemplate.eval_bind_cons t ν x tail)
      rw [he]
      apply ih E.lift F.lift (congrArg LraTargeting.lift ht)
        (RV.extend μ x) (RV.extend ν x) (by rw [E.lift_sourceVal, F.lift_sourceVal, hv]) _ t hm
        tail (fun j => ha j.succ)
      intro b hb args hargs
      rw [← LraTemplate.eval_bind_cons b μ x args]
      exact h b.bind (List.mem_map_of_mem hb) (Fin.cons x args)
        (fun j => Fin.cases (ha 0) (fun k => hargs k) j)

private noncomputable def lraBoundaryValues {σ : Vocabulary} {V : Type}
    (ts : List (LraTemplate V)) (τ : IndexedTrace σ) (ν : V → ℝ) : Finset ℝ := by
  classical
  exact ts.toFinset.biUnion fun t =>
    (Fintype.piFinset (fun _ : Fin t.slots => τ.dataDomain)).image (t.eval ν)

private theorem mem_lraBoundaryValues {σ : Vocabulary} {V : Type}
    (ts : List (LraTemplate V)) (τ : IndexedTrace σ) (ν : V → ℝ) (b : ℝ) :
    b ∈ lraBoundaryValues ts τ ν ↔
      ∃ t ∈ ts, ∃ a : Fin t.slots → ℝ, (∀ j, a j ∈ τ.dataDomain) ∧ t.eval ν a = b := by
  classical
  simp [lraBoundaryValues]

private theorem lraBelow_all (bs : Finset ℝ) : ∃ z, ∀ b ∈ bs, z < b := by
  classical
  by_cases h : bs.Nonempty
  · exact ⟨bs.min' h - 1, fun b hb => (sub_lt_self _ zero_lt_one).trans_le (bs.min'_le b hb)⟩
  · exact ⟨0, fun b hb => (h ⟨b, hb⟩).elim⟩

private theorem lraAbove_gap (bs : Finset ℝ) (b : ℝ) :
    ∃ z, b < z ∧ ∀ c ∈ bs, b < c → z < c := by
  classical
  let upper := bs.filter (b < ·)
  by_cases h : upper.Nonempty
  · have hb : b < upper.min' h := (Finset.mem_filter.mp (upper.min'_mem h)).2
    exact ⟨(b + upper.min' h) / 2, by linarith,
      fun c hc hbc => (show (b + upper.min' h) / 2 < upper.min' h by linarith).trans_le
        (upper.min'_le c (Finset.mem_filter.mpr ⟨hc, hbc⟩))⟩
  · exact ⟨b + 1, by linarith, fun c hc hbc => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hbc⟩⟩).elim⟩

private theorem lraLower_cell (bs : Finset ℝ) (z : ℝ) :
    (∀ b ∈ bs, z < b) ∨ ∃ b ∈ bs, z = b ∨
      (b < z ∧ ∀ c ∈ bs, b < c → z < c) := by
  classical
  let lower := bs.filter (· ≤ z)
  by_cases h : lower.Nonempty
  · let b := lower.max' h
    obtain ⟨hb, hbz⟩ := Finset.mem_filter.mp (lower.max'_mem h)
    refine Or.inr ⟨b, hb, ?_⟩
    rcases hbz.lt_or_eq with hlt | he
    · exact Or.inr ⟨hlt, fun c hc hbc => lt_of_not_ge fun hcz =>
        (not_lt_of_ge (lower.le_max' c (Finset.mem_filter.mpr ⟨hc, hcz⟩))) hbc⟩
    · exact Or.inl he.symm
  · exact Or.inl (fun c hc => lt_of_not_ge fun hcz =>
      h ⟨c, Finset.mem_filter.mpr ⟨hc, hcz⟩⟩)

theorem elimOneExR_philly_noExR (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (ψ : CoreFormula σ (Option V)) : lraNoExR (elimOneExR_philly sepTp ψ) = true := by
  apply lraDisjoinCore_noExR
  intro φ hφ
  simp only [lraCandidatesCore, List.mem_cons, List.mem_append, List.mem_map] at hφ
  rcases hφ with (rfl | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩
  · exact substLraVirtualPt_noExR _ _ _
  · exact lraBindActiveSlots_noExR _ _ (substLraVirtualPt_noExR _ _ _)
  · exact lraBindActiveSlots_noExR _ _ (substLraVirtualPt_noExR _ _ _)

theorem elimOneExR_philly_sound {σ : Vocabulary} (sepTp : Bool)
    (τ : IndexedTrace σ) (i : Fin τ.len) {V : Type} (ν : V → ℝ)
    {ψ : CoreFormula σ (Option V)}
    (hno : lraNoExR ψ = true)
    (hlin : isLinearTargetFormula LraTargeting.here ψ = true)
    (hdom : sepTp = true → LraTimesInDataDomain τ)
    (htp : sepTp = false → NoTargetLraTp LraTargeting.here ψ = true) :
    (elimOneExR_philly sepTp ψ).sat τ i ν ↔ ∃ z : ℝ, ψ.sat τ i (RV.extend ν z) := by
  classical
  let φ := separateLraDBWith sepTp LraTargeting.here ψ
  let E := LraErasure.opt V
  have hn := separateLraDBWith_noExR sepTp LraTargeting.here ψ hno
  have hr := separateLraDBWith_noTargetRel sepTp LraTargeting.here ψ
  have hl := separateLraDBWith_preserves_linearTarget sepTp LraTargeting.here LraTargeting.here ψ hlin
  have ht : NoTargetLraTp E.target φ = true := by
    cases sepTp
    · exact separateLraDBWith_preserves_noTargetTp false _ _ ψ (htp rfl)
    · exact separateLraDBWith_noTargetTp_of_true _ ψ
  let ts := collectLraTemplates E φ
  let bs := lraBoundaryValues ts τ ν
  have mem t (ht : t ∈ ts) a ha : t.eval ν a ∈ bs :=
    (mem_lraBoundaryValues ts τ ν _).2 ⟨t, ht, a, ha, rfl⟩
  have neg z (hz : ∀ b ∈ bs, z < b) :
      (substLraVirtualPt E .negInf φ).sat τ i ν ↔ φ.sat τ i (RV.extend ν z) := by
    rw [← lraOptVal ν z]
    exact eval_substLraVirtualPt_negInf E φ hn hr ht hl τ ν z
      (fun t ht a ha => hz _ (mem t ht a ha)) i
  have exactPt (t : LraTemplate V) (a : Fin t.slots → ℝ) :
      (substLraVirtualPt (initialLraSlotErasure t.slots V) (.exact t.poly) φ).sat τ i
        (Sum.elim a ν) ↔ φ.sat τ i (RV.extend ν (t.eval ν a)) := by
    rw [← lraSlotVal a ν (t.eval ν a)]
    exact eval_substLraVirtualPt_exact (initialLraSlotErasure t.slots V) t.poly φ hn hr ht hl τ
      (Sum.elim a ν) i
  have afterPt (t : LraTemplate V) (a : Fin t.slots → ℝ) z (hz : t.eval ν a < z)
      (hg : ∀ c ∈ bs, t.eval ν a < c → z < c) :
      (substLraVirtualPt (initialLraSlotErasure t.slots V) (.after t.poly) φ).sat τ i
        (Sum.elim a ν) ↔ φ.sat τ i (RV.extend ν z) := by
    rw [← lraSlotVal a ν z]
    apply eval_substLraVirtualPt_after (initialLraSlotErasure t.slots V) t.poly φ hn hr ht hl τ
      (Sum.elim a ν) z hz _ i
    exact lraTemplate_bounds_transfer φ E (initialLraSlotErasure t.slots V) rfl ν
      (Sum.elim a ν) (by rw [lraOptVal, lraSlotVal])
      τ.dataDomain (fun c => t.eval ν a < c → z < c)
        (fun b hb asg ha => hg _ (mem b hb asg ha))
  have hs z : φ.sat τ i (RV.extend ν z) ↔ ψ.sat τ i (RV.extend ν z) :=
    separateLraDBWith_sound sepTp τ hdom _ ψ i _
  change (lraDisjoinCore (lraCandidatesCore φ)).sat τ i ν ↔ _
  rw [lraDisjoinCore_sat]
  constructor
  · rintro ⟨cand, hc, h⟩
    simp only [lraCandidatesCore, List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with (rfl | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩
    · obtain ⟨z, hz⟩ := lraBelow_all bs
      exact ⟨z, (hs z).1 ((neg z hz).1 h)⟩
    · obtain ⟨a, _, ha⟩ := (lraBindActiveSlots_sat _ _ τ i ν).1 h
      exact ⟨t.eval ν a, (hs _).1 ((exactPt t a).1 ha)⟩
    · obtain ⟨a, _, ha⟩ := (lraBindActiveSlots_sat _ _ τ i ν).1 h
      obtain ⟨z, hz, hg⟩ := lraAbove_gap bs (t.eval ν a)
      exact ⟨z, (hs z).1 ((afterPt t a z hz hg).1 ha)⟩
  · rintro ⟨z, hz⟩
    have hz' := (hs z).2 hz
    rcases lraLower_cell bs z with hb | ⟨b, hb, hcell⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_cons_self ..), (neg z hb).2 hz'⟩
    · obtain ⟨t, ht, a, ha, rfl⟩ := (mem_lraBoundaryValues ts τ ν b).1 hb
      rcases hcell with rfl | ⟨hzlt, hg⟩
      · refine ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht)), ?_⟩
        exact (lraBindActiveSlots_sat _ _ τ i ν).2 ⟨a, ha, (exactPt t a).2 hz'⟩
      · refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem ht), ?_⟩
        exact (lraBindActiveSlots_sat _ _ τ i ν).2 ⟨a, ha, (afterPt t a z hzlt hg).2 hz'⟩

def noBoundRealLraTpAux {σ : Vocabulary} :
    {W : Type} → LraTargeting W → CoreFormula σ W → Bool
  | _, _, .atom _ | _, _, .rel _ _ => true
  | _, D, .tp v => !D.test v
  | _, D, .neg p | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p => noBoundRealLraTpAux D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q =>
      noBoundRealLraTpAux D p && noBoundRealLraTpAux D q
  | _, D, .exAdom p => noBoundRealLraTpAux D.lift p
  | _, D, .exR p => noBoundRealLraTpAux D.liftOrHere p

def noBoundRealLraTp {σ : Vocabulary} {V : Type} (φ : CoreFormula σ V) : Bool :=
  noBoundRealLraTpAux LraTargeting.none φ

def rqcCollapseLraPhilly (sepTp : Bool) {σ : Vocabulary} :
    {W : Type} → CoreFormula σ W → CoreFormula σ W
  | _, .atom a => .atom a
  | _, .rel r xs => .rel r xs
  | _, .tp v => .tp v
  | _, .neg p => .neg (rqcCollapseLraPhilly sepTp p)
  | _, .conj p q => .conj (rqcCollapseLraPhilly sepTp p) (rqcCollapseLraPhilly sepTp q)
  | _, .disj p q => .disj (rqcCollapseLraPhilly sepTp p) (rqcCollapseLraPhilly sepTp q)
  | _, .prev I p => .prev I (rqcCollapseLraPhilly sepTp p)
  | _, .once I p => .once I (rqcCollapseLraPhilly sepTp p)
  | _, .since I p q =>
      .since I (rqcCollapseLraPhilly sepTp p) (rqcCollapseLraPhilly sepTp q)
  | _, .next I p => .next I (rqcCollapseLraPhilly sepTp p)
  | _, .eventually I p => .eventually I (rqcCollapseLraPhilly sepTp p)
  | _, .until I p q =>
      .until I (rqcCollapseLraPhilly sepTp p) (rqcCollapseLraPhilly sepTp q)
  | _, .exAdom p => .exAdom (rqcCollapseLraPhilly sepTp p)
  | _, .exR p => elimOneExR_philly sepTp (rqcCollapseLraPhilly sepTp p)

theorem rqcCollapseLraPhilly_noExR (sepTp : Bool) {σ : Vocabulary} {W : Type}
    (φ : CoreFormula σ W) : lraNoExR (rqcCollapseLraPhilly sepTp φ) = true := by
  induction φ with
  | exR p ih => exact elimOneExR_philly_noExR sepTp _
  | _ => simp [rqcCollapseLraPhilly, lraNoExR, *]

-- Replacing non-target variables by zero and folding constant subterms both
-- preserve successful extraction for a different target.
private inductive LraPolyRecode {W U : Type} (D : LraTargeting W) (F : LraTargeting U) :
    RV.Poly W → RV.Poly U → Prop
  | const (q : ℚ) : LraPolyRecode D F (.const q) (.const q)
  | var {w u} : D.test w = F.test u → LraPolyRecode D F (.var w) (.var u)
  | erase {w} : D.test w = false → LraPolyRecode D F (.var w) (.const 0)
  | add {a b a' b'} : LraPolyRecode D F a a' → LraPolyRecode D F b b' →
      LraPolyRecode D F (.add a b) (.add a' b')
  | sub {a b a' b'} : LraPolyRecode D F a a' → LraPolyRecode D F b b' →
      LraPolyRecode D F (.sub a b) (.sub a' b')
  | mul {a b a' b'} : LraPolyRecode D F a a' → LraPolyRecode D F b b' →
      LraPolyRecode D F (.mul a b) (.mul a' b')
  | fold {a a' q} : LraPolyRecode D F a a' → polyConstant a' = some q →
      LraPolyRecode D F a (.const q)

private theorem lraExtract_constant {W : Type} (D : LraTargeting W)
    (p : RV.Poly W) {q : ℚ} (h : polyConstant p = some q) :
    extractLinearPoly D p = some (0, p) := by
  induction p generalizing q with
  | const => rfl
  | var => cases h
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
      simp only [polyConstant, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, _⟩ := h
      simp [extractLinearPoly, ia hx, ib hy]

private theorem LraPolyRecode.constant {W U : Type} {D : LraTargeting W} {F : LraTargeting U}
    {p : RV.Poly W} {p' : RV.Poly U} (h : LraPolyRecode D F p p') {q : ℚ}
    (hq : polyConstant p = some q) : polyConstant p' = some q := by
  induction h generalizing q with
  | const => exact hq
  | var | erase => cases hq
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib =>
      simp only [polyConstant, Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
      obtain ⟨x, hx, y, hy, he⟩ := hq
      simpa [polyConstant, ia hx, ib hy] using he
  | fold _ he ih =>
      have hh := he.symm.trans (ih hq)
      cases hh
      rfl

private theorem LraPolyRecode.extract {W U : Type} {D : LraTargeting W} {F : LraTargeting U}
    {p : RV.Poly W} {p' : RV.Poly U} (h : LraPolyRecode D F p p')
    {c : ℚ} {r : RV.Poly W} (he : extractLinearPoly D p = some (c, r)) :
    ∃ r', extractLinearPoly F p' = some (c, r') ∧ LraPolyRecode D F r r' := by
  induction h generalizing c r with
  | const q => cases he; exact ⟨_, rfl, .const q⟩
  | var hw =>
      simp only [extractLinearPoly, hw] at he ⊢
      split at he
      · rename_i ht
        cases he
        exact ⟨_, by simp [ht], .const _⟩
      · rename_i ht
        cases he
        exact ⟨_, by simp [ht], .var hw⟩
  | erase hw =>
      simp [extractLinearPoly, hw] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, rfl, .erase hw⟩
  | add ha hb ia ib | sub ha hb ia ib =>
      simp only [extractLinearPoly, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def] at he
      obtain ⟨⟨ca, ra⟩, hea, ⟨cb, rb⟩, heb, he⟩ := he
      cases he
      obtain ⟨ra', hea', hra⟩ := ia hea
      obtain ⟨rb', heb', hrb⟩ := ib heb
      first
      | exact ⟨.add ra' rb', by simp [extractLinearPoly, hea', heb'], .add hra hrb⟩
      | exact ⟨.sub ra' rb', by simp [extractLinearPoly, hea', heb'], .sub hra hrb⟩
  | mul ha hb ia ib =>
      simp only [extractLinearPoly, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨ca, ra⟩, hea, ⟨cb, rb⟩, heb, he⟩ := he
      obtain ⟨ra', hea', hra⟩ := ia hea
      obtain ⟨rb', heb', hrb⟩ := ib heb
      dsimp only at he
      by_cases hca : ca = 0 <;> by_cases hcb : cb = 0
      · simp [hca, hcb, Option.pure_def] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, by simp [extractLinearPoly, hea', heb', hca, hcb], .mul hra hrb⟩
      · simp only [hca, hcb, ite_true, ite_false, Option.bind_eq_some_iff, Option.pure_def] at he
        obtain ⟨q, hq, he⟩ := he
        cases he
        exact ⟨_, by simp [extractLinearPoly, hea', heb', hca, hcb, hra.constant hq],
          .mul (.const _) hrb⟩
      · simp only [hca, hcb, ite_true, ite_false, Option.bind_eq_some_iff, Option.pure_def] at he
        obtain ⟨q, hq, he⟩ := he
        cases he
        exact ⟨_, by simp [extractLinearPoly, hea', heb', hca, hcb, hrb.constant hq],
          .mul hra (.const _)⟩
      · simp [hca, hcb] at he
  | fold _ hq ih =>
      obtain ⟨r', he', hr'⟩ := ih he
      rw [lraExtract_constant F _ hq] at he'
      cases he'
      exact ⟨_, rfl, .fold hr' hq⟩

private theorem LraPolyRecode.linear {W U : Type} {D : LraTargeting W} {F : LraTargeting U}
    {p : RV.Poly W} {p' : RV.Poly U} (h : LraPolyRecode D F p p')
    (hl : (extractLinearPoly D p).isSome = true) : (extractLinearPoly F p').isSome = true := by
  obtain ⟨⟨c, r⟩, he⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨r', he', _⟩ := h.extract he
  exact Option.isSome_iff_exists.mpr ⟨(c, r'), he'⟩

private theorem lraExtract_rest_recode {W : Type} (T D : LraTargeting W)
    (hd : ∀ w, T.test w = true → D.test w = false) (p : RV.Poly W)
    {c : ℚ} {r : RV.Poly W} (h : extractLinearPoly T p = some (c, r)) :
    LraPolyRecode D D p r := by
  induction p generalizing c r with
  | const q => cases h; exact .const q
  | var w =>
      simp only [extractLinearPoly] at h
      split at h
      · rename_i hw
        cases h
        exact .erase (hd w hw)
      · cases h
        exact .var rfl
  | add a b ia ib | sub a b ia ib =>
      simp only [extractLinearPoly, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def] at h
      obtain ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, h⟩ := h
      cases h
      first | exact .add (ia ha) (ib hb) | exact .sub (ia ha) (ib hb)
  | mul a b ia ib =>
      simp only [extractLinearPoly, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, h⟩ := h
      dsimp only at h
      by_cases hca : ca = 0 <;> by_cases hcb : cb = 0
      · simp [hca, hcb, Option.pure_def] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .mul (ia ha) (ib hb)
      · simp only [hca, hcb, ite_true, ite_false, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨q, hq, h⟩ := h
        cases h
        exact .mul (.fold (ia ha) hq) (ib hb)
      · simp only [hca, hcb, ite_true, ite_false, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨q, hq, h⟩ := h
        cases h
        exact .mul (ia ha) (.fold (ib hb) hq)
      · simp [hca, hcb] at h

private theorem lraRename_recode {W U : Type} (D : LraTargeting W) (F : LraTargeting U)
    (f : W → U) (hf : ∀ w, D.test w = F.test (f w)) (p : RV.Poly W) :
    LraPolyRecode D F p (p.rename f) := by
  induction p with
  | const => exact .const _
  | var => exact .var (hf _)
  | add _ _ ha hb => exact .add ha hb
  | sub _ _ ha hb => exact .sub ha hb
  | mul _ _ ha hb => exact .mul ha hb

private theorem lraProject_recode {W U : Type} (E : LraErasure W U)
    (D : LraTargeting W) (F : LraTargeting U)
    (hf : ∀ w hw, D.test w = F.test (E.project w hw)) (p : RV.Poly W)
    (hp : lraPolyNoTarget E.target p = true) : LraPolyRecode D F p (E.projectPoly p hp) := by
  induction p with
  | const => exact .const _
  | var => exact .var (hf _ _)
  | add _ _ ha hb => exact .add (ha _) (hb _)
  | sub _ _ ha hb => exact .sub (ha _) (hb _)
  | mul _ _ ha hb => exact .mul (ha _) (hb _)

private theorem lraAtom_linear_parts {W : Type} {D : LraTargeting W} {a : RV.ArithAtom W}
    (h : (extractLinearTargetAtom D a).isSome = true) :
    (extractLinearPoly D (arithAtomParts a).2.1).isSome = true ∧
      (extractLinearPoly D (arithAtomParts a).2.2).isSome = true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  unfold extractLinearTargetAtom at hb
  generalize arithAtomParts a = parts at hb ⊢
  obtain ⟨op, l, r⟩ := parts
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨cl, hl, cr, hr, _⟩ := hb
  exact ⟨Option.isSome_iff_exists.mpr ⟨cl, hl⟩, Option.isSome_iff_exists.mpr ⟨cr, hr⟩⟩

private theorem lraExtract_target_linear {W : Type} (T D : LraTargeting W)
    (hd : ∀ w, T.test w = true → D.test w = false) (a : RV.ArithAtom W)
    {na : LinearTargetAtom W} (h : extractLinearTargetAtom T a = some na)
    (hl : (extractLinearTargetAtom D a).isSome = true) :
    (match (generalizing := false) na with
    | .free b => (extractLinearTargetAtom D b).isSome = true
    | .unit _ b => (extractLinearPoly D b).isSome = true) := by
  obtain ⟨hl, hr⟩ := lraAtom_linear_parts hl
  unfold extractLinearTargetAtom at h
  generalize arithAtomParts a = parts at h hl hr
  obtain ⟨op, l, r⟩ := parts
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨cl, rl⟩, hcl, ⟨cr, rr⟩, hcr, h⟩ := h
  have hrl := (lraExtract_rest_recode T D hd l hcl).linear hl
  have hrr := (lraExtract_rest_recode T D hd r hcr).linear hr
  dsimp only at h
  split at h
  · cases h
    exact lraMkAtom_linear D op hrl hrr
  · cases h
    obtain ⟨⟨a, ra⟩, ha⟩ := Option.isSome_iff_exists.mp hrl
    obtain ⟨⟨b, rb⟩, hb⟩ := Option.isSome_iff_exists.mp hrr
    change (extractLinearPoly D (.mul (.const _) (.sub rr rl))).isSome = true
    by_cases hz : b - a = 0 <;> simp [extractLinearPoly, ha, hb, polyConstant, hz]

private theorem lraProjectAtom_linear {W U : Type} (E : LraErasure W U)
    (D : LraTargeting W) (F : LraTargeting U)
    (hf : ∀ w hw, D.test w = F.test (E.project w hw)) (a : RV.ArithAtom W)
    (ha : lraAtomNoTarget E.target a = true) (hl : (extractLinearTargetAtom D a).isSome = true) :
    (extractLinearTargetAtom F (E.projectAtom a ha)).isSome = true := by
  obtain ⟨hl, hr⟩ := lraAtom_linear_parts hl
  obtain ⟨hleft, hright⟩ := Bool.and_eq_true_iff.mp
    (show lraPolyNoTarget E.target (arithAtomParts a).2.1 &&
      lraPolyNoTarget E.target (arithAtomParts a).2.2 = true by cases a <;> exact ha)
  have he : E.projectAtom a ha = mkArithAtom (arithAtomParts a).1
      (E.projectPoly (arithAtomParts a).2.1 hleft) (E.projectPoly (arithAtomParts a).2.2 hright) := by
    cases a <;> rfl
  rw [he]
  exact lraMkAtom_linear F _ ((lraProject_recode E D F hf _ hleft).linear hl)
    ((lraProject_recode E D F hf _ hright).linear hr)

private theorem lraLift_recodes {W U : Type} (E : LraErasure W U)
    (D : LraTargeting W) (F : LraTargeting U)
    (hf : ∀ w hw, D.test w = F.test (E.project w hw)) :
    ∀ w hw, D.lift.test w = F.lift.test (E.lift.project w hw) := by
  intro w hw
  cases w with
  | none => rfl
  | some w => exact hf w hw

private theorem lraLift_disjoint {W : Type} (T D : LraTargeting W)
    (hd : ∀ w, T.test w = true → D.test w = false) :
    ∀ w, T.lift.test w = true → D.lift.test w = false := by
  intro w hw
  cases w with
  | none => rfl
  | some w => exact hd w hw

private theorem lraLift_rename_matches {W U : Type} (D : LraTargeting W) (F : LraTargeting U)
    (f : W → U) (hf : ∀ w, D.test w = F.test (f w)) :
    ∀ w, D.lift.test w = F.lift.test (Option.map f w) := by
  intro w
  cases w with
  | none => rfl
  | some w => exact hf w

private theorem lraAtom_rename_linear {W U : Type} (D : LraTargeting W) (F : LraTargeting U)
    (f : W → U) (hf : ∀ w, D.test w = F.test (f w)) (a : RV.ArithAtom W)
    (h : (extractLinearTargetAtom D a).isSome = true) :
    (extractLinearTargetAtom F (a.rename f)).isSome = true := by
  obtain ⟨hl, hr⟩ := lraAtom_linear_parts h
  have he : a.rename f = mkArithAtom (arithAtomParts a).1
      ((arithAtomParts a).2.1.rename f) ((arithAtomParts a).2.2.rename f) := by
    cases a <;> rfl
  rw [he]
  exact lraMkAtom_linear F _ ((lraRename_recode D F f hf _).linear hl)
    ((lraRename_recode D F f hf _).linear hr)

private theorem lraRename_linear {σ : Vocabulary} {W U : Type} (φ : CoreFormula σ W)
    (D : LraTargeting W) (F : LraTargeting U) (f : W → U)
    (hf : ∀ w, D.test w = F.test (f w)) (h : isLinearTargetFormula D φ = true) :
    isLinearTargetFormula F (φ.rename f) = true := by
  induction φ generalizing U with
  | atom a => exact lraAtom_rename_linear D F f hf a h
  | exAdom p ih => exact ih D.lift F.lift (Option.map f) (lraLift_rename_matches D F f hf) h
  | exR p ih =>
      obtain ⟨hl, hh⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ih D.lift F.lift _ (lraLift_rename_matches D F f hf) hl,
        ih LraTargeting.here LraTargeting.here (Option.map f) (by intro w; cases w <;> rfl) hh⟩
  | _ =>
      first
      | rfl
      | (simp only [CoreFormula.rename, isLinearTargetFormula, Bool.and_eq_true] at *; aesop)

private theorem lraRename_noTp {σ : Vocabulary} {W U : Type} (φ : CoreFormula σ W)
    (D : LraTargeting W) (F : LraTargeting U) (f : W → U)
    (hf : ∀ w, D.test w = F.test (f w)) (h : NoTargetLraTp D φ = true) :
    NoTargetLraTp F (φ.rename f) = true := by
  induction φ generalizing U with
  | tp v => simpa only [CoreFormula.rename, NoTargetLraTp, ← hf v] using h
  | exAdom p ih | exR p ih =>
      exact ih D.lift F.lift (Option.map f) (lraLift_rename_matches D F f hf) h
  | _ =>
      first
      | rfl
      | (simp only [CoreFormula.rename, NoTargetLraTp, Bool.and_eq_true] at *; aesop)

private def lraSlotTarget {V : Type} (k : Nat) (D : LraTargeting V) :
    LraTargeting (Sum (Fin k) V) := ⟨Sum.elim (fun _ => false) D.test⟩

private theorem lraSlotTarget_peel {V : Type} (k : Nat) (D : LraTargeting V) :
    ∀ v, (lraSlotTarget (k + 1) D).test v =
      (lraSlotTarget k D).lift.test (lraPeelSlot v) := by
  intro v
  rcases v with v | v
  · exact Fin.cases rfl (fun _ => rfl) v
  · rfl

private theorem lraBindActiveSlots_linear {σ : Vocabulary} (k : Nat) {V : Type}
    (D : LraTargeting V) (φ : CoreFormula σ (Sum (Fin k) V))
    (h : isLinearTargetFormula (lraSlotTarget k D) φ = true) :
    isLinearTargetFormula D (lraBindActiveSlots k φ) = true := by
  induction k with
  | zero =>
      exact lraRename_linear φ (lraSlotTarget 0 D) D (Sum.elim Fin.elim0 id)
        (by rintro (v | v); exacts [v.elim0, rfl]) h
  | succ k ih =>
      exact ih _ (lraRename_linear φ (lraSlotTarget (k + 1) D) (lraSlotTarget k D).lift
        lraPeelSlot (lraSlotTarget_peel k D) h)

private theorem lraBindActiveSlots_noTp {σ : Vocabulary} (k : Nat) {V : Type}
    (D : LraTargeting V) (φ : CoreFormula σ (Sum (Fin k) V))
    (h : NoTargetLraTp (lraSlotTarget k D) φ = true) :
    NoTargetLraTp D (lraBindActiveSlots k φ) = true := by
  induction k with
  | zero =>
      exact lraRename_noTp φ (lraSlotTarget 0 D) D (Sum.elim Fin.elim0 id)
        (by rintro (v | v); exacts [v.elim0, rfl]) h
  | succ k ih =>
      exact ih _ (lraRename_noTp φ (lraSlotTarget (k + 1) D) (lraSlotTarget k D).lift
        lraPeelSlot (lraSlotTarget_peel k D) h)

private theorem lraTemplates_linear {σ : Vocabulary} {W U : Type} (φ : CoreFormula σ W)
    (E : LraErasure W U) (D : LraTargeting W) (F : LraTargeting U)
    (hd : ∀ w, E.target.test w = true → D.test w = false)
    (hf : ∀ w hw, D.test w = F.test (E.project w hw))
    (hl : isLinearTargetFormula D φ = true) :
    ∀ t ∈ collectLraTemplates E φ,
      (extractLinearPoly (lraSlotTarget t.slots F) t.poly).isSome = true := by
  induction φ generalizing U with
  | atom a =>
      simp only [collectLraTemplates]
      split
      · rename_i θ b he
        have hb : lraPolyNoTarget E.target b = true :=
          extractLinearTargetAtom_noTarget E.target a he
        have hbl := lraExtract_target_linear E.target D hd a he hl
        simp only [dite_eq_left hb, List.mem_singleton]
        rintro t rfl
        exact (lraRename_recode F (lraSlotTarget 0 F) Sum.inr (fun _ => rfl) _).linear
          ((lraProject_recode E D F hf b hb).linear hbl)
      · simp
  | rel | tp | exR => simp [collectLraTemplates]
  | neg p ih | prev _ p ih | once _ p ih | next _ p ih | eventually _ p ih =>
      exact ih E D F hd hf hl
  | conj p q ip iq | disj p q ip iq | since _ p q ip iq | «until» _ p q ip iq =>
      obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hl
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ip E D F hd hf hp t ht
      · exact iq E D F hd hf hq t ht
  | exAdom p ih =>
      intro t ht
      obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
      have hb := ih E.lift D.lift F.lift (lraLift_disjoint E.target D hd)
        (lraLift_recodes E D F hf) hl t hmem
      apply (lraRename_recode (lraSlotTarget t.slots F.lift)
        (lraSlotTarget (t.slots + 1) F) _ ?_ t.poly).linear hb
      rintro (s | (_ | u)) <;> rfl

private def LraPointLinear {U : Type} (D : LraTargeting U) (pt : LraVirtualPt U) : Prop :=
  match pt with
  | .negInf => True
  | .exact p | .after p => (extractLinearPoly D p).isSome = true

private theorem lraPointLinear_lift {U : Type} (D : LraTargeting U) (pt : LraVirtualPt U)
    (hp : LraPointLinear D pt) : LraPointLinear D.lift pt.lift := by
  cases pt with
  | negInf => trivial
  | exact p | after p =>
      exact (lraRename_recode D D.lift Option.some (fun _ => rfl) p).linear hp

private theorem lraFalsum_linear {σ : Vocabulary} {U : Type} (D : LraTargeting U) :
    isLinearTargetFormula D (lraCoreFalsum (σ := σ)) = true := by
  exact lraMkAtom_linear D .eq (by rfl) (by rfl)

private theorem lraVerum_linear {σ : Vocabulary} {U : Type} (D : LraTargeting U) :
    isLinearTargetFormula D (lraCoreVerum (σ := σ)) = true := by
  exact lraMkAtom_linear D .eq (by rfl) (by rfl)

private theorem lraSubst_linear {σ : Vocabulary} {W U : Type} (φ : CoreFormula σ W)
    (E : LraErasure W U) (D : LraTargeting W) (F : LraTargeting U)
    (hd : ∀ w, E.target.test w = true → D.test w = false)
    (hf : ∀ w hw, D.test w = F.test (E.project w hw))
    (hl : isLinearTargetFormula D φ = true) (pt : LraVirtualPt U)
    (hp : LraPointLinear F pt) :
    isLinearTargetFormula F (substLraVirtualPt E pt φ) = true := by
  induction φ generalizing U with
  | atom a =>
      rw [substLraVirtualPt]
      split
      · rename_i b he
        have hb : lraAtomNoTarget E.target b = true :=
          extractLinearTargetAtom_noTarget E.target a he
        simp only [dite_eq_left hb]
        exact lraProjectAtom_linear E D F hf b hb (lraExtract_target_linear E.target D hd a he hl)
      · rename_i θ b he
        have hb : lraPolyNoTarget E.target b = true :=
          extractLinearTargetAtom_noTarget E.target a he
        simp only [dite_eq_left hb]
        have hbl := (lraProject_recode E D F hf b hb).linear
          (lraExtract_target_linear E.target D hd a he hl)
        cases pt with
        | negInf => cases θ <;> first | exact lraFalsum_linear F | exact lraVerum_linear F
        | exact t => exact lraMkAtom_linear F θ hp hbl
        | after t =>
            cases θ
            · exact lraFalsum_linear F
            · exact lraVerum_linear F
            · exact lraMkAtom_linear F .lt hp hbl
            · exact lraMkAtom_linear F .lt hp hbl
            · exact lraMkAtom_linear F .le hbl hp
            · exact lraMkAtom_linear F .le hbl hp
      · exact lraFalsum_linear F
  | rel | tp =>
      rw [substLraVirtualPt]
      split
      · rfl
      · exact lraFalsum_linear F
  | exR => exact lraFalsum_linear F
  | exAdom p ih =>
      exact ih E.lift D.lift F.lift (lraLift_disjoint E.target D hd)
        (lraLift_recodes E D F hf) hl pt.lift (lraPointLinear_lift F pt hp)
  | _ =>
      simp only [substLraVirtualPt, isLinearTargetFormula, Bool.and_eq_true] at *
      aesop

private theorem lraSubst_noTp {σ : Vocabulary} {W U : Type} (φ : CoreFormula σ W)
    (E : LraErasure W U) (D : LraTargeting W) (F : LraTargeting U)
    (hf : ∀ w hw, D.test w = F.test (E.project w hw))
    (hl : NoTargetLraTp D φ = true) (pt : LraVirtualPt U) :
    NoTargetLraTp F (substLraVirtualPt E pt φ) = true := by
  induction φ generalizing U with
  | atom a =>
      rw [substLraVirtualPt]
      split
      · split <;> rfl
      · split
        · cases pt with
          | negInf => cases ‹CmpOp› <;> rfl
          | exact => rfl
          | after => cases ‹CmpOp› <;> rfl
        · rfl
      · rfl
  | rel =>
      rw [substLraVirtualPt]
      split <;> rfl
  | tp v =>
      rw [substLraVirtualPt]
      split
      · simpa only [NoTargetLraTp, ← hf v ‹_›] using hl
      · rfl
  | exR => rfl
  | exAdom p ih => exact ih E.lift D.lift F.lift (lraLift_recodes E D F hf) hl pt.lift
  | _ =>
      simp only [substLraVirtualPt, NoTargetLraTp, Bool.and_eq_true] at *
      aesop

private theorem lraHere_disjoint {V : Type} (D : LraTargeting V) :
    ∀ w, (LraTargeting.here : LraTargeting (Option V)).test w = true →
      D.lift.test w = false := by
  intro w hw
  cases w
  · rfl
  · cases hw

private theorem lraOpt_recodes {V : Type} (D : LraTargeting V) :
    ∀ w hw, D.lift.test w = D.test ((LraErasure.opt V).project w hw) := by
  intro w hw
  cases w
  · cases hw
  · rfl

private theorem lraSlots_recodes {V : Type} (k : Nat) (D : LraTargeting V) :
    ∀ w hw, D.lift.test w = (lraSlotTarget k D).test ((initialLraSlotErasure k V).project w hw) := by
  intro w hw
  cases w
  · cases hw
  · rfl

private theorem elimOneExR_linear {σ : Vocabulary} {V : Type} (sepTp : Bool)
    (D : LraTargeting V) (ψ : CoreFormula σ (Option V))
    (h : isLinearTargetFormula D.lift ψ = true) :
    isLinearTargetFormula D (elimOneExR_philly sepTp ψ) = true := by
  let φ := separateLraDBWith sepTp LraTargeting.here ψ
  have hl := separateLraDBWith_preserves_linearTarget sepTp LraTargeting.here D.lift ψ h
  have ht := lraTemplates_linear φ (LraErasure.opt V) D.lift D
    (lraHere_disjoint D) (lraOpt_recodes D) hl
  have go (xs : List (CoreFormula σ V)) (hx : ∀ q ∈ xs, isLinearTargetFormula D q = true) :
      isLinearTargetFormula D (lraDisjoinCore xs) = true := by
    induction xs with
    | nil => exact lraFalsum_linear D
    | cons q qs ih =>
        exact Bool.and_eq_true_iff.mpr ⟨hx q (List.mem_cons_self ..),
          ih (fun q hq => hx q (List.mem_cons_of_mem _ hq))⟩
  apply go
  intro q hq
  simp only [lraCandidatesCore, List.mem_append, List.mem_cons, List.mem_map] at hq
  rcases hq with (rfl | ⟨t, hm, rfl⟩) | ⟨t, hm, rfl⟩
  · exact lraSubst_linear φ (LraErasure.opt V) D.lift D (lraHere_disjoint D)
      (lraOpt_recodes D) hl .negInf trivial
  · exact lraBindActiveSlots_linear _ D _ (lraSubst_linear φ _ D.lift _
      (lraHere_disjoint D) (lraSlots_recodes t.slots D) hl (.exact t.poly) (ht t hm))
  · exact lraBindActiveSlots_linear _ D _ (lraSubst_linear φ _ D.lift _
      (lraHere_disjoint D) (lraSlots_recodes t.slots D) hl (.after t.poly) (ht t hm))

private theorem elimOneExR_noTp {σ : Vocabulary} {V : Type} (sepTp : Bool)
    (D : LraTargeting V) (ψ : CoreFormula σ (Option V))
    (h : NoTargetLraTp D.lift ψ = true) :
    NoTargetLraTp D (elimOneExR_philly sepTp ψ) = true := by
  let φ := separateLraDBWith sepTp LraTargeting.here ψ
  have hl := separateLraDBWith_preserves_noTargetTp sepTp LraTargeting.here D.lift ψ h
  have go (xs : List (CoreFormula σ V)) (hx : ∀ q ∈ xs, NoTargetLraTp D q = true) :
      NoTargetLraTp D (lraDisjoinCore xs) = true := by
    induction xs with
    | nil => rfl
    | cons q qs ih =>
        exact Bool.and_eq_true_iff.mpr ⟨hx q (List.mem_cons_self ..),
          ih (fun q hq => hx q (List.mem_cons_of_mem _ hq))⟩
  apply go
  intro q hq
  simp only [lraCandidatesCore, List.mem_append, List.mem_cons, List.mem_map] at hq
  rcases hq with (rfl | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩
  · exact lraSubst_noTp φ (LraErasure.opt V) D.lift D (lraOpt_recodes D) hl .negInf
  · exact lraBindActiveSlots_noTp _ D _ (lraSubst_noTp φ _ D.lift _
      (lraSlots_recodes t.slots D) hl (.exact t.poly))
  · exact lraBindActiveSlots_noTp _ D _ (lraSubst_noTp φ _ D.lift _
      (lraSlots_recodes t.slots D) hl (.after t.poly))

private theorem rqcCollapse_linear {σ : Vocabulary} {V : Type} (sepTp : Bool)
    (φ : CoreFormula σ V) (D : LraTargeting V) (h : isLinearTargetFormula D φ = true) :
    isLinearTargetFormula D (rqcCollapseLraPhilly sepTp φ) = true := by
  induction φ with
  | exR p ih => exact elimOneExR_linear sepTp D _ (ih _ (Bool.and_eq_true_iff.mp h).1)
  | _ =>
      first
      | rfl
      | assumption
      | (simp only [rqcCollapseLraPhilly, isLinearTargetFormula, Bool.and_eq_true] at *; aesop)

private theorem rqcCollapse_noTp {σ : Vocabulary} {V : Type} (sepTp : Bool)
    (φ : CoreFormula σ V) (D : LraTargeting V) (h : NoTargetLraTp D φ = true) :
    NoTargetLraTp D (rqcCollapseLraPhilly sepTp φ) = true := by
  induction φ with
  | exR p ih => exact elimOneExR_noTp sepTp D _ (ih _ h)
  | _ =>
      first
      | rfl
      | assumption
      | (simp only [rqcCollapseLraPhilly, NoTargetLraTp, Bool.and_eq_true] at *; aesop)

private theorem noBoundRealLraTpAux_noTp {σ : Vocabulary} {W : Type} (φ : CoreFormula σ W)
    (D F : LraTargeting W) (hf : ∀ w, D.test w = false → F.test w = false)
    (h : noBoundRealLraTpAux D φ = true) : NoTargetLraTp F φ = true := by
  induction φ with
  | tp v => simpa [NoTargetLraTp] using hf v (by simpa [noBoundRealLraTpAux] using h)
  | exAdom p ih => exact ih D.lift F.lift (by intro w hw; cases w; exacts [rfl, hf _ hw]) h
  | exR p ih => exact ih D.liftOrHere F.lift (by intro w hw; cases w; exacts [rfl, hf _ hw]) h
  | _ =>
      first
      | rfl
      | (simp only [noBoundRealLraTpAux, NoTargetLraTp, Bool.and_eq_true] at *; aesop)

theorem rqcCollapseLraPhilly_sound {σ : Vocabulary} (sepTp : Bool)
    (τ : IndexedTrace σ) {W : Type} (φ : CoreFormula σ W)
    (hlin : isLinearTargetFormula LraTargeting.none φ = true)
    (hdom : sepTp = true → LraTimesInDataDomain τ)
    (htp : sepTp = false → noBoundRealLraTp φ = true) :
    ∀ (i : Fin τ.len) (ν : W → ℝ),
      (rqcCollapseLraPhilly sepTp φ).sat τ i ν ↔ φ.sat τ i ν := by
  have lift_none {V : Type} : (LraTargeting.none : LraTargeting V).lift = LraTargeting.none := by
    apply congrArg LraTargeting.mk
    funext w
    cases w <;> rfl
  have sub_none {V : Type} (p : CoreFormula σ (Option V)) :
      noBoundRealLraTpAux (LraTargeting.none : LraTargeting V).liftOrHere p = true →
        noBoundRealLraTp p = true := by
    intro hp
    have mono : ∀ {U : Type} (q : CoreFormula σ U) (D F : LraTargeting U),
        (∀ w, D.test w = false → F.test w = false) →
        noBoundRealLraTpAux D q = true → noBoundRealLraTpAux F q = true := by
      intro U q D F hf h
      induction q with
      | tp v => simpa [noBoundRealLraTpAux] using hf v (by simpa [noBoundRealLraTpAux] using h)
      | exAdom q ih =>
          exact ih D.lift F.lift (by intro w hw; cases w; exacts [rfl, hf _ hw]) h
      | exR q ih =>
          exact ih D.liftOrHere F.liftOrHere (by intro w hw; cases w; exacts [hw, hf _ hw]) h
      | _ =>
          first
          | rfl
          | (simp only [noBoundRealLraTpAux, Bool.and_eq_true] at *; aesop)
    exact mono p _ _ (fun _ _ => rfl) hp
  induction φ with
  | exR p ih =>
      obtain ⟨hn, hh⟩ := Bool.and_eq_true_iff.mp hlin
      rw [lift_none] at hn
      intro i ν
      change (elimOneExR_philly sepTp (rqcCollapseLraPhilly sepTp p)).sat τ i ν ↔
        ∃ z, p.sat τ i (RV.extend ν z)
      have ht (hs : sepTp = false) : NoTargetLraTp LraTargeting.here p = true :=
        noBoundRealLraTpAux_noTp p LraTargeting.none.liftOrHere LraTargeting.here
          (by intro w hw; cases w; exacts [hw, rfl]) (htp hs)
      exact (elimOneExR_philly_sound sepTp τ i ν (rqcCollapseLraPhilly_noExR sepTp p)
        (rqcCollapse_linear sepTp p LraTargeting.here hh) hdom
        (fun hs => rqcCollapse_noTp sepTp p _ (ht hs))).trans
          (exists_congr fun z => ih hn (fun hs => sub_none p (htp hs)) i (RV.extend ν z))
  | exAdom p ih =>
      have hn : isLinearTargetFormula LraTargeting.none p = true := by
        simpa only [isLinearTargetFormula, lift_none] using hlin
      have ht (hs : sepTp = false) : noBoundRealLraTp p = true := by
        simpa only [noBoundRealLraTp, noBoundRealLraTpAux, lift_none] using htp hs
      simp [rqcCollapseLraPhilly, CoreFormula.sat, ih hn ht]
  | conj p q ip iq | disj p q ip iq | since _ p q ip iq | «until» _ p q ip iq =>
      obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hlin
      have ht (hs : sepTp = false) : noBoundRealLraTp p = true ∧ noBoundRealLraTp q = true :=
        Bool.and_eq_true_iff.mp (htp hs)
      simp [rqcCollapseLraPhilly, CoreFormula.sat, ip hp (fun hs => (ht hs).1),
        iq hq (fun hs => (ht hs).2)]
  | neg p ih | prev _ p ih | once _ p ih | next _ p ih | eventually _ p ih =>
      simp [rqcCollapseLraPhilly, CoreFormula.sat, ih hlin htp]
  | _ => intros; rfl

/-! ## Two-Sided Compiled Runtime Integration -/

structure LraPhillyPlan (σ : Vocabulary) (V : Type) where
  body : QueryPlan σ V
  past : ℚ
  future : ℚ
  pastNonnegative : 0 ≤ past
  futureNonnegative : 0 ≤ future

def LraEventTimesInSnapshot {σ : Vocabulary} (τ : IndexedTrace σ) : Prop :=
  ∀ i : Fin τ.len, ((τ.baseIdx + i.val : Nat) : ℝ) ∈ τ.snapshotData i

def compileLraPhillyRqc (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (p : CoreFormula σ V) : Except CompileError (LraPhillyPlan σ V) :=
  if !wellFormedQ p then .error .malformedInterval
  else if !guardedAdomQ p then .error .unguardedAdom
  else if !hasLinearExRTargets p then .error .nonAffineProduct
  else if !sepTp && !noBoundRealLraTp p then .error .nonAffineProduct
  else
    match horizon p with
    | (some dm, some dp) =>
        if h : 0 ≤ dm ∧ 0 ≤ dp then
          match compileBody (rqcCollapseLraPhilly sepTp p) with
          | some body => .ok ⟨body, dm, dp, h.1, h.2⟩
          | Option.none => .error .nonAffineProduct
        else .error .malformedInterval
    | _ => .error .unboundedHorizon

@[no_expose] def evalLraPhillyPlan {σ : Vocabulary} {V : Type}
    (plan : LraPhillyPlan σ V) (τ : RationalIndexedTrace σ) (i : Fin τ.len)
    (ν : V → ℚ) : Bool :=
  let w := τ.window i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := τ.windowIndex i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  QFLinearFormula.evalQFormula ν (instantiatePlan w j plan.body)

private theorem lraTimesIn_slice {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) (ht : LraEventTimesInSnapshot τ) :
    LraTimesInDataDomain (sliceTrace τ i dm dp hm hp) := by
  unfold sliceTrace windowTrace
  let hne := windowNonempty τ i dm dp hm hp
  let lo := windowLo τ i dm dp hne
  let hi := windowHi τ i dm dp hne
  have hlo : lo ≤ hi := windowLo_le_windowHi τ i dm dp hne
  have hhi : hi < τ.len := windowHi_lt_len τ i dm dp hne
  intro j
  have hj : j.val < hi - lo + 1 := j.isLt
  let k : Fin τ.len := ⟨lo + j.val, by omega⟩
  obtain ⟨r, a, ha, b, hb⟩ := (IndexedTrace.mem_snapshotData τ k _).1 (ht k)
  apply (IndexedTrace.mem_dataDomain _ _).2
  refine ⟨j, r, a, ha, b, ?_⟩
  change a b = ((τ.baseIdx + lo + j.val : Nat) : ℝ)
  simpa only [k, Nat.add_assoc] using hb

theorem compileLraPhillyRqc_sound (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (p : CoreFormula σ V) (plan : LraPhillyPlan σ V)
    (h : compileLraPhillyRqc sepTp p = .ok plan)
    (τ : RationalIndexedTrace σ)
    (hdom : sepTp = true → LraEventTimesInSnapshot τ.toIndexedTrace)
    (i : Fin τ.len) (ν : V → ℚ) :
    evalLraPhillyPlan plan τ i ν = true ↔
      CoreFormula.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)) p := by
  classical
  unfold compileLraPhillyRqc at h
  split at h
  · contradiction
  rename_i hw
  split at h
  · contradiction
  rename_i hg
  split at h
  · contradiction
  rename_i hl
  split at h
  · contradiction
  rename_i ht
  have hw' : wellFormedQ p = true := by simpa using hw
  have hg' : guardedAdomQ p = true := by simpa using hg
  have hl' : hasLinearExRTargets p = true := by simpa using hl
  have ht' (hs : sepTp = false) : noBoundRealLraTp p = true := by simpa [hs] using ht
  split at h
  · rename_i dm dp hh
    split at h
    · rename_i hnonneg
      split at h
      · rename_i body hb
        cases h
        let w := τ.window i dm dp hnonneg.1 hnonneg.2
        let j := τ.windowIndex i dm dp hnonneg.1 hnonneg.2
        let ρ := fun v => (ν v : ℝ)
        have hdom' (hs : sepTp = true) : LraTimesInDataDomain w.toIndexedTrace := by
          rw [RationalIndexedTrace.window_toIndexedTrace]
          exact lraTimesIn_slice τ.toIndexedTrace i dm dp _ _ (hdom hs)
        have hloc := horizon_locality τ.toIndexedTrace i p ρ ((wellFormedQ_iff p).1 hw')
          ((guardedAdomQ_iff p).1 hg') hh hnonneg.1 hnonneg.2
        change QFLinearFormula.evalQFormula ν (instantiatePlan w j body) = true ↔ _
        exact (QFLinearFormula.evalQ_iff ν _).trans
          ((instantiatePlan_sound w body j ρ).trans
            ((compileBody_sound w.toIndexedTrace _ j ρ body hb).trans
              ((rqcCollapseLraPhilly_sound sepTp w.toIndexedTrace p hl' hdom' ht' j ρ).trans
                hloc.symm)))
      · contradiction
    · contradiction
  · contradiction

theorem compileLraPhillyCTRA_sound (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (p : CoreFormula σ V) (plan : CTRAPlan σ V)
    (hlin : hasLinearExRTargets p = true)
    (htp : sepTp = false → noBoundRealLraTp p = true)
    (hcomp : compileLRA (rqcCollapseLraPhilly sepTp p) = .ok plan)
    (τ : RationalIndexedTrace σ)
    (hdom : sepTp = true → LraTimesInDataDomain τ.toIndexedTrace)
    (i : Fin τ.len) (ν : V → ℚ) :
    evalPlan plan τ i ν = true ↔
      CoreFormula.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)) p := by
  exact (compileLRA_sound _ plan hcomp τ i ν).trans
    (rqcCollapseLraPhilly_sound sepTp τ.toIndexedTrace p hlin hdom htp i _)

end CRV
