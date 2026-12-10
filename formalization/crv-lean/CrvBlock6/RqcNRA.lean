module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3
public import CrvBlock6.SignedPseudoRem
public import CrvBlock6.Hormander1D
public import CrvBlock6.SymbolicNRA

@[expose] public section

/-!
# Restricted Quantifier Collapse (`fmt.pdf` Theorem 13.19) and Two-Sided Temporal NRA Compiler

This module combines Stage A and Stage B of Restricted Quantifier Collapse (RQC)
from Libkin's *Elements of Finite Model Theory* (`fmt.pdf`, Chapter 13 §13.4) with
bounded-horizon temporal runtime monitoring over `(ℝ, +, ·, <)`:

1. **DB-term separation (`fmt.pdf` Lemma 13.12)**: `separateRel` and `separateDBWith`
   rewrite relational atoms (and optionally timestamp equalities under `TimesInDataDomain`)
   that mention real-quantified variables into fresh `.exAdom` existential binders,
   producing trace-pure database leaves (`NoTargetRel` / `NoTargetDB`).
2. **First-order ordered $j$-th root (`fmt.pdf` p. 262)**: `isDefaultJthRootPure`
   expresses the $j$-th distinct real root of a univariate polynomial (defaulting to `0`
   when fewer than $j+1$ distinct real roots exist) purely in `PureNRA`.
3. **Finite RQC sample completeness (`fmt.pdf` Lemma 13.20 & eqs. (13.8)–(13.9))**:
   `fmtSamplePoints` / `fmt_rqc_sample_complete` shows that
   `{0} ∪ S ∪ {r - 1} ∪ {r + 1} ∪ {(r₁ + r₂)/2}` realizes every sign cell across any
   finite polynomial family whose roots all lie in `S`.
4. **Compile-time RQC collapse (`fmt.pdf` Theorem 13.19)**: `rqcCollapseCore` eliminates
   `.exR` quantifiers bottom-up past `.exAdom`, boolean connectives, and two-sided temporal
   operators (`prev`, `once`, `since`, `next`, `eventually`, `until`) using zero, one-graph
   (`root`, `below`, `above`), and two-graph (`midpoint`) contextual compilers discharged via
   the computable Cohen–Hörmander engine `elimPureNRA` (`CrvBlock6.SymbolicNRA`), proving
   `rqcCollapseCore_noExR` and `rqcCollapseCore_sound`.
5. **Executable bounded-horizon temporal NRA compiler**: `compileNRA : CoreFormula σ V →
   Except CompileError (NraCTRAPlan σ V)` handles arbitrary-degree polynomials across all
   two-sided temporal operators (rejecting only malformed intervals, unguarded `.exAdom`,
   or unbounded horizon), with `compileNRA_sound` and computable rational execution
   `evalNraPlanQ` / `compileNRA_sound_rational`.
-/

namespace CRV

open RV

/-! ## Core Syntax Helpers & Pure-Formula Embedding -/

def CoreFormula.NoExR {σ : Vocabulary} : {V : Type} → CoreFormula σ V → Bool
  | _, .atom _ => true
  | _, .rel _ _ => true
  | _, .tp _ => true
  | _, .neg p => p.NoExR
  | _, .conj p q | _, .disj p q => p.NoExR && q.NoExR
  | _, .prev _ p | _, .once _ p | _, .next _ p | _, .eventually _ p => p.NoExR
  | _, .since _ p q | _, .until _ p q => p.NoExR && q.NoExR
  | _, .exAdom p => p.NoExR
  | _, .exR _ => false

def coreFalsum {σ : Vocabulary} {V : Type} : CoreFormula σ V :=
  .atom (.eq (.const 0) (.const 1))

@[simp] theorem sat_coreFalsum {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) : ¬ (coreFalsum : CoreFormula σ V).sat τ i ν := by
  simp [coreFalsum, CoreFormula.sat, RV.ArithAtom.eval, RV.Poly.eval]

@[simp] theorem noExR_coreFalsum {σ : Vocabulary} {V : Type} :
    (coreFalsum : CoreFormula σ V).NoExR = true := rfl

def disjoinCore {σ : Vocabulary} {V : Type} : List (CoreFormula σ V) → CoreFormula σ V
  | [] => coreFalsum
  | [φ] => φ
  | φ :: rest => .disj φ (disjoinCore rest)

theorem sat_disjoinCore {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (xs : List (CoreFormula σ V)) :
    (disjoinCore xs).sat τ i ν ↔ ∃ φ ∈ xs, φ.sat τ i ν := by
  induction xs with
  | nil => simp [disjoinCore]
  | cons φ rest ih =>
      cases rest with
      | nil => simp [disjoinCore]
      | cons ψ tail =>
          simp only [disjoinCore, CoreFormula.sat, ih, List.mem_cons, exists_eq_or_imp]

theorem noExR_disjoinCore {σ : Vocabulary} {V : Type} (xs : List (CoreFormula σ V))
    (h : ∀ φ ∈ xs, φ.NoExR = true) : (disjoinCore xs).NoExR = true := by
  induction xs with
  | nil => simp [disjoinCore]
  | cons φ rest ih =>
      cases rest with
      | nil => exact h φ (by simp)
      | cons ψ tail =>
          have h1 := h φ (by simp)
          have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
          simp [disjoinCore, CoreFormula.NoExR, h1, h2]

def QFPolyFormula.toCore {σ : Vocabulary} {V : Type} : QFPolyFormula V → CoreFormula σ V
  | .atom a => .atom a
  | .neg φ => .neg φ.toCore
  | .conj φ ψ => .conj φ.toCore ψ.toCore
  | .disj φ ψ => .disj φ.toCore ψ.toCore

@[simp] theorem QFPolyFormula.toCore_sat {σ : Vocabulary} {V : Type}
    (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ) (φ : QFPolyFormula V) :
    φ.toCore.sat τ i ν ↔ φ.sat ν := by
  induction φ <;> simp [QFPolyFormula.toCore, CoreFormula.sat, QFPolyFormula.sat, *]

@[simp] theorem QFPolyFormula.toCore_noExR {σ : Vocabulary} {V : Type} (φ : QFPolyFormula V) :
    φ.toCore.NoExR (σ := σ) = true := by
  induction φ <;> simp [QFPolyFormula.toCore, CoreFormula.NoExR, *]

def bindStepFun {k : Nat} {V : Type} : Sum (Fin (k + 1)) V → Sum (Fin k) (Option V)
  | .inl i => Fin.cases (.inr none) (fun j => .inl j) i
  | .inr v => .inr (some v)

def bindActiveSlots {σ : Vocabulary} {V : Type} :
    (k : Nat) → CoreFormula σ (Sum (Fin k) V) → CoreFormula σ V
  | 0, φ => φ.rename (fun | .inl i => Fin.elim0 i | .inr v => v)
  | k + 1, φ => .exAdom (bindActiveSlots k (φ.rename bindStepFun))

theorem noExR_rename {σ : Vocabulary} {V W : Type} (f : V → W) (χ : CoreFormula σ V) :
    (χ.rename f).NoExR = χ.NoExR := by
  induction χ generalizing W with
  | atom _ | rel _ _ | tp _ => rfl
  | neg _ ih => exact ih f
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | since _ _ _ ih1 ih2 | «until» _ _ _ ih1 ih2 =>
      simp [CoreFormula.rename, CoreFormula.NoExR, ih1 f, ih2 f]
  | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih f
  | exAdom _ ih => exact ih (Option.map f)
  | exR _ => rfl

theorem bindActiveSlots_noExR {σ : Vocabulary} :
    ∀ (k : Nat) {V : Type} (φ : CoreFormula σ (Sum (Fin k) V)),
      φ.NoExR = true → (bindActiveSlots k φ).NoExR = true
  | 0, _, φ, hφ => by simpa [bindActiveSlots, noExR_rename] using hφ
  | k + 1, _, φ, hφ => by
      simp only [bindActiveSlots, CoreFormula.NoExR]
      apply bindActiveSlots_noExR k
      rw [noExR_rename]
      exact hφ

theorem sat_bindActiveSlots {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len) :
    ∀ (k : Nat) {V : Type} (ν : V → ℝ) (φ : CoreFormula σ (Sum (Fin k) V)),
      (bindActiveSlots k φ).sat τ i ν ↔
        ∃ a : Fin k → ℝ, (∀ s : Fin k, a s ∈ τ.dataDomain) ∧ φ.sat τ i (Sum.elim a ν)
  | 0, V, ν, φ => by
      simp only [bindActiveSlots, CoreFormula.sat_rename]
      have hfun0 : (fun x : Sum (Fin 0) V => ν (match x with | .inl i => Fin.elim0 i | .inr v => v)) =
          Sum.elim Fin.elim0 ν := by
        funext x
        cases x with
        | inl s => exact Fin.elim0 s
        | inr _ => rfl
      constructor
      · intro h
        refine ⟨Fin.elim0, fun s => Fin.elim0 s, ?_⟩
        rwa [← hfun0]
      · rintro ⟨a, _, h⟩
        have hfun : (fun x : Sum (Fin 0) V => ν (match x with | .inl i => Fin.elim0 i | .inr v => v)) =
            Sum.elim a ν := by
          funext x
          cases x with
          | inl s => exact Fin.elim0 s
          | inr _ => rfl
        rwa [hfun]
  | k + 1, V, ν, φ => by
      simp only [bindActiveSlots, CoreFormula.sat, sat_bindActiveSlots τ i k, CoreFormula.sat_rename]
      constructor
      · rintro ⟨a0, ha0, as, has, hsat⟩
        refine ⟨Fin.cons a0 as, fun s => Fin.cases ha0 has s, ?_⟩
        exact (congrArg (fun f => CoreFormula.sat τ i f φ) (by
          funext x
          cases x with
          | inl s => exact Fin.cases rfl (fun _ => rfl) s
          | inr _ => rfl)).mp hsat
      · rintro ⟨a, ha, hsat⟩
        refine ⟨a 0, ha 0, fun j => a j.succ, fun j => ha j.succ, ?_⟩
        exact (congrArg (fun f => CoreFormula.sat τ i f φ) (by
          funext x
          cases x with
          | inl s => exact Fin.cases rfl (fun _ => rfl) s
          | inr _ => rfl)).mpr hsat

/-! ## Lemma 13.12 (`fmt.pdf`): DB-Term Separation via Active-Domain Binders -/

structure Targeting (W : Type) where
  test : W → Bool

def Targeting.lift {W : Type} (D : Targeting W) : Targeting (Option W) where
  test
  | none => false
  | some w => D.test w

def Targeting.inlFalse {K W : Type} (D : Targeting W) : Targeting (Sum K W) where
  test
  | .inl _ => false
  | .inr w => D.test w

def isDistinguished (V : Type) : Targeting (Option V) where
  test
  | none => true
  | some _ => false

def CoreFormula.NoTargetRel {σ : Vocabulary} : {W : Type} → Targeting W → CoreFormula σ W → Bool
  | _, _, .atom _ => true
  | _, D, .rel r xs => (List.finRange (σ.arity r)).all (fun k => !(D.test (xs k)))
  | _, _, .tp _ => true
  | _, D, .neg p => p.NoTargetRel D
  | _, D, .conj p q | _, D, .disj p q => p.NoTargetRel D && q.NoTargetRel D
  | _, D, .prev _ p | _, D, .once _ p | _, D, .next _ p | _, D, .eventually _ p => p.NoTargetRel D
  | _, D, .since _ p q | _, D, .until _ p q => p.NoTargetRel D && q.NoTargetRel D
  | _, D, .exAdom p => p.NoTargetRel D.lift
  | _, D, .exR p => p.NoTargetRel D.lift

def CoreFormula.NoTargetTp {σ : Vocabulary} : {W : Type} → Targeting W → CoreFormula σ W → Bool
  | _, _, .atom _ => true
  | _, _, .rel _ _ => true
  | _, D, .tp v => !(D.test v)
  | _, D, .neg p => p.NoTargetTp D
  | _, D, .conj p q | _, D, .disj p q => p.NoTargetTp D && q.NoTargetTp D
  | _, D, .prev _ p | _, D, .once _ p | _, D, .next _ p | _, D, .eventually _ p => p.NoTargetTp D
  | _, D, .since _ p q | _, D, .until _ p q => p.NoTargetTp D && q.NoTargetTp D
  | _, D, .exAdom p => p.NoTargetTp D.lift
  | _, D, .exR p => p.NoTargetTp D.lift

def CoreFormula.NoTargetDB {σ : Vocabulary} {W : Type} (D : Targeting W) (φ : CoreFormula σ W) : Bool :=
  φ.NoTargetRel D && φ.NoTargetTp D

def CoreFormula.NoBoundRealTpAux {σ : Vocabulary} : {W : Type} → (W → Bool) → CoreFormula σ W → Bool
  | _, _, .atom _ => true
  | _, _, .rel _ _ => true
  | _, isReal, .tp v => !(isReal v)
  | _, isReal, .neg p => p.NoBoundRealTpAux isReal
  | _, isReal, .conj p q | _, isReal, .disj p q =>
      p.NoBoundRealTpAux isReal && q.NoBoundRealTpAux isReal
  | _, isReal, .prev _ p | _, isReal, .once _ p | _, isReal, .next _ p | _, isReal, .eventually _ p =>
      p.NoBoundRealTpAux isReal
  | _, isReal, .since _ p q | _, isReal, .until _ p q =>
      p.NoBoundRealTpAux isReal && q.NoBoundRealTpAux isReal
  | _, isReal, .exAdom p => p.NoBoundRealTpAux (fun | none => false | some w => isReal w)
  | _, isReal, .exR p => p.NoBoundRealTpAux (fun | none => true | some w => isReal w)

def CoreFormula.NoBoundRealTp {σ : Vocabulary} {V : Type} (φ : CoreFormula σ V) : Bool :=
  φ.NoBoundRealTpAux (fun _ => false)

theorem CoreFormula.noBoundRealTpAux_eq_noTargetTp_of_noExR {σ : Vocabulary} :
    ∀ {W : Type} (isReal : W → Bool) {φ : CoreFormula σ W},
      φ.NoExR = true → φ.NoBoundRealTpAux isReal = φ.NoTargetTp ⟨isReal⟩ := by
  intro W isReal φ h
  induction φ with
  | atom _ | rel _ _ | tp _ => rfl
  | neg p ih => exact ih isReal h
  | conj p q ihp ihq | disj p q ihp ihq =>
      simp only [NoExR, Bool.and_eq_true] at h
      simp [NoBoundRealTpAux, NoTargetTp, ihp isReal h.1, ihq isReal h.2]
  | prev _ p ih | once _ p ih | next _ p ih | eventually _ p ih => exact ih isReal h
  | since _ p q ihp ihq | «until» _ p q ihp ihq =>
      simp only [NoExR, Bool.and_eq_true] at h
      simp [NoBoundRealTpAux, NoTargetTp, ihp isReal h.1, ihq isReal h.2]
  | exAdom p ih => exact ih (fun | none => false | some w => isReal w) h
  | exR _ => simp [NoExR] at h

theorem noTargetTp_rename {σ : Vocabulary} {V W : Type} (f : V → W)
    (DV : Targeting V) (DW : Targeting W)
    (hf : ∀ v, DV.test v = false → DW.test (f v) = false)
    (φ : CoreFormula σ V) (hφ : φ.NoTargetTp DV = true) :
    (φ.rename f).NoTargetTp DW = true := by
  induction φ generalizing W with
  | atom _ | rel _ _ => rfl
  | tp v =>
      simp only [CoreFormula.rename, CoreFormula.NoTargetTp, Bool.not_eq_true'] at hφ ⊢
      exact hf v hφ
  | neg _ ih =>
      simp only [CoreFormula.rename, CoreFormula.NoTargetTp] at hφ ⊢
      exact ih f DV DW hf hφ
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | since _ _ _ ih1 ih2 | «until» _ _ _ ih1 ih2 =>
      simp only [CoreFormula.rename, CoreFormula.NoTargetTp, Bool.and_eq_true] at hφ ⊢
      exact ⟨ih1 f DV DW hf hφ.1, ih2 f DV DW hf hφ.2⟩
  | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih =>
      simp only [CoreFormula.rename, CoreFormula.NoTargetTp] at hφ ⊢
      exact ih f DV DW hf hφ
  | exAdom _ ih =>
      simp only [CoreFormula.rename, CoreFormula.NoTargetTp] at hφ ⊢
      refine ih (Option.map f) DV.lift DW.lift (fun o ho => ?_) hφ
      cases o with
      | none => rfl
      | some v => exact hf v ho
  | exR _ ih =>
      simp only [CoreFormula.rename, CoreFormula.NoTargetTp] at hφ ⊢
      refine ih (Option.map f) DV.lift DW.lift (fun o ho => ?_) hφ
      cases o with
      | none => rfl
      | some v => exact hf v ho

theorem bindActiveSlots_noTargetTp {σ : Vocabulary} :
    ∀ (k : Nat) {V : Type} (D : Targeting V) (φ : CoreFormula σ (Sum (Fin k) V)),
      φ.NoTargetTp D.inlFalse = true →
      (bindActiveSlots k φ).NoTargetTp D = true
  | 0, V, D, φ, hφ => by
      dsimp only [bindActiveSlots]
      let f0 : Sum (Fin 0) V → V := fun | .inl i => Fin.elim0 i | .inr v => v
      refine noTargetTp_rename f0 D.inlFalse D (fun w hw => ?_) φ hφ
      cases w with
      | inl i => exact Fin.elim0 i
      | inr v => exact hw
  | k + 1, V, D, φ, hφ => by
      dsimp only [bindActiveSlots, CoreFormula.NoTargetTp]
      apply bindActiveSlots_noTargetTp k D.lift
      refine noTargetTp_rename bindStepFun D.inlFalse D.lift.inlFalse (fun w hw => ?_) φ hφ
      cases w with
      | inl i =>
          refine Fin.cases (by rfl) (fun _ => by rfl) i
      | inr v => exact hw

/-- Lemma 13.12 (`fmt.pdf`): iteratively strip targeted variables from a relational atom
by introducing fresh `.exAdom` binders (`y = t ∧ R(..., y, ...)`). -/
def separateRelGo {σ : Vocabulary} (r : σ.Rel) :
    Nat → (U : Type) → Targeting U → (Fin (σ.arity r) → U) → CoreFormula σ U
  | 0, _, _, ys => .rel r ys
  | k + 1, U, D, ys =>
      if h : k < σ.arity r then
        let u0 := ys ⟨k, h⟩
        if D.test u0 then
          .exAdom (.conj (.atom (.eq (.var none) (.var (some u0))))
            (separateRelGo r k (Option U) D.lift
              (fun j => if j.val = k then none else some (ys j))))
        else
          separateRelGo r k U D ys
      else
        separateRelGo r k U D ys

def separateRel {σ : Vocabulary} {W : Type} (D : Targeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) : CoreFormula σ W :=
  separateRelGo r (σ.arity r) W D xs

theorem separateRelGo_noExR {σ : Vocabulary} (r : σ.Rel) :
    ∀ (m : Nat) (U : Type) (D : Targeting U) (ys : Fin (σ.arity r) → U),
      (separateRelGo r m U D ys).NoExR = true := by
  intro m
  induction m with
  | zero => intro U D ys; rfl
  | succ k ih =>
      intro U D ys
      dsimp only [separateRelGo]
      split
      · split
        · simp [CoreFormula.NoExR, ih]
        · exact ih U D ys
      · exact ih U D ys

theorem separateRelGo_noTargetRel {σ : Vocabulary} (r : σ.Rel) :
    ∀ (m : Nat) (U : Type) (D : Targeting U) (ys : Fin (σ.arity r) → U),
      (∀ j : Fin (σ.arity r), m ≤ j.val → D.test (ys j) = false) →
      (separateRelGo r m U D ys).NoTargetRel D = true := by
  intro m
  induction m with
  | zero =>
      intro U D ys hbound
      simp only [separateRelGo, CoreFormula.NoTargetRel, List.all_eq_true, List.mem_finRange,
        Bool.not_eq_true', forall_true_left]
      intro j
      exact hbound j (Nat.zero_le _)
  | succ k ih =>
      intro U D ys hbound
      dsimp only [separateRelGo]
      split
      · next hk =>
        by_cases htest : D.test (ys ⟨k, hk⟩) = true
        · simp only [htest, ↓reduceIte, CoreFormula.NoTargetRel, Bool.and_eq_true, true_and]
          refine ih (Option U) D.lift _ fun j hj => ?_
          by_cases hjk : j.val = k
          · simp [hjk, Targeting.lift]
          · have hge : k + 1 ≤ j.val := Nat.lt_of_le_of_ne hj (Ne.symm hjk)
            simp [hjk, Targeting.lift, hbound j hge]
        · have hf : D.test (ys ⟨k, hk⟩) = false := Bool.eq_false_iff.mpr htest
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          apply ih U D ys
          intro j hj
          by_cases hjk : j.val = k
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
            rw [hjeq, hf]
          · exact hbound j (Nat.lt_of_le_of_ne hj (Ne.symm hjk))
      · next hk =>
        apply ih U D ys
        intro j hj
        exact absurd j.isLt (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_not_lt hk) hj))

theorem separateRelGo_noTargetTp {σ : Vocabulary} (r : σ.Rel) :
    ∀ (m : Nat) (U : Type) (D D' : Targeting U) (ys : Fin (σ.arity r) → U),
      (separateRelGo r m U D ys).NoTargetTp D' = true := by
  intro m
  induction m with
  | zero => intro U D D' ys; rfl
  | succ k ih =>
      intro U D D' ys
      dsimp only [separateRelGo]
      split
      · split
        · simp [CoreFormula.NoTargetTp, ih]
        · exact ih U D D' ys
      · exact ih U D D' ys

theorem separateRelGo_sat {σ : Vocabulary} (r : σ.Rel) (τ : IndexedTrace σ) (i : Fin τ.len) :
    ∀ (m : Nat) (U : Type) (D : Targeting U) (ys : Fin (σ.arity r) → U) (ν : U → ℝ),
      (separateRelGo r m U D ys).sat τ i ν ↔ τ.Holds i r (fun k => ν (ys k)) := by
  intro m
  induction m with
  | zero => intro U D ys ν; rfl
  | succ k ih =>
      intro U D ys ν
      dsimp only [separateRelGo]
      split
      · next hk =>
        by_cases htest : D.test (ys ⟨k, hk⟩) = true
        · simp only [htest, ↓reduceIte, CoreFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, ih]
          constructor
          · rintro ⟨a, _, heq, hholds⟩
            have hfun : (fun j : Fin (σ.arity r) =>
                RV.extend ν a (if j.val = k then none else some (ys j))) =
                (fun j : Fin (σ.arity r) => ν (ys j)) := by
              funext j
              by_cases hjk : j.val = k
              · simp only [hjk, ↓reduceIte, RV.extend]
                have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
                rw [hjeq]
                exact heq
              · simp [hjk, RV.extend]
            rwa [hfun] at hholds
          · intro hholds
            classical
            let a := ν (ys ⟨k, hk⟩)
            have haSnap : a ∈ τ.snapshotData i :=
              rel_witness τ i ν r ys hholds (ys ⟨k, hk⟩) ⟨⟨k, hk⟩, rfl⟩
            have haDom : a ∈ τ.dataDomain :=
              (IndexedTrace.mem_dataDomain τ a).mpr ⟨i, (IndexedTrace.mem_snapshotData τ i a).mp haSnap⟩
            refine ⟨a, haDom, rfl, ?_⟩
            have hfun : (fun j : Fin (σ.arity r) =>
                RV.extend ν a (if j.val = k then none else some (ys j))) =
                (fun j : Fin (σ.arity r) => ν (ys j)) := by
              funext j
              by_cases hjk : j.val = k
              · simp only [hjk, ↓reduceIte, RV.extend]
                have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
                rw [hjeq]
              · simp [hjk, RV.extend]
            rwa [hfun]
        · simp only [htest, Bool.false_eq_true, ↓reduceIte]
          exact ih U D ys ν
      · exact ih U D ys ν

theorem separateRel_noExR {σ : Vocabulary} {W : Type} (D : Targeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) : (separateRel D r xs).NoExR = true :=
  separateRelGo_noExR r (σ.arity r) W D xs

theorem separateRel_noTargetRel {σ : Vocabulary} {W : Type} (D : Targeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) : (separateRel D r xs).NoTargetRel D = true :=
  separateRelGo_noTargetRel r (σ.arity r) W D xs (fun j hj => absurd j.isLt (Nat.not_lt.mpr hj))

theorem separateRel_noTargetTp {σ : Vocabulary} {W : Type} (D D' : Targeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) : (separateRel D r xs).NoTargetTp D' = true :=
  separateRelGo_noTargetTp r (σ.arity r) W D D' xs

theorem separateRel_sat {σ : Vocabulary} {W : Type} (D : Targeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) (τ : IndexedTrace σ) (i : Fin τ.len) (ν : W → ℝ) :
    (separateRel D r xs).sat τ i ν ↔ τ.Holds i r (fun k => ν (xs k)) :=
  separateRelGo_sat r τ i (σ.arity r) W D xs ν

def separateTp {σ : Vocabulary} {W : Type} (D : Targeting W) (v : W) : CoreFormula σ W :=
  if D.test v then
    .exAdom (.conj (.atom (.eq (.var none) (.var (some v)))) (.tp none))
  else
    .tp v

def TimesInDataDomain {σ : Vocabulary} (τ : IndexedTrace σ) : Prop :=
  ∀ i : Fin τ.len, ((τ.baseIdx + i.val : Nat) : ℝ) ∈ τ.dataDomain

theorem separateTp_sat {σ : Vocabulary} {W : Type} (D : Targeting W) (v : W)
    (τ : IndexedTrace σ) (ht : TimesInDataDomain τ) (i : Fin τ.len) (ν : W → ℝ) :
    (separateTp D v).sat τ i ν ↔ (CoreFormula.tp v : CoreFormula σ W).sat τ i ν := by
  by_cases htest : D.test v = true
  · simp only [separateTp, htest, ↓reduceIte, CoreFormula.sat, RV.ArithAtom.eval, RV.Poly.eval,
      RV.extend]
    constructor
    · rintro ⟨a, _, heq, htp⟩
      exact htp.trans heq
    · intro htp
      refine ⟨((τ.baseIdx + i.val : Nat) : ℝ), ht i, htp, rfl⟩
  · simp only [separateTp, htest, Bool.false_eq_true, ↓reduceIte]

def separateDBWith (sepTp : Bool) {σ : Vocabulary} :
    {W : Type} → Targeting W → CoreFormula σ W → CoreFormula σ W
  | _, _, .atom a => .atom a
  | _, D, .rel r xs => separateRel D r xs
  | _, D, .tp v => if sepTp then separateTp D v else .tp v
  | _, D, .neg p => .neg (separateDBWith sepTp D p)
  | _, D, .conj p q => .conj (separateDBWith sepTp D p) (separateDBWith sepTp D q)
  | _, D, .disj p q => .disj (separateDBWith sepTp D p) (separateDBWith sepTp D q)
  | _, D, .prev I p => .prev I (separateDBWith sepTp D p)
  | _, D, .once I p => .once I (separateDBWith sepTp D p)
  | _, D, .since I p q => .since I (separateDBWith sepTp D p) (separateDBWith sepTp D q)
  | _, D, .next I p => .next I (separateDBWith sepTp D p)
  | _, D, .eventually I p => .eventually I (separateDBWith sepTp D p)
  | _, D, .until I p q => .until I (separateDBWith sepTp D p) (separateDBWith sepTp D q)
  | _, D, .exAdom p => .exAdom (separateDBWith sepTp D.lift p)
  | _, D, .exR p => .exR (separateDBWith sepTp D.lift p)

theorem separateDBWith_noExR (sepTp : Bool) {σ : Vocabulary} :
    ∀ {W : Type} (D : Targeting W) (φ : CoreFormula σ W),
      φ.NoExR = true → (separateDBWith sepTp D φ).NoExR = true
  | _, _, .atom _, _ => rfl
  | _, D, .rel r xs, _ => separateRel_noExR D r xs
  | _, D, .tp v, _ => by
      dsimp only [separateDBWith]
      cases sepTp
      · rfl
      · by_cases htest : D.test v = true <;> simp [separateTp, htest, CoreFormula.NoExR]
  | _, D, .neg p, h => separateDBWith_noExR sepTp D p h
  | _, D, .conj p q, h | _, D, .disj p q, h
  | _, D, .since _ p q, h | _, D, .until _ p q, h => by
      simp only [CoreFormula.NoExR, Bool.and_eq_true] at h
      simp [separateDBWith, CoreFormula.NoExR,
        separateDBWith_noExR sepTp D p h.1, separateDBWith_noExR sepTp D q h.2]
  | _, D, .prev _ p, h | _, D, .once _ p, h
  | _, D, .next _ p, h | _, D, .eventually _ p, h =>
      separateDBWith_noExR sepTp D p h
  | _, D, .exAdom p, h => separateDBWith_noExR sepTp D.lift p h
  | _, _, .exR _, h => by simp [CoreFormula.NoExR] at h

theorem separateDBWith_noTargetRel (sepTp : Bool) {σ : Vocabulary} :
    ∀ {W : Type} (D : Targeting W) (φ : CoreFormula σ W),
      (separateDBWith sepTp D φ).NoTargetRel D = true
  | _, _, .atom _ => rfl
  | _, D, .rel r xs => separateRel_noTargetRel D r xs
  | _, D, .tp v => by
      dsimp only [separateDBWith]
      cases sepTp
      · rfl
      · by_cases htest : D.test v = true <;> simp [separateTp, htest, CoreFormula.NoTargetRel]
  | _, D, .neg p => separateDBWith_noTargetRel sepTp D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q => by
      simp [separateDBWith, CoreFormula.NoTargetRel,
        separateDBWith_noTargetRel sepTp D p, separateDBWith_noTargetRel sepTp D q]
  | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p =>
      separateDBWith_noTargetRel sepTp D p
  | _, D, .exAdom p => separateDBWith_noTargetRel sepTp D.lift p
  | _, D, .exR p => separateDBWith_noTargetRel sepTp D.lift p

theorem separateDBWith_noTargetTp_of_true {σ : Vocabulary} :
    ∀ {W : Type} (D : Targeting W) (φ : CoreFormula σ W),
      (separateDBWith true D φ).NoTargetTp D = true
  | _, _, .atom _ => rfl
  | _, D, .rel r xs => separateRel_noTargetTp D D r xs
  | _, D, .tp v => by
      dsimp only [separateDBWith, separateTp]
      by_cases hv : D.test v = true
      · simp [hv, CoreFormula.NoTargetTp, Targeting.lift]
      · have hf : D.test v = false := Bool.eq_false_iff.mpr hv
        simp [hf, CoreFormula.NoTargetTp]
  | _, D, .neg p => separateDBWith_noTargetTp_of_true D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q => by
      simp [separateDBWith, CoreFormula.NoTargetTp,
        separateDBWith_noTargetTp_of_true D p, separateDBWith_noTargetTp_of_true D q]
  | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p =>
      separateDBWith_noTargetTp_of_true D p
  | _, D, .exAdom p => separateDBWith_noTargetTp_of_true D.lift p
  | _, D, .exR p => separateDBWith_noTargetTp_of_true D.lift p

theorem separateDBWith_preserves_noTargetTp {σ : Vocabulary} (sepTp : Bool) :
    ∀ {W : Type} (D D' : Targeting W) (φ : CoreFormula σ W),
      φ.NoTargetTp D' = true → (separateDBWith sepTp D φ).NoTargetTp D' = true
  | _, _, _, .atom _, _ => rfl
  | _, D, D', .rel r xs, _ => separateRel_noTargetTp D D' r xs
  | _, D, D', .tp v, h => by
      dsimp only [separateDBWith]
      cases sepTp
      · exact h
      · by_cases htest : D.test v = true <;> simp [separateTp, htest, CoreFormula.NoTargetTp, Targeting.lift, h]
  | _, D, D', .neg p, h => separateDBWith_preserves_noTargetTp sepTp D D' p h
  | _, D, D', .conj p q, h | _, D, D', .disj p q, h
  | _, D, D', .since _ p q, h | _, D, D', .until _ p q, h => by
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at h
      simp [separateDBWith, CoreFormula.NoTargetTp,
        separateDBWith_preserves_noTargetTp sepTp D D' p h.1,
        separateDBWith_preserves_noTargetTp sepTp D D' q h.2]
  | _, D, D', .prev _ p, h | _, D, D', .once _ p, h
  | _, D, D', .next _ p, h | _, D, D', .eventually _ p, h =>
      separateDBWith_preserves_noTargetTp sepTp D D' p h
  | _, D, D', .exAdom p, h => separateDBWith_preserves_noTargetTp sepTp D.lift D'.lift p h
  | _, D, D', .exR p, h => separateDBWith_preserves_noTargetTp sepTp D.lift D'.lift p h

theorem separateDBWith_false_sound {σ : Vocabulary} (τ : IndexedTrace σ) :
    ∀ {W : Type} (D : Targeting W) (φ : CoreFormula σ W) (i : Fin τ.len) (ν : W → ℝ),
      (separateDBWith false D φ).sat τ i ν ↔ φ.sat τ i ν
  | _, _, .atom _, _, _ => Iff.rfl
  | _, D, .rel r xs, i, ν => separateRel_sat D r xs τ i ν
  | _, _, .tp _, _, _ => Iff.rfl
  | _, D, .neg p, i, ν => not_congr (separateDBWith_false_sound τ D p i ν)
  | _, D, .conj p q, i, ν =>
      and_congr (separateDBWith_false_sound τ D p i ν) (separateDBWith_false_sound τ D q i ν)
  | _, D, .disj p q, i, ν =>
      or_congr (separateDBWith_false_sound τ D p i ν) (separateDBWith_false_sound τ D q i ν)
  | _, D, .prev I p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (separateDBWith_false_sound τ D p _ ν)
  | _, D, .once I p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
        (separateDBWith_false_sound τ D p j ν))
  | _, D, .since I p q, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (separateDBWith_false_sound τ D q j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        separateDBWith_false_sound τ D p k ν
  | _, D, .next I p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (separateDBWith_false_sound τ D p _ ν)
  | _, D, .eventually I p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
        (separateDBWith_false_sound τ D p j ν))
  | _, D, .until I p q, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (separateDBWith_false_sound τ D q j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        separateDBWith_false_sound τ D p k ν
  | _, D, .exAdom p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun a => and_congr Iff.rfl
        (separateDBWith_false_sound τ D.lift p i (RV.extend ν a))
  | _, D, .exR p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun a => separateDBWith_false_sound τ D.lift p i (RV.extend ν a)

theorem separateDBWith_true_sound {σ : Vocabulary} (τ : IndexedTrace σ)
    (ht : TimesInDataDomain τ) :
    ∀ {W : Type} (D : Targeting W) (φ : CoreFormula σ W) (i : Fin τ.len) (ν : W → ℝ),
      (separateDBWith true D φ).sat τ i ν ↔ φ.sat τ i ν
  | _, _, .atom _, _, _ => Iff.rfl
  | _, D, .rel r xs, i, ν => separateRel_sat D r xs τ i ν
  | _, D, .tp v, i, ν => separateTp_sat D v τ ht i ν
  | _, D, .neg p, i, ν => not_congr (separateDBWith_true_sound τ ht D p i ν)
  | _, D, .conj p q, i, ν =>
      and_congr (separateDBWith_true_sound τ ht D p i ν)
        (separateDBWith_true_sound τ ht D q i ν)
  | _, D, .disj p q, i, ν =>
      or_congr (separateDBWith_true_sound τ ht D p i ν)
        (separateDBWith_true_sound τ ht D q i ν)
  | _, D, .prev I p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (separateDBWith_true_sound τ ht D p _ ν)
  | _, D, .once I p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
        (separateDBWith_true_sound τ ht D p j ν))
  | _, D, .since I p q, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (separateDBWith_true_sound τ ht D q j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        separateDBWith_true_sound τ ht D p k ν
  | _, D, .next I p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (separateDBWith_true_sound τ ht D p _ ν)
  | _, D, .eventually I p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
        (separateDBWith_true_sound τ ht D p j ν))
  | _, D, .until I p q, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (separateDBWith_true_sound τ ht D q j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        separateDBWith_true_sound τ ht D p k ν
  | _, D, .exAdom p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun a => and_congr Iff.rfl
        (separateDBWith_true_sound τ ht D.lift p i (RV.extend ν a))
  | _, D, .exR p, i, ν => by
      simp only [separateDBWith, CoreFormula.sat]
      exact exists_congr fun a => separateDBWith_true_sound τ ht D.lift p i (RV.extend ν a)

/-! ## Univariate Real Interpretation, Ordered $j$-th Roots in `PureNRA` (`fmt.pdf` p. 262) -/

def polyDegreeBound {W : Type} (D : W → Bool) : RV.Poly W → Nat
  | .const _ => 0
  | .var w => if D w then 1 else 0
  | .add a b | .sub a b => max (polyDegreeBound D a) (polyDegreeBound D b)
  | .mul a b => polyDegreeBound D a + polyDegreeBound D b

def polyDegreeBoundOpt {V : Type} : RV.Poly (Option V) → Nat :=
  polyDegreeBound (fun | none => true | some _ => false)

noncomputable def asUnivariatePoly {V : Type} (ν : V → ℝ) : RV.Poly (Option V) → Polynomial ℝ
  | .const q => Polynomial.C (q : ℝ)
  | .var none => Polynomial.X
  | .var (some v) => Polynomial.C (ν v)
  | .add a b => asUnivariatePoly ν a + asUnivariatePoly ν b
  | .sub a b => asUnivariatePoly ν a - asUnivariatePoly ν b
  | .mul a b => asUnivariatePoly ν a * asUnivariatePoly ν b

theorem asUnivariatePoly_eval {V : Type} (ν : V → ℝ) (x : ℝ) (p : RV.Poly (Option V)) :
    (asUnivariatePoly ν p).eval x = p.eval (RV.extend ν x) := by
  induction p with
  | const q => simp [asUnivariatePoly, RV.Poly.eval]
  | var w => cases w <;> simp [asUnivariatePoly, RV.Poly.eval, RV.extend]
  | add a b ia ib => simp [asUnivariatePoly, RV.Poly.eval, ia, ib]
  | sub a b ia ib => simp [asUnivariatePoly, RV.Poly.eval, ia, ib]
  | mul a b ia ib => simp [asUnivariatePoly, RV.Poly.eval, ia, ib]

theorem asUnivariatePoly_natDegree_le {V : Type} (ν : V → ℝ) (p : RV.Poly (Option V)) :
    (asUnivariatePoly ν p).natDegree ≤ polyDegreeBoundOpt p := by
  induction p with
  | const _ => simp [asUnivariatePoly, polyDegreeBoundOpt, polyDegreeBound]
  | var w =>
      cases w <;> simp [asUnivariatePoly, polyDegreeBoundOpt, polyDegreeBound]
  | add a b ia ib =>
      exact (Polynomial.natDegree_add_le _ _).trans (max_le_max ia ib)
  | sub a b ia ib =>
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le_max ia ib)
  | mul a b ia ib =>
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ia ib)

def RootChain (P : ℝ → Prop) (upper : ℝ) : Nat → Prop
  | 0 => True
  | n + 1 => ∃ y : ℝ, y < upper ∧ P y ∧ RootChain P y n

def RankedRoot (P : ℝ → Prop) (j : Nat) (x : ℝ) : Prop :=
  P x ∧ RootChain P x j ∧ ¬ RootChain P x (j + 1)

theorem RootChain.congr {P Q : ℝ → Prop} (h : ∀ x, P x ↔ Q x) (upper : ℝ) (n : Nat) :
    RootChain P upper n ↔ RootChain Q upper n := by
  induction n generalizing upper with
  | zero => rfl
  | succ n ih =>
      simp only [RootChain]
      constructor
      · rintro ⟨y, hy, hPy, htail⟩
        exact ⟨y, hy, (h y).mp hPy, (ih y).mp htail⟩
      · rintro ⟨y, hy, hQy, htail⟩
        exact ⟨y, hy, (h y).mpr hQy, (ih y).mpr htail⟩

theorem RootChain.le_card_filter {s : Finset ℝ} {upper : ℝ} {n : Nat}
    (h : RootChain (fun x => x ∈ s) upper n) :
    n ≤ (s.filter fun x => x < upper).card := by
  induction n generalizing upper with
  | zero => simp
  | succ n ih =>
      rcases h with ⟨y, hyu, hys, htail⟩
      have hle := ih htail
      have hsub : (s.filter fun x => x < y) ⊂ (s.filter fun x => x < upper) := by
        have hsubset : (s.filter fun x => x < y) ⊆ (s.filter fun x => x < upper) := by
          intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hyu⟩
        rw [Finset.ssubset_iff_of_subset hsubset]
        exact ⟨y, by simp [hys, hyu], by simp⟩
      exact Nat.succ_le_iff.mpr (lt_of_le_of_lt hle (Finset.card_lt_card hsub))

theorem rootChain_true (upper : ℝ) (n : Nat) :
    RootChain (fun _ : ℝ => True) upper n := by
  induction n generalizing upper with
  | zero => simp [RootChain]
  | succ n ih => exact ⟨upper - 1, by linarith, trivial, ih (upper - 1)⟩

theorem rootChain_orderEmbOfFin (s : Finset ℝ) (n : Nat) (hn : n < s.card) :
    RootChain (fun x => x ∈ s) (s.orderEmbOfFin rfl ⟨n, hn⟩) n := by
  induction n generalizing s with
  | zero => simp [RootChain]
  | succ n ih =>
      have hn' : n < s.card := lt_trans (Nat.lt_succ_self n) hn
      refine ⟨s.orderEmbOfFin rfl ⟨n, hn'⟩, ?_, Finset.orderEmbOfFin_mem s rfl ⟨n, hn'⟩, ih s hn'⟩
      exact (s.orderEmbOfFin rfl).lt_iff_lt.mpr (by simp)

theorem card_filter_lt_orderEmbOfFin (s : Finset ℝ) (j : Fin s.card) :
    (s.filter fun x => x < s.orderEmbOfFin rfl j).card = j.val := by
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have himage : (Finset.Iio j).image (fun i : Fin s.card => (e i : ℝ)) =
      s.filter (fun x => x < (e j : ℝ)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
    constructor
    · rintro ⟨i, hij, rfl⟩
      exact ⟨(e i).property, e.lt_iff_lt.mpr hij⟩
    · rintro ⟨hxs, hxj⟩
      let i : Fin s.card := e.symm ⟨x, hxs⟩
      refine ⟨i, ?_, by simp [i]⟩
      apply e.lt_iff_lt.mp
      change (e i : ℝ) < (e j : ℝ)
      simpa [i] using hxj
  change (s.filter fun x => x < (e j : ℝ)).card = j.val
  rw [← himage, Finset.card_image_of_injective]
  · exact Fin.card_Iio j
  · exact fun _ _ h => e.injective (Subtype.ext h)

theorem RootChain.unique_rankedRoot {P : ℝ → Prop} {j : Nat} {x y : ℝ}
    (hx : RankedRoot P j x) (hy : RankedRoot P j y) : x = y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hchain : RootChain P y (j + 1) := ⟨x, hxy, hx.1, hx.2.1⟩
    exact (hy.2.2 hchain).elim
  · rfl
  · have hchain : RootChain P x (j + 1) := ⟨y, hyx, hy.1, hy.2.1⟩
    exact (hx.2.2 hchain).elim

noncomputable def distinctRealRoots (q : Polynomial ℝ) : Finset ℝ := q.roots.toFinset

noncomputable def orderedRoot (q : Polynomial ℝ) (j : Fin (distinctRealRoots q).card) : ℝ :=
  (distinctRealRoots q).orderEmbOfFin rfl j

theorem card_distinctRealRoots_le_natDegree (q : Polynomial ℝ) :
    (distinctRealRoots q).card ≤ q.natDegree :=
  (Multiset.toFinset_card_le q.roots).trans q.card_roots'

theorem rankedRoot_orderedRoot (q : Polynomial ℝ) (j : Fin (distinctRealRoots q).card) :
    RankedRoot (fun x => q.eval x = 0) j.val (orderedRoot q j) := by
  have hq : q ≠ 0 := by
    intro hq
    subst q
    exact Fin.elim0 (Fin.cast (by simp [distinctRealRoots]) j)
  have hmem_iff (x : ℝ) : x ∈ distinctRealRoots q ↔ q.eval x = 0 := by
    simp [distinctRealRoots, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
  have hlower : RootChain (fun x => q.eval x = 0) (orderedRoot q j) j.val :=
    (RootChain.congr hmem_iff _ _).mp (rootChain_orderEmbOfFin (distinctRealRoots q) j.val j.isLt)
  refine ⟨(hmem_iff _).mp (Finset.orderEmbOfFin_mem _ rfl j), hlower, ?_⟩
  intro htooMany
  have hchain : RootChain (fun x => x ∈ distinctRealRoots q) (orderedRoot q j) (j.val + 1) :=
    (RootChain.congr hmem_iff _ _).mpr htooMany
  have hle := RootChain.le_card_filter hchain
  change j.val + 1 ≤
    ((distinctRealRoots q).filter fun x => x < (distinctRealRoots q).orderEmbOfFin rfl j).card at hle
  rw [card_filter_lt_orderEmbOfFin] at hle
  omega

theorem RankedRoot.index_lt_card {q : Polynomial ℝ} {j : Nat} {x : ℝ}
    (h : RankedRoot (fun y => q.eval y = 0) j x) :
    j < (distinctRealRoots q).card := by
  have hq : q ≠ 0 := by
    intro hq
    subst q
    exact h.2.2 (by simpa using rootChain_true x (j + 1))
  have hmem_iff (y : ℝ) : y ∈ distinctRealRoots q ↔ q.eval y = 0 := by
    simp [distinctRealRoots, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
  have hchain : RootChain (fun y => y ∈ distinctRealRoots q) x j :=
    (RootChain.congr hmem_iff x j).mpr h.2.1
  have hle := RootChain.le_card_filter hchain
  have hproper : (distinctRealRoots q).filter (fun y => y < x) ⊂ distinctRealRoots q := by
    have hsubset : (distinctRealRoots q).filter (fun y => y < x) ⊆ distinctRealRoots q :=
      Finset.filter_subset _ _
    rw [Finset.ssubset_iff_of_subset hsubset]
    exact ⟨x, (hmem_iff x).mpr h.1, by simp⟩
  exact lt_of_le_of_lt hle (Finset.card_lt_card hproper)

theorem exists_rankedRoot_of_mem_roots (q : Polynomial ℝ) (r : ℝ)
    (hq : q ≠ 0) (hr : q.eval r = 0) :
    ∃ j : Nat, j < q.natDegree ∧ RankedRoot (fun x => q.eval x = 0) j r := by
  have hmem : r ∈ distinctRealRoots q := by
    simp [distinctRealRoots, Polynomial.mem_roots hq, Polynomial.IsRoot.def, hr]
  let e : Fin (distinctRealRoots q).card ≃o distinctRealRoots q :=
    (distinctRealRoots q).orderIsoOfFin rfl
  let i : Fin (distinctRealRoots q).card := e.symm ⟨r, hmem⟩
  have hi : orderedRoot q i = r := by
    change (e i : ℝ) = r
    simp [i]
  refine ⟨i.val, lt_of_lt_of_le i.isLt (card_distinctRealRoots_le_natDegree q), ?_⟩
  rw [← hi]
  exact rankedRoot_orderedRoot q i

def shiftDistinguished {V : Type} : Option V → Option (Option V)
  | none => none
  | some v => some (some v)

def liftDistinguished {V : Type} (p : RV.Poly (Option V)) : RV.Poly (Option (Option V)) :=
  p.rename shiftDistinguished

theorem eval_liftDistinguished {V : Type} (p : RV.Poly (Option V))
    (ν : V → ℝ) (outer inner : ℝ) :
    (liftDistinguished p).eval (RV.extend (RV.extend ν outer) inner) =
      p.eval (RV.extend ν inner) := by
  rw [liftDistinguished, RV.Poly.eval_rename]
  congr 1
  funext v
  cases v <;> rfl

def atLeastRootsBelowPure {V : Type} (p : RV.Poly (Option V)) : Nat → PureNRA (Option V)
  | 0 => .atom (.eq (.const 0) (.const 0))
  | n + 1 =>
      .ex
        (.conj
          (.atom (.lt (.var none) (.var (some none))))
          (.conj
            (.atom (.eq (liftDistinguished p) (.const 0)))
            (atLeastRootsBelowPure (liftDistinguished p) n)))

theorem sat_atLeastRootsBelowPure {V : Type} (ν : V → ℝ) (p : RV.Poly (Option V))
    (x : ℝ) (n : Nat) :
    (atLeastRootsBelowPure p n).sat (RV.extend ν x) ↔
      RootChain (fun y => p.eval (RV.extend ν y) = 0) x n := by
  induction n generalizing V ν p x with
  | zero =>
      simp [atLeastRootsBelowPure, PureNRA.sat, RV.ArithAtom.eval, RV.Poly.eval, RootChain]
  | succ n ih =>
      simp only [atLeastRootsBelowPure, PureNRA.sat, RV.ArithAtom.eval, RV.Poly.eval, Rat.cast_zero,
        RV.extend, RootChain, eval_liftDistinguished, ih (RV.extend ν x) (liftDistinguished p)]

def isJthRootPure {V : Type} (p : RV.Poly (Option V)) (j : Nat) : PureNRA (Option V) :=
  .conj
    (.atom (.eq p (.const 0)))
    (.conj
      (atLeastRootsBelowPure p j)
      (.neg (atLeastRootsBelowPure p (j + 1))))

theorem sat_isJthRootPure {V : Type} (ν : V → ℝ) (p : RV.Poly (Option V)) (j : Nat) (x : ℝ) :
    (isJthRootPure p j).sat (RV.extend ν x) ↔
      RankedRoot (fun y => p.eval (RV.extend ν y) = 0) j x := by
  simp [isJthRootPure, PureNRA.sat, RV.ArithAtom.eval, RV.Poly.eval,
    sat_atLeastRootsBelowPure, RankedRoot]

def missingJthRootPure {V : Type} (p : RV.Poly (Option V)) (j : Nat) : PureNRA V :=
  .neg (.ex (isJthRootPure p j))

def isDefaultJthRootPure {V : Type} (p : RV.Poly (Option V)) (j : Nat) : PureNRA (Option V) :=
  .disj
    (isJthRootPure p j)
    (.conj
      (.atom (.eq (.var none) (.const 0)))
      ((missingJthRootPure p j).rename some))

theorem sat_isDefaultJthRootPure {V : Type} (ν : V → ℝ) (p : RV.Poly (Option V)) (j : Nat) (x : ℝ) :
    (isDefaultJthRootPure p j).sat (RV.extend ν x) ↔
      RankedRoot (fun y => p.eval (RV.extend ν y) = 0) j x ∨
        (x = 0 ∧ ¬ ∃ y : ℝ, RankedRoot (fun z => p.eval (RV.extend ν z) = 0) j y) := by
  simp only [isDefaultJthRootPure, PureNRA.sat, sat_isJthRootPure, RV.ArithAtom.eval, RV.Poly.eval,
    Rat.cast_zero, RV.extend, missingJthRootPure, PureNRA.sat_rename]

theorem existsUnique_sat_isDefaultJthRootPure {V : Type} (ν : V → ℝ) (p : RV.Poly (Option V))
    (j : Nat) : ∃! r : ℝ, (isDefaultJthRootPure p j).sat (RV.extend ν r) := by
  by_cases hex : ∃ y : ℝ, RankedRoot (fun z => p.eval (RV.extend ν z) = 0) j y
  · obtain ⟨r, hr⟩ := hex
    refine ⟨r, (sat_isDefaultJthRootPure ν p j r).mpr (Or.inl hr), ?_⟩
    intro y hy
    rcases (sat_isDefaultJthRootPure ν p j y).mp hy with hyr | ⟨_, hno⟩
    · exact RootChain.unique_rankedRoot hyr hr
    · exact (hno ⟨r, hr⟩).elim
  · refine ⟨0, (sat_isDefaultJthRootPure ν p j 0).mpr (Or.inr ⟨rfl, hex⟩), ?_⟩
    intro y hy
    rcases (sat_isDefaultJthRootPure ν p j y).mp hy with hyr | ⟨hy0, _⟩
    · exact (hex ⟨y, hyr⟩).elim
    · exact hy0

theorem exists_rank_of_asUnivariate_root {V : Type} (ν : V → ℝ) (p : RV.Poly (Option V)) (r : ℝ)
    (hq : asUnivariatePoly ν p ≠ 0) (hr : (asUnivariatePoly ν p).eval r = 0) :
    ∃ j : Nat, j < polyDegreeBoundOpt p ∧ (isDefaultJthRootPure p j).sat (RV.extend ν r) := by
  obtain ⟨j, hjdeg, hrank⟩ := exists_rankedRoot_of_mem_roots (asUnivariatePoly ν p) r hq hr
  refine ⟨j, lt_of_lt_of_le hjdeg (asUnivariatePoly_natDegree_le ν p), ?_⟩
  rw [sat_isDefaultJthRootPure]
  left
  simpa only [asUnivariatePoly_eval] using hrank

/-! ## Lemma 13.20 & eqs. (13.8)–(13.9): Finite RQC Sample Point Completeness -/

noncomputable def fmtSamplePoints (S : Finset ℝ) : Finset ℝ :=
  insert 0
    (S ∪ S.image (fun r => r - 1) ∪ S.image (fun r => r + 1) ∪
      (S ×ˢ S).image (fun ab => (ab.1 + ab.2) / 2))

private theorem sign3_eq_of_no_root_between (p : Polynomial ℝ) (_hp : p ≠ 0)
    (S : Finset ℝ) (hS : ∀ r : ℝ, p.eval r = 0 → r ∈ S)
    {x y : ℝ} (hx : x ∉ S) (hy : y ∉ S) (hside : ∀ r ∈ S, r < x ↔ r < y) :
    Sign3.ofReal (p.eval x) = Sign3.ofReal (p.eval y) := by
  have hpx0 : p.eval x ≠ 0 := fun h => hx (hS x h)
  have hpy0 : p.eval y ≠ 0 := fun h => hy (hS y h)
  have hno_root : ∀ z : ℝ, (min x y < z ∧ z < max x y) → p.eval z ≠ 0 := by
    intro z hz hzero
    have hzS := hS z hzero
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy] at hz
      have hnot : ¬ z < x := not_lt.mpr hz.1.le
      exact hnot ((hside z hzS).mpr hz.2)
    · rw [min_eq_right hyx, max_eq_left hyx] at hz
      have hnot : ¬ z < y := not_lt.mpr hz.1.le
      exact hnot ((hside z hzS).mp hz.2)
  rcases lt_or_gt_of_ne hpx0 with hpx | hpx <;> rcases lt_or_gt_of_ne hpy0 with hpy | hpy
  · rw [(Sign3.ofReal_eq_neg_iff _).mpr hpx, (Sign3.ofReal_eq_neg_iff _).mpr hpy]
  · exfalso
    rcases le_total x y with hxy | hyx
    · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval y) := ⟨hpx.le, hpy.le⟩
      obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc hxy p.continuous.continuousOn h0
      have hc1 : x < c := lt_of_le_of_ne hc.1 (fun h => by subst c; exact hpx0 hpc)
      have hc2 : c < y := lt_of_le_of_ne hc.2 (fun h => by subst c; exact hpy0 hpc)
      exact hno_root c (by rw [min_eq_left hxy, max_eq_right hxy]; exact ⟨hc1, hc2⟩) hpc
    · have h0 : (0 : ℝ) ∈ Set.Icc ((-p).eval y) ((-p).eval x) := by
        simp only [Polynomial.eval_neg, Set.mem_Icc]
        exact ⟨neg_nonpos.mpr hpy.le, neg_nonneg.mpr hpx.le⟩
      obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc hyx (-p).continuous.continuousOn h0
      have hpc0 : p.eval c = 0 := by simpa using hpc
      have hc1 : y < c := lt_of_le_of_ne hc.1 (fun h => by subst c; exact hpy0 hpc0)
      have hc2 : c < x := lt_of_le_of_ne hc.2 (fun h => by subst c; exact hpx0 hpc0)
      exact hno_root c (by rw [min_eq_right hyx, max_eq_left hyx]; exact ⟨hc1, hc2⟩) hpc0
  · exfalso
    rcases le_total x y with hxy | hyx
    · have h0 : (0 : ℝ) ∈ Set.Icc ((-p).eval x) ((-p).eval y) := by
        simp only [Polynomial.eval_neg, Set.mem_Icc]
        exact ⟨neg_nonpos.mpr hpx.le, neg_nonneg.mpr hpy.le⟩
      obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc hxy (-p).continuous.continuousOn h0
      have hpc0 : p.eval c = 0 := by simpa using hpc
      have hc1 : x < c := lt_of_le_of_ne hc.1 (fun h => by subst c; exact hpx0 hpc0)
      have hc2 : c < y := lt_of_le_of_ne hc.2 (fun h => by subst c; exact hpy0 hpc0)
      exact hno_root c (by rw [min_eq_left hxy, max_eq_right hxy]; exact ⟨hc1, hc2⟩) hpc0
    · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval y) (p.eval x) := ⟨hpy.le, hpx.le⟩
      obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc hyx p.continuous.continuousOn h0
      have hc1 : y < c := lt_of_le_of_ne hc.1 (fun h => by subst c; exact hpy0 hpc)
      have hc2 : c < x := lt_of_le_of_ne hc.2 (fun h => by subst c; exact hpx0 hpc)
      exact hno_root c (by rw [min_eq_right hyx, max_eq_left hyx]; exact ⟨hc1, hc2⟩) hpc
  · rw [(Sign3.ofReal_eq_pos_iff _).mpr hpx, (Sign3.ofReal_eq_pos_iff _).mpr hpy]

theorem fmt_rqc_sample_complete (P : Finset (Polynomial ℝ)) (S : Finset ℝ)
    (hS : ∀ p ∈ P, ∀ r : ℝ, p ≠ 0 → p.eval r = 0 → r ∈ S) (x : ℝ) :
    ∃ y ∈ fmtSamplePoints S, ∀ p ∈ P, Sign3.ofReal (p.eval x) = Sign3.ofReal (p.eval y) := by
  by_cases hxS : x ∈ S
  · refine ⟨x, Finset.mem_insert_of_mem ?_, fun _ _ => rfl⟩
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hxS))
  · let below := S.filter (fun r => r < x)
    let above := S.filter (fun r => x < r)
    by_cases hbelow : below.Nonempty
    · let M := below.max' hbelow
      have hM_mem : M ∈ below := Finset.max'_mem below hbelow
      have hMS : M ∈ S := (Finset.mem_filter.mp hM_mem).1
      have hMx : M < x := (Finset.mem_filter.mp hM_mem).2
      by_cases habove : above.Nonempty
      · let m := above.min' habove
        have hm_mem : m ∈ above := Finset.min'_mem above habove
        have hmS : m ∈ S := (Finset.mem_filter.mp hm_mem).1
        have hxm : x < m := (Finset.mem_filter.mp hm_mem).2
        let y := (M + m) / 2
        have hy_mem : y ∈ fmtSamplePoints S := by
          apply Finset.mem_insert_of_mem
          simp only [Finset.mem_union]
          refine Or.inr (Finset.mem_image.mpr ⟨(M, m), Finset.mem_product.mpr ⟨hMS, hmS⟩, rfl⟩)
        have hMy : M < y := by dsimp [y]; linarith
        have hym : y < m := by dsimp [y]; linarith
        have hside : ∀ r ∈ S, r < x ↔ r < y := by
          intro r hrS
          rcases lt_trichotomy r x with hrx | rfl | hxr
          · have hrM : r ≤ M := Finset.le_max' below r (Finset.mem_filter.mpr ⟨hrS, hrx⟩)
            exact ⟨fun _ => lt_of_le_of_lt hrM hMy, fun _ => hrx⟩
          · exact (hxS hrS).elim
          · have hmr : m ≤ r := Finset.min'_le above r (Finset.mem_filter.mpr ⟨hrS, hxr⟩)
            exact ⟨fun h => absurd h (not_lt.mpr hxr.le),
              fun h => absurd (lt_of_lt_of_le hym hmr) (not_lt.mpr h.le)⟩
        have hyS : y ∉ S := by
          intro hyS'
          rcases lt_trichotomy y x with hyx | hyxeq | hxy
          · exact not_le_of_gt hMy (Finset.le_max' below y (Finset.mem_filter.mpr ⟨hyS', hyx⟩))
          · rw [← hyxeq] at hxS; exact hxS hyS'
          · exact not_le_of_gt hym (Finset.min'_le above y (Finset.mem_filter.mpr ⟨hyS', hxy⟩))
        refine ⟨y, hy_mem, fun p hp => ?_⟩
        by_cases hp0 : p = 0
        · simp [hp0]
        · exact sign3_eq_of_no_root_between p hp0 S (fun r => hS p hp r hp0) hxS hyS hside
      · let y := M + 1
        have hy_mem : y ∈ fmtSamplePoints S := by
          apply Finset.mem_insert_of_mem
          simp only [Finset.mem_union]
          exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨M, hMS, rfl⟩))
        have hMy : M < y := by dsimp [y]; linarith
        have hno_gt : ∀ r ∈ S, r < x := by
          intro r hrS
          rcases lt_trichotomy r x with hrx | rfl | hxr
          · exact hrx
          · exact (hxS hrS).elim
          · exact (habove ⟨r, Finset.mem_filter.mpr ⟨hrS, hxr⟩⟩).elim
        have hside : ∀ r ∈ S, r < x ↔ r < y := by
          intro r hrS
          have hrx := hno_gt r hrS
          have hrM : r ≤ M := Finset.le_max' below r (Finset.mem_filter.mpr ⟨hrS, hrx⟩)
          exact ⟨fun _ => lt_of_le_of_lt hrM hMy, fun _ => hrx⟩
        have hyS : y ∉ S := fun hyS' => lt_irrefl y ((hside y hyS').mp (hno_gt y hyS'))
        refine ⟨y, hy_mem, fun p hp => ?_⟩
        by_cases hp0 : p = 0
        · simp [hp0]
        · exact sign3_eq_of_no_root_between p hp0 S (fun r => hS p hp r hp0) hxS hyS hside
    · by_cases habove : above.Nonempty
      · let m := above.min' habove
        have hm_mem : m ∈ above := Finset.min'_mem above habove
        have hmS : m ∈ S := (Finset.mem_filter.mp hm_mem).1
        have hxm : x < m := (Finset.mem_filter.mp hm_mem).2
        let y := m - 1
        have hy_mem : y ∈ fmtSamplePoints S := by
          apply Finset.mem_insert_of_mem
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨m, hmS, rfl⟩)))
        have hym : y < m := by dsimp [y]; linarith
        have hno_lt : ∀ r ∈ S, x < r := by
          intro r hrS
          rcases lt_trichotomy r x with hrx | rfl | hxr
          · exact (hbelow ⟨r, Finset.mem_filter.mpr ⟨hrS, hrx⟩⟩).elim
          · exact (hxS hrS).elim
          · exact hxr
        have hside : ∀ r ∈ S, r < x ↔ r < y := by
          intro r hrS
          have hxr := hno_lt r hrS
          have hmr : m ≤ r := Finset.min'_le above r (Finset.mem_filter.mpr ⟨hrS, hxr⟩)
          exact ⟨fun h => absurd h (not_lt.mpr hxr.le),
            fun h => absurd (lt_of_lt_of_le hym hmr) (not_lt.mpr h.le)⟩
        have hyS : y ∉ S := by
          intro hyS'
          have hlt := lt_of_lt_of_le hym (Finset.min'_le above y (Finset.mem_filter.mpr ⟨hyS', hno_lt y hyS'⟩))
          exact lt_irrefl y hlt
        refine ⟨y, hy_mem, fun p hp => ?_⟩
        by_cases hp0 : p = 0
        · simp [hp0]
        · exact sign3_eq_of_no_root_between p hp0 S (fun r => hS p hp r hp0) hxS hyS hside
      · have hSempty : S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hrS
          rcases lt_trichotomy r x with hrx | rfl | hxr
          · exact hbelow ⟨r, Finset.mem_filter.mpr ⟨hrS, hrx⟩⟩
          · exact hxS hrS
          · exact habove ⟨r, Finset.mem_filter.mpr ⟨hrS, hxr⟩⟩
        refine ⟨0, Finset.mem_insert_self 0 _, fun p hp => ?_⟩
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hyS : (0 : ℝ) ∉ S := by simp [hSempty]
          exact sign3_eq_of_no_root_between p hp0 S (fun r => hS p hp r hp0) hxS hyS (by simp [hSempty])

/-! ## Erasures, Observation Templates & Contextual Zero / One-Graph / Two-Graph Compiler (`fmt.pdf` Thm 13.19) -/

structure Erasure (W U : Type) where
  target : Targeting W
  project : (w : W) → target.test w = false → U

def Erasure.lift {W U : Type} (E : Erasure W U) : Erasure (Option W) (Option U) where
  target := E.target.lift
  project
  | none, _ => none
  | some w, h => some (E.project w h)

def Erasure.sourceVal {W U : Type} (E : Erasure W U) (μ : U → ℝ) (x : ℝ) (w : W) : ℝ :=
  if h : E.target.test w = true then x else μ (E.project w (Bool.eq_false_of_not_eq_true h))

theorem Erasure.lift_sourceVal {W U : Type} (E : Erasure W U) (μ : U → ℝ) (a x : ℝ) :
    E.lift.sourceVal (RV.extend μ a) x = RV.extend (E.sourceVal μ x) a := by
  funext w
  cases w with
  | none =>
      simp [Erasure.sourceVal, Erasure.lift, Targeting.lift, RV.extend]
  | some v =>
      dsimp only [Erasure.sourceVal, Erasure.lift, Targeting.lift]
      by_cases hv : E.target.test v = true
      · simp [hv, RV.extend, Erasure.sourceVal]
      · simp [hv, RV.extend, Erasure.sourceVal]

def zeroErasure (V : Type) : Erasure (Option V) V where
  target := isDistinguished V
  project
  | none, h => absurd h (by simp [isDistinguished])
  | some v, _ => v

@[simp] theorem zeroErasure_sourceVal {V : Type} (ν : V → ℝ) (x : ℝ) :
    (zeroErasure V).sourceVal ν x = RV.extend ν x := by
  funext w
  cases w <;> simp [zeroErasure, Erasure.sourceVal, isDistinguished, RV.extend]

def initialSlotErasure (S V : Type) : Erasure (Option V) (Sum S V) where
  target := isDistinguished V
  project
  | none, h => absurd h (by simp [isDistinguished])
  | some v, _ => .inr v

@[simp] theorem initialSlotErasure_sourceVal {S V : Type} (a : S → ℝ) (ν : V → ℝ) (x : ℝ) :
    (initialSlotErasure S V).sourceVal (Sum.elim a ν) x = RV.extend ν x := by
  funext w
  cases w <;> simp [initialSlotErasure, Erasure.sourceVal, isDistinguished, RV.extend]

def erasureVarPoly {W U : Type} (E : Erasure W U) (xPoly : RV.Poly (Option U)) (w : W) :
    RV.Poly (Option U) :=
  if h : E.target.test w = true then xPoly
  else .var (some (E.project w (Bool.eq_false_of_not_eq_true h)))

theorem eval_erasureVarPoly {W U : Type} (E : Erasure W U) (xPoly : RV.Poly (Option U))
    (μ : U → ℝ) (r : ℝ) :
    (fun w => (erasureVarPoly E xPoly w).eval (RV.extend μ r)) =
      E.sourceVal μ (xPoly.eval (RV.extend μ r)) := by
  funext w
  dsimp only [erasureVarPoly, Erasure.sourceVal]
  split <;> simp [RV.Poly.eval, RV.extend]

def erasureVarPolyTwo {W U : Type} (E : Erasure W U) (xPoly : RV.Poly (Option (Option U)))
    (w : W) : RV.Poly (Option (Option U)) :=
  if h : E.target.test w = true then xPoly
  else .var (some (some (E.project w (Bool.eq_false_of_not_eq_true h))))

theorem eval_erasureVarPolyTwo {W U : Type} (E : Erasure W U)
    (xPoly : RV.Poly (Option (Option U))) (μ : U → ℝ) (r₁ r₂ : ℝ) :
    (fun w => (erasureVarPolyTwo E xPoly w).eval (RV.extend (RV.extend μ r₁) r₂)) =
      E.sourceVal μ (xPoly.eval (RV.extend (RV.extend μ r₁) r₂)) := by
  funext w
  dsimp only [erasureVarPolyTwo, Erasure.sourceVal]
  split <;> simp [RV.Poly.eval, RV.extend]

def erasureDiffPoly {W U : Type} (E : Erasure W U) (p : RV.Poly W) : RV.Poly (Option U) :=
  substPoly (erasureVarPoly E (.var none)) p

theorem eval_erasureDiffPoly {W U : Type} (E : Erasure W U) (p : RV.Poly W)
    (μ : U → ℝ) (x : ℝ) :
    (erasureDiffPoly E p).eval (RV.extend μ x) = p.eval (E.sourceVal μ x) := by
  dsimp only [erasureDiffPoly]
  rw [eval_substPoly]
  congr 1
  simpa [RV.Poly.eval, RV.extend] using eval_erasureVarPoly E (.var none) μ x

inductive ObservationTemplate : Type → Type 1 where
  | atom {V : Type} : RV.Poly V → ObservationTemplate V
  | bind {V : Type} : ObservationTemplate (Option V) → ObservationTemplate V

namespace ObservationTemplate

def slots : {V : Type} → ObservationTemplate V → Nat
  | _, .atom _ => 0
  | _, .bind t => t.slots + 1

def flattenBody {V : Type} : (t : ObservationTemplate (Option V)) →
    RV.Poly (Option (Sum (Fin t.slots) V))
  | .atom p => p.rename (fun | none => none | some v => some (.inr v))
  | .bind t =>
      (flattenBody t).rename (fun
        | none => none
        | some (.inl i) => some (.inl i.succ)
        | some (.inr none) => some (.inl ⟨0, Nat.succ_pos _⟩)
        | some (.inr (some v)) => some (.inr v))

def degreeBound {V : Type} (t : ObservationTemplate (Option V)) : Nat :=
  polyDegreeBoundOpt t.flattenBody

noncomputable def realizePoly {V : Type} (t : ObservationTemplate (Option V))
    (ν : V → ℝ) (a : Fin t.slots → ℝ) : Polynomial ℝ :=
  asUnivariatePoly (Sum.elim a ν) t.flattenBody

theorem eval_realizePoly_atom {V : Type} (p : RV.Poly (Option V))
    (ν : V → ℝ) (a : Fin 0 → ℝ) (x : ℝ) :
    ((ObservationTemplate.atom p).realizePoly ν a).eval x = p.eval (RV.extend ν x) := by
  simp only [realizePoly, flattenBody, asUnivariatePoly_eval, RV.Poly.eval_rename]
  congr 1
  funext w
  cases w <;> rfl

theorem eval_realizePoly_bind {V : Type} (t' : ObservationTemplate (Option (Option V)))
    (ν : V → ℝ) (a : Fin (ObservationTemplate.bind t').slots → ℝ) (x : ℝ) :
    ((ObservationTemplate.bind t').realizePoly ν a).eval x =
      (t'.realizePoly (RV.extend ν (a ⟨0, Nat.succ_pos _⟩))
        (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).eval x := by
  simp only [realizePoly, flattenBody, asUnivariatePoly_eval, RV.Poly.eval_rename]
  congr 1
  funext w
  cases w with
  | none => rfl
  | some s =>
      cases s with
      | inl _ => rfl
      | inr o => cases o <;> rfl

theorem eval_realizePoly_cons {V : Type} (t' : ObservationTemplate (Option (Option V)))
    (ν : V → ℝ) (a : ℝ) (as : Fin t'.slots → ℝ) (x : ℝ) :
    ((ObservationTemplate.bind t').realizePoly ν (Fin.cons a as)).eval x =
      (t'.realizePoly (RV.extend ν a) as).eval x := by
  simp only [realizePoly, flattenBody, asUnivariatePoly_eval, RV.Poly.eval_rename]
  congr 1
  funext w
  cases w with
  | none => rfl
  | some s =>
      cases s with
      | inl _ => rfl
      | inr o => cases o <;> rfl

theorem eval_realizePoly {V : Type} :
    ∀ (t : ObservationTemplate (Option V)) (ν : V → ℝ) (a : Fin t.slots → ℝ) (x : ℝ),
      (t.realizePoly ν a).eval x = match t with
        | .atom p => p.eval (RV.extend ν x)
        | .bind t' => (t'.realizePoly (RV.extend ν (a ⟨0, Nat.succ_pos _⟩))
            (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).eval x
  | .atom p, ν, a, x => eval_realizePoly_atom p ν a x
  | .bind t', ν, a, x => eval_realizePoly_bind t' ν a x

theorem natDegree_realizePoly_le {V : Type} (t : ObservationTemplate (Option V))
    (ν : V → ℝ) (a : Fin t.slots → ℝ) :
    (t.realizePoly ν a).natDegree ≤ t.degreeBound :=
  asUnivariatePoly_natDegree_le (Sum.elim a ν) t.flattenBody

def rootFormula {V : Type} (t : ObservationTemplate (Option V)) (j : Nat) :
    PureNRA (Option (Sum (Fin t.slots) V)) :=
  isDefaultJthRootPure t.flattenBody j

end ObservationTemplate

def templatesFor {σ : Vocabulary} :
    {W U : Type} → Erasure W U → CoreFormula σ W → List (ObservationTemplate (Option U))
  | _, _, E, .atom a => [.atom (erasureDiffPoly E (arithAtomToDiffOp a).1)]
  | _, _, _, .rel _ _ | _, _, _, .tp _ | _, _, _, .exR _ => []
  | _, _, E, .neg p | _, _, E, .prev _ p | _, _, E, .once _ p
  | _, _, E, .next _ p | _, _, E, .eventually _ p => templatesFor E p
  | _, _, E, .conj p q | _, _, E, .disj p q
  | _, _, E, .since _ p q | _, _, E, .until _ p q => templatesFor E p ++ templatesFor E q
  | _, _, E, .exAdom p => (templatesFor E.lift p).map ObservationTemplate.bind

theorem sat_iff_of_sameSigns_erasure {σ : Vocabulary} (τ : IndexedTrace σ) :
    ∀ {W U : Type} (E : Erasure W U) (φ : CoreFormula σ W),
      φ.NoExR = true → φ.NoTargetRel E.target = true →
      φ.NoTargetTp E.target = true →
      ∀ (μ : U → ℝ) (x y : ℝ),
        (∀ t ∈ templatesFor E φ, ∀ a : Fin t.slots → ℝ,
          (∀ s : Fin t.slots, a s ∈ τ.dataDomain) →
          Sign3.ofReal ((t.realizePoly μ a).eval x) = Sign3.ofReal ((t.realizePoly μ a).eval y)) →
        ∀ (i : Fin τ.len),
          φ.sat τ i (E.sourceVal μ x) ↔ φ.sat τ i (E.sourceVal μ y) := by
  intro W U E φ hno
  induction φ generalizing U with
  | atom a =>
      intro _ _ μ x y hsigns _
      have ha_mem : ObservationTemplate.atom (erasureDiffPoly E (arithAtomToDiffOp a).1) ∈
          templatesFor (σ := σ) E (.atom a) := by
        simp [templatesFor]
      have hs := hsigns _ ha_mem Fin.elim0 (fun s => Fin.elim0 s)
      have heval : ∀ z : ℝ, (arithAtomToDiffOp a).1.eval (E.sourceVal μ z) =
          ((ObservationTemplate.atom (erasureDiffPoly E (arithAtomToDiffOp a).1)).realizePoly
            μ Fin.elim0).eval z := by
        intro z
        rw [ObservationTemplate.eval_realizePoly_atom]
        exact (eval_erasureDiffPoly E (arithAtomToDiffOp a).1 μ z).symm
      change a.eval (E.sourceVal μ x) ↔ a.eval (E.sourceVal μ y)
      rw [← arithAtomToDiffOp_eval _ a, ← holdsSign_iff, heval x, hs, ← heval y,
        holdsSign_iff, arithAtomToDiffOp_eval]
  | rel r xs =>
      intro hrel _ μ x y _ i
      simp only [CoreFormula.NoTargetRel, List.all_eq_true, List.mem_finRange,
        Bool.not_eq_true', forall_true_left] at hrel
      have hfun : (fun k => E.sourceVal μ x (xs k)) = (fun k => E.sourceVal μ y (xs k)) := by
        funext k
        have hfalse := hrel k
        simp [Erasure.sourceVal, hfalse]
      simp [CoreFormula.sat, hfun]
  | tp v =>
      intro _ htp μ x y _ i
      simp only [CoreFormula.NoTargetTp, Bool.not_eq_true'] at htp
      simp [CoreFormula.sat, Erasure.sourceVal, htp]
  | neg p ih =>
      intro hrel htp μ x y hsigns i
      exact not_congr (ih E hno hrel htp μ x y hsigns i)
  | conj p q ihp ihq =>
      intro hrel htp μ x y hsigns i
      simp only [CoreFormula.NoExR, Bool.and_eq_true] at hno
      simp only [CoreFormula.NoTargetRel, Bool.and_eq_true] at hrel
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      exact and_congr
        (ihp E hno.1 hrel.1 htp.1 μ x y
          (fun t ht => hsigns t (List.mem_append_left _ ht)) i)
        (ihq E hno.2 hrel.2 htp.2 μ x y
          (fun t ht => hsigns t (List.mem_append_right _ ht)) i)
  | disj p q ihp ihq =>
      intro hrel htp μ x y hsigns i
      simp only [CoreFormula.NoExR, Bool.and_eq_true] at hno
      simp only [CoreFormula.NoTargetRel, Bool.and_eq_true] at hrel
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      exact or_congr
        (ihp E hno.1 hrel.1 htp.1 μ x y
          (fun t ht => hsigns t (List.mem_append_left _ ht)) i)
        (ihq E hno.2 hrel.2 htp.2 μ x y
          (fun t ht => hsigns t (List.mem_append_right _ ht)) i)
  | prev I p ih =>
      intro hrel htp μ x y hsigns i
      simp only [CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (ih E hno hrel htp μ x y hsigns _)
  | once I p ih =>
      intro hrel htp μ x y hsigns i
      simp only [CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
        (ih E hno hrel htp μ x y hsigns j))
  | since I p q ihp ihq =>
      intro hrel htp μ x y hsigns i
      simp only [CoreFormula.NoExR, Bool.and_eq_true] at hno
      simp only [CoreFormula.NoTargetRel, Bool.and_eq_true] at hrel
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      simp only [CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (ihq E hno.2 hrel.2 htp.2 μ x y
          (fun t ht => hsigns t (List.mem_append_right _ ht)) j) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        ihp E hno.1 hrel.1 htp.1 μ x y
          (fun t ht => hsigns t (List.mem_append_left _ ht)) k
  | next I p ih =>
      intro hrel htp μ x y hsigns i
      simp only [CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (ih E hno hrel htp μ x y hsigns _)
  | eventually I p ih =>
      intro hrel htp μ x y hsigns i
      simp only [CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
        (ih E hno hrel htp μ x y hsigns j))
  | «until» I p q ihp ihq =>
      intro hrel htp μ x y hsigns i
      simp only [CoreFormula.NoExR, Bool.and_eq_true] at hno
      simp only [CoreFormula.NoTargetRel, Bool.and_eq_true] at hrel
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      simp only [CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (ihq E hno.2 hrel.2 htp.2 μ x y
          (fun t ht => hsigns t (List.mem_append_right _ ht)) j) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        ihp E hno.1 hrel.1 htp.1 μ x y
          (fun t ht => hsigns t (List.mem_append_left _ ht)) k
  | exAdom p ih =>
      intro hrel htp μ x y hsigns i
      simp only [CoreFormula.sat]
      refine exists_congr fun a => ?_
      constructor
      · rintro ⟨ha, hs⟩
        refine ⟨ha, ?_⟩
        rw [← E.lift_sourceVal μ a x] at hs
        rw [← E.lift_sourceVal μ a y]
        exact (ih E.lift hno hrel htp (RV.extend μ a) x y (fun t ht as has => by
          have hbind := hsigns (.bind t) (by simp [templatesFor, ht]) (Fin.cons a as)
            (fun s => Fin.cases ha has s)
          simpa only [ObservationTemplate.eval_realizePoly_cons] using hbind) i).mp hs
      · rintro ⟨ha, hs⟩
        refine ⟨ha, ?_⟩
        rw [← E.lift_sourceVal μ a y] at hs
        rw [← E.lift_sourceVal μ a x]
        exact (ih E.lift hno hrel htp (RV.extend μ a) x y (fun t ht as has => by
          have hbind := hsigns (.bind t) (by simp [templatesFor, ht]) (Fin.cons a as)
            (fun s => Fin.cases ha has s)
          simpa only [ObservationTemplate.eval_realizePoly_cons] using hbind) i).mpr hs
  | exR _ => simp [CoreFormula.NoExR] at hno

structure ContextualKit (σ : Vocabulary) : Type 2 where
  Context : Type → Type → Type 1
  erase : {W U : Type} → Context W U → Erasure W U
  atom : {W U : Type} → Context W U → RV.ArithAtom W → CoreFormula σ U
  lift : {W U : Type} → Context W U → Context (Option W) (Option U)
  erase_lift : ∀ {W U : Type} (C : Context W U), erase (lift C) = (erase C).lift
  atom_noExR : ∀ {W U : Type} (C : Context W U) (a : RV.ArithAtom W), (atom C a).NoExR = true
  atom_noTargetTp : ∀ {W U : Type} (C : Context W U) (D : Targeting U) (a : RV.ArithAtom W),
    (atom C a).NoTargetTp D = true

namespace ContextualKit

def projectVar {W U : Type} (E : Erasure W U) (w : W) (h : E.target.test w = false) : U :=
  E.project w h

def compile? {σ : Vocabulary} (K : ContextualKit σ) :
    {W U : Type} → K.Context W U → CoreFormula σ W → Option (CoreFormula σ U)
  | _, _, C, .atom a => some (K.atom C a)
  | _, _, C, .rel r xs =>
      if hxs : ∀ k, (K.erase C).target.test (xs k) = false then
        some (.rel r (fun k => (K.erase C).project (xs k) (hxs k)))
      else none
  | _, _, C, .tp v =>
      if hv : (K.erase C).target.test v = false then
        some (.tp ((K.erase C).project v hv))
      else none
  | _, _, C, .neg p => (compile? K C p).map .neg
  | _, _, C, .conj p q => do
      let p' ← compile? K C p
      let q' ← compile? K C q
      pure (.conj p' q')
  | _, _, C, .disj p q => do
      let p' ← compile? K C p
      let q' ← compile? K C q
      pure (.disj p' q')
  | _, _, C, .prev I p => (compile? K C p).map (.prev I)
  | _, _, C, .once I p => (compile? K C p).map (.once I)
  | _, _, C, .since I p q => do
      let p' ← compile? K C p
      let q' ← compile? K C q
      pure (.since I p' q')
  | _, _, C, .next I p => (compile? K C p).map (.next I)
  | _, _, C, .eventually I p => (compile? K C p).map (.eventually I)
  | _, _, C, .until I p q => do
      let p' ← compile? K C p
      let q' ← compile? K C q
      pure (.until I p' q')
  | _, _, C, .exAdom p => (compile? K (K.lift C) p).map .exAdom
  | _, _, _, .exR _ => none

def compile {σ : Vocabulary} (K : ContextualKit σ) {W U : Type} (C : K.Context W U)
    (φ : CoreFormula σ W) : CoreFormula σ U :=
  (K.compile? C φ).getD coreFalsum

theorem compile?_noExR {σ : Vocabulary} (K : ContextualKit σ) :
    ∀ {W : Type} (φ : CoreFormula σ W) {U : Type} (C : K.Context W U) {χ : CoreFormula σ U},
      K.compile? C φ = some χ → χ.NoExR = true := by
  intro W φ
  induction φ with
  | atom a =>
      intro U C χ h
      simp only [compile?, Option.some.injEq] at h
      subst h
      exact K.atom_noExR C a
  | rel r xs =>
      intro U C χ h
      simp only [compile?] at h
      split at h <;> simp at h
      subst h; rfl
  | tp v =>
      intro U C χ h
      simp only [compile?] at h
      split at h <;> simp at h
      subst h; rfl
  | neg p ih =>
      intro U C χ h
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      dsimp only [CoreFormula.NoExR]
      exact ih C hp'
  | conj p q ihp ihq | disj p q ihp ihq =>
      intro U C χ h
      simp only [compile?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p', hp', q', hq', rfl⟩ := h
      simp [CoreFormula.NoExR, ihp C hp', ihq C hq']
  | prev I p ih | once I p ih | next I p ih | eventually I p ih =>
      intro U C χ h
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      dsimp only [CoreFormula.NoExR]
      exact ih C hp'
  | since I p q ihp ihq | «until» I p q ihp ihq =>
      intro U C χ h
      simp only [compile?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p', hp', q', hq', rfl⟩ := h
      simp [CoreFormula.NoExR, ihp C hp', ihq C hq']
  | exAdom p ih =>
      intro U C χ h
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      exact ih (K.lift C) hp'
  | exR _ =>
      intro U C χ h
      simp [compile?] at h

theorem compile_noExR {σ : Vocabulary} (K : ContextualKit σ) {W U : Type}
    (C : K.Context W U) (φ : CoreFormula σ W) : (K.compile C φ).NoExR = true := by
  dsimp only [compile]
  cases h : K.compile? C φ with
  | none => rfl
  | some χ => exact compile?_noExR K φ C h

theorem targetProjPreserves_lift {W U : Type} {E : Erasure (Option W) (Option U)}
    (E0 : Erasure W U) (heq : E = E0.lift)
    (DW : Targeting W) (DU : Targeting U)
    (h : ∀ w (hw : E0.target.test w = false), DW.test w = false → DU.test (E0.project w hw) = false) :
    ∀ w (hw : E.target.test w = false), DW.lift.test w = false → DU.lift.test (E.project w hw) = false := by
  subst heq
  intro w hw hdw
  cases w with
  | none => rfl
  | some v => exact h v hw hdw

theorem noTargetTp_mono {σ : Vocabulary} :
    ∀ {W : Type} (D₁ D₂ : Targeting W), (∀ w, D₂.test w = true → D₁.test w = true) →
      ∀ (φ : CoreFormula σ W), φ.NoTargetTp D₁ = true → φ.NoTargetTp D₂ = true
  | _, _, _, _, .atom _, _ => rfl
  | _, _, _, _, .rel _ _, _ => rfl
  | _, D₁, D₂, himp, .tp v, h => by
      simp only [CoreFormula.NoTargetTp, Bool.not_eq_true'] at h ⊢
      cases h2 : D₂.test v with
      | false => rfl
      | true => rw [himp v h2] at h; exact h
  | _, D₁, D₂, himp, .neg p, h => noTargetTp_mono D₁ D₂ himp p h
  | _, D₁, D₂, himp, .conj p q, h | _, D₁, D₂, himp, .disj p q, h
  | _, D₁, D₂, himp, .since _ p q, h | _, D₁, D₂, himp, .until _ p q, h => by
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at h
      simp [CoreFormula.NoTargetTp, noTargetTp_mono D₁ D₂ himp p h.1, noTargetTp_mono D₁ D₂ himp q h.2]
  | _, D₁, D₂, himp, .prev _ p, h | _, D₁, D₂, himp, .once _ p, h
  | _, D₁, D₂, himp, .next _ p, h | _, D₁, D₂, himp, .eventually _ p, h =>
      noTargetTp_mono D₁ D₂ himp p h
  | _, D₁, D₂, himp, .exAdom p, h | _, D₁, D₂, himp, .exR p, h => by
      refine noTargetTp_mono D₁.lift D₂.lift (fun w hw => ?_) p h
      cases w with
      | none => simp [Targeting.lift] at hw
      | some v => exact himp v hw

theorem compile?_noTargetTp {σ : Vocabulary} (K : ContextualKit σ) :
    ∀ {W : Type} (φ : CoreFormula σ W) {U : Type} (C : K.Context W U)
      (DW : Targeting W) (DU : Targeting U)
      (_hproj : ∀ w (h : (K.erase C).target.test w = false),
        DW.test w = false → DU.test ((K.erase C).project w h) = false)
      (_htp : φ.NoTargetTp DW = true) {χ : CoreFormula σ U},
      K.compile? C φ = some χ → χ.NoTargetTp DU = true := by
  intro W φ
  induction φ with
  | atom a =>
      intro U C DW DU _ _ χ h
      simp only [compile?, Option.some.injEq] at h
      subst h
      exact K.atom_noTargetTp C DU a
  | rel r xs =>
      intro U C DW DU _ _ χ h
      simp only [compile?] at h
      split at h <;> simp at h
      subst h; rfl
  | tp v =>
      intro U C DW DU hproj htp χ h
      simp only [compile?] at h
      split at h
      · next hv =>
        simp only [Option.some.injEq] at h
        subst h
        simp only [CoreFormula.NoTargetTp, Bool.not_eq_true'] at htp ⊢
        exact hproj v hv htp
      · simp at h
  | neg p ih =>
      intro U C DW DU hproj htp χ h
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      dsimp only [CoreFormula.NoTargetTp]
      exact ih C DW DU hproj htp hp'
  | conj p q ihp ihq | disj p q ihp ihq =>
      intro U C DW DU hproj htp χ h
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      simp only [compile?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p', hp', q', hq', rfl⟩ := h
      simp [CoreFormula.NoTargetTp, ihp C DW DU hproj htp.1 hp', ihq C DW DU hproj htp.2 hq']
  | prev I p ih | once I p ih | next I p ih | eventually I p ih =>
      intro U C DW DU hproj htp χ h
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      dsimp only [CoreFormula.NoTargetTp]
      exact ih C DW DU hproj htp hp'
  | since I p q ihp ihq | «until» I p q ihp ihq =>
      intro U C DW DU hproj htp χ h
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      simp only [compile?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p', hp', q', hq', rfl⟩ := h
      simp [CoreFormula.NoTargetTp, ihp C DW DU hproj htp.1 hp', ihq C DW DU hproj htp.2 hq']
  | exAdom p ih =>
      intro U C DW DU hproj htp χ h
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      exact ih (K.lift C) DW.lift DU.lift
        (targetProjPreserves_lift (K.erase C) (K.erase_lift C) DW DU hproj) htp hp'
  | exR _ =>
      intro U C DW DU _ _ χ h
      simp [compile?] at h

theorem compile_noTargetTp {σ : Vocabulary} (K : ContextualKit σ)
    {W U : Type} (C : K.Context W U) (DW : Targeting W) (DU : Targeting U)
    (hproj : ∀ w (h : (K.erase C).target.test w = false),
      DW.test w = false → DU.test ((K.erase C).project w h) = false)
    {φ : CoreFormula σ W} (htp : φ.NoTargetTp DW = true) :
    (K.compile C φ).NoTargetTp DU = true := by
  dsimp only [compile]
  cases h : K.compile? C φ with
  | none => rfl
  | some χ => exact compile?_noTargetTp K φ C DW DU hproj htp h

theorem compile?_exists {σ : Vocabulary} (K : ContextualKit σ) :
    ∀ {W : Type} (φ : CoreFormula σ W) {U : Type} (C : K.Context W U),
      φ.NoExR = true → φ.NoTargetRel (K.erase C).target = true →
      φ.NoTargetTp (K.erase C).target = true →
      ∃ χ, K.compile? C φ = some χ := by
  intro W φ
  induction φ with
  | atom a => intro U C _ _ _; exact ⟨K.atom C a, rfl⟩
  | rel r xs =>
      intro U C _ hrel _
      have hxs : ∀ k, (K.erase C).target.test (xs k) = false := by
        simpa [CoreFormula.NoTargetRel, List.all_eq_true] using hrel
      exact ⟨.rel r (fun k => (K.erase C).project (xs k) (hxs k)), by simp [compile?, hxs]⟩
  | tp v =>
      intro U C _ _ htp
      have hv : (K.erase C).target.test v = false := by
        simpa [CoreFormula.NoTargetTp] using htp
      exact ⟨.tp ((K.erase C).project v hv), by simp [compile?, hv]⟩
  | neg p ih =>
      intro U C hno hrel htp
      obtain ⟨p', hp'⟩ := ih C hno hrel htp
      exact ⟨.neg p', by simp [compile?, hp']⟩
  | conj p q ihp ihq =>
      intro U C hno hrel htp
      simp only [CoreFormula.NoExR, Bool.and_eq_true] at hno
      simp only [CoreFormula.NoTargetRel, Bool.and_eq_true] at hrel
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      obtain ⟨p', hp'⟩ := ihp C hno.1 hrel.1 htp.1
      obtain ⟨q', hq'⟩ := ihq C hno.2 hrel.2 htp.2
      exact ⟨.conj p' q', by simp [compile?, hp', hq']⟩
  | disj p q ihp ihq =>
      intro U C hno hrel htp
      simp only [CoreFormula.NoExR, Bool.and_eq_true] at hno
      simp only [CoreFormula.NoTargetRel, Bool.and_eq_true] at hrel
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      obtain ⟨p', hp'⟩ := ihp C hno.1 hrel.1 htp.1
      obtain ⟨q', hq'⟩ := ihq C hno.2 hrel.2 htp.2
      exact ⟨.disj p' q', by simp [compile?, hp', hq']⟩
  | prev I p ih =>
      intro U C hno hrel htp
      obtain ⟨p', hp'⟩ := ih C hno hrel htp
      exact ⟨.prev I p', by simp [compile?, hp']⟩
  | once I p ih =>
      intro U C hno hrel htp
      obtain ⟨p', hp'⟩ := ih C hno hrel htp
      exact ⟨.once I p', by simp [compile?, hp']⟩
  | since I p q ihp ihq =>
      intro U C hno hrel htp
      simp only [CoreFormula.NoExR, Bool.and_eq_true] at hno
      simp only [CoreFormula.NoTargetRel, Bool.and_eq_true] at hrel
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      obtain ⟨p', hp'⟩ := ihp C hno.1 hrel.1 htp.1
      obtain ⟨q', hq'⟩ := ihq C hno.2 hrel.2 htp.2
      exact ⟨.since I p' q', by simp [compile?, hp', hq']⟩
  | next I p ih =>
      intro U C hno hrel htp
      obtain ⟨p', hp'⟩ := ih C hno hrel htp
      exact ⟨.next I p', by simp [compile?, hp']⟩
  | eventually I p ih =>
      intro U C hno hrel htp
      obtain ⟨p', hp'⟩ := ih C hno hrel htp
      exact ⟨.eventually I p', by simp [compile?, hp']⟩
  | «until» I p q ihp ihq =>
      intro U C hno hrel htp
      simp only [CoreFormula.NoExR, Bool.and_eq_true] at hno
      simp only [CoreFormula.NoTargetRel, Bool.and_eq_true] at hrel
      simp only [CoreFormula.NoTargetTp, Bool.and_eq_true] at htp
      obtain ⟨p', hp'⟩ := ihp C hno.1 hrel.1 htp.1
      obtain ⟨q', hq'⟩ := ihq C hno.2 hrel.2 htp.2
      exact ⟨.until I p' q', by simp [compile?, hp', hq']⟩
  | exAdom p ih =>
      intro U C hno hrel htp
      have hrel' : p.NoTargetRel (K.erase (K.lift C)).target = true := by
        rw [K.erase_lift C]; exact hrel
      have htp' : p.NoTargetTp (K.erase (K.lift C)).target = true := by
        rw [K.erase_lift C]; exact htp
      obtain ⟨p', hp'⟩ := ih (K.lift C) hno hrel' htp'
      exact ⟨.exAdom p', by simp [compile?, hp']⟩
  | exR _ =>
      intro U C hno _ _
      simp [CoreFormula.NoExR] at hno

theorem compile?_sat {σ : Vocabulary} (K : ContextualKit σ)
    (Valid : {W U : Type} → K.Context W U → IndexedTrace σ → (U → ℝ) → ℝ → Prop)
    (hlift : ∀ {W U : Type} (C : K.Context W U) (τ : IndexedTrace σ) (μ : U → ℝ) (x a : ℝ),
      a ∈ τ.dataDomain → Valid C τ μ x → Valid (K.lift C) τ (RV.extend μ a) x)
    (hatom : ∀ {W U : Type} (C : K.Context W U) (τ : IndexedTrace σ) (i : Fin τ.len)
      (μ : U → ℝ) (x : ℝ) (a : RV.ArithAtom W),
      Valid C τ μ x → ((K.atom C a).sat τ i μ ↔ a.eval ((K.erase C).sourceVal μ x))) :
    ∀ {W : Type} (φ : CoreFormula σ W) {U : Type} (C : K.Context W U) {χ : CoreFormula σ U},
      K.compile? C φ = some χ →
      ∀ (τ : IndexedTrace σ) (μ : U → ℝ) (x : ℝ),
        Valid C τ μ x → ∀ (i : Fin τ.len),
          χ.sat τ i μ ↔ φ.sat τ i ((K.erase C).sourceVal μ x) := by
  intro W φ
  induction φ with
  | atom a =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.some.injEq] at h
      subst h
      exact hatom C τ i μ x a hv
  | rel r xs =>
      intro U C χ h τ μ x _ i
      simp only [compile?] at h
      split at h
      · next hxs =>
        simp only [Option.some.injEq] at h
        subst h
        have hfun : (fun k => μ ((K.erase C).project (xs k) (hxs k))) =
            (fun k => (K.erase C).sourceVal μ x (xs k)) := by
          funext k
          simp [Erasure.sourceVal, hxs k]
        simp [CoreFormula.sat, hfun]
      · simp at h
  | tp v =>
      intro U C χ h τ μ x _ i
      simp only [compile?] at h
      split at h
      · next hv =>
        simp only [Option.some.injEq] at h
        subst h
        simp [CoreFormula.sat, Erasure.sourceVal, hv]
      · simp at h
  | neg p ih =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      exact not_congr (ih C hp' τ μ x hv i)
  | conj p q ihp ihq =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p', hp', q', hq', rfl⟩ := h
      exact and_congr (ihp C hp' τ μ x hv i) (ihq C hq' τ μ x hv i)
  | disj p q ihp ihq =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p', hp', q', hq', rfl⟩ := h
      exact or_congr (ihp C hp' τ μ x hv i) (ihq C hq' τ μ x hv i)
  | prev I p ih =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      simp only [CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (ih C hp' τ μ x hv _)
  | once I p ih =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      simp only [CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (ih C hp' τ μ x hv j))
  | since I p q ihp ihq =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p', hp', q', hq', rfl⟩ := h
      simp only [CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (ihq C hq' τ μ x hv j) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        ihp C hp' τ μ x hv k
  | next I p ih =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      simp only [CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (ih C hp' τ μ x hv _)
  | eventually I p ih =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      simp only [CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (ih C hp' τ μ x hv j))
  | «until» I p q ihp ihq =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p', hp', q', hq', rfl⟩ := h
      simp only [CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (ihq C hq' τ μ x hv j) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        ihp C hp' τ μ x hv k
  | exAdom p ih =>
      intro U C χ h τ μ x hv i
      simp only [compile?, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      simp only [CoreFormula.sat]
      refine exists_congr fun a => ?_
      constructor
      · rintro ⟨ha, hs⟩
        refine ⟨ha, ?_⟩
        have hih := ih (K.lift C) hp' τ (RV.extend μ a) x (hlift C τ μ x a ha hv) i
        rw [K.erase_lift C, Erasure.lift_sourceVal] at hih
        exact hih.mp hs
      · rintro ⟨ha, hs⟩
        refine ⟨ha, ?_⟩
        have hih := ih (K.lift C) hp' τ (RV.extend μ a) x (hlift C τ μ x a ha hv) i
        rw [K.erase_lift C, Erasure.lift_sourceVal] at hih
        exact hih.mpr hs
  | exR _ =>
      intro U C χ h
      simp [compile?] at h

theorem compile_sat {σ : Vocabulary} (K : ContextualKit σ)
    (Valid : {W U : Type} → K.Context W U → IndexedTrace σ → (U → ℝ) → ℝ → Prop)
    (hlift : ∀ {W U : Type} (C : K.Context W U) (τ : IndexedTrace σ) (μ : U → ℝ) (x a : ℝ),
      a ∈ τ.dataDomain → Valid C τ μ x → Valid (K.lift C) τ (RV.extend μ a) x)
    (hatom : ∀ {W U : Type} (C : K.Context W U) (τ : IndexedTrace σ) (i : Fin τ.len)
      (μ : U → ℝ) (x : ℝ) (a : RV.ArithAtom W),
      Valid C τ μ x → ((K.atom C a).sat τ i μ ↔ a.eval ((K.erase C).sourceVal μ x)))
    {W U : Type} (C : K.Context W U) {φ : CoreFormula σ W}
    (hno : φ.NoExR = true) (hrel : φ.NoTargetRel (K.erase C).target = true)
    (htp : φ.NoTargetTp (K.erase C).target = true)
    (τ : IndexedTrace σ) (μ : U → ℝ) (x : ℝ) (hv : Valid C τ μ x) (i : Fin τ.len) :
    (K.compile C φ).sat τ i μ ↔ φ.sat τ i ((K.erase C).sourceVal μ x) := by
  obtain ⟨χ, hχ⟩ := compile?_exists K φ C hno hrel htp
  simp only [compile, hχ, Option.getD_some]
  exact compile?_sat K Valid hlift hatom φ C hχ τ μ x hv i

end ContextualKit

/-! ### Contextual Compilers for Zero, One-Root (`root`/`below`/`above`), and Two-Root (`midpoint`) -/

structure ZeroCtx (W U : Type) : Type 1 where
  erase : Erasure W U

def zeroKit (σ : Vocabulary) : ContextualKit σ where
  Context := ZeroCtx
  erase C := C.erase
  atom C a := .atom (substArithAtom (erasureVarPoly_zero C.erase) a)
  lift C := ⟨C.erase.lift⟩
  erase_lift _ := rfl
  atom_noExR _ _ := rfl
  atom_noTargetTp _ _ _ := rfl
where
  erasureVarPoly_zero {W U : Type} (E : Erasure W U) (w : W) : RV.Poly U :=
    if h : E.target.test w = true then .const 0
    else .var (E.project w (Bool.eq_false_of_not_eq_true h))

theorem zeroKit_atom_sat {σ : Vocabulary} {W U : Type} (E : Erasure W U) (τ : IndexedTrace σ)
    (i : Fin τ.len) (μ : U → ℝ) (a : RV.ArithAtom W) :
    ((zeroKit σ).atom ⟨E⟩ a).sat τ i μ ↔ a.eval (E.sourceVal μ 0) := by
  simp only [zeroKit, CoreFormula.sat, eval_substArithAtom]
  have hfun : (fun w => (zeroKit.erasureVarPoly_zero E w).eval μ) = E.sourceVal μ 0 := by
    funext w
    dsimp only [zeroKit.erasureVarPoly_zero, Erasure.sourceVal]
    split <;> simp [RV.Poly.eval]
  rw [hfun]

def zeroCandidateCore {σ : Vocabulary} {V : Type} (ψ : CoreFormula σ (Option V)) :
    CoreFormula σ V :=
  (zeroKit σ).compile ⟨zeroErasure V⟩ ψ

theorem zeroCandidateCore_noExR {σ : Vocabulary} {V : Type} (ψ : CoreFormula σ (Option V)) :
    (zeroCandidateCore ψ).NoExR = true :=
  (zeroKit σ).compile_noExR ⟨zeroErasure V⟩ ψ

theorem sat_zeroCandidateCore {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    {V : Type} (ν : V → ℝ) {ψ : CoreFormula σ (Option V)}
    (hno : ψ.NoExR = true) (hrel : ψ.NoTargetRel (isDistinguished V) = true)
    (htp : ψ.NoTargetTp (isDistinguished V) = true) :
    (zeroCandidateCore ψ).sat τ i ν ↔ ψ.sat τ i (RV.extend ν 0) := by
  simpa [zeroCandidateCore, zeroKit, zeroErasure_sourceVal] using
    (zeroKit σ).compile_sat (fun _ _ _ x => x = 0)
      (fun _ _ _ _ _ _ hx => hx)
      (fun C τ i μ x a hx => by
        subst hx
        simpa [zeroKit] using zeroKit_atom_sat C.erase τ i μ a)
      ⟨zeroErasure V⟩ hno hrel htp τ ν 0 rfl i

inductive OneRootMode where
  | root
  | below
  | above
  deriving DecidableEq, Repr

def OneRootMode.toPoly {U : Type} : OneRootMode → RV.Poly (Option U)
  | .root => .var none
  | .below => .sub (.var none) (.const 1)
  | .above => .add (.var none) (.const 1)

def OneRootMode.value : OneRootMode → ℝ → ℝ
  | .root, r => r
  | .below, r => r - 1
  | .above, r => r + 1

@[simp] theorem OneRootMode.eval_toPoly {U : Type} (mode : OneRootMode) (μ : U → ℝ) (r : ℝ) :
    (mode.toPoly).eval (RV.extend μ r) = mode.value r := by
  cases mode <;> simp [OneRootMode.toPoly, OneRootMode.value, RV.Poly.eval, RV.extend]

structure OneGraphCtx (W U : Type) : Type 1 where
  erase : Erasure W U
  graph : PureNRA (Option U)

def oneGraphKit (σ : Vocabulary) (mode : OneRootMode) : ContextualKit σ where
  Context := OneGraphCtx
  erase C := C.erase
  atom C a :=
    (elimPureNRA (.ex (.conj C.graph
      (.atom (substArithAtom (erasureVarPoly C.erase mode.toPoly) a))))).toCore
  lift C := ⟨C.erase.lift, C.graph.rename (Option.map some)⟩
  erase_lift _ := rfl
  atom_noExR _ _ := QFPolyFormula.toCore_noExR _
  atom_noTargetTp _ D _ := by
    have hq : ∀ {V' : Type} (φ : QFPolyFormula V') (D' : Targeting V'),
        (φ.toCore (σ := σ)).NoTargetTp D' = true := by
      intro V' φ D'
      induction φ <;> simp [QFPolyFormula.toCore, CoreFormula.NoTargetTp, *]
    exact hq _ D

def OneGraphValid {W U : Type} (mode : OneRootMode) (C : OneGraphCtx W U)
    (_τ : IndexedTrace σ) (μ : U → ℝ) (x : ℝ) : Prop :=
  ∃ r : ℝ, x = mode.value r ∧ (∃! r' : ℝ, C.graph.sat (RV.extend μ r')) ∧ C.graph.sat (RV.extend μ r)

theorem oneGraphKit_lift {σ : Vocabulary} (mode : OneRootMode)
    {W U : Type} (C : OneGraphCtx W U) (τ : IndexedTrace σ) (μ : U → ℝ) (x a : ℝ)
    (_ha : a ∈ τ.dataDomain) (hv : OneGraphValid mode C τ μ x) :
    OneGraphValid mode ((oneGraphKit σ mode).lift C) τ (RV.extend μ a) x := by
  rcases hv with ⟨r, rfl, ⟨r0, hr0, huniq⟩, hr⟩
  have hcompat : ∀ z : ℝ,
      ((C.graph.rename (Option.map some)).sat (RV.extend (RV.extend μ a) z)) ↔
        C.graph.sat (RV.extend μ z) := by
    intro z
    rw [PureNRA.sat_rename]
    have hfn : (fun v => RV.extend (RV.extend μ a) z (Option.map some v)) = RV.extend μ z := by
      funext o; cases o <;> rfl
    rw [hfn]
  refine ⟨r, rfl, ⟨r0, (hcompat r0).mpr hr0, fun y hy => huniq y ((hcompat y).mp hy)⟩,
    (hcompat r).mpr hr⟩

theorem oneGraphKit_atom_sat {σ : Vocabulary} (mode : OneRootMode)
    {W U : Type} (C : OneGraphCtx W U) (τ : IndexedTrace σ) (i : Fin τ.len)
    (μ : U → ℝ) (x : ℝ) (a : RV.ArithAtom W) (hv : OneGraphValid mode C τ μ x) :
    (((oneGraphKit σ mode).atom C a).sat τ i μ ↔ a.eval (C.erase.sourceVal μ x)) := by
  rcases hv with ⟨r, rfl, ⟨r0, hr0, huniq⟩, hr⟩
  simp only [oneGraphKit, QFPolyFormula.toCore_sat, elimPureNRA_sound, PureNRA.sat,
    eval_substArithAtom, eval_erasureVarPoly, OneRootMode.eval_toPoly]
  constructor
  · rintro ⟨r', hr', ha'⟩
    have heq : r' = r := (huniq r' hr').trans (huniq r hr).symm
    subst heq
    exact ha'
  · intro ha
    exact ⟨r, hr, ha⟩

def oneCandidateCore {σ : Vocabulary} (mode : OneRootMode) {V : Type}
    (ψ : CoreFormula σ (Option V)) (t : ObservationTemplate (Option V)) (j : Nat) :
    CoreFormula σ V :=
  bindActiveSlots t.slots
    ((oneGraphKit σ mode).compile ⟨initialSlotErasure (Fin t.slots) V, t.rootFormula j⟩ ψ)

theorem oneCandidateCore_noExR {σ : Vocabulary} (mode : OneRootMode) {V : Type}
    (ψ : CoreFormula σ (Option V)) (t : ObservationTemplate (Option V)) (j : Nat) :
    (oneCandidateCore mode ψ t j).NoExR = true := by
  apply bindActiveSlots_noExR
  exact (oneGraphKit σ mode).compile_noExR _ ψ

theorem sat_oneCandidateCore {σ : Vocabulary} (mode : OneRootMode) (τ : IndexedTrace σ)
    (i : Fin τ.len) {V : Type} (ν : V → ℝ) {ψ : CoreFormula σ (Option V)}
    (hno : ψ.NoExR = true) (hrel : ψ.NoTargetRel (isDistinguished V) = true)
    (htp : ψ.NoTargetTp (isDistinguished V) = true)
    (t : ObservationTemplate (Option V)) (j : Nat) :
    (oneCandidateCore mode ψ t j).sat τ i ν ↔
      ∃ a : Fin t.slots → ℝ, (∀ s : Fin t.slots, a s ∈ τ.dataDomain) ∧
        ∃ r : ℝ, (t.rootFormula j).sat (RV.extend (Sum.elim a ν) r) ∧
          ψ.sat τ i (RV.extend ν (mode.value r)) := by
  unfold oneCandidateCore
  rw [sat_bindActiveSlots]
  refine exists_congr fun a => and_congr Iff.rfl ?_
  let C : OneGraphCtx (Option V) (Sum (Fin t.slots) V) :=
    ⟨initialSlotErasure (Fin t.slots) V, t.rootFormula j⟩
  obtain ⟨r0, hr0, huniq⟩ := existsUnique_sat_isDefaultJthRootPure (Sum.elim a ν) t.flattenBody j
  have hcomp := (oneGraphKit σ mode).compile_sat (OneGraphValid mode)
    (fun C => oneGraphKit_lift mode C) (fun C => oneGraphKit_atom_sat mode C) C hno hrel htp τ
    (Sum.elim a ν) (mode.value r0) ⟨r0, rfl, ⟨r0, hr0, huniq⟩, hr0⟩ i
  simp only [C, oneGraphKit, initialSlotErasure_sourceVal] at hcomp
  constructor
  · intro h
    exact ⟨r0, hr0, hcomp.mp h⟩
  · rintro ⟨r, hr, hsat⟩
    have heq : r = r0 := huniq r hr
    subst heq
    exact hcomp.mpr hsat

structure TwoGraphCtx (W U : Type) : Type 1 where
  erase : Erasure W U
  graph1 : PureNRA (Option U)
  graph2 : PureNRA (Option U)

def optSkip {U : Type} : Option U → Option (Option U)
  | none => none
  | some u => some (some u)

def midpointPoly {U : Type} : RV.Poly (Option (Option U)) :=
  .mul (.const (1 / 2 : ℚ)) (.add (.var (some none)) (.var none))

@[simp] theorem eval_midpointPoly {U : Type} (μ : U → ℝ) (r₁ r₂ : ℝ) :
    (midpointPoly (U := U)).eval (RV.extend (RV.extend μ r₁) r₂) = (r₁ + r₂) / 2 := by
  simp only [midpointPoly, RV.Poly.eval, RV.extend]
  norm_num
  ring

def twoGraphKit (σ : Vocabulary) : ContextualKit σ where
  Context := TwoGraphCtx
  erase C := C.erase
  atom C a :=
    (elimPureNRA (.ex (.conj C.graph1
      (.ex (.conj (C.graph2.rename optSkip)
        (.atom (substArithAtom (erasureVarPolyTwo C.erase midpointPoly) a))))))).toCore
  lift C := ⟨C.erase.lift, C.graph1.rename (Option.map some), C.graph2.rename (Option.map some)⟩
  erase_lift _ := rfl
  atom_noExR _ _ := QFPolyFormula.toCore_noExR _
  atom_noTargetTp _ D _ := by
    have hq : ∀ {V' : Type} (φ : QFPolyFormula V') (D' : Targeting V'),
        (φ.toCore (σ := σ)).NoTargetTp D' = true := by
      intro V' φ D'
      induction φ <;> simp [QFPolyFormula.toCore, CoreFormula.NoTargetTp, *]
    exact hq _ D

def TwoGraphValid {W U : Type} (C : TwoGraphCtx W U)
    (_τ : IndexedTrace σ) (μ : U → ℝ) (x : ℝ) : Prop :=
  ∃ r₁ r₂ : ℝ, x = (r₁ + r₂) / 2 ∧
    (∃! y₁ : ℝ, C.graph1.sat (RV.extend μ y₁)) ∧ C.graph1.sat (RV.extend μ r₁) ∧
    (∃! y₂ : ℝ, C.graph2.sat (RV.extend μ y₂)) ∧ C.graph2.sat (RV.extend μ r₂)

theorem twoGraphKit_lift {σ : Vocabulary} {W U : Type} (C : TwoGraphCtx W U)
    (τ : IndexedTrace σ) (μ : U → ℝ) (x a : ℝ) (_ha : a ∈ τ.dataDomain)
    (hv : TwoGraphValid C τ μ x) :
    TwoGraphValid ((twoGraphKit σ).lift C) τ (RV.extend μ a) x := by
  rcases hv with ⟨r₁, r₂, rfl, ⟨y₁, hy₁, hu₁⟩, hr₁, ⟨y₂, hy₂, hu₂⟩, hr₂⟩
  have hc1 : ∀ z, (C.graph1.rename (Option.map some)).sat (RV.extend (RV.extend μ a) z) ↔
      C.graph1.sat (RV.extend μ z) := by
    intro z
    rw [PureNRA.sat_rename]
    have hfn : (fun v => RV.extend (RV.extend μ a) z (Option.map some v)) = RV.extend μ z := by
      funext o; cases o <;> rfl
    rw [hfn]
  have hc2 : ∀ z, (C.graph2.rename (Option.map some)).sat (RV.extend (RV.extend μ a) z) ↔
      C.graph2.sat (RV.extend μ z) := by
    intro z
    rw [PureNRA.sat_rename]
    have hfn : (fun v => RV.extend (RV.extend μ a) z (Option.map some v)) = RV.extend μ z := by
      funext o; cases o <;> rfl
    rw [hfn]
  exact ⟨r₁, r₂, rfl,
    ⟨y₁, (hc1 y₁).mpr hy₁, fun y hy => hu₁ y ((hc1 y).mp hy)⟩, (hc1 r₁).mpr hr₁,
    ⟨y₂, (hc2 y₂).mpr hy₂, fun y hy => hu₂ y ((hc2 y).mp hy)⟩, (hc2 r₂).mpr hr₂⟩

theorem twoGraphKit_atom_sat {σ : Vocabulary} {W U : Type} (C : TwoGraphCtx W U)
    (τ : IndexedTrace σ) (i : Fin τ.len) (μ : U → ℝ) (x : ℝ) (a : RV.ArithAtom W)
    (hv : TwoGraphValid C τ μ x) :
    ((twoGraphKit σ).atom C a).sat τ i μ ↔ a.eval (C.erase.sourceVal μ x) := by
  rcases hv with ⟨r₁, r₂, rfl, ⟨y₁, hy₁, hu₁⟩, hr₁, ⟨y₂, hy₂, hu₂⟩, hr₂⟩
  have hskip : ∀ z₁ z₂,
      (C.graph2.rename optSkip).sat (RV.extend (RV.extend μ z₁) z₂) ↔
        C.graph2.sat (RV.extend μ z₂) := by
    intro z₁ z₂
    rw [PureNRA.sat_rename]
    have hfn : (fun v => RV.extend (RV.extend μ z₁) z₂ (optSkip v)) = RV.extend μ z₂ := by
      funext o; cases o <;> rfl
    rw [hfn]
  simp only [twoGraphKit, QFPolyFormula.toCore_sat, elimPureNRA_sound, PureNRA.sat,
    hskip, eval_substArithAtom, eval_erasureVarPolyTwo, eval_midpointPoly]
  constructor
  · rintro ⟨z₁, hz₁, z₂, hz₂, ha⟩
    have heq₁ : z₁ = r₁ := (hu₁ z₁ hz₁).trans (hu₁ r₁ hr₁).symm
    have heq₂ : z₂ = r₂ := (hu₂ z₂ hz₂).trans (hu₂ r₂ hr₂).symm
    subst heq₁ heq₂
    exact ha
  · intro ha
    exact ⟨r₁, hr₁, r₂, hr₂, ha⟩

def shiftSlotPolyLeft {k₁ k₂ : Nat} {V : Type} (p : RV.Poly (Option (Sum (Fin k₁) V))) :
    RV.Poly (Option (Sum (Fin (k₁ + k₂)) V)) :=
  p.rename fun
  | none => none
  | some (.inl s) => some (.inl (Fin.castAdd k₂ s))
  | some (.inr v) => some (.inr v)

def shiftSlotPolyRight {k₁ k₂ : Nat} {V : Type} (p : RV.Poly (Option (Sum (Fin k₂) V))) :
    RV.Poly (Option (Sum (Fin (k₁ + k₂)) V)) :=
  p.rename fun
  | none => none
  | some (.inl s) => some (.inl (Fin.natAdd k₁ s))
  | some (.inr v) => some (.inr v)

def shiftSlotPureLeft {k₁ k₂ : Nat} {V : Type} (φ : PureNRA (Option (Sum (Fin k₁) V))) :
    PureNRA (Option (Sum (Fin (k₁ + k₂)) V)) :=
  φ.rename fun
  | none => none
  | some (.inl s) => some (.inl (Fin.castAdd k₂ s))
  | some (.inr v) => some (.inr v)

def shiftSlotPureRight {k₁ k₂ : Nat} {V : Type} (φ : PureNRA (Option (Sum (Fin k₂) V))) :
    PureNRA (Option (Sum (Fin (k₁ + k₂)) V)) :=
  φ.rename fun
  | none => none
  | some (.inl s) => some (.inl (Fin.natAdd k₁ s))
  | some (.inr v) => some (.inr v)

def midpointCandidateCore {σ : Vocabulary} {V : Type}
    (ψ : CoreFormula σ (Option V))
    (t₁ t₂ : ObservationTemplate (Option V)) (j₁ j₂ : Nat) : CoreFormula σ V :=
  bindActiveSlots (t₁.slots + t₂.slots)
    ((twoGraphKit σ).compile
      ⟨initialSlotErasure (Fin (t₁.slots + t₂.slots)) V,
        shiftSlotPureLeft (k₂ := t₂.slots) (t₁.rootFormula j₁),
        shiftSlotPureRight (k₁ := t₁.slots) (t₂.rootFormula j₂)⟩
      ψ)

theorem midpointCandidateCore_noExR {σ : Vocabulary} {V : Type}
    (ψ : CoreFormula σ (Option V))
    (t₁ t₂ : ObservationTemplate (Option V)) (j₁ j₂ : Nat) :
    (midpointCandidateCore ψ t₁ t₂ j₁ j₂).NoExR = true := by
  apply bindActiveSlots_noExR
  exact (twoGraphKit σ).compile_noExR _ ψ

theorem sat_midpointCandidateCore {σ : Vocabulary} (τ : IndexedTrace σ)
    (i : Fin τ.len) {V : Type} (ν : V → ℝ) {ψ : CoreFormula σ (Option V)}
    (hno : ψ.NoExR = true) (hrel : ψ.NoTargetRel (isDistinguished V) = true)
    (htp : ψ.NoTargetTp (isDistinguished V) = true)
    (t₁ t₂ : ObservationTemplate (Option V)) (j₁ j₂ : Nat) :
    (midpointCandidateCore ψ t₁ t₂ j₁ j₂).sat τ i ν ↔
      ∃ (a₁ : Fin t₁.slots → ℝ) (a₂ : Fin t₂.slots → ℝ),
        (∀ s, a₁ s ∈ τ.dataDomain) ∧ (∀ s, a₂ s ∈ τ.dataDomain) ∧
        ∃ r₁ r₂ : ℝ,
          (t₁.rootFormula j₁).sat (RV.extend (Sum.elim a₁ ν) r₁) ∧
          (t₂.rootFormula j₂).sat (RV.extend (Sum.elim a₂ ν) r₂) ∧
          ψ.sat τ i (RV.extend ν ((r₁ + r₂) / 2)) := by
  unfold midpointCandidateCore
  rw [sat_bindActiveSlots]
  let g₁ := shiftSlotPureLeft (k₂ := t₂.slots) (t₁.rootFormula j₁)
  let g₂ := shiftSlotPureRight (k₁ := t₁.slots) (t₂.rootFormula j₂)
  have hg₁_eq : ∀ (a : Fin (t₁.slots + t₂.slots) → ℝ) (r : ℝ),
      g₁.sat (RV.extend (Sum.elim a ν) r) ↔
        (t₁.rootFormula j₁).sat (RV.extend (Sum.elim (fun s => a (Fin.castAdd t₂.slots s)) ν) r) := by
    intro a r
    dsimp only [g₁, shiftSlotPureLeft]
    rw [PureNRA.sat_rename]
    apply Iff.of_eq
    congr 1
    funext o; cases o with | none => rfl | some s => cases s <;> rfl
  have hg₂_eq : ∀ (a : Fin (t₁.slots + t₂.slots) → ℝ) (r : ℝ),
      g₂.sat (RV.extend (Sum.elim a ν) r) ↔
        (t₂.rootFormula j₂).sat (RV.extend (Sum.elim (fun s => a (Fin.natAdd t₁.slots s)) ν) r) := by
    intro a r
    dsimp only [g₂, shiftSlotPureRight]
    rw [PureNRA.sat_rename]
    apply Iff.of_eq
    congr 1
    funext o; cases o with | none => rfl | some s => cases s <;> rfl
  constructor
  · rintro ⟨a, ha, hcomp⟩
    let a₁ : Fin t₁.slots → ℝ := fun s => a (Fin.castAdd t₂.slots s)
    let a₂ : Fin t₂.slots → ℝ := fun s => a (Fin.natAdd t₁.slots s)
    obtain ⟨r₁, hr₁, hu₁⟩ := existsUnique_sat_isDefaultJthRootPure (Sum.elim a₁ ν) t₁.flattenBody j₁
    obtain ⟨r₂, hr₂, hu₂⟩ := existsUnique_sat_isDefaultJthRootPure (Sum.elim a₂ ν) t₂.flattenBody j₂
    let C : TwoGraphCtx (Option V) (Sum (Fin (t₁.slots + t₂.slots)) V) :=
      ⟨initialSlotErasure (Fin (t₁.slots + t₂.slots)) V, g₁, g₂⟩
    have hv : TwoGraphValid C τ (Sum.elim a ν) ((r₁ + r₂) / 2) :=
      ⟨r₁, r₂, rfl,
        ⟨r₁, (hg₁_eq a r₁).mpr hr₁, fun y hy => hu₁ y ((hg₁_eq a y).mp hy)⟩, (hg₁_eq a r₁).mpr hr₁,
        ⟨r₂, (hg₂_eq a r₂).mpr hr₂, fun y hy => hu₂ y ((hg₂_eq a y).mp hy)⟩, (hg₂_eq a r₂).mpr hr₂⟩
    have hsat := (twoGraphKit σ).compile_sat TwoGraphValid (fun C => twoGraphKit_lift C)
      (fun C => twoGraphKit_atom_sat C) C hno hrel htp τ (Sum.elim a ν) ((r₁ + r₂) / 2) hv i
    simp only [C, twoGraphKit, initialSlotErasure_sourceVal] at hsat
    exact ⟨a₁, a₂, fun s => ha _, fun s => ha _, r₁, r₂, hr₁, hr₂, hsat.mp hcomp⟩
  · rintro ⟨a₁, a₂, ha₁, ha₂, r₁, r₂, hr₁, hr₂, hsat⟩
    let a : Fin (t₁.slots + t₂.slots) → ℝ := Fin.append a₁ a₂
    have ha : ∀ s, a s ∈ τ.dataDomain := fun s =>
      Fin.addCases (motive := fun s => Fin.append a₁ a₂ s ∈ τ.dataDomain)
        (fun j => by simpa using ha₁ j) (fun j => by simpa using ha₂ j) s
    have hproj1 : (fun s : Fin t₁.slots => a (Fin.castAdd t₂.slots s)) = a₁ := by
      funext s; simp [a]
    have hproj2 : (fun s : Fin t₂.slots => a (Fin.natAdd t₁.slots s)) = a₂ := by
      funext s; simp [a]
    obtain ⟨y₁, hy₁, hu₁⟩ := existsUnique_sat_isDefaultJthRootPure (Sum.elim a₁ ν) t₁.flattenBody j₁
    obtain ⟨y₂, hy₂, hu₂⟩ := existsUnique_sat_isDefaultJthRootPure (Sum.elim a₂ ν) t₂.flattenBody j₂
    let C : TwoGraphCtx (Option V) (Sum (Fin (t₁.slots + t₂.slots)) V) :=
      ⟨initialSlotErasure (Fin (t₁.slots + t₂.slots)) V, g₁, g₂⟩
    have hv : TwoGraphValid C τ (Sum.elim a ν) ((r₁ + r₂) / 2) := by
      refine ⟨r₁, r₂, rfl, ?_, (hg₁_eq a r₁).mpr (by simpa [hproj1] using hr₁),
        ?_, (hg₂_eq a r₂).mpr (by simpa [hproj2] using hr₂)⟩
      · refine ⟨y₁, (hg₁_eq a y₁).mpr (by simpa [ObservationTemplate.rootFormula, hproj1] using hy₁), ?_⟩
        intro z hz
        exact hu₁ z (by simpa [ObservationTemplate.rootFormula, hproj1] using (hg₁_eq a z).mp hz)
      · refine ⟨y₂, (hg₂_eq a y₂).mpr (by simpa [ObservationTemplate.rootFormula, hproj2] using hy₂), ?_⟩
        intro z hz
        exact hu₂ z (by simpa [ObservationTemplate.rootFormula, hproj2] using (hg₂_eq a z).mp hz)
    have hcomp := (twoGraphKit σ).compile_sat TwoGraphValid (fun C => twoGraphKit_lift C)
      (fun C => twoGraphKit_atom_sat C) C hno hrel htp τ (Sum.elim a ν) ((r₁ + r₂) / 2) hv i
    simp only [C, twoGraphKit, initialSlotErasure_sourceVal] at hcomp
    exact ⟨a, ha, hcomp.mpr hsat⟩

/-! ### Finite RQC Menu & Bottom-Up `rqcCollapseCore` (`fmt.pdf` Theorem 13.19) -/

structure RootSchema {V : Type} : Type 1 where
  template : ObservationTemplate (Option V)
  index : Fin template.degreeBound

def rootSchemas {σ : Vocabulary} {V : Type} (ψ : CoreFormula σ (Option V)) :
    List (RootSchema (V := V)) :=
  (templatesFor (zeroErasure V) ψ).flatMap fun t =>
    (List.finRange t.degreeBound).map fun j => ⟨t, j⟩

def candidateFormulasCore {σ : Vocabulary} {V : Type} (ψ : CoreFormula σ (Option V)) :
    List (CoreFormula σ V) :=
  let schemas := rootSchemas ψ
  let roots := schemas.map fun s => oneCandidateCore .root ψ s.template s.index.val
  let belows := schemas.map fun s => oneCandidateCore .below ψ s.template s.index.val
  let aboves := schemas.map fun s => oneCandidateCore .above ψ s.template s.index.val
  let mids := schemas.flatMap fun s₁ =>
    schemas.map fun s₂ => midpointCandidateCore ψ s₁.template s₂.template s₁.index.val s₂.index.val
  zeroCandidateCore ψ :: roots ++ belows ++ aboves ++ mids

def elimOneExR (sepTp : Bool) {σ : Vocabulary} {V : Type} (ψ : CoreFormula σ (Option V)) :
    CoreFormula σ V :=
  disjoinCore (candidateFormulasCore (separateDBWith sepTp (isDistinguished V) ψ))

theorem elimOneExR_noExR (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (ψ : CoreFormula σ (Option V)) : (elimOneExR sepTp ψ).NoExR = true := by
  apply noExR_disjoinCore
  intro φ hφ
  simp only [candidateFormulasCore, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_flatMap] at hφ
  rcases hφ with (((rfl | ⟨s, _, rfl⟩) | ⟨s, _, rfl⟩) | ⟨s, _, rfl⟩) | ⟨s₁, _, s₂, _, rfl⟩
  · exact zeroCandidateCore_noExR _
  · exact oneCandidateCore_noExR .root _ _ _
  · exact oneCandidateCore_noExR .below _ _ _
  · exact oneCandidateCore_noExR .above _ _ _
  · exact midpointCandidateCore_noExR _ _ _ _ _

theorem sat_elimOneExR_inner {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    {V : Type} (ν : V → ℝ) {ψ : CoreFormula σ (Option V)}
    (hno : ψ.NoExR = true) (hrel : ψ.NoTargetRel (isDistinguished V) = true)
    (htp : ψ.NoTargetTp (isDistinguished V) = true) :
    (disjoinCore (candidateFormulasCore ψ)).sat τ i ν ↔ ∃ x : ℝ, ψ.sat τ i (RV.extend ν x) := by
  rw [sat_disjoinCore]
  constructor
  · rintro ⟨φ, hφ, hsat⟩
    simp only [candidateFormulasCore, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hφ
    rcases hφ with (((rfl | ⟨s, _, rfl⟩) | ⟨s, _, rfl⟩) | ⟨s, _, rfl⟩) | ⟨s₁, _, s₂, _, rfl⟩
    · exact ⟨0, (sat_zeroCandidateCore τ i ν hno hrel htp).mp hsat⟩
    · obtain ⟨a, _, r, _, hψ⟩ := (sat_oneCandidateCore .root τ i ν hno hrel htp _ _).mp hsat
      exact ⟨r, hψ⟩
    · obtain ⟨a, _, r, _, hψ⟩ := (sat_oneCandidateCore .below τ i ν hno hrel htp _ _).mp hsat
      exact ⟨r - 1, hψ⟩
    · obtain ⟨a, _, r, _, hψ⟩ := (sat_oneCandidateCore .above τ i ν hno hrel htp _ _).mp hsat
      exact ⟨r + 1, hψ⟩
    · obtain ⟨a₁, a₂, _, _, r₁, r₂, _, _, hψ⟩ :=
        (sat_midpointCandidateCore τ i ν hno hrel htp _ _ _ _).mp hsat
      exact ⟨(r₁ + r₂) / 2, hψ⟩
  · rintro ⟨x, hx⟩
    classical
    let templates := templatesFor (zeroErasure V) ψ
    let P : Finset (Polynomial ℝ) :=
      templates.toFinset.biUnion fun t =>
        (Finset.univ : Finset (Fin t.slots → ↥τ.dataDomain)).image
          (fun a => t.realizePoly ν (fun s => (a s).1))
    let S : Finset ℝ := P.biUnion fun p => p.roots.toFinset
    have hS : ∀ p ∈ P, ∀ r : ℝ, p ≠ 0 → p.eval r = 0 → r ∈ S := by
      intro p hp r hp0 hpr
      refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
      simp [Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hpr]
    obtain ⟨y, hyMem, hySigns⟩ := fmt_rqc_sample_complete P S hS x
    have hy : ψ.sat τ i (RV.extend ν y) := by
      have hiff := sat_iff_of_sameSigns_erasure τ (zeroErasure V) ψ hno hrel htp ν x y
        (fun t ht a ha => by
          apply hySigns (t.realizePoly ν a)
          let aSub : Fin t.slots → ↥τ.dataDomain := fun s => ⟨a s, ha s⟩
          refine Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht,
            Finset.mem_image.mpr ⟨aSub, Finset.mem_univ aSub, rfl⟩⟩) i
      simp only [zeroErasure_sourceVal] at hiff
      exact hiff.mp hx
    have root_to_schema : ∀ r ∈ S, ∃ (s : RootSchema (V := V)) (a : Fin s.template.slots → ℝ),
        s.template ∈ templates ∧ (∀ idx, a idx ∈ τ.dataDomain) ∧
        (s.template.rootFormula s.index.val).sat (RV.extend (Sum.elim a ν) r) := by
      intro r hrS
      obtain ⟨p, hpP, hrp⟩ := Finset.mem_biUnion.mp hrS
      obtain ⟨t, htMem, hpImg⟩ := Finset.mem_biUnion.mp hpP
      obtain ⟨aSub, _, haEq⟩ := Finset.mem_image.mp hpImg
      let a : Fin t.slots → ℝ := fun s => (aSub s).1
      have haDom : ∀ idx, a idx ∈ τ.dataDomain := fun idx => (aSub idx).2
      rw [← haEq] at hrp
      have hp0 : t.realizePoly ν a ≠ 0 := by
        intro hzero
        dsimp only [a] at hzero
        rw [hzero] at hrp
        simp at hrp
      have hpr0 : (t.realizePoly ν a).eval r = 0 :=
        (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp hrp)
      obtain ⟨j, hjdeg, hjSat⟩ :=
        exists_rank_of_asUnivariate_root (Sum.elim a ν) t.flattenBody r hp0 hpr0
      exact ⟨⟨t, ⟨j, hjdeg⟩⟩, a, List.mem_toFinset.mp htMem, haDom, hjSat⟩
    simp only [fmtSamplePoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_product] at hyMem
    rcases hyMem with rfl | (((hyS | ⟨r, hrS, rfl⟩) | ⟨r, hrS, rfl⟩) | ⟨⟨r₁, r₂⟩, ⟨hr₁S, hr₂S⟩, rfl⟩)
    · refine ⟨zeroCandidateCore ψ, by simp [candidateFormulasCore], ?_⟩
      exact (sat_zeroCandidateCore τ i ν hno hrel htp).mpr hy
    · obtain ⟨s, a, htMem, ha, hr⟩ := root_to_schema y hyS
      have hsMem : s ∈ rootSchemas ψ := by
        simp only [rootSchemas, List.mem_flatMap, List.mem_map]
        exact ⟨s.template, htMem, s.index, List.mem_finRange _, rfl⟩
      refine ⟨oneCandidateCore .root ψ s.template s.index.val, ?_, ?_⟩
      · simp only [candidateFormulasCore, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hsMem, rfl⟩)))
      · exact (sat_oneCandidateCore .root τ i ν hno hrel htp _ _).mpr ⟨a, ha, y, hr, hy⟩
    · obtain ⟨s, a, htMem, ha, hr⟩ := root_to_schema r hrS
      have hsMem : s ∈ rootSchemas ψ := by
        simp only [rootSchemas, List.mem_flatMap, List.mem_map]
        exact ⟨s.template, htMem, s.index, List.mem_finRange _, rfl⟩
      refine ⟨oneCandidateCore .below ψ s.template s.index.val, ?_, ?_⟩
      · simp only [candidateFormulasCore, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨s, hsMem, rfl⟩))
      · exact (sat_oneCandidateCore .below τ i ν hno hrel htp _ _).mpr ⟨a, ha, r, hr, hy⟩
    · obtain ⟨s, a, htMem, ha, hr⟩ := root_to_schema r hrS
      have hsMem : s ∈ rootSchemas ψ := by
        simp only [rootSchemas, List.mem_flatMap, List.mem_map]
        exact ⟨s.template, htMem, s.index, List.mem_finRange _, rfl⟩
      refine ⟨oneCandidateCore .above ψ s.template s.index.val, ?_, ?_⟩
      · simp only [candidateFormulasCore, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨s, hsMem, rfl⟩)
      · exact (sat_oneCandidateCore .above τ i ν hno hrel htp _ _).mpr ⟨a, ha, r, hr, hy⟩
    · obtain ⟨s₁, a₁, ht₁Mem, ha₁, hr₁⟩ := root_to_schema r₁ hr₁S
      obtain ⟨s₂, a₂, ht₂Mem, ha₂, hr₂⟩ := root_to_schema r₂ hr₂S
      have hs₁Mem : s₁ ∈ rootSchemas ψ := by
        simp only [rootSchemas, List.mem_flatMap, List.mem_map]
        exact ⟨s₁.template, ht₁Mem, s₁.index, List.mem_finRange _, rfl⟩
      have hs₂Mem : s₂ ∈ rootSchemas ψ := by
        simp only [rootSchemas, List.mem_flatMap, List.mem_map]
        exact ⟨s₂.template, ht₂Mem, s₂.index, List.mem_finRange _, rfl⟩
      refine ⟨midpointCandidateCore ψ s₁.template s₂.template s₁.index.val s₂.index.val, ?_, ?_⟩
      · simp only [candidateFormulasCore, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_map]
        exact Or.inr ⟨s₁, hs₁Mem, s₂, hs₂Mem, rfl⟩
      · exact (sat_midpointCandidateCore τ i ν hno hrel htp _ _ _ _).mpr
          ⟨a₁, a₂, ha₁, ha₂, r₁, r₂, hr₁, hr₂, hy⟩

theorem noTargetTp_disjoinCore {σ : Vocabulary} {V : Type} (D : Targeting V)
    (xs : List (CoreFormula σ V)) (h : ∀ φ ∈ xs, φ.NoTargetTp D = true) :
    (disjoinCore xs).NoTargetTp D = true := by
  induction xs with
  | nil => simp [disjoinCore, coreFalsum, CoreFormula.NoTargetTp]
  | cons φ rest ih =>
      cases rest with
      | nil => exact h φ (by simp)
      | cons ψ tail =>
          have h1 := h φ (by simp)
          have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
          simp [disjoinCore, CoreFormula.NoTargetTp, h1, h2]

theorem elimOneExR_false_noTargetTp {σ : Vocabulary} {V : Type} (isReal : V → Bool)
    {ψ : CoreFormula σ (Option V)}
    (htp : ψ.NoTargetTp ⟨fun | none => true | some v => isReal v⟩ = true) :
    (elimOneExR false ψ).NoTargetTp ⟨isReal⟩ = true := by
  dsimp only [elimOneExR]
  have htp' : (separateDBWith false (isDistinguished V) ψ).NoTargetTp
      ⟨fun | none => true | some v => isReal v⟩ = true :=
    separateDBWith_preserves_noTargetTp false _ _ ψ htp
  apply noTargetTp_disjoinCore
  intro φ hφ
  simp only [candidateFormulasCore, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_flatMap] at hφ
  rcases hφ with (((rfl | ⟨s, _, rfl⟩) | ⟨s, _, rfl⟩) | ⟨s, _, rfl⟩) | ⟨s₁, _, s₂, _, rfl⟩
  · refine (zeroKit σ).compile_noTargetTp ⟨zeroErasure V⟩
      ⟨fun | none => true | some v => isReal v⟩ ⟨isReal⟩ (fun w hw hdw => ?_) htp'
    cases w with
    | none => simp [zeroKit, zeroErasure, isDistinguished] at hw
    | some v => exact hdw
  · apply bindActiveSlots_noTargetTp
    refine (oneGraphKit σ .root).compile_noTargetTp
      ⟨initialSlotErasure (Fin s.template.slots) V, s.template.rootFormula s.index.val⟩
      ⟨fun | none => true | some v => isReal v⟩
      (Targeting.inlFalse ⟨isReal⟩) (fun w hw hdw => ?_) htp'
    cases w with
    | none => simp [oneGraphKit, initialSlotErasure, isDistinguished] at hw
    | some v => exact hdw
  · apply bindActiveSlots_noTargetTp
    refine (oneGraphKit σ .below).compile_noTargetTp
      ⟨initialSlotErasure (Fin s.template.slots) V, s.template.rootFormula s.index.val⟩
      ⟨fun | none => true | some v => isReal v⟩
      (Targeting.inlFalse ⟨isReal⟩) (fun w hw hdw => ?_) htp'
    cases w with
    | none => simp [oneGraphKit, initialSlotErasure, isDistinguished] at hw
    | some v => exact hdw
  · apply bindActiveSlots_noTargetTp
    refine (oneGraphKit σ .above).compile_noTargetTp
      ⟨initialSlotErasure (Fin s.template.slots) V, s.template.rootFormula s.index.val⟩
      ⟨fun | none => true | some v => isReal v⟩
      (Targeting.inlFalse ⟨isReal⟩) (fun w hw hdw => ?_) htp'
    cases w with
    | none => simp [oneGraphKit, initialSlotErasure, isDistinguished] at hw
    | some v => exact hdw
  · apply bindActiveSlots_noTargetTp
    refine (twoGraphKit σ).compile_noTargetTp
      ⟨initialSlotErasure (Fin (s₁.template.slots + s₂.template.slots)) V,
        shiftSlotPureLeft (k₂ := s₂.template.slots) (s₁.template.rootFormula s₁.index.val),
        shiftSlotPureRight (k₁ := s₁.template.slots) (s₂.template.rootFormula s₂.index.val)⟩
      ⟨fun | none => true | some v => isReal v⟩
      (Targeting.inlFalse ⟨isReal⟩) (fun w hw hdw => ?_) htp'
    cases w with
    | none => simp [twoGraphKit, initialSlotErasure, isDistinguished] at hw
    | some v => exact hdw

/-- Bottom-up compile-time RQC collapse (`fmt.pdf` Theorem 13.19) using Cohen–Hörmander QE. -/
def rqcCollapseCoreWith (sepTp : Bool) {σ : Vocabulary} :
    {V : Type} → CoreFormula σ V → CoreFormula σ V
  | _, .atom a => .atom a
  | _, .rel r xs => .rel r xs
  | _, .tp v => .tp v
  | _, .neg p => .neg (rqcCollapseCoreWith sepTp p)
  | _, .conj p q => .conj (rqcCollapseCoreWith sepTp p) (rqcCollapseCoreWith sepTp q)
  | _, .disj p q => .disj (rqcCollapseCoreWith sepTp p) (rqcCollapseCoreWith sepTp q)
  | _, .prev I p => .prev I (rqcCollapseCoreWith sepTp p)
  | _, .once I p => .once I (rqcCollapseCoreWith sepTp p)
  | _, .since I p q => .since I (rqcCollapseCoreWith sepTp p) (rqcCollapseCoreWith sepTp q)
  | _, .next I p => .next I (rqcCollapseCoreWith sepTp p)
  | _, .eventually I p => .eventually I (rqcCollapseCoreWith sepTp p)
  | _, .until I p q => .until I (rqcCollapseCoreWith sepTp p) (rqcCollapseCoreWith sepTp q)
  | _, .exAdom p => .exAdom (rqcCollapseCoreWith sepTp p)
  | _, .exR p => elimOneExR sepTp (rqcCollapseCoreWith sepTp p)

abbrev rqcCollapseCore {σ : Vocabulary} {V : Type} (p : CoreFormula σ V) : CoreFormula σ V :=
  rqcCollapseCoreWith false p

theorem rqcCollapseCoreWith_noExR (sepTp : Bool) {σ : Vocabulary} :
    ∀ {V : Type} (p : CoreFormula σ V), (rqcCollapseCoreWith sepTp p).NoExR = true
  | _, .atom _ | _, .rel _ _ | _, .tp _ => rfl
  | _, .neg p | _, .prev _ p | _, .once _ p
  | _, .next _ p | _, .eventually _ p | _, .exAdom p =>
      rqcCollapseCoreWith_noExR sepTp p
  | _, .conj p q | _, .disj p q | _, .since _ p q | _, .until _ p q => by
      simp [rqcCollapseCoreWith, CoreFormula.NoExR,
        rqcCollapseCoreWith_noExR sepTp p, rqcCollapseCoreWith_noExR sepTp q]
  | _, .exR p => elimOneExR_noExR sepTp (rqcCollapseCoreWith sepTp p)

theorem rqcCollapseCore_noExR {σ : Vocabulary} {V : Type} (p : CoreFormula σ V) :
    (rqcCollapseCore p).NoExR = true :=
  rqcCollapseCoreWith_noExR false p

theorem rqcCollapseCore_sound_aux {σ : Vocabulary} (τ : IndexedTrace σ) :
    ∀ {V : Type} (isReal : V → Bool) (p : CoreFormula σ V),
      p.NoBoundRealTpAux isReal = true →
      (rqcCollapseCore p).NoTargetTp ⟨isReal⟩ = true ∧
      ∀ (i : Fin τ.len) (ν : V → ℝ), (rqcCollapseCore p).sat τ i ν ↔ p.sat τ i ν := by
  intro V isReal p hp
  induction p with
  | atom _ | rel _ _ =>
      exact ⟨rfl, fun _ _ => Iff.rfl⟩
  | tp v =>
      exact ⟨hp, fun _ _ => Iff.rfl⟩
  | neg p ih =>
      obtain ⟨htp, hsat⟩ := ih isReal hp
      exact ⟨htp, fun i ν => not_congr (hsat i ν)⟩
  | conj p q ihp ihq =>
      simp only [CoreFormula.NoBoundRealTpAux, Bool.and_eq_true] at hp
      obtain ⟨htpp, hsatp⟩ := ihp isReal hp.1
      obtain ⟨htpq, hsatq⟩ := ihq isReal hp.2
      exact ⟨by simp [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.NoTargetTp, htpp, htpq],
        fun i ν => and_congr (hsatp i ν) (hsatq i ν)⟩
  | disj p q ihp ihq =>
      simp only [CoreFormula.NoBoundRealTpAux, Bool.and_eq_true] at hp
      obtain ⟨htpp, hsatp⟩ := ihp isReal hp.1
      obtain ⟨htpq, hsatq⟩ := ihq isReal hp.2
      exact ⟨by simp [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.NoTargetTp, htpp, htpq],
        fun i ν => or_congr (hsatp i ν) (hsatq i ν)⟩
  | prev I p ih =>
      obtain ⟨htp, hsat⟩ := ih isReal hp
      refine ⟨htp, fun i ν => ?_⟩
      simp only [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (hsat _ ν)
  | once I p ih =>
      obtain ⟨htp, hsat⟩ := ih isReal hp
      refine ⟨htp, fun i ν => ?_⟩
      simp only [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (hsat j ν))
  | since I p q ihp ihq =>
      simp only [CoreFormula.NoBoundRealTpAux, Bool.and_eq_true] at hp
      obtain ⟨htpp, hsatp⟩ := ihp isReal hp.1
      obtain ⟨htpq, hsatq⟩ := ihq isReal hp.2
      refine ⟨by simp [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.NoTargetTp, htpp, htpq],
        fun i ν => ?_⟩
      simp only [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (hsatq j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => hsatp k ν
  | next I p ih =>
      obtain ⟨htp, hsat⟩ := ih isReal hp
      refine ⟨htp, fun i ν => ?_⟩
      simp only [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (hsat _ ν)
  | eventually I p ih =>
      obtain ⟨htp, hsat⟩ := ih isReal hp
      refine ⟨htp, fun i ν => ?_⟩
      simp only [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (hsat j ν))
  | «until» I p q ihp ihq =>
      simp only [CoreFormula.NoBoundRealTpAux, Bool.and_eq_true] at hp
      obtain ⟨htpp, hsatp⟩ := ihp isReal hp.1
      obtain ⟨htpq, hsatq⟩ := ihq isReal hp.2
      refine ⟨by simp [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.NoTargetTp, htpp, htpq],
        fun i ν => ?_⟩
      simp only [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (hsatq j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => hsatp k ν
  | exAdom p ih =>
      obtain ⟨htp, hsat⟩ := ih (fun | none => false | some w => isReal w) hp
      refine ⟨htp, fun i ν => ?_⟩
      simp only [rqcCollapseCore, rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun a => and_congr Iff.rfl (hsat i (RV.extend ν a))
  | exR p ih =>
      obtain ⟨htpInner, hsatInner⟩ := ih (fun | none => true | some w => isReal w) hp
      refine ⟨elimOneExR_false_noTargetTp isReal htpInner, fun i ν => ?_⟩
      dsimp only [rqcCollapseCore, rqcCollapseCoreWith, elimOneExR]
      have hno : (separateDBWith false (isDistinguished _) (rqcCollapseCoreWith false p)).NoExR = true :=
        separateDBWith_noExR false _ _ (rqcCollapseCoreWith_noExR false p)
      have hrel := separateDBWith_noTargetRel false (isDistinguished _) (rqcCollapseCoreWith false p)
      have htpSep : (separateDBWith false (isDistinguished _) (rqcCollapseCoreWith false p)).NoTargetTp
          (isDistinguished _) = true := by
        refine ContextualKit.noTargetTp_mono ⟨fun | none => true | some w => isReal w⟩
          (isDistinguished _) (fun w hw => ?_) _ (separateDBWith_preserves_noTargetTp false _ _ _ htpInner)
        cases w with
        | none => rfl
        | some _ => simp [isDistinguished] at hw
      rw [sat_elimOneExR_inner τ i ν hno hrel htpSep]
      simp only [CoreFormula.sat]
      exact exists_congr fun x =>
        (separateDBWith_false_sound τ (isDistinguished _) _ i (RV.extend ν x)).trans
          (hsatInner i (RV.extend ν x))

theorem rqcCollapseCore_sound {σ : Vocabulary} {V : Type} (p : CoreFormula σ V)
    (hp : p.NoBoundRealTp = true) (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ) :
    (rqcCollapseCore p).sat τ i ν ↔ p.sat τ i ν :=
  (rqcCollapseCore_sound_aux τ (fun _ => false) p hp).2 i ν

theorem rqcCollapseCoreWith_sound_timesInAdom {σ : Vocabulary} (τ : IndexedTrace σ)
    (ht : TimesInDataDomain τ) :
    ∀ {V : Type} (p : CoreFormula σ V) (i : Fin τ.len) (ν : V → ℝ),
      (rqcCollapseCoreWith true p).sat τ i ν ↔ p.sat τ i ν := by
  intro V p
  induction p with
  | atom _ | rel _ _ | tp _ => intro _ _; rfl
  | neg p ih => intro i ν; exact not_congr (ih i ν)
  | conj p q ihp ihq => intro i ν; exact and_congr (ihp i ν) (ihq i ν)
  | disj p q ihp ihq => intro i ν; exact or_congr (ihp i ν) (ihq i ν)
  | prev I p ih =>
      intro i ν
      simp only [rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (ih _ ν)
  | once I p ih =>
      intro i ν
      simp only [rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (ih j ν))
  | since I p q ihp ihq =>
      intro i ν
      simp only [rqcCollapseCoreWith, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ihq j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ihp k ν
  | next I p ih =>
      intro i ν
      simp only [rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (ih _ ν)
  | eventually I p ih =>
      intro i ν
      simp only [rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (ih j ν))
  | «until» I p q ihp ihq =>
      intro i ν
      simp only [rqcCollapseCoreWith, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ihq j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ihp k ν
  | exAdom p ih =>
      intro i ν
      simp only [rqcCollapseCoreWith, CoreFormula.sat]
      exact exists_congr fun a => and_congr Iff.rfl (ih i (RV.extend ν a))
  | exR p ih =>
      intro i ν
      dsimp only [rqcCollapseCoreWith, elimOneExR]
      have hno : (separateDBWith true (isDistinguished _) (rqcCollapseCoreWith true p)).NoExR = true :=
        separateDBWith_noExR true _ _ (rqcCollapseCoreWith_noExR true p)
      have hrel := separateDBWith_noTargetRel true (isDistinguished _) (rqcCollapseCoreWith true p)
      have htp := separateDBWith_noTargetTp_of_true (isDistinguished _) (rqcCollapseCoreWith true p)
      rw [sat_elimOneExR_inner τ i ν hno hrel htp]
      simp only [CoreFormula.sat]
      exact exists_congr fun x =>
        (separateDBWith_true_sound τ ht (isDistinguished _) _ i (RV.extend ν x)).trans (ih i (RV.extend ν x))

/-! ## Bounded-Horizon Executable Two-Sided Temporal NRA Compiler (`compileNRA`) -/

inductive NraProgram (σ : Vocabulary) : Type → Type 1 where
  | pureQF {V : Type} : QFPolyFormula V → NraProgram σ V
  | rel {V : Type} : (r : σ.Rel) → (Fin (σ.arity r) → V) → NraProgram σ V
  | tp {V : Type} : V → NraProgram σ V
  | neg {V : Type} : NraProgram σ V → NraProgram σ V
  | conj {V : Type} : NraProgram σ V → NraProgram σ V → NraProgram σ V
  | disj {V : Type} : NraProgram σ V → NraProgram σ V → NraProgram σ V
  | exAdom {V : Type} : NraProgram σ (Option V) → NraProgram σ V
  | exR {V : Type} : NraProgram σ (Option V) → NraProgram σ V
  | prev {V : Type} : Interval → NraProgram σ V → NraProgram σ V
  | once {V : Type} : Interval → NraProgram σ V → NraProgram σ V
  | since {V : Type} : Interval → NraProgram σ V → NraProgram σ V → NraProgram σ V
  | next {V : Type} : Interval → NraProgram σ V → NraProgram σ V
  | eventually {V : Type} : Interval → NraProgram σ V → NraProgram σ V
  | until {V : Type} : Interval → NraProgram σ V → NraProgram σ V → NraProgram σ V

def NraProgram.smartNeg {σ : Vocabulary} {V : Type} : NraProgram σ V → NraProgram σ V
  | .pureQF p => .pureQF (.neg p)
  | p => .neg p

def NraProgram.smartConj {σ : Vocabulary} {V : Type} :
    NraProgram σ V → NraProgram σ V → NraProgram σ V
  | .pureQF p, .pureQF q => .pureQF (.conj p q)
  | p, q => .conj p q

def NraProgram.smartDisj {σ : Vocabulary} {V : Type} :
    NraProgram σ V → NraProgram σ V → NraProgram σ V
  | .pureQF p, .pureQF q => .pureQF (.disj p q)
  | p, q => .disj p q

def NraProgram.smartExR {σ : Vocabulary} {V : Type} :
    NraProgram σ (Option V) → NraProgram σ V
  | .pureQF p => .pureQF (QFPolyFormula.symbolicElimNra1 p)
  | p => .exR p

def compileNraProgram {σ : Vocabulary} : {V : Type} → CoreFormula σ V → NraProgram σ V
  | _, .atom a => .pureQF (.atom a)
  | _, .rel r xs => .rel r xs
  | _, .tp v => .tp v
  | _, .neg p => (compileNraProgram p).smartNeg
  | _, .conj p q => (compileNraProgram p).smartConj (compileNraProgram q)
  | _, .disj p q => (compileNraProgram p).smartDisj (compileNraProgram q)
  | _, .prev I p => .prev I (compileNraProgram p)
  | _, .once I p => .once I (compileNraProgram p)
  | _, .since I p q => .since I (compileNraProgram p) (compileNraProgram q)
  | _, .next I p => .next I (compileNraProgram p)
  | _, .eventually I p => .eventually I (compileNraProgram p)
  | _, .until I p q => .until I (compileNraProgram p) (compileNraProgram q)
  | _, .exAdom p => .exAdom (compileNraProgram p)
  | _, .exR p => (compileNraProgram p).smartExR

def NraProgram.sat {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len) :
    {V : Type} → (V → ℝ) → NraProgram σ V → Prop
  | _, ν, .pureQF p => p.sat ν
  | _, ν, .rel r xs => τ.Holds i r (fun k => ν (xs k))
  | _, ν, .tp v => ((τ.baseIdx + i.val : Nat) : ℝ) = ν v
  | _, ν, .neg p => ¬ p.sat τ i ν
  | _, ν, .conj p q => p.sat τ i ν ∧ q.sat τ i ν
  | _, ν, .disj p q => p.sat τ i ν ∨ q.sat τ i ν
  | _, ν, .exAdom p => ∃ a : ℝ, a ∈ τ.dataDomain ∧ p.sat τ i (RV.extend ν a)
  | _, ν, .exR p => ∃ a : ℝ, p.sat τ i (RV.extend ν a)
  | _, ν, .prev I p =>
      ∃ _h : 0 < i.val,
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ p.sat τ j ν
  | _, ν, .once I p =>
      ∃ j : Fin τ.len, j ≤ i ∧ I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ p.sat τ j ν
  | _, ν, .since I p q =>
      ∃ j : Fin τ.len, j ≤ i ∧ I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ q.sat τ j ν ∧
        ∀ k : Fin τ.len, j < k → k ≤ i → p.sat τ k ν
  | _, ν, .next I p =>
      ∃ h : i.val + 1 < τ.len,
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ p.sat τ j ν
  | _, ν, .eventually I p =>
      ∃ j : Fin τ.len, i ≤ j ∧ I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ p.sat τ j ν
  | _, ν, .until I p q =>
      ∃ j : Fin τ.len, i ≤ j ∧ I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ q.sat τ j ν ∧
        ∀ k : Fin τ.len, i ≤ k → k < j → p.sat τ k ν

theorem compileNraProgram_sat {σ : Vocabulary} (τ : IndexedTrace σ) :
    ∀ {V : Type} (p : CoreFormula σ V) (i : Fin τ.len) (ν : V → ℝ),
      (compileNraProgram p).sat τ i ν ↔ p.sat τ i ν := by
  intro V p
  induction p with
  | atom _ | rel _ _ | tp _ => intro _ _; rfl
  | neg p ih =>
      intro i ν
      have hih := ih i ν
      cases hc : compileNraProgram p <;>
        simp only [compileNraProgram, hc, NraProgram.smartNeg, NraProgram.sat,
          QFPolyFormula.sat, CoreFormula.sat] at hih ⊢ <;>
        exact not_congr hih
  | conj p q ihp ihq =>
      intro i ν
      have hp := ihp i ν
      have hq := ihq i ν
      cases hcp : compileNraProgram p <;> cases hcq : compileNraProgram q <;>
        simp only [compileNraProgram, hcp, hcq, NraProgram.smartConj, NraProgram.sat,
          QFPolyFormula.sat, CoreFormula.sat] at hp hq ⊢ <;>
        exact and_congr hp hq
  | disj p q ihp ihq =>
      intro i ν
      have hp := ihp i ν
      have hq := ihq i ν
      cases hcp : compileNraProgram p <;> cases hcq : compileNraProgram q <;>
        simp only [compileNraProgram, hcp, hcq, NraProgram.smartDisj, NraProgram.sat,
          QFPolyFormula.sat, CoreFormula.sat] at hp hq ⊢ <;>
        exact or_congr hp hq
  | prev I p ih =>
      intro i ν
      simp only [compileNraProgram, NraProgram.sat, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (ih _ ν)
  | once I p ih =>
      intro i ν
      simp only [compileNraProgram, NraProgram.sat, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (ih j ν))
  | since I p q ihp ihq =>
      intro i ν
      simp only [compileNraProgram, NraProgram.sat, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ihq j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ihp k ν
  | next I p ih =>
      intro i ν
      simp only [compileNraProgram, NraProgram.sat, CoreFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (ih _ ν)
  | eventually I p ih =>
      intro i ν
      simp only [compileNraProgram, NraProgram.sat, CoreFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (ih j ν))
  | «until» I p q ihp ihq =>
      intro i ν
      simp only [compileNraProgram, NraProgram.sat, CoreFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ihq j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ihp k ν
  | exAdom p ih =>
      intro i ν
      simp only [compileNraProgram, NraProgram.sat, CoreFormula.sat]
      exact exists_congr fun a => and_congr Iff.rfl (ih i (RV.extend ν a))
  | exR p ih =>
      intro i ν
      cases hc : compileNraProgram p with
      | pureQF q =>
          simp only [compileNraProgram, hc, NraProgram.smartExR, NraProgram.sat,
            QFPolyFormula.symbolicElimNra1_sound, CoreFormula.sat]
          refine exists_congr fun z => ?_
          have ihz := ih i (RV.extend ν z)
          rwa [hc, NraProgram.sat] at ihz
      | _ =>
          simp only [compileNraProgram, hc, NraProgram.smartExR, NraProgram.sat, CoreFormula.sat]
          refine exists_congr fun z => ?_
          have ihz := ih i (RV.extend ν z)
          rwa [hc] at ihz

structure NraCTRAPlan (σ : Vocabulary) (V : Type) where
  body : NraProgram σ V
  past : ℚ
  future : ℚ
  pastNonnegative : 0 ≤ past
  futureNonnegative : 0 ≤ future

def compileNRA {σ : Vocabulary} {V : Type} (p : CoreFormula σ V) :
    Except CompileError (NraCTRAPlan σ V) :=
  if !wellFormedQ p then .error .malformedInterval
  else if !guardedAdomQ p then .error .unguardedAdom
  else
    match horizon p with
    | (some dm, some dp) =>
        if h : 0 ≤ dm ∧ 0 ≤ dp then
          .ok ⟨compileNraProgram p, dm, dp, h.1, h.2⟩
        else .error .malformedInterval
    | _ => .error .unboundedHorizon

def splitOptSum {V R : Type} : Sum (Option V) R → Option (Sum V R)
  | .inl none => none
  | .inl (some v) => some (.inl v)
  | .inr r => some (.inr r)

theorem extend_splitOptSum {V : Type} (ν : V → ℝ) (z : ℝ) :
    (fun x => RV.extend (Sum.elim ν id) z (splitOptSum x)) = Sum.elim (RV.extend ν z) id := by
  funext x
  cases x with
  | inl o => cases o <;> rfl
  | inr _ => rfl

open Classical in
noncomputable def instantiateNraProgram {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len) :
    {V : Type} → NraProgram σ V → QFPolyFormula (Sum V ℝ)
  | _, .pureQF q => q.rename Sum.inl
  | _, .rel r xs =>
      QFPolyFormula.orAll ((τ.snapshot i r).toList.map fun tup =>
        QFPolyFormula.andAll ((List.finRange (σ.arity r)).map fun k =>
          .atom (.eq (.var (.inl (xs k))) (.var (.inr (tup k))))))
  | _, .tp v => .atom (.eq (.var (.inl v)) (.const ((τ.baseIdx + i.val : Nat) : ℚ)))
  | _, .neg p => .neg (instantiateNraProgram τ i p)
  | _, .conj p q => .conj (instantiateNraProgram τ i p) (instantiateNraProgram τ i q)
  | _, .disj p q => .disj (instantiateNraProgram τ i p) (instantiateNraProgram τ i q)
  | _, .exAdom p =>
      QFPolyFormula.orAll (τ.dataDomain.toList.map fun a =>
        (instantiateNraProgram τ i p).substitute fun
        | .inl none => .var (.inr a)
        | .inl (some v) => .var (.inl v)
        | .inr r => .var (.inr r))
  | _, .exR p =>
      QFPolyFormula.symbolicElimNra1 ((instantiateNraProgram τ i p).rename splitOptSum)
  | _, .prev I p =>
      if _h : 0 < i.val then
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        if I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) then instantiateNraProgram τ j p
        else .falsum
      else .falsum
  | _, .once I p =>
      QFPolyFormula.orAll ((List.finRange τ.len).filterMap fun j =>
        if j ≤ i ∧ I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) then
          some (instantiateNraProgram τ j p)
        else none)
  | _, .since I p q =>
      QFPolyFormula.orAll ((List.finRange τ.len).filterMap fun j =>
        if j ≤ i ∧ I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) then
          some (.conj (instantiateNraProgram τ j q)
            (QFPolyFormula.andAll ((List.finRange τ.len).filterMap fun k =>
              if j < k ∧ k ≤ i then some (instantiateNraProgram τ k p) else none)))
        else none)
  | _, .next I p =>
      if h : i.val + 1 < τ.len then
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        if I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) then instantiateNraProgram τ j p
        else .falsum
      else .falsum
  | _, .eventually I p =>
      QFPolyFormula.orAll ((List.finRange τ.len).filterMap fun j =>
        if i ≤ j ∧ I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) then
          some (instantiateNraProgram τ j p)
        else none)
  | _, .until I p q =>
      QFPolyFormula.orAll ((List.finRange τ.len).filterMap fun j =>
        if i ≤ j ∧ I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) then
          some (.conj (instantiateNraProgram τ j q)
            (QFPolyFormula.andAll ((List.finRange τ.len).filterMap fun k =>
              if i ≤ k ∧ k < j then some (instantiateNraProgram τ k p) else none)))
        else none)

private theorem mem_filterMap_ite_some {α β : Type} (l : List α) (p : α → Bool)
    (f : α → β) (y : β) :
    y ∈ l.filterMap (fun a => if p a then some (f a) else none) ↔
      ∃ a ∈ l, p a = true ∧ f a = y := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hfa⟩
    by_cases hp : p a = true
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hfa
      exact ⟨a, ha, hp, hfa⟩
    · simp [hp] at hfa
  · rintro ⟨a, ha, hp, rfl⟩
    exact ⟨a, ha, by simp [hp]⟩

private theorem mem_filterMap_ite_prop {α β : Type} (l : List α) (P : α → Prop)
    [DecidablePred P] (f : α → β) (y : β) :
    y ∈ l.filterMap (fun a => if P a then some (f a) else none) ↔
      ∃ a ∈ l, P a ∧ f a = y := by
  simp

theorem instantiateNraProgram_sat {σ : Vocabulary} (τ : IndexedTrace σ) :
    ∀ {V : Type} (prog : NraProgram σ V) (i : Fin τ.len) (ν : V → ℝ),
      (instantiateNraProgram τ i prog).sat (Sum.elim ν id) ↔ prog.sat τ i ν := by
  intro V prog
  induction prog with
  | pureQF q =>
      intro i ν
      simp [instantiateNraProgram, NraProgram.sat, QFPolyFormula.sat_rename]
  | rel r xs =>
      intro i ν
      simp only [instantiateNraProgram, NraProgram.sat, IndexedTrace.Holds,
        QFPolyFormula.sat_orAll, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨_, ⟨tup, htup, rfl⟩, hAnd⟩
        simp only [QFPolyFormula.sat_andAll, List.mem_map, List.mem_finRange, true_and,
          forall_exists_index, forall_apply_eq_imp_iff, QFPolyFormula.sat,
          RV.ArithAtom.eval, RV.Poly.eval, Sum.elim_inl, Sum.elim_inr, id_eq] at hAnd
        have hfun : tup = fun k => ν (xs k) := funext fun k => (hAnd k).symm
        rwa [← hfun]
      · intro htup
        refine ⟨_, ⟨fun k => ν (xs k), htup, rfl⟩, ?_⟩
        simp [QFPolyFormula.sat_andAll, QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval]
  | tp v =>
      intro i ν
      simp [instantiateNraProgram, NraProgram.sat, QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval,
        eq_comm]
  | neg p ih =>
      intro i ν
      exact not_congr (ih i ν)
  | conj p q ihp ihq =>
      intro i ν
      exact and_congr (ihp i ν) (ihq i ν)
  | disj p q ihp ihq =>
      intro i ν
      exact or_congr (ihp i ν) (ihq i ν)
  | exAdom p ih =>
      intro i ν
      simp only [instantiateNraProgram, NraProgram.sat, QFPolyFormula.sat_orAll, List.mem_map,
        Finset.mem_toList]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hs⟩
        rw [QFPolyFormula.sat_substitute] at hs
        have hs' : (instantiateNraProgram τ i p).sat (Sum.elim (RV.extend ν a) id) :=
          (congrArg (fun f => QFPolyFormula.sat f (instantiateNraProgram τ i p)) (by
            funext x
            cases x with
            | inl o => cases o <;> simp [RV.Poly.eval, RV.extend]
            | inr _ => simp [RV.Poly.eval])).mp hs
        exact ⟨a, ha, (ih i (RV.extend ν a)).mp hs'⟩
      · rintro ⟨a, ha, hs⟩
        refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
        rw [QFPolyFormula.sat_substitute]
        have hs' : (instantiateNraProgram τ i p).sat (Sum.elim (RV.extend ν a) id) :=
          (ih i (RV.extend ν a)).mpr hs
        exact (congrArg (fun f => QFPolyFormula.sat f (instantiateNraProgram τ i p)) (by
          funext x
          cases x with
          | inl o => cases o <;> simp [RV.Poly.eval, RV.extend]
          | inr _ => simp [RV.Poly.eval])).mpr hs'
  | exR p ih =>
      intro i ν
      simp only [instantiateNraProgram, NraProgram.sat, QFPolyFormula.symbolicElimNra1_sound,
        QFPolyFormula.sat_rename, extend_splitOptSum]
      exact exists_congr fun z => ih i (RV.extend ν z)
  | prev I p ih =>
      intro i ν
      dsimp only [instantiateNraProgram, NraProgram.sat]
      split
      · next hlt =>
        split
        · next hc =>
          rw [ih _ ν]
          exact ⟨fun hs => ⟨hlt, hc, hs⟩, fun ⟨_, _, hs⟩ => hs⟩
        · next hnc =>
          simp only [QFPolyFormula.sat_falsum, false_iff]
          rintro ⟨_, hc, _⟩
          exact hnc hc
      · next hnlt =>
        simp only [QFPolyFormula.sat_falsum, false_iff]
        rintro ⟨hlt, _⟩
        exact hnlt hlt
  | once I p ih =>
      intro i ν
      simp only [instantiateNraProgram, NraProgram.sat, QFPolyFormula.sat_orAll,
        mem_filterMap_ite_prop, List.mem_finRange, true_and]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, hs⟩
        exact ⟨j, hj.1, hj.2, (ih j ν).mp hs⟩
      · rintro ⟨j, hle, hI, hs⟩
        exact ⟨instantiateNraProgram τ j p, ⟨j, ⟨hle, hI⟩, rfl⟩, (ih j ν).mpr hs⟩
  | since I p q ihp ihq =>
      intro i ν
      simp only [instantiateNraProgram, NraProgram.sat, QFPolyFormula.sat_orAll,
        mem_filterMap_ite_prop, List.mem_finRange, true_and]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, hq, hp⟩
        refine ⟨j, hj.1, hj.2, (ihq j ν).mp hq, fun k hk1 hk2 => ?_⟩
        simp only [QFPolyFormula.sat_andAll, mem_filterMap_ite_prop, List.mem_finRange,
          true_and] at hp
        exact (ihp k ν).mp (hp _ ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · rintro ⟨j, hle, hI, hq, hp⟩
        refine ⟨_, ⟨j, ⟨hle, hI⟩, rfl⟩, (ihq j ν).mpr hq, ?_⟩
        simp only [QFPolyFormula.sat_andAll, mem_filterMap_ite_prop, List.mem_finRange, true_and]
        rintro _ ⟨k, hk, rfl⟩
        exact (ihp k ν).mpr (hp k hk.1 hk.2)
  | next I p ih =>
      intro i ν
      dsimp only [instantiateNraProgram, NraProgram.sat]
      split
      · next hlt =>
        split
        · next hc =>
          rw [ih _ ν]
          exact ⟨fun hs => ⟨hlt, hc, hs⟩, fun ⟨_, _, hs⟩ => hs⟩
        · next hnc =>
          simp only [QFPolyFormula.sat_falsum, false_iff]
          rintro ⟨_, hc, _⟩
          exact hnc hc
      · next hnlt =>
        simp only [QFPolyFormula.sat_falsum, false_iff]
        rintro ⟨hlt, _⟩
        exact hnlt hlt
  | eventually I p ih =>
      intro i ν
      simp only [instantiateNraProgram, NraProgram.sat, QFPolyFormula.sat_orAll,
        mem_filterMap_ite_prop, List.mem_finRange, true_and]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, hs⟩
        exact ⟨j, hj.1, hj.2, (ih j ν).mp hs⟩
      · rintro ⟨j, hle, hI, hs⟩
        exact ⟨instantiateNraProgram τ j p, ⟨j, ⟨hle, hI⟩, rfl⟩, (ih j ν).mpr hs⟩
  | «until» I p q ihp ihq =>
      intro i ν
      simp only [instantiateNraProgram, NraProgram.sat, QFPolyFormula.sat_orAll,
        mem_filterMap_ite_prop, List.mem_finRange, true_and]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, hq, hp⟩
        refine ⟨j, hj.1, hj.2, (ihq j ν).mp hq, fun k hk1 hk2 => ?_⟩
        simp only [QFPolyFormula.sat_andAll, mem_filterMap_ite_prop, List.mem_finRange,
          true_and] at hp
        exact (ihp k ν).mp (hp _ ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · rintro ⟨j, hle, hI, hq, hp⟩
        refine ⟨_, ⟨j, ⟨hle, hI⟩, rfl⟩, (ihq j ν).mpr hq, ?_⟩
        simp only [QFPolyFormula.sat_andAll, mem_filterMap_ite_prop, List.mem_finRange, true_and]
        rintro _ ⟨k, hk, rfl⟩
        exact (ihp k ν).mpr (hp k hk.1 hk.2)

noncomputable def evalNraPlan {σ : Vocabulary} {V : Type} (plan : NraCTRAPlan σ V)
    (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ) : Bool :=
  let w := sliceTrace τ i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := sliceIndex τ i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  (instantiateNraProgram w j plan.body).evalBool (Sum.elim ν id)

theorem compileNRA_sound {σ : Vocabulary} {V : Type} (p : CoreFormula σ V)
    (plan : NraCTRAPlan σ V) (h : compileNRA p = .ok plan) :
    ∀ (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ),
      evalNraPlan plan τ i ν = true ↔ CoreFormula.sat τ i ν p := by
  classical
  have hsucc : wellFormedQ p = true ∧ guardedAdomQ p = true ∧
      horizon p = (some plan.past, some plan.future) ∧ compileNraProgram p = plan.body := by
    unfold compileNRA at h
    split at h
    · contradiction
    · rename_i hw
      split at h
      · contradiction
      · rename_i hg
        split at h
        · rename_i dm dp hh
          split at h
          · cases h
            exact ⟨by simpa using hw, by simpa using hg, hh, rfl⟩
          · contradiction
        · contradiction
  obtain ⟨hw, hg, hh, hbody⟩ := hsucc
  intro τ i ν
  have hloc := horizon_locality τ i p ν ((wellFormedQ_iff p).mp hw)
    ((guardedAdomQ_iff p).mp hg) hh plan.pastNonnegative plan.futureNonnegative
  let w := sliceTrace τ i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := sliceIndex τ i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  rw [evalNraPlan, QFPolyFormula.evalBool_iff, instantiateNraProgram_sat, ← hbody,
    compileNraProgram_sat]
  exact hloc.symm

/-- Computable rational trace instantiation (no classical `ℝ` conversion needed). -/
def instantiateNraProgramQ {σ : Vocabulary} (τ : RationalIndexedTrace σ) (i : Fin τ.len) :
    {V : Type} → NraProgram σ V → QFPolyFormula V
  | _, .pureQF q => q
  | _, .rel r xs =>
      QFPolyFormula.orAll ((τ.snapshot i r).map fun tup =>
        QFPolyFormula.andAll ((List.finRange (σ.arity r)).map fun k =>
          .atom (.eq (.var (xs k)) (.const (tup k)))))
  | _, .tp v => .atom (.eq (.var v) (.const ((τ.baseIdx + i.val : Nat) : ℚ)))
  | _, .neg p => .neg (instantiateNraProgramQ τ i p)
  | _, .conj p q => .conj (instantiateNraProgramQ τ i p) (instantiateNraProgramQ τ i q)
  | _, .disj p q => .disj (instantiateNraProgramQ τ i p) (instantiateNraProgramQ τ i q)
  | _, .exAdom p =>
      QFPolyFormula.orAll (τ.dataValues.map fun a =>
        (instantiateNraProgramQ τ i p).substitute fun
        | none => .const a
        | some v => .var v)
  | _, .exR p => QFPolyFormula.symbolicElimNra1 (instantiateNraProgramQ τ i p)
  | _, .prev I p =>
      if _h : 0 < i.val then
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        if containsQ I (τ.ts i - τ.ts j) then instantiateNraProgramQ τ j p else .falsum
      else .falsum
  | _, .once I p =>
      QFPolyFormula.orAll ((List.finRange τ.len).filterMap fun j =>
        if decide (j ≤ i) && containsQ I (τ.ts i - τ.ts j) then
          some (instantiateNraProgramQ τ j p)
        else none)
  | _, .since I p q =>
      QFPolyFormula.orAll ((List.finRange τ.len).filterMap fun j =>
        if decide (j ≤ i) && containsQ I (τ.ts i - τ.ts j) then
          some (.conj (instantiateNraProgramQ τ j q)
            (QFPolyFormula.andAll ((List.finRange τ.len).filterMap fun k =>
              if decide (j < k ∧ k ≤ i) then some (instantiateNraProgramQ τ k p) else none)))
        else none)
  | _, .next I p =>
      if h : i.val + 1 < τ.len then
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        if containsQ I (τ.ts j - τ.ts i) then instantiateNraProgramQ τ j p else .falsum
      else .falsum
  | _, .eventually I p =>
      QFPolyFormula.orAll ((List.finRange τ.len).filterMap fun j =>
        if decide (i ≤ j) && containsQ I (τ.ts j - τ.ts i) then
          some (instantiateNraProgramQ τ j p)
        else none)
  | _, .until I p q =>
      QFPolyFormula.orAll ((List.finRange τ.len).filterMap fun j =>
        if decide (i ≤ j) && containsQ I (τ.ts j - τ.ts i) then
          some (.conj (instantiateNraProgramQ τ j q)
            (QFPolyFormula.andAll ((List.finRange τ.len).filterMap fun k =>
              if decide (i ≤ k ∧ k < j) then some (instantiateNraProgramQ τ k p) else none)))
        else none)

theorem instantiateNraProgramQ_sat {σ : Vocabulary} (τ : RationalIndexedTrace σ) :
    ∀ {V : Type} (prog : NraProgram σ V) (i : Fin τ.len) (ν : V → ℝ),
      (instantiateNraProgramQ τ i prog).sat ν ↔ prog.sat τ.toIndexedTrace i ν := by
  intro V prog
  induction prog with
  | pureQF _ => intro _ _; rfl
  | rel r xs =>
      intro i ν
      simp only [instantiateNraProgramQ, NraProgram.sat, IndexedTrace.Holds,
        QFPolyFormula.sat_orAll, List.mem_map]
      constructor
      · rintro ⟨_, ⟨tup, htup, rfl⟩, hAnd⟩
        simp only [QFPolyFormula.sat_andAll, List.mem_map, List.mem_finRange, true_and,
          forall_exists_index, forall_apply_eq_imp_iff, QFPolyFormula.sat,
          RV.ArithAtom.eval, RV.Poly.eval] at hAnd
        have hfun : (fun k => (tup k : ℝ)) = fun k => ν (xs k) := funext fun k => (hAnd k).symm
        rw [← hfun]
        exact (RationalIndexedTrace.mem_toIndexedTrace_snapshot τ i r tup).mpr htup
      · intro htupR
        change (fun k => ν (xs k)) ∈ (τ.toIndexedTrace.snapshot i r) at htupR
        have hmem : ∃ tup ∈ τ.snapshot i r, (fun k => (tup k : ℝ)) = fun k => ν (xs k) := by
          simpa [RationalIndexedTrace.toIndexedTrace] using htupR
        obtain ⟨tup, htup, hfun⟩ := hmem
        refine ⟨_, ⟨tup, htup, rfl⟩, ?_⟩
        simp only [QFPolyFormula.sat_andAll, List.mem_map, List.mem_finRange, true_and,
          forall_exists_index, forall_apply_eq_imp_iff, QFPolyFormula.sat,
          RV.ArithAtom.eval, RV.Poly.eval]
        intro k
        exact (congrFun hfun k).symm
  | tp v =>
      intro i ν
      simp [instantiateNraProgramQ, NraProgram.sat, RationalIndexedTrace.toIndexedTrace,
        QFPolyFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, eq_comm]
  | neg p ih => intro i ν; exact not_congr (ih i ν)
  | conj p q ihp ihq => intro i ν; exact and_congr (ihp i ν) (ihq i ν)
  | disj p q ihp ihq => intro i ν; exact or_congr (ihp i ν) (ihq i ν)
  | exAdom p ih =>
      intro i ν
      simp only [instantiateNraProgramQ, NraProgram.sat, QFPolyFormula.sat_orAll, List.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hs⟩
        rw [QFPolyFormula.sat_substitute] at hs
        have hs' : (instantiateNraProgramQ τ i p).sat (RV.extend ν (a : ℝ)) :=
          (congrArg (fun f => QFPolyFormula.sat f (instantiateNraProgramQ τ i p)) (by
            funext o; cases o <;> simp [RV.Poly.eval, RV.extend])).mp hs
        exact ⟨a, (τ.dataDomain_mem_iff a).mpr ha, (ih i (RV.extend ν (a : ℝ))).mp hs'⟩
      · rintro ⟨a, ha, hs⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((τ.mem_dataValuesReal a).mpr ha)
        refine ⟨_, ⟨q, hq, rfl⟩, ?_⟩
        rw [QFPolyFormula.sat_substitute]
        have hs' : (instantiateNraProgramQ τ i p).sat (RV.extend ν (q : ℝ)) :=
          (ih i (RV.extend ν (q : ℝ))).mpr hs
        exact (congrArg (fun f => QFPolyFormula.sat f (instantiateNraProgramQ τ i p)) (by
          funext o; cases o <;> simp [RV.Poly.eval, RV.extend])).mpr hs'
  | exR p ih =>
      intro i ν
      simp only [instantiateNraProgramQ, NraProgram.sat, QFPolyFormula.symbolicElimNra1_sound]
      exact exists_congr fun z => ih i (RV.extend ν z)
  | prev I p ih =>
      intro i ν
      dsimp only [instantiateNraProgramQ, NraProgram.sat]
      simp only [RationalIndexedTrace.toIndexedTrace_ts, ← Rat.cast_sub, ← containsQ_iff]
      split
      · next hlt =>
        split
        · next hc =>
          rw [ih _ ν]
          exact ⟨fun hs => ⟨hlt, hc, hs⟩, fun ⟨_, _, hs⟩ => hs⟩
        · next hnc =>
          simp only [QFPolyFormula.sat_falsum, false_iff]
          rintro ⟨_, hc, _⟩
          exact hnc hc
      · next hnlt =>
        simp only [QFPolyFormula.sat_falsum, false_iff]
        rintro ⟨hlt, _⟩
        exact hnlt hlt
  | once I p ih =>
      intro i ν
      simp only [instantiateNraProgramQ, NraProgram.sat, QFPolyFormula.sat_orAll,
        mem_filterMap_ite_some, List.mem_finRange, true_and]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, hs⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        refine ⟨j, hj.1, ?_, (ih j ν).mp hs⟩
        simpa [RationalIndexedTrace.toIndexedTrace_ts, ← Rat.cast_sub, ← containsQ_iff] using hj.2
      · rintro ⟨j, hle, hI, hs⟩
        have hI' : containsQ I (τ.ts i - τ.ts j) = true := by
          simpa [RationalIndexedTrace.toIndexedTrace_ts, ← Rat.cast_sub, ← containsQ_iff] using hI
        exact ⟨instantiateNraProgramQ τ j p,
          ⟨j, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hle, hI'⟩, rfl⟩,
          (ih j ν).mpr hs⟩
  | since I p q ihp ihq =>
      intro i ν
      simp only [instantiateNraProgramQ, NraProgram.sat, QFPolyFormula.sat_orAll,
        mem_filterMap_ite_some, List.mem_finRange, true_and]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, hq, hp⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        have hI : I.Contains ((τ.toIndexedTrace.ts i : ℝ) - (τ.toIndexedTrace.ts j : ℝ)) := by
          simpa [RationalIndexedTrace.toIndexedTrace_ts, ← Rat.cast_sub, ← containsQ_iff] using hj.2
        refine ⟨j, hj.1, hI, (ihq j ν).mp hq, fun k hk1 hk2 => ?_⟩
        simp only [QFPolyFormula.sat_andAll, mem_filterMap_ite_some, List.mem_finRange, true_and] at hp
        exact (ihp k ν).mp (hp _ ⟨k, by simp only [decide_eq_true_eq]; exact ⟨hk1, hk2⟩, rfl⟩)
      · rintro ⟨j, hle, hI, hq, hp⟩
        have hI' : containsQ I (τ.ts i - τ.ts j) = true := by
          simpa [RationalIndexedTrace.toIndexedTrace_ts, ← Rat.cast_sub, ← containsQ_iff] using hI
        refine ⟨_, ⟨j, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hle, hI'⟩, rfl⟩,
          (ihq j ν).mpr hq, ?_⟩
        simp only [QFPolyFormula.sat_andAll, mem_filterMap_ite_some, List.mem_finRange, true_and]
        rintro _ ⟨k, hk, rfl⟩
        simp only [decide_eq_true_eq] at hk
        exact (ihp k ν).mpr (hp k hk.1 hk.2)
  | next I p ih =>
      intro i ν
      dsimp only [instantiateNraProgramQ, NraProgram.sat]
      simp only [RationalIndexedTrace.toIndexedTrace_ts, RationalIndexedTrace.toIndexedTrace_len,
        ← Rat.cast_sub, ← containsQ_iff]
      split
      · next hlt =>
        split
        · next hc =>
          rw [ih _ ν]
          exact ⟨fun hs => ⟨hlt, hc, hs⟩, fun ⟨_, _, hs⟩ => hs⟩
        · next hnc =>
          simp only [QFPolyFormula.sat_falsum, false_iff]
          rintro ⟨_, hc, _⟩
          exact hnc hc
      · next hnlt =>
        simp only [QFPolyFormula.sat_falsum, false_iff]
        rintro ⟨hlt, _⟩
        exact hnlt hlt
  | eventually I p ih =>
      intro i ν
      simp only [instantiateNraProgramQ, NraProgram.sat, QFPolyFormula.sat_orAll,
        mem_filterMap_ite_some, List.mem_finRange, true_and]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, hs⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        refine ⟨j, hj.1, ?_, (ih j ν).mp hs⟩
        simpa [RationalIndexedTrace.toIndexedTrace_ts, ← Rat.cast_sub, ← containsQ_iff] using hj.2
      · rintro ⟨j, hle, hI, hs⟩
        have hI' : containsQ I (τ.ts j - τ.ts i) = true := by
          simpa [RationalIndexedTrace.toIndexedTrace_ts, ← Rat.cast_sub, ← containsQ_iff] using hI
        exact ⟨instantiateNraProgramQ τ j p,
          ⟨j, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hle, hI'⟩, rfl⟩,
          (ih j ν).mpr hs⟩
  | «until» I p q ihp ihq =>
      intro i ν
      simp only [instantiateNraProgramQ, NraProgram.sat, QFPolyFormula.sat_orAll,
        mem_filterMap_ite_some, List.mem_finRange, true_and]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, hq, hp⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        have hI : I.Contains ((τ.toIndexedTrace.ts j : ℝ) - (τ.toIndexedTrace.ts i : ℝ)) := by
          simpa [RationalIndexedTrace.toIndexedTrace_ts, ← Rat.cast_sub, ← containsQ_iff] using hj.2
        refine ⟨j, hj.1, hI, (ihq j ν).mp hq, fun k hk1 hk2 => ?_⟩
        simp only [QFPolyFormula.sat_andAll, mem_filterMap_ite_some, List.mem_finRange, true_and] at hp
        exact (ihp k ν).mp (hp _ ⟨k, by simp only [decide_eq_true_eq]; exact ⟨hk1, hk2⟩, rfl⟩)
      · rintro ⟨j, hle, hI, hq, hp⟩
        have hI' : containsQ I (τ.ts j - τ.ts i) = true := by
          simpa [RationalIndexedTrace.toIndexedTrace_ts, ← Rat.cast_sub, ← containsQ_iff] using hI
        refine ⟨_, ⟨j, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hle, hI'⟩, rfl⟩,
          (ihq j ν).mpr hq, ?_⟩
        simp only [QFPolyFormula.sat_andAll, mem_filterMap_ite_some, List.mem_finRange, true_and]
        rintro _ ⟨k, hk, rfl⟩
        simp only [decide_eq_true_eq] at hk
        exact (ihp k ν).mpr (hp k hk.1 hk.2)

@[no_expose] def evalNraPlanQ {σ : Vocabulary} {V : Type} (plan : NraCTRAPlan σ V)
    (τ : RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ) : Bool :=
  let w := τ.window i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := τ.windowIndex i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  (instantiateNraProgramQ w j plan.body).evalQ ν

theorem compileNRA_sound_rational {σ : Vocabulary} {V : Type} (p : CoreFormula σ V)
    (plan : NraCTRAPlan σ V) (h : compileNRA p = .ok plan) :
    ∀ (τ : RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ),
      evalNraPlanQ plan τ i ν = true ↔ CoreFormula.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)) p := by
  classical
  have hsucc : wellFormedQ p = true ∧ guardedAdomQ p = true ∧
      horizon p = (some plan.past, some plan.future) ∧ compileNraProgram p = plan.body := by
    unfold compileNRA at h
    split at h
    · contradiction
    · rename_i hw
      split at h
      · contradiction
      · rename_i hg
        split at h
        · rename_i dm dp hh
          split at h
          · cases h
            exact ⟨by simpa using hw, by simpa using hg, hh, rfl⟩
          · contradiction
        · contradiction
  obtain ⟨hw, hg, hh, hbody⟩ := hsucc
  intro τ i ν
  let ρ := fun v => (ν v : ℝ)
  have hloc := horizon_locality τ.toIndexedTrace i p ρ ((wellFormedQ_iff p).mp hw)
    ((guardedAdomQ_iff p).mp hg) hh plan.pastNonnegative plan.futureNonnegative
  let w := τ.window i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := τ.windowIndex i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  have heval : evalNraPlanQ plan τ i ν = true ↔
      (instantiateNraProgramQ w j plan.body).sat ρ := by
    rw [evalNraPlanQ, QFPolyFormula.evalQ_iff]
  have hprog : (instantiateNraProgramQ w j plan.body).sat ρ ↔
      plan.body.sat w.toIndexedTrace j ρ :=
    instantiateNraProgramQ_sat w plan.body j ρ
  have hcomp : plan.body.sat w.toIndexedTrace j ρ ↔
      CoreFormula.sat w.toIndexedTrace j ρ p := by
    rw [← hbody]
    exact compileNraProgram_sat w.toIndexedTrace p j ρ
  exact heval.trans (hprog.trans (hcomp.trans hloc.symm))

def nraExampleInner : CoreFormula relM1Vocabulary (Option Empty) :=
  .conj
    (.atom (.eq (.mul (.var none) (.var none)) (.const 2)))
    (.atom (.gt (.var none) (.const 1)))

def nraExampleFormula : CoreFormula relM1Vocabulary Empty :=
  .eventually ⟨0, .closed, .finite 1, .closed⟩ (.exR nraExampleInner)

theorem nra_compile_example :
    compileBody nraExampleInner = none ∧
    compileParametricMatrix nraExampleInner = none ∧
    ∃ plan : NraCTRAPlan relM1Vocabulary Empty,
      compileNRA nraExampleFormula = .ok plan ∧
      (∀ (τ : RationalIndexedTrace relM1Vocabulary) (i : Fin τ.len) (ν : Empty → ℚ),
        evalNraPlanQ plan τ i ν = true ↔
          CoreFormula.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)) nraExampleFormula) ∧
      evalNraPlanQ plan (relM1Trace 0) (0 : Fin 1) (fun v => nomatch v) = true := by
  have hbody : compileBody nraExampleInner = none := rfl
  have hmat : compileParametricMatrix nraExampleInner = none := by
    simp [compileParametricMatrix, nraExampleInner, compileParamAtom, compileParamCmp, decompose]
  have heq : compileNRA nraExampleFormula =
      .ok ⟨compileNraProgram nraExampleFormula, 0, 1, by norm_num, by norm_num⟩ := by
    simp [compileNRA, nraExampleFormula, nraExampleInner, wellFormedQ, intervalWellFormedQ,
      guardedAdomQ, horizon, upperSpan, Horizon.max, Horizon.add]
  refine ⟨hbody, hmat, _, heq,
    fun τ i ν => compileNRA_sound_rational nraExampleFormula _ heq τ i ν, ?_⟩
  rw [compileNRA_sound_rational nraExampleFormula _ heq]
  refine ⟨(0 : Fin 1), le_rfl, ?_, Real.sqrt 2, ?_⟩
  · simp [Interval.Contains, RationalIndexedTrace.toIndexedTrace_ts, relM1Trace]
  · simp only [nraExampleInner, CoreFormula.sat, RV.ArithAtom.eval, RV.Poly.eval, RV.extend,
      Rat.cast_ofNat, Rat.cast_one]
    constructor
    · norm_num
    · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end CRV
