module

public import CrvBlock5.LiaSymbolicElim
public import CrvBlock3.ScopeTightening
public import CrvBlock3.CompilerSoundness

@[expose] public section

namespace CRV

open RV QFIntFormula

/-! # Two-Sided Extended Integer MFOLTL Compiler (`compileLIA`, `compileLIA_sound`)

Compiles integer-domain two-sided Extended MFOLTL policies (`IntFormula`) trace-independently
into `LiaCTRAPlan`s and proves soundness against window-local `IntIndexedTrace` evaluation,
routing both nested symbolic elimination (`symbolicElimLia1`) and parametric / inner
1D evaluation (`tieredLiaDecide1`) without any SMT solver or rational fraction blowup.
-/

inductive IntPoly (V : Type) where
  | const : Int → IntPoly V
  | var : V → IntPoly V
  | add : IntPoly V → IntPoly V → IntPoly V
  | sub : IntPoly V → IntPoly V → IntPoly V
  | mul : IntPoly V → IntPoly V → IntPoly V
  deriving Repr, DecidableEq

namespace IntPoly

def eval (ν : V → Int) : IntPoly V → Int
  | .const c => c
  | .var v => ν v
  | .add a b => eval ν a + eval ν b
  | .sub a b => eval ν a - eval ν b
  | .mul a b => eval ν a * eval ν b

def rename (f : V → W) : IntPoly V → IntPoly W
  | .const c => .const c
  | .var v => .var (f v)
  | .add a b => .add (rename f a) (rename f b)
  | .sub a b => .sub (rename f a) (rename f b)
  | .mul a b => .mul (rename f a) (rename f b)

@[simp] theorem eval_rename (f : V → W) (ν : W → Int) (p : IntPoly V) :
    eval ν (rename f p) = eval (fun v => ν (f v)) p := by
  induction p <;> simp [eval, rename, *]

end IntPoly

inductive IntArithAtom (V : Type) where
  | cmp : CmpOp → IntPoly V → IntPoly V → IntArithAtom V
  | congr : IntPoly V → (modulus : Nat) → 0 < modulus → Int → IntArithAtom V

namespace IntArithAtom

def eval (ν : V → Int) : IntArithAtom V → Prop
  | .cmp op a b => op.eval (a.eval ν) (b.eval ν)
  | .congr e m _ r => (e.eval ν) % (m : Int) = r % (m : Int)

def rename (f : V → W) : IntArithAtom V → IntArithAtom W
  | .cmp op a b => .cmp op (a.rename f) (b.rename f)
  | .congr e m hm r => .congr (e.rename f) m hm r

@[simp] theorem eval_rename (f : V → W) (ν : W → Int) (a : IntArithAtom V) :
    eval ν (rename f a) ↔ eval (fun v => ν (f v)) a := by
  cases a <;> simp [eval, rename, IntPoly.eval_rename]

end IntArithAtom

/-! ## Integer Traces (`IntIndexedTrace`) and Window Restrictions -/

structure IntIndexedTrace (σ : Vocabulary) where
  len : Nat
  nonempty : 0 < len
  baseIdx : Nat := 0
  ts : Fin len → ℚ
  mono : Monotone ts
  snapshot : Fin len → (r : σ.Rel) → List (Fin (σ.arity r) → Int)
  relations : List σ.Rel
  relations_complete : ∀ r : σ.Rel, r ∈ relations

namespace IntIndexedTrace

def Holds {σ : Vocabulary} (τ : IntIndexedTrace σ) (i : Fin τ.len) (r : σ.Rel)
    (tuple : Fin (σ.arity r) → Int) : Prop :=
  tuple ∈ τ.snapshot i r

def snapshotData {σ : Vocabulary} (τ : IntIndexedTrace σ) (i : Fin τ.len) : List Int :=
  τ.relations.flatMap (fun r =>
    (τ.snapshot i r).flatMap (fun a => (List.finRange (σ.arity r)).map a))

def dataValues {σ : Vocabulary} (τ : IntIndexedTrace σ) : List Int :=
  (List.finRange τ.len).flatMap (fun i => τ.snapshotData i)

theorem holds_mem_snapshotData {σ : Vocabulary} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (r : σ.Rel) (xs : Fin (σ.arity r) → Int) (h : τ.Holds i r xs) (k : Fin (σ.arity r)) :
    xs k ∈ τ.snapshotData i := by
  simp only [snapshotData, List.mem_flatMap, List.mem_map]
  exact ⟨r, τ.relations_complete r, xs, h, k, List.mem_finRange k, rfl⟩

theorem mem_dataValues_of_snapshotData {σ : Vocabulary} (τ : IntIndexedTrace σ)
    (i : Fin τ.len) {x : Int} (hx : x ∈ τ.snapshotData i) :
    x ∈ τ.dataValues := by
  simp only [dataValues, List.mem_flatMap]
  exact ⟨i, List.mem_finRange i, hx⟩

def clock {σ : Vocabulary} (τ : IntIndexedTrace σ) : IndexedTrace σ where
  len := τ.len
  nonempty := τ.nonempty
  baseIdx := τ.baseIdx
  ts := τ.ts
  mono := τ.mono
  snapshot := fun _ _ => ∅

def sliceRange {σ : Vocabulary} (τ : IntIndexedTrace σ) (lo hi : Nat) (hl : lo ≤ hi) (hh : hi < τ.len) :
    IntIndexedTrace σ where
  len := hi - lo + 1
  nonempty := by omega
  baseIdx := τ.baseIdx + lo
  ts := fun j => τ.ts ⟨lo + j.val, by omega⟩
  mono := by
    intro a b hab
    apply τ.mono
    exact Nat.add_le_add_left hab lo
  relations := τ.relations
  relations_complete := τ.relations_complete
  snapshot := fun j r => τ.snapshot ⟨lo + j.val, by omega⟩ r

def window {σ : Vocabulary} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) : IntIndexedTrace σ :=
  let hne := windowNonempty τ.clock i dm dp hm hp
  τ.sliceRange (windowLo τ.clock i dm dp hne) (windowHi τ.clock i dm dp hne)
    (windowLo_le_windowHi τ.clock i dm dp hne) (windowHi_lt_len τ.clock i dm dp hne)

def windowIndex {σ : Vocabulary} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) : Fin (τ.window i dm dp hm hp).len :=
  sliceIndex τ.clock i dm dp hm hp

end IntIndexedTrace

inductive IntFormula (σ : Vocabulary) : Type → Type 1 where
  | atom {V : Type} : IntArithAtom V → IntFormula σ V
  | rel {V : Type} : (r : σ.Rel) → (Fin (σ.arity r) → V) → IntFormula σ V
  | tp {V : Type} : V → IntFormula σ V
  | neg {V : Type} : IntFormula σ V → IntFormula σ V
  | conj {V : Type} : IntFormula σ V → IntFormula σ V → IntFormula σ V
  | disj {V : Type} : IntFormula σ V → IntFormula σ V → IntFormula σ V
  | prev {V : Type} : Interval → IntFormula σ V → IntFormula σ V
  | once {V : Type} : Interval → IntFormula σ V → IntFormula σ V
  | since {V : Type} : Interval → IntFormula σ V → IntFormula σ V → IntFormula σ V
  | next {V : Type} : Interval → IntFormula σ V → IntFormula σ V
  | eventually {V : Type} : Interval → IntFormula σ V → IntFormula σ V
  | until {V : Type} : Interval → IntFormula σ V → IntFormula σ V → IntFormula σ V
  | exAdom {V : Type} : IntFormula σ (Option V) → IntFormula σ V
  | exZ {V : Type} : IntFormula σ (Option V) → IntFormula σ V

namespace IntFormula

def rename {σ : Vocabulary} {V W : Type} (f : V → W) : IntFormula σ V → IntFormula σ W
  | .atom a => .atom (a.rename f)
  | .rel r xs => .rel r (fun k => f (xs k))
  | .tp v => .tp (f v)
  | .neg p => .neg (rename f p)
  | .conj p q => .conj (rename f p) (rename f q)
  | .disj p q => .disj (rename f p) (rename f q)
  | .prev I p => .prev I (rename f p)
  | .once I p => .once I (rename f p)
  | .since I p q => .since I (rename f p) (rename f q)
  | .next I p => .next I (rename f p)
  | .eventually I p => .eventually I (rename f p)
  | .until I p q => .until I (rename f p) (rename f q)
  | .exAdom p => .exAdom (rename (Option.map f) p)
  | .exZ p => .exZ (rename (Option.map f) p)

def sat {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) : IntFormula σ V → Prop
  | .atom a => a.eval ν
  | .rel r xs => τ.Holds i r (fun k => ν (xs k))
  | .tp v => (τ.baseIdx + i.val : Int) = ν v
  | .neg p => ¬ sat τ i ν p
  | .conj p q => sat τ i ν p ∧ sat τ i ν q
  | .disj p q => sat τ i ν p ∨ sat τ i ν q
  | .prev I p =>
      ∃ _h : 0 < i.val,
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        containsQ I (τ.ts i - τ.ts j) = true ∧ sat τ j ν p
  | .once I p =>
      ∃ j : Fin τ.len, j ≤ i ∧ containsQ I (τ.ts i - τ.ts j) = true ∧ sat τ j ν p
  | .since I p q =>
      ∃ j : Fin τ.len, j ≤ i ∧ containsQ I (τ.ts i - τ.ts j) = true ∧ sat τ j ν q ∧
        ∀ k : Fin τ.len, j < k → k ≤ i → sat τ k ν p
  | .next I p =>
      ∃ h : i.val + 1 < τ.len,
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        containsQ I (τ.ts j - τ.ts i) = true ∧ sat τ j ν p
  | .eventually I p =>
      ∃ j : Fin τ.len, i ≤ j ∧ containsQ I (τ.ts j - τ.ts i) = true ∧ sat τ j ν p
  | .until I p q =>
      ∃ j : Fin τ.len, i ≤ j ∧ containsQ I (τ.ts j - τ.ts i) = true ∧ sat τ j ν q ∧
        ∀ k : Fin τ.len, i ≤ k → k < j → sat τ k ν p
  | .exAdom p => ∃ a : Int, a ∈ τ.dataValues ∧ sat τ i (intExtend ν a) p
  | .exZ p => ∃ a : Int, sat τ i (intExtend ν a) p

theorem sat_rename {σ : Vocabulary} {V W : Type} (τ : IntIndexedTrace σ)
    (i : Fin τ.len) (f : V → W) (ν : W → Int) (p : IntFormula σ V) :
    sat τ i ν (p.rename f) ↔ sat τ i (fun v => ν (f v)) p := by
  induction p generalizing W i ν with
  | atom a => exact IntArithAtom.eval_rename f ν a
  | rel _ _ | tp _ => simp [rename, sat]
  | neg _ ih => exact not_congr (ih i f ν)
  | conj _ _ ihp ihq => exact and_congr (ihp i f ν) (ihq i f ν)
  | disj _ _ ihp ihq => exact or_congr (ihp i f ν) (ihq i f ν)
  | prev _ _ ih =>
      simp only [rename, sat]
      exact exists_congr fun _ => and_congr_right fun _ => ih _ f ν
  | once _ _ ih =>
      simp only [rename, sat]
      exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => ih _ f ν
  | since _ _ _ ihp ihq =>
      simp only [rename, sat]
      refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr (ihq _ f ν) ?_
      exact forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ihp k f ν
  | next _ _ ih =>
      simp only [rename, sat]
      exact exists_congr fun _ => and_congr_right fun _ => ih _ f ν
  | eventually _ _ ih =>
      simp only [rename, sat]
      exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => ih _ f ν
  | «until» _ _ _ ihp ihq =>
      simp only [rename, sat]
      refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr (ihq _ f ν) ?_
      exact forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ihp k f ν
  | exAdom _ ih =>
      simp only [rename, sat]
      refine exists_congr fun a => and_congr_right fun _ => ?_
      have hfn : (fun v => intExtend ν a (Option.map f v)) = intExtend (fun v => ν (f v)) a := by
        funext o; cases o <;> rfl
      simpa only [hfn] using ih i (Option.map f) (intExtend ν a)
  | exZ _ ih =>
      simp only [rename, sat]
      refine exists_congr fun a => ?_
      have hfn : (fun v => intExtend ν a (Option.map f v)) = intExtend (fun v => ν (f v)) a := by
        funext o; cases o <;> rfl
      simpa only [hfn] using ih i (Option.map f) (intExtend ν a)

def AllWellFormed {σ : Vocabulary} {V : Type} : IntFormula σ V → Prop
  | .atom _ | .rel _ _ | .tp _ => True
  | .neg p | .exAdom p | .exZ p => AllWellFormed p
  | .conj p q | .disj p q => AllWellFormed p ∧ AllWellFormed q
  | .prev I p | .once I p | .next I p | .eventually I p => I.WellFormed ∧ AllWellFormed p
  | .since I p q | .until I p q => I.WellFormed ∧ AllWellFormed p ∧ AllWellFormed q

def wellFormedQ {σ : Vocabulary} {V : Type} : IntFormula σ V → Bool
  | .atom _ | .rel _ _ | .tp _ => true
  | .neg p | .exAdom p | .exZ p => wellFormedQ p
  | .conj p q | .disj p q => wellFormedQ p && wellFormedQ q
  | .prev I p | .once I p | .next I p | .eventually I p =>
      intervalWellFormedQ I && wellFormedQ p
  | .since I p q | .until I p q => intervalWellFormedQ I && (wellFormedQ p && wellFormedQ q)

theorem wellFormedQ_iff {σ : Vocabulary} {V : Type} (p : IntFormula σ V) :
    wellFormedQ p = true ↔ AllWellFormed p := by
  induction p <;> simp [wellFormedQ, AllWellFormed, intervalWellFormedQ_iff, *]

def guaranteedBoundVars {σ : Vocabulary} {V : Type} [DecidableEq V] :
    IntFormula σ V → Finset V
  | .atom _ | .tp _ | .neg _ => ∅
  | .rel _ xs => Finset.univ.image xs
  | .conj p q => guaranteedBoundVars p ∪ guaranteedBoundVars q
  | .disj p q => guaranteedBoundVars p ∩ guaranteedBoundVars q
  | .prev _ p | .once _ p | .next _ p | .eventually _ p => guaranteedBoundVars p
  | .since _ _ q | .until _ _ q => guaranteedBoundVars q
  | .exAdom p | .exZ p => unbindVars (guaranteedBoundVars p)

def EventGuardedAdom {σ : Vocabulary} {V : Type} [DecidableEq V] : IntFormula σ V → Prop
  | .atom _ | .rel _ _ | .tp _ => True
  | .neg p | .prev _ p | .once _ p | .next _ p | .eventually _ p | .exZ p => EventGuardedAdom p
  | .conj p q | .disj p q | .since _ p q | .until _ p q =>
      EventGuardedAdom p ∧ EventGuardedAdom q
  | .exAdom p => EventGuardedAdom p ∧ (none ∈ guaranteedBoundVars p)

def intBindsWhere {σ : Vocabulary} {V : Type} (test : V → Bool) : IntFormula σ V → Bool
  | .atom _ | .tp _ | .neg _ => false
  | .rel r xs => (List.finRange (σ.arity r)).any (fun i => test (xs i))
  | .conj p q => intBindsWhere test p || intBindsWhere test q
  | .disj p q => intBindsWhere test p && intBindsWhere test q
  | .prev _ p | .once _ p | .next _ p | .eventually _ p => intBindsWhere test p
  | .since _ _ q | .until _ _ q => intBindsWhere test q
  | .exAdom p | .exZ p => intBindsWhere (Option.elim · false test) p

private theorem mem_unbindVars_lia [DecidableEq V] {xs : Finset (Option V)} {v : V} :
    v ∈ unbindVars xs ↔ some v ∈ xs := by
  simp only [unbindVars, Finset.mem_filterMap]
  constructor
  · rintro ⟨o, ho, he⟩; cases o <;> simp_all
  · intro h; exact ⟨some v, h, rfl⟩

private theorem intBindsWhere_iff {σ : Vocabulary} {V : Type} (p : IntFormula σ V) :
    ∀ [DecidableEq V] {x : V} {test : V → Bool},
      (∀ v, test v = true ↔ v = x) → (intBindsWhere test p = true ↔ x ∈ guaranteedBoundVars p) := by
  induction p <;> intro inst x test h
  all_goals try solve
    | simp [intBindsWhere, guaranteedBoundVars, *, List.any_eq_true]
  case exAdom p ih =>
    simp only [intBindsWhere, guaranteedBoundVars, mem_unbindVars_lia]
    apply ih
    intro v; cases v <;> simp [h]
  case exZ p ih =>
    simp only [intBindsWhere, guaranteedBoundVars, mem_unbindVars_lia]
    apply ih
    intro v; cases v <;> simp [h]

def guardedAdomQ {σ : Vocabulary} {V : Type} : IntFormula σ V → Bool
  | .atom _ | .rel _ _ | .tp _ => true
  | .neg p | .prev _ p | .once _ p | .next _ p | .eventually _ p | .exZ p => guardedAdomQ p
  | .exAdom p => guardedAdomQ p && intBindsWhere Option.isNone p
  | .conj p q | .disj p q | .since _ p q | .until _ p q => guardedAdomQ p && guardedAdomQ q

theorem guardedAdomQ_iff {σ : Vocabulary} {V : Type} (p : IntFormula σ V) :
    ∀ [DecidableEq V], guardedAdomQ p = true ↔ EventGuardedAdom p := by
  induction p <;> intro inst
  all_goals try solve | simp [guardedAdomQ, EventGuardedAdom, *]
  case exAdom p ih =>
    simp only [guardedAdomQ, EventGuardedAdom, Bool.and_eq_true, ih]
    apply and_congr_right
    intro _
    apply intBindsWhere_iff
    intro v; cases v <;> simp

def horizon : {σ : Vocabulary} → {V : Type} → IntFormula σ V → Horizon × Horizon
  | _, _, .atom _ | _, _, .rel _ _ | _, _, .tp _ => (some 0, some 0)
  | _, _, .neg p | _, _, .exAdom p | _, _, .exZ p => horizon p
  | _, _, .conj p q | _, _, .disj p q =>
      let a := horizon p; let b := horizon q
      (Horizon.max a.1 b.1, Horizon.max a.2 b.2)
  | _, _, .prev I p | _, _, .once I p =>
      let h := horizon p; (Horizon.add (upperSpan I) h.1, h.2)
  | _, _, .since I p q =>
      let a := horizon p; let b := horizon q
      (Horizon.add (upperSpan I) (Horizon.max a.1 b.1), Horizon.max a.2 b.2)
  | _, _, .next I p | _, _, .eventually I p =>
      let h := horizon p; (h.1, Horizon.add (upperSpan I) h.2)
  | _, _, .until I p q =>
      let a := horizon p; let b := horizon q
      (Horizon.max a.1 b.1, Horizon.add (upperSpan I) (Horizon.max a.2 b.2))

/-! ## Window Locality for Integer Traces (`int_horizon_locality`) -/

private def eraseAdom {σ : Vocabulary} : {V : Type} → IntFormula σ V → IntFormula σ V
  | _, .atom a => .atom a
  | _, .rel r xs => .rel r xs
  | _, .tp v => .tp v
  | _, .neg p => .neg (eraseAdom p)
  | _, .conj p q => .conj (eraseAdom p) (eraseAdom q)
  | _, .disj p q => .disj (eraseAdom p) (eraseAdom q)
  | _, .prev I p => .prev I (eraseAdom p)
  | _, .once I p => .once I (eraseAdom p)
  | _, .since I p q => .since I (eraseAdom p) (eraseAdom q)
  | _, .next I p => .next I (eraseAdom p)
  | _, .eventually I p => .eventually I (eraseAdom p)
  | _, .until I p q => .until I (eraseAdom p) (eraseAdom q)
  | _, .exAdom p => .exZ (eraseAdom p)
  | _, .exZ p => .exZ (eraseAdom p)

private def Covered {σ : Vocabulary} (τ : IntIndexedTrace σ) (keep : Fin τ.len → Prop) :
    {V : Type} → IntFormula σ V → Fin τ.len → Prop
  | _, .atom _, _ | _, .rel _ _, _ | _, .tp _, _ => True
  | _, .neg p, i | _, .exAdom p, i | _, .exZ p, i => Covered τ keep p i
  | _, .conj p q, i | _, .disj p q, i => Covered τ keep p i ∧ Covered τ keep q i
  | _, .prev I p, i =>
      ∀ (h : 0 < i.val),
        containsQ I (τ.ts i - τ.ts ⟨i.val - 1, by omega⟩) = true →
          keep ⟨i.val - 1, by omega⟩ ∧ Covered τ keep p ⟨i.val - 1, by omega⟩
  | _, .once I p, i =>
      ∀ j : Fin τ.len, j ≤ i → containsQ I (τ.ts i - τ.ts j) = true →
        keep j ∧ Covered τ keep p j
  | _, .since I p q, i =>
      ∀ j : Fin τ.len, j ≤ i → containsQ I (τ.ts i - τ.ts j) = true →
        (keep j ∧ Covered τ keep q j) ∧
        (∀ k : Fin τ.len, j < k → k ≤ i → keep k ∧ Covered τ keep p k)
  | _, .next I p, i =>
      ∀ (h : i.val + 1 < τ.len),
        containsQ I (τ.ts ⟨i.val + 1, h⟩ - τ.ts i) = true →
          keep ⟨i.val + 1, h⟩ ∧ Covered τ keep p ⟨i.val + 1, h⟩
  | _, .eventually I p, i =>
      ∀ j : Fin τ.len, i ≤ j → containsQ I (τ.ts j - τ.ts i) = true →
        keep j ∧ Covered τ keep p j
  | _, .until I p q, i =>
      ∀ j : Fin τ.len, i ≤ j → containsQ I (τ.ts j - τ.ts i) = true →
        (keep j ∧ Covered τ keep q j) ∧
        (∀ k : Fin τ.len, i ≤ k → k < j → keep k ∧ Covered τ keep p k)

private theorem covered_all {σ : Vocabulary} (τ : IntIndexedTrace σ) {V : Type}
    (φ : IntFormula σ V) (i : Fin τ.len) : Covered τ (fun _ => True) φ i := by
  induction φ generalizing i <;> simp [Covered, *]

private theorem witness_with_coverage {σ : Vocabulary} (τ : IntIndexedTrace σ)
    (keep : Fin τ.len → Prop) {V : Type} (φ : IntFormula σ V) :
    ∀ [DecidableEq V] (i : Fin τ.len) (ν : V → Int) (x : V),
      Covered τ keep φ i → keep i → x ∈ guaranteedBoundVars φ → sat τ i ν φ →
      ∃ k : Fin τ.len, keep k ∧ ν x ∈ τ.snapshotData k := by
  induction φ with
  | atom _ | tp _ | neg _ =>
      intro _ _ _ _ _ _ hx _
      simp [guaranteedBoundVars] at hx
  | rel r xs =>
      intro _ i ν x _ hi hx hs
      simp only [guaranteedBoundVars, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨k, rfl⟩ := hx
      exact ⟨i, hi, τ.holds_mem_snapshotData i r (fun m => ν (xs m)) hs k⟩
  | conj p q ihp ihq =>
      intro _ i ν x hc hi hx hs
      rw [guaranteedBoundVars, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact ihp i ν x hc.1 hi hx hs.1
      · exact ihq i ν x hc.2 hi hx hs.2
  | disj p q ihp ihq =>
      intro _ i ν x hc hi hx hs
      rw [guaranteedBoundVars, Finset.mem_inter] at hx
      rcases hs with hs | hs
      · exact ihp i ν x hc.1 hi hx.1 hs
      · exact ihq i ν x hc.2 hi hx.2 hs
  | prev I p ih =>
      intro _ i ν x hc hi hx hs
      obtain ⟨hp0, hI, hp⟩ := hs
      exact ih ⟨i.val - 1, by omega⟩ ν x (hc hp0 hI).2 (hc hp0 hI).1 hx hp
  | once I p ih =>
      intro _ i ν x hc hi hx hs
      obtain ⟨j, hj, hI, hp⟩ := hs
      exact ih j ν x (hc j hj hI).2 (hc j hj hI).1 hx hp
  | since I p q ihp ihq =>
      intro _ i ν x hc hi hx hs
      obtain ⟨j, hj, hI, hq, _⟩ := hs
      exact ihq j ν x (hc j hj hI).1.2 (hc j hj hI).1.1 hx hq
  | next I p ih =>
      intro _ i ν x hc hi hx hs
      obtain ⟨hp1, hI, hp⟩ := hs
      exact ih ⟨i.val + 1, hp1⟩ ν x (hc hp1 hI).2 (hc hp1 hI).1 hx hp
  | eventually I p ih =>
      intro _ i ν x hc hi hx hs
      obtain ⟨j, hj, hI, hp⟩ := hs
      exact ih j ν x (hc j hj hI).2 (hc j hj hI).1 hx hp
  | «until» I p q ihp ihq =>
      intro _ i ν x hc hi hx hs
      obtain ⟨j, hj, hI, hq, _⟩ := hs
      exact ihq j ν x (hc j hj hI).1.2 (hc j hj hI).1.1 hx hq
  | exAdom p ih =>
      intro _ i ν x hc hi hx hs
      obtain ⟨a, _, ha⟩ := hs
      exact ih i (intExtend ν a) (some x) hc hi (mem_unbindVars_lia.mp hx) ha
  | exZ p ih =>
      intro _ i ν x hc hi hx hs
      obtain ⟨a, ha⟩ := hs
      exact ih i (intExtend ν a) (some x) hc hi (mem_unbindVars_lia.mp hx) ha

private theorem guard_erase {σ : Vocabulary} (τ : IntIndexedTrace σ) {V : Type}
    (φ : IntFormula σ V) : ∀ [DecidableEq V] (i : Fin τ.len) (ν : V → Int),
      EventGuardedAdom φ → (sat τ i ν φ ↔ sat τ i ν (eraseAdom φ)) := by
  induction φ with
  | atom _ | rel _ _ | tp _ => intros; rfl
  | neg p ih => intro _ i ν hg; exact not_congr (ih i ν hg)
  | conj p q ihp ihq => intro _ i ν hg; exact and_congr (ihp i ν hg.1) (ihq i ν hg.2)
  | disj p q ihp ihq => intro _ i ν hg; exact or_congr (ihp i ν hg.1) (ihq i ν hg.2)
  | prev I p ih =>
      intro _ i ν hg
      simp only [eraseAdom, sat]
      exact exists_congr fun _ => and_congr_right fun _ => ih _ ν hg
  | once I p ih =>
      intro _ i ν hg
      simp only [eraseAdom, sat]
      exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ih j ν hg
  | since I p q ihp ihq =>
      intro _ i ν hg
      simp only [eraseAdom, sat]
      refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr (ihq j ν hg.2) ?_
      exact forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ihp k ν hg.1
  | next I p ih =>
      intro _ i ν hg
      simp only [eraseAdom, sat]
      exact exists_congr fun _ => and_congr_right fun _ => ih _ ν hg
  | eventually I p ih =>
      intro _ i ν hg
      simp only [eraseAdom, sat]
      exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ih j ν hg
  | «until» I p q ihp ihq =>
      intro _ i ν hg
      simp only [eraseAdom, sat]
      refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr (ihq j ν hg.2) ?_
      exact forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ihp k ν hg.1
  | exAdom p ih =>
      intro _ i ν hg
      simp only [eraseAdom, sat]
      constructor
      · rintro ⟨a, _, ha⟩; exact ⟨a, (ih i (intExtend ν a) hg.1).mp ha⟩
      · rintro ⟨a, ha⟩
        have horig := (ih i (intExtend ν a) hg.1).mpr ha
        obtain ⟨k, _, hk⟩ := witness_with_coverage τ _ p i (intExtend ν a) none
          (covered_all τ p i) trivial hg.2 horig
        exact ⟨a, τ.mem_dataValues_of_snapshotData k hk, horig⟩
  | exZ p ih =>
      intro _ i ν hg
      simp only [eraseAdom, sat]
      exact exists_congr fun a => ih i (intExtend ν a) hg

private structure IntTraceRestriction {σ : Vocabulary} (τ υ : IntIndexedTrace σ) where
  offset : Nat
  index : Fin υ.len → Fin τ.len
  index_val : ∀ j, (index j).val = offset + j.val
  ts_eq : ∀ j, υ.ts j = τ.ts (index j)
  snapshot_eq : ∀ j r, υ.snapshot j r = τ.snapshot (index j) r
  base_eq : υ.baseIdx = τ.baseIdx + offset

private theorem intIndex_le {σ : Vocabulary} {τ υ : IntIndexedTrace σ}
    (R : IntTraceRestriction τ υ) (i j : Fin υ.len) : R.index i ≤ R.index j ↔ i ≤ j := by
  change (R.index i).val ≤ (R.index j).val ↔ i.val ≤ j.val
  rw [R.index_val, R.index_val]; omega

private theorem intIndex_lt {σ : Vocabulary} {τ υ : IntIndexedTrace σ}
    (R : IntTraceRestriction τ υ) (i j : Fin υ.len) : R.index i < R.index j ↔ i < j := by
  change (R.index i).val < (R.index j).val ↔ i.val < j.val
  rw [R.index_val, R.index_val]; omega

private theorem intTransferExists {σ : Vocabulary} {τ υ : IntIndexedTrace σ}
    {P A : Fin τ.len → Prop} {Q B : Fin υ.len → Prop}
    {R : IntTraceRestriction τ υ}
    (hcover : ∀ j, P j → j ∈ Set.range R.index)
    (hwindow : ∀ j, Q j ↔ P (R.index j))
    (hbody : ∀ j, P (R.index j) → (A (R.index j) ↔ B j)) :
    (∃ j, P j ∧ A j) ↔ ∃ j, Q j ∧ B j := by
  constructor
  · rintro ⟨j, hj, ha⟩
    obtain ⟨k, rfl⟩ := hcover j hj
    exact ⟨k, (hwindow k).mpr hj, (hbody k hj).mp ha⟩
  · rintro ⟨k, hk, hb⟩
    have hj := (hwindow k).mp hk
    exact ⟨R.index k, hj, (hbody k hj).mpr hb⟩

private theorem intTransferForall {σ : Vocabulary} {τ υ : IntIndexedTrace σ}
    {P A : Fin τ.len → Prop} {Q B : Fin υ.len → Prop}
    {R : IntTraceRestriction τ υ}
    (hcover : ∀ j, P j → j ∈ Set.range R.index)
    (hwindow : ∀ j, Q j ↔ P (R.index j))
    (hbody : ∀ j, P (R.index j) → (A (R.index j) ↔ B j)) :
    (∀ j, P j → A j) ↔ ∀ j, Q j → B j := by
  constructor
  · intro h k hk
    have hj := (hwindow k).mp hk
    exact (hbody k hj).mp (h (R.index k) hj)
  · intro h j hj
    obtain ⟨k, rfl⟩ := hcover j hj
    exact (hbody k hj).mpr (h k ((hwindow k).mpr hj))

private theorem sat_prev_int {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) (I : Interval) (p : IntFormula σ V) :
    sat τ i ν (.prev I p) ↔ ∃ j : Fin τ.len, j.val + 1 = i.val ∧
      containsQ I (τ.ts i - τ.ts j) = true ∧ sat τ j ν p := by
  simp only [sat]
  constructor
  · rintro ⟨hi, hI, hp⟩
    exact ⟨⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, by dsimp; omega, hI, hp⟩
  · rintro ⟨j, hj, hI, hp⟩
    have hi : 0 < i.val := by omega
    have he : j = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
      apply Fin.ext
      dsimp
      omega
    subst j
    exact ⟨hi, hI, hp⟩

private theorem sat_next_int {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) (I : Interval) (p : IntFormula σ V) :
    sat τ i ν (.next I p) ↔ ∃ j : Fin τ.len, i.val + 1 = j.val ∧
      containsQ I (τ.ts j - τ.ts i) = true ∧ sat τ j ν p := by
  simp only [sat]
  constructor
  · rintro ⟨hi, hI, hp⟩
    exact ⟨⟨i.val + 1, hi⟩, rfl, hI, hp⟩
  · rintro ⟨j, hj, hI, hp⟩
    have hi : i.val + 1 < τ.len := hj ▸ j.isLt
    have he : j = ⟨i.val + 1, hi⟩ := Fin.ext hj.symm
    subst j
    exact ⟨hi, hI, hp⟩

private theorem sat_eraseAdom_iff_int {σ : Vocabulary} {τ υ : IntIndexedTrace σ}
    (R : IntTraceRestriction τ υ) {V : Type} (p : IntFormula σ V) (i : Fin υ.len) (ν : V → Int)
    (h : Covered τ (fun j => j ∈ Set.range R.index) p (R.index i)) :
    sat τ (R.index i) ν (eraseAdom p) ↔ sat υ i ν (eraseAdom p) := by
  induction p generalizing i with
  | atom _ => rfl
  | rel _ _ => simp only [eraseAdom, sat, IntIndexedTrace.Holds, R.snapshot_eq]
  | tp _ => simp only [eraseAdom, sat, R.base_eq, R.index_val, Nat.cast_add, add_assoc]
  | neg _ ih => exact not_congr (ih i ν h)
  | conj _ _ ihp ihq => exact and_congr (ihp i ν h.1) (ihq i ν h.2)
  | disj _ _ ihp ihq => exact or_congr (ihp i ν h.1) (ihq i ν h.2)
  | exAdom _ ih | exZ _ ih =>
      exact exists_congr fun a => ih i (intExtend ν a) h
  | prev I p ih =>
      simp only [eraseAdom, sat_prev_int, ← and_assoc]
      apply intTransferExists (R := R)
      · intro j hj
        have hpos : 0 < (R.index i).val := by have := hj.1; omega
        have heq : j = ⟨(R.index i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (R.index i).isLt⟩ := by
          apply Fin.ext; dsimp; have := hj.1; omega
        subst j
        exact (h hpos hj.2).1
      · intro j
        have hadj : (R.index j).val + 1 = (R.index i).val ↔ j.val + 1 = i.val := by
          rw [R.index_val, R.index_val]; omega
        simp only [R.ts_eq, hadj]
      · intro j hj
        have hpos : 0 < (R.index i).val := by have := hj.1; omega
        have heq : R.index j = ⟨(R.index i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (R.index i).isLt⟩ := by
          apply Fin.ext; dsimp; have := hj.1; omega
        have h2 : containsQ I (τ.ts (R.index i) - τ.ts ⟨(R.index i).val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (R.index i).isLt⟩) = true := by
          simpa [← heq] using hj.2
        have hc := (h hpos h2).2
        rw [← heq] at hc
        exact ih j ν hc
  | once I p ih =>
      simp only [eraseAdom, sat, ← and_assoc]
      apply intTransferExists (R := R)
      · intro j hj; exact (h j hj.1 hj.2).1
      · intro j; simp only [R.ts_eq, intIndex_le]
      · intro j hj; exact ih j ν (h (R.index j) hj.1 hj.2).2
  | next I p ih =>
      simp only [eraseAdom, sat_next_int, ← and_assoc]
      apply intTransferExists (R := R)
      · intro j hj
        have hpos : (R.index i).val + 1 < τ.len := hj.1 ▸ j.isLt
        have heq : j = ⟨(R.index i).val + 1, hpos⟩ := Fin.ext hj.1.symm
        subst j
        exact (h hpos hj.2).1
      · intro j
        have hadj : (R.index i).val + 1 = (R.index j).val ↔ i.val + 1 = j.val := by
          rw [R.index_val, R.index_val]; omega
        simp only [R.ts_eq, hadj]
      · intro j hj
        have hpos : (R.index i).val + 1 < τ.len := hj.1 ▸ (R.index j).isLt
        have heq : R.index j = ⟨(R.index i).val + 1, hpos⟩ := by
          apply Fin.ext; dsimp; exact hj.1.symm
        have h2 : containsQ I (τ.ts ⟨(R.index i).val + 1, hpos⟩ - τ.ts (R.index i)) = true := by
          simpa [← heq] using hj.2
        have hc := (h hpos h2).2
        rw [← heq] at hc
        exact ih j ν hc
  | eventually I p ih =>
      simp only [eraseAdom, sat, ← and_assoc]
      apply intTransferExists (R := R)
      · intro j hj; exact (h j hj.1 hj.2).1
      · intro j; simp only [R.ts_eq, intIndex_le]
      · intro j hj; exact ih j ν (h (R.index j) hj.1 hj.2).2
  | since I p q ihp ihq =>
      simp only [eraseAdom, sat, ← and_assoc]
      apply intTransferExists (R := R)
      · intro j hj; exact (h j hj.1.1 hj.1.2).1.1
      · intro j
        simp only [R.ts_eq, intIndex_le]
        exact and_congr_right fun hj =>
          (ihq j ν (h (R.index j) ((intIndex_le R j i).mpr hj.1) hj.2).1.2).symm
      · intro j hj
        have hc := (h (R.index j) hj.1.1 hj.1.2).2
        simp only [← and_imp]
        apply intTransferForall (R := R)
        · intro k hk; exact (hc k hk.1 hk.2).1
        · intro k; simp only [intIndex_le, intIndex_lt]
        · intro k hk; exact ihp k ν (hc (R.index k) hk.1 hk.2).2
  | «until» I p q ihp ihq =>
      simp only [eraseAdom, sat, ← and_assoc]
      apply intTransferExists (R := R)
      · intro j hj; exact (h j hj.1.1 hj.1.2).1.1
      · intro j
        simp only [R.ts_eq, intIndex_le]
        exact and_congr_right fun hj =>
          (ihq j ν (h (R.index j) ((intIndex_le R i j).mpr hj.1) hj.2).1.2).symm
      · intro j hj
        have hc := (h (R.index j) hj.1.1 hj.1.2).2
        simp only [← and_imp]
        apply intTransferForall (R := R)
        · intro k hk; exact (hc k hk.1 hk.2).1
        · intro k; simp only [intIndex_le, intIndex_lt]
        · intro k hk; exact ihp k ν (hc (R.index k) hk.1 hk.2).2

private def AllowsRat (h : Horizon) (d : ℚ) : Prop :=
  match h with | none => True | some q => d ≤ q

private theorem allowsRat_mono {h : Horizon} {a b : ℚ} (hab : a ≤ b) (hb : AllowsRat h b) :
    AllowsRat h a := by
  cases h
  · trivial
  · exact le_trans hab hb

private theorem allowsRat_add {a b : Horizon} {s t : ℚ} (ha : AllowsRat a s) (hb : AllowsRat b t) :
    AllowsRat (a.add b) (s + t) := by
  cases a <;> cases b <;> simp only [Horizon.add, AllowsRat] at *
  linarith

private theorem allowsRat_max_left {a b : Horizon} {d : ℚ} (h : AllowsRat a d) :
    AllowsRat (a.max b) d := by
  cases a <;> cases b <;> simp only [Horizon.max, AllowsRat] at *
  exact h.trans (le_max_left _ _)

private theorem allowsRat_max_right {a b : Horizon} {d : ℚ} (h : AllowsRat b d) :
    AllowsRat (a.max b) d := by
  cases a <;> cases b <;> simp only [Horizon.max, AllowsRat] at *
  exact h.trans (le_max_right _ _)

private theorem allowsRat_of_containsQ (I : Interval) {d : ℚ} (h : containsQ I d = true) :
    AllowsRat (upperSpan I) d := by
  have hu := (Bool.and_eq_true_iff.mp h).2
  cases hr : I.right with
  | infinite => simp [upperSpan, hr, AllowsRat]
  | finite b =>
      simp only [upperSpan, hr, AllowsRat]
      cases ho : I.rightOpen <;> simp [upperOkQ, hr, ho] at hu <;> linarith

private theorem upperSpan_allowsRat_zero (I : Interval) (wf : I.WellFormed) :
    AllowsRat (upperSpan I) 0 := by
  obtain ⟨x, hx⟩ := wf.2
  have hx0 : (0 : ℝ) ≤ x := I.nonnegative_of_contains_of_wellFormed wf hx
  have hu := ((CRV.contains_iff_lowerOk_and_upperOk I x).mp hx).2
  cases hr : I.right with
  | infinite => simp [upperSpan, hr, AllowsRat]
  | finite b =>
      simp only [upperSpan, hr, AllowsRat]
      have hxb : x ≤ (b : ℝ) := by
        cases ho : I.rightOpen with
        | closed => simpa [CRV.Interval.upperOk, hr, ho] using hu
        | «open» => exact le_of_lt (by simpa [CRV.Interval.upperOk, hr, ho] using hu)
      exact_mod_cast hx0.trans hxb

private def WithinRatHorizon {σ : Vocabulary} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (h : Horizon × Horizon) (j : Fin τ.len) : Prop :=
  AllowsRat h.1 (τ.ts i - τ.ts j) ∧ AllowsRat h.2 (τ.ts j - τ.ts i)

private theorem allowsRat_nonneg_of_wf {σ : Vocabulary} {V : Type} (φ : IntFormula σ V)
    (wf : φ.AllWellFormed) : AllowsRat (horizon φ).1 0 ∧ AllowsRat (horizon φ).2 0 := by
  induction φ with
  | atom _ | rel _ _ | tp _ => simp [horizon, AllowsRat]
  | neg p ih | exAdom p ih | exZ p ih => simpa only [horizon] using ih wf
  | conj p q ihp ihq | disj p q ihp ihq =>
      simp only [horizon]
      exact ⟨allowsRat_max_left (ihp wf.1).1, allowsRat_max_left (ihp wf.1).2⟩
  | prev I p ih | once I p ih =>
      simp only [horizon]
      exact ⟨by simpa using allowsRat_add (upperSpan_allowsRat_zero I wf.1) (ih wf.2).1, (ih wf.2).2⟩
  | next I p ih | eventually I p ih =>
      simp only [horizon]
      exact ⟨(ih wf.2).1, by simpa using allowsRat_add (upperSpan_allowsRat_zero I wf.1) (ih wf.2).2⟩
  | since I p q ihp ihq =>
      simp only [horizon]
      exact ⟨by simpa using allowsRat_add (upperSpan_allowsRat_zero I wf.1) (allowsRat_max_left (ihp wf.2.1).1),
        allowsRat_max_left (ihp wf.2.1).2⟩
  | «until» I p q ihp ihq =>
      simp only [horizon]
      exact ⟨allowsRat_max_left (ihp wf.2.1).1,
        by simpa using allowsRat_add (upperSpan_allowsRat_zero I wf.1) (allowsRat_max_left (ihp wf.2.1).2)⟩

private theorem covered_of_horizon_int {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (keep : Fin τ.len → Prop) (φ : IntFormula σ V) (wf : φ.AllWellFormed)
    (i : Fin τ.len) (hkeep : ∀ j, WithinRatHorizon τ i (horizon φ) j → keep j) :
    Covered τ keep φ i := by
  induction φ generalizing i with
  | atom _ | rel _ _ | tp _ => trivial
  | neg p ih | exAdom p ih | exZ p ih => exact ih wf i (by simpa [horizon] using hkeep)
  | conj p q ihp ihq | disj p q ihp ihq =>
      simp only [horizon] at hkeep
      exact ⟨ihp wf.1 i (fun j hj => hkeep j ⟨allowsRat_max_left hj.1, allowsRat_max_left hj.2⟩),
             ihq wf.2 i (fun j hj => hkeep j ⟨allowsRat_max_right hj.1, allowsRat_max_right hj.2⟩)⟩
  | prev I p ih =>
      simp only [horizon] at hkeep
      intro hpos hI
      let j : Fin τ.len := ⟨i.val - 1, by omega⟩
      have hji : j ≤ i := by
        change (⟨i.val - 1, _⟩ : Fin τ.len).val ≤ i.val
        dsimp
        omega
      have hb := allowsRat_of_containsQ I hI
      have hle : τ.ts j ≤ τ.ts i := τ.mono hji
      have sub (j' : Fin τ.len) (hj' : WithinRatHorizon τ j (horizon p) j') : keep j' := by
        apply hkeep j'
        constructor
        · have he : τ.ts i - τ.ts j' = (τ.ts i - τ.ts j) + (τ.ts j - τ.ts j') := by ring
          rw [he]; exact allowsRat_add hb hj'.1
        · exact allowsRat_mono (sub_le_sub_left hle _) hj'.2
      have hself : WithinRatHorizon τ j (horizon p) j := by
        simpa [WithinRatHorizon] using allowsRat_nonneg_of_wf p wf.2
      exact ⟨sub j hself, ih wf.2 j sub⟩
  | once I p ih =>
      simp only [horizon] at hkeep
      intro j hji hI
      have hb := allowsRat_of_containsQ I hI
      have hle : τ.ts j ≤ τ.ts i := τ.mono hji
      have sub (j' : Fin τ.len) (hj' : WithinRatHorizon τ j (horizon p) j') : keep j' := by
        apply hkeep j'
        constructor
        · have he : τ.ts i - τ.ts j' = (τ.ts i - τ.ts j) + (τ.ts j - τ.ts j') := by ring
          rw [he]; exact allowsRat_add hb hj'.1
        · exact allowsRat_mono (sub_le_sub_left hle _) hj'.2
      have hself : WithinRatHorizon τ j (horizon p) j := by
        simpa [WithinRatHorizon] using allowsRat_nonneg_of_wf p wf.2
      exact ⟨sub j hself, ih wf.2 j sub⟩
  | since I p q ihp ihq =>
      simp only [horizon] at hkeep
      intro j hji hI
      have hb := allowsRat_of_containsQ I hI
      have hle : τ.ts j ≤ τ.ts i := τ.mono hji
      have subq (j' : Fin τ.len) (hj' : WithinRatHorizon τ j (horizon q) j') : keep j' := by
        apply hkeep j'
        constructor
        · have he : τ.ts i - τ.ts j' = (τ.ts i - τ.ts j) + (τ.ts j - τ.ts j') := by ring
          rw [he]; exact allowsRat_add hb (allowsRat_max_right hj'.1)
        · exact allowsRat_max_right (allowsRat_mono (sub_le_sub_left hle _) hj'.2)
      have hselfq : WithinRatHorizon τ j (horizon q) j := by
        simpa [WithinRatHorizon] using allowsRat_nonneg_of_wf q wf.2.2
      refine ⟨⟨subq j hselfq, ihq wf.2.2 j subq⟩, ?_⟩
      intro k hjk hki
      have hle_k : τ.ts k ≤ τ.ts i := τ.mono hki
      have hk_past : AllowsRat (upperSpan I) (τ.ts i - τ.ts k) :=
        allowsRat_mono (sub_le_sub_left (τ.mono (le_of_lt hjk)) _) hb
      have subp (k' : Fin τ.len) (hk' : WithinRatHorizon τ k (horizon p) k') : keep k' := by
        apply hkeep k'
        constructor
        · have he : τ.ts i - τ.ts k' = (τ.ts i - τ.ts k) + (τ.ts k - τ.ts k') := by ring
          rw [he]; exact allowsRat_add hk_past (allowsRat_max_left hk'.1)
        · exact allowsRat_max_left (allowsRat_mono (sub_le_sub_left hle_k _) hk'.2)
      have hselfp : WithinRatHorizon τ k (horizon p) k := by
        simpa [WithinRatHorizon] using allowsRat_nonneg_of_wf p wf.2.1
      exact ⟨subp k hselfp, ihp wf.2.1 k subp⟩
  | next I p ih =>
      simp only [horizon] at hkeep
      intro hpos hI
      let j : Fin τ.len := ⟨i.val + 1, hpos⟩
      have hij : i ≤ j := by
        change i.val ≤ (⟨i.val + 1, hpos⟩ : Fin τ.len).val
        dsimp
        omega
      have hb := allowsRat_of_containsQ I hI
      have hle : τ.ts i ≤ τ.ts j := τ.mono hij
      have sub (j' : Fin τ.len) (hj' : WithinRatHorizon τ j (horizon p) j') : keep j' := by
        apply hkeep j'
        constructor
        · exact allowsRat_mono (sub_le_sub_right hle _) hj'.1
        · have he : τ.ts j' - τ.ts i = (τ.ts j - τ.ts i) + (τ.ts j' - τ.ts j) := by ring
          rw [he]; exact allowsRat_add hb hj'.2
      have hself : WithinRatHorizon τ j (horizon p) j := by
        simpa [WithinRatHorizon] using allowsRat_nonneg_of_wf p wf.2
      exact ⟨sub j hself, ih wf.2 j sub⟩
  | eventually I p ih =>
      simp only [horizon] at hkeep
      intro j hij hI
      have hb := allowsRat_of_containsQ I hI
      have hle : τ.ts i ≤ τ.ts j := τ.mono hij
      have sub (j' : Fin τ.len) (hj' : WithinRatHorizon τ j (horizon p) j') : keep j' := by
        apply hkeep j'
        constructor
        · exact allowsRat_mono (sub_le_sub_right hle _) hj'.1
        · have he : τ.ts j' - τ.ts i = (τ.ts j - τ.ts i) + (τ.ts j' - τ.ts j) := by ring
          rw [he]; exact allowsRat_add hb hj'.2
      have hself : WithinRatHorizon τ j (horizon p) j := by
        simpa [WithinRatHorizon] using allowsRat_nonneg_of_wf p wf.2
      exact ⟨sub j hself, ih wf.2 j sub⟩
  | «until» I p q ihp ihq =>
      simp only [horizon] at hkeep
      intro j hij hI
      have hb := allowsRat_of_containsQ I hI
      have hle : τ.ts i ≤ τ.ts j := τ.mono hij
      have subq (j' : Fin τ.len) (hj' : WithinRatHorizon τ j (horizon q) j') : keep j' := by
        apply hkeep j'
        constructor
        · exact allowsRat_max_right (allowsRat_mono (sub_le_sub_right hle _) hj'.1)
        · have he : τ.ts j' - τ.ts i = (τ.ts j - τ.ts i) + (τ.ts j' - τ.ts j) := by ring
          rw [he]; exact allowsRat_add hb (allowsRat_max_right hj'.2)
      have hselfq : WithinRatHorizon τ j (horizon q) j := by
        simpa [WithinRatHorizon] using allowsRat_nonneg_of_wf q wf.2.2
      refine ⟨⟨subq j hselfq, ihq wf.2.2 j subq⟩, ?_⟩
      intro k hik hkj
      have hle_k : τ.ts i ≤ τ.ts k := τ.mono hik
      have hk_fut : AllowsRat (upperSpan I) (τ.ts k - τ.ts i) :=
        allowsRat_mono (sub_le_sub_right (τ.mono (le_of_lt hkj)) _) hb
      have subp (k' : Fin τ.len) (hk' : WithinRatHorizon τ k (horizon p) k') : keep k' := by
        apply hkeep k'
        constructor
        · exact allowsRat_max_left (allowsRat_mono (sub_le_sub_right hle_k _) hk'.1)
        · have he : τ.ts k' - τ.ts i = (τ.ts k - τ.ts i) + (τ.ts k' - τ.ts k) := by ring
          rw [he]; exact allowsRat_add hk_fut (allowsRat_max_left hk'.2)
      have hselfp : WithinRatHorizon τ k (horizon p) k := by
        simpa [WithinRatHorizon] using allowsRat_nonneg_of_wf p wf.2.1
      exact ⟨subp k hselfp, ihp wf.2.1 k subp⟩

private def intSliceRestriction {σ : Vocabulary} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) :
    IntTraceRestriction τ (τ.window i dm dp hm hp) := by
  let hne := windowNonempty τ.clock i dm dp hm hp
  let lo := windowLo τ.clock i dm dp hne
  have hhi := windowHi_lt_len τ.clock i dm dp hne
  have hlo := windowLo_le_windowHi τ.clock i dm dp hne
  change windowHi τ.clock i dm dp hne < τ.len at hhi
  change lo ≤ windowHi τ.clock i dm dp hne at hlo
  refine ⟨lo, fun j => ⟨lo + j.val, ?_⟩, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩
  have hj := j.isLt
  change j.val < windowHi τ.clock i dm dp hne - lo + 1 at hj
  omega

theorem int_horizon_locality {σ : Vocabulary} {V : Type} [DecidableEq V]
    (τ : IntIndexedTrace σ) (i : Fin τ.len) (φ : IntFormula σ V) (ν : V → Int)
    (wf : φ.AllWellFormed) (hg : EventGuardedAdom φ)
    {dm dp : ℚ} (hh : horizon φ = (some dm, some dp)) (hm : 0 ≤ dm) (hp : 0 ≤ dp) :
    sat τ i ν φ ↔ sat (τ.window i dm dp hm hp) (τ.windowIndex i dm dp hm hp) ν φ := by
  let R := intSliceRestriction τ i dm dp hm hp
  have he : R.index (τ.windowIndex i dm dp hm hp) = i := by
    let hne := windowNonempty τ.clock i dm dp hm hp
    have hself := (mem_window_interval τ.clock i dm dp hne (mem_windowSet_self τ.clock i hm hp)).1
    apply Fin.ext
    rw [R.index_val]
    have hoff : R.offset = windowLo τ.clock i dm dp hne := rfl
    have hidx : (τ.windowIndex i dm dp hm hp).val = i.val - windowLo τ.clock i dm dp hne := rfl
    rw [hoff, hidx]
    omega
  have hc : Covered τ (fun j => j ∈ Set.range R.index) φ i := by
    refine covered_of_horizon_int τ _ φ wf i ?_
    intro j hj
    rw [hh] at hj
    have hw : j ∈ windowSet τ.clock i dm dp := by
      let j' : Fin τ.clock.len := ⟨j.val, j.isLt⟩
      have hw' : j' ∈ windowSet τ.clock i dm dp := by
        simp only [windowSet, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨h1, h2⟩ := hj
        simp only [AllowsRat] at h1 h2
        have hti : τ.clock.ts i = τ.ts i := rfl
        have htj : τ.clock.ts j' = τ.ts j := rfl
        rw [hti, htj]
        exact ⟨by linarith, by linarith⟩
      exact hw'
    let hne := windowNonempty τ.clock i dm dp hm hp
    have hint := mem_window_interval τ.clock i dm dp hne hw
    refine ⟨⟨j.val - windowLo τ.clock i dm dp hne, ?_⟩, ?_⟩
    · change j.val - windowLo τ.clock i dm dp hne < windowHi τ.clock i dm dp hne - windowLo τ.clock i dm dp hne + 1
      omega
    · apply Fin.ext
      rw [R.index_val]
      have hoff : R.offset = windowLo τ.clock i dm dp hne := rfl
      rw [hoff]
      change windowLo τ.clock i dm dp hne + (j.val - windowLo τ.clock i dm dp hne) = j.val
      omega
  have hc' : Covered τ (fun j => j ∈ Set.range R.index) φ (R.index (τ.windowIndex i dm dp hm hp)) := by
    rw [he]; exact hc
  have heq := sat_eraseAdom_iff_int R φ (τ.windowIndex i dm dp hm hp) ν hc'
  rw [he] at heq
  exact (guard_erase τ φ i ν hg).trans (heq.trans (guard_erase _ φ _ ν hg).symm)

/-! ## Scope Tightening for `exZ` -/

theorem exZ_disj {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) (p q : IntFormula σ (Option V)) :
    sat τ i ν (.exZ (.disj p q)) ↔ sat τ i ν (.disj (.exZ p) (.exZ q)) := by
  simp only [sat]
  exact ⟨fun ⟨a, ha⟩ => ha.elim (fun h => Or.inl ⟨a, h⟩) (fun h => Or.inr ⟨a, h⟩),
    fun h => h.elim (fun ⟨a, h⟩ => ⟨a, Or.inl h⟩) (fun ⟨a, h⟩ => ⟨a, Or.inr h⟩)⟩

theorem exZ_conj_indep {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) (p : IntFormula σ V) (q : IntFormula σ (Option V)) :
    sat τ i ν (.exZ (.conj (p.rename some) q)) ↔ sat τ i ν (.conj p (.exZ q)) := by
  simp only [sat, sat_rename]
  constructor
  · rintro ⟨a, hp, hq⟩; exact ⟨hp, a, hq⟩
  · rintro ⟨hp, a, hq⟩; exact ⟨a, hp, hq⟩

theorem exZ_once {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) (I : Interval) (p : IntFormula σ (Option V)) :
    sat τ i ν (.exZ (.once I p)) ↔ sat τ i ν (.once I (.exZ p)) := by
  simp only [sat]
  constructor
  · rintro ⟨a, j, hj, hI, hp⟩; exact ⟨j, hj, hI, a, hp⟩
  · rintro ⟨j, hj, hI, a, hp⟩; exact ⟨a, j, hj, hI, hp⟩

theorem exZ_eventually {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) (I : Interval) (p : IntFormula σ (Option V)) :
    sat τ i ν (.exZ (.eventually I p)) ↔ sat τ i ν (.eventually I (.exZ p)) := by
  simp only [sat]
  constructor
  · rintro ⟨a, j, hj, hI, hp⟩; exact ⟨j, hj, hI, a, hp⟩
  · rintro ⟨j, hj, hI, a, hp⟩; exact ⟨a, j, hj, hI, hp⟩

theorem exZ_prev {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) (I : Interval) (p : IntFormula σ (Option V)) :
    sat τ i ν (.exZ (.prev I p)) ↔ sat τ i ν (.prev I (.exZ p)) := by
  simp only [sat]
  constructor
  · rintro ⟨a, hi, hI, hp⟩; exact ⟨hi, hI, a, hp⟩
  · rintro ⟨hi, hI, a, hp⟩; exact ⟨a, hi, hI, hp⟩

theorem exZ_next {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) (I : Interval) (p : IntFormula σ (Option V)) :
    sat τ i ν (.exZ (.next I p)) ↔ sat τ i ν (.next I (.exZ p)) := by
  simp only [sat]
  constructor
  · rintro ⟨a, hi, hI, hp⟩; exact ⟨hi, hI, a, hp⟩
  · rintro ⟨hi, hI, a, hp⟩; exact ⟨a, hi, hI, hp⟩

def lowerIntPoly (f : V → Option W) (g : W → V)
    (inv : ∀ v w, f v = some w → g w = v) :
    (p : IntPoly V) → Option {q : IntPoly W // q.rename g = p}
  | .const c => some ⟨.const c, rfl⟩
  | .var v =>
      match h : f v with
      | none => none
      | some w => some ⟨.var w, by simp [IntPoly.rename, inv v w h]⟩
  | .add a b => do
      let a' ← lowerIntPoly f g inv a
      let b' ← lowerIntPoly f g inv b
      return ⟨.add a'.val b'.val, by simp [IntPoly.rename, a'.property, b'.property]⟩
  | .sub a b => do
      let a' ← lowerIntPoly f g inv a
      let b' ← lowerIntPoly f g inv b
      return ⟨.sub a'.val b'.val, by simp [IntPoly.rename, a'.property, b'.property]⟩
  | .mul a b => do
      let a' ← lowerIntPoly f g inv a
      let b' ← lowerIntPoly f g inv b
      return ⟨.mul a'.val b'.val, by simp [IntPoly.rename, a'.property, b'.property]⟩

def lowerIntAtom (f : V → Option W) (g : W → V)
    (inv : ∀ v w, f v = some w → g w = v) :
    (a : IntArithAtom V) → Option {b : IntArithAtom W // b.rename g = a}
  | .cmp op a b => do
      let a' ← lowerIntPoly f g inv a
      let b' ← lowerIntPoly f g inv b
      return ⟨.cmp op a'.val b'.val, by simp [IntArithAtom.rename, a'.property, b'.property]⟩
  | .congr e m hm r => do
      let e' ← lowerIntPoly f g inv e
      return ⟨.congr e'.val m hm r, by simp [IntArithAtom.rename, e'.property]⟩

def liftIntLower (f : V → Option W) : Option V → Option (Option W)
  | none => some none
  | some v => (f v).map some

theorem liftIntLower_inverse (f : V → Option W) (g : W → V)
    (h : ∀ v w, f v = some w → g w = v) (v : Option V) (w : Option W)
    (he : liftIntLower f v = some w) : w.map g = v := by
  cases v with
  | none => cases he; rfl
  | some v =>
      simp only [liftIntLower, Option.map_eq_some_iff] at he
      obtain ⟨x, hx, rfl⟩ := he
      simp [h v x hx]

def lowerIntFormula {σ : Vocabulary} :
    {V W : Type} → (p : IntFormula σ V) → (f : V → Option W) → (g : W → V) →
      (∀ v w, f v = some w → g w = v) → Option {q : IntFormula σ W // q.rename g = p}
  | _, _, .atom a, f, g, inv =>
      (lowerIntAtom f g inv a).map fun q => ⟨.atom q.val, by simp [rename, q.property]⟩
  | _, _, .tp v, f, g, inv =>
      match h : f v with
      | none => none
      | some w => some ⟨.tp w, by simp [rename, inv v w h]⟩
  | _, _, .rel r xs, f, g, inv =>
      if h : ∀ j, (f (xs j)).isSome then
        some ⟨.rel r (fun j => (f (xs j)).get (h j)), by
          simp only [rename]; congr 1; funext j; exact inv _ _ (Option.some_get _).symm⟩
      else none
  | _, _, .neg p, f, g, inv => do
      let p' ← lowerIntFormula p f g inv
      return ⟨.neg p'.val, by simp [rename, p'.property]⟩
  | _, _, .conj p q, f, g, inv => do
      let p' ← lowerIntFormula p f g inv
      let q' ← lowerIntFormula q f g inv
      return ⟨.conj p'.val q'.val, by simp [rename, p'.property, q'.property]⟩
  | _, _, .disj p q, f, g, inv => do
      let p' ← lowerIntFormula p f g inv
      let q' ← lowerIntFormula q f g inv
      return ⟨.disj p'.val q'.val, by simp [rename, p'.property, q'.property]⟩
  | _, _, .prev I p, f, g, inv => do
      let p' ← lowerIntFormula p f g inv
      return ⟨.prev I p'.val, by simp [rename, p'.property]⟩
  | _, _, .once I p, f, g, inv => do
      let p' ← lowerIntFormula p f g inv
      return ⟨.once I p'.val, by simp [rename, p'.property]⟩
  | _, _, .since I p q, f, g, inv => do
      let p' ← lowerIntFormula p f g inv
      let q' ← lowerIntFormula q f g inv
      return ⟨.since I p'.val q'.val, by simp [rename, p'.property, q'.property]⟩
  | _, _, .next I p, f, g, inv => do
      let p' ← lowerIntFormula p f g inv
      return ⟨.next I p'.val, by simp [rename, p'.property]⟩
  | _, _, .eventually I p, f, g, inv => do
      let p' ← lowerIntFormula p f g inv
      return ⟨.eventually I p'.val, by simp [rename, p'.property]⟩
  | _, _, .until I p q, f, g, inv => do
      let p' ← lowerIntFormula p f g inv
      let q' ← lowerIntFormula q f g inv
      return ⟨.until I p'.val q'.val, by simp [rename, p'.property, q'.property]⟩
  | _, _, .exAdom p, f, g, inv => do
      let p' ← lowerIntFormula p (liftIntLower f) (Option.map g) (liftIntLower_inverse f g inv)
      return ⟨.exAdom p'.val, by simp [rename, p'.property]⟩
  | _, _, .exZ p, f, g, inv => do
      let p' ← lowerIntFormula p (liftIntLower f) (Option.map g) (liftIntLower_inverse f g inv)
      return ⟨.exZ p'.val, by simp [rename, p'.property]⟩

def lowerSomeInt (p : IntFormula σ (Option V)) :
    Option {q : IntFormula σ V // q.rename some = p} :=
  lowerIntFormula p id some (fun _ _ h => h.symm)

def pushIntStep (again : IntFormula σ (Option V) → IntFormula σ V) :
    IntFormula σ (Option V) → IntFormula σ V
  | .disj p q => .disj (again p) (again q)
  | .conj p q =>
      match lowerSomeInt p with
      | some p' => .conj p'.val (again q)
      | none => .exZ (.conj p q)
  | .once I p => .once I (again p)
  | .eventually I p => .eventually I (again p)
  | .prev I p => .prev I (again p)
  | .next I p => .next I (again p)
  | p => .exZ p

private theorem pushIntStep_sound (τ : IntIndexedTrace σ) (ν : V → Int)
    (again : IntFormula σ (Option V) → IntFormula σ V)
    (ih : ∀ i p, sat τ i ν (again p) ↔ sat τ i ν (.exZ p))
    (i : Fin τ.len) (p : IntFormula σ (Option V)) :
    sat τ i ν (pushIntStep again p) ↔ sat τ i ν (.exZ p) := by
  cases p with
  | atom _ | rel _ _ | tp _ | neg _ | since _ _ _ | «until» _ _ _ | exAdom _ | exZ _ => rfl
  | conj p q =>
      rw [pushIntStep]
      split
      · rename_i p' h
        calc
          _ ↔ sat τ i ν (.conj p'.val (.exZ q)) := and_congr Iff.rfl (ih i q)
          _ ↔ sat τ i ν (.exZ (.conj (p'.val.rename some) q)) := (exZ_conj_indep τ i ν p'.val q).symm
          _ ↔ _ := by rw [p'.property]
      · rfl
  | disj p q => exact (or_congr (ih i p) (ih i q)).trans (exZ_disj τ i ν p q).symm
  | prev I p => refine Iff.trans ?_ (exZ_prev τ i ν I p).symm; simp only [pushIntStep, sat, ih]
  | once I p => refine Iff.trans ?_ (exZ_once τ i ν I p).symm; simp only [pushIntStep, sat, ih]
  | next I p => refine Iff.trans ?_ (exZ_next τ i ν I p).symm; simp only [pushIntStep, sat, ih]
  | eventually I p => refine Iff.trans ?_ (exZ_eventually τ i ν I p).symm; simp only [pushIntStep, sat, ih]

def pushIntFuel : Nat → IntFormula σ (Option V) → IntFormula σ V
  | 0 => IntFormula.exZ
  | n + 1 => pushIntStep (pushIntFuel n)

private theorem pushIntFuel_sound (τ : IntIndexedTrace σ) (ν : V → Int) (n : Nat) :
    ∀ i p, sat τ i ν (pushIntFuel n p) ↔ sat τ i ν (.exZ p) := by
  induction n with
  | zero => intros; rfl
  | succ n ih => exact pushIntStep_sound τ ν _ ih

def pushIntDepth : IntFormula σ V → Nat
  | .disj p q => max (pushIntDepth p) (pushIntDepth q) + 1
  | .conj _ q => pushIntDepth q + 1
  | .prev _ p | .once _ p | .next _ p | .eventually _ p => pushIntDepth p + 1
  | _ => 0

def pushInt (p : IntFormula σ (Option V)) : IntFormula σ V :=
  pushIntFuel (pushIntDepth p) p

theorem pushInt_sound (τ : IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int)
    (p : IntFormula σ (Option V)) : sat τ i ν (pushInt p) ↔ sat τ i ν (.exZ p) :=
  pushIntFuel_sound τ ν (pushIntDepth p) i p

def tightenIntScopes {σ : Vocabulary} {V : Type} : IntFormula σ V → IntFormula σ V
  | .atom a => .atom a
  | .rel r xs => .rel r xs
  | .tp v => .tp v
  | .neg p => .neg (tightenIntScopes p)
  | .conj p q => .conj (tightenIntScopes p) (tightenIntScopes q)
  | .disj p q => .disj (tightenIntScopes p) (tightenIntScopes q)
  | .prev I p => .prev I (tightenIntScopes p)
  | .once I p => .once I (tightenIntScopes p)
  | .since I p q => .since I (tightenIntScopes p) (tightenIntScopes q)
  | .next I p => .next I (tightenIntScopes p)
  | .eventually I p => .eventually I (tightenIntScopes p)
  | .until I p q => .until I (tightenIntScopes p) (tightenIntScopes q)
  | .exAdom p => .exAdom (tightenIntScopes p)
  | .exZ p => pushInt (tightenIntScopes p)

theorem tightenIntScopes_sound {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) (p : IntFormula σ V) :
    sat τ i ν (tightenIntScopes p) ↔ sat τ i ν p := by
  induction p generalizing i with
  | atom _ | rel _ _ | tp _ => rfl
  | neg _ ih => simp [tightenIntScopes, sat, ih]
  | conj _ _ ihp ihq | disj _ _ ihp ihq => simp [tightenIntScopes, sat, ihp, ihq]
  | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih =>
      simp [tightenIntScopes, sat, ih]
  | since _ _ _ ihp ihq | «until» _ _ _ ihp ihq =>
      simp [tightenIntScopes, sat, ihp, ihq]
  | exAdom _ ih =>
      simp only [tightenIntScopes, sat]
      exact exists_congr fun a => and_congr_right fun _ => ih i (intExtend ν a)
  | exZ p ih =>
      simp only [tightenIntScopes]
      rw [pushInt_sound τ i ν (tightenIntScopes p)]
      simp only [sat]
      exact exists_congr fun a => ih i (intExtend ν a)

end IntFormula

/-! ## Compiled Affine & Parametric Integer Plans -/

def intPolyConstant : IntPoly V → Option Int
  | .const c => some c
  | .var _ => none
  | .add a b => return (← intPolyConstant a) + (← intPolyConstant b)
  | .sub a b => return (← intPolyConstant a) - (← intPolyConstant b)
  | .mul a b => return (← intPolyConstant a) * (← intPolyConstant b)

private theorem intPolyConstant_sound (ν : V → Int) {p : IntPoly V} {c : Int}
    (h : intPolyConstant p = some c) : p.eval ν = c := by
  induction p generalizing c <;>
    simp only [intPolyConstant, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, reduceCtorEq] at h
  case const r => exact h ▸ rfl
  all_goals
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [IntPoly.eval, *]

def compileIntAffineExpr : IntPoly V → Option (ConstIntAffineExpr V)
  | .const c => some (.const c)
  | .var v => some (.var v)
  | .add a b => return .add (← compileIntAffineExpr a) (← compileIntAffineExpr b)
  | .sub a b => return .sub (← compileIntAffineExpr a) (← compileIntAffineExpr b)
  | .mul a b =>
      match intPolyConstant a with
      | some c => return .smul c (← compileIntAffineExpr b)
      | none => do
          let c ← intPolyConstant b
          return .smul c (← compileIntAffineExpr a)

theorem compileIntAffineExpr_sound (ν : V → Int) {p : IntPoly V} {a : ConstIntAffineExpr V}
    (h : compileIntAffineExpr p = some a) : a.eval ν = p.eval ν := by
  induction p generalizing a with
  | const c => cases h; rfl
  | var v => cases h; rfl
  | add p q ihp ihq =>
      simp only [compileIntAffineExpr, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [ConstIntAffineExpr.eval, IntPoly.eval, ihp ha, ihq hb]
  | sub p q ihp ihq =>
      simp only [compileIntAffineExpr, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [ConstIntAffineExpr.eval, IntPoly.eval, ihp ha, ihq hb]
  | mul p q ihp ihq =>
      cases hr : intPolyConstant p with
      | some r =>
          rw [compileIntAffineExpr, hr] at h
          simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at h
          obtain ⟨b, hb, rfl⟩ := h
          simp [ConstIntAffineExpr.eval, IntPoly.eval, ihq hb, intPolyConstant_sound ν hr]
      | none =>
          rw [compileIntAffineExpr, hr] at h
          simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at h
          obtain ⟨r, hr', b, hb, rfl⟩ := h
          simp [ConstIntAffineExpr.eval, IntPoly.eval, ihp hb, intPolyConstant_sound ν hr', mul_comm]

def compileIntAtom : IntArithAtom V → Option (ConstIntAtom V)
  | .cmp op a b => return .cmp op (← compileIntAffineExpr a) (← compileIntAffineExpr b)
  | .congr e m hm r => return .congr (← compileIntAffineExpr e) m hm r

theorem compileIntAtom_sound (ν : V → Int) {p : IntArithAtom V} {a : ConstIntAtom V}
    (h : compileIntAtom p = some a) : a.eval ν ↔ p.eval ν := by
  cases p with
  | cmp op x y =>
      simp only [compileIntAtom, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [ConstIntAtom.eval, IntArithAtom.eval, compileIntAffineExpr_sound ν ha,
        compileIntAffineExpr_sound ν hb]
  | congr e m hm r =>
      simp only [compileIntAtom, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨e', he, rfl⟩ := h
      simp [ConstIntAtom.eval, IntArithAtom.eval, compileIntAffineExpr_sound ν he]

structure ParamIntSplit (V : Type) where
  slope : Option (IntPoly V)
  intercept : IntPoly V

def evalParamSlope (ν : V → Int) : Option (IntPoly V) → Int
  | none => 0
  | some p => p.eval ν

def decomposeParamInt : IntPoly (Option V) → Option (ParamIntSplit V)
  | .const c => some ⟨none, .const c⟩
  | .var none => some ⟨some (.const 1), .const 0⟩
  | .var (some v) => some ⟨none, .var v⟩
  | .add a b => do
      let sa ← decomposeParamInt a; let sb ← decomposeParamInt b
      let slope := match sa.slope, sb.slope with
        | none, none => none | some p, none => some p
        | none, some q => some q | some p, some q => some (.add p q)
      pure ⟨slope, .add sa.intercept sb.intercept⟩
  | .sub a b => do
      let sa ← decomposeParamInt a; let sb ← decomposeParamInt b
      let slope := match sa.slope, sb.slope with
        | none, none => none | some p, none => some p
        | none, some q => some (.sub (.const 0) q) | some p, some q => some (.sub p q)
      pure ⟨slope, .sub sa.intercept sb.intercept⟩
  | .mul a b => do
      let sa ← decomposeParamInt a; let sb ← decomposeParamInt b
      match sa.slope, sb.slope with
      | some _, some _ => none
      | none, none => pure ⟨none, .mul sa.intercept sb.intercept⟩
      | none, some qb => pure ⟨some (.mul sa.intercept qb), .mul sa.intercept sb.intercept⟩
      | some qa, none => pure ⟨some (.mul sb.intercept qa), .mul sb.intercept sa.intercept⟩

private theorem decomposeParamInt_sound (ν : V → Int) (z : Int) {p : IntPoly (Option V)}
    {s : ParamIntSplit V} (h : decomposeParamInt p = some s) :
    p.eval (intExtend ν z) = evalParamSlope ν s.slope * z + s.intercept.eval ν := by
  induction p generalizing s with
  | const c =>
      cases h; simp [IntPoly.eval, evalParamSlope]
  | var v =>
      cases v <;> simp only [decomposeParamInt, Option.some.injEq] at h <;> subst s <;>
        simp [IntPoly.eval, evalParamSlope, intExtend]
  | add a b iha ihb =>
      simp only [decomposeParamInt, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨sa, hsa, sb, hsb, rfl⟩ := h
      rw [IntPoly.eval, iha hsa, ihb hsb]
      cases h1 : sa.slope <;> cases h2 : sb.slope <;>
        simp [evalParamSlope, IntPoly.eval] <;> ring
  | sub a b iha ihb =>
      simp only [decomposeParamInt, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨sa, hsa, sb, hsb, rfl⟩ := h
      rw [IntPoly.eval, iha hsa, ihb hsb]
      cases h1 : sa.slope <;> cases h2 : sb.slope <;>
        simp [evalParamSlope, IntPoly.eval] <;> ring
  | mul a b iha ihb =>
      simp only [decomposeParamInt, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff] at h
      obtain ⟨sa, hsa, sb, hsb, hm⟩ := h
      cases h1 : sa.slope <;> cases h2 : sb.slope <;> simp [h1, h2] at hm
      · subst s; rw [IntPoly.eval, iha hsa, ihb hsb]; simp [evalParamSlope, IntPoly.eval, h1, h2]
      · subst s; rw [IntPoly.eval, iha hsa, ihb hsb]; simp [evalParamSlope, IntPoly.eval, h1, h2]; ring
      · subst s; rw [IntPoly.eval, iha hsa, ihb hsb]; simp [evalParamSlope, IntPoly.eval, h1, h2]; ring

inductive ParametricLiaAtom (V : Type) where
  | cmp (slope : Option (IntPoly V)) (bound : IntPoly V) (op : CmpOp)
  | congr (slope : Option (IntPoly V)) (intercept : IntPoly V)
      (modulus : Nat) (modulus_pos : 0 < modulus) (rem : Int)

namespace ParametricLiaAtom

def compile {V : Type} : IntArithAtom (Option V) → Option (ParametricLiaAtom V)
  | .cmp op lhs rhs => do
      let split ← decomposeParamInt (.sub lhs rhs)
      pure (.cmp split.slope (.sub (.const 0) split.intercept) op)
  | .congr e m hm r => do
      let split ← decomposeParamInt e
      pure (.congr split.slope split.intercept m hm r)

def instantiate {V : Type} (ν : V → Int) : ParametricLiaAtom V → BoolLIA
  | .cmp slope bound op => .cmp ⟨evalParamSlope ν slope, bound.eval ν, op⟩
  | .congr slope intercept m hm r => .congr ⟨evalParamSlope ν slope, intercept.eval ν, m, hm, r⟩

theorem compile_sound {V : Type} (a : IntArithAtom (Option V)) (pa : ParametricLiaAtom V)
    (h : compile a = some pa) (ν : V → Int) (z : Int) :
    (pa.instantiate ν).eval z ↔ a.eval (intExtend ν z) := by
  cases a with
  | cmp op lhs rhs =>
      simp only [compile, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨split, hs, rfl⟩ := h
      have hd := decomposeParamInt_sound ν z hs
      simp only [IntPoly.eval] at hd
      simp only [instantiate, BoolLIA.eval, LinearIntAtom1D.eval, IntPoly.eval, IntArithAtom.eval]
      cases op <;> simp only [CmpOp.eval] <;> omega
  | congr e m hm r =>
      simp only [compile, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨split, hs, rfl⟩ := h
      have he := decomposeParamInt_sound ν z hs
      simp only [instantiate, BoolLIA.eval, CongrIntAtom1D.eval, IntArithAtom.eval, he]

end ParametricLiaAtom

inductive ParametricLiaMatrix (V : Type) where
  | atom (a : ParametricLiaAtom V)
  | neg (p : ParametricLiaMatrix V)
  | conj (p q : ParametricLiaMatrix V)
  | disj (p q : ParametricLiaMatrix V)

namespace ParametricLiaMatrix

def compile {V : Type} : IntFormula σ (Option V) → Option (ParametricLiaMatrix V)
  | .atom a => (ParametricLiaAtom.compile a).map ParametricLiaMatrix.atom
  | .neg p => (compile p).map ParametricLiaMatrix.neg
  | .conj p q => do pure (.conj (← compile p) (← compile q))
  | .disj p q => do pure (.disj (← compile p) (← compile q))
  | _ => none

def instantiate {V : Type} (ν : V → Int) : ParametricLiaMatrix V → BoolLIA
  | .atom a => a.instantiate ν
  | .neg p => .neg (instantiate ν p)
  | .conj p q => .conj (instantiate ν p) (instantiate ν q)
  | .disj p q => .disj (instantiate ν p) (instantiate ν q)

theorem compile_sound {V : Type} (p : IntFormula σ (Option V)) (m : ParametricLiaMatrix V)
    (h : compile p = some m) (τ : IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int) (z : Int) :
    (m.instantiate ν).eval z ↔ p.sat τ i (intExtend ν z) := by
  induction m generalizing p <;> cases p <;>
    simp only [compile, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, atom.injEq, neg.injEq, conj.injEq, disj.injEq,
      reduceCtorEq, and_false, exists_false] at h
  case atom.atom a' a =>
      obtain ⟨pa, ha, rfl⟩ := h
      exact ParametricLiaAtom.compile_sound _ pa ha ν z
  case neg.neg _ ih p =>
      obtain ⟨_, hp, rfl⟩ := h
      exact not_congr (ih p hp)
  case conj.conj _ _ ihp ihq p q =>
      obtain ⟨_, hp, _, hq, rfl, rfl⟩ := h
      exact and_congr (ihp p hp) (ihq q hq)
  case disj.disj _ _ ihp ihq p q =>
      obtain ⟨_, hp, _, hq, rfl, rfl⟩ := h
      exact or_congr (ihp p hp) (ihq q hq)

end ParametricLiaMatrix

inductive LiaQueryPlan (σ : Vocabulary) : Type → Type 1 where
  | atom {V : Type} : ConstIntAtom V → LiaQueryPlan σ V
  | rel {V : Type} : (r : σ.Rel) → (Fin (σ.arity r) → ConstIntAffineExpr V) → LiaQueryPlan σ V
  | tp {V : Type} : V → LiaQueryPlan σ V
  | neg {V : Type} : LiaQueryPlan σ V → LiaQueryPlan σ V
  | conj {V : Type} : LiaQueryPlan σ V → LiaQueryPlan σ V → LiaQueryPlan σ V
  | disj {V : Type} : LiaQueryPlan σ V → LiaQueryPlan σ V → LiaQueryPlan σ V
  | adom {V : Type} : LiaQueryPlan σ (Option V) → LiaQueryPlan σ V
  | project {V : Type} : LiaQueryPlan σ (Option V) → LiaQueryPlan σ V
  | prev {V : Type} : Interval → LiaQueryPlan σ V → LiaQueryPlan σ V
  | once {V : Type} : Interval → LiaQueryPlan σ V → LiaQueryPlan σ V
  | since {V : Type} : Interval → LiaQueryPlan σ V → LiaQueryPlan σ V → LiaQueryPlan σ V
  | next {V : Type} : Interval → LiaQueryPlan σ V → LiaQueryPlan σ V
  | eventually {V : Type} : Interval → LiaQueryPlan σ V → LiaQueryPlan σ V
  | until {V : Type} : Interval → LiaQueryPlan σ V → LiaQueryPlan σ V → LiaQueryPlan σ V

def instantiateIntTuple {σ : Vocabulary} {r : σ.Rel} (xs : Fin (σ.arity r) → ConstIntAffineExpr V)
    (a : Fin (σ.arity r) → Int) : QFIntFormula V :=
  andAll ((List.finRange (σ.arity r)).map
    (fun k => .atom (.cmp .eq (xs k) (.const (a k)))))

def instantiateIntRel (τ : IntIndexedTrace σ) (i : Fin τ.len) (positive : Bool)
    (r : σ.Rel) (xs : Fin (σ.arity r) → ConstIntAffineExpr V) : QFIntFormula V :=
  let rows := orAll ((τ.snapshot i r).map (instantiateIntTuple xs))
  if positive then rows else .neg rows

theorem instantiateIntRel_sound (τ : IntIndexedTrace σ) (i : Fin τ.len) (positive : Bool)
    (r : σ.Rel) (xs : Fin (σ.arity r) → ConstIntAffineExpr V) (ν : V → Int) :
    (instantiateIntRel τ i positive r xs).sat ν ↔
      (if positive then τ.Holds i r (fun k => (xs k).eval ν)
        else ¬ τ.Holds i r (fun k => (xs k).eval ν)) := by
  have hp : (orAll ((τ.snapshot i r).map (instantiateIntTuple xs))).sat ν ↔
      τ.Holds i r (fun k => (xs k).eval ν) := by
    rw [sat_orAll]
    simp only [instantiateIntTuple, IntIndexedTrace.Holds, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, htup⟩
      rw [sat_andAll] at htup
      have hfun : a = fun k => (xs k).eval ν := by
        funext k
        have hk := htup _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
        exact ((by simpa [sat, ConstIntAtom.eval, ConstIntAffineExpr.eval, CmpOp.eval] using hk : (xs k).eval ν = a k)).symm
      simpa [hfun] using ha
    · intro ha
      refine ⟨_, ⟨fun k => (xs k).eval ν, ha, rfl⟩, (sat_andAll ν _).mpr ?_⟩
      simp only [List.mem_map]
      rintro _ ⟨k, _, rfl⟩
      simp [sat, ConstIntAtom.eval, ConstIntAffineExpr.eval, CmpOp.eval]
  cases positive <;> simp [instantiateIntRel, sat, hp]

def liaWindowMap (valid : Fin n → Prop) [DecidablePred valid] (f : Fin n → α) : List α :=
  ((List.finRange n).filter (fun j => decide (valid j))).map f

def instantiateLiaPlan (τ : IntIndexedTrace σ) (i : Fin τ.len) :
    LiaQueryPlan σ V → QFIntFormula V
  | .atom a => .atom a
  | .rel r xs => instantiateIntRel τ i true r xs
  | .tp v => .atom (.cmp .eq (.var v) (.const (τ.baseIdx + i.val : Int)))
  | .neg p => .neg (instantiateLiaPlan τ i p)
  | .conj p q => .conj (instantiateLiaPlan τ i p) (instantiateLiaPlan τ i q)
  | .disj p q => .disj (instantiateLiaPlan τ i p) (instantiateLiaPlan τ i q)
  | .adom p => orAll (τ.dataValues.map (fun a => (instantiateLiaPlan τ i p).subst (.const a)))
  | .project p => symbolicElimLia1 (instantiateLiaPlan τ i p)
  | .prev I p =>
      if 0 < i.val then
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        if containsQ I (τ.ts i - τ.ts j) then instantiateLiaPlan τ j p else falsum
      else falsum
  | .next I p =>
      if h : i.val + 1 < τ.len then
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        if containsQ I (τ.ts j - τ.ts i) then instantiateLiaPlan τ j p else falsum
      else falsum
  | .once I p => orAll (liaWindowMap (fun j => j ≤ i ∧ containsQ I (τ.ts i - τ.ts j) = true)
      (fun j => instantiateLiaPlan τ j p))
  | .eventually I p => orAll (liaWindowMap (fun j => i ≤ j ∧ containsQ I (τ.ts j - τ.ts i) = true)
      (fun j => instantiateLiaPlan τ j p))
  | .since I p q => orAll (liaWindowMap (fun j => j ≤ i ∧ containsQ I (τ.ts i - τ.ts j) = true)
      (fun j => .conj (instantiateLiaPlan τ j q)
        (andAll (liaWindowMap (fun k => j < k ∧ k ≤ i) (fun k => instantiateLiaPlan τ k p)))))
  | .until I p q => orAll (liaWindowMap (fun j => i ≤ j ∧ containsQ I (τ.ts j - τ.ts i) = true)
      (fun j => .conj (instantiateLiaPlan τ j q)
        (andAll (liaWindowMap (fun k => i ≤ k ∧ k < j) (fun k => instantiateLiaPlan τ k p)))))

def LiaQueryPlan.sat {σ : Vocabulary} (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) : LiaQueryPlan σ V → Prop
  | .atom a => a.eval ν
  | .rel r xs => τ.Holds i r (fun k => (xs k).eval ν)
  | .tp v => (τ.baseIdx + i.val : Int) = ν v
  | .neg p => ¬ p.sat τ i ν
  | .conj p q => p.sat τ i ν ∧ q.sat τ i ν
  | .disj p q => p.sat τ i ν ∨ q.sat τ i ν
  | .project p => ∃ a : Int, p.sat τ i (intExtend ν a)
  | .adom p => ∃ a ∈ τ.dataValues, p.sat τ i (intExtend ν a)
  | .prev I p => ∃ _h : 0 < i.val,
      let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      containsQ I (τ.ts i - τ.ts j) = true ∧ p.sat τ j ν
  | .once I p => ∃ j : Fin τ.len, j ≤ i ∧
      containsQ I (τ.ts i - τ.ts j) = true ∧ p.sat τ j ν
  | .since I p q => ∃ j : Fin τ.len, j ≤ i ∧
      containsQ I (τ.ts i - τ.ts j) = true ∧ q.sat τ j ν ∧
      ∀ k : Fin τ.len, j < k → k ≤ i → p.sat τ k ν
  | .next I p => ∃ h : i.val + 1 < τ.len,
      let j : Fin τ.len := ⟨i.val + 1, h⟩
      containsQ I (τ.ts j - τ.ts i) = true ∧ p.sat τ j ν
  | .eventually I p => ∃ j : Fin τ.len, i ≤ j ∧
      containsQ I (τ.ts j - τ.ts i) = true ∧ p.sat τ j ν
  | .until I p q => ∃ j : Fin τ.len, i ≤ j ∧
      containsQ I (τ.ts j - τ.ts i) = true ∧ q.sat τ j ν ∧
      ∀ k : Fin τ.len, i ≤ k → k < j → p.sat τ k ν

theorem instantiateLiaPlan_sound (τ : IntIndexedTrace σ) (p : LiaQueryPlan σ V)
    (i : Fin τ.len) (ν : V → Int) :
    (instantiateLiaPlan τ i p).sat ν ↔ p.sat τ i ν := by
  induction p generalizing i with
  | atom _ => rfl
  | rel r xs => exact instantiateIntRel_sound τ i true r xs ν
  | tp v => simp [instantiateLiaPlan, LiaQueryPlan.sat, sat, ConstIntAtom.eval,
      ConstIntAffineExpr.eval, CmpOp.eval, eq_comm]
  | neg _ ih => simp [instantiateLiaPlan, sat, LiaQueryPlan.sat, ih]
  | conj _ _ ihp ihq | disj _ _ ihp ihq => simp [instantiateLiaPlan, sat, LiaQueryPlan.sat, ihp, ihq]
  | adom p ih =>
      simp only [instantiateLiaPlan, sat_orAll, List.mem_map, LiaQueryPlan.sat]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hs⟩
        rw [QFIntFormula.sat_subst] at hs
        exact ⟨a, ha, (ih i (intExtend ν a)).mp hs⟩
      · rintro ⟨a, ha, hs⟩
        exact ⟨_, ⟨a, ha, rfl⟩, (QFIntFormula.sat_subst _ ν _).mpr ((ih i (intExtend ν a)).mpr hs)⟩
  | project p ih =>
      simp only [instantiateLiaPlan, symbolicElimLia1_sound, LiaQueryPlan.sat]
      exact exists_congr fun z => ih i (intExtend ν z)
  | prev I p ih =>
      simp only [instantiateLiaPlan, LiaQueryPlan.sat]
      split_ifs with h0 hc
      · exact ⟨fun hs => ⟨h0, hc, (ih _ ν).mp hs⟩, fun ⟨_, _, hs⟩ => (ih _ ν).mpr hs⟩
      · simp [hc]
      · simp [h0]
  | next I p ih =>
      simp only [instantiateLiaPlan, LiaQueryPlan.sat]
      split_ifs with h1 hc
      · exact ⟨fun hs => ⟨h1, hc, (ih _ ν).mp hs⟩, fun ⟨_, _, hs⟩ => (ih _ ν).mpr hs⟩
      · simp [hc]
      · simp [h1]
  | once I p ih =>
      simp only [instantiateLiaPlan, liaWindowMap, sat_orAll, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, LiaQueryPlan.sat]
      constructor
      · rintro ⟨_, ⟨j, ⟨hj, hc⟩, rfl⟩, hp⟩; exact ⟨j, hj, hc, (ih j ν).mp hp⟩
      · rintro ⟨j, hj, hc, hp⟩; exact ⟨_, ⟨j, ⟨hj, hc⟩, rfl⟩, (ih j ν).mpr hp⟩
  | eventually I p ih =>
      simp only [instantiateLiaPlan, liaWindowMap, sat_orAll, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, LiaQueryPlan.sat]
      constructor
      · rintro ⟨_, ⟨j, ⟨hj, hc⟩, rfl⟩, hp⟩; exact ⟨j, hj, hc, (ih j ν).mp hp⟩
      · rintro ⟨j, hj, hc, hp⟩; exact ⟨_, ⟨j, ⟨hj, hc⟩, rfl⟩, (ih j ν).mpr hp⟩
  | since I p q ihp ihq =>
      simp only [instantiateLiaPlan, liaWindowMap, sat_orAll, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, LiaQueryPlan.sat]
      constructor
      · rintro ⟨_, ⟨j, ⟨hj, hc⟩, rfl⟩, hq, hm⟩
        rw [sat_andAll] at hm
        refine ⟨j, hj, hc, (ihq j ν).mp hq, fun k hk1 hk2 => ?_⟩
        exact (ihp k ν).mp (hm _ (List.mem_map.mpr
          ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using ⟨hk1, hk2⟩⟩, rfl⟩))
      · rintro ⟨j, hj, hc, hq, hm⟩
        refine ⟨_, ⟨j, ⟨hj, hc⟩, rfl⟩, (ihq j ν).mpr hq, ?_⟩
        rw [sat_andAll]
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        rintro _ ⟨k, hk, rfl⟩
        exact (ihp k ν).mpr (hm k hk.1 hk.2)
  | «until» I p q ihp ihq =>
      simp only [instantiateLiaPlan, liaWindowMap, sat_orAll, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, LiaQueryPlan.sat]
      constructor
      · rintro ⟨_, ⟨j, ⟨hj, hc⟩, rfl⟩, hq, hm⟩
        rw [sat_andAll] at hm
        refine ⟨j, hj, hc, (ihq j ν).mp hq, fun k hk1 hk2 => ?_⟩
        exact (ihp k ν).mp (hm _ (List.mem_map.mpr
          ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using ⟨hk1, hk2⟩⟩, rfl⟩))
      · rintro ⟨j, hj, hc, hq, hm⟩
        refine ⟨_, ⟨j, ⟨hj, hc⟩, rfl⟩, (ihq j ν).mpr hq, ?_⟩
        rw [sat_andAll]
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        rintro _ ⟨k, hk, rfl⟩
        exact (ihp k ν).mpr (hm k hk.1 hk.2)

def linearizeIntAtom (ν : V → Int) : ConstIntAtom (Option V) → BoolLIA
  | .cmp op a b =>
      let sa := ConstIntAffineExpr.split a
      let sb := ConstIntAffineExpr.split b
      .cmp ⟨sa.1 - sb.1, sb.2.eval ν - sa.2.eval ν, op⟩
  | .congr e m hm r =>
      let se := ConstIntAffineExpr.split e
      .congr ⟨se.1, se.2.eval ν, m, hm, r⟩

private theorem linearizeIntAtom_sound (ν : V → Int) (z : Int) (a : ConstIntAtom (Option V)) :
    (linearizeIntAtom ν a).eval z ↔ a.eval (intExtend ν z) := by
  cases a with
  | cmp op x y =>
      simp only [linearizeIntAtom, BoolLIA.eval, LinearIntAtom1D.eval, ConstIntAtom.eval,
        ConstIntAffineExpr.split_reconstruct]
      rw [sub_mul]
      cases op <;> simp only [CmpOp.eval] <;> omega
  | congr e m hm r =>
      simp only [linearizeIntAtom, BoolLIA.eval, CongrIntAtom1D.eval, ConstIntAtom.eval,
        ConstIntAffineExpr.split_reconstruct]

def linearizeInt (ν : V → Int) : QFIntFormula (Option V) → BoolLIA
  | .atom a => linearizeIntAtom ν a
  | .neg p => .neg (linearizeInt ν p)
  | .conj p q => .conj (linearizeInt ν p) (linearizeInt ν q)
  | .disj p q => .disj (linearizeInt ν p) (linearizeInt ν q)

theorem linearizeInt_sound (ν : V → Int) (z : Int) (p : QFIntFormula (Option V)) :
    (linearizeInt ν p).eval z ↔ p.sat (intExtend ν z) := by
  induction p with
  | atom a => exact linearizeIntAtom_sound ν z a
  | neg _ ih => exact not_congr ih
  | conj _ _ ihp ihq => exact and_congr ihp ihq
  | disj _ _ ihp ihq => exact or_congr ihp ihq

inductive LiaExecutableQuery (σ : Vocabulary) : Type → Type 1 where
  | affine {V : Type} : LiaQueryPlan σ V → LiaExecutableQuery σ V
  | parametric {V : Type} : ParametricLiaMatrix V → LiaExecutableQuery σ V
  | neg {V : Type} : LiaExecutableQuery σ V → LiaExecutableQuery σ V
  | conj {V : Type} : LiaExecutableQuery σ V → LiaExecutableQuery σ V → LiaExecutableQuery σ V
  | disj {V : Type} : LiaExecutableQuery σ V → LiaExecutableQuery σ V → LiaExecutableQuery σ V
  | adom {V : Type} : LiaExecutableQuery σ (Option V) → LiaExecutableQuery σ V
  | prev {V : Type} : Interval → LiaExecutableQuery σ V → LiaExecutableQuery σ V
  | next {V : Type} : Interval → LiaExecutableQuery σ V → LiaExecutableQuery σ V
  | once {V : Type} : Interval → LiaExecutableQuery σ V → LiaExecutableQuery σ V
  | eventually {V : Type} : Interval → LiaExecutableQuery σ V → LiaExecutableQuery σ V
  | since {V : Type} : Interval → LiaExecutableQuery σ V → LiaExecutableQuery σ V → LiaExecutableQuery σ V
  | until {V : Type} : Interval → LiaExecutableQuery σ V → LiaExecutableQuery σ V → LiaExecutableQuery σ V

structure LiaCTRAPlan (σ : Vocabulary) (V : Type) where
  body : LiaExecutableQuery σ V
  past : ℚ
  future : ℚ
  pastNonnegative : 0 ≤ past
  futureNonnegative : 0 ≤ future

def compileLiaBody : IntFormula σ V → Option (LiaQueryPlan σ V)
  | .atom a => (compileIntAtom a).map LiaQueryPlan.atom
  | .rel r xs => some (.rel r (fun k => .var (xs k)))
  | .tp v => some (.tp v)
  | .neg p => return .neg (← compileLiaBody p)
  | .conj p q => return .conj (← compileLiaBody p) (← compileLiaBody q)
  | .disj p q => return .disj (← compileLiaBody p) (← compileLiaBody q)
  | .prev I p => return .prev I (← compileLiaBody p)
  | .once I p => return .once I (← compileLiaBody p)
  | .since I p q => return .since I (← compileLiaBody p) (← compileLiaBody q)
  | .next I p => return .next I (← compileLiaBody p)
  | .eventually I p => return .eventually I (← compileLiaBody p)
  | .until I p q => return .until I (← compileLiaBody p) (← compileLiaBody q)
  | .exAdom p => return .adom (← compileLiaBody p)
  | .exZ p => return .project (← compileLiaBody p)

theorem compileLiaBody_sound (τ : IntIndexedTrace σ) (p : IntFormula σ V) :
    ∀ (i : Fin τ.len) (ν : V → Int) (q : LiaQueryPlan σ V),
      compileLiaBody p = some q → (q.sat τ i ν ↔ p.sat τ i ν) := by
  induction p <;> intro i ν q h
  all_goals
    simp only [compileLiaBody, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  case atom a =>
    obtain ⟨qa, ha, rfl⟩ := h
    exact compileIntAtom_sound ν ha
  all_goals
    first
    | (subst q; rfl)
    | (obtain ⟨q', hq', rfl⟩ := h; simp [LiaQueryPlan.sat, IntFormula.sat, *])
    | (obtain ⟨q', hq', r', hr', rfl⟩ := h; simp [LiaQueryPlan.sat, IntFormula.sat, *])

def compileLiaProgram (p : IntFormula σ V) : Option (LiaExecutableQuery σ V) :=
  match compileLiaBody p.tightenIntScopes with
  | some body => some (.affine body)
  | none =>
      match p with
      | .exZ body => (ParametricLiaMatrix.compile body).map LiaExecutableQuery.parametric
      | .exAdom body => return .adom (← compileLiaProgram body)
      | .neg body => return .neg (← compileLiaProgram body)
      | .conj p q => return .conj (← compileLiaProgram p) (← compileLiaProgram q)
      | .disj p q => return .disj (← compileLiaProgram p) (← compileLiaProgram q)
      | .prev I p => return .prev I (← compileLiaProgram p)
      | .next I p => return .next I (← compileLiaProgram p)
      | .once I p => return .once I (← compileLiaProgram p)
      | .eventually I p => return .eventually I (← compileLiaProgram p)
      | .since I p q => return .since I (← compileLiaProgram p) (← compileLiaProgram q)
      | .until I p q => return .until I (← compileLiaProgram p) (← compileLiaProgram q)
      | _ => none

def compileLIA (p : IntFormula σ V) : Except CompileError (LiaCTRAPlan σ V) :=
  if !p.wellFormedQ then .error .malformedInterval
  else if !p.guardedAdomQ then .error .unguardedAdom
  else
    match IntFormula.horizon p with
    | (some dm, some dp) =>
      if h : 0 ≤ dm ∧ 0 ≤ dp then
        match compileLiaProgram p with
        | some body => .ok ⟨body, dm, dp, h.1, h.2⟩
        | none => .error .nonAffineProduct
      else .error .malformedInterval
    | _ => .error .unboundedHorizon

private theorem compileLIA_success (p : IntFormula σ V) (plan : LiaCTRAPlan σ V)
    (h : compileLIA p = .ok plan) :
    p.wellFormedQ = true ∧ p.guardedAdomQ = true ∧
      IntFormula.horizon p = (some plan.past, some plan.future) ∧
      compileLiaProgram p = some plan.body := by
  unfold compileLIA at h
  split at h
  · contradiction
  · rename_i hw
    split at h
    · contradiction
    · rename_i hg
      split at h
      · rename_i dm dp hh
        split at h
        · split at h
          · rename_i body hb
            cases h
            simpa using ⟨by simpa using hw, by simpa using hg, hh, hb⟩
          · contradiction
        · contradiction
      · contradiction

def evalLiaLocal (τ : IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int) :
    LiaQueryPlan σ V → Bool
  | .project p => tieredLiaDecide1 (linearizeInt ν (instantiateLiaPlan τ i p))
  | p => (instantiateLiaPlan τ i p).evalBool ν

private theorem evalLiaLocal_sound (τ : IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int)
    (p : LiaQueryPlan σ V) :
    evalLiaLocal τ i ν p = true ↔ p.sat τ i ν := by
  cases p <;> try exact (QFIntFormula.evalBool_iff ν _).trans (instantiateLiaPlan_sound τ _ i ν)
  case project p =>
    rw [evalLiaLocal, tieredLiaDecide1_sound]
    exact exists_congr fun z => (linearizeInt_sound ν z _).trans (instantiateLiaPlan_sound τ p i _)

def evalLiaProgram (τ : IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int) :
    LiaExecutableQuery σ V → Bool
  | .affine p => evalLiaLocal τ i ν p
  | .parametric matrix => tieredLiaDecide1 (matrix.instantiate ν)
  | .neg p => !evalLiaProgram τ i ν p
  | .conj p q => evalLiaProgram τ i ν p && evalLiaProgram τ i ν q
  | .disj p q => evalLiaProgram τ i ν p || evalLiaProgram τ i ν q
  | .adom p => τ.dataValues.any (fun a => evalLiaProgram τ i (intExtend ν a) p)
  | .prev I p =>
      if 0 < i.val then
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        containsQ I (τ.ts i - τ.ts j) && evalLiaProgram τ j ν p
      else false
  | .next I p =>
      if h : i.val + 1 < τ.len then
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        containsQ I (τ.ts j - τ.ts i) && evalLiaProgram τ j ν p
      else false
  | .once I p => (List.finRange τ.len).any (fun j =>
      decide (j ≤ i) && containsQ I (τ.ts i - τ.ts j) && evalLiaProgram τ j ν p)
  | .eventually I p => (List.finRange τ.len).any (fun j =>
      decide (i ≤ j) && containsQ I (τ.ts j - τ.ts i) && evalLiaProgram τ j ν p)
  | .since I p q => (List.finRange τ.len).any (fun j =>
      decide (j ≤ i) && containsQ I (τ.ts i - τ.ts j) && evalLiaProgram τ j ν q &&
        (List.finRange τ.len).all (fun k => if j < k ∧ k ≤ i then evalLiaProgram τ k ν p else true))
  | .until I p q => (List.finRange τ.len).any (fun j =>
      decide (i ≤ j) && containsQ I (τ.ts j - τ.ts i) && evalLiaProgram τ j ν q &&
        (List.finRange τ.len).all (fun k => if i ≤ k ∧ k < j then evalLiaProgram τ k ν p else true))

private theorem evalLiaProgram_affine_sound (τ : IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) (p : IntFormula σ V) (q : LiaQueryPlan σ V)
    (h : compileLiaBody p.tightenIntScopes = some q) :
    evalLiaProgram τ i ν (.affine q) = true ↔ p.sat τ i ν :=
  (evalLiaLocal_sound τ i ν q).trans
    ((compileLiaBody_sound τ _ i _ q h).trans (IntFormula.tightenIntScopes_sound τ i ν p))

private theorem liaBoolWhen_iff (p : Prop) [Decidable p] (b : Bool) :
    (if p then b else true) = true ↔ p → b = true := by
  by_cases h : p <;> simp [h]

private theorem evalLiaProgram_sound (τ : IntIndexedTrace σ) (p : IntFormula σ V) :
    ∀ (i : Fin τ.len) (ν : V → Int) (q : LiaExecutableQuery σ V),
      compileLiaProgram p = some q →
      (evalLiaProgram τ i ν q = true ↔ p.sat τ i ν) := by
  induction p <;> intro i ν compiled h
  case atom a =>
    cases he : compileLiaBody (IntFormula.atom a : IntFormula σ _).tightenIntScopes with
    | none => simp [compileLiaProgram, he] at h
    | some body =>
      simp only [compileLiaProgram, he, Option.some.injEq] at h
      subst compiled
      exact evalLiaProgram_affine_sound τ i ν _ body he
  case rel r xs =>
    simp [compileLiaProgram, IntFormula.tightenIntScopes, compileLiaBody] at h
    subst compiled
    exact evalLiaProgram_affine_sound τ i ν _ _ rfl
  case tp v =>
    simp [compileLiaProgram, IntFormula.tightenIntScopes, compileLiaBody] at h
    subst compiled
    exact evalLiaProgram_affine_sound τ i ν _ _ rfl
  case exZ p ih =>
    rw [compileLiaProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalLiaProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.map_eq_some_iff] at h)
    obtain ⟨q, hq, rfl⟩ := h
    rw [evalLiaProgram, tieredLiaDecide1_sound]
    exact exists_congr fun z => ParametricLiaMatrix.compile_sound p q hq τ i ν z
  case exAdom p ih =>
    rw [compileLiaProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalLiaProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨q, hq, rfl⟩ := h
    simp only [evalLiaProgram, List.any_eq_true, IntFormula.sat]
    exact exists_congr fun a => and_congr_right fun _ => ih i (intExtend ν a) q hq
  case neg p ih =>
    rw [compileLiaProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalLiaProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨q, hq, rfl⟩ := h
    simp [evalLiaProgram, Bool.eq_false_iff, IntFormula.sat, ih i ν q hq]
  case conj p q ihp ihq | disj p q ihp ihq =>
    rw [compileLiaProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalLiaProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨p', hp, q', hq, rfl⟩ := h
    simp [evalLiaProgram, IntFormula.sat, ihp i ν p' hp, ihq i ν q' hq]
  case prev I p ih | next I p ih =>
    rw [compileLiaProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalLiaProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨q, hq, rfl⟩ := h
    simp only [evalLiaProgram, IntFormula.sat]
    split <;> simp_all [Bool.and_eq_true]
  case once I p ih | eventually I p ih =>
    rw [compileLiaProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalLiaProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨q, hq, rfl⟩ := h
    simp [evalLiaProgram, IntFormula.sat, List.any_eq_true, ih _ ν q hq, and_assoc]
  case since I p q ihp ihq | «until» I p q ihp ihq =>
    rw [compileLiaProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalLiaProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨p', hp, q', hq, rfl⟩ := h
    simp only [evalLiaProgram, IntFormula.sat, List.any_eq_true, List.all_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, liaBoolWhen_iff,
      ihp _ ν p' hp, ihq _ ν q' hq, and_assoc, and_imp, true_implies]

def evalLiaPlan (plan : LiaCTRAPlan σ V) (τ : IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) : Bool :=
  let w := τ.window i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := τ.windowIndex i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  evalLiaProgram w j ν plan.body

theorem compileLIA_sound (p : IntFormula σ V) (plan : LiaCTRAPlan σ V)
    (h : compileLIA p = .ok plan) (τ : IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int) :
    evalLiaPlan plan τ i ν = true ↔ p.sat τ i ν := by
  classical
  obtain ⟨hw, hg, hh, hb⟩ := compileLIA_success p plan h
  let w := τ.window i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := τ.windowIndex i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  have hl := IntFormula.int_horizon_locality τ i p ν ((IntFormula.wellFormedQ_iff p).mp hw)
    ((IntFormula.guardedAdomQ_iff p).mp hg) hh plan.pastNonnegative plan.futureNonnegative
  exact (evalLiaProgram_sound w p j ν plan.body hb).trans hl.symm

end CRV
