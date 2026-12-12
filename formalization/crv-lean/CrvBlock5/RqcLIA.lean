module

public import CrvBlock5.LiaCompiler

@[expose] public section

namespace CRV

open RV QFIntFormula

/-! # Active-Domain Restricted Quantifier Collapse for LIA (`philly.pdf` §1.6.6, Prop. 1.32)

Formalizes trace-independent active-domain Restricted Quantifier Collapse (RQC) and
bounded-horizon temporal monitoring for integer two-sided Extended MFOLTL (`IntFormula`):

1. **Integer DB-term separation**: `separateIntRel`, `separateIntTp`, `separateIntDBWith`,
   `NoTargetIntDB`, `separateIntDBWith_sound`.
2. **Cross-context LCM coefficient scaling and period invariance**: `intTargetCoeffLcm`,
   `scaleIntFormula`, `scaledIntPeriod`, `eval_scaleIntFormula_iff`, and
   `period_multiple_invariant_IntFormula` across `.rel`, `.tp`, `.exAdom`, and all two-sided
   temporal operators (`prev`, `once`, `since`, `next`, `eventually`, `until`).
3. **Cut template extraction and `Proposition 1.32` (corrected) collapse**: `IntTemplate`,
   `collectIntTemplates`, `realizedIntCuts_finite`, `elimOneExZ_philly_noExZ`, and
   `elimOneExZ_philly_sound` emitting
   `⋁_{r=0}^{M-1} ψ'[r/w] ∨ ⋁_t ∃ ū ∈ adom, ⋁_{δ=-M}^{M} ψ'[(g_t(ū)+δ)/w]`
   via `LiaCutSampling.exists_buildLiaSamples_witness` and true combined modulus
   `M = lcm({L} ∪ {q · m_k})`.
4. **Bottom-up full-formula collapse & compiler integration**: `rqcCollapseLiaPhilly_noExZ`,
   `rqcCollapseLiaPhilly_sound`, `compileLiaPhillyRqc`, and `compileLiaPhillyRqc_sound`.
-/

/-! ## Core `IntFormula` Quantifier-Free Helpers -/

def IntFormula.NoExZ {σ : Vocabulary} : {V : Type} → IntFormula σ V → Bool
  | _, .atom _ | _, .rel _ _ | _, .tp _ => true
  | _, .neg p | _, .prev _ p | _, .once _ p | _, .next _ p | _, .eventually _ p | _, .exAdom p =>
      p.NoExZ
  | _, .conj p q | _, .disj p q | _, .since _ p q | _, .until _ p q => p.NoExZ && q.NoExZ
  | _, .exZ _ => false

def intFalsum {σ : Vocabulary} {V : Type} : IntFormula σ V :=
  .atom (.cmp .eq (.const 0) (.const 1))

@[simp] theorem sat_intFalsum {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) : ¬ (intFalsum : IntFormula σ V).sat τ i ν := by
  simp [intFalsum, IntFormula.sat, IntArithAtom.eval, IntPoly.eval, CmpOp.eval]

@[simp] theorem noExZ_intFalsum {σ : Vocabulary} {V : Type} :
    (intFalsum : IntFormula σ V).NoExZ = true := rfl

def disjoinInt {σ : Vocabulary} {V : Type} : List (IntFormula σ V) → IntFormula σ V
  | [] => intFalsum
  | [φ] => φ
  | φ :: rest => .disj φ (disjoinInt rest)

theorem sat_disjoinInt {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) (xs : List (IntFormula σ V)) :
    (disjoinInt xs).sat τ i ν ↔ ∃ φ ∈ xs, φ.sat τ i ν := by
  induction xs with
  | nil => simp [disjoinInt]
  | cons φ rest ih =>
      cases rest with
      | nil => simp [disjoinInt]
      | cons ψ tail =>
          simp only [disjoinInt, IntFormula.sat, ih, List.mem_cons, exists_eq_or_imp]

theorem noExZ_disjoinInt {σ : Vocabulary} {V : Type} (xs : List (IntFormula σ V))
    (h : ∀ φ ∈ xs, φ.NoExZ = true) : (disjoinInt xs).NoExZ = true := by
  induction xs with
  | nil => simp [disjoinInt]
  | cons φ rest ih =>
      cases rest with
      | nil => exact h φ (by simp)
      | cons ψ tail =>
          have h1 := h φ (by simp)
          have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
          simp [disjoinInt, IntFormula.NoExZ, h1, h2]

theorem noExZ_rename {σ : Vocabulary} {V W : Type} (f : V → W) (φ : IntFormula σ V) :
    (φ.rename f).NoExZ = φ.NoExZ := by
  induction φ generalizing W with
  | atom _ | rel _ _ | tp _ => rfl
  | neg _ ih => exact ih f
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | since _ _ _ ih1 ih2 | «until» _ _ _ ih1 ih2 =>
      simp [IntFormula.rename, IntFormula.NoExZ, ih1 f, ih2 f]
  | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih f
  | exAdom _ ih => exact ih (Option.map f)
  | exZ _ => rfl

def intBindStepFun {k : Nat} {V : Type} : Sum (Fin (k + 1)) V → Sum (Fin k) (Option V)
  | .inl i => Fin.cases (.inr none) (fun j => .inl j) i
  | .inr v => .inr (some v)

def bindIntActiveSlots {σ : Vocabulary} {V : Type} :
    (k : Nat) → IntFormula σ (Sum (Fin k) V) → IntFormula σ V
  | 0, φ => φ.rename (fun | .inl i => Fin.elim0 i | .inr v => v)
  | k + 1, φ => .exAdom (bindIntActiveSlots k (φ.rename intBindStepFun))

theorem bindIntActiveSlots_noExZ {σ : Vocabulary} :
    ∀ (k : Nat) {V : Type} (φ : IntFormula σ (Sum (Fin k) V)),
      φ.NoExZ = true → (bindIntActiveSlots k φ).NoExZ = true
  | 0, _, φ, hφ => by simpa [bindIntActiveSlots, noExZ_rename] using hφ
  | k + 1, _, φ, hφ => by
      simp only [bindIntActiveSlots, IntFormula.NoExZ]
      apply bindIntActiveSlots_noExZ k
      rw [noExZ_rename]
      exact hφ

theorem sat_bindIntActiveSlots {σ : Vocabulary} (τ : IntIndexedTrace σ) (i : Fin τ.len) :
    ∀ (k : Nat) {V : Type} (ν : V → Int) (φ : IntFormula σ (Sum (Fin k) V)),
      (bindIntActiveSlots k φ).sat τ i ν ↔
        ∃ a : Fin k → Int, (∀ s : Fin k, a s ∈ τ.dataValues) ∧ φ.sat τ i (Sum.elim a ν)
  | 0, V, ν, φ => by
      simp only [bindIntActiveSlots, IntFormula.sat_rename]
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
      simp only [bindIntActiveSlots, IntFormula.sat, sat_bindIntActiveSlots τ i k, IntFormula.sat_rename]
      constructor
      · rintro ⟨a0, ha0, as, has, hsat⟩
        refine ⟨Fin.cons a0 as, fun s => Fin.cases ha0 has s, ?_⟩
        exact (congrArg (fun f => IntFormula.sat τ i f φ) (by
          funext x
          cases x with
          | inl s => exact Fin.cases rfl (fun _ => rfl) s
          | inr _ => rfl)).mp hsat
      · rintro ⟨a, ha, hsat⟩
        refine ⟨a 0, ha 0, fun j => a j.succ, fun j => ha j.succ, ?_⟩
        exact (congrArg (fun f => IntFormula.sat τ i f φ) (by
          funext x
          cases x with
          | inl s => exact Fin.cases rfl (fun _ => rfl) s
          | inr _ => rfl)).mpr hsat

/-! ## Targeting Masks, Unique Target Descriptors, and DB-Term Separation -/

structure IntTargeting (W : Type) where
  test : W → Bool

def IntTargeting.lift {W : Type} (D : IntTargeting W) : IntTargeting (Option W) where
  test
  | none => false
  | some w => D.test w

def IntTargeting.inlFalse {K W : Type} (D : IntTargeting W) : IntTargeting (Sum K W) where
  test
  | .inl _ => false
  | .inr w => D.test w

def intDistinguished (V : Type) : IntTargeting (Option V) where
  test
  | none => true
  | some _ => false

structure IntTarget (W : Type) where
  test : W → Bool
  var : W
  test_var : test var = true
  unique : ∀ w, test w = true → w = var

def IntTarget.asTargeting {W : Type} (T : IntTarget W) : IntTargeting W :=
  ⟨T.test⟩

def IntTarget.root (V : Type) : IntTarget (Option V) where
  test
  | none => true
  | some _ => false
  var := none
  test_var := rfl
  unique := by
    intro w hw
    cases w with
    | none => rfl
    | some _ => cases hw

def IntTarget.lift {W : Type} (T : IntTarget W) : IntTarget (Option W) where
  test
  | none => false
  | some w => T.test w
  var := some T.var
  test_var := T.test_var
  unique := by
    intro w hw
    cases w with
    | none => cases hw
    | some v => exact congrArg some (T.unique v hw)

theorem IntTarget.lift_asTargeting {W : Type} (T : IntTarget W) :
    T.lift.asTargeting = T.asTargeting.lift := rfl

theorem IntTarget.root_asTargeting (V : Type) :
    (IntTarget.root V).asTargeting = intDistinguished V := rfl

def IntTarget.evalUpdate {W : Type} (T : IntTarget W) (μ : W → Int) (x : Int) (w : W) : Int :=
  if T.test w then x else μ w

theorem IntTarget.evalUpdate_lift_intExtend {W : Type} (T : IntTarget W)
    (μ : W → Int) (x a : Int) :
    intExtend (T.evalUpdate μ x) a = T.lift.evalUpdate (intExtend μ a) x := by
  funext w
  cases w <;> rfl

theorem IntTarget.root_evalUpdate {V : Type} (ν : V → Int) (x₀ x : Int) :
    (IntTarget.root V).evalUpdate (intExtend ν x₀) x = intExtend ν x := by
  funext w
  cases w <;> rfl

def IntFormula.NoTargetIntRel {σ : Vocabulary} : {W : Type} → IntTargeting W → IntFormula σ W → Bool
  | _, _, .atom _ => true
  | _, D, .rel r xs => (List.finRange (σ.arity r)).all (fun k => !(D.test (xs k)))
  | _, _, .tp _ => true
  | _, D, .neg p => p.NoTargetIntRel D
  | _, D, .conj p q | _, D, .disj p q => p.NoTargetIntRel D && q.NoTargetIntRel D
  | _, D, .prev _ p | _, D, .once _ p | _, D, .next _ p | _, D, .eventually _ p =>
      p.NoTargetIntRel D
  | _, D, .since _ p q | _, D, .until _ p q => p.NoTargetIntRel D && q.NoTargetIntRel D
  | _, D, .exAdom p => p.NoTargetIntRel D.lift
  | _, D, .exZ p => p.NoTargetIntRel D.lift

def IntFormula.NoTargetIntTp {σ : Vocabulary} : {W : Type} → IntTargeting W → IntFormula σ W → Bool
  | _, _, .atom _ => true
  | _, _, .rel _ _ => true
  | _, D, .tp v => !(D.test v)
  | _, D, .neg p => p.NoTargetIntTp D
  | _, D, .conj p q | _, D, .disj p q => p.NoTargetIntTp D && q.NoTargetIntTp D
  | _, D, .prev _ p | _, D, .once _ p | _, D, .next _ p | _, D, .eventually _ p =>
      p.NoTargetIntTp D
  | _, D, .since _ p q | _, D, .until _ p q => p.NoTargetIntTp D && q.NoTargetIntTp D
  | _, D, .exAdom p => p.NoTargetIntTp D.lift
  | _, D, .exZ p => p.NoTargetIntTp D.lift

def NoTargetIntDB {σ : Vocabulary} {W : Type} (D : IntTargeting W) (φ : IntFormula σ W) : Bool :=
  φ.NoTargetIntRel D && φ.NoTargetIntTp D

def IntFormula.NoBoundExZTpAux {σ : Vocabulary} : {W : Type} → (W → Bool) → IntFormula σ W → Bool
  | _, _, .atom _ | _, _, .rel _ _ => true
  | _, isZ, .tp v => !(isZ v)
  | _, isZ, .neg p | _, isZ, .prev _ p | _, isZ, .once _ p
  | _, isZ, .next _ p | _, isZ, .eventually _ p => p.NoBoundExZTpAux isZ
  | _, isZ, .conj p q | _, isZ, .disj p q
  | _, isZ, .since _ p q | _, isZ, .until _ p q =>
      p.NoBoundExZTpAux isZ && q.NoBoundExZTpAux isZ
  | _, isZ, .exAdom p => p.NoBoundExZTpAux (fun | none => false | some w => isZ w)
  | _, isZ, .exZ p => p.NoBoundExZTpAux (fun | none => true | some w => isZ w)

def IntFormula.NoBoundExZTp {σ : Vocabulary} {V : Type} (φ : IntFormula σ V) : Bool :=
  φ.NoBoundExZTpAux (fun _ => false)

theorem IntFormula.noBoundExZTpAux_eq_noTargetIntTp_of_noExZ {σ : Vocabulary} :
    ∀ {W : Type} (isZ : W → Bool) {φ : IntFormula σ W},
      φ.NoExZ = true → φ.NoBoundExZTpAux isZ = φ.NoTargetIntTp ⟨isZ⟩ := by
  intro W isZ φ h
  induction φ with
  | atom _ | rel _ _ | tp _ => rfl
  | neg p ih => exact ih isZ h
  | conj p q ihp ihq | disj p q ihp ihq =>
      simp only [NoExZ, Bool.and_eq_true] at h
      simp [NoBoundExZTpAux, NoTargetIntTp, ihp isZ h.1, ihq isZ h.2]
  | prev _ p ih | once _ p ih | next _ p ih | eventually _ p ih => exact ih isZ h
  | since _ p q ihp ihq | «until» _ p q ihp ihq =>
      simp only [NoExZ, Bool.and_eq_true] at h
      simp [NoBoundExZTpAux, NoTargetIntTp, ihp isZ h.1, ihq isZ h.2]
  | exAdom p ih => exact ih (fun | none => false | some w => isZ w) h
  | exZ _ => simp [NoExZ] at h

theorem noTargetIntTp_disjoinInt {σ : Vocabulary} {V : Type} (D : IntTargeting V)
    (xs : List (IntFormula σ V)) (h : ∀ φ ∈ xs, φ.NoTargetIntTp D = true) :
    (disjoinInt xs).NoTargetIntTp D = true := by
  induction xs with
  | nil => rfl
  | cons φ rest ih =>
      cases rest with
      | nil => exact h φ (by simp)
      | cons ψ tail =>
          have h₁ := h φ (by simp)
          have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
          simp [disjoinInt, IntFormula.NoTargetIntTp, h₁, h₂]

theorem noTargetIntTp_rename {σ : Vocabulary} {V W : Type} (f : V → W)
    (DV : IntTargeting V) (DW : IntTargeting W)
    (hf : ∀ v, DV.test v = false → DW.test (f v) = false)
    (φ : IntFormula σ V) (hφ : φ.NoTargetIntTp DV = true) :
    (φ.rename f).NoTargetIntTp DW = true := by
  induction φ generalizing W with
  | atom _ | rel _ _ => rfl
  | tp v =>
      simp only [IntFormula.rename, IntFormula.NoTargetIntTp, Bool.not_eq_true'] at hφ ⊢
      exact hf v hφ
  | neg _ ih =>
      simp only [IntFormula.rename, IntFormula.NoTargetIntTp] at hφ ⊢
      exact ih f DV DW hf hφ
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | since _ _ _ ih1 ih2 | «until» _ _ _ ih1 ih2 =>
      simp only [IntFormula.rename, IntFormula.NoTargetIntTp, Bool.and_eq_true] at hφ ⊢
      exact ⟨ih1 f DV DW hf hφ.1, ih2 f DV DW hf hφ.2⟩
  | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih =>
      simp only [IntFormula.rename, IntFormula.NoTargetIntTp] at hφ ⊢
      exact ih f DV DW hf hφ
  | exAdom _ ih =>
      simp only [IntFormula.rename, IntFormula.NoTargetIntTp] at hφ ⊢
      refine ih (Option.map f) DV.lift DW.lift (fun o ho => ?_) hφ
      cases o with
      | none => rfl
      | some v => exact hf v ho
  | exZ _ ih =>
      simp only [IntFormula.rename, IntFormula.NoTargetIntTp] at hφ ⊢
      refine ih (Option.map f) DV.lift DW.lift (fun o ho => ?_) hφ
      cases o with
      | none => rfl
      | some v => exact hf v ho

theorem bindIntActiveSlots_noTargetIntTp {σ : Vocabulary} :
    ∀ (k : Nat) {V : Type} (D : IntTargeting V) (φ : IntFormula σ (Sum (Fin k) V)),
      φ.NoTargetIntTp D.inlFalse = true →
      (bindIntActiveSlots k φ).NoTargetIntTp D = true
  | 0, V, D, φ, hφ => by
      dsimp only [bindIntActiveSlots]
      let f0 : Sum (Fin 0) V → V := fun | .inl i => Fin.elim0 i | .inr v => v
      refine noTargetIntTp_rename f0 D.inlFalse D (fun w hw => ?_) φ hφ
      cases w with
      | inl i => exact Fin.elim0 i
      | inr v => exact hw
  | k + 1, V, D, φ, hφ => by
      dsimp only [bindIntActiveSlots, IntFormula.NoTargetIntTp]
      apply bindIntActiveSlots_noTargetIntTp k D.lift
      refine noTargetIntTp_rename intBindStepFun D.inlFalse D.lift.inlFalse (fun w hw => ?_) φ hφ
      cases w with
      | inl i =>
          refine Fin.cases (by rfl) (fun _ => by rfl) i
      | inr v => exact hw

def separateIntRelGo {σ : Vocabulary} (r : σ.Rel) :
    Nat → (U : Type) → IntTargeting U → (Fin (σ.arity r) → U) → IntFormula σ U
  | 0, _, _, ys => .rel r ys
  | k + 1, U, D, ys =>
      if h : k < σ.arity r then
        let u0 := ys ⟨k, h⟩
        if D.test u0 then
          .exAdom (.conj (.atom (.cmp .eq (.var none) (.var (some u0))))
            (separateIntRelGo r k (Option U) D.lift
              (fun j => if j.val = k then none else some (ys j))))
        else
          separateIntRelGo r k U D ys
      else
        separateIntRelGo r k U D ys

def separateIntRel {σ : Vocabulary} {W : Type} (D : IntTargeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) : IntFormula σ W :=
  separateIntRelGo r (σ.arity r) W D xs

def separateIntTp {σ : Vocabulary} {W : Type} (D : IntTargeting W) (v : W) : IntFormula σ W :=
  if D.test v then
    .exAdom (.conj (.atom (.cmp .eq (.var none) (.var (some v)))) (.tp none))
  else
    .tp v

def IntTimesInDataDomain {σ : Vocabulary} (τ : IntIndexedTrace σ) : Prop :=
  ∀ i : Fin τ.len, (τ.baseIdx + i.val : Int) ∈ τ.dataValues

def LiaEventTimesInSnapshot {σ : Vocabulary} (τ : IntIndexedTrace σ) : Prop :=
  ∀ i : Fin τ.len, (τ.baseIdx + i.val : Int) ∈ τ.snapshotData i

theorem liaEventTimesInSnapshot_implies_timesInDataDomain {σ : Vocabulary}
    (τ : IntIndexedTrace σ) (h : LiaEventTimesInSnapshot τ) : IntTimesInDataDomain τ := by
  intro i
  exact τ.mem_dataValues_of_snapshotData i (h i)

theorem liaEventTimesInSnapshot_slice {σ : Vocabulary} (τ : IntIndexedTrace σ)
    (lo hi : Nat) (hl : lo ≤ hi) (hh : hi < τ.len) (h : LiaEventTimesInSnapshot τ) :
    LiaEventTimesInSnapshot (τ.sliceRange lo hi hl hh) := by
  intro j
  have hj : j.val < hi - lo + 1 := j.isLt
  let k : Fin τ.len := ⟨lo + j.val, by omega⟩
  change ((τ.baseIdx + lo : Nat) + j.val : Int) ∈ τ.snapshotData k
  simpa only [k, Nat.cast_add, add_assoc] using h k

theorem liaEventTimesInSnapshot_window {σ : Vocabulary} (τ : IntIndexedTrace σ)
    (i : Fin τ.len) (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp)
    (h : LiaEventTimesInSnapshot τ) : LiaEventTimesInSnapshot (τ.window i dm dp hm hp) := by
  let hne := windowNonempty τ.clock i dm dp hm hp
  exact liaEventTimesInSnapshot_slice τ _ _ (windowLo_le_windowHi τ.clock i dm dp hne)
    (windowHi_lt_len τ.clock i dm dp hne) h

def separateIntDBWith (sepTp : Bool) {σ : Vocabulary} :
    {W : Type} → IntTargeting W → IntFormula σ W → IntFormula σ W
  | _, _, .atom a => .atom a
  | _, D, .rel r xs => separateIntRel D r xs
  | _, D, .tp v => if sepTp then separateIntTp D v else .tp v
  | _, D, .neg p => .neg (separateIntDBWith sepTp D p)
  | _, D, .conj p q => .conj (separateIntDBWith sepTp D p) (separateIntDBWith sepTp D q)
  | _, D, .disj p q => .disj (separateIntDBWith sepTp D p) (separateIntDBWith sepTp D q)
  | _, D, .prev I p => .prev I (separateIntDBWith sepTp D p)
  | _, D, .once I p => .once I (separateIntDBWith sepTp D p)
  | _, D, .since I p q => .since I (separateIntDBWith sepTp D p) (separateIntDBWith sepTp D q)
  | _, D, .next I p => .next I (separateIntDBWith sepTp D p)
  | _, D, .eventually I p => .eventually I (separateIntDBWith sepTp D p)
  | _, D, .until I p q => .until I (separateIntDBWith sepTp D p) (separateIntDBWith sepTp D q)
  | _, D, .exAdom p => .exAdom (separateIntDBWith sepTp D.lift p)
  | _, D, .exZ p => .exZ (separateIntDBWith sepTp D.lift p)

private theorem separateIntRelGo_noExZ {σ : Vocabulary} (r : σ.Rel) :
    ∀ (m : Nat) (U : Type) (D : IntTargeting U) (ys : Fin (σ.arity r) → U),
      (separateIntRelGo r m U D ys).NoExZ = true := by
  intro m
  induction m with
  | zero => intro U D ys; rfl
  | succ k ih =>
      intro U D ys
      dsimp only [separateIntRelGo]
      split
      · split
        · simp [IntFormula.NoExZ, ih]
        · exact ih U D ys
      · exact ih U D ys

private theorem separateIntRelGo_noTargetIntRel {σ : Vocabulary} (r : σ.Rel) :
    ∀ (m : Nat) (U : Type) (D : IntTargeting U) (ys : Fin (σ.arity r) → U),
      (∀ j : Fin (σ.arity r), m ≤ j.val → D.test (ys j) = false) →
      (separateIntRelGo r m U D ys).NoTargetIntRel D = true := by
  intro m
  induction m with
  | zero =>
      intro U D ys hbound
      simp only [separateIntRelGo, IntFormula.NoTargetIntRel, List.all_eq_true, List.mem_finRange,
        Bool.not_eq_true', forall_true_left]
      intro j
      exact hbound j (Nat.zero_le _)
  | succ k ih =>
      intro U D ys hbound
      dsimp only [separateIntRelGo]
      split
      · next hk =>
        by_cases htest : D.test (ys ⟨k, hk⟩) = true
        · simp only [htest, ↓reduceIte, IntFormula.NoTargetIntRel, Bool.and_eq_true, true_and]
          refine ih (Option U) D.lift _ fun j hj => ?_
          by_cases hjk : j.val = k
          · simp [hjk, IntTargeting.lift]
          · have hge : k + 1 ≤ j.val := Nat.lt_of_le_of_ne hj (Ne.symm hjk)
            simp [hjk, IntTargeting.lift, hbound j hge]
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

private theorem separateIntRelGo_noTargetIntTp {σ : Vocabulary} (r : σ.Rel) :
    ∀ (m : Nat) (U : Type) (D D' : IntTargeting U) (ys : Fin (σ.arity r) → U),
      (separateIntRelGo r m U D ys).NoTargetIntTp D' = true := by
  intro m
  induction m with
  | zero => intro U D D' ys; rfl
  | succ k ih =>
      intro U D D' ys
      dsimp only [separateIntRelGo]
      split
      · split
        · simp [IntFormula.NoTargetIntTp, ih]
        · exact ih U D D' ys
      · exact ih U D D' ys

private theorem separateIntRelGo_sat {σ : Vocabulary} (r : σ.Rel) (τ : IntIndexedTrace σ) (i : Fin τ.len) :
    ∀ (m : Nat) (U : Type) (D : IntTargeting U) (ys : Fin (σ.arity r) → U) (ν : U → Int),
      (separateIntRelGo r m U D ys).sat τ i ν ↔ τ.Holds i r (fun k => ν (ys k)) := by
  intro m
  induction m with
  | zero => intro U D ys ν; rfl
  | succ k ih =>
      intro U D ys ν
      dsimp only [separateIntRelGo]
      split
      · next hk =>
        by_cases htest : D.test (ys ⟨k, hk⟩) = true
        · simp only [htest, ↓reduceIte, IntFormula.sat, IntArithAtom.eval, IntPoly.eval, CmpOp.eval, ih]
          constructor
          · rintro ⟨a, _, heq, hholds⟩
            have hfun : (fun j : Fin (σ.arity r) =>
                intExtend ν a (if j.val = k then none else some (ys j))) =
                (fun j : Fin (σ.arity r) => ν (ys j)) := by
              funext j
              by_cases hjk : j.val = k
              · simp only [hjk, ↓reduceIte, intExtend]
                have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
                rw [hjeq]
                exact heq
              · simp [hjk, intExtend]
            rwa [hfun] at hholds
          · intro hholds
            classical
            let a := ν (ys ⟨k, hk⟩)
            have haDom : a ∈ τ.dataValues :=
              τ.mem_dataValues_of_snapshotData i
                (τ.holds_mem_snapshotData i r _ hholds ⟨k, hk⟩)
            refine ⟨a, haDom, rfl, ?_⟩
            have hfun : (fun j : Fin (σ.arity r) =>
                intExtend ν a (if j.val = k then none else some (ys j))) =
                (fun j : Fin (σ.arity r) => ν (ys j)) := by
              funext j
              by_cases hjk : j.val = k
              · simp only [hjk, ↓reduceIte, intExtend]
                have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
                rw [hjeq]
              · simp [hjk, intExtend]
            rwa [hfun]
        · simp only [htest, Bool.false_eq_true, ↓reduceIte]
          exact ih U D ys ν
      · exact ih U D ys ν

theorem separateIntRel_noExZ {σ : Vocabulary} {W : Type} (D : IntTargeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) : (separateIntRel D r xs).NoExZ = true := by
  exact separateIntRelGo_noExZ r (σ.arity r) W D xs

theorem separateIntRel_noTargetIntRel {σ : Vocabulary} {W : Type} (D : IntTargeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) : (separateIntRel D r xs).NoTargetIntRel D = true := by
  exact separateIntRelGo_noTargetIntRel r (σ.arity r) W D xs (fun j hj => absurd j.isLt (Nat.not_lt.mpr hj))

theorem separateIntRel_noTargetIntTp {σ : Vocabulary} {W : Type} (D D' : IntTargeting W)
    (r : σ.Rel) (xs : Fin (σ.arity r) → W) :
    (separateIntRel D r xs).NoTargetIntTp D' = true := by
  exact separateIntRelGo_noTargetIntTp r (σ.arity r) W D D' xs

theorem separateIntRel_sat {σ : Vocabulary} {W : Type} (D : IntTargeting W) (r : σ.Rel)
    (xs : Fin (σ.arity r) → W) (τ : IntIndexedTrace σ) (i : Fin τ.len) (ν : W → Int) :
    (separateIntRel D r xs).sat τ i ν ↔ τ.Holds i r (fun k => ν (xs k)) := by
  exact separateIntRelGo_sat r τ i (σ.arity r) W D xs ν

theorem separateIntTp_sat {σ : Vocabulary} {W : Type} (D : IntTargeting W) (v : W)
    (τ : IntIndexedTrace σ) (ht : IntTimesInDataDomain τ) (i : Fin τ.len) (ν : W → Int) :
    (separateIntTp D v).sat τ i ν ↔ (IntFormula.tp v : IntFormula σ W).sat τ i ν := by
  by_cases hv : D.test v = true
  · simp only [separateIntTp, hv, ↓reduceIte, IntFormula.sat, IntArithAtom.eval,
      IntPoly.eval, CmpOp.eval, intExtend]
    constructor
    · rintro ⟨a, _, heq, htp⟩
      exact htp.trans heq
    · intro htp
      exact ⟨_, ht i, htp, rfl⟩
  · simp [separateIntTp, hv]

theorem separateIntDBWith_noExZ (sepTp : Bool) {σ : Vocabulary} :
    ∀ {W : Type} (D : IntTargeting W) (φ : IntFormula σ W),
      φ.NoExZ = true → (separateIntDBWith sepTp D φ).NoExZ = true
  | _, _, .atom _, _ => rfl
  | _, D, .rel r xs, _ => separateIntRel_noExZ D r xs
  | _, D, .tp v, _ => by
      dsimp only [separateIntDBWith]
      cases sepTp
      · rfl
      · by_cases htest : D.test v = true <;> simp [separateIntTp, htest, IntFormula.NoExZ]
  | _, D, .neg p, h => separateIntDBWith_noExZ sepTp D p h
  | _, D, .conj p q, h | _, D, .disj p q, h
  | _, D, .since _ p q, h | _, D, .until _ p q, h => by
      simp only [IntFormula.NoExZ, Bool.and_eq_true] at h
      simp [separateIntDBWith, IntFormula.NoExZ,
        separateIntDBWith_noExZ sepTp D p h.1, separateIntDBWith_noExZ sepTp D q h.2]
  | _, D, .prev _ p, h | _, D, .once _ p, h
  | _, D, .next _ p, h | _, D, .eventually _ p, h =>
      separateIntDBWith_noExZ sepTp D p h
  | _, D, .exAdom p, h => separateIntDBWith_noExZ sepTp D.lift p h
  | _, _, .exZ _, h => by simp [IntFormula.NoExZ] at h

theorem separateIntDBWith_noTargetIntRel (sepTp : Bool) {σ : Vocabulary} :
    ∀ {W : Type} (D : IntTargeting W) (φ : IntFormula σ W),
      (separateIntDBWith sepTp D φ).NoTargetIntRel D = true
  | _, _, .atom _ => rfl
  | _, D, .rel r xs => separateIntRel_noTargetIntRel D r xs
  | _, D, .tp v => by
      dsimp only [separateIntDBWith]
      cases sepTp
      · rfl
      · by_cases htest : D.test v = true <;> simp [separateIntTp, htest, IntFormula.NoTargetIntRel]
  | _, D, .neg p => separateIntDBWith_noTargetIntRel sepTp D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q => by
      simp [separateIntDBWith, IntFormula.NoTargetIntRel,
        separateIntDBWith_noTargetIntRel sepTp D p, separateIntDBWith_noTargetIntRel sepTp D q]
  | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p =>
      separateIntDBWith_noTargetIntRel sepTp D p
  | _, D, .exAdom p => separateIntDBWith_noTargetIntRel sepTp D.lift p
  | _, D, .exZ p => separateIntDBWith_noTargetIntRel sepTp D.lift p

private theorem separateIntDBWith_noTargetIntTp_of_true {σ : Vocabulary} :
    ∀ {W : Type} (D : IntTargeting W) (φ : IntFormula σ W),
      (separateIntDBWith true D φ).NoTargetIntTp D = true
  | _, _, .atom _ => rfl
  | _, D, .rel r xs => separateIntRel_noTargetIntTp D D r xs
  | _, D, .tp v => by
      dsimp only [separateIntDBWith, separateIntTp]
      by_cases hv : D.test v = true
      · simp [hv, IntFormula.NoTargetIntTp, IntTargeting.lift]
      · have hf : D.test v = false := Bool.eq_false_iff.mpr hv
        simp [hf, IntFormula.NoTargetIntTp]
  | _, D, .neg p => separateIntDBWith_noTargetIntTp_of_true D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q => by
      simp [separateIntDBWith, IntFormula.NoTargetIntTp,
        separateIntDBWith_noTargetIntTp_of_true D p, separateIntDBWith_noTargetIntTp_of_true D q]
  | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p =>
      separateIntDBWith_noTargetIntTp_of_true D p
  | _, D, .exAdom p => separateIntDBWith_noTargetIntTp_of_true D.lift p
  | _, D, .exZ p => separateIntDBWith_noTargetIntTp_of_true D.lift p

theorem separateIntDBWith_noTargetIntDB_of_true {σ : Vocabulary} :
    ∀ {W : Type} (D : IntTargeting W) (φ : IntFormula σ W),
      NoTargetIntDB D (separateIntDBWith true D φ) = true := by
  intro W D φ
  simp [NoTargetIntDB, separateIntDBWith_noTargetIntRel, separateIntDBWith_noTargetIntTp_of_true]

theorem separateIntDBWith_preserves_noTargetIntTp (sepTp : Bool) {σ : Vocabulary} :
    ∀ {W : Type} (D D' : IntTargeting W) (φ : IntFormula σ W),
      φ.NoTargetIntTp D' = true → (separateIntDBWith sepTp D φ).NoTargetIntTp D' = true
  | _, _, _, .atom _, _ => rfl
  | _, D, D', .rel r xs, _ => separateIntRel_noTargetIntTp D D' r xs
  | _, D, D', .tp v, h => by
      dsimp only [separateIntDBWith]
      cases sepTp
      · exact h
      · by_cases htest : D.test v = true <;> simp [separateIntTp, htest, IntFormula.NoTargetIntTp, IntTargeting.lift, h]
  | _, D, D', .neg p, h => separateIntDBWith_preserves_noTargetIntTp sepTp D D' p h
  | _, D, D', .conj p q, h | _, D, D', .disj p q, h
  | _, D, D', .since _ p q, h | _, D, D', .until _ p q, h => by
      simp only [IntFormula.NoTargetIntTp, Bool.and_eq_true] at h
      simp [separateIntDBWith, IntFormula.NoTargetIntTp,
        separateIntDBWith_preserves_noTargetIntTp sepTp D D' p h.1,
        separateIntDBWith_preserves_noTargetIntTp sepTp D D' q h.2]
  | _, D, D', .prev _ p, h | _, D, D', .once _ p, h
  | _, D, D', .next _ p, h | _, D, D', .eventually _ p, h =>
      separateIntDBWith_preserves_noTargetIntTp sepTp D D' p h
  | _, D, D', .exAdom p, h => separateIntDBWith_preserves_noTargetIntTp sepTp D.lift D'.lift p h
  | _, D, D', .exZ p, h => separateIntDBWith_preserves_noTargetIntTp sepTp D.lift D'.lift p h

theorem separateIntDBWith_sound (sepTp : Bool) {σ : Vocabulary} (τ : IntIndexedTrace σ)
    (ht : sepTp = true → IntTimesInDataDomain τ) :
    ∀ {W : Type} (D : IntTargeting W) (φ : IntFormula σ W) (i : Fin τ.len) (ν : W → Int),
      (separateIntDBWith sepTp D φ).sat τ i ν ↔ φ.sat τ i ν
  | _, _, .atom _, _, _ => Iff.rfl
  | _, D, .rel r xs, i, ν => separateIntRel_sat D r xs τ i ν
  | _, D, .tp v, i, ν => by
      cases sepTp
      · rfl
      · exact separateIntTp_sat D v τ (ht rfl) i ν
  | _, D, .neg p, i, ν => not_congr (separateIntDBWith_sound sepTp τ ht D p i ν)
  | _, D, .conj p q, i, ν =>
      and_congr (separateIntDBWith_sound sepTp τ ht D p i ν)
        (separateIntDBWith_sound sepTp τ ht D q i ν)
  | _, D, .disj p q, i, ν =>
      or_congr (separateIntDBWith_sound sepTp τ ht D p i ν)
        (separateIntDBWith_sound sepTp τ ht D q i ν)
  | _, D, .prev I p, i, ν => by
      simp only [separateIntDBWith, IntFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (separateIntDBWith_sound sepTp τ ht D p _ ν)
  | _, D, .once I p, i, ν => by
      simp only [separateIntDBWith, IntFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
        (separateIntDBWith_sound sepTp τ ht D p j ν))
  | _, D, .since I p q, i, ν => by
      simp only [separateIntDBWith, IntFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (separateIntDBWith_sound sepTp τ ht D q j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        separateIntDBWith_sound sepTp τ ht D p k ν
  | _, D, .next I p, i, ν => by
      simp only [separateIntDBWith, IntFormula.sat]
      exact exists_congr fun _ => and_congr Iff.rfl (separateIntDBWith_sound sepTp τ ht D p _ ν)
  | _, D, .eventually I p, i, ν => by
      simp only [separateIntDBWith, IntFormula.sat]
      exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
        (separateIntDBWith_sound sepTp τ ht D p j ν))
  | _, D, .until I p q, i, ν => by
      simp only [separateIntDBWith, IntFormula.sat]
      refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (separateIntDBWith_sound sepTp τ ht D q j ν) ?_))
      exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
        separateIntDBWith_sound sepTp τ ht D p k ν
  | _, D, .exAdom p, i, ν => by
      simp only [separateIntDBWith, IntFormula.sat]
      exact exists_congr fun a => and_congr Iff.rfl
        (separateIntDBWith_sound sepTp τ ht D.lift p i (intExtend ν a))
  | _, D, .exZ p, i, ν => by
      simp only [separateIntDBWith, IntFormula.sat]
      exact exists_congr fun a => separateIntDBWith_sound sepTp τ ht D.lift p i (intExtend ν a)

/-! ## Linearity Predicates & Cross-Context LCM Scaling (`intTargetCoeffLcm`, `scaleIntFormula`, `scaledIntPeriod`) -/

def IntPoly.NoTarget {W : Type} (D : IntTargeting W) : IntPoly W → Bool
  | .const _ => true
  | .var w => !(D.test w)
  | .add a b | .sub a b | .mul a b => a.NoTarget D && b.NoTarget D

theorem IntPoly.eval_noTarget {W : Type} (T : IntTarget W) {p : IntPoly W}
    (hp : p.NoTarget T.asTargeting = true) (μ : W → Int) (x : Int) :
    p.eval (T.evalUpdate μ x) = p.eval μ := by
  induction p with
  | const _ => rfl
  | var w =>
      have hw : T.test w = false := by simpa [NoTarget, IntTarget.asTargeting] using hp
      simp [IntPoly.eval, IntTarget.evalUpdate, hw]
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
      simp only [NoTarget, Bool.and_eq_true] at hp
      simp [IntPoly.eval, ia hp.1, ib hp.2]

def IntPoly.IsAffine : {W : Type} → IntPoly W → Bool
  | _, .const _ | _, .var _ => true
  | _, .add a b | _, .sub a b => a.IsAffine && b.IsAffine
  | _, .mul a b =>
      ((intPolyConstant a).isSome && b.IsAffine) ||
      ((intPolyConstant b).isSome && a.IsAffine)

def IntArithAtom.IsAffine {W : Type} : IntArithAtom W → Bool
  | .cmp _ a b => a.IsAffine && b.IsAffine
  | .congr e _ _ _ => e.IsAffine

def IntFormula.AllAffine {σ : Vocabulary} : {W : Type} → IntFormula σ W → Bool
  | _, .atom a => a.IsAffine
  | _, .rel _ _ | _, .tp _ => true
  | _, .neg p | _, .prev _ p | _, .once _ p | _, .next _ p
  | _, .eventually _ p | _, .exAdom p | _, .exZ p => p.AllAffine
  | _, .conj p q | _, .disj p q | _, .since _ p q | _, .until _ p q => p.AllAffine && q.AllAffine

def IntPoly.NoVarIn {W : Type} (D : W → Bool) : IntPoly W → Bool
  | .const _ => true
  | .var w => !(D w)
  | .add a b | .sub a b | .mul a b => a.NoVarIn D && b.NoVarIn D

def IntPoly.LinearIn {W : Type} (D : W → Bool) : IntPoly W → Bool
  | .const _ | .var _ => true
  | .add a b | .sub a b => a.LinearIn D && b.LinearIn D
  | .mul a b =>
      (a.NoVarIn D && b.NoVarIn D) ||
      ((intPolyConstant a).isSome && b.LinearIn D) ||
      ((intPolyConstant b).isSome && a.LinearIn D)

def IntArithAtom.LinearIn {W : Type} (D : W → Bool) : IntArithAtom W → Bool
  | .cmp _ a b => a.LinearIn D && b.LinearIn D
  | .congr e _ _ _ => e.LinearIn D

def IntFormula.LinearInExZAux {σ : Vocabulary} : {W : Type} → (W → Bool) → IntFormula σ W → Bool
  | _, isZ, .atom a => a.LinearIn isZ
  | _, _, .rel _ _ | _, _, .tp _ => true
  | _, isZ, .neg p | _, isZ, .prev _ p | _, isZ, .once _ p
  | _, isZ, .next _ p | _, isZ, .eventually _ p => p.LinearInExZAux isZ
  | _, isZ, .conj p q | _, isZ, .disj p q
  | _, isZ, .since _ p q | _, isZ, .until _ p q =>
      p.LinearInExZAux isZ && q.LinearInExZAux isZ
  | _, isZ, .exAdom p => p.LinearInExZAux (fun | none => false | some w => isZ w)
  | _, isZ, .exZ p => p.LinearInExZAux (fun | none => true | some w => isZ w)

def IntFormula.LinearInExZ {σ : Vocabulary} {V : Type} (φ : IntFormula σ V) : Bool :=
  φ.LinearInExZAux (fun _ => false)

private theorem intPoly_affine_linear {W : Type} (D : W → Bool) (p : IntPoly W)
    (h : p.IsAffine = true) : p.LinearIn D = true := by
  induction p with
  | const _ | var _ => rfl
  | add a b ia ib | sub a b ia ib =>
      simp only [IntPoly.IsAffine, Bool.and_eq_true] at h
      simp [IntPoly.LinearIn, ia h.1, ib h.2]
  | mul a b ia ib =>
      simp only [IntPoly.IsAffine, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · simp [IntPoly.LinearIn, h.1, ib h.2]
      · simp [IntPoly.LinearIn, h.1, ia h.2]

theorem IntFormula.allAffine_imp_linearInExZAux {σ : Vocabulary} {W : Type} (isZ : W → Bool)
    (φ : IntFormula σ W) (h : φ.AllAffine = true) : φ.LinearInExZAux isZ = true := by
  induction φ with
  | atom a =>
      cases a with
      | cmp op a b =>
          simp only [AllAffine, IntArithAtom.IsAffine, Bool.and_eq_true] at h
          simp [LinearInExZAux, IntArithAtom.LinearIn, intPoly_affine_linear isZ a h.1,
            intPoly_affine_linear isZ b h.2]
      | congr e m hm r => exact intPoly_affine_linear isZ e h
  | rel _ _ | tp _ => rfl
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      simp only [AllAffine, Bool.and_eq_true] at h
      simp [LinearInExZAux, ia isZ h.1, ib isZ h.2]
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih isZ h
  | exAdom _ ih => exact ih (fun | none => false | some w => isZ w) h
  | exZ _ ih => exact ih (fun | none => true | some w => isZ w) h

def IntFormula.TargetLinear {σ : Vocabulary} :
    {W : Type} → IntTargeting W → IntFormula σ W → Bool
  | _, D, .atom a => a.LinearIn D.test
  | _, _, .rel _ _ | _, _, .tp _ => true
  | _, D, .neg p | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p => p.TargetLinear D
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q => p.TargetLinear D && q.TargetLinear D
  | _, D, .exAdom p | _, D, .exZ p => p.TargetLinear D.lift

def splitTargetIntPoly? {W : Type} (D : IntTargeting W) :
    IntPoly W → Option (Int × IntPoly W)
  | .const c => some (0, .const c)
  | .var w => if D.test w then some (1, .const 0) else some (0, .var w)
  | .add a b => do
      let (ca, ra) ← splitTargetIntPoly? D a
      let (cb, rb) ← splitTargetIntPoly? D b
      pure (ca + cb, .add ra rb)
  | .sub a b => do
      let (ca, ra) ← splitTargetIntPoly? D a
      let (cb, rb) ← splitTargetIntPoly? D b
      pure (ca - cb, .sub ra rb)
  | .mul a b => do
      let (ca, ra) ← splitTargetIntPoly? D a
      let (cb, rb) ← splitTargetIntPoly? D b
      if a.NoTarget D && b.NoTarget D then
        pure (0, .mul ra rb)
      else
        match intPolyConstant a with
        | some k => pure (k * cb, .mul (.const k) rb)
        | none => do
            let k ← intPolyConstant b
            pure (k * ca, .mul (.const k) ra)

private theorem intPoly_constant_props {W : Type} (p : IntPoly W) {k : Int}
    (h : intPolyConstant p = some k) :
    (∀ μ, p.eval μ = k) ∧ (∀ D, p.NoVarIn D = true) := by
  induction p generalizing k <;>
    simp only [intPolyConstant, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, reduceCtorEq] at h
  case const c => subst k; exact ⟨fun _ => rfl, fun _ => rfl⟩
  all_goals
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rename_i ia ib
    exact ⟨fun μ => by simp [IntPoly.eval, (ia ha).1 μ, (ib hb).1 μ],
      fun D => by simp [IntPoly.NoVarIn, (ia ha).2 D, (ib hb).2 D]⟩

private theorem intPoly_noVarIn_mono {W : Type} {D D' : W → Bool}
    (h : ∀ w, D' w = true → D w = true) (p : IntPoly W)
    (hp : p.NoVarIn D = true) : p.NoVarIn D' = true := by
  induction p with
  | const _ => rfl
  | var w =>
      simp only [IntPoly.NoVarIn, Bool.not_eq_true'] at hp ⊢
      cases hw : D' w
      · rfl
      · exact False.elim (Bool.noConfusion (hp.symm.trans (h w hw)))
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib =>
      simp only [IntPoly.NoVarIn, Bool.and_eq_true] at hp ⊢
      exact ⟨ia hp.1, ib hp.2⟩

private theorem intPoly_noVarIn_linear {W : Type} (D : W → Bool) (p : IntPoly W)
    (h : p.NoVarIn D = true) : p.LinearIn D = true := by
  induction p with
  | const _ | var _ => rfl
  | add _ _ ia ib | sub _ _ ia ib =>
      simp only [IntPoly.NoVarIn, Bool.and_eq_true] at h
      simp [IntPoly.LinearIn, ia h.1, ib h.2]
  | mul _ _ =>
      simp only [IntPoly.NoVarIn, Bool.and_eq_true] at h
      simp [IntPoly.LinearIn, h.1, h.2]

private theorem intPoly_linear_mul_parts {W : Type} {D : W → Bool} {a b : IntPoly W}
    (h : (IntPoly.mul a b).LinearIn D = true) :
    a.LinearIn D = true ∧ b.LinearIn D = true := by
  simp only [IntPoly.LinearIn, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨hb, ha⟩
  · exact ⟨intPoly_noVarIn_linear D a ha, intPoly_noVarIn_linear D b hb⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ha
    exact ⟨intPoly_noVarIn_linear D a ((intPoly_constant_props a hk).2 D), hb⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hb
    exact ⟨ha, intPoly_noVarIn_linear D b ((intPoly_constant_props b hk).2 D)⟩

private theorem intPoly_noTarget_eq_noVarIn {W : Type} (D : IntTargeting W) (p : IntPoly W) :
    p.NoTarget D = p.NoVarIn D.test := by
  induction p <;> simp [IntPoly.NoTarget, IntPoly.NoVarIn, *]

private theorem splitInt_of_noTarget {W : Type} (D : IntTargeting W) (p : IntPoly W)
    (h : p.NoTarget D = true) : splitTargetIntPoly? D p = some (0, p) := by
  induction p with
  | const _ => rfl
  | var w =>
      have hw : D.test w = false := by simpa [IntPoly.NoTarget] using h
      simp [splitTargetIntPoly?, hw]
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib =>
      simp only [IntPoly.NoTarget, Bool.and_eq_true] at h
      simp [splitTargetIntPoly?, ia h.1, ib h.2, h.1, h.2]

theorem splitTargetIntPoly?_isSome_of_linearIn {W : Type} (D : IntTargeting W)
    {isZ : W → Bool} (hD : ∀ w, D.test w = true → isZ w = true)
    {p : IntPoly W} (hp : p.LinearIn isZ = true) :
    (splitTargetIntPoly? D p).isSome = true := by
  induction p with
  | const _ => rfl
  | var w => by_cases hw : D.test w = true <;> simp [splitTargetIntPoly?, hw]
  | add a b ia ib | sub a b ia ib =>
      simp only [IntPoly.LinearIn, Bool.and_eq_true] at hp
      obtain ⟨⟨ca, ra⟩, ha⟩ := Option.isSome_iff_exists.mp (ia hp.1)
      obtain ⟨⟨cb, rb⟩, hb⟩ := Option.isSome_iff_exists.mp (ib hp.2)
      simp [splitTargetIntPoly?, ha, hb]
  | mul a b ia ib =>
      have ⟨hla, hlb⟩ := intPoly_linear_mul_parts hp
      obtain ⟨⟨ca, ra⟩, ha⟩ := Option.isSome_iff_exists.mp (ia hla)
      obtain ⟨⟨cb, rb⟩, hb⟩ := Option.isSome_iff_exists.mp (ib hlb)
      simp only [IntPoly.LinearIn, Bool.or_eq_true, Bool.and_eq_true] at hp
      simp only [splitTargetIntPoly?, ha, hb, Bool.and_eq_true]
      split
      · rfl
      · rename_i hn
        rcases hp with (⟨ha', hb'⟩ | ⟨ha', _⟩) | ⟨hb', _⟩
        · exact False.elim (hn ⟨by rw [intPoly_noTarget_eq_noVarIn]; exact intPoly_noVarIn_mono hD a ha',
            by rw [intPoly_noTarget_eq_noVarIn]; exact intPoly_noVarIn_mono hD b hb'⟩)
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ha'
          simp [hk]
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hb'
          cases intPolyConstant a <;> simp [hk]

theorem splitTargetIntPoly?_spec {W : Type} (T : IntTarget W) {p : IntPoly W}
    {c : Int} {r : IntPoly W} (hs : splitTargetIntPoly? T.asTargeting p = some (c, r)) :
    r.NoTarget T.asTargeting = true ∧
      ∀ (μ : W → Int) (x : Int), p.eval (T.evalUpdate μ x) = c * x + r.eval μ := by
  induction p generalizing c r with
  | const k =>
      cases hs
      simp [IntPoly.NoTarget, IntPoly.eval]
  | var w =>
      by_cases hw : T.test w = true
      · simp [splitTargetIntPoly?, IntTarget.asTargeting, hw] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp [IntPoly.NoTarget, IntPoly.eval, IntTarget.evalUpdate, hw]
      · simp [splitTargetIntPoly?, IntTarget.asTargeting, hw] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp [IntPoly.NoTarget, IntPoly.eval, IntTarget.evalUpdate, IntTarget.asTargeting, hw]
  | add a b ia ib | sub a b ia ib =>
      cases ha : splitTargetIntPoly? T.asTargeting a with
      | none => simp [splitTargetIntPoly?, ha] at hs
      | some aa =>
        cases hb : splitTargetIntPoly? T.asTargeting b with
        | none => simp [splitTargetIntPoly?, ha, hb] at hs
        | some bb =>
          obtain ⟨ca, ra⟩ := aa
          obtain ⟨cb, rb⟩ := bb
          simp [splitTargetIntPoly?, ha, hb] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have ⟨hna, hea⟩ := ia ha
          have ⟨hnb, heb⟩ := ib hb
          refine ⟨by simp [IntPoly.NoTarget, hna, hnb], fun μ x => ?_⟩
          simp only [IntPoly.eval, hea μ x, heb μ x]
          ring
  | mul a b ia ib =>
      by_cases hn : a.NoTarget T.asTargeting && b.NoTarget T.asTargeting
      · have hh := splitInt_of_noTarget T.asTargeting (.mul a b) hn
        rw [hh] at hs
        cases hs
        refine ⟨hn, fun μ x => ?_⟩
        rw [IntPoly.eval_noTarget T (p := .mul a b) hn]
        simp
      · cases ha : splitTargetIntPoly? T.asTargeting a with
        | none => simp [splitTargetIntPoly?, ha] at hs
        | some aa =>
          cases hb : splitTargetIntPoly? T.asTargeting b with
          | none => simp [splitTargetIntPoly?, ha, hb] at hs
          | some bb =>
            obtain ⟨ca, ra⟩ := aa
            obtain ⟨cb, rb⟩ := bb
            simp only [splitTargetIntPoly?, ha, hb, hn] at hs
            cases hk : intPolyConstant a with
            | some k =>
                simp [hk] at hs
                obtain ⟨rfl, rfl⟩ := hs
                have ⟨hnb, heb⟩ := ib hb
                refine ⟨by simp [IntPoly.NoTarget, hnb], fun μ x => ?_⟩
                simp only [IntPoly.eval, (intPoly_constant_props a hk).1 _, heb μ x]
                ring
            | none =>
                cases hk' : intPolyConstant b with
                | none => simp [hk, hk'] at hs
                | some k =>
                    simp [hk, hk'] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    have ⟨hna, hea⟩ := ia ha
                    refine ⟨by simp [IntPoly.NoTarget, hna], fun μ x => ?_⟩
                    simp only [IntPoly.eval, (intPoly_constant_props b hk').1 _, hea μ x]
                    ring

def intAtomTargetCoeff? {W : Type} (D : IntTargeting W) : IntArithAtom W → Option Int
  | .cmp _ a b => do
      let (ca, _) ← splitTargetIntPoly? D a
      let (cb, _) ← splitTargetIntPoly? D b
      pure (ca - cb)
  | .congr e _ _ _ => do
      let (ce, _) ← splitTargetIntPoly? D e
      pure ce

def intTargetCoeffLcm {σ : Vocabulary} :
    {W : Type} → IntTargeting W → IntFormula σ W → Nat
  | _, D, .atom a =>
      match intAtomTargetCoeff? D a with
      | some c => nonzeroNat c.natAbs
      | none => 1
  | _, _, .rel _ _ | _, _, .tp _ => 1
  | _, D, .neg p | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p => intTargetCoeffLcm D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q =>
      Nat.lcm (intTargetCoeffLcm D p) (intTargetCoeffLcm D q)
  | _, D, .exAdom p | _, D, .exZ p => intTargetCoeffLcm D.lift p

private theorem lia_nonzeroNat_pos (k : Nat) : 0 < nonzeroNat k := by
  unfold nonzeroNat
  split <;> omega

theorem intTargetCoeffLcm_pos {σ : Vocabulary} :
    ∀ {W : Type} (D : IntTargeting W) (φ : IntFormula σ W), 0 < intTargetCoeffLcm D φ := by
  intro W D φ
  induction φ with
  | atom a =>
      cases h : intAtomTargetCoeff? D a <;>
        simp [intTargetCoeffLcm, h, lia_nonzeroNat_pos]
  | rel _ _ | tp _ => exact Nat.one_pos
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih D
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact Nat.lcm_pos (ia D) (ib D)
  | exAdom _ ih | exZ _ ih => exact ih D.lift

def scaleIntAtom (L : Nat) {W : Type} (T : IntTarget W) : IntArithAtom W → IntArithAtom W
  | .cmp op a b =>
      match splitTargetIntPoly? T.asTargeting a, splitTargetIntPoly? T.asTargeting b with
      | some (ca, ra), some (cb, rb) =>
          let c := ca - cb
          let rest := IntPoly.sub ra rb
          if c = 0 then
            .cmp op rest (.const 0)
          else if 0 < c then
            let q : Int := (L : Int) / c
            .cmp op (.add (.var T.var) (.mul (.const q) rest)) (.const 0)
          else
            let q : Int := (L : Int) / (-c)
            .cmp op.rev (.add (.var T.var) (.mul (.const (-q)) rest)) (.const 0)
      | _, _ => .cmp op a b
  | .congr e m hm r =>
      match splitTargetIntPoly? T.asTargeting e with
      | some (c, rest) =>
          if c = 0 then
            .congr rest m hm r
          else
            let q : Nat := L / c.natAbs
            if hq : 0 < q then
              if 0 < c then
                .congr (.add (.var T.var) (.mul (.const (q : Int)) rest)) (q * m)
                  (Nat.mul_pos hq hm) ((q : Int) * r)
              else
                .congr (.add (.var T.var) (.mul (.const (-(q : Int))) rest)) (q * m)
                  (Nat.mul_pos hq hm) (-(q : Int) * r)
            else
              .congr e m hm r
      | none => .congr e m hm r

def scaleIntFormula (L : Nat) {σ : Vocabulary} :
    {W : Type} → IntTarget W → IntFormula σ W → IntFormula σ W
  | _, T, .atom a => .atom (scaleIntAtom L T a)
  | _, _, .rel r xs => .rel r xs
  | _, _, .tp v => .tp v
  | _, T, .neg p => .neg (scaleIntFormula L T p)
  | _, T, .conj p q => .conj (scaleIntFormula L T p) (scaleIntFormula L T q)
  | _, T, .disj p q => .disj (scaleIntFormula L T p) (scaleIntFormula L T q)
  | _, T, .prev I p => .prev I (scaleIntFormula L T p)
  | _, T, .once I p => .once I (scaleIntFormula L T p)
  | _, T, .since I p q => .since I (scaleIntFormula L T p) (scaleIntFormula L T q)
  | _, T, .next I p => .next I (scaleIntFormula L T p)
  | _, T, .eventually I p => .eventually I (scaleIntFormula L T p)
  | _, T, .until I p q => .until I (scaleIntFormula L T p) (scaleIntFormula L T q)
  | _, T, .exAdom p => .exAdom (scaleIntFormula L T.lift p)
  | _, T, .exZ p => .exZ (scaleIntFormula L T.lift p)

def scaledIntAtomPeriod (L : Nat) {W : Type} (D : IntTargeting W) : IntArithAtom W → Nat
  | .cmp _ _ _ => 1
  | .congr e m _ _ =>
      match splitTargetIntPoly? D e with
      | some (c, _) => if c = 0 then 1 else nonzeroNat ((L / c.natAbs) * m)
      | none => m

def scaledIntBodyPeriod (L : Nat) {σ : Vocabulary} :
    {W : Type} → IntTargeting W → IntFormula σ W → Nat
  | _, D, .atom a => scaledIntAtomPeriod L D a
  | _, _, .rel _ _ | _, _, .tp _ => 1
  | _, D, .neg p | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p => scaledIntBodyPeriod L D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q =>
      Nat.lcm (scaledIntBodyPeriod L D p) (scaledIntBodyPeriod L D q)
  | _, D, .exAdom p | _, D, .exZ p => scaledIntBodyPeriod L D.lift p

/-- True joint period `M = lcm({L} ∪ {q · m_k})` where `q = L / |c_k|` (`philly.pdf` Prop. 1.32 corrected). -/
def scaledIntPeriod (L : Nat) {σ : Vocabulary} {W : Type} (D : IntTargeting W)
    (φ : IntFormula σ W) : Nat :=
  Nat.lcm (nonzeroNat L) (scaledIntBodyPeriod L D φ)

private theorem scaledIntBodyPeriod_pos (L : Nat) {σ : Vocabulary} :
    ∀ {W : Type} (D : IntTargeting W) (φ : IntFormula σ W), 0 < scaledIntBodyPeriod L D φ := by
  intro W D φ
  induction φ with
  | atom a =>
      cases a with
      | cmp _ _ _ => exact Nat.one_pos
      | congr e m hm r =>
          simp only [scaledIntBodyPeriod, scaledIntAtomPeriod]
          split
          · split
            · decide
            · exact lia_nonzeroNat_pos _
          · exact hm
  | rel _ _ | tp _ => exact Nat.one_pos
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih D
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact Nat.lcm_pos (ia D) (ib D)
  | exAdom _ ih | exZ _ ih => exact ih D.lift

theorem scaledIntPeriod_pos (L : Nat) {σ : Vocabulary} {W : Type} (D : IntTargeting W)
    (φ : IntFormula σ W) : 0 < scaledIntPeriod L D φ := by
  exact Nat.lcm_pos (lia_nonzeroNat_pos L) (scaledIntBodyPeriod_pos L D φ)

theorem dvd_scaledIntPeriod_self (L : Nat) (hL : 0 < L) {σ : Vocabulary} {W : Type}
    (D : IntTargeting W) (φ : IntFormula σ W) : L ∣ scaledIntPeriod L D φ := by
  simpa only [scaledIntPeriod, nonzeroNat, hL.ne', ite_false] using
    (Nat.dvd_lcm_left (nonzeroNat L) (scaledIntBodyPeriod L D φ))

def isUnitScaledIntAtom {W : Type} (D : IntTargeting W) : IntArithAtom W → Bool
  | .cmp _ a b =>
      if a.NoTarget D && b.NoTarget D then true
      else
        match a, b with
        | .add (.var w) rest, .const 0 => D.test w && rest.NoTarget D
        | _, _ => false
  | .congr e _ _ _ =>
      if e.NoTarget D then true
      else
        match e with
        | .add (.var w) rest => D.test w && rest.NoTarget D
        | _ => false

def isUnitScaledIntFormula {σ : Vocabulary} :
    {W : Type} → IntTargeting W → IntFormula σ W → Bool
  | _, D, .atom a => isUnitScaledIntAtom D a
  | _, _, .rel _ _ | _, _, .tp _ => true
  | _, D, .neg p | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p => isUnitScaledIntFormula D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q =>
      isUnitScaledIntFormula D p && isUnitScaledIntFormula D q
  | _, D, .exAdom p | _, D, .exZ p => isUnitScaledIntFormula D.lift p

def unitIntFormulaPeriod {σ : Vocabulary} :
    {W : Type} → IntTargeting W → IntFormula σ W → Nat
  | _, D, .atom (.congr (.add (.var w) rest) m _ _) =>
      if D.test w && rest.NoTarget D then m else 1
  | _, _, .atom _ | _, _, .rel _ _ | _, _, .tp _ => 1
  | _, D, .neg p | _, D, .prev _ p | _, D, .once _ p
  | _, D, .next _ p | _, D, .eventually _ p => unitIntFormulaPeriod D p
  | _, D, .conj p q | _, D, .disj p q
  | _, D, .since _ p q | _, D, .until _ p q =>
      Nat.lcm (unitIntFormulaPeriod D p) (unitIntFormulaPeriod D q)
  | _, D, .exAdom p | _, D, .exZ p => unitIntFormulaPeriod D.lift p

theorem unitIntFormulaPeriod_pos {σ : Vocabulary} :
    ∀ {W : Type} (D : IntTargeting W) (φ : IntFormula σ W), 0 < unitIntFormulaPeriod D φ := by
  intro W D φ
  induction φ with
  | atom a =>
      cases a with
      | cmp _ _ _ => exact Nat.one_pos
      | congr e m hm r =>
          cases e with
          | add a b =>
              cases a with
              | var w =>
                  simp only [unitIntFormulaPeriod]
                  split
                  · exact hm
                  · exact Nat.one_pos
              | const _ | add _ _ | sub _ _ | mul _ _ => exact Nat.one_pos
          | const _ | var _ | sub _ _ | mul _ _ => exact Nat.one_pos
  | rel _ _ | tp _ => exact Nat.one_pos
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih D
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact Nat.lcm_pos (ia D) (ib D)
  | exAdom _ ih | exZ _ ih => exact ih D.lift

private theorem intSplit_of_targetLinear {W : Type} (T : IntTarget W) (p : IntPoly W)
    (h : p.LinearIn T.test = true) :
    ∃ c r, splitTargetIntPoly? T.asTargeting p = some (c, r) := by
  obtain ⟨⟨c, r⟩, hs⟩ := Option.isSome_iff_exists.mp
    (splitTargetIntPoly?_isSome_of_linearIn T.asTargeting (fun _ hw => hw) h)
  exact ⟨c, r, hs⟩

private theorem lia_scale_quotient {L : Nat} {c : Int} (hL : 0 < L)
    (hc : c ≠ 0) (hd : nonzeroNat c.natAbs ∣ L) :
    0 < L / c.natAbs ∧ (c.natAbs : Int) * ((L / c.natAbs : Nat) : Int) = (L : Int) := by
  have ha := Int.natAbs_pos.mpr hc
  have hd' : c.natAbs ∣ L := by simpa [nonzeroNat, ha.ne'] using hd
  refine ⟨Nat.div_pos (Nat.le_of_dvd hL hd') ha, ?_⟩
  exact_mod_cast Nat.mul_div_cancel' hd'

private theorem intTarget_asTargeting_test {W : Type} (T : IntTarget W) (w : W) :
    T.asTargeting.test w = T.test w := rfl

private theorem scaleIntAtom_isUnitScaled {σ : Vocabulary} {W : Type} (L : Nat) (hL : 0 < L)
    (T : IntTarget W) (a : IntArithAtom W) (hl : a.LinearIn T.test = true)
    (hd : (intTargetCoeffLcm T.asTargeting (IntFormula.atom a : IntFormula σ W)) ∣ L) :
    isUnitScaledIntAtom T.asTargeting (scaleIntAtom L T a) = true := by
  cases a with
  | cmp op a b =>
      simp only [IntArithAtom.LinearIn, Bool.and_eq_true] at hl
      obtain ⟨ca, ra, ha⟩ := intSplit_of_targetLinear T a hl.1
      obtain ⟨cb, rb, hb⟩ := intSplit_of_targetLinear T b hl.2
      have hna := (splitTargetIntPoly?_spec T ha).1
      have hnb := (splitTargetIntPoly?_spec T hb).1
      by_cases hc : ca - cb = 0
      · simp [scaleIntAtom, ha, hb, hc, isUnitScaledIntAtom, IntPoly.NoTarget, hna, hnb]
      · by_cases hp : cb < ca <;>
          simp [scaleIntAtom, ha, hb, hc, hp, isUnitScaledIntAtom, IntPoly.NoTarget,
            intTarget_asTargeting_test, T.test_var, hna, hnb]
  | congr e m hm r =>
      obtain ⟨c, rest, he⟩ := intSplit_of_targetLinear T e hl
      have hn := (splitTargetIntPoly?_spec T he).1
      by_cases hc : c = 0
      · simp [scaleIntAtom, he, hc, isUnitScaledIntAtom, hn]
      · have hd' : nonzeroNat c.natAbs ∣ L := by
          simpa [intTargetCoeffLcm, intAtomTargetCoeff?, he] using hd
        have hq := (lia_scale_quotient hL hc hd').1
        by_cases hp : 0 < c <;>
          (simp only [scaleIntAtom, he, hc, hq, hp, ↓reduceIte, ↓reduceDIte]
           simp [isUnitScaledIntAtom, IntPoly.NoTarget, intTarget_asTargeting_test, T.test_var, hn])

private theorem unitIntFormulaPeriod_freeCongr {σ : Vocabulary} {W : Type}
    (D : IntTargeting W) (p : IntPoly W) (m : Nat) (hm : 0 < m) (r : Int)
    (hn : p.NoTarget D = true) :
    unitIntFormulaPeriod D (IntFormula.atom (.congr p m hm r) : IntFormula σ W) = 1 := by
  cases p with
  | add a b =>
      cases a with
      | var w =>
          simp only [IntPoly.NoTarget, Bool.and_eq_true, Bool.not_eq_true'] at hn
          simp [unitIntFormulaPeriod, hn.1]
      | const _ | add _ _ | sub _ _ | mul _ _ => rfl
  | const _ | var _ | sub _ _ | mul _ _ => rfl

private theorem unitIntFormulaPeriod_scaleIntAtom_dvd {σ : Vocabulary} {W : Type}
    (L : Nat) (hL : 0 < L) (T : IntTarget W) (a : IntArithAtom W)
    (hl : a.LinearIn T.test = true)
    (hd : intTargetCoeffLcm T.asTargeting (IntFormula.atom a : IntFormula σ W) ∣ L) :
    unitIntFormulaPeriod T.asTargeting (IntFormula.atom (scaleIntAtom L T a) : IntFormula σ W) ∣
      scaledIntAtomPeriod L T.asTargeting a := by
  cases a with
  | cmp op a b =>
      simp only [IntArithAtom.LinearIn, Bool.and_eq_true] at hl
      obtain ⟨ca, ra, ha⟩ := intSplit_of_targetLinear T a hl.1
      obtain ⟨cb, rb, hb⟩ := intSplit_of_targetLinear T b hl.2
      by_cases hc : ca - cb = 0
      · simp [scaleIntAtom, ha, hb, hc, unitIntFormulaPeriod, scaledIntAtomPeriod]
      · by_cases hp : cb < ca <;>
          simp [scaleIntAtom, ha, hb, hc, hp, unitIntFormulaPeriod, scaledIntAtomPeriod]
  | congr e m hm r =>
      obtain ⟨c, rest, he⟩ := intSplit_of_targetLinear T e hl
      have hn := (splitTargetIntPoly?_spec T he).1
      by_cases hc : c = 0
      · simp [scaleIntAtom, he, hc, scaledIntAtomPeriod,
          unitIntFormulaPeriod_freeCongr T.asTargeting rest m hm r hn]
      · have hd' : nonzeroNat c.natAbs ∣ L := by
          simpa [intTargetCoeffLcm, intAtomTargetCoeff?, he] using hd
        have hq := (lia_scale_quotient hL hc hd').1
        have hqm := Nat.mul_pos hq hm
        by_cases hp : 0 < c <;>
          (simp only [scaleIntAtom, scaledIntAtomPeriod, he, hc, hp, hq, ↓reduceIte, ↓reduceDIte]
           simp only [unitIntFormulaPeriod, IntPoly.NoTarget, intTarget_asTargeting_test,
             T.test_var, hn, Bool.and_self, ↓reduceIte, nonzeroNat, hqm.ne', dvd_refl])

theorem scaleIntFormula_isUnitScaled {σ : Vocabulary} (L : Nat) (hL : 0 < L) :
    ∀ {W : Type} (T : IntTarget W) (φ : IntFormula σ W),
      φ.TargetLinear T.asTargeting = true →
      (intTargetCoeffLcm T.asTargeting φ) ∣ L →
      isUnitScaledIntFormula T.asTargeting (scaleIntFormula L T φ) = true := by
  intro W T φ
  induction φ with
  | atom a => exact scaleIntAtom_isUnitScaled (σ := σ) L hL T a
  | rel _ _ | tp _ => exact fun _ _ => rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih T
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      intro hl hd
      simp only [IntFormula.TargetLinear, Bool.and_eq_true] at hl
      simp only [intTargetCoeffLcm, Nat.lcm_dvd_iff] at hd
      simp [scaleIntFormula, isUnitScaledIntFormula, ia T hl.1 hd.1, ib T hl.2 hd.2]
  | exAdom _ ih | exZ _ ih => exact ih T.lift

private theorem unitIntFormulaPeriod_scaleIntFormula_body_dvd {σ : Vocabulary}
    (L : Nat) (hL : 0 < L) {W : Type} (T : IntTarget W) (φ : IntFormula σ W)
    (hl : φ.TargetLinear T.asTargeting = true) (hd : intTargetCoeffLcm T.asTargeting φ ∣ L) :
    unitIntFormulaPeriod T.asTargeting (scaleIntFormula L T φ) ∣ scaledIntBodyPeriod L T.asTargeting φ := by
  induction φ with
  | atom a => exact unitIntFormulaPeriod_scaleIntAtom_dvd (σ := σ) L hL T a hl hd
  | rel _ _ | tp _ => exact dvd_rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih T hl hd
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      simp only [IntFormula.TargetLinear, Bool.and_eq_true] at hl
      simp only [intTargetCoeffLcm, Nat.lcm_dvd_iff] at hd
      exact Nat.lcm_dvd (dvd_trans (ia T hl.1 hd.1) (Nat.dvd_lcm_left _ _))
        (dvd_trans (ib T hl.2 hd.2) (Nat.dvd_lcm_right _ _))
  | exAdom _ ih | exZ _ ih => exact ih T.lift hl hd

theorem unitIntFormulaPeriod_scaleIntFormula_dvd {σ : Vocabulary} (L : Nat) (hL : 0 < L) :
    ∀ {W : Type} (T : IntTarget W) (φ : IntFormula σ W),
      φ.TargetLinear T.asTargeting = true →
      (intTargetCoeffLcm T.asTargeting φ) ∣ L →
      unitIntFormulaPeriod T.asTargeting (scaleIntFormula L T φ) ∣ scaledIntPeriod L T.asTargeting φ := by
  intro W T φ hl hd
  exact dvd_trans (unitIntFormulaPeriod_scaleIntFormula_body_dvd L hL T φ hl hd)
    (Nat.dvd_lcm_right _ _)

private theorem lia_cmp_zero_scale_pos (op : CmpOp) {q X : Int} (hq : 0 < q) :
    op.eval (q * X) 0 ↔ op.eval X 0 := by
  cases op with
  | eq => exact mul_eq_zero_iff_left hq.ne'
  | ne => exact not_congr (mul_eq_zero_iff_left hq.ne')
  | lt | le | gt | ge =>
      simp only [CmpOp.eval]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

private theorem lia_cmp_zero_scale_neg (op : CmpOp) {q X : Int} (hq : 0 < q) :
    op.rev.eval ((-q) * X) 0 ↔ op.eval X 0 := by
  have hneg : (-q) ≠ 0 := by omega
  cases op with
  | eq => simp only [CmpOp.eval, CmpOp.rev]; exact mul_eq_zero_iff_left hneg
  | ne => simp only [CmpOp.eval, CmpOp.rev]; exact not_congr (mul_eq_zero_iff_left hneg)
  | lt | le | gt | ge =>
      simp only [CmpOp.eval, CmpOp.rev]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

private theorem lia_congr_scale_mul {q m : Nat} (hq : 0 < q) (k X r : Int)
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


private theorem lia_cmp_sub_zero (op : CmpOp) (a b : Int) :
    op.eval (a - b) 0 ↔ op.eval a b := by
  cases op <;> simp only [CmpOp.eval] <;> omega

private theorem intTarget_evalUpdate_var {W : Type} (T : IntTarget W) (μ : W → Int) (x : Int) :
    T.evalUpdate μ x T.var = x := by simp [IntTarget.evalUpdate, T.test_var]

private theorem eval_scaleIntAtom_iff {σ : Vocabulary} {W : Type} (L : Nat) (hL : 0 < L)
    (T : IntTarget W) (a : IntArithAtom W) (hl : a.LinearIn T.test = true)
    (hd : intTargetCoeffLcm T.asTargeting (IntFormula.atom a : IntFormula σ W) ∣ L)
    (μ : W → Int) (z : Int) :
    (scaleIntAtom L T a).eval (T.evalUpdate μ ((L : Int) * z)) ↔ a.eval (T.evalUpdate μ z) := by
  cases a with
  | cmp op a b =>
      simp only [IntArithAtom.LinearIn, Bool.and_eq_true] at hl
      obtain ⟨ca, ra, ha⟩ := intSplit_of_targetLinear T a hl.1
      obtain ⟨cb, rb, hb⟩ := intSplit_of_targetLinear T b hl.2
      have ⟨hna, hea⟩ := splitTargetIntPoly?_spec T ha
      have ⟨hnb, heb⟩ := splitTargetIntPoly?_spec T hb
      let c := ca - cb
      let g := ra.eval μ - rb.eval μ
      have hd' : nonzeroNat c.natAbs ∣ L := by
        simpa [intTargetCoeffLcm, intAtomTargetCoeff?, ha, hb, c] using hd
      have hdiff : ca * z + ra.eval μ - (cb * z + rb.eval μ) = c * z + g := by
        dsimp [c, g]
        ring
      have hcmp : op.eval (c * z + g) 0 ↔ (IntArithAtom.cmp op a b).eval (T.evalUpdate μ z) := by
        rw [← hdiff, lia_cmp_sub_zero]
        simp only [IntArithAtom.eval, hea, heb]
      simp only [scaleIntAtom, ha, hb]
      change (if c = 0 then IntArithAtom.cmp op (.sub ra rb) (.const 0)
        else if 0 < c then .cmp op (.add (.var T.var) (.mul (.const ((L : Int) / c)) (.sub ra rb))) (.const 0)
        else .cmp op.rev (.add (.var T.var) (.mul (.const (-((L : Int) / -c))) (.sub ra rb))) (.const 0)).eval
          (T.evalUpdate μ ((L : Int) * z)) ↔ _
      rw [← hcmp]
      by_cases hc : c = 0
      · simp [hc, IntArithAtom.eval, IntPoly.eval, IntPoly.eval_noTarget T hna,
          IntPoly.eval_noTarget T hnb, g]
      · obtain ⟨hq, hmul⟩ := lia_scale_quotient hL hc hd'
        have hqz : 0 < ((L / c.natAbs : Nat) : Int) := by exact_mod_cast hq
        by_cases hp : 0 < c
        · have habs : (c.natAbs : Int) = c := by omega
          have hcast : (L : Int) / c = ((L / c.natAbs : Nat) : Int) := by
            rw [Int.natCast_ediv, habs]
          rw [habs] at hmul
          simp only [hc, hp, ↓reduceIte, IntArithAtom.eval, IntPoly.eval,
            intTarget_evalUpdate_var, IntPoly.eval_noTarget T hna, IntPoly.eval_noTarget T hnb, hcast]
          change op.eval ((L : Int) * z + ((L / c.natAbs : Nat) : Int) * g) 0 ↔ _
          rw [← hmul]
          convert lia_cmp_zero_scale_pos op (X := c * z + g) hqz using 2; ring
        · have habs : (c.natAbs : Int) = -c := by omega
          have hcast : (L : Int) / -c = ((L / c.natAbs : Nat) : Int) := by
            rw [Int.natCast_ediv, habs]
          rw [habs] at hmul
          simp only [hc, hp, ↓reduceIte, IntArithAtom.eval, IntPoly.eval,
            intTarget_evalUpdate_var, IntPoly.eval_noTarget T hna, IntPoly.eval_noTarget T hnb, hcast]
          change op.rev.eval ((L : Int) * z + (-((L / c.natAbs : Nat) : Int)) * g) 0 ↔ _
          rw [← hmul]
          convert lia_cmp_zero_scale_neg op (X := c * z + g) hqz using 2; ring
  | congr e m hm r =>
      obtain ⟨c, rest, he⟩ := intSplit_of_targetLinear T e hl
      have ⟨hn, hev⟩ := splitTargetIntPoly?_spec T he
      simp only [scaleIntAtom, he, IntArithAtom.eval, hev μ z]
      by_cases hc : c = 0
      · simp [hc, IntPoly.eval_noTarget T hn]
      · have hd' : nonzeroNat c.natAbs ∣ L := by
          simpa [intTargetCoeffLcm, intAtomTargetCoeff?, he] using hd
        obtain ⟨hq, hmul⟩ := lia_scale_quotient hL hc hd'
        let q := L / c.natAbs
        by_cases hp : 0 < c
        · have habs : (c.natAbs : Int) = c := by omega
          rw [habs] at hmul
          simp only [hc, hq, hp, ↓reduceIte, ↓reduceDIte, IntPoly.eval,
            intTarget_evalUpdate_var, IntPoly.eval_noTarget T hn]
          have heq : (L : Int) * z + (q : Int) * rest.eval μ =
              (q : Int) * (c * z + rest.eval μ) := by rw [← hmul]; ring
          change ((L : Int) * z + (q : Int) * rest.eval μ) % ((q * m : Nat) : Int) = _ ↔ _
          rw [heq]
          exact lia_congr_scale_mul hq (q : Int) _ r (Or.inl rfl)
        · have habs : (c.natAbs : Int) = -c := by omega
          rw [habs] at hmul
          simp only [hc, hq, hp, ↓reduceIte, ↓reduceDIte, IntPoly.eval,
            intTarget_evalUpdate_var, IntPoly.eval_noTarget T hn]
          have heq : (L : Int) * z + (-(q : Int)) * rest.eval μ =
              (-(q : Int)) * (c * z + rest.eval μ) := by rw [← hmul]; ring
          change ((L : Int) * z + (-(q : Int)) * rest.eval μ) % ((q * m : Nat) : Int) = _ ↔ _
          rw [heq]
          exact lia_congr_scale_mul hq (-(q : Int)) _ r (Or.inr rfl)

private theorem lia_noTargetIntRel_args {σ : Vocabulary} {W : Type} (D : IntTargeting W)
    (r : σ.Rel) (xs : Fin (σ.arity r) → W)
    (h : (IntFormula.rel r xs).NoTargetIntRel D = true) :
    ∀ k, D.test (xs k) = false := by
  simpa only [IntFormula.NoTargetIntRel, List.all_eq_true, List.mem_finRange,
    Bool.not_eq_true', forall_true_left] using h

private theorem lia_noTargetIntTp_arg {σ : Vocabulary} {W : Type} (D : IntTargeting W)
    (v : W) (h : (IntFormula.tp v : IntFormula σ W).NoTargetIntTp D = true) :
    D.test v = false := by simpa [IntFormula.NoTargetIntTp] using h

private theorem lia_and_parts {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by simpa only [Bool.and_eq_true] using h

private theorem lia_and_intro {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by simp [ha, hb]

theorem eval_scaleIntFormula_iff {σ : Vocabulary} (L : Nat) (hL : 0 < L)
    (τ : IntIndexedTrace σ) :
    ∀ {W : Type} (T : IntTarget W) (φ : IntFormula σ W),
      φ.NoExZ = true →
      NoTargetIntDB T.asTargeting φ = true →
      φ.TargetLinear T.asTargeting = true →
      (intTargetCoeffLcm T.asTargeting φ) ∣ L →
      ∀ (i : Fin τ.len) (μ : W → Int) (z : Int),
        (scaleIntFormula L T φ).sat τ i (T.evalUpdate μ ((L : Int) * z)) ↔
          φ.sat τ i (T.evalUpdate μ z) := by
  intro W T φ
  induction φ with
  | atom a =>
      intro _ _ hl hd i μ z
      exact eval_scaleIntAtom_iff (σ := σ) L hL T a hl hd μ z
  | rel r xs =>
      intro _ hdb _ _ i μ z
      have h := lia_noTargetIntRel_args T.asTargeting r xs (lia_and_parts hdb).1
      simp [scaleIntFormula, IntFormula.sat, IntTarget.evalUpdate, IntTarget.asTargeting] at h ⊢
      simp [h]
  | tp v =>
      intro _ hdb _ _ i μ z
      have h := lia_noTargetIntTp_arg (σ := σ) T.asTargeting v (lia_and_parts hdb).2
      simp [scaleIntFormula, IntFormula.sat, IntTarget.evalUpdate, IntTarget.asTargeting] at h ⊢
      simp [h]
  | neg p ih | prev _ p ih | once _ p ih | next _ p ih | eventually _ p ih =>
      intro hno hdb hl hd i μ z
      simp [scaleIntFormula, IntFormula.sat, ih T hno hdb hl hd]
  | conj p q ia ib | disj p q ia ib | since _ p q ia ib | «until» _ p q ia ib =>
      intro hno hdb hl hd i μ z
      simp only [IntFormula.NoExZ, IntFormula.TargetLinear, Bool.and_eq_true] at hno hl
      simp only [NoTargetIntDB, IntFormula.NoTargetIntRel, IntFormula.NoTargetIntTp,
        Bool.and_eq_true] at hdb
      simp only [intTargetCoeffLcm, Nat.lcm_dvd_iff] at hd
      have hp : NoTargetIntDB T.asTargeting p = true := lia_and_intro hdb.1.1 hdb.2.1
      have hq : NoTargetIntDB T.asTargeting q = true := lia_and_intro hdb.1.2 hdb.2.2
      simp [scaleIntFormula, IntFormula.sat, ia T hno.1 hp hl.1 hd.1, ib T hno.2 hq hl.2 hd.2]
  | exAdom p ih =>
      intro hno hdb hl hd i μ z
      simp only [scaleIntFormula, IntFormula.sat, T.evalUpdate_lift_intExtend]
      exact exists_congr fun a => and_congr_right fun _ => ih T.lift hno hdb hl hd i (intExtend μ a) z
  | exZ p ih => simp [IntFormula.NoExZ]

/-! ## Active-Domain Cut Templates (`IntTemplate`, `collectIntTemplates`, `realizedIntCuts_finite`) -/

structure IntErasure (W U : Type) where
  target : IntTarget W
  project : (w : W) → target.test w = false → U
  sourceVal : (U → Int) → Int → W → Int
  sourceVal_target : ∀ μ x w, target.test w = true → sourceVal μ x w = x
  sourceVal_project : ∀ μ x w (h : target.test w = false), sourceVal μ x w = μ (project w h)

def zeroIntErasure (V : Type) : IntErasure (Option V) V where
  target := IntTarget.root V
  project
  | none, h => absurd h (by simp [IntTarget.root])
  | some v, _ => v
  sourceVal := intExtend
  sourceVal_target := by
    intro μ x w hw
    cases w with
    | none => rfl
    | some _ => simp [IntTarget.root] at hw
  sourceVal_project := by
    intro μ x w hw
    cases w with
    | none => simp [IntTarget.root] at hw
    | some _ => rfl

def initialIntSlotErasure (K V : Type) : IntErasure (Option V) (Sum K V) where
  target := IntTarget.root V
  project
  | none, h => absurd h (by simp [IntTarget.root])
  | some v, _ => .inr v
  sourceVal μ x := intExtend (fun v => μ (.inr v)) x
  sourceVal_target := by
    intro μ x w hw
    cases w with
    | none => rfl
    | some _ => simp [IntTarget.root] at hw
  sourceVal_project := by
    intro μ x w hw
    cases w with
    | none => simp [IntTarget.root] at hw
    | some _ => rfl

def IntErasure.lift {W U : Type} (E : IntErasure W U) : IntErasure (Option W) (Option U) where
  target := E.target.lift
  project
  | none, _ => none
  | some w, hw => some (E.project w hw)
  sourceVal μ x := intExtend (E.sourceVal (fun u => μ (some u)) x) (μ none)
  sourceVal_target := by
    intro μ x w hw
    cases w with
    | none => cases hw
    | some v => exact E.sourceVal_target (fun u => μ (some u)) x v hw
  sourceVal_project := by
    intro μ x w hw
    cases w with
    | none => rfl
    | some v => exact E.sourceVal_project (fun u => μ (some u)) x v hw

theorem IntErasure.lift_sourceVal {W U : Type} (E : IntErasure W U)
    (μ : U → Int) (a x : Int) :
    E.lift.sourceVal (intExtend μ a) x = intExtend (E.sourceVal μ x) a := by
  funext o
  cases o <;> rfl

def eraseIntPoly? {W U : Type} (E : IntErasure W U) : IntPoly W → Option (IntPoly U)
  | .const c => some (.const c)
  | .var w =>
      if hw : E.target.test w = true then none
      else some (.var (E.project w (Bool.eq_false_of_not_eq_true hw)))
  | .add a b => do pure (.add (← eraseIntPoly? E a) (← eraseIntPoly? E b))
  | .sub a b => do pure (.sub (← eraseIntPoly? E a) (← eraseIntPoly? E b))
  | .mul a b => do pure (.mul (← eraseIntPoly? E a) (← eraseIntPoly? E b))

theorem eraseIntPoly?_isSome_of_noTarget {W U : Type} (E : IntErasure W U) :
    ∀ {p : IntPoly W}, p.NoTarget E.target.asTargeting = true →
      (eraseIntPoly? E p).isSome = true := by
  intro p h
  induction p with
  | const _ => rfl
  | var w =>
      have hw : E.target.test w = false := by simpa [IntPoly.NoTarget, IntTarget.asTargeting] using h
      simp [eraseIntPoly?, hw]
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
      obtain ⟨ra, ha⟩ := Option.isSome_iff_exists.mp (ia (lia_and_parts h).1)
      obtain ⟨rb, hb⟩ := Option.isSome_iff_exists.mp (ib (lia_and_parts h).2)
      simp [eraseIntPoly?, ha, hb]

theorem eraseIntPoly?_eval {W U : Type} (E : IntErasure W U) :
    ∀ {p : IntPoly W} {q : IntPoly U},
      eraseIntPoly? E p = some q →
      ∀ (μ : U → Int) (x : Int), q.eval μ = p.eval (E.sourceVal μ x) := by
  intro p
  induction p <;> intro q h μ x
  case const c =>
    cases h
    rfl
  case var w =>
    simp only [eraseIntPoly?] at h
    split at h
    · contradiction
    · rename_i hw
      cases h
      exact (E.sourceVal_project μ x w (Bool.eq_false_of_not_eq_true hw)).symm
  all_goals
    simp only [eraseIntPoly?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rename_i ia ib
    simp [IntPoly.eval, ia ha μ x, ib hb μ x]

structure IntTemplate (V : Type) where
  slots : Nat
  expr : IntPoly (Sum (Fin slots) V)

def IntTemplate.bind {V : Type} (t : IntTemplate (Option V)) : IntTemplate V where
  slots := t.slots + 1
  expr := t.expr.rename fun
    | .inl s => .inl s.succ
    | .inr none => .inl 0
    | .inr (some v) => .inr v

theorem IntTemplate.eval_bind_cons {V : Type} (t : IntTemplate (Option V))
    (a₀ : Int) (as : Fin t.slots → Int) (ν : V → Int) :
    t.bind.expr.eval (Sum.elim (Fin.cons a₀ as) ν) =
      t.expr.eval (Sum.elim as (intExtend ν a₀)) := by
  simp only [IntTemplate.bind, IntPoly.eval_rename]
  congr 1
  funext w
  rcases w with s | (_ | v) <;> rfl

def atomIntTemplates {W U : Type} (E : IntErasure W U) :
    IntArithAtom W → List (IntTemplate U)
  | .cmp _ (.add (.var w) rest) (.const 0) =>
      if E.target.test w then
        match eraseIntPoly? E (.sub (.const 0) rest) with
        | some expr => [⟨0, expr.rename Sum.inr⟩]
        | none => []
      else []
  | _ => []

def collectIntTemplates {σ : Vocabulary} :
    {W U : Type} → IntErasure W U → IntFormula σ W → List (IntTemplate U)
  | _, _, E, .atom a => atomIntTemplates E a
  | _, _, _, .rel _ _ | _, _, _, .tp _ | _, _, _, .exZ _ => []
  | _, _, E, .neg p | _, _, E, .prev _ p | _, _, E, .once _ p
  | _, _, E, .next _ p | _, _, E, .eventually _ p => collectIntTemplates E p
  | _, _, E, .conj p q | _, _, E, .disj p q
  | _, _, E, .since _ p q | _, _, E, .until _ p q =>
      collectIntTemplates E p ++ collectIntTemplates E q
  | _, _, E, .exAdom p => (collectIntTemplates E.lift p).map IntTemplate.bind

def allSlotAssignments : (k : Nat) → List Int → List (Fin k → Int)
  | 0, _ => [Fin.elim0]
  | k + 1, xs => xs.flatMap fun a => (allSlotAssignments k xs).map (Fin.cons a)

theorem mem_allSlotAssignments {k : Nat} {xs : List Int} {a : Fin k → Int} :
    a ∈ allSlotAssignments k xs ↔ ∀ s : Fin k, a s ∈ xs := by
  induction k with
  | zero =>
      have ha : a = Fin.elim0 := funext (fun z => z.elim0)
      subst a
      exact ⟨fun _ s => Fin.elim0 s, fun _ => List.mem_singleton_self _⟩
  | succ k ih =>
      simp only [allSlotAssignments, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨x, hx, tail, ht, rfl⟩
        exact fun s => Fin.cases hx (ih.mp ht) s
      · intro h
        refine ⟨a 0, h 0, fun s => a s.succ, ih.mpr (fun s => h s.succ), ?_⟩
        funext s
        exact Fin.cases rfl (fun _ => rfl) s

def realizedIntCuts {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (ν : V → Int) (templates : List (IntTemplate V)) : List Int :=
  templates.flatMap fun t =>
    (allSlotAssignments t.slots τ.dataValues).map fun a =>
      t.expr.eval (Sum.elim a ν)

theorem realizedIntCuts_finite {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (ν : V → Int) (templates : List (IntTemplate V)) :
    { c : Int | ∃ t ∈ templates, ∃ a : Fin t.slots → Int,
        (∀ s : Fin t.slots, a s ∈ τ.dataValues) ∧ t.expr.eval (Sum.elim a ν) = c }.Finite ∧
      ∀ c : Int,
        c ∈ realizedIntCuts τ ν templates ↔
          ∃ t ∈ templates, ∃ a : Fin t.slots → Int,
            (∀ s : Fin t.slots, a s ∈ τ.dataValues) ∧ t.expr.eval (Sum.elim a ν) = c := by
  have hmem (c : Int) :
      c ∈ realizedIntCuts τ ν templates ↔
        ∃ t ∈ templates, ∃ a : Fin t.slots → Int,
          (∀ s : Fin t.slots, a s ∈ τ.dataValues) ∧ t.expr.eval (Sum.elim a ν) = c := by
    simp only [realizedIntCuts, List.mem_flatMap, List.mem_map, mem_allSlotAssignments]
  refine ⟨?_, hmem⟩
  classical
  convert (realizedIntCuts τ ν templates).toFinset.finite_toSet using 1
  ext c
  simpa only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset] using (hmem c).symm

private theorem intPoly_sourceVal_noTarget {W U : Type} (E : IntErasure W U)
    (p : IntPoly W) (hn : p.NoTarget E.target.asTargeting = true) (μ : U → Int) (x y : Int) :
    p.eval (E.sourceVal μ x) = p.eval (E.sourceVal μ y) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (eraseIntPoly?_isSome_of_noTarget E hn)
  exact (eraseIntPoly?_eval E hq μ x).symm.trans (eraseIntPoly?_eval E hq μ y)

private theorem lia_emod_eq_of_period {x y : Int} {m M : Nat}
    (hd : m ∣ M) (h : x % (M : Int) = y % (M : Int)) :
    x % (m : Int) = y % (m : Int) := by
  have hd' : (m : Int) ∣ (M : Int) := by exact_mod_cast hd
  rw [← Int.emod_emod_of_dvd x hd', ← Int.emod_emod_of_dvd y hd', h]

private theorem lia_cmp_cut_congr (op : CmpOp) {x y g : Int}
    (h : (x < -g ↔ y < -g) ∧ (x = -g ↔ y = -g)) :
    op.eval (x + g) 0 ↔ op.eval (y + g) 0 := by
  have hl := le_iff_of_lt_eq_congr h
  cases op <;> simp only [CmpOp.eval] <;> omega

private theorem lia_cmp_template_mem {σ : Vocabulary} {W U : Type} (τ : IntIndexedTrace σ)
    (E : IntErasure W U) (μ : U → Int) (w : W) (hw : E.target.test w = true)
    (rest : IntPoly W) (hn : rest.NoTarget E.target.asTargeting = true) (op : CmpOp) (x : Int) :
    -rest.eval (E.sourceVal μ x) ∈ realizedIntCuts τ μ (atomIntTemplates E
      (.cmp op (.add (.var w) rest) (.const 0))) := by
  have hr : (IntPoly.sub (.const 0) rest).NoTarget E.target.asTargeting = true := hn
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (eraseIntPoly?_isSome_of_noTarget E hr)
  apply ((realizedIntCuts_finite τ μ _).2 _).2
  refine ⟨⟨0, q.rename Sum.inr⟩, ?_, Fin.elim0, fun s => s.elim0, ?_⟩
  · simp [atomIntTemplates, hw, hq]
  · simpa [IntPoly.eval] using eraseIntPoly?_eval E hq μ x

private theorem lia_atom_period_invariant {σ : Vocabulary} (τ : IntIndexedTrace σ)
    {W U : Type} (E : IntErasure W U) (a : IntArithAtom W)
    (hu : isUnitScaledIntAtom E.target.asTargeting a = true) {M : Nat}
    (hd : unitIntFormulaPeriod E.target.asTargeting (.atom a : IntFormula σ W) ∣ M)
    (μ : U → Int) (x y : Int)
    (hs : SameIntCutOrder (realizedIntCuts τ μ (atomIntTemplates E a)) x y)
    (hm : y % (M : Int) = x % (M : Int)) :
    a.eval (E.sourceVal μ x) ↔ a.eval (E.sourceVal μ y) := by
  cases a with
  | cmp op a b =>
      simp only [isUnitScaledIntAtom] at hu
      split at hu
      · rename_i hn
        obtain ⟨ha, hb⟩ := lia_and_parts hn
        simp only [IntArithAtom.eval, intPoly_sourceVal_noTarget E a ha μ x y,
          intPoly_sourceVal_noTarget E b hb μ x y]
      · split at hu
        · rename_i w rest hfree
          obtain ⟨hw, hn⟩ := lia_and_parts hu
          have hcut := hs _ (lia_cmp_template_mem τ E μ w hw rest hn op x)
          simp only [IntArithAtom.eval, IntPoly.eval, E.sourceVal_target μ x w hw,
            E.sourceVal_target μ y w hw, ← intPoly_sourceVal_noTarget E rest hn μ x y]
          exact lia_cmp_cut_congr op hcut
        · contradiction
  | congr e m hpos r =>
      simp only [isUnitScaledIntAtom] at hu
      split at hu
      · rename_i he
        simp only [IntArithAtom.eval, intPoly_sourceVal_noTarget E e he μ x y]
      · split at hu
        · rename_i w rest hfree
          obtain ⟨hw, hn⟩ := lia_and_parts hu
          have hd' : m ∣ M := by simpa only [unitIntFormulaPeriod, hu, ↓reduceIte] using hd
          have hh := lia_emod_eq_of_period hd' hm.symm
          simp only [IntArithAtom.eval, IntPoly.eval, E.sourceVal_target μ x w hw,
            E.sourceVal_target μ y w hw, ← intPoly_sourceVal_noTarget E rest hn μ x y,
            Int.add_emod x, Int.add_emod y, hh]
        · contradiction

private theorem realizedIntCuts_bind_subset {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (ν : V → Int) (a : Int) (ha : a ∈ τ.dataValues) (ts : List (IntTemplate (Option V)))
    (c : Int) (hc : c ∈ realizedIntCuts τ (intExtend ν a) ts) :
    c ∈ realizedIntCuts τ ν (ts.map IntTemplate.bind) := by
  obtain ⟨t, ht, as, has, he⟩ := ((realizedIntCuts_finite τ (intExtend ν a) ts).2 c).1 hc
  apply ((realizedIntCuts_finite τ ν _).2 c).2
  exact ⟨t.bind, List.mem_map.mpr ⟨t, ht, rfl⟩, Fin.cons a as, fun s => Fin.cases ha has s,
    (t.eval_bind_cons a as ν).trans he⟩

theorem period_multiple_invariant_IntFormula {σ : Vocabulary} (τ : IntIndexedTrace σ) :
    ∀ {W U : Type} (E : IntErasure W U) (χ : IntFormula σ W),
      χ.NoExZ = true →
      NoTargetIntDB E.target.asTargeting χ = true →
      isUnitScaledIntFormula E.target.asTargeting χ = true →
      ∀ {M : Nat}, 0 < M →
      unitIntFormulaPeriod E.target.asTargeting χ ∣ M →
      ∀ (μ : U → Int) (x y : Int),
        SameIntCutOrder (realizedIntCuts τ μ (collectIntTemplates E χ)) x y →
        y % (M : Int) = x % (M : Int) →
        ∀ (i : Fin τ.len),
          χ.sat τ i (E.sourceVal μ x) ↔ χ.sat τ i (E.sourceVal μ y) := by
  intro W U E χ
  induction χ generalizing U with
  | atom a =>
      intro _ _ hu M _ hd μ x y hs hm i
      exact lia_atom_period_invariant τ E a hu hd μ x y hs hm
  | rel r xs =>
      intro _ hb _ M _ _ μ x y _ _ i
      have hf := lia_noTargetIntRel_args E.target.asTargeting r xs (lia_and_parts hb).1
      simp only [IntFormula.sat, E.sourceVal_project μ x _ (hf _),
        E.sourceVal_project μ y _ (hf _)]
  | tp v =>
      intro _ hb _ M _ _ μ x y _ _ i
      have hv := lia_noTargetIntTp_arg (σ := σ) E.target.asTargeting v (lia_and_parts hb).2
      simp only [IntFormula.sat, E.sourceVal_project μ x v hv, E.sourceVal_project μ y v hv]
  | neg p ih | prev _ p ih | once _ p ih | next _ p ih | eventually _ p ih =>
      intro hn hb hu M hM hd μ x y hs hm i
      simp [IntFormula.sat, ih E hn hb hu hM hd μ x y hs hm]
  | conj p q ia ib | disj p q ia ib | since _ p q ia ib | «until» _ p q ia ib =>
      intro hn hb hu M hM hd μ x y hs hm i
      simp only [IntFormula.NoExZ, isUnitScaledIntFormula, Bool.and_eq_true] at hn hu
      simp only [NoTargetIntDB, IntFormula.NoTargetIntRel, IntFormula.NoTargetIntTp, Bool.and_eq_true] at hb
      simp only [unitIntFormulaPeriod, Nat.lcm_dvd_iff] at hd
      simp only [collectIntTemplates, realizedIntCuts, List.flatMap_append] at hs
      have hp := ia E hn.1 (lia_and_intro hb.1.1 hb.2.1) hu.1 hM hd.1 μ x y
        (fun c hc => hs c (List.mem_append_left _ hc)) hm
      have hq := ib E hn.2 (lia_and_intro hb.1.2 hb.2.2) hu.2 hM hd.2 μ x y
        (fun c hc => hs c (List.mem_append_right _ hc)) hm
      simp [IntFormula.sat, hp, hq]
  | exAdom p ih =>
      intro hn hb hu M hM hd μ x y hs hm i
      simp only [IntFormula.sat, ← IntErasure.lift_sourceVal]
      refine exists_congr fun a => and_congr_right fun ha =>
        ih E.lift hn hb hu hM hd (intExtend μ a) x y (fun c hc => hs c ?_) hm i
      exact realizedIntCuts_bind_subset τ μ a ha _ c hc
  | exZ p ih => simp [IntFormula.NoExZ]

/-! ## Direct Template Substitution & `elimOneExZ_philly` (`Prop. 1.32` corrected) -/

def substIntPoly {W U : Type} (E : IntErasure W U) (tExpr : IntPoly U) :
    IntPoly W → IntPoly U
  | .const c => .const c
  | .var w =>
      if hw : E.target.test w = true then tExpr
      else .var (E.project w (Bool.eq_false_of_not_eq_true hw))
  | .add a b => .add (substIntPoly E tExpr a) (substIntPoly E tExpr b)
  | .sub a b => .sub (substIntPoly E tExpr a) (substIntPoly E tExpr b)
  | .mul a b => .mul (substIntPoly E tExpr a) (substIntPoly E tExpr b)

theorem substIntPoly_eval {W U : Type} (E : IntErasure W U) (tExpr : IntPoly U)
    (p : IntPoly W) (μ : U → Int) :
    (substIntPoly E tExpr p).eval μ = p.eval (E.sourceVal μ (tExpr.eval μ)) := by
  induction p with
  | const _ => rfl
  | var w =>
      simp only [substIntPoly, IntPoly.eval]
      split
      · rename_i h
        exact (E.sourceVal_target μ _ w h).symm
      · rename_i h
        exact (E.sourceVal_project μ _ w (Bool.eq_false_of_not_eq_true h)).symm
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib => simp [substIntPoly, IntPoly.eval, ia, ib]

def substIntAtom {W U : Type} (E : IntErasure W U) (tExpr : IntPoly U) :
    IntArithAtom W → IntArithAtom U
  | .cmp op a b => .cmp op (substIntPoly E tExpr a) (substIntPoly E tExpr b)
  | .congr e m hm r => .congr (substIntPoly E tExpr e) m hm r

def substIntFormula {σ : Vocabulary} :
    {W U : Type} → IntErasure W U → IntPoly U → IntFormula σ W → Option (IntFormula σ U)
  | _, _, E, tExpr, .atom a => some (.atom (substIntAtom E tExpr a))
  | _, _, E, _, .rel r xs =>
      if hxs : ∀ k, E.target.test (xs k) = false then
        some (.rel r (fun k => E.project (xs k) (hxs k)))
      else none
  | _, _, E, _, .tp v =>
      if hv : E.target.test v = false then
        some (.tp (E.project v hv))
      else none
  | _, _, E, tExpr, .neg p => (substIntFormula E tExpr p).map .neg
  | _, _, E, tExpr, .conj p q => do
      pure (.conj (← substIntFormula E tExpr p) (← substIntFormula E tExpr q))
  | _, _, E, tExpr, .disj p q => do
      pure (.disj (← substIntFormula E tExpr p) (← substIntFormula E tExpr q))
  | _, _, E, tExpr, .prev I p => (substIntFormula E tExpr p).map (.prev I)
  | _, _, E, tExpr, .once I p => (substIntFormula E tExpr p).map (.once I)
  | _, _, E, tExpr, .since I p q => do
      pure (.since I (← substIntFormula E tExpr p) (← substIntFormula E tExpr q))
  | _, _, E, tExpr, .next I p => (substIntFormula E tExpr p).map (.next I)
  | _, _, E, tExpr, .eventually I p => (substIntFormula E tExpr p).map (.eventually I)
  | _, _, E, tExpr, .until I p q => do
      pure (.until I (← substIntFormula E tExpr p) (← substIntFormula E tExpr q))
  | _, _, E, tExpr, .exAdom p =>
      (substIntFormula E.lift (tExpr.rename some) p).map .exAdom
  | _, _, _, _, .exZ _ => none

theorem substIntFormula_exists {σ : Vocabulary} :
    ∀ {W U : Type} (E : IntErasure W U) (tExpr : IntPoly U) (φ : IntFormula σ W),
      φ.NoExZ = true →
      NoTargetIntDB E.target.asTargeting φ = true →
      ∃ χ, substIntFormula E tExpr φ = some χ := by
  intro W U E tExpr φ
  induction φ generalizing U with
  | atom a => exact fun _ _ => ⟨_, rfl⟩
  | rel r xs =>
      intro _ hdb
      have h := lia_noTargetIntRel_args E.target.asTargeting r xs (lia_and_parts hdb).1
      exact ⟨_, dite_eq_left h⟩
  | tp v =>
      intro _ hdb
      have h := lia_noTargetIntTp_arg (σ := σ) E.target.asTargeting v (lia_and_parts hdb).2
      exact ⟨_, dite_eq_left h⟩
  | neg p ih | prev _ p ih | once _ p ih | next _ p ih | eventually _ p ih =>
      intro hno hdb
      obtain ⟨χ, hχ⟩ := ih E tExpr hno hdb
      rw [substIntFormula, hχ]
      exact ⟨_, rfl⟩
  | conj p q ia ib | disj p q ia ib | since _ p q ia ib | «until» _ p q ia ib =>
      intro hno hdb
      simp only [IntFormula.NoExZ, Bool.and_eq_true] at hno
      simp only [NoTargetIntDB, IntFormula.NoTargetIntRel, IntFormula.NoTargetIntTp, Bool.and_eq_true] at hdb
      obtain ⟨χ, hχ⟩ := ia E tExpr hno.1 (lia_and_intro hdb.1.1 hdb.2.1)
      obtain ⟨ξ, hξ⟩ := ib E tExpr hno.2 (lia_and_intro hdb.1.2 hdb.2.2)
      rw [substIntFormula, hχ, hξ]
      exact ⟨_, rfl⟩
  | exAdom p ih =>
      intro hno hdb
      obtain ⟨χ, hχ⟩ := ih E.lift (tExpr.rename some) hno hdb
      rw [substIntFormula, hχ]
      exact ⟨_, rfl⟩
  | exZ p ih => simp [IntFormula.NoExZ]

theorem substIntFormula_noExZ {σ : Vocabulary} :
    ∀ {W U : Type} (E : IntErasure W U) (tExpr : IntPoly U) (φ : IntFormula σ W)
      {χ : IntFormula σ U}, substIntFormula E tExpr φ = some χ → χ.NoExZ = true := by
  intro W U E tExpr φ
  induction φ generalizing U <;> intro χ h
  all_goals
    simp only [substIntFormula, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq] at h
  case rel _ _ =>
    split at h
    · cases h; rfl
    · contradiction
  case tp _ =>
    split at h
    · cases h; rfl
    · contradiction
  case atom a => subst χ; rfl
  case neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih | exAdom _ ih =>
    obtain ⟨q, hq, rfl⟩ := h
    exact ih _ _ (χ := q) hq
  case conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
    obtain ⟨q, hq, r, hr, rfl⟩ := h
    exact lia_and_intro (ia _ _ hq) (ib _ _ hr)


theorem substIntFormula_sat {σ : Vocabulary} (τ : IntIndexedTrace σ) :
    ∀ {W U : Type} (E : IntErasure W U) (tExpr : IntPoly U) (φ : IntFormula σ W)
      {χ : IntFormula σ U},
      substIntFormula E tExpr φ = some χ →
      ∀ (i : Fin τ.len) (μ : U → Int),
        χ.sat τ i μ ↔ φ.sat τ i (E.sourceVal μ (tExpr.eval μ)) := by
  intro W U E tExpr φ
  induction φ generalizing U <;> intro χ h i μ
  all_goals
    simp only [substIntFormula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq, reduceCtorEq] at h
  case atom a =>
    subst χ
    cases a <;> simp only [IntFormula.sat, substIntAtom, IntArithAtom.eval, substIntPoly_eval]
  case rel r xs =>
    split at h
    · rename_i hs
      cases h
      simp only [IntFormula.sat, funext (fun k => E.sourceVal_project μ _ (xs k) (hs k))]
    · contradiction
  case tp v =>
    split at h
    · rename_i hv
      cases h
      simp only [IntFormula.sat, E.sourceVal_project μ _ v hv]
    · contradiction
  case exAdom p ih =>
    obtain ⟨q, hq, rfl⟩ := h
    simp only [IntFormula.sat]
    refine exists_congr fun a => and_congr_right fun _ => (ih E.lift _ hq i (intExtend μ a)).trans ?_
    have he : (tExpr.rename some).eval (intExtend μ a) = tExpr.eval μ := IntPoly.eval_rename _ _ _
    rw [he, IntErasure.lift_sourceVal]
  all_goals
    first
    | (obtain ⟨q, hq, rfl⟩ := h; rename_i ih
       simp [IntFormula.sat, ih E tExpr hq])
    | (obtain ⟨q, hq, r, hr, rfl⟩ := h; rename_i ia ib
       simp [IntFormula.sat, ia E tExpr hq, ib E tExpr hr])

def elimOneExZ_phillyWith (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (ψ : IntFormula σ (Option V)) : IntFormula σ V :=
  let ψSep := separateIntDBWith sepTp (intDistinguished V) ψ
  let L := intTargetCoeffLcm (intDistinguished V) ψSep
  let hL := intTargetCoeffLcm_pos (intDistinguished V) ψSep
  let divCond : IntFormula σ (Option V) :=
    .atom (.congr (.add (.var none) (.const 0)) L hL 0)
  let ψScaled := scaleIntFormula L (IntTarget.root V) ψSep
  let ψFull : IntFormula σ (Option V) := .conj divCond ψScaled
  let M := scaledIntPeriod L (intDistinguished V) ψSep
  let baseCands := (List.range M).map fun r : Nat =>
    (substIntFormula (zeroIntErasure V) (.const (r : Int)) ψFull).getD intFalsum
  let templates := collectIntTemplates (zeroIntErasure V) ψScaled
  let offsetCands := templates.map fun t =>
    bindIntActiveSlots t.slots (disjoinInt ((List.range (2 * M + 1)).map fun k : Nat =>
      (substIntFormula (initialIntSlotErasure (Fin t.slots) V)
        (.add t.expr (.const ((k : Int) - (M : Int)))) ψFull).getD intFalsum))
  disjoinInt (baseCands ++ offsetCands)

abbrev elimOneExZ_philly {σ : Vocabulary} {V : Type} (ψ : IntFormula σ (Option V)) :
    IntFormula σ V :=
  elimOneExZ_phillyWith false ψ

private theorem lia_subst_getD_noExZ {σ : Vocabulary} {W U : Type}
    (E : IntErasure W U) (t : IntPoly U) (p : IntFormula σ W) :
    ((substIntFormula E t p).getD intFalsum).NoExZ = true := by
  cases h : substIntFormula E t p with
  | none => exact noExZ_intFalsum
  | some q => exact substIntFormula_noExZ E t p h

theorem elimOneExZ_philly_noExZ (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (ψ : IntFormula σ (Option V)) : (elimOneExZ_phillyWith sepTp ψ).NoExZ = true := by
  unfold elimOneExZ_phillyWith
  apply noExZ_disjoinInt
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact lia_subst_getD_noExZ _ _ _
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    apply bindIntActiveSlots_noExZ
    apply noExZ_disjoinInt
    intro q hq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    exact lia_subst_getD_noExZ _ _ _

private theorem separateIntRel_targetLinear {σ : Vocabulary} {W : Type}
    (D B : IntTargeting W) (r : σ.Rel) (xs : Fin (σ.arity r) → W) :
    (separateIntRel D r xs).TargetLinear B = true := by
  unfold separateIntRel
  generalize σ.arity r = k
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
      simp only [separateIntRelGo]
      split
      · split
        · exact lia_and_intro rfl (ih _ _ _)
        · exact ih _ _ _
      · exact ih _ _ _

private theorem separateIntDBWith_targetLinear {σ : Vocabulary} (sepTp : Bool)
    {W : Type} (D B : IntTargeting W) (p : IntFormula σ W) (h : p.TargetLinear B = true) :
    (separateIntDBWith sepTp D p).TargetLinear B = true := by
  induction p with
  | atom _ => exact h
  | rel r xs => exact separateIntRel_targetLinear D B r xs
  | tp v =>
      cases sepTp
      · rfl
      · by_cases hv : D.test v = true <;>
          simp [separateIntDBWith, separateIntTp, hv, IntFormula.TargetLinear, IntArithAtom.LinearIn,
            IntPoly.LinearIn]
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih D B h
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact lia_and_intro (ia D B (lia_and_parts h).1) (ib D B (lia_and_parts h).2)
  | exAdom _ ih | exZ _ ih => exact ih D.lift B.lift h

private theorem scaleIntFormula_noExZ {σ : Vocabulary} (L : Nat)
    {W : Type} (T : IntTarget W) (p : IntFormula σ W) :
    (scaleIntFormula L T p).NoExZ = p.NoExZ := by
  induction p with
  | atom _ | rel _ _ | tp _ | exZ _ => rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih T
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      simp [scaleIntFormula, IntFormula.NoExZ, ia T, ib T]
  | exAdom _ ih => exact ih T.lift

private theorem scaleIntFormula_noTargetRel {σ : Vocabulary} (L : Nat)
    {W : Type} (T : IntTarget W) (D : IntTargeting W) (p : IntFormula σ W) :
    (scaleIntFormula L T p).NoTargetIntRel D = p.NoTargetIntRel D := by
  induction p with
  | atom _ | rel _ _ | tp _ => rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih T D
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      simp [scaleIntFormula, IntFormula.NoTargetIntRel, ia T D, ib T D]
  | exAdom _ ih | exZ _ ih => exact ih T.lift D.lift

private theorem scaleIntFormula_noTargetTp {σ : Vocabulary} (L : Nat)
    {W : Type} (T : IntTarget W) (D : IntTargeting W) (p : IntFormula σ W) :
    (scaleIntFormula L T p).NoTargetIntTp D = p.NoTargetIntTp D := by
  induction p with
  | atom _ | rel _ _ | tp _ => rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih T D
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      simp [scaleIntFormula, IntFormula.NoTargetIntTp, ia T D, ib T D]
  | exAdom _ ih | exZ _ ih => exact ih T.lift D.lift

private theorem lia_subst_getD_sat {σ : Vocabulary} {W U : Type} (E : IntErasure W U)
    (t : IntPoly U) (p : IntFormula σ W) (hn : p.NoExZ = true)
    (hb : NoTargetIntDB E.target.asTargeting p = true)
    (τ : IntIndexedTrace σ) (i : Fin τ.len) (μ : U → Int) :
    ((substIntFormula E t p).getD intFalsum).sat τ i μ ↔
      p.sat τ i (E.sourceVal μ (t.eval μ)) := by
  obtain ⟨q, hq⟩ := substIntFormula_exists E t p hn hb
  rw [hq]
  exact substIntFormula_sat τ E t p hq i μ

private theorem lia_blocks_mem_offset (M : Nat) (c : Int) (cs : List Int) {y : Int}
    (hy : y ∈ liaBlocks M c cs) :
    ∃ b ∈ c :: cs, ∃ k : Nat, k < 2 * M + 1 ∧ b + ((k : Int) - (M : Int)) = y := by
  induction cs generalizing c with
  | nil =>
      obtain ⟨j, hj, he⟩ := List.mem_map.mp hy
      have hj' := List.mem_range.mp hj
      exact ⟨c, by simp, M + j, by omega, by omega⟩
  | cons d ds ih =>
      simp only [liaBlocks, List.mem_append, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨j, hj, he⟩ | ht
      · have hj' := lt_of_lt_of_le hj (min_le_left _ _)
        exact ⟨c, by simp, M + j, by omega, by omega⟩
      · obtain ⟨b, hb, k, hk, he⟩ := ih d ht
        exact ⟨b, List.mem_cons_of_mem _ hb, k, hk, he⟩

private theorem lia_samples_mem_cases (cuts : List Int) (M : Nat) {y : Int}
    (hy : y ∈ buildLiaSamples cuts M) :
    (∃ k : Nat, k < M ∧ (k : Int) = y) ∨
      ∃ b ∈ cuts, ∃ k : Nat, k < 2 * M + 1 ∧ b + ((k : Int) - (M : Int)) = y := by
  unfold buildLiaSamples at hy
  cases hs : sortDedup cuts with
  | nil =>
      rw [hs] at hy
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hy
      exact Or.inl ⟨k, List.mem_range.mp hk, he⟩
  | cons b bs =>
      rw [hs] at hy
      rcases List.mem_append.mp hy with hl | hr
      · obtain ⟨k, hk, he⟩ := List.mem_map.mp hl
        have hk' := List.mem_range.mp hk
        exact Or.inr ⟨b, mem_sortDedup.mp (by simp [hs]), k, by omega, by omega⟩
      · obtain ⟨c, hc, k, hk, he⟩ := lia_blocks_mem_offset M b bs hr
        exact Or.inr ⟨c, mem_sortDedup.mp (hs.symm ▸ hc), k, hk, he⟩

theorem elimOneExZ_philly_sound (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (τ : IntIndexedTrace σ) (ht : sepTp = true → IntTimesInDataDomain τ)
    (i : Fin τ.len) (ν : V → Int) (ψ : IntFormula σ (Option V))
    (hno : ψ.NoExZ = true)
    (htp : sepTp = false → ψ.NoTargetIntTp (intDistinguished V) = true)
    (hlin : ψ.TargetLinear (intDistinguished V) = true) :
    (elimOneExZ_phillyWith sepTp ψ).sat τ i ν ↔ ∃ z : Int, ψ.sat τ i (intExtend ν z) := by
  let D := intDistinguished V
  let T := IntTarget.root V
  let ψSep := separateIntDBWith sepTp D ψ
  let L := intTargetCoeffLcm D ψSep
  have hL : 0 < L := intTargetCoeffLcm_pos D ψSep
  let ψScaled := scaleIntFormula L T ψSep
  let divCond : IntFormula σ (Option V) := .atom (.congr (.add (.var none) (.const 0)) L hL 0)
  let ψFull := IntFormula.conj divCond ψScaled
  let M := scaledIntPeriod L D ψSep
  let templates := collectIntTemplates (zeroIntErasure V) ψScaled
  let cuts := realizedIntCuts τ ν templates
  have hn : ψSep.NoExZ = true := separateIntDBWith_noExZ sepTp D ψ hno
  have hb : NoTargetIntDB D ψSep = true := by
    cases hs : sepTp
    · exact lia_and_intro (separateIntDBWith_noTargetIntRel sepTp D ψ)
        (separateIntDBWith_preserves_noTargetIntTp sepTp D D ψ (htp hs))
    · simpa only [ψSep, hs] using separateIntDBWith_noTargetIntDB_of_true D ψ
  have hl : ψSep.TargetLinear D = true := separateIntDBWith_targetLinear sepTp D D ψ hlin
  have hsn : ψScaled.NoExZ = true := (scaleIntFormula_noExZ L T ψSep).trans hn
  have hsb : NoTargetIntDB D ψScaled = true := by
    simpa only [ψScaled, NoTargetIntDB, scaleIntFormula_noTargetRel, scaleIntFormula_noTargetTp] using hb
  have hfn : ψFull.NoExZ = true := lia_and_intro rfl hsn
  have hfb : NoTargetIntDB D ψFull = true := by
    simpa only [ψFull, divCond, NoTargetIntDB, IntFormula.NoTargetIntRel, IntFormula.NoTargetIntTp,
      Bool.true_and] using hsb
  have hM : 0 < M := scaledIntPeriod_pos L D ψSep
  have hLM : L ∣ M := dvd_scaledIntPeriod_self L hL D ψSep
  have hu := scaleIntFormula_isUnitScaled L hL T ψSep hl (dvd_rfl : L ∣ L)
  have hd := unitIntFormulaPeriod_scaleIntFormula_dvd L hL T ψSep hl (dvd_rfl : L ∣ L)
  have hscale (z : Int) :
      ψScaled.sat τ i (intExtend ν ((L : Int) * z)) ↔ ψ.sat τ i (intExtend ν z) := by
    have hh := eval_scaleIntFormula_iff L hL τ T ψSep hn hb hl (dvd_rfl : L ∣ L) i (intExtend ν 0) z
    simpa only [T, IntTarget.root_evalUpdate] using
      hh.trans (separateIntDBWith_sound sepTp τ ht D ψ i (T.evalUpdate (intExtend ν 0) z))
  have hfull (w : Int) :
      ψFull.sat τ i (intExtend ν w) ↔ w % (L : Int) = 0 ∧ ψScaled.sat τ i (intExtend ν w) := by
    simp [ψFull, divCond, IntFormula.sat, IntArithAtom.eval, IntPoly.eval, intExtend]
  have hbase (k : Nat) :
      ((substIntFormula (zeroIntErasure V) (.const (k : Int)) ψFull).getD intFalsum).sat τ i ν ↔
        ψFull.sat τ i (intExtend ν (k : Int)) :=
    lia_subst_getD_sat (zeroIntErasure V) _ ψFull hfn hfb τ i ν
  have hoff (t : IntTemplate V) (k : Nat) (a : Fin t.slots → Int) :
      ((substIntFormula (initialIntSlotErasure (Fin t.slots) V)
          (.add t.expr (.const ((k : Int) - (M : Int)))) ψFull).getD intFalsum).sat τ i (Sum.elim a ν) ↔
        ψFull.sat τ i (intExtend ν (t.expr.eval (Sum.elim a ν) + ((k : Int) - (M : Int)))) :=
    lia_subst_getD_sat (initialIntSlotErasure (Fin t.slots) V) _ ψFull hfn hfb τ i (Sum.elim a ν)
  unfold elimOneExZ_phillyWith
  dsimp only
  rw [sat_disjoinInt]
  constructor
  · rintro ⟨p, hp, sp⟩
    have hex : ∃ w, ψFull.sat τ i (intExtend ν w) := by
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
        exact ⟨_, (hbase k).mp sp⟩
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
        obtain ⟨a, _, ha⟩ := (sat_bindIntActiveSlots τ i t.slots ν _).mp sp
        obtain ⟨q, hq, sq⟩ := (sat_disjoinInt τ i (Sum.elim a ν) _).mp ha
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
        exact ⟨_, (hoff t k a).mp sq⟩
    obtain ⟨w, hw⟩ := hex
    obtain ⟨hw₀, hws⟩ := (hfull w).mp hw
    obtain ⟨z, rfl⟩ := Int.dvd_iff_emod_eq_zero.mpr hw₀
    exact ⟨z, (hscale z).mp hws⟩
  · rintro ⟨z, hz⟩
    let x := (L : Int) * z
    have hx : ψScaled.sat τ i (intExtend ν x) := (hscale z).mpr hz
    obtain ⟨y, hy, hmod, hcut⟩ := exists_buildLiaSamples_witness cuts hM x
    have hySat : ψScaled.sat τ i (intExtend ν y) :=
      (period_multiple_invariant_IntFormula τ (zeroIntErasure V) ψScaled hsn hsb hu hM hd ν x y
        hcut hmod i).mp hx
    have hyDiv : y % (L : Int) = 0 := by
      rw [lia_emod_eq_of_period hLM hmod]
      exact Int.dvd_iff_emod_eq_zero.mp ⟨z, rfl⟩
    have hyFull := (hfull y).mpr ⟨hyDiv, hySat⟩
    rcases lia_samples_mem_cases cuts M hy with ⟨k, hk, rfl⟩ | ⟨b, hb', k, hk, rfl⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩),
        (hbase k).mpr hyFull⟩
    · obtain ⟨t, ht', a, ha, rfl⟩ := ((realizedIntCuts_finite τ ν templates).2 b).mp hb'
      refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht', rfl⟩),
        (sat_bindIntActiveSlots τ i t.slots ν _).mpr ⟨a, ha, ?_⟩⟩
      exact (sat_disjoinInt τ i (Sum.elim a ν) _).mpr
        ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, (hoff t k a).mpr hyFull⟩

/-! ## Bottom-Up Collapse & Compiler Integration (`rqcCollapseLiaPhilly`, `compileLiaPhillyRqc`) -/

def rqcCollapseLiaPhillyWith (sepTp : Bool) {σ : Vocabulary} :
    {V : Type} → IntFormula σ V → IntFormula σ V
  | _, .atom a => .atom a
  | _, .rel r xs => .rel r xs
  | _, .tp v => .tp v
  | _, .neg p => .neg (rqcCollapseLiaPhillyWith sepTp p)
  | _, .conj p q => .conj (rqcCollapseLiaPhillyWith sepTp p) (rqcCollapseLiaPhillyWith sepTp q)
  | _, .disj p q => .disj (rqcCollapseLiaPhillyWith sepTp p) (rqcCollapseLiaPhillyWith sepTp q)
  | _, .prev I p => .prev I (rqcCollapseLiaPhillyWith sepTp p)
  | _, .once I p => .once I (rqcCollapseLiaPhillyWith sepTp p)
  | _, .since I p q => .since I (rqcCollapseLiaPhillyWith sepTp p) (rqcCollapseLiaPhillyWith sepTp q)
  | _, .next I p => .next I (rqcCollapseLiaPhillyWith sepTp p)
  | _, .eventually I p => .eventually I (rqcCollapseLiaPhillyWith sepTp p)
  | _, .until I p q => .until I (rqcCollapseLiaPhillyWith sepTp p) (rqcCollapseLiaPhillyWith sepTp q)
  | _, .exAdom p => .exAdom (rqcCollapseLiaPhillyWith sepTp p)
  | _, .exZ p => elimOneExZ_phillyWith sepTp (rqcCollapseLiaPhillyWith sepTp p)

abbrev rqcCollapseLiaPhilly {σ : Vocabulary} {V : Type} (p : IntFormula σ V) : IntFormula σ V :=
  rqcCollapseLiaPhillyWith false p

theorem rqcCollapseLiaPhillyWith_noExZ (sepTp : Bool) {σ : Vocabulary} :
    ∀ {V : Type} (p : IntFormula σ V), (rqcCollapseLiaPhillyWith sepTp p).NoExZ = true := by
  intro V p
  induction p with
  | atom _ | rel _ _ | tp _ => rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih | exAdom _ ih => exact ih
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact lia_and_intro ia ib
  | exZ p _ => exact elimOneExZ_philly_noExZ sepTp _

theorem rqcCollapseLiaPhilly_noExZ {σ : Vocabulary} {V : Type} (p : IntFormula σ V) :
    (rqcCollapseLiaPhilly p).NoExZ = true :=
  rqcCollapseLiaPhillyWith_noExZ false p

private def intMaskBind {V : Type} (b : Bool) (D : V → Bool) : Option V → Bool
  | none => b
  | some v => D v

private theorem intPoly_linear_mono {V : Type} {A B : V → Bool} (p : IntPoly V)
    (hAB : ∀ v, B v = true → A v = true) (h : p.LinearIn A = true) : p.LinearIn B = true := by
  induction p with
  | const _ | var _ => rfl
  | add _ _ ia ib | sub _ _ ia ib =>
      exact lia_and_intro (ia (lia_and_parts h).1) (ib (lia_and_parts h).2)
  | mul a b ia ib =>
      simp only [IntPoly.LinearIn, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      rcases h with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨hb, ha⟩
      · exact Or.inl (Or.inl ⟨intPoly_noVarIn_mono hAB a ha, intPoly_noVarIn_mono hAB b hb⟩)
      · exact Or.inl (Or.inr ⟨ha, ib hb⟩)
      · exact Or.inr ⟨hb, ia ha⟩

private theorem intFormula_targetLinear_mono {σ : Vocabulary} {V : Type}
    (p : IntFormula σ V) (A B : IntTargeting V)
    (hAB : ∀ v, B.test v = true → A.test v = true)
    (h : p.TargetLinear A = true) : p.TargetLinear B = true := by
  induction p with
  | atom a =>
      cases a with
      | cmp op a b =>
          exact lia_and_intro (intPoly_linear_mono a hAB (lia_and_parts h).1)
            (intPoly_linear_mono b hAB (lia_and_parts h).2)
      | congr e _ _ _ => exact intPoly_linear_mono e hAB h
  | rel _ _ | tp _ => rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih A B hAB h
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact lia_and_intro (ia A B hAB (lia_and_parts h).1) (ib A B hAB (lia_and_parts h).2)
  | exAdom _ ih | exZ _ ih =>
      refine ih A.lift B.lift (fun v hv => ?_) h
      cases v with
      | none => cases hv
      | some v => exact hAB v hv

private theorem lia_split_rest_linear {V : Type} (D : IntTargeting V) (B : V → Bool)
    (p : IntPoly V) (h : p.LinearIn B = true) {c : Int} {r : IntPoly V}
    (hs : splitTargetIntPoly? D p = some (c, r)) : r.LinearIn B = true := by
  induction p generalizing c r with
  | const _ =>
      cases hs
      rfl
  | var v =>
      by_cases hv : D.test v = true <;>
        simp [splitTargetIntPoly?, hv] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;> rfl
  | add a b ia ib | sub a b ia ib =>
      cases ha : splitTargetIntPoly? D a with
      | none => simp [splitTargetIntPoly?, ha] at hs
      | some aa =>
        cases hb : splitTargetIntPoly? D b with
        | none => simp [splitTargetIntPoly?, ha, hb] at hs
        | some bb =>
          obtain ⟨ca, ra⟩ := aa
          obtain ⟨cb, rb⟩ := bb
          simp [splitTargetIntPoly?, ha, hb] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact lia_and_intro (ia (lia_and_parts h).1 ha) (ib (lia_and_parts h).2 hb)
  | mul a b ia ib =>
      by_cases hn : a.NoTarget D && b.NoTarget D
      · rw [splitInt_of_noTarget D (.mul a b) hn] at hs
        cases hs
        exact h
      · obtain ⟨hla, hlb⟩ := intPoly_linear_mul_parts h
        cases ha : splitTargetIntPoly? D a with
        | none => simp [splitTargetIntPoly?, ha] at hs
        | some aa =>
          cases hb : splitTargetIntPoly? D b with
          | none => simp [splitTargetIntPoly?, ha, hb] at hs
          | some bb =>
            obtain ⟨ca, ra⟩ := aa
            obtain ⟨cb, rb⟩ := bb
            simp only [splitTargetIntPoly?, ha, hb, hn] at hs
            cases hk : intPolyConstant a with
            | some k =>
                simp [hk] at hs
                obtain ⟨rfl, rfl⟩ := hs
                simp [IntPoly.LinearIn, intPolyConstant, ib hlb hb]
            | none =>
                cases hk' : intPolyConstant b with
                | none => simp [hk, hk'] at hs
                | some k =>
                    simp [hk, hk'] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    simp [IntPoly.LinearIn, intPolyConstant, ia hla ha]

private theorem lia_smul_linear {W : Type} (B : W → Bool) (k : Int) (p : IntPoly W)
    (h : p.LinearIn B = true) : (IntPoly.mul (.const k) p).LinearIn B = true := by
  simp [IntPoly.LinearIn, intPolyConstant, h]

private theorem scaleIntAtom_linear {W : Type} (L : Nat) (T : IntTarget W)
    (B : W → Bool) (a : IntArithAtom W) (h : a.LinearIn B = true) :
    (scaleIntAtom L T a).LinearIn B = true := by
  cases a with
  | cmp op a b =>
      cases ha : splitTargetIntPoly? T.asTargeting a with
      | none => simpa only [scaleIntAtom, ha] using h
      | some aa =>
        cases hb : splitTargetIntPoly? T.asTargeting b with
        | none => cases aa; simpa only [scaleIntAtom, ha, hb] using h
        | some bb =>
          obtain ⟨ca, ra⟩ := aa
          obtain ⟨cb, rb⟩ := bb
          have hr : (ra.sub rb).LinearIn B = true := lia_and_intro
            (lia_split_rest_linear _ B a (lia_and_parts h).1 ha)
            (lia_split_rest_linear _ B b (lia_and_parts h).2 hb)
          simp only [scaleIntAtom, ha, hb]
          split
          · exact lia_and_intro hr rfl
          · split <;> exact lia_and_intro (lia_and_intro rfl (lia_smul_linear B _ _ hr)) rfl
  | congr e m hm r =>
      cases he : splitTargetIntPoly? T.asTargeting e with
      | none => simpa only [scaleIntAtom, he] using h
      | some ee =>
        obtain ⟨c, rest⟩ := ee
        have hr := lia_split_rest_linear _ B e h he
        simp only [scaleIntAtom, he]
        split
        · exact hr
        · split
          · split <;> simp [IntArithAtom.LinearIn, IntPoly.LinearIn, intPolyConstant, hr]
          · exact h

private theorem scaleIntFormula_targetLinear {σ : Vocabulary} {W : Type} (L : Nat)
    (T : IntTarget W) (B : IntTargeting W) (p : IntFormula σ W) (h : p.TargetLinear B = true) :
    (scaleIntFormula L T p).TargetLinear B = true := by
  induction p with
  | atom a => exact scaleIntAtom_linear L T B.test a h
  | rel _ _ | tp _ => rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih T B h
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact lia_and_intro (ia T B (lia_and_parts h).1) (ib T B (lia_and_parts h).2)
  | exAdom _ ih | exZ _ ih => exact ih T.lift B.lift h

private def lia_replaceVars {V W : Type} (f : V → IntPoly W) : IntPoly V → IntPoly W
  | .const c => .const c
  | .var v => f v
  | .add a b => .add (lia_replaceVars f a) (lia_replaceVars f b)
  | .sub a b => .sub (lia_replaceVars f a) (lia_replaceVars f b)
  | .mul a b => .mul (lia_replaceVars f a) (lia_replaceVars f b)

private theorem lia_replaceVars_constant {V W : Type} (f : V → IntPoly W) (p : IntPoly V) {k : Int}
    (h : intPolyConstant p = some k) : intPolyConstant (lia_replaceVars f p) = some k := by
  induction p generalizing k with
  | const _ => exact h
  | var _ => cases h
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
      simp only [intPolyConstant, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨k, hk, l, hl, rfl⟩ := h
      simp [lia_replaceVars, intPolyConstant, ia hk, ib hl]

private theorem lia_replaceVars_noVar {V W : Type} (f : V → IntPoly W) (A : V → Bool) (B : W → Bool)
    (hf : ∀ v, A v = false → (f v).NoVarIn B = true)
    (p : IntPoly V) (h : p.NoVarIn A = true) : (lia_replaceVars f p).NoVarIn B = true := by
  induction p with
  | const _ => rfl
  | var v => exact hf v (by simpa [IntPoly.NoVarIn] using h)
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib =>
      exact lia_and_intro (ia (lia_and_parts h).1) (ib (lia_and_parts h).2)

private theorem lia_replaceVars_linear {V W : Type} (f : V → IntPoly W) (A : V → Bool) (B : W → Bool)
    (hn : ∀ v, A v = false → (f v).NoVarIn B = true) (hl : ∀ v, (f v).LinearIn B = true)
    (p : IntPoly V) (h : p.LinearIn A = true) : (lia_replaceVars f p).LinearIn B = true := by
  induction p with
  | const _ => rfl
  | var v => exact hl v
  | add _ _ ia ib | sub _ _ ia ib =>
      exact lia_and_intro (ia (lia_and_parts h).1) (ib (lia_and_parts h).2)
  | mul a b ia ib =>
      simp only [lia_replaceVars, IntPoly.LinearIn, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      rcases h with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨hb, ha⟩
      · exact Or.inl (Or.inl ⟨lia_replaceVars_noVar f A B hn a ha, lia_replaceVars_noVar f A B hn b hb⟩)
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ha
        exact Or.inl (Or.inr ⟨Option.isSome_iff_exists.mpr ⟨k, lia_replaceVars_constant f a hk⟩, ib hb⟩)
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hb
        exact Or.inr ⟨Option.isSome_iff_exists.mpr ⟨k, lia_replaceVars_constant f b hk⟩, ia ha⟩

private theorem lia_rename_linear {V W : Type} (f : V → W) (A : V → Bool) (B : W → Bool)
    (hf : ∀ v, A v = false → B (f v) = false) (p : IntPoly V) (h : p.LinearIn A = true) :
    (p.rename f).LinearIn B = true := by
  have he : p.rename f = lia_replaceVars (fun v => .var (f v)) p := by
    clear h
    induction p <;> simp [IntPoly.rename, lia_replaceVars, *]
  rw [he]
  exact lia_replaceVars_linear _ A B (fun v hv => by simp [IntPoly.NoVarIn, hf v hv]) (fun _ => rfl) p h

private theorem lia_substPoly_linear {W U : Type} (E : IntErasure W U) (t : IntPoly U)
    (A : W → Bool) (B : U → Bool)
    (ht : ∀ w, E.target.test w = true → A w = true)
    (hp : ∀ w hw, A w = false → B (E.project w hw) = false)
    (p : IntPoly W) (hp' : p.LinearIn A = true) (hl : t.LinearIn B = true) :
    (substIntPoly E t p).LinearIn B = true := by
  let f : W → IntPoly U := fun w =>
    if hw : E.target.test w = true then t else .var (E.project w (Bool.eq_false_of_not_eq_true hw))
  have he : substIntPoly E t p = lia_replaceVars f p := by
    clear hp'
    induction p <;> simp [substIntPoly, lia_replaceVars, f, *]
  rw [he]
  apply lia_replaceVars_linear f A B _ _ p hp'
  · intro w hw
    unfold f
    split
    · rename_i h
      exact False.elim (Bool.noConfusion (hw.symm.trans (ht w h)))
    · rename_i h
      simp [IntPoly.NoVarIn, hp w (Bool.eq_false_of_not_eq_true h) hw]
  · intro w
    unfold f
    split
    · exact hl
    · rfl

private theorem lia_erase_eq_subst {W U : Type} (E : IntErasure W U) (t : IntPoly U)
    (p : IntPoly W) {q : IntPoly U} (h : eraseIntPoly? E p = some q) :
    substIntPoly E t p = q := by
  induction p generalizing q with
  | const _ => cases h; rfl
  | var w =>
      simp only [eraseIntPoly?, substIntPoly] at h ⊢
      split at h
      · contradiction
      · rename_i hw
        cases h
        simp [hw]
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib =>
      simp only [eraseIntPoly?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [substIntPoly, ia ha, ib hb]

private theorem lia_lift_mask_target {W U : Type} (E : IntErasure W U) (A : W → Bool)
    (h : ∀ w, E.target.test w = true → A w = true) :
    ∀ w, E.lift.target.test w = true → intMaskBind false A w = true := by
  rintro (_ | w) hw
  · cases hw
  · exact h w hw

private theorem lia_lift_mask_project {W U : Type} (E : IntErasure W U) (A : W → Bool) (B : U → Bool)
    (h : ∀ w hw, A w = false → B (E.project w hw) = false) :
    ∀ w hw, intMaskBind false A w = false → intMaskBind false B (E.lift.project w hw) = false := by
  rintro (_ | w) hw ha
  · rfl
  · exact h w hw ha

private theorem lia_substFormula_linear {σ : Vocabulary} {W U : Type} (E : IntErasure W U)
    (t : IntPoly U) (A : IntTargeting W) (B : IntTargeting U)
    (ht : ∀ w, E.target.test w = true → A.test w = true)
    (hp : ∀ w hw, A.test w = false → B.test (E.project w hw) = false)
    (p : IntFormula σ W) (hl : p.TargetLinear A = true) (hlt : t.LinearIn B.test = true)
    {q : IntFormula σ U} (h : substIntFormula E t p = some q) : q.TargetLinear B = true := by
  induction p generalizing U <;>
    simp only [substIntFormula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq, reduceCtorEq] at h
  case atom a =>
    subst q
    cases a with
    | cmp op a b =>
        exact lia_and_intro (lia_substPoly_linear E t A.test B.test ht hp a (lia_and_parts hl).1 hlt)
          (lia_substPoly_linear E t A.test B.test ht hp b (lia_and_parts hl).2 hlt)
    | congr e m hm r => exact lia_substPoly_linear E t A.test B.test ht hp e hl hlt
  case rel => split at h <;> (first | contradiction | (cases h; rfl))
  case tp => split at h <;> (first | contradiction | (cases h; rfl))
  case neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih =>
    obtain ⟨q, hq, rfl⟩ := h
    exact ih E t A B ht hp hl hlt (q := q) hq
  case conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
    obtain ⟨q, hq, r, hr, rfl⟩ := h
    exact lia_and_intro (ia E t A B ht hp (lia_and_parts hl).1 hlt hq)
      (ib E t A B ht hp (lia_and_parts hl).2 hlt hr)
  case exAdom _ ih =>
    obtain ⟨q, hq, rfl⟩ := h
    have hlt' := lia_rename_linear some B.test B.lift.test (fun _ hv => hv) t hlt
    exact ih E.lift (t.rename some) A.lift B.lift (lia_lift_mask_target E A.test ht)
      (lia_lift_mask_project E A.test B.test hp) hl hlt' (q := q) hq

private theorem lia_rename_targetLinear {σ : Vocabulary} {V W : Type} (f : V → W)
    (A : IntTargeting V) (B : IntTargeting W) (hf : ∀ v, A.test v = false → B.test (f v) = false)
    (p : IntFormula σ V) (h : p.TargetLinear A = true) : (p.rename f).TargetLinear B = true := by
  induction p generalizing W with
  | atom a =>
      cases a with
      | cmp op a b =>
          exact lia_and_intro (lia_rename_linear f A.test B.test hf a (lia_and_parts h).1)
            (lia_rename_linear f A.test B.test hf b (lia_and_parts h).2)
      | congr e m hm r => exact lia_rename_linear f A.test B.test hf e h
  | rel _ _ | tp _ => rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih f A B hf h
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact lia_and_intro (ia f A B hf (lia_and_parts h).1) (ib f A B hf (lia_and_parts h).2)
  | exAdom _ ih | exZ _ ih =>
      refine ih (Option.map f) A.lift B.lift (fun v hv => ?_) h
      cases v with
      | none => rfl
      | some v => exact hf v hv

private theorem lia_bindSlots_linear {σ : Vocabulary} :
    ∀ (k : Nat) {V : Type} (B : IntTargeting V) (p : IntFormula σ (Sum (Fin k) V)),
      p.TargetLinear B.inlFalse = true → (bindIntActiveSlots k p).TargetLinear B = true
  | 0, V, B, p, h => by
      apply lia_rename_targetLinear _ B.inlFalse B _ p h
      rintro (s | v) hv
      · exact s.elim0
      · exact hv
  | k + 1, V, B, p, h => by
      apply lia_bindSlots_linear k B.lift
      apply lia_rename_targetLinear intBindStepFun B.inlFalse B.lift.inlFalse _ p h
      rintro (s | v) hv
      · exact Fin.cases rfl (fun _ => rfl) s
      · exact hv

private theorem lia_disjoinInt_linear {σ : Vocabulary} {V : Type} (D : IntTargeting V)
    (xs : List (IntFormula σ V)) (h : ∀ φ ∈ xs, φ.TargetLinear D = true) :
    (disjoinInt xs).TargetLinear D = true := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      cases rest with
      | nil => exact h p (List.mem_cons_self ..)
      | cons q tail =>
          exact lia_and_intro (h p (List.mem_cons_self ..)) (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))

private theorem lia_atomTemplates_linear {W U : Type} (E : IntErasure W U)
    (A : IntTargeting W) (B : IntTargeting U)
    (ht : ∀ w, E.target.test w = true → A.test w = true)
    (hp : ∀ w hw, A.test w = false → B.test (E.project w hw) = false)
    (a : IntArithAtom W) (hl : a.LinearIn A.test = true)
    (t : IntTemplate U) (hm : t ∈ atomIntTemplates E a) :
    t.expr.LinearIn B.inlFalse.test = true := by
  unfold atomIntTemplates at hm
  split at hm
  · rename_i op w rest
    split at hm
    · split at hm
      · rename_i expr he
        have hrest : rest.LinearIn A.test = true := (lia_and_parts (lia_and_parts hl).1).2
        have hsub : (IntPoly.sub (.const 0) rest).LinearIn A.test = true := lia_and_intro rfl hrest
        have he' := lia_erase_eq_subst E (.const 0) _ he
        have hf := lia_substPoly_linear E (.const 0) A.test B.test ht hp _ hsub rfl
        rw [he'] at hf
        simp only [List.mem_singleton] at hm
        subst t
        exact lia_rename_linear Sum.inr B.test B.inlFalse.test (fun _ h => h) expr hf
      · cases hm
    · cases hm
  · cases hm

private theorem lia_collectTemplates_linear {σ : Vocabulary} {W U : Type} (E : IntErasure W U)
    (A : IntTargeting W) (B : IntTargeting U)
    (ht : ∀ w, E.target.test w = true → A.test w = true)
    (hp : ∀ w hw, A.test w = false → B.test (E.project w hw) = false)
    (p : IntFormula σ W) (hl : p.TargetLinear A = true)
    (t : IntTemplate U) (hm : t ∈ collectIntTemplates E p) :
    t.expr.LinearIn B.inlFalse.test = true := by
  induction p generalizing U with
  | atom a => exact lia_atomTemplates_linear E A B ht hp a hl t hm
  | rel _ _ | tp _ | exZ _ => cases hm
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih =>
      exact ih E A B ht hp hl t hm
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      rcases List.mem_append.mp hm with hm | hm
      · exact ia E A B ht hp (lia_and_parts hl).1 t hm
      · exact ib E A B ht hp (lia_and_parts hl).2 t hm
  | exAdom p ih =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      have h := ih E.lift A.lift B.lift (lia_lift_mask_target E A.test ht)
        (lia_lift_mask_project E A.test B.test hp) hl u hu
      apply lia_rename_linear _ B.lift.inlFalse.test B.inlFalse.test _ u.expr h
      rintro (s | (_ | v)) hv
      · rfl
      · rfl
      · exact hv

private theorem lia_subst_getD_linear {σ : Vocabulary} {W U : Type} (E : IntErasure W U)
    (t : IntPoly U) (A : IntTargeting W) (B : IntTargeting U)
    (ht : ∀ w, E.target.test w = true → A.test w = true)
    (hp : ∀ w hw, A.test w = false → B.test (E.project w hw) = false)
    (p : IntFormula σ W) (hl : p.TargetLinear A = true) (hlt : t.LinearIn B.test = true) :
    ((substIntFormula E t p).getD intFalsum).TargetLinear B = true := by
  cases h : substIntFormula E t p with
  | none => rfl
  | some q => exact lia_substFormula_linear E t A B ht hp p hl hlt h

private theorem lia_elim_linear {σ : Vocabulary} {V : Type} (sepTp : Bool)
    (B : IntTargeting V) (p : IntFormula σ (Option V))
    (h : p.TargetLinear ⟨intMaskBind true B.test⟩ = true) :
    (elimOneExZ_phillyWith sepTp p).TargetLinear B = true := by
  unfold elimOneExZ_phillyWith
  dsimp only
  apply lia_disjoinInt_linear
  intro q hq
  let A : IntTargeting (Option V) := ⟨intMaskBind true B.test⟩
  have ht (w : Option V) (hw : (IntTarget.root V).test w = true) : A.test w = true := by
    cases w with
    | none => rfl
    | some _ => cases hw
  let pSep := separateIntDBWith sepTp (intDistinguished V) p
  let L := intTargetCoeffLcm (intDistinguished V) pSep
  have hs := scaleIntFormula_targetLinear L (IntTarget.root V) A pSep
    (separateIntDBWith_targetLinear sepTp (intDistinguished V) A p h)
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    refine lia_subst_getD_linear (zeroIntErasure V) _ A B ht ?_ _ (lia_and_intro rfl hs) rfl
    rintro (_ | v) hw hv
    · cases hw
    · exact hv
  · obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hq
    apply lia_bindSlots_linear
    apply lia_disjoinInt_linear
    intro q hq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    have hp (w : Option V) (hw : (IntTarget.root V).test w = false) (hv : A.test w = false) :
        B.test ((zeroIntErasure V).project w hw) = false := by
      cases w with
      | none => cases hw
      | some v => exact hv
    have htl := lia_collectTemplates_linear (zeroIntErasure V) A B ht hp _ hs t hm
    refine lia_subst_getD_linear (initialIntSlotErasure (Fin t.slots) V) _ A B.inlFalse ht ?_ _
      (lia_and_intro rfl hs) (lia_and_intro htl rfl)
    rintro (_ | v) hw hv
    · cases hw
    · exact hv

private theorem lia_collapse_linear {σ : Vocabulary} {V : Type} (sepTp : Bool)
    (p : IntFormula σ V) (B : IntTargeting V) (h : p.LinearInExZAux B.test = true) :
    (rqcCollapseLiaPhillyWith sepTp p).TargetLinear B = true := by
  induction p with
  | atom _ => exact h
  | rel _ _ | tp _ => rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih B h
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact lia_and_intro (ia B (lia_and_parts h).1) (ib B (lia_and_parts h).2)
  | exAdom _ ih => exact ih B.lift h
  | exZ p ih => exact lia_elim_linear sepTp B _ (ih ⟨intMaskBind true B.test⟩ h)

private theorem lia_noTargetTp_mono {σ : Vocabulary} {V : Type} (p : IntFormula σ V)
    (A B : IntTargeting V) (hab : ∀ v, A.test v = false → B.test v = false)
    (h : p.NoTargetIntTp A = true) : p.NoTargetIntTp B = true := by
  induction p with
  | atom _ | rel _ _ => rfl
  | tp v =>
      simp only [IntFormula.NoTargetIntTp, Bool.not_eq_true'] at h ⊢
      exact hab v h
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih A B hab h
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact lia_and_intro (ia A B hab (lia_and_parts h).1) (ib A B hab (lia_and_parts h).2)
  | exAdom _ ih | exZ _ ih =>
      refine ih A.lift B.lift (fun v hv => ?_) h
      cases v with
      | none => rfl
      | some v => exact hab v hv

private theorem lia_substFormula_noTargetTp {σ : Vocabulary} {W U : Type}
    (E : IntErasure W U) (t : IntPoly U) (A : IntTargeting W) (B : IntTargeting U)
    (hp : ∀ w hw, A.test w = false → B.test (E.project w hw) = false)
    (p : IntFormula σ W) (hTp : p.NoTargetIntTp A = true)
    {q : IntFormula σ U} (h : substIntFormula E t p = some q) : q.NoTargetIntTp B = true := by
  induction p generalizing U <;>
    simp only [substIntFormula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq, reduceCtorEq] at h
  case atom => subst q; rfl
  case rel => split at h <;> (first | contradiction | (cases h; rfl))
  case tp v =>
    split at h
    · rename_i hv
      cases h
      have hh := hp v hv (lia_noTargetIntTp_arg (σ := σ) A v hTp)
      simp [IntFormula.NoTargetIntTp, hh]
    · contradiction
  case neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih =>
    obtain ⟨q, hq, rfl⟩ := h
    exact ih E t A B hp hTp (q := q) hq
  case conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
    obtain ⟨q, hq, r, hr, rfl⟩ := h
    exact lia_and_intro (ia E t A B hp (lia_and_parts hTp).1 hq) (ib E t A B hp (lia_and_parts hTp).2 hr)
  case exAdom _ ih =>
    obtain ⟨q, hq, rfl⟩ := h
    exact ih E.lift (t.rename some) A.lift B.lift (lia_lift_mask_project E A.test B.test hp) hTp
      (q := q) hq

private theorem lia_subst_getD_noTargetTp {σ : Vocabulary} {W U : Type}
    (E : IntErasure W U) (t : IntPoly U) (A : IntTargeting W) (B : IntTargeting U)
    (hp : ∀ w hw, A.test w = false → B.test (E.project w hw) = false)
    (p : IntFormula σ W) (hTp : p.NoTargetIntTp A = true) :
    ((substIntFormula E t p).getD intFalsum).NoTargetIntTp B = true := by
  cases h : substIntFormula E t p with
  | none => rfl
  | some q => exact lia_substFormula_noTargetTp E t A B hp p hTp h

private theorem lia_elim_noTargetTp {σ : Vocabulary} {V : Type} (sepTp : Bool)
    (B : IntTargeting V) (p : IntFormula σ (Option V))
    (h : p.NoTargetIntTp ⟨intMaskBind true B.test⟩ = true) :
    (elimOneExZ_phillyWith sepTp p).NoTargetIntTp B = true := by
  unfold elimOneExZ_phillyWith
  dsimp only
  apply noTargetIntTp_disjoinInt
  intro q hq
  let A : IntTargeting (Option V) := ⟨intMaskBind true B.test⟩
  let pSep := separateIntDBWith sepTp (intDistinguished V) p
  let L := intTargetCoeffLcm (intDistinguished V) pSep
  have hs := (scaleIntFormula_noTargetTp L (IntTarget.root V) A pSep).trans
    (separateIntDBWith_preserves_noTargetIntTp sepTp (intDistinguished V) A p h)
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    refine lia_subst_getD_noTargetTp (zeroIntErasure V) _ A B ?_ _ (lia_and_intro rfl hs)
    rintro (_ | v) hw hv
    · cases hw
    · exact hv
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
    apply bindIntActiveSlots_noTargetIntTp
    apply noTargetIntTp_disjoinInt
    intro q hq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    refine lia_subst_getD_noTargetTp (initialIntSlotErasure (Fin t.slots) V) _ A B.inlFalse ?_ _
      (lia_and_intro rfl hs)
    rintro (_ | v) hw hv
    · cases hw
    · exact hv

private theorem lia_collapse_noTargetTp {σ : Vocabulary} {V : Type} (sepTp : Bool)
    (p : IntFormula σ V) (B : IntTargeting V) (h : p.NoBoundExZTpAux B.test = true) :
    (rqcCollapseLiaPhillyWith sepTp p).NoTargetIntTp B = true := by
  induction p with
  | atom _ | rel _ _ | tp _ => exact h
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih => exact ih B h
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      exact lia_and_intro (ia B (lia_and_parts h).1) (ib B (lia_and_parts h).2)
  | exAdom _ ih => exact ih B.lift h
  | exZ p ih => exact lia_elim_noTargetTp sepTp B _ (ih ⟨intMaskBind true B.test⟩ h)

private theorem rqcCollapseLiaPhilly_sound_aux {σ : Vocabulary} (sepTp : Bool)
    (τ : IntIndexedTrace σ) (ht : sepTp = true → IntTimesInDataDomain τ)
    {V : Type} (p : IntFormula σ V) (B : IntTargeting V)
    (hTp : sepTp = false → p.NoBoundExZTpAux B.test = true)
    (hLin : p.LinearInExZAux B.test = true) :
    ∀ (i : Fin τ.len) (ν : V → Int), (rqcCollapseLiaPhillyWith sepTp p).sat τ i ν ↔ p.sat τ i ν := by
  induction p with
  | atom _ | rel _ _ | tp _ => exact fun _ _ => Iff.rfl
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih =>
      intro i ν
      simp [rqcCollapseLiaPhillyWith, IntFormula.sat, ih B hTp hLin]
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      intro i ν
      have hp := ia B (fun hs => (lia_and_parts (hTp hs)).1) (lia_and_parts hLin).1
      have hq := ib B (fun hs => (lia_and_parts (hTp hs)).2) (lia_and_parts hLin).2
      simp [rqcCollapseLiaPhillyWith, IntFormula.sat, hp, hq]
  | exAdom _ ih =>
      intro i ν
      exact exists_congr fun a => and_congr_right fun _ => ih B.lift hTp hLin i (intExtend ν a)
  | @exZ W p ih =>
      intro i ν
      let A : IntTargeting (Option W) := ⟨intMaskBind true B.test⟩
      let q := rqcCollapseLiaPhillyWith sepTp p
      let D := intDistinguished W
      have hQt : sepTp = false → q.NoTargetIntTp D = true := by
        intro hs
        apply lia_noTargetTp_mono q A D _ (lia_collapse_noTargetTp sepTp p A (hTp hs))
        rintro (_ | v) hv
        · cases hv
        · rfl
      have hQl : q.TargetLinear D = true := by
        apply intFormula_targetLinear_mono q A D _ (lia_collapse_linear sepTp p A hLin)
        rintro (_ | v) hv
        · rfl
        · cases hv
      exact (elimOneExZ_philly_sound sepTp τ ht i ν q
        (rqcCollapseLiaPhillyWith_noExZ sepTp p) hQt hQl).trans
        (exists_congr fun z => ih A hTp hLin i (intExtend ν z))

theorem rqcCollapseLiaPhilly_sound {σ : Vocabulary} {V : Type} (p : IntFormula σ V)
    (htp : p.NoBoundExZTp = true) (hlin : p.LinearInExZ = true)
    (τ : IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int) :
    (rqcCollapseLiaPhilly p).sat τ i ν ↔ p.sat τ i ν := by
  exact rqcCollapseLiaPhilly_sound_aux false τ (fun h => by cases h) p ⟨fun _ => false⟩
    (fun _ => htp) hlin i ν

theorem rqcCollapseLiaPhillyWith_sound_timesInAdom {σ : Vocabulary} (τ : IntIndexedTrace σ)
    (ht : IntTimesInDataDomain τ) :
    ∀ {V : Type} (p : IntFormula σ V),
      p.LinearInExZ = true →
      ∀ (i : Fin τ.len) (ν : V → Int),
        (rqcCollapseLiaPhillyWith true p).sat τ i ν ↔ p.sat τ i ν := by
  intro V p hl i ν
  exact rqcCollapseLiaPhilly_sound_aux true τ (fun _ => ht) p ⟨fun _ => false⟩
    (fun h => by cases h) hl i ν

def LiaQueryPlan.NoProject {σ : Vocabulary} : {V : Type} → LiaQueryPlan σ V → Bool
  | _, .atom _ | _, .rel _ _ | _, .tp _ => true
  | _, .neg p | _, .prev _ p | _, .once _ p | _, .next _ p
  | _, .eventually _ p | _, .adom p => p.NoProject
  | _, .conj p q | _, .disj p q | _, .since _ p q | _, .until _ p q =>
      p.NoProject && q.NoProject
  | _, .project _ => false

private theorem lia_intPolyConstant_affine {V : Type} (p : IntPoly V) {k : Int}
    (h : intPolyConstant p = some k) : p.IsAffine = true := by
  induction p generalizing k with
  | const _ => simp [IntPoly.IsAffine]
  | var _ => cases h
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
      simp only [intPolyConstant, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨k, hk, l, hl, _⟩ := h
      simp [IntPoly.IsAffine, hk, hl, ia hk, ib hl]

private theorem compileIntAffineExpr_of_affine {V : Type} (p : IntPoly V) (h : p.IsAffine = true) :
    ∃ a, compileIntAffineExpr p = some a := by
  induction p with
  | const _ | var _ => exact ⟨_, rfl⟩
  | add a b ia ib | sub a b ia ib =>
      simp only [IntPoly.IsAffine, Bool.and_eq_true] at h
      obtain ⟨ha, hb⟩ := h
      obtain ⟨aa, haa⟩ := ia ha
      obtain ⟨bb, hbb⟩ := ib hb
      rw [compileIntAffineExpr, haa, hbb]
      exact ⟨_, rfl⟩
  | mul a b ia ib =>
      simp only [IntPoly.IsAffine, Bool.or_eq_true, Bool.and_eq_true] at h
      cases ha : intPolyConstant a with
      | none =>
          simp only [ha, Option.isSome_none, Bool.false_eq_true, false_and, false_or] at h
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h.1
          obtain ⟨aa, haa⟩ := ia h.2
          rw [compileIntAffineExpr, ha, hc, haa]
          exact ⟨_, rfl⟩
      | some c =>
          simp only [ha, Option.isSome_some, true_and] at h
          have hb : b.IsAffine = true := by
            rcases h with h | ⟨hb, _⟩
            · exact h
            · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hb
              exact lia_intPolyConstant_affine b hd
          obtain ⟨bb, hbb⟩ := ib hb
          rw [compileIntAffineExpr, ha, hbb]
          exact ⟨_, rfl⟩

private theorem compileIntAtom_of_affine {V : Type} (a : IntArithAtom V) (h : a.IsAffine = true) :
    ∃ b, compileIntAtom a = some b := by
  cases a with
  | cmp op a b =>
      obtain ⟨ha, hb⟩ := lia_and_parts h
      obtain ⟨aa, haa⟩ := compileIntAffineExpr_of_affine a ha
      obtain ⟨bb, hbb⟩ := compileIntAffineExpr_of_affine b hb
      rw [compileIntAtom, haa, hbb]
      exact ⟨_, rfl⟩
  | congr e m hm r =>
      obtain ⟨ee, hee⟩ := compileIntAffineExpr_of_affine e h
      rw [compileIntAtom, hee]
      exact ⟨_, rfl⟩

private theorem compileLiaBody_exists_of_noExZ_allAffine {σ : Vocabulary} {V : Type}
    (p : IntFormula σ V) (hn : p.NoExZ = true) (hf : p.AllAffine = true) :
    ∃ q, compileLiaBody p = some q := by
  induction p with
  | atom a =>
      obtain ⟨b, hb⟩ := compileIntAtom_of_affine a hf
      rw [compileLiaBody, hb]
      exact ⟨_, rfl⟩
  | rel _ _ | tp _ => exact ⟨_, rfl⟩
  | neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih | exAdom _ ih =>
      obtain ⟨q, hq⟩ := ih hn hf
      rw [compileLiaBody, hq]
      exact ⟨_, rfl⟩
  | conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
      obtain ⟨q, hq⟩ := ia (lia_and_parts hn).1 (lia_and_parts hf).1
      obtain ⟨r, hr⟩ := ib (lia_and_parts hn).2 (lia_and_parts hf).2
      rw [compileLiaBody, hq, hr]
      exact ⟨_, rfl⟩
  | exZ _ _ => cases hn

theorem compileLiaBody_noProject {σ : Vocabulary} :
    ∀ {V : Type} (p : IntFormula σ V) {q : LiaQueryPlan σ V},
      p.NoExZ = true → compileLiaBody p = some q → q.NoProject = true := by
  intro V p
  induction p <;> intro q hn h
  all_goals
    simp only [compileLiaBody, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  case atom =>
    obtain ⟨a, _, rfl⟩ := h
    rfl
  case rel => subst q; rfl
  case tp => subst q; rfl
  case exZ => cases hn
  case neg _ ih | prev _ _ ih | once _ _ ih | next _ _ ih | eventually _ _ ih | exAdom _ ih =>
    obtain ⟨a, ha, rfl⟩ := h
    exact ih (q := a) hn ha
  case conj _ _ ia ib | disj _ _ ia ib | since _ _ _ ia ib | «until» _ _ _ ia ib =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact lia_and_intro (ia (q := a) (lia_and_parts hn).1 ha) (ib (q := b) (lia_and_parts hn).2 hb)

theorem compileLiaBody_of_noExZ_allAffine {σ : Vocabulary} :
    ∀ {V : Type} (p : IntFormula σ V),
      p.NoExZ = true → p.AllAffine = true →
      ∃ q : LiaQueryPlan σ V, compileLiaBody p = some q ∧ q.NoProject = true := by
  intro V p hn hf
  obtain ⟨q, hq⟩ := compileLiaBody_exists_of_noExZ_allAffine p hn hf
  exact ⟨q, hq, compileLiaBody_noProject p hn hq⟩

def compileLiaPhillyRqcWith (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (p : IntFormula σ V) : Except CompileError (LiaCTRAPlan σ V) :=
  if !p.wellFormedQ then .error .malformedInterval
  else if !p.guardedAdomQ then .error .unguardedAdom
  else if !sepTp && !p.NoBoundExZTp then .error .unguardedAdom
  else if !p.LinearInExZ then .error .nonAffineProduct
  else
    match IntFormula.horizon p with
    | (some dm, some dp) =>
        if h : 0 ≤ dm ∧ 0 ≤ dp then
          match compileLiaBody (rqcCollapseLiaPhillyWith sepTp p) with
          | some body => .ok ⟨.affine body, dm, dp, h.1, h.2⟩
          | none => .error .nonAffineProduct
        else .error .malformedInterval
    | _ => .error .unboundedHorizon

def compileLiaPhillyRqc {σ : Vocabulary} {V : Type} (p : IntFormula σ V) :
    Except CompileError (LiaCTRAPlan σ V) :=
  compileLiaPhillyRqcWith false p

private theorem compileLiaPhillyRqcWith_success (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (p : IntFormula σ V) (plan : LiaCTRAPlan σ V) (h : compileLiaPhillyRqcWith sepTp p = .ok plan) :
    p.wellFormedQ = true ∧ p.guardedAdomQ = true ∧
      (sepTp = false → p.NoBoundExZTp = true) ∧ p.LinearInExZ = true ∧
      p.horizon = (some plan.past, some plan.future) ∧
        ∃ q, compileLiaBody (rqcCollapseLiaPhillyWith sepTp p) = some q ∧ plan.body = .affine q := by
  unfold compileLiaPhillyRqcWith at h
  split at h
  · contradiction
  · rename_i hw
    split at h
    · contradiction
    · rename_i hg
      split at h
      · contradiction
      · rename_i ht
        split at h
        · contradiction
        · rename_i hl
          split at h
          · rename_i dm dp hh
            split at h
            · split at h
              · rename_i q hq
                cases h
                have ht' (hs : sepTp = false) : p.NoBoundExZTp = true := by
                  simpa [hs] using ht
                exact ⟨by simpa using hw, by simpa using hg, ht', by simpa using hl, hh, q, hq, rfl⟩
              · contradiction
            · contradiction
          · contradiction

theorem compileLiaPhillyRqcWith_noProject (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (p : IntFormula σ V) (plan : LiaCTRAPlan σ V) (h : compileLiaPhillyRqcWith sepTp p = .ok plan) :
    ∃ q : LiaQueryPlan σ V, plan.body = .affine q ∧ q.NoProject = true := by
  obtain ⟨_, _, _, _, _, q, hq, he⟩ := compileLiaPhillyRqcWith_success sepTp p plan h
  exact ⟨q, he, compileLiaBody_noProject _ (rqcCollapseLiaPhillyWith_noExZ sepTp p) hq⟩

theorem compileLiaPhillyRqc_noProject {σ : Vocabulary} {V : Type} (p : IntFormula σ V)
    (plan : LiaCTRAPlan σ V) (h : compileLiaPhillyRqc p = .ok plan) :
    ∃ q : LiaQueryPlan σ V, plan.body = .affine q ∧ q.NoProject = true :=
  compileLiaPhillyRqcWith_noProject false p plan h

private theorem evalLiaLocal_of_noProject {σ : Vocabulary} {V : Type} (τ : IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) (q : LiaQueryPlan σ V) (h : q.NoProject = true) :
    evalLiaLocal τ i ν q = true ↔ q.sat τ i ν := by
  cases q <;> first
  | exact (QFIntFormula.evalBool_iff ν _).trans (instantiateLiaPlan_sound τ _ i ν)
  | cases h

theorem compileLiaPhillyRqcWith_sound (sepTp : Bool) {σ : Vocabulary} {V : Type}
    (p : IntFormula σ V) (plan : LiaCTRAPlan σ V) (h : compileLiaPhillyRqcWith sepTp p = .ok plan)
    (τ : IntIndexedTrace σ) (hdom : sepTp = true → LiaEventTimesInSnapshot τ)
    (i : Fin τ.len) (ν : V → Int) :
    evalLiaPlan plan τ i ν = true ↔ p.sat τ i ν := by
  classical
  obtain ⟨hw, hg, ht, hl, hh, q, hq, he⟩ := compileLiaPhillyRqcWith_success sepTp p plan h
  let w := τ.window i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := τ.windowIndex i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  have hwdom (hs : sepTp = true) : IntTimesInDataDomain w :=
    liaEventTimesInSnapshot_implies_timesInDataDomain w
      (liaEventTimesInSnapshot_window τ i plan.past plan.future
        plan.pastNonnegative plan.futureNonnegative (hdom hs))
  have hn := compileLiaBody_noProject _ (rqcCollapseLiaPhillyWith_noExZ sepTp p) hq
  have hlocal := IntFormula.int_horizon_locality τ i p ν ((IntFormula.wellFormedQ_iff p).mp hw)
    ((IntFormula.guardedAdomQ_iff p).mp hg) hh plan.pastNonnegative plan.futureNonnegative
  have hcollapse := rqcCollapseLiaPhilly_sound_aux sepTp w hwdom p ⟨fun _ => false⟩ ht hl j ν
  unfold evalLiaPlan
  rw [he]
  exact (evalLiaLocal_of_noProject w j ν q hn).trans
    ((compileLiaBody_sound w _ j ν q hq).trans (hcollapse.trans hlocal.symm))

theorem compileLiaPhillyRqc_sound {σ : Vocabulary} {V : Type} (p : IntFormula σ V)
    (plan : LiaCTRAPlan σ V) (h : compileLiaPhillyRqc p = .ok plan)
    (τ : IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int) :
    evalLiaPlan plan τ i ν = true ↔ p.sat τ i ν :=
  compileLiaPhillyRqcWith_sound false p plan h τ (fun h => by cases h) i ν

end CRV
