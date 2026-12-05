module

public import Proof

@[expose] public section

/-!
# Removing the distinguished real variable from database atoms

The distinguished free variable starts as `none : Option V`. Under an
active-domain binder it becomes `some none`, and so on. A `Targeting`
records that variable and a structural classifier. Its `lift` operation
tracks the target capture-safely through every binder, without assuming
decidable equality on `V`.

When a database atom mentions the target, `eliminateWith` replaces all target
occurrences in that atom by one fresh active-domain witness and conjoins the
arithmetic equality saying that the witness is the target. A true relational,
`Time`, or `Data` atom already guarantees that value is active, so this
rewriting is semantically exact, including under negation and nested binders.
-/

namespace RV.Extensions.RQC.Syntax

noncomputable section

variable {σ : Vocabulary}

/-- A variable singled out by a Boolean classifier. -/
structure Targeting (W : Type) where
  point : W
  test : W → Bool
  test_eq_true : ∀ x, test x = true ↔ x = point

namespace Targeting

/-- Track the same target through one new binder. The new `none` is the
newly bound variable; the old target is `some D.point`. -/
def lift {W : Type} (D : Targeting W) : Targeting (Option W) where
  point := some D.point
  test
    | none => false
    | some x => D.test x
  test_eq_true := by
    intro x
    cases x with
    | none => simp
    | some x => simpa using D.test_eq_true x

/-- Under a fresh binder, replace the target by the fresh variable and lift
all other variables unchanged. -/
def replace {W : Type} (D : Targeting W) (x : W) : Option W :=
  if D.test x then none else some x

@[simp] theorem lift_test_replace {W : Type} (D : Targeting W) (x : W) :
    D.lift.test (D.replace x) = false := by
  simp only [replace]
  split <;> simp_all [lift]

theorem eval_replace {W : Type} (D : Targeting W) (ν : W → ℝ)
    (a : ℝ) (x : W) (ha : a = ν D.point) :
    extend ν a (D.replace x) = ν x := by
  by_cases hx : D.test x = true
  · have hxt : x = D.point := (D.test_eq_true x).mp hx
    have hp : D.test D.point = true := (D.test_eq_true D.point).mpr rfl
    simp [replace, hp, ha, hxt]
  · have hxf : D.test x = false := Bool.eq_false_of_not_eq_true hx
    simp [replace, hxf]

/-- Whether a relational atom uses the target in its timestamp or tuple. -/
def RelUses {W : Type} (D : Targeting W) {r : σ.Rel}
    (z : W) (xs : Fin (σ.arity r) → W) : Prop :=
  D.test z = true ∨ ∃ i, D.test (xs i) = true

noncomputable instance relUsesDecidable {W : Type} (D : Targeting W)
    {r : σ.Rel} (z : W) (xs : Fin (σ.arity r) → W) :
    Decidable (D.RelUses (σ := σ) z xs) := Classical.propDecidable _

/-- One arithmetic equality tying a fresh active-domain witness to the target. -/
def witnessEquals {W : Type} (D : Targeting W) :
    FOFormula σ (Option W) :=
  .atom (.eq (.var none) (.var (some D.point)))

end Targeting

/-- Generic database normalization. The unrestricted `.ex` case makes the
operation total; `OnlyAdom` inputs cannot take that constructor. -/
def eliminateWith {W : Type} (D : Targeting W) :
    FOFormula σ W → FOFormula σ W
  | .atom a => .atom a
  | .rel r z xs =>
      if D.RelUses (σ := σ) z xs then
        .exAdom (.conj (D.witnessEquals (σ := σ))
          (.rel r (D.replace z) (fun i => D.replace (xs i))))
      else
        .rel r z xs
  | .time x =>
      if D.test x then
        .exAdom (.conj (D.witnessEquals (σ := σ)) (.time (D.replace x)))
      else
        .time x
  | .data x =>
      if D.test x then
        .exAdom (.conj (D.witnessEquals (σ := σ)) (.data (D.replace x)))
      else
        .data x
  | .neg φ => .neg (eliminateWith D φ)
  | .conj φ ψ => .conj (eliminateWith D φ) (eliminateWith D ψ)
  | .ex φ => .ex (eliminateWith D.lift φ)
  | .exAdom φ => .exAdom (eliminateWith D.lift φ)

/-- No database atom mentions the tracked target. Arithmetic atoms may still
mention it; those are exactly the atoms controlled by real sampling. -/
def NoTargetDBWith {W : Type} (D : Targeting W) : FOFormula σ W → Prop
  | .atom _ => True
  | .rel _ z xs => D.test z = false ∧ ∀ i, D.test (xs i) = false
  | .time x => D.test x = false
  | .data x => D.test x = false
  | .neg φ => NoTargetDBWith D φ
  | .conj φ ψ => NoTargetDBWith D φ ∧ NoTargetDBWith D ψ
  | .ex φ => NoTargetDBWith D.lift φ
  | .exAdom φ => NoTargetDBWith D.lift φ

/-- The initial distinguished variable `none : Option V`. -/
def distinguished (V : Type) : Targeting (Option V) where
  point := none
  test
    | none => true
    | some _ => false
  test_eq_true := by
    intro x
    cases x <;> simp

/-- Public specialization to the distinguished real variable. -/
def eliminateTargetDB {V : Type} (φ : FOFormula σ (Option V)) :
    FOFormula σ (Option V) :=
  eliminateWith (distinguished V) φ

/-- Public syntactic invariant for the distinguished real variable. -/
def NoTargetDB {V : Type} (φ : FOFormula σ (Option V)) : Prop :=
  NoTargetDBWith (distinguished V) φ

theorem rel_target_mem_activeDomain {W : Type} (D : Targeting W)
    (M : EventSequence σ) (ν : W → ℝ) (r : σ.Rel)
    (z : W) (xs : Fin (σ.arity r) → W)
    (huse : D.RelUses (σ := σ) z xs)
    (hrel : Holds M (ν z) r (fun i => ν (xs i))) :
    ν D.point ∈ M.activeDomain := by
  rcases huse with hz | hxs
  · have hz' : z = D.point := (D.test_eq_true z).mp hz
    subst z
    exact time_mem_activeDomain M hrel.1
  · obtain ⟨i, hi⟩ := hxs
    have hi' : xs i = D.point := (D.test_eq_true (xs i)).mp hi
    apply data_mem_activeDomain M
    rw [mem_dataDomain]
    exact ⟨ν z, hrel.1, r, (fun j => ν (xs j)), hrel.2, i, hi' ▸ rfl⟩

theorem sat_rel_eliminateWith {W : Type} (D : Targeting W)
    (M : EventSequence σ) (s : ℝ) (ν : W → ℝ)
    (r : σ.Rel) (z : W) (xs : Fin (σ.arity r) → W) :
    FOFormula.sat M s ν (eliminateWith D (.rel r z xs)) ↔
      FOFormula.sat M s ν (.rel r z xs) := by
  by_cases huse : D.RelUses (σ := σ) z xs
  · simp only [eliminateWith, if_pos huse, Targeting.witnessEquals,
      FOFormula.sat, ArithAtom.eval, Poly.eval, extend_none, extend_some]
    constructor
    · rintro ⟨a, _haActive, ha, hrel⟩
      have hval : ∀ x, extend ν a (D.replace x) = ν x :=
        fun x => D.eval_replace ν a x ha
      simpa only [hval] using hrel
    · intro hrel
      refine ⟨ν D.point, rel_target_mem_activeDomain D M ν r z xs huse hrel,
        rfl, ?_⟩
      have hval : ∀ x, extend ν (ν D.point) (D.replace x) = ν x :=
        fun x => D.eval_replace ν _ x rfl
      simpa only [hval] using hrel
  · simp [eliminateWith, huse, FOFormula.sat]

theorem sat_time_eliminateWith {W : Type} (D : Targeting W)
    (M : EventSequence σ) (s : ℝ) (ν : W → ℝ) (x : W) :
    FOFormula.sat M s ν (eliminateWith D (.time x)) ↔
      FOFormula.sat M s ν (.time x) := by
  by_cases hx : D.test x = true
  · have hxt : x = D.point := (D.test_eq_true x).mp hx
    simp only [eliminateWith, if_pos hx, Targeting.witnessEquals,
      FOFormula.sat, ArithAtom.eval, Poly.eval, extend_none, extend_some]
    constructor
    · rintro ⟨a, _haActive, ha, htime⟩
      simpa only [D.eval_replace ν a x ha] using htime
    · intro htime
      refine ⟨ν D.point, time_mem_activeDomain M (hxt ▸ htime), rfl, ?_⟩
      simpa only [D.eval_replace ν (ν D.point) x rfl] using htime
  · have hxf : D.test x = false := Bool.eq_false_of_not_eq_true hx
    simp [eliminateWith, hxf, FOFormula.sat]

theorem sat_data_eliminateWith {W : Type} (D : Targeting W)
    (M : EventSequence σ) (s : ℝ) (ν : W → ℝ) (x : W) :
    FOFormula.sat M s ν (eliminateWith D (.data x)) ↔
      FOFormula.sat M s ν (.data x) := by
  by_cases hx : D.test x = true
  · have hxt : x = D.point := (D.test_eq_true x).mp hx
    simp only [eliminateWith, if_pos hx, Targeting.witnessEquals,
      FOFormula.sat, ArithAtom.eval, Poly.eval, extend_none, extend_some]
    constructor
    · rintro ⟨a, _haActive, ha, hdata⟩
      simpa only [D.eval_replace ν a x ha] using hdata
    · intro hdata
      refine ⟨ν D.point, data_mem_activeDomain M (hxt ▸ hdata), rfl, ?_⟩
      simpa only [D.eval_replace ν (ν D.point) x rfl] using hdata
  · have hxf : D.test x = false := Bool.eq_false_of_not_eq_true hx
    simp [eliminateWith, hxf, FOFormula.sat]

/-- Semantic correctness of database normalization at every binder depth. -/
theorem eliminateWith_sat {W : Type} (D : Targeting W)
    (M : EventSequence σ) (s : ℝ) (ν : W → ℝ) (φ : FOFormula σ W) :
    FOFormula.sat M s ν (eliminateWith D φ) ↔
      FOFormula.sat M s ν φ := by
  induction φ with
  | atom a => rfl
  | rel r z xs => exact sat_rel_eliminateWith D M s ν r z xs
  | time x => exact sat_time_eliminateWith D M s ν x
  | data x => exact sat_data_eliminateWith D M s ν x
  | neg φ ih =>
      exact not_congr (ih D ν)
  | conj φ ψ ihφ ihψ =>
      exact and_congr (ihφ D ν) (ihψ D ν)
  | ex φ ih =>
      exact exists_congr (fun a => ih D.lift (extend ν a))
  | exAdom φ ih =>
      exact exists_congr (fun a =>
        and_congr Iff.rfl (ih D.lift (extend ν a)))

theorem eliminateTargetDB_sat {V : Type}
    (M : EventSequence σ) (s : ℝ) (ν : Option V → ℝ)
    (φ : FOFormula σ (Option V)) :
    FOFormula.sat M s ν (eliminateTargetDB φ) ↔
      FOFormula.sat M s ν φ :=
  eliminateWith_sat (distinguished V) M s ν φ

/-- Normalization preserves the active-domain-only fragment. -/
theorem eliminateWith_onlyAdom {W : Type} (D : Targeting W)
    {φ : FOFormula σ W} (h : OnlyAdom φ) :
    OnlyAdom (eliminateWith D φ) := by
  induction h with
  | atom a => exact .atom _
  | rel r z xs =>
      by_cases huse : D.RelUses (σ := σ) z xs
      · rw [eliminateWith, if_pos huse]
        exact .exAdom (.conj (.atom _) (.rel _ _ _))
      · rw [eliminateWith, if_neg huse]
        exact .rel _ _ _
  | time x =>
      by_cases hx : D.test x = true
      · rw [eliminateWith, if_pos hx]
        exact .exAdom (.conj (.atom _) (.time _))
      · have hxf : D.test x = false := Bool.eq_false_of_not_eq_true hx
        rw [eliminateWith, if_neg (by simpa [hxf])]
        exact .time _
  | data x =>
      by_cases hx : D.test x = true
      · rw [eliminateWith, if_pos hx]
        exact .exAdom (.conj (.atom _) (.data _))
      · have hxf : D.test x = false := Bool.eq_false_of_not_eq_true hx
        rw [eliminateWith, if_neg (by simpa [hxf])]
        exact .data _
  | neg h ih => exact .neg (ih D)
  | conj hφ hψ ihφ ihψ => exact .conj (ihφ D) (ihψ D)
  | exAdom h ih => exact .exAdom (ih D.lift)

theorem eliminateTargetDB_onlyAdom {V : Type}
    {φ : FOFormula σ (Option V)} (h : OnlyAdom φ) :
    OnlyAdom (eliminateTargetDB φ) :=
  eliminateWith_onlyAdom (distinguished V) h

/-- Every output database atom is independent of the tracked target. -/
theorem eliminateWith_noTargetDB {W : Type} (D : Targeting W)
    (φ : FOFormula σ W) :
    NoTargetDBWith D (eliminateWith D φ) := by
  induction φ with
  | atom a => trivial
  | rel r z xs =>
      by_cases huse : D.RelUses (σ := σ) z xs
      · simp [eliminateWith, huse, NoTargetDBWith, Targeting.witnessEquals,
          Targeting.lift_test_replace]
      · rw [eliminateWith, if_neg huse]
        constructor
        · exact Bool.eq_false_of_not_eq_true (fun hz => huse (Or.inl hz))
        · intro i
          exact Bool.eq_false_of_not_eq_true
            (fun hi => huse (Or.inr ⟨i, hi⟩))
  | time x =>
      by_cases hx : D.test x = true
      · simp [eliminateWith, hx, NoTargetDBWith, Targeting.witnessEquals,
          Targeting.lift_test_replace]
      · have hxf : D.test x = false := Bool.eq_false_of_not_eq_true hx
        simp [eliminateWith, hxf, NoTargetDBWith]
  | data x =>
      by_cases hx : D.test x = true
      · simp [eliminateWith, hx, NoTargetDBWith, Targeting.witnessEquals,
          Targeting.lift_test_replace]
      · have hxf : D.test x = false := Bool.eq_false_of_not_eq_true hx
        simp [eliminateWith, hxf, NoTargetDBWith]
  | neg φ ih => exact ih D
  | conj φ ψ ihφ ihψ => exact ⟨ihφ D, ihψ D⟩
  | ex φ ih => exact ih D.lift
  | exAdom φ ih => exact ih D.lift

theorem eliminateTargetDB_noTargetDB {V : Type}
    (φ : FOFormula σ (Option V)) :
    NoTargetDB (eliminateTargetDB φ) :=
  eliminateWith_noTargetDB (distinguished V) φ

/-- The requested normalized witness, packaged with all three invariants. -/
theorem exists_database_normal_form {V : Type}
    (φ : FOFormula σ (Option V)) (hφ : OnlyAdom φ) :
    ∃ ψ : FOFormula σ (Option V),
      OnlyAdom ψ ∧ NoTargetDB ψ ∧
      ∀ (M : EventSequence σ) (s : ℝ) (ν : Option V → ℝ),
        FOFormula.sat M s ν ψ ↔ FOFormula.sat M s ν φ := by
  exact ⟨eliminateTargetDB φ, eliminateTargetDB_onlyAdom hφ,
    eliminateTargetDB_noTargetDB φ, fun M s ν =>
      eliminateTargetDB_sat M s ν φ⟩

end

end RV.Extensions.RQC.Syntax

