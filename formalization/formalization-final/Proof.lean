module

public import Logic

@[expose] public section

/-!
# Translation correctness (the manuscript's translation argument)

DeepSeek Flash produced the definitions and constructor proofs; the controller
integrated and checked them, and GPT-5.6 Sol reviewed their mathematical meaning.

The unconditional result is `trans_correct`: structural translation to FO over
S⁺(M), including unrestricted real quantifiers when present in the source.
The relational interpretation is tied to the materialized flattened database
by `FOFormula.sat_rel_flattened` and `flattenedHolds_flattenTuple_iff`.

`trans_correct_manuscript` and `collapsedTrans_correct` additionally REQUIRE
`ExternalAdomCollapse`, an explicit interface for Proposition FO from the draft.
No inhabitant of this interface is supplied. Its transformation is a function;
this development does not certify the external compilation algorithm.

The TC⁰ corollary, binary-rational encoding, and circuit evaluation result are
NOT formalized here. In particular, they do not follow from the collapse
interface alone. No reverse translation to temporal logic is claimed.

Proof decomposition: valuation lifting, arithmetic/relational cases, negation,
conjunction, both existential quantifiers, eventually, until, final structural
induction, and conditional composition with the external collapse interface.
-/

namespace RV

noncomputable section

variable {σ : Vocabulary}

/-! Option-layer renamings used to keep translation binders fresh. -/

def liftMap {V W : Type} (ρ : V → W) : V → Option W :=
  fun x => some (ρ x)

def doubleLiftMap {V W : Type} (ρ : V → W) : V → Option (Option W) :=
  fun x => some (some (ρ x))

@[simp] theorem liftMap_apply {V W : Type} (ρ : V → W) (x : V) :
    liftMap ρ x = some (ρ x) := rfl

@[simp] theorem doubleLiftMap_apply {V W : Type} (ρ : V → W) (x : V) :
    doubleLiftMap ρ x = some (some (ρ x)) := rfl

theorem extend_liftMap {V W : Type} (ρ : V → W) (ν : W → ℝ) (a : ℝ) :
    (fun x : V => extend ν a (liftMap ρ x)) = fun x : V => ν (ρ x) := by
  funext x
  rfl

theorem extend_doubleLiftMap {V W : Type} (ρ : V → W) (ν : W → ℝ) (a b : ℝ) :
    (fun x : V => extend (extend ν a) b (doubleLiftMap ρ x)) =
      fun x : V => ν (ρ x) := by
  funext x
  rfl

/-- Common environment-renaming step for the two existential binder cases. -/
theorem extend_optionMap_eq {V W : Type} (ρ : V → W)
    (νF : W → ℝ) (νT : V → ℝ) (a : ℝ)
    (hρ : ∀ x, νF (ρ x) = νT x) :
    (fun o : Option V => extend νF a (Option.map ρ o)) = extend νT a := by
  funext o
  cases o with
  | none => rfl
  | some y => exact hρ y

/-! Syntactic translation from temporal formulas to FO formulas.

The target variable type is extended by one `Option` layer for every
introduced binder:
* `∃` and `∃ᵃᵈᵒᵐ`: the bound variable is `none`, all old variables are `some`;
* `F`: the witness/current time is `none`, the old current time is `some z`;
* `U`: the witness is `some none`, the intermediate point is `none`, all
  source variables and the old current time are doubly lifted.

This makes every binder fresh by construction. -/

def translate {σ : Vocabulary} :
    {V W : Type} → TemporalFormula σ V → (V → W) → W → FOFormula σ W
  | _, _, .atom a, ρ, _ =>
      .atom (ArithAtom.rename ρ a)
  | _, _, .rel r xs, ρ, z =>
      .rel r z (fun i => ρ (xs i))
  | _, _, .neg φ, ρ, z =>
      .neg (translate φ ρ z)
  | _, _, .conj φ ψ, ρ, z =>
      .conj (translate φ ρ z) (translate ψ ρ z)
  | _, _, .ex φ, ρ, z =>
      .ex (translate φ (Option.map ρ) (some z))
  | _, W, .exAdom φ, ρ, z =>
      .exAdom (.conj (.data (none : Option W))
        (translate φ (Option.map ρ) (some z)))
  | _, W, .eventually I φ, ρ, z =>
      .exAdom
        (.conj (.time (none : Option W))
          (.conj (FOFormula.delta I (some z) (none : Option W))
            (translate φ (liftMap ρ) (none : Option W))))
  | _, W, .until I φ ψ, ρ, z =>
      .exAdom (.conj (.time (none : Option W))
        (.conj (FOFormula.delta I (some z) none)
          (.conj (translate ψ (liftMap ρ) none)
            (FOFormula.allAdom (FOFormula.imp
              (.conj (.time (none : Option (Option W)))
                (.conj
                  (.atom (.le (.var (some (some z))) (.var none)))
                  (.atom (.lt (.var none) (.var (some none))))))
              (translate φ (doubleLiftMap ρ) none))))))

def trans {σ : Vocabulary} {V : Type} (φ : TemporalFormula σ V) :
    FOFormula σ (Option V) :=
  translate φ (fun x : V => some x) none

/-! Formulas using only active-domain quantifiers. -/

inductive OnlyAdom {σ : Vocabulary} : {V : Type} → FOFormula σ V → Prop where
  | atom {V : Type} (a : ArithAtom V) :
      OnlyAdom (.atom a)
  | rel {V : Type} (r : σ.Rel) (z : V) (xs : Fin (σ.arity r) → V) :
      OnlyAdom (.rel r z xs)
  | time {V : Type} (x : V) :
      OnlyAdom (.time x)
  | data {V : Type} (x : V) :
      OnlyAdom (.data x)
  | neg {V : Type} {φ : FOFormula σ V} :
      OnlyAdom φ → OnlyAdom (.neg φ)
  | conj {V : Type} {φ ψ : FOFormula σ V} :
      OnlyAdom φ → OnlyAdom ψ → OnlyAdom (.conj φ ψ)
  | exAdom {V : Type} {φ : FOFormula σ (Option V)} :
      OnlyAdom φ → OnlyAdom (.exAdom φ)

theorem sat_imp {σ : Vocabulary} {V : Type} (M : EventSequence σ) (t : ℝ)
    (ν : V → ℝ) (φ ψ : FOFormula σ V) :
    FOFormula.sat M t ν (FOFormula.imp φ ψ) ↔
      (FOFormula.sat M t ν φ → FOFormula.sat M t ν ψ) := by
  classical
  unfold FOFormula.imp FOFormula.or
  simp only [FOFormula.sat]
  tauto

/-! The soundness property, shared by all constructor-specific lemmas. -/

abbrev SoundAt {σ : Vocabulary} {V : Type} (M : EventSequence σ)
    (φ : TemporalFormula σ V) : Prop :=
  ∀ {W : Type} (ρ : V → W) (z : W) (νT : V → ℝ) (νF : W → ℝ) (t s : ℝ),
    (∀ x, νF (ρ x) = νT x) →
    νF z = t →
    (TemporalFormula.sat M t νT φ ↔
      FOFormula.sat M s νF (translate φ ρ z))

/-! Constructor-specific soundness lemmas. -/

theorem translate_atom_sound (M : EventSequence σ) {V : Type}
    (a : ArithAtom V) :
    SoundAt M (.atom a) := by
  intro W ρ z νT νF t s hρ hz
  have hfun : (fun v : V => νF (ρ v)) = νT := funext hρ
  have h := (ArithAtom.eval_rename (f := ρ) (ν := νF) (a := a)).symm
  simpa [translate, TemporalFormula.sat, FOFormula.sat, hfun] using h

theorem translate_rel_sound (M : EventSequence σ) {V : Type}
    (r : σ.Rel) (xs : Fin (σ.arity r) → V) :
    SoundAt M (.rel r xs) := by
  intro W ρ z νT νF t s hρ hz
  have hfun : (fun i => νF (ρ (xs i))) =
      (fun i => νT (xs i)) := by
    funext i
    exact hρ (xs i)
  simp only [translate, TemporalFormula.sat, FOFormula.sat]
  simp [hz, hfun]

theorem translate_neg_sound (M : EventSequence σ) {V : Type}
    (φ : TemporalFormula σ V) (ih : SoundAt M φ) :
    SoundAt M (.neg φ) := by
  intro W ρ z νT νF t s hρ hz
  simp only [translate, TemporalFormula.sat, FOFormula.sat]
  exact not_congr (ih ρ z νT νF t s hρ hz)

theorem translate_conj_sound (M : EventSequence σ) {V : Type}
    (φ ψ : TemporalFormula σ V)
    (ihφ : SoundAt M φ) (ihψ : SoundAt M ψ) :
    SoundAt M (.conj φ ψ) := by
  intro W ρ z νT νF t s hρ hz
  simp only [translate, TemporalFormula.sat, FOFormula.sat]
  exact and_congr
    (ihφ ρ z νT νF t s hρ hz)
    (ihψ ρ z νT νF t s hρ hz)

theorem translate_ex_sound (M : EventSequence σ) {V : Type}
    (φ : TemporalFormula σ (Option V)) (ih : SoundAt M φ) :
    SoundAt M (.ex φ) := by
  intro W ρ z νT νF t s hρ hz
  simp only [translate, TemporalFormula.sat, FOFormula.sat]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hcomp := extend_optionMap_eq ρ νF νT a hρ
    have hz' : extend νF a (some z) = t := by
      simpa using hz
    exact (ih (Option.map ρ) (some z) (extend νT a) (extend νF a) t s
      (fun o => congrFun hcomp o) hz').mp ha
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hcomp := extend_optionMap_eq ρ νF νT a hρ
    have hz' : extend νF a (some z) = t := by
      simpa using hz
    exact (ih (Option.map ρ) (some z) (extend νT a) (extend νF a) t s
      (fun o => congrFun hcomp o) hz').mpr ha

theorem translate_exAdom_sound (M : EventSequence σ) {V : Type}
    (φ : TemporalFormula σ (Option V)) (ih : SoundAt M φ) :
    SoundAt M (.exAdom φ) := by
  intro W ρ z νT νF t s hρ hz
  simp only [translate, TemporalFormula.sat, FOFormula.sat, extend_none]
  constructor
  · rintro ⟨a, haData, ha⟩
    refine ⟨a, data_mem_activeDomain (M := M) haData, haData, ?_⟩
    have hcomp := extend_optionMap_eq ρ νF νT a hρ
    have hz' : extend νF a (some z) = t := by
      simpa using hz
    exact (ih (Option.map ρ) (some z) (extend νT a) (extend νF a) t s
      (fun o => congrFun hcomp o) hz').mp ha
  · rintro ⟨a, _haAct, haData, ha⟩
    refine ⟨a, haData, ?_⟩
    have hcomp := extend_optionMap_eq ρ νF νT a hρ
    have hz' : extend νF a (some z) = t := by
      simpa using hz
    exact (ih (Option.map ρ) (some z) (extend νT a) (extend νF a) t s
      (fun o => congrFun hcomp o) hz').mpr ha

theorem translate_eventually_sound (M : EventSequence σ) {V : Type}
    (I : Interval) (φ : TemporalFormula σ V) (ih : SoundAt M φ) :
    SoundAt M (.eventually I φ) := by
  intro W ρ z νT νF t s hρ hz
  simp only [translate, TemporalFormula.sat, FOFormula.sat,
    FOFormula.sat_delta, extend_none, extend_some, hz]
  constructor
  · rintro ⟨u, hu, hI, hφ⟩
    refine ⟨u, time_mem_activeDomain (M := M) hu, hu, hI, ?_⟩
    exact (ih (liftMap ρ) (none : Option W) νT (extend νF u) u s
      (fun x => by simp [liftMap, hρ x]) rfl).mp hφ
  · rintro ⟨a, _haAct, haTime, hI, hφ⟩
    refine ⟨a, haTime, hI, ?_⟩
    exact (ih (liftMap ρ) (none : Option W) νT (extend νF a) a s
      (fun x => by simp [liftMap, hρ x]) rfl).mpr hφ

theorem translate_until_sound (M : EventSequence σ) {V : Type}
    (I : Interval) (φ ψ : TemporalFormula σ V)
    (ihφ : SoundAt M φ) (ihψ : SoundAt M ψ) :
    SoundAt M (.«until» I φ ψ) := by
  intro W ρ z νT νF t s hρ hz
  simp only [translate, TemporalFormula.sat, FOFormula.sat,
    FOFormula.sat_delta, FOFormula.sat_allAdom, sat_imp,
    ArithAtom.eval, Poly.eval,
    extend_none, extend_some, hz]
  constructor
  · rintro ⟨u, hu, hI, hψ, hφ⟩
    refine ⟨u, time_mem_activeDomain (M := M) hu, hu, hI, ?_, ?_⟩
    · exact (ihψ (liftMap ρ) (none : Option W) νT (extend νF u) u s
        (fun x => by simp [liftMap, hρ x]) rfl).mp hψ
    · intro b _hbAct hguard
      rcases hguard with ⟨hbTime, htb, hbu⟩
      exact (ihφ (doubleLiftMap ρ) (none : Option (Option W))
        νT (extend (extend νF u) b) b s
        (fun x => by simp [doubleLiftMap, hρ x]) rfl).mp
        (hφ b hbTime htb hbu)
  · rintro ⟨a, _haAct, haTime, hI, hψ, hφ⟩
    refine ⟨a, haTime, hI, ?_, ?_⟩
    · exact (ihψ (liftMap ρ) (none : Option W) νT (extend νF a) a s
        (fun x => by simp [liftMap, hρ x]) rfl).mpr hψ
    · intro v hv htv hvu
      exact (ihφ (doubleLiftMap ρ) (none : Option (Option W))
        νT (extend (extend νF a) v) v s
        (fun x => by simp [doubleLiftMap, hρ x]) rfl).mpr
        (hφ v (time_mem_activeDomain (M := M) hv) ⟨hv, htv, hvu⟩)

/-! Final induction: each case is exactly one constructor lemma. -/

theorem translate_sound (M : EventSequence σ) :
    ∀ {V : Type} (φ : TemporalFormula σ V), SoundAt M φ := by
  intro V φ
  induction φ with
  | atom a =>
      exact translate_atom_sound M a
  | rel r xs =>
      exact translate_rel_sound M r xs
  | neg φ ih =>
      exact translate_neg_sound M φ ih
  | conj φ ψ ihφ ihψ =>
      exact translate_conj_sound M φ ψ ihφ ihψ
  | ex φ ih =>
      exact translate_ex_sound M φ ih
  | exAdom φ ih =>
      exact translate_exAdom_sound M φ ih
  | eventually I φ ih =>
      exact translate_eventually_sound M I φ ih
  | «until» I φ ψ ihφ ihψ =>
      exact translate_until_sound M I φ ψ ihφ ihψ

theorem translate_correct (M : EventSequence σ) :
    ∀ {V : Type} (φ : TemporalFormula σ V) {W : Type}
      (ρ : V → W) (z : W) (νT : V → ℝ) (νF : W → ℝ) (t s : ℝ),
      (∀ x, νF (ρ x) = νT x) →
      νF z = t →
      (TemporalFormula.sat M t νT φ ↔
        FOFormula.sat M s νF (translate φ ρ z)) := by
  intro V φ W ρ z νT νF t s hρ hz
  exact (translate_sound M φ) ρ z νT νF t s hρ hz

theorem trans_correct (M : EventSequence σ) {V : Type}
    (φ : TemporalFormula σ V) (ν : V → ℝ) (t s : ℝ)
    (_ht : t ∈ M.times) :
    (TemporalFormula.sat M t ν φ ↔
      FOFormula.sat M s (extend ν t) (trans φ)) := by
  have hρ : ∀ x : V, (extend ν t) (some x) = ν x := fun _ => rfl
  have hz : (extend ν t) none = t := rfl
  simpa [trans] using
    (translate_correct M φ (fun x : V => some x) (none : Option V)
      ν (extend ν t) t s hρ hz)

/-! Explicit external active-domain collapse / quantifier elimination. -/

structure ExternalAdomCollapse (σ : Vocabulary) where
  collapse : {V : Type} → FOFormula σ V → FOFormula σ V
  onlyAdom : ∀ {V : Type} (φ : FOFormula σ V), OnlyAdom (collapse φ)
  sat_collapse : ∀ {V : Type} (M : EventSequence σ) (s : ℝ)
      (ν : V → ℝ) (φ : FOFormula σ V),
      FOFormula.sat M s ν (collapse φ) ↔ FOFormula.sat M s ν φ

theorem trans_correct_with_collapse
    (M : EventSequence σ) (C : ExternalAdomCollapse σ)
    {V : Type} (φ : TemporalFormula σ V) (ν : V → ℝ) (t : ℝ)
    (ht : t ∈ M.times) :
    (TemporalFormula.sat M t ν φ ↔
      FOFormula.sat M t (extend ν t) (C.collapse (trans φ))) := by
  have h1 := trans_correct M φ ν t t ht
  have h2 := C.sat_collapse M t (extend ν t) (trans φ)
  exact h1.trans h2.symm

/-- Manuscript-facing corollary: a well-formed MFOLTL formula translates to
an FO formula whose collapsed version uses only active-domain quantifiers,
and the temporal and FO semantics agree at every timestamp. -/

theorem trans_correct_manuscript
    (M : EventSequence σ) (C : ExternalAdomCollapse σ)
    {V : Type} (φ : MFOLTL σ V) (ν : V → ℝ) (t : ℝ)
    (ht : t ∈ M.times) :
    (TemporalFormula.sat M t ν (φ : TemporalFormula σ V) ↔
      FOFormula.sat M t (extend ν t)
        (C.collapse (trans (φ : TemporalFormula σ V)))) ∧
      OnlyAdom (C.collapse (trans (φ : TemporalFormula σ V))) := by
  constructor
  · exact trans_correct_with_collapse M C
      (φ : TemporalFormula σ V) ν t ht
  · exact C.onlyAdom (trans (φ : TemporalFormula σ V))

end

end RV

namespace RV

/-- The one target formula χ, chosen from the source formula and the supplied
external collapse transformation, independently of trace and valuation. -/
def collapsedTrans {σ : Vocabulary} (C : ExternalAdomCollapse σ)
    {V : Type} (φ : MFOLTL σ V) : FOFormula σ (Option V) :=
  C.collapse (trans φ.val)

theorem collapsedTrans_onlyAdom {σ : Vocabulary} (C : ExternalAdomCollapse σ)
    {V : Type} (φ : MFOLTL σ V) : OnlyAdom (collapsedTrans C φ) :=
  C.onlyAdom (trans φ.val)

theorem collapsedTrans_correct {σ : Vocabulary} (C : ExternalAdomCollapse σ)
    {V : Type} (φ : MFOLTL σ V) (M : EventSequence σ)
    (ν : V → ℝ) (t : ℝ) (ht : t ∈ M.times) :
    TemporalFormula.sat M t ν φ.val ↔
      FOFormula.sat M t (extend ν t) (collapsedTrans C φ) :=
  trans_correct_with_collapse M C φ.val ν t ht

end RV

/-! ## Semantic regression examples
Concrete truth-value checks supplement the general translation proof.
These cover empty snapshots, Time/Data overlap, nullary relations, interval
endpoints, until boundaries, sparse sampling, and nested/free-variable capture. -/

namespace RV.Regression
noncomputable section
open scoped Classical

abbrev unary : Vocabulary := ⟨Unit, inferInstance, fun _ => 1⟩
def emptyTrace : EventSequence unary where
  times := {0, 1}
  nonempty := by simp
  snapshot := fun _ _ => ∅

def overlapTrace : EventSequence unary where
  times := {0, 1}
  nonempty := by simp
  snapshot := fun t _ => if t = 0 then {fun _ => 1} else ∅

example : dataDomain emptyTrace = ∅ :=
  dataDomain_eq_empty_of_no_entries emptyTrace (by intros; rfl)
example : Time emptyTrace 1 := by simp [Time, emptyTrace]
example : ¬ Data emptyTrace 0 := by simp [Data, dataDomain, snapshotData, emptyTrace]
example : TemporalFormula.sat emptyTrace 0 (fun _ : Unit => 0)
    (.eventually (.point 1) .truth) := by
  refine ⟨1, by simp [emptyTrace], ?_, ?_⟩
  · norm_num [Interval.point, Interval.closed, Interval.Contains]
  · simp [TemporalFormula.sat, TemporalFormula.truth, ArithAtom.eval, Poly.eval]
example : ¬ TemporalFormula.sat emptyTrace 0 (fun _ : Unit => 0)
    (.exAdom .truth) := by
  simp [TemporalFormula.sat, dataDomain, snapshotData, emptyTrace, EventSequence.dataDomain]

example : dataDomain overlapTrace = {1} := by
  ext x
  simp [dataDomain, snapshotData, tupleValues, overlapTrace, unary]
example : Time overlapTrace 1 ∧ Data overlapTrace 1 ∧ ¬ Data overlapTrace 0 := by
  simp [Time, Data, dataDomain, snapshotData, tupleValues, overlapTrace, unary]
example : ¬ TemporalFormula.sat overlapTrace 0 (fun _ : Unit => 0)
    (.exAdom (.atom (.eq (.var none) (.const 0)))) := by
  simp [TemporalFormula.sat, ArithAtom.eval, Poly.eval, extend,
    EventSequence.dataDomain, dataDomain, snapshotData, tupleValues, overlapTrace, unary]
example : FOFormula.sat overlapTrace 0 (fun _ : Unit => 0)
    (.exAdom (.atom (.eq (.var none) (.const 0)))) := by
  refine ⟨0, ?_, by simp [FOFormula.sat, ArithAtom.eval, Poly.eval, extend]⟩
  exact time_mem_activeDomain overlapTrace (by simp [overlapTrace])

-- Nullary relations have truth values, but contribute no data entries.
abbrev nullary : Vocabulary := ⟨Bool, inferInstance, fun _ => 0⟩
def twoPointTrace : EventSequence nullary where
  times := {0, 1}
  nonempty := by simp
  snapshot := fun t r => if (r = false ∧ t = 0) ∨ (r = true ∧ t = 1)
    then {fun i => Fin.elim0 i} else ∅
def p : TemporalFormula nullary Unit := .rel false (fun i => Fin.elim0 i)
def q : TemporalFormula nullary Unit := .rel true (fun i => Fin.elim0 i)
example : dataDomain twoPointTrace = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨t, ht, r, a, ha, i, hi⟩ := (mem_dataDomain _ _).mp hx
  exact Fin.elim0 i
example : TemporalFormula.sat twoPointTrace 0 (fun _ : Unit => 0) p := by
  simp [p, TemporalFormula.sat, Holds, twoPointTrace]; (funext i; exact Fin.elim0 i)
example : TemporalFormula.sat twoPointTrace 0 (fun _ : Unit => 0)
    (.eventually (.point 0) p) := by
  refine ⟨0, by simp [twoPointTrace], ?_, ?_⟩
  · norm_num [Interval.point, Interval.closed, Interval.Contains]
  · simp [p, TemporalFormula.sat, Holds, twoPointTrace]; (funext i; exact Fin.elim0 i)
example : ¬ TemporalFormula.sat twoPointTrace 0 (fun _ : Unit => 0)
    (.eventually (.openClosed 0 1) p) := by
  simp [TemporalFormula.sat, twoPointTrace, Interval.openClosed,
    Interval.Contains, p, Holds]
example : TemporalFormula.sat twoPointTrace 0 (fun _ : Unit => 0)
    (.until (.point 1) p q) := by
  refine ⟨1, by simp [twoPointTrace], ?_, ?_, ?_⟩
  · norm_num [Interval.point, Interval.closed, Interval.Contains]
  · simp [q, TemporalFormula.sat, Holds, twoPointTrace]; (funext i; exact Fin.elim0 i)
  · intro v hv h0 h1
    simp only [twoPointTrace, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp [p, TemporalFormula.sat, Holds, twoPointTrace]; (funext i; exact Fin.elim0 i)
    · exact (lt_irrefl _ h1).elim
example : ¬ TemporalFormula.sat twoPointTrace 0 (fun _ : Unit => 0)
    (.until (.point 1) q q) := by
  rintro ⟨u, hu, hi, hq, hall⟩
  have hu1 : u = 1 := by
    dsimp [Interval.Contains, Interval.point, Interval.closed] at hi
    norm_num at hi
    linarith [hi.1, hi.2]
  subst u
  have hbad := hall 0 (by simp [twoPointTrace]) le_rfl (by norm_num)
  simp [q, TemporalFormula.sat, Holds, twoPointTrace] at hbad

-- A zero-delay until witness requires no left-branch satisfaction.
example : TemporalFormula.sat twoPointTrace 0 (fun _ : Unit => 0)
    (.until (.point 0) .falsity p) := by
  refine ⟨0, by simp [twoPointTrace], ?_, ?_, ?_⟩
  · norm_num [Interval.point, Interval.closed, Interval.Contains]
  · simp [p, TemporalFormula.sat, Holds, twoPointTrace]; (funext i; exact Fin.elim0 i)
  · intro v _ h0 h1
    exact (not_lt_of_ge h0 h1).elim

-- The bound data variable must survive insertion of a fresh time variable.
def captureCheck : TemporalFormula nullary Empty :=
  .ex (.conj (.atom (.eq (.var none) (.const 5)))
    (.eventually (.point 0) (.atom (.eq (.var none) (.const 5)))))
theorem captureCheck_true : TemporalFormula.sat twoPointTrace 0 Empty.elim captureCheck := by
  refine ⟨5, ?_, 0, ?_, ?_, ?_⟩
  · norm_num [TemporalFormula.sat, ArithAtom.eval, Poly.eval, extend]
  · simp [twoPointTrace]
  · norm_num [Interval.point, Interval.closed, Interval.Contains]
  · norm_num [TemporalFormula.sat, ArithAtom.eval, Poly.eval, extend]
example : FOFormula.sat twoPointTrace 0 (extend Empty.elim 0) (trans captureCheck) :=
  (trans_correct twoPointTrace captureCheck Empty.elim 0 0
    (by simp [twoPointTrace])).mp captureCheck_true

-- A free source variable remains distinct from the new current-time variable.
def freeCheck : TemporalFormula nullary Unit :=
  .eventually (.point 0) (.atom (.eq (.var ()) (.const 5)))
theorem freeCheck_true : TemporalFormula.sat twoPointTrace 0 (fun _ => 5) freeCheck := by
  refine ⟨0, by simp [twoPointTrace], ?_, ?_⟩
  · norm_num [Interval.point, Interval.closed, Interval.Contains]
  · norm_num [TemporalFormula.sat, ArithAtom.eval, Poly.eval]
example : FOFormula.sat twoPointTrace 0 (extend (fun _ : Unit => 5) 0) (trans freeCheck) :=
  (trans_correct twoPointTrace freeCheck (fun _ => 5) 0 0
    (by simp [twoPointTrace])).mp freeCheck_true

def sparseTrace : EventSequence nullary where
  times := {0, 2}
  nonempty := by simp
  snapshot := fun _ _ => ∅
example : ¬ TemporalFormula.sat sparseTrace 0 (fun _ : Unit => 0)
    (.eventually (.point 1) .truth) := by
  norm_num [TemporalFormula.sat, sparseTrace, Interval.point, Interval.closed, Interval.Contains]
example : TemporalFormula.sat sparseTrace 0 (fun _ : Unit => 0)
    (.eventually (.point 2) .truth) := by
  refine ⟨2, by simp [sparseTrace], ?_, ?_⟩
  · norm_num [Interval.point, Interval.closed, Interval.Contains]
  · simp [TemporalFormula.sat, TemporalFormula.truth, ArithAtom.eval, Poly.eval]
example : TemporalFormula.sat emptyTrace 0 (fun _ : Unit => 0)
    (TemporalFormula.allAdom .falsity) := by
  simp [TemporalFormula.allAdom, TemporalFormula.sat,
    EventSequence.dataDomain, dataDomain, snapshotData, emptyTrace]

end
end RV.Regression
