module

public import EventSequence
public import Mathlib

@[expose] public section

/-!
# Real-arithmetic FO and finite-trace temporal logic

Authored with DeepSeek Flash, with compiler corrections by the controller
and semantic review by GPT-5.6 Sol against `overleaf/main.tex`.

Binders extend the variable type with `Option`; `none` denotes the bound
variable and `some` retains free variables. FO relations are the expanded
vocabulary: timestamped original relations, Time, and Data.

`FOFormula.sat` retains an unused real parameter for a uniform evaluation
signature; FO truth depends only on the database and valuation.
-/

namespace RV

noncomputable section

/-! Arithmetic syntax: polynomial expressions with rational constants. -/

inductive Poly (V : Type) : Type where
  | var : V → Poly V
  | const : ℚ → Poly V
  | add : Poly V → Poly V → Poly V
  | sub : Poly V → Poly V → Poly V
  | mul : Poly V → Poly V → Poly V

namespace Poly

def eval {V : Type} (ν : V → ℝ) : Poly V → ℝ
  | .var x => ν x
  | .const q => (q : ℝ)
  | .add p q => eval ν p + eval ν q
  | .sub p q => eval ν p - eval ν q
  | .mul p q => eval ν p * eval ν q

def rename {V W : Type} (f : V → W) : Poly V → Poly W
  | .var x => .var (f x)
  | .const q => .const q
  | .add p q => .add (rename f p) (rename f q)
  | .sub p q => .sub (rename f p) (rename f q)
  | .mul p q => .mul (rename f p) (rename f q)

def zero {V : Type} : Poly V := .const 0

def one {V : Type} : Poly V := .const 1

def neg {V : Type} (p : Poly V) : Poly V := .sub (.const 0) p

theorem eval_rename {V W : Type} (f : V → W) (ν : W → ℝ) (p : Poly V) :
    eval ν (rename f p) = eval (fun v => ν (f v)) p := by
  induction p with
  | var x => rfl
  | const q => rfl
  | add p q ihp ihq => simp [rename, eval, ihp, ihq]
  | sub p q ihp ihq => simp [rename, eval, ihp, ihq]
  | mul p q ihp ihq => simp [rename, eval, ihp, ihq]

end Poly

/-! Arithmetic atoms: polynomial comparisons. -/

inductive ArithAtom (V : Type) : Type where
  | eq : Poly V → Poly V → ArithAtom V
  | ne : Poly V → Poly V → ArithAtom V
  | lt : Poly V → Poly V → ArithAtom V
  | le : Poly V → Poly V → ArithAtom V
  | gt : Poly V → Poly V → ArithAtom V
  | ge : Poly V → Poly V → ArithAtom V

namespace ArithAtom

def eval {V : Type} (ν : V → ℝ) : ArithAtom V → Prop
  | .eq p q => Poly.eval ν p = Poly.eval ν q
  | .ne p q => Poly.eval ν p ≠ Poly.eval ν q
  | .lt p q => Poly.eval ν p < Poly.eval ν q
  | .le p q => Poly.eval ν p ≤ Poly.eval ν q
  | .gt p q => Poly.eval ν p > Poly.eval ν q
  | .ge p q => Poly.eval ν p ≥ Poly.eval ν q

def rename {V W : Type} (f : V → W) : ArithAtom V → ArithAtom W
  | .eq p q => .eq (Poly.rename f p) (Poly.rename f q)
  | .ne p q => .ne (Poly.rename f p) (Poly.rename f q)
  | .lt p q => .lt (Poly.rename f p) (Poly.rename f q)
  | .le p q => .le (Poly.rename f p) (Poly.rename f q)
  | .gt p q => .gt (Poly.rename f p) (Poly.rename f q)
  | .ge p q => .ge (Poly.rename f p) (Poly.rename f q)

theorem eval_rename {V W : Type} (f : V → W) (ν : W → ℝ) (a : ArithAtom V) :
    eval ν (rename f a) ↔ eval (fun v => ν (f v)) a := by
  cases a with
  | eq p q => simp [rename, eval, Poly.eval_rename]
  | ne p q => simp [rename, eval, Poly.eval_rename]
  | lt p q => simp [rename, eval, Poly.eval_rename]
  | le p q => simp [rename, eval, Poly.eval_rename]
  | gt p q => simp [rename, eval, Poly.eval_rename]
  | ge p q => simp [rename, eval, Poly.eval_rename]

end ArithAtom

/-! Metric intervals with rational endpoints and possible infinite upper bound. -/

inductive Openness : Type where
  | open
  | closed
  deriving DecidableEq, Repr

inductive Upper : Type where
  | finite : ℚ → Upper
  | infinite : Upper
  deriving DecidableEq, Repr

structure Interval where
  left : ℚ
  leftOpen : Openness
  right : Upper
  rightOpen : Openness
  deriving DecidableEq, Repr

namespace Interval

def closed (a b : ℚ) : Interval :=
  { left := a, leftOpen := .closed, right := .finite b, rightOpen := .closed }

def openInterval (a b : ℚ) : Interval :=
  { left := a, leftOpen := .open, right := .finite b, rightOpen := .open }

def closedOpen (a b : ℚ) : Interval :=
  { left := a, leftOpen := .closed, right := .finite b, rightOpen := .open }

def openClosed (a b : ℚ) : Interval :=
  { left := a, leftOpen := .open, right := .finite b, rightOpen := .closed }

def point (a : ℚ) : Interval :=
  closed a a

def unbounded (a : ℚ) : Interval :=
  { left := a, leftOpen := .closed, right := .infinite, rightOpen := .open }

def unboundedOpen (a : ℚ) : Interval :=
  { left := a, leftOpen := .open, right := .infinite, rightOpen := .open }

def Contains (I : Interval) (x : ℝ) : Prop :=
  (match I.leftOpen with
    | .open => (I.left : ℝ) < x
    | .closed => (I.left : ℝ) ≤ x) ∧
  (match I.right with
    | .infinite => True
    | .finite b =>
        match I.rightOpen with
        | .open => x < (b : ℝ)
        | .closed => x ≤ (b : ℝ))

def Nonnegative (I : Interval) : Prop :=
  (0 : ℚ) ≤ I.left

def Nonempty (I : Interval) : Prop :=
  ∃ x : ℝ, I.Contains x

def WellFormed (I : Interval) : Prop :=
  I.Nonnegative ∧ I.Nonempty

end Interval

/-! Capture-safe valuations for binders over `Option V`. -/

def extend {V : Type} (ν : V → ℝ) (a : ℝ) : Option V → ℝ
  | none => a
  | some v => ν v

@[simp] theorem extend_none {V : Type} (ν : V → ℝ) (a : ℝ) :
    extend ν a none = a := rfl

@[simp] theorem extend_some {V : Type} (ν : V → ℝ) (a : ℝ) (v : V) :
    extend ν a (some v) = ν v := rfl

theorem extend_comp_optionMap {V W : Type} (f : V → W) (ν : W → ℝ) (a : ℝ) :
    (fun o : Option V => extend ν a (Option.map f o)) =
      extend (fun v : V => ν (f v)) a := by
  funext o
  cases o with
  | none => rfl
  | some v => rfl

/-! First-order syntax over the flattened, timestamped vocabulary. -/

inductive FOFormula (σ : Vocabulary) : Type → Type 1 where
  | atom {V : Type} : ArithAtom V → FOFormula σ V
  | rel {V : Type} :
      (r : σ.Rel) → V → (Fin (σ.arity r) → V) → FOFormula σ V
  | time {V : Type} : V → FOFormula σ V
  | data {V : Type} : V → FOFormula σ V
  | neg {V : Type} : FOFormula σ V → FOFormula σ V
  | conj {V : Type} : FOFormula σ V → FOFormula σ V → FOFormula σ V
  | ex {V : Type} : FOFormula σ (Option V) → FOFormula σ V
  | exAdom {V : Type} : FOFormula σ (Option V) → FOFormula σ V

namespace FOFormula

variable {σ : Vocabulary}

def rename {V W : Type} (f : V → W) : FOFormula σ V → FOFormula σ W
  | .atom a => .atom (ArithAtom.rename f a)
  | .rel r z xs => .rel r (f z) (fun i => f (xs i))
  | .time x => .time (f x)
  | .data x => .data (f x)
  | .neg φ => .neg (rename f φ)
  | .conj φ ψ => .conj (rename f φ) (rename f ψ)
  | .ex φ => .ex (rename (Option.map f) φ)
  | .exAdom φ => .exAdom (rename (Option.map f) φ)

def sat {V : Type} (M : EventSequence σ) (t : ℝ) (ν : V → ℝ) :
    FOFormula σ V → Prop
  | .atom a => ArithAtom.eval ν a
  | .rel r z xs => Holds M (ν z) r (fun i => ν (xs i))
  | .time x => ν x ∈ M.times
  | .data x => ν x ∈ M.dataDomain
  | .neg φ => ¬ sat M t ν φ
  | .conj φ ψ => sat M t ν φ ∧ sat M t ν ψ
  | .ex φ => ∃ a : ℝ, sat M t (extend ν a) φ
  | .exAdom φ => ∃ a : ℝ, a ∈ M.activeDomain ∧ sat M t (extend ν a) φ

def truth {V : Type} : FOFormula σ V :=
  .atom (.eq (.const 0) (.const 0))

def falsity {V : Type} : FOFormula σ V :=
  .atom (.lt (.const 0) (.const 0))

def or {V : Type} (φ ψ : FOFormula σ V) : FOFormula σ V :=
  .neg (.conj (.neg φ) (.neg ψ))

def imp {V : Type} (φ ψ : FOFormula σ V) : FOFormula σ V :=
  or (.neg φ) ψ

def all {V : Type} (φ : FOFormula σ (Option V)) : FOFormula σ V :=
  .neg (.ex (.neg φ))

def allAdom {V : Type} (φ : FOFormula σ (Option V)) : FOFormula σ V :=
  .neg (.exAdom (.neg φ))

def delta {V : Type} (I : Interval) (z u : V) : FOFormula σ V :=
  let d : Poly V := .sub (.var u) (.var z)
  let lower : FOFormula σ V :=
    match I.leftOpen with
    | .open => .atom (.lt (.const I.left) d)
    | .closed => .atom (.le (.const I.left) d)
  let upper : FOFormula σ V :=
    match I.right with
    | .infinite => .atom (.eq (.const 0) (.const 0))
    | .finite b =>
        match I.rightOpen with
        | .open => .atom (.lt d (.const b))
        | .closed => .atom (.le d (.const b))
  .conj lower upper

theorem sat_rename {V : Type} (M : EventSequence σ) (t : ℝ)
    (φ : FOFormula σ V) :
    ∀ {W : Type} (f : V → W) (ν : W → ℝ),
      sat M t ν (rename f φ) ↔ sat M t (fun v => ν (f v)) φ := by
  induction φ with
  | atom a =>
      intro W f ν
      simpa [rename, sat] using ArithAtom.eval_rename f ν a
  | rel r z xs =>
      intro W f ν
      simp [rename, sat]
  | time x =>
      intro W f ν
      simp [rename, sat]
  | data x =>
      intro W f ν
      simp [rename, sat]
  | neg φ ih =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · intro h hφ
        exact h ((ih (W := W) f ν).mpr hφ)
      · intro h hφ
        exact h ((ih (W := W) f ν).mp hφ)
  | conj φ ψ ihφ ihψ =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · rintro ⟨hφ, hψ⟩
        exact ⟨(ihφ (W := W) f ν).mp hφ, (ihψ (W := W) f ν).mp hψ⟩
      · rintro ⟨hφ, hψ⟩
        exact ⟨(ihφ (W := W) f ν).mpr hφ, (ihψ (W := W) f ν).mpr hψ⟩
  | ex φ ih =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have h := (ih (W := Option W) (Option.map f) (extend ν a)).mp ha
        simpa [extend_comp_optionMap] using h
      · rintro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        exact (ih (W := Option W) (Option.map f) (extend ν a)).mpr
          (by simpa [extend_comp_optionMap] using ha)
  | exAdom φ ih =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · rintro ⟨a, ha, hφ⟩
        refine ⟨a, ha, ?_⟩
        have h := (ih (W := Option W) (Option.map f) (extend ν a)).mp hφ
        simpa [extend_comp_optionMap] using h
      · rintro ⟨a, ha, hφ⟩
        refine ⟨a, ha, ?_⟩
        exact (ih (W := Option W) (Option.map f) (extend ν a)).mpr
          (by simpa [extend_comp_optionMap] using hφ)

theorem sat_all {V : Type} (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (φ : FOFormula σ (Option V)) :
    sat M t ν (all φ) ↔ ∀ a : ℝ, sat M t (extend ν a) φ := by
  classical
  unfold all
  simp only [sat]
  constructor
  · intro h a
    by_contra hφ
    exact h ⟨a, hφ⟩
  · rintro h ⟨a, hφ⟩
    exact hφ (h a)

theorem sat_allAdom {V : Type} (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (φ : FOFormula σ (Option V)) :
    sat M t ν (allAdom φ) ↔
      ∀ a : ℝ, a ∈ M.activeDomain → sat M t (extend ν a) φ := by
  classical
  unfold allAdom
  simp only [sat]
  constructor
  · intro h a ha
    by_contra hφ
    exact h ⟨a, ha, hφ⟩
  · rintro h ⟨a, ha, hφ⟩
    exact hφ (h a ha)

theorem sat_delta {V : Type} (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (I : Interval) (z u : V) :
    sat M t ν (delta I z u) ↔ I.Contains (ν u - ν z) := by
  rcases I with ⟨l, lo, r, ro⟩
  cases lo <;> cases r <;> cases ro <;>
    simp [delta, Interval.Contains, sat, ArithAtom.eval, Poly.eval]

end FOFormula

/-! Temporal syntax and semantics on finite traces. -/

inductive TemporalFormula (σ : Vocabulary) : Type → Type 1 where
  | atom {V : Type} : ArithAtom V → TemporalFormula σ V
  | rel {V : Type} :
      (r : σ.Rel) → (Fin (σ.arity r) → V) → TemporalFormula σ V
  | neg {V : Type} : TemporalFormula σ V → TemporalFormula σ V
  | conj {V : Type} :
      TemporalFormula σ V → TemporalFormula σ V → TemporalFormula σ V
  | ex {V : Type} : TemporalFormula σ (Option V) → TemporalFormula σ V
  | exAdom {V : Type} : TemporalFormula σ (Option V) → TemporalFormula σ V
  | eventually {V : Type} :
      Interval → TemporalFormula σ V → TemporalFormula σ V
  | until {V : Type} :
      Interval → TemporalFormula σ V → TemporalFormula σ V → TemporalFormula σ V

namespace TemporalFormula

variable {σ : Vocabulary}

def rename {V W : Type} (f : V → W) :
    TemporalFormula σ V → TemporalFormula σ W
  | .atom a => .atom (ArithAtom.rename f a)
  | .rel r xs => .rel r (fun i => f (xs i))
  | .neg φ => .neg (rename f φ)
  | .conj φ ψ => .conj (rename f φ) (rename f ψ)
  | .ex φ => .ex (rename (Option.map f) φ)
  | .exAdom φ => .exAdom (rename (Option.map f) φ)
  | .eventually I φ => .eventually I (rename f φ)
  | .until I φ ψ => .until I (rename f φ) (rename f ψ)

def sat {V : Type} (M : EventSequence σ) (t : ℝ) (ν : V → ℝ) :
    TemporalFormula σ V → Prop
  | .atom a => ArithAtom.eval ν a
  | .rel r xs => Holds M t r (fun i => ν (xs i))
  | .neg φ => ¬ sat M t ν φ
  | .conj φ ψ => sat M t ν φ ∧ sat M t ν ψ
  | .ex φ => ∃ a : ℝ, sat M t (extend ν a) φ
  | .exAdom φ => ∃ a : ℝ, a ∈ M.dataDomain ∧ sat M t (extend ν a) φ
  | .eventually I φ =>
      ∃ u : ℝ, u ∈ M.times ∧ I.Contains (u - t) ∧ sat M u ν φ
  | .until I φ ψ =>
      ∃ u : ℝ, u ∈ M.times ∧ I.Contains (u - t) ∧
        sat M u ν ψ ∧
        (∀ v : ℝ, v ∈ M.times → t ≤ v → v < u → sat M v ν φ)

def truth {V : Type} : TemporalFormula σ V :=
  .atom (.eq (.const 0) (.const 0))

def falsity {V : Type} : TemporalFormula σ V :=
  .atom (.lt (.const 0) (.const 0))

def or {V : Type} (φ ψ : TemporalFormula σ V) : TemporalFormula σ V :=
  .neg (.conj (.neg φ) (.neg ψ))

def imp {V : Type} (φ ψ : TemporalFormula σ V) : TemporalFormula σ V :=
  or (.neg φ) ψ

def all {V : Type} (φ : TemporalFormula σ (Option V)) : TemporalFormula σ V :=
  .neg (.ex (.neg φ))

def allAdom {V : Type} (φ : TemporalFormula σ (Option V)) : TemporalFormula σ V :=
  .neg (.exAdom (.neg φ))

theorem sat_rename {V : Type} (M : EventSequence σ) (t : ℝ)
    (φ : TemporalFormula σ V) :
    ∀ {W : Type} (f : V → W) (ν : W → ℝ),
      sat M t ν (rename f φ) ↔ sat M t (fun v => ν (f v)) φ := by
  induction φ generalizing t with
  | atom a =>
      intro W f ν
      simpa [rename, sat] using ArithAtom.eval_rename f ν a
  | rel r xs =>
      intro W f ν
      simp [rename, sat]
  | neg φ ih =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · intro h hφ
        exact h ((ih t (W := W) f ν).mpr hφ)
      · intro h hφ
        exact h ((ih t (W := W) f ν).mp hφ)
  | conj φ ψ ihφ ihψ =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · rintro ⟨hφ, hψ⟩
        exact ⟨(ihφ t (W := W) f ν).mp hφ, (ihψ t (W := W) f ν).mp hψ⟩
      · rintro ⟨hφ, hψ⟩
        exact ⟨(ihφ t (W := W) f ν).mpr hφ, (ihψ t (W := W) f ν).mpr hψ⟩
  | ex φ ih =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have h := (ih t (W := Option W) (Option.map f) (extend ν a)).mp ha
        simpa [extend_comp_optionMap] using h
      · rintro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        exact (ih t (W := Option W) (Option.map f) (extend ν a)).mpr
          (by simpa [extend_comp_optionMap] using ha)
  | exAdom φ ih =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · rintro ⟨a, ha, hφ⟩
        refine ⟨a, ha, ?_⟩
        have h := (ih t (W := Option W) (Option.map f) (extend ν a)).mp hφ
        simpa [extend_comp_optionMap] using h
      · rintro ⟨a, ha, hφ⟩
        refine ⟨a, ha, ?_⟩
        exact (ih t (W := Option W) (Option.map f) (extend ν a)).mpr
          (by simpa [extend_comp_optionMap] using hφ)
  | eventually I φ ih =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · rintro ⟨u, hu, hI, hφ⟩
        exact ⟨u, hu, hI, (ih u (W := W) f ν).mp hφ⟩
      · rintro ⟨u, hu, hI, hφ⟩
        exact ⟨u, hu, hI, (ih u (W := W) f ν).mpr hφ⟩
  | «until» I φ ψ ihφ ihψ =>
      intro W f ν
      simp only [rename, sat]
      constructor
      · rintro ⟨u, hu, hI, hψ, hφ⟩
        refine ⟨u, hu, hI, (ihψ u (W := W) f ν).mp hψ, ?_⟩
        intro v hv htv hvu
        exact (ihφ v (W := W) f ν).mp (hφ v hv htv hvu)
      · rintro ⟨u, hu, hI, hψ, hφ⟩
        refine ⟨u, hu, hI, (ihψ u (W := W) f ν).mpr hψ, ?_⟩
        intro v hv htv hvu
        exact (ihφ v (W := W) f ν).mpr (hφ v hv htv hvu)

theorem sat_all {V : Type} (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (φ : TemporalFormula σ (Option V)) :
    sat M t ν (all φ) ↔ ∀ a : ℝ, sat M t (extend ν a) φ := by
  classical
  unfold all
  simp only [sat]
  constructor
  · intro h a
    by_contra hφ
    exact h ⟨a, hφ⟩
  · rintro h ⟨a, hφ⟩
    exact hφ (h a)

theorem sat_allAdom {V : Type} (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (φ : TemporalFormula σ (Option V)) :
    sat M t ν (allAdom φ) ↔
      ∀ a : ℝ, a ∈ M.dataDomain → sat M t (extend ν a) φ := by
  classical
  unfold allAdom
  simp only [sat]
  constructor
  · intro h a ha
    by_contra hφ
    exact h ⟨a, ha, hφ⟩
  · rintro h ⟨a, ha, hφ⟩
    exact hφ (h a ha)

end TemporalFormula

end

end RV

namespace RV

/-! ## Well-formed temporal formulas and the MFOLTL subtype -/

namespace TemporalFormula

def WellFormed {σ : Vocabulary} {V : Type} : TemporalFormula σ V → Prop
  | .atom _ => True
  | .rel _ _ => True
  | .neg φ => WellFormed φ
  | .conj φ ψ => WellFormed φ ∧ WellFormed ψ
  | .ex φ => WellFormed φ
  | .exAdom φ => WellFormed φ
  | .eventually I φ => I.WellFormed ∧ WellFormed φ
  | .until I φ ψ => I.WellFormed ∧ WellFormed φ ∧ WellFormed ψ

end TemporalFormula

abbrev MFOLTL (σ : Vocabulary) (V : Type) :=
  { φ : TemporalFormula σ V // φ.WellFormed }

/-! ## Interval well-formedness consequences -/

namespace Interval

theorem nonnegative_of_contains_of_wellFormed
    (I : Interval) (hI : I.WellFormed) {x : ℝ} (hx : I.Contains x) :
    0 ≤ x := by
  rcases I with ⟨l, lo, r, ro⟩
  rw [Interval.WellFormed] at hI
  rcases hI with ⟨hleft, _⟩
  have hleft' : (0 : ℚ) ≤ l := by
    simpa [Interval.Nonnegative] using hleft
  have hleftR : (0 : ℝ) ≤ (l : ℝ) := by
    exact_mod_cast hleft'
  cases lo with
  | «open» =>
      simp [Interval.Contains] at hx
      exact le_trans hleftR (le_of_lt hx.1)
  | closed =>
      simp [Interval.Contains] at hx
      exact le_trans hleftR hx.1

theorem point_zero_wellFormed :
    (Interval.point (0 : ℚ)).WellFormed := by
  rw [Interval.WellFormed]
  constructor
  · simp [Interval.Nonnegative, Interval.point, Interval.closed]
  · rw [Interval.Nonempty]
    refine ⟨0, ?_⟩
    simp [Interval.Contains, Interval.point, Interval.closed]

theorem openInterval_zero_zero_not_wellFormed :
    ¬ (Interval.openInterval (0 : ℚ) (0 : ℚ)).WellFormed := by
  intro h
  rw [Interval.WellFormed] at h
  rcases h with ⟨_, hne⟩
  rw [Interval.Nonempty] at hne
  rcases hne with ⟨x, hx⟩
  simp [Interval.Contains, Interval.openInterval] at hx
  linarith

end Interval

/-! ## Syntactic LRA fragment inside the raw polynomial syntax -/

namespace Poly

def IsConstant {V : Type} : Poly V → Prop
  | .var _ => False
  | .const _ => True
  | .add p q => IsConstant p ∧ IsConstant q
  | .sub p q => IsConstant p ∧ IsConstant q
  | .mul p q => IsConstant p ∧ IsConstant q

def IsAffine {V : Type} : Poly V → Prop
  | .var _ => True
  | .const _ => True
  | .add p q => IsAffine p ∧ IsAffine q
  | .sub p q => IsAffine p ∧ IsAffine q
  | .mul p q => (IsConstant p ∧ IsAffine q) ∨ (IsConstant q ∧ IsAffine p)

end Poly

namespace ArithAtom

def IsLRA {V : Type} : ArithAtom V → Prop
  | .eq p q => p.IsAffine ∧ q.IsAffine
  | .ne p q => p.IsAffine ∧ q.IsAffine
  | .lt p q => p.IsAffine ∧ q.IsAffine
  | .le p q => p.IsAffine ∧ q.IsAffine
  | .gt p q => p.IsAffine ∧ q.IsAffine
  | .ge p q => p.IsAffine ∧ q.IsAffine

end ArithAtom

/-! ## Affine grammar for LRA and its embedding into `Poly` -/

inductive Affine (V : Type) : Type where
  | var : V → Affine V
  | const : ℚ → Affine V
  | add : Affine V → Affine V → Affine V
  | sub : Affine V → Affine V → Affine V
  | smul : ℚ → Affine V → Affine V

namespace Affine

def toPoly {V : Type} : Affine V → Poly V
  | .var x => .var x
  | .const q => .const q
  | .add p q => .add (toPoly p) (toPoly q)
  | .sub p q => .sub (toPoly p) (toPoly q)
  | .smul c p => .mul (.const c) (toPoly p)

def eval {V : Type} (ν : V → ℝ) : Affine V → ℝ
  | .var x => ν x
  | .const q => (q : ℝ)
  | .add p q => eval ν p + eval ν q
  | .sub p q => eval ν p - eval ν q
  | .smul c p => (c : ℝ) * eval ν p

theorem eval_toPoly {V : Type} (ν : V → ℝ) (a : Affine V) :
    Poly.eval ν (toPoly a) = eval ν a := by
  induction a with
  | var x => rfl
  | const q => rfl
  | add p q ihp ihq => simp [toPoly, eval, Poly.eval, ihp, ihq]
  | sub p q ihp ihq => simp [toPoly, eval, Poly.eval, ihp, ihq]
  | smul c p ih => simp [toPoly, eval, Poly.eval, ih]

theorem toPoly_isAffine {V : Type} (a : Affine V) :
    (toPoly a).IsAffine := by
  induction a with
  | var x => simp [toPoly, Poly.IsAffine]
  | const q => simp [toPoly, Poly.IsAffine]
  | add p q ihp ihq => simp [toPoly, Poly.IsAffine, ihp, ihq]
  | sub p q ihp ihq => simp [toPoly, Poly.IsAffine, ihp, ihq]
  | smul c p ih => simp [toPoly, Poly.IsAffine, Poly.IsConstant, ih]

end Affine

end RV

namespace RV

/-! `Interval.rightOpen` is ignored by `Interval.Contains` when
`right = .infinite`. It is redundant syntax kept for a uniform representation;
`Interval.WellFormed` intentionally does not mention it. -/

namespace TemporalFormula

theorem wellFormed_rename {σ : Vocabulary} {V : Type}
    (φ : TemporalFormula σ V) :
    ∀ {W : Type} (f : V → W),
      φ.WellFormed → (φ.rename f).WellFormed := by
  induction φ with
  | atom a =>
      intro W f _
      simp [TemporalFormula.rename, TemporalFormula.WellFormed]
  | rel r xs =>
      intro W f _
      simp [TemporalFormula.rename, TemporalFormula.WellFormed]
  | neg φ ih =>
      intro W f h
      have hφ : φ.WellFormed := by
        simpa [TemporalFormula.WellFormed] using h
      simpa [TemporalFormula.rename, TemporalFormula.WellFormed] using ih f hφ
  | conj φ ψ ihφ ihψ =>
      intro W f h
      have h' : φ.WellFormed ∧ ψ.WellFormed := by
        simpa [TemporalFormula.WellFormed] using h
      rcases h' with ⟨hφ, hψ⟩
      simp only [TemporalFormula.rename, TemporalFormula.WellFormed]
      exact ⟨ihφ f hφ, ihψ f hψ⟩
  | ex φ ih =>
      intro W f h
      have hφ : φ.WellFormed := by
        simpa [TemporalFormula.WellFormed] using h
      simpa [TemporalFormula.rename, TemporalFormula.WellFormed] using
        ih (Option.map f) hφ
  | exAdom φ ih =>
      intro W f h
      have hφ : φ.WellFormed := by
        simpa [TemporalFormula.WellFormed] using h
      simpa [TemporalFormula.rename, TemporalFormula.WellFormed] using
        ih (Option.map f) hφ
  | eventually I φ ih =>
      intro W f h
      have h' : I.WellFormed ∧ φ.WellFormed := by
        simpa [TemporalFormula.WellFormed] using h
      rcases h' with ⟨hI, hφ⟩
      simp only [TemporalFormula.rename, TemporalFormula.WellFormed]
      exact ⟨hI, ih f hφ⟩
  | «until» I φ ψ ihφ ihψ =>
      intro W f h
      have h' : I.WellFormed ∧ φ.WellFormed ∧ ψ.WellFormed := by
        simpa [TemporalFormula.WellFormed] using h
      rcases h' with ⟨hI, hφ, hψ⟩
      simp only [TemporalFormula.rename, TemporalFormula.WellFormed]
      exact ⟨hI, ihφ f hφ, ihψ f hψ⟩

end TemporalFormula


end RV

namespace RV.FOFormula

/-- FO relational atoms interpret the materialized finite relation R′.
The head/tail presentation of a relation atom is equivalent to its tuple. -/
theorem sat_rel_flattened {σ : RV.Vocabulary} {V : Type}
    (M : RV.EventSequence σ) (s : ℝ) (ν : V → ℝ) (r : σ.Rel)
    (z : V) (xs : Fin (σ.arity r) → V) :
    sat M s ν (.rel r z xs) ↔
      RV.flattenedHolds M r (RV.flattenTuple (ν z) (fun i => ν (xs i))) :=
  (RV.flattenedHolds_flattenTuple_iff M (ν z) r (fun i => ν (xs i))).symm

end RV.FOFormula
