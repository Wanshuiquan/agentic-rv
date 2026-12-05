module

public import EventSequence
public import Logic
public import Mathlib

@[expose] public section

namespace CRV

open RV

/-! ## Parallel cost algebra (`work`, `span`) -/

/-- Explicit sequential work and parallel span (depth) cost model. -/
structure Cost where
  work : Nat
  span : Nat
  deriving DecidableEq, Repr

namespace Cost

def zero : Cost := ⟨0, 0⟩

def step (w s : Nat := 1) : Cost := ⟨w, s⟩

def seq (c₁ c₂ : Cost) : Cost :=
  ⟨c₁.work + c₂.work, c₁.span + c₂.span⟩

def par (c₁ c₂ : Cost) : Cost :=
  ⟨c₁.work + c₂.work, max c₁.span c₂.span⟩

@[simp] theorem zero_work : zero.work = 0 := rfl
@[simp] theorem zero_span : zero.span = 0 := rfl
@[simp] theorem step_work (w s : Nat) : (step w s).work = w := rfl
@[simp] theorem step_span (w s : Nat) : (step w s).span = s := rfl
@[simp] theorem seq_work (c₁ c₂ : Cost) : (seq c₁ c₂).work = c₁.work + c₂.work := rfl
@[simp] theorem seq_span (c₁ c₂ : Cost) : (seq c₁ c₂).span = c₁.span + c₂.span := rfl
@[simp] theorem par_work (c₁ c₂ : Cost) : (par c₁ c₂).work = c₁.work + c₂.work := rfl
@[simp] theorem par_span (c₁ c₂ : Cost) : (par c₁ c₂).span = max c₁.span c₂.span := rfl

end Cost

/-! ## Computable rational interval checks -/

def lowerOkQ (I : RV.Interval) (d : ℚ) : Bool :=
  match I.leftOpen with
  | .open => decide (I.left < d)
  | .closed => decide (I.left ≤ d)

def upperOkQ (I : RV.Interval) (d : ℚ) : Bool :=
  match I.right with
  | .infinite => true
  | .finite b =>
      match I.rightOpen with
      | .open => decide (d < b)
      | .closed => decide (d ≤ b)

def containsQ (I : RV.Interval) (d : ℚ) : Bool :=
  lowerOkQ I d && upperOkQ I d

/-! ## Two-sided extended MFOLTL syntax -/

/-- Two-sided Metric First-Order Linear Temporal Logic over `Option V` binders,
preserving all constructs from `RV.TemporalFormula` and adding past operators
`prev`, `once`, `since`, next-step `next`, explicit `disj`, and global index `tp`. -/
inductive CoreFormula (σ : RV.Vocabulary) : Type → Type 1 where
  | atom {V : Type} : ArithAtom V → CoreFormula σ V
  | rel {V : Type} : (r : σ.Rel) → (Fin (σ.arity r) → V) → CoreFormula σ V
  | tp {V : Type} : V → CoreFormula σ V
  | neg {V : Type} : CoreFormula σ V → CoreFormula σ V
  | conj {V : Type} : CoreFormula σ V → CoreFormula σ V → CoreFormula σ V
  | disj {V : Type} : CoreFormula σ V → CoreFormula σ V → CoreFormula σ V
  | prev {V : Type} : Interval → CoreFormula σ V → CoreFormula σ V
  | once {V : Type} : Interval → CoreFormula σ V → CoreFormula σ V
  | since {V : Type} : Interval → CoreFormula σ V → CoreFormula σ V → CoreFormula σ V
  | next {V : Type} : Interval → CoreFormula σ V → CoreFormula σ V
  | eventually {V : Type} : Interval → CoreFormula σ V → CoreFormula σ V
  | until {V : Type} : Interval → CoreFormula σ V → CoreFormula σ V → CoreFormula σ V
  | exAdom {V : Type} : CoreFormula σ (Option V) → CoreFormula σ V
  | exR {V : Type} : CoreFormula σ (Option V) → CoreFormula σ V

namespace CoreFormula

def AllWellFormed {σ : Vocabulary} {V : Type} : CoreFormula σ V → Prop
  | .atom _ => True
  | .rel _ _ => True
  | .tp _ => True
  | .neg φ => AllWellFormed φ
  | .conj φ ψ => AllWellFormed φ ∧ AllWellFormed ψ
  | .disj φ ψ => AllWellFormed φ ∧ AllWellFormed ψ
  | .prev I φ => I.WellFormed ∧ AllWellFormed φ
  | .once I φ => I.WellFormed ∧ AllWellFormed φ
  | .since I φ ψ => I.WellFormed ∧ AllWellFormed φ ∧ AllWellFormed ψ
  | .next I φ => I.WellFormed ∧ AllWellFormed φ
  | .eventually I φ => I.WellFormed ∧ AllWellFormed φ
  | .until I φ ψ => I.WellFormed ∧ AllWellFormed φ ∧ AllWellFormed ψ
  | .exAdom φ => AllWellFormed φ
  | .exR φ => AllWellFormed φ

/-- Syntactic past-only fragment: excludes all future operators `next`,
`eventually`, and `until`, even when the interval is `[0, 0]`. -/
def PastOnly {σ : Vocabulary} {V : Type} : CoreFormula σ V → Bool
  | .atom _ => true
  | .rel _ _ => true
  | .tp _ => true
  | .neg φ => PastOnly φ
  | .conj φ ψ => PastOnly φ && PastOnly ψ
  | .disj φ ψ => PastOnly φ && PastOnly ψ
  | .prev _ φ => PastOnly φ
  | .once _ φ => PastOnly φ
  | .since _ φ ψ => PastOnly φ && PastOnly ψ
  | .next _ _ => false
  | .eventually _ _ => false
  | .until _ _ _ => false
  | .exAdom φ => PastOnly φ
  | .exR φ => PastOnly φ

def rename {σ : Vocabulary} {V W : Type} (f : V → W) :
    CoreFormula σ V → CoreFormula σ W
  | .atom a => .atom (ArithAtom.rename f a)
  | .rel r xs => .rel r (fun i => f (xs i))
  | .tp v => .tp (f v)
  | .neg φ => .neg (rename f φ)
  | .conj φ ψ => .conj (rename f φ) (rename f ψ)
  | .disj φ ψ => .disj (rename f φ) (rename f ψ)
  | .prev I φ => .prev I (rename f φ)
  | .once I φ => .once I (rename f φ)
  | .since I φ ψ => .since I (rename f φ) (rename f ψ)
  | .next I φ => .next I (rename f φ)
  | .eventually I φ => .eventually I (rename f φ)
  | .until I φ ψ => .until I (rename f φ) (rename f ψ)
  | .exAdom φ => .exAdom (rename (Option.map f) φ)
  | .exR φ => .exR (rename (Option.map f) φ)

end CoreFormula

noncomputable section

open scoped Classical

/-! ## Interval lower/upper boundary predicates and monotonicity -/

def Interval.lowerOk (I : RV.Interval) (d : ℝ) : Prop :=
  match I.leftOpen with
  | .open => (I.left : ℝ) < d
  | .closed => (I.left : ℝ) ≤ d

def Interval.upperOk (I : RV.Interval) (d : ℝ) : Prop :=
  match I.right with
  | .infinite => True
  | .finite b =>
      match I.rightOpen with
      | .open => d < (b : ℝ)
      | .closed => d ≤ (b : ℝ)

theorem contains_iff_lowerOk_and_upperOk (I : RV.Interval) (d : ℝ) :
    I.Contains d ↔ Interval.lowerOk I d ∧ Interval.upperOk I d := by
  rfl

theorem lowerOkQ_iff (I : RV.Interval) (d : ℚ) :
    lowerOkQ I d = true ↔ Interval.lowerOk I (d : ℝ) := by
  unfold lowerOkQ Interval.lowerOk
  cases I.leftOpen <;> simp

theorem upperOkQ_iff (I : RV.Interval) (d : ℚ) :
    upperOkQ I d = true ↔ Interval.upperOk I (d : ℝ) := by
  unfold upperOkQ Interval.upperOk
  cases h : I.right with
  | infinite => simp
  | finite b =>
      cases I.rightOpen <;> simp

theorem containsQ_iff (I : RV.Interval) (d : ℚ) :
    containsQ I d = true ↔ I.Contains (d : ℝ) := by
  simp [containsQ, contains_iff_lowerOk_and_upperOk, lowerOkQ_iff, upperOkQ_iff]

theorem lowerOk_mono (I : RV.Interval) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂)
    (h : Interval.lowerOk I d₁) : Interval.lowerOk I d₂ := by
  unfold Interval.lowerOk at h ⊢
  cases hlo : I.leftOpen <;> simp [hlo] at h ⊢
  · exact lt_of_lt_of_le h hd
  · exact le_trans h hd

theorem upperOk_anti (I : RV.Interval) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂)
    (h : Interval.upperOk I d₂) : Interval.upperOk I d₁ := by
  unfold Interval.upperOk at h ⊢
  cases hR : I.right with
  | infinite => simp [hR]
  | finite b =>
      cases hro : I.rightOpen <;> simp [hR, hro] at h ⊢
      · exact lt_of_le_of_lt hd h
      · exact le_trans hd h

/-! ## Indexed monotone finite trace (`IndexedTrace`) -/

/-- A nonempty finite trace indexed by discrete timepoint positions `Fin len`,
carrying monotone non-decreasing rational timestamps `ts` and a global starting
index `baseIdx` (used to preserve `tp` coordinates across horizon slicing). -/
structure IndexedTrace (σ : RV.Vocabulary) where
  len : Nat
  nonempty : 0 < len
  baseIdx : Nat := 0
  ts : Fin len → ℚ
  mono : Monotone ts
  snapshot : Fin len → (r : σ.Rel) → Finset (Fin (σ.arity r) → ℝ)

namespace IndexedTrace

def snapshotData {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len) : Finset ℝ :=
  (Finset.univ : Finset σ.Rel).biUnion (fun r =>
    (τ.snapshot i r).biUnion (fun a => tupleValues r a))

@[simp] theorem mem_snapshotData {σ : Vocabulary} (τ : IndexedTrace σ)
    (i : Fin τ.len) (x : ℝ) :
    x ∈ τ.snapshotData i ↔
      ∃ r : σ.Rel, ∃ a ∈ τ.snapshot i r, ∃ k : Fin (σ.arity r), a k = x := by
  simp [snapshotData]

def dataDomain {σ : Vocabulary} (τ : IndexedTrace σ) : Finset ℝ :=
  Finset.univ.biUnion (fun i => τ.snapshotData i)

@[simp] theorem mem_dataDomain {σ : Vocabulary} (τ : IndexedTrace σ) (x : ℝ) :
    x ∈ τ.dataDomain ↔
      ∃ i : Fin τ.len, ∃ r : σ.Rel, ∃ a ∈ τ.snapshot i r, ∃ k : Fin (σ.arity r), a k = x := by
  simp [dataDomain]

def timesSet {σ : Vocabulary} (τ : IndexedTrace σ) : Finset ℝ :=
  Finset.univ.image (fun i => (τ.ts i : ℝ))

def activeDomain {σ : Vocabulary} (τ : IndexedTrace σ) : Finset ℝ :=
  τ.timesSet ∪ τ.dataDomain

def Holds {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len) (r : σ.Rel)
    (tuple : Fin (σ.arity r) → ℝ) : Prop :=
  tuple ∈ τ.snapshot i r

@[simp] theorem holds_iff {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (r : σ.Rel) (tuple : Fin (σ.arity r) → ℝ) :
    τ.Holds i r tuple ↔ tuple ∈ τ.snapshot i r :=
  Iff.rfl

end IndexedTrace

/-! ## Satisfaction semantics on `IndexedTrace` -/

namespace CoreFormula

def sat {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ) (i : Fin τ.len)
    (ν : V → ℝ) : CoreFormula σ V → Prop
  | .atom a => ArithAtom.eval ν a
  | .rel r xs => τ.Holds i r (fun k => ν (xs k))
  | .tp v => ((τ.baseIdx + i.val : Nat) : ℝ) = ν v
  | .neg φ => ¬ sat τ i ν φ
  | .conj φ ψ => sat τ i ν φ ∧ sat τ i ν ψ
  | .disj φ ψ => sat τ i ν φ ∨ sat τ i ν ψ
  | .prev I φ =>
      ∃ _h : 0 < i.val,
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ sat τ j ν φ
  | .once I φ =>
      ∃ j : Fin τ.len, j ≤ i ∧
        I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ sat τ j ν φ
  | .since I φ ψ =>
      ∃ j : Fin τ.len, j ≤ i ∧
        I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ sat τ j ν ψ ∧
        ∀ k : Fin τ.len, j < k → k ≤ i → sat τ k ν φ
  | .next I φ =>
      ∃ h : i.val + 1 < τ.len,
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ sat τ j ν φ
  | .eventually I φ =>
      ∃ j : Fin τ.len, i ≤ j ∧
        I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ sat τ j ν φ
  | .until I φ ψ =>
      ∃ j : Fin τ.len, i ≤ j ∧
        I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ sat τ j ν ψ ∧
        ∀ k : Fin τ.len, i ≤ k → k < j → sat τ k ν φ
  | .exAdom φ => ∃ a : ℝ, a ∈ τ.dataDomain ∧ sat τ i (extend ν a) φ
  | .exR φ => ∃ a : ℝ, sat τ i (extend ν a) φ

end CoreFormula

end

end CRV
