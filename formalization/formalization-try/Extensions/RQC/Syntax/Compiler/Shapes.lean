module

public import Extensions.RQC.Syntax.Compiler.Base
public import Extensions.RQC.UniformCandidates

@[expose] public section

/-!
# Closed formulas for fixed candidate shapes

Each root template carries finitely many active-domain slots. These definitions
compile the normalized matrix at a fixed zero/root/offset/midpoint label and
then close those slots with active-domain binders.
-/

namespace RV.Extensions.RQC.Syntax.Compiler

noncomputable section

open Arithmetic

variable {σ : Vocabulary}

/-- Initial erasure without named slots, used by the zero candidate. -/
def zeroErasure (V : Type) : Erasure (Option V) V where
  target := Syntax.distinguished V
  project
    | none, h => by simp [Syntax.distinguished] at h
    | some v, _ => v

@[simp] theorem zeroErasure_sourceVal {V : Type} (ν : V → ℝ) (y : ℝ) :
    (zeroErasure V).sourceVal ν y = extend ν y := by
  funext x
  cases x with
  | none => simp [zeroErasure, Erasure.sourceVal, Syntax.distinguished]
  | some v => simp [zeroErasure, Erasure.sourceVal, Syntax.distinguished]

def zeroCandidateFormula {V : Type} (ψ : FOFormula σ (Option V)) :
    FOFormula σ V :=
  compileZero (zeroErasure V) ψ

theorem zeroCandidateFormula_onlyAdom {V : Type}
    {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) : OnlyAdom (zeroCandidateFormula ψ) :=
  compileZero_onlyAdom (zeroErasure V) hψ hdb

theorem sat_zeroCandidateFormula {V : Type} (M : EventSequence σ)
    (ν : V → ℝ) {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) :
    FOFormula.sat M 0 ν (zeroCandidateFormula ψ) ↔
      FOFormula.sat M 0 (extend ν 0) ψ := by
  simpa only [zeroCandidateFormula, zeroErasure_sourceVal] using
    compileZero_sat (zeroErasure V) hψ hdb M ν

/-- The one-root compiler context associated with one template and root index. -/
def templateOneContext {V : Type} (t : ObservationTemplate (Option V))
    (j : Nat) : OneGraphContext σ (Option V) (Fin t.slots ⊕ V) where
  erase := initialErasure (Fin t.slots) V
  graph := t.rootFormula j
  pureGraph := Arithmetic.pure_isDefaultJthRoot t.rootPolynomial j

def oneCandidateFormula (hQE : PureRealQEStatement σ) (mode : OneRootMode)
    {V : Type} (ψ : FOFormula σ (Option V))
    (t : ObservationTemplate (Option V)) (j : Nat) : FOFormula σ V :=
  bindActiveSlots t.slots
    (compileOneGraph hQE mode (templateOneContext (σ := σ) t j) ψ)

theorem oneCandidateFormula_onlyAdom (hQE : PureRealQEStatement σ)
    (mode : OneRootMode) {V : Type} {ψ : FOFormula σ (Option V)}
    (hψ : OnlyAdom ψ) (hdb : Syntax.NoTargetDB ψ)
    (t : ObservationTemplate (Option V)) (j : Nat) :
    OnlyAdom (oneCandidateFormula hQE mode ψ t j) := by
  apply bindActiveSlots_onlyAdom
  exact compileOneGraph_onlyAdom hQE mode (templateOneContext (σ := σ) t j) hψ hdb

theorem templateRoot_unique {V : Type} (M : EventSequence σ)
    (ν : V → ℝ) (t : ObservationTemplate (Option V))
    (a : Fin t.slots → ℝ) (j : Nat) :
    ∃! r, FOFormula.sat M 0 (extend (Sum.elim a ν) r) (t.rootFormula j) := by
  exact Arithmetic.existsUnique_sat_isDefaultJthRoot M 0 (Sum.elim a ν)
    t.rootPolynomial j

theorem sat_oneCandidateFormula (hQE : PureRealQEStatement σ)
    (mode : OneRootMode) {V : Type} (M : EventSequence σ) (ν : V → ℝ)
    {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) (t : ObservationTemplate (Option V)) (j : Nat) :
    FOFormula.sat M 0 ν (oneCandidateFormula hQE mode ψ t j) ↔
      ∃ a : Fin t.slots → ℝ, (∀ i, a i ∈ M.activeDomain) ∧
        ∃ r, FOFormula.sat M 0 (extend (Sum.elim a ν) r) (t.rootFormula j) ∧
          FOFormula.sat M 0 (extend ν (mode.value r)) ψ := by
  unfold oneCandidateFormula
  rw [sat_bindActiveSlots]
  constructor
  · rintro ⟨a, ha, hcompiled⟩
    obtain ⟨r, hr, hrUnique⟩ := templateRoot_unique M ν t a j
    refine ⟨a, ha, r, hr, ?_⟩
    have hvalid : OneGraphValidAt mode M (templateOneContext (σ := σ) t j)
        (Sum.elim a ν) (mode.value r) :=
      ⟨r, rfl, ⟨r, hr, hrUnique⟩, hr⟩
    have hs := (compileOneGraph_sat hQE mode
      (templateOneContext (σ := σ) t j) hψ hdb M (Sum.elim a ν)
      (mode.value r) hvalid).mp hcompiled
    change FOFormula.sat M 0
      ((initialErasure (Fin t.slots) V).sourceVal (Sum.elim a ν) (mode.value r)) ψ at hs
    rw [initial_sourceVal] at hs
    exact hs
  · rintro ⟨a, ha, r, hr, hψr⟩
    refine ⟨a, ha, ?_⟩
    have huniq := templateRoot_unique M ν t a j
    have hvalid : OneGraphValidAt mode M (templateOneContext (σ := σ) t j)
        (Sum.elim a ν) (mode.value r) := ⟨r, rfl, huniq, hr⟩
    apply (compileOneGraph_sat hQE mode
      (templateOneContext (σ := σ) t j) hψ hdb M (Sum.elim a ν)
      (mode.value r) hvalid).mpr
    change FOFormula.sat M 0
      ((initialErasure (Fin t.slots) V).sourceVal (Sum.elim a ν) (mode.value r)) ψ
    rw [initial_sourceVal]
    exact hψr

/-- Embed the left slot block into a concatenated block. -/
def leftSlots {V : Type} (n m : Nat) : Fin n ⊕ V → Fin (n + m) ⊕ V
  | .inl i => .inl (Fin.castAdd m i)
  | .inr v => .inr v

/-- Embed the right slot block into a concatenated block. -/
def rightSlots {V : Type} (n m : Nat) : Fin m ⊕ V → Fin (n + m) ⊕ V
  | .inl i => .inl (Fin.natAdd n i)
  | .inr v => .inr v

def templateTwoContext {V : Type}
    (t u : ObservationTemplate (Option V)) (j k : Nat) :
    TwoGraphContext σ (Option V) (Fin (t.slots + u.slots) ⊕ V) where
  erase := initialErasure (Fin (t.slots + u.slots)) V
  leftGraph := (t.rootFormula j).rename (Option.map (leftSlots t.slots u.slots))
  rightGraph := (u.rootFormula k).rename (Option.map (rightSlots t.slots u.slots))
  pureLeft := (Arithmetic.pure_isDefaultJthRoot t.rootPolynomial j).rename _
  pureRight := (Arithmetic.pure_isDefaultJthRoot u.rootPolynomial k).rename _

def midpointCandidateFormula (hQE : PureRealQEStatement σ)
    {V : Type} (ψ : FOFormula σ (Option V))
    (t u : ObservationTemplate (Option V)) (j k : Nat) : FOFormula σ V :=
  bindActiveSlots (t.slots + u.slots)
    (compileTwoGraph hQE (templateTwoContext (σ := σ) t u j k) ψ)

theorem midpointCandidateFormula_onlyAdom (hQE : PureRealQEStatement σ)
    {V : Type} {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) (t u : ObservationTemplate (Option V))
    (j k : Nat) : OnlyAdom (midpointCandidateFormula hQE ψ t u j k) := by
  apply bindActiveSlots_onlyAdom
  exact compileTwoGraph_onlyAdom hQE (templateTwoContext (σ := σ) t u j k) hψ hdb

def leftPart {n m : Nat} (a : Fin (n + m) → ℝ) : Fin n → ℝ :=
  fun i => a (Fin.castAdd m i)

def rightPart {n m : Nat} (a : Fin (n + m) → ℝ) : Fin m → ℝ :=
  fun i => a (Fin.natAdd n i)

theorem leftSlots_valuation {V : Type} (n m : Nat)
    (a : Fin (n + m) → ℝ) (ν : V → ℝ) :
    (Sum.elim a ν) ∘ leftSlots (V := V) n m = Sum.elim (leftPart a) ν := by
  funext x
  cases x <;> rfl

theorem rightSlots_valuation {V : Type} (n m : Nat)
    (a : Fin (n + m) → ℝ) (ν : V → ℝ) :
    (Sum.elim a ν) ∘ rightSlots (V := V) n m = Sum.elim (rightPart a) ν := by
  funext x
  cases x <;> rfl

theorem leftPart_active {n m : Nat} {A : Finset ℝ}
    (a : Fin (n + m) → ℝ) (ha : ∀ i, a i ∈ A) :
    ∀ i, leftPart a i ∈ A := fun i => ha (Fin.castAdd m i)

theorem rightPart_active {n m : Nat} {A : Finset ℝ}
    (a : Fin (n + m) → ℝ) (ha : ∀ i, a i ∈ A) :
    ∀ i, rightPart a i ∈ A := fun i => ha (Fin.natAdd n i)

theorem templateLeft_unique {V : Type} (M : EventSequence σ)
    (ν : V → ℝ) (t u : ObservationTemplate (Option V))
    (a : Fin (t.slots + u.slots) → ℝ) (j : Nat) :
    ∃! r, FOFormula.sat M 0 (extend (Sum.elim a ν) r)
      ((t.rootFormula j).rename (Option.map (leftSlots t.slots u.slots))) := by
  rw [Arithmetic.existsUnique_sat_parameterRename]
  rw [leftSlots_valuation]
  exact templateRoot_unique M ν t (leftPart a) j

theorem templateRight_unique {V : Type} (M : EventSequence σ)
    (ν : V → ℝ) (t u : ObservationTemplate (Option V))
    (a : Fin (t.slots + u.slots) → ℝ) (k : Nat) :
    ∃! r, FOFormula.sat M 0 (extend (Sum.elim a ν) r)
      ((u.rootFormula k).rename (Option.map (rightSlots t.slots u.slots))) := by
  rw [Arithmetic.existsUnique_sat_parameterRename]
  rw [rightSlots_valuation]
  exact templateRoot_unique M ν u (rightPart a) k

theorem sat_midpointCandidateFormula (hQE : PureRealQEStatement σ)
    {V : Type} (M : EventSequence σ) (ν : V → ℝ)
    {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) (t u : ObservationTemplate (Option V))
    (j k : Nat) :
    FOFormula.sat M 0 ν (midpointCandidateFormula hQE ψ t u j k) ↔
      ∃ a : Fin (t.slots + u.slots) → ℝ,
        (∀ i, a i ∈ M.activeDomain) ∧ ∃ r s,
          FOFormula.sat M 0 (extend (Sum.elim (leftPart a) ν) r) (t.rootFormula j) ∧
          FOFormula.sat M 0 (extend (Sum.elim (rightPart a) ν) s) (u.rootFormula k) ∧
          FOFormula.sat M 0 (extend ν ((r + s) / 2)) ψ := by
  unfold midpointCandidateFormula
  rw [sat_bindActiveSlots]
  constructor
  · rintro ⟨a, ha, hcompiled⟩
    obtain ⟨r, hr, hrUnique⟩ := templateLeft_unique M ν t u a j
    obtain ⟨s, hs, hsUnique⟩ := templateRight_unique M ν t u a k
    have hvalid : TwoGraphValidAt M (templateTwoContext (σ := σ) t u j k)
        (Sum.elim a ν) ((r + s) / 2) :=
      ⟨r, s, rfl, ⟨r, hr, hrUnique⟩, ⟨s, hs, hsUnique⟩, hr, hs⟩
    have hψrs := (compileTwoGraph_sat hQE
      (templateTwoContext (σ := σ) t u j k) hψ hdb M (Sum.elim a ν)
      ((r + s) / 2) hvalid).mp hcompiled
    have hr' := (Arithmetic.sat_parameterRename M 0 (t.rootFormula j)
      (leftSlots t.slots u.slots) (Sum.elim a ν) r).mp hr
    have hs' := (Arithmetic.sat_parameterRename M 0 (u.rootFormula k)
      (rightSlots t.slots u.slots) (Sum.elim a ν) s).mp hs
    rw [leftSlots_valuation] at hr'
    rw [rightSlots_valuation] at hs'
    change FOFormula.sat M 0
      ((initialErasure (Fin (t.slots + u.slots)) V).sourceVal
        (Sum.elim a ν) ((r + s) / 2)) ψ at hψrs
    rw [initial_sourceVal] at hψrs
    exact ⟨a, ha, r, s, hr', hs', hψrs⟩
  · rintro ⟨a, ha, r, s, hr, hs, hψrs⟩
    refine ⟨a, ha, ?_⟩
    have hr' : FOFormula.sat M 0 (extend (Sum.elim a ν) r)
        ((t.rootFormula j).rename (Option.map (leftSlots t.slots u.slots))) := by
      apply (Arithmetic.sat_parameterRename M 0 (t.rootFormula j)
        (leftSlots t.slots u.slots) (Sum.elim a ν) r).mpr
      rw [leftSlots_valuation]
      exact hr
    have hs' : FOFormula.sat M 0 (extend (Sum.elim a ν) s)
        ((u.rootFormula k).rename (Option.map (rightSlots t.slots u.slots))) := by
      apply (Arithmetic.sat_parameterRename M 0 (u.rootFormula k)
        (rightSlots t.slots u.slots) (Sum.elim a ν) s).mpr
      rw [rightSlots_valuation]
      exact hs
    have hvalid : TwoGraphValidAt M (templateTwoContext (σ := σ) t u j k)
        (Sum.elim a ν) ((r + s) / 2) :=
      ⟨r, s, rfl, templateLeft_unique M ν t u a j,
        templateRight_unique M ν t u a k, hr', hs'⟩
    apply (compileTwoGraph_sat hQE
      (templateTwoContext (σ := σ) t u j k) hψ hdb M (Sum.elim a ν)
      ((r + s) / 2) hvalid).mpr
    change FOFormula.sat M 0
      ((initialErasure (Fin (t.slots + u.slots)) V).sourceVal
        (Sum.elim a ν) ((r + s) / 2)) ψ
    rw [initial_sourceVal]
    exact hψrs

end

end RV.Extensions.RQC.Syntax.Compiler
