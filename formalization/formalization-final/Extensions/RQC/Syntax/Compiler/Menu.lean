module

public import Extensions.RQC.Syntax.Compiler.Shapes
public import Extensions.RQC.RootSchemas

@[expose] public section

/-!
# The finite uniform candidate menu

Root schemas form a finite `Type`, so the compiled formula is a finite
disjunction over zero, all one-root shapes, and all pairs of root schemas for
midpoints.
-/

namespace RV.Extensions.RQC.Syntax.Compiler

noncomputable section
open scoped Classical
open Arithmetic

variable {σ : Vocabulary}

abbrev schemas {V : Type} (ψ : FOFormula σ (Option V)) : List (RootSchema ψ) :=
  Finset.univ.toList

def schemaFormula (hQE : PureRealQEStatement σ) (mode : OneRootMode)
    {V : Type} (ψ : FOFormula σ (Option V)) (s : RootSchema ψ) : FOFormula σ V :=
  oneCandidateFormula hQE mode ψ s.template s.index.val

def midpointSchemaFormula (hQE : PureRealQEStatement σ)
    {V : Type} (ψ : FOFormula σ (Option V)) (s q : RootSchema ψ) : FOFormula σ V :=
  midpointCandidateFormula hQE ψ s.template q.template s.index.val q.index.val

def rootFormulas (hQE : PureRealQEStatement σ) (mode : OneRootMode)
    {V : Type} (ψ : FOFormula σ (Option V)) : List (FOFormula σ V) :=
  (schemas ψ).map (schemaFormula hQE mode ψ)

def midpointFormulas (hQE : PureRealQEStatement σ)
    {V : Type} (ψ : FOFormula σ (Option V)) : List (FOFormula σ V) :=
  (schemas ψ).flatMap fun s =>
    (schemas ψ).map (midpointSchemaFormula hQE ψ s)

def candidateFormulas (hQE : PureRealQEStatement σ)
    {V : Type} (ψ : FOFormula σ (Option V)) : List (FOFormula σ V) :=
  zeroCandidateFormula ψ ::
    rootFormulas hQE .root ψ ++ rootFormulas hQE .below ψ ++
      rootFormulas hQE .above ψ ++ midpointFormulas hQE ψ

def compileCandidates (hQE : PureRealQEStatement σ)
    {V : Type} (ψ : FOFormula σ (Option V)) : FOFormula σ V :=
  disjoin (candidateFormulas hQE ψ)

@[simp] theorem mem_schemas {V : Type} (ψ : FOFormula σ (Option V))
    (s : RootSchema ψ) : s ∈ schemas ψ := by
  exact Finset.mem_toList.mpr (Finset.mem_univ s)

theorem schemaFormula_onlyAdom (hQE : PureRealQEStatement σ)
    (mode : OneRootMode) {V : Type} {ψ : FOFormula σ (Option V)}
    (hψ : OnlyAdom ψ) (hdb : Syntax.NoTargetDB ψ) (s : RootSchema ψ) :
    OnlyAdom (schemaFormula hQE mode ψ s) :=
  oneCandidateFormula_onlyAdom hQE mode hψ hdb s.template s.index.val

theorem midpointSchemaFormula_onlyAdom (hQE : PureRealQEStatement σ)
    {V : Type} {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) (s q : RootSchema ψ) :
    OnlyAdom (midpointSchemaFormula hQE ψ s q) :=
  midpointCandidateFormula_onlyAdom hQE hψ hdb s.template q.template
    s.index.val q.index.val

theorem compileCandidates_onlyAdom (hQE : PureRealQEStatement σ)
    {V : Type} {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) : OnlyAdom (compileCandidates hQE ψ) := by
  apply disjoin_onlyAdom
  intro φ hφ
  simp only [candidateFormulas, List.mem_cons, List.mem_append] at hφ
  rcases hφ with (((rfl | hroot) | hbelow) | habove) | hmid
  · exact zeroCandidateFormula_onlyAdom hψ hdb
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hroot
    exact schemaFormula_onlyAdom hQE .root hψ hdb s
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hbelow
    exact schemaFormula_onlyAdom hQE .below hψ hdb s
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp habove
    exact schemaFormula_onlyAdom hQE .above hψ hdb s
  · obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hmid
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
    exact midpointSchemaFormula_onlyAdom hQE hψ hdb s q

theorem sat_schemaFormula (hQE : PureRealQEStatement σ)
    (mode : OneRootMode) {V : Type} (M : EventSequence σ) (ν : V → ℝ)
    {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) (s : RootSchema ψ) :
    FOFormula.sat M 0 ν (schemaFormula hQE mode ψ s) ↔
      ∃ a : Fin s.slots → ℝ, (∀ i, a i ∈ M.activeDomain) ∧
        ∃ r, FOFormula.sat M 0 (extend (Sum.elim a ν) r) s.graph ∧
          FOFormula.sat M 0 (extend ν (mode.value r)) ψ := by
  exact sat_oneCandidateFormula hQE mode M ν hψ hdb s.template s.index.val

theorem sat_midpointSchemaFormula (hQE : PureRealQEStatement σ)
    {V : Type} (M : EventSequence σ) (ν : V → ℝ)
    {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) (s q : RootSchema ψ) :
    FOFormula.sat M 0 ν (midpointSchemaFormula hQE ψ s q) ↔
      ∃ a : Fin (s.slots + q.slots) → ℝ,
        (∀ i, a i ∈ M.activeDomain) ∧ ∃ r t,
          FOFormula.sat M 0 (extend (Sum.elim (leftPart a) ν) r) s.graph ∧
          FOFormula.sat M 0 (extend (Sum.elim (rightPart a) ν) t) q.graph ∧
          FOFormula.sat M 0 (extend ν ((r + t) / 2)) ψ := by
  exact sat_midpointCandidateFormula hQE M ν hψ hdb s.template q.template
    s.index.val q.index.val

theorem append_active {n m : Nat} {A : Finset ℝ}
    (a : Fin n → ℝ) (b : Fin m → ℝ)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) :
    ∀ i, Fin.append a b i ∈ A := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact ha j
  · rw [Fin.append_right]
    exact hb j

theorem leftPart_append {n m : Nat} (a : Fin n → ℝ) (b : Fin m → ℝ) :
    leftPart (Fin.append a b) = a := by
  funext i
  exact Fin.append_left a b i

theorem rightPart_append {n m : Nat} (a : Fin n → ℝ) (b : Fin m → ℝ) :
    rightPart (Fin.append a b) = b := by
  funext i
  exact Fin.append_right a b i

theorem sat_compileCandidates_iff (hQE : PureRealQEStatement σ)
    {V : Type} (M : EventSequence σ) (ν : V → ℝ)
    {ψ : FOFormula σ (Option V)} (hψ : OnlyAdom ψ)
    (hdb : Syntax.NoTargetDB ψ) :
    FOFormula.sat M 0 ν (compileCandidates hQE ψ) ↔
      ∃ x, UniformCandidateAt ψ M ν x ∧ FOFormula.sat M 0 (extend ν x) ψ := by
  unfold compileCandidates
  rw [sat_disjoin]
  constructor
  · rintro ⟨φ, hmem, hsat⟩
    simp only [candidateFormulas, List.mem_cons, List.mem_append] at hmem
    rcases hmem with (((rfl | hroot) | hbelow) | habove) | hmid
    · exact ⟨0, Or.inl rfl, (sat_zeroCandidateFormula M ν hψ hdb).mp hsat⟩
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hroot
      obtain ⟨a, ha, r, hr, hψr⟩ := (sat_schemaFormula hQE .root M ν hψ hdb s).mp hsat
      refine ⟨r, Or.inr (Or.inl ?_), hψr⟩
      exact (uniformRootAt_iff_schema ψ M ν r).mpr ⟨s, a, ha, hr⟩
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hbelow
      obtain ⟨a, ha, r, hr, hψr⟩ := (sat_schemaFormula hQE .below M ν hψ hdb s).mp hsat
      refine ⟨r - 1, Or.inr (Or.inr (Or.inl ⟨r, ?_, rfl⟩)), hψr⟩
      exact (uniformRootAt_iff_schema ψ M ν r).mpr ⟨s, a, ha, hr⟩
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp habove
      obtain ⟨a, ha, r, hr, hψr⟩ := (sat_schemaFormula hQE .above M ν hψ hdb s).mp hsat
      refine ⟨r + 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨r, ?_, rfl⟩))), hψr⟩
      exact (uniformRootAt_iff_schema ψ M ν r).mpr ⟨s, a, ha, hr⟩
    · obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hmid
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
      obtain ⟨a, ha, r, t, hr, ht, hψrt⟩ :=
        (sat_midpointSchemaFormula hQE M ν hψ hdb s q).mp hsat
      refine ⟨(r + t) / 2, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨r, t, ?_, ?_, rfl⟩))), hψrt⟩
      · exact (uniformRootAt_iff_schema ψ M ν r).mpr
          ⟨s, leftPart a, leftPart_active a ha, hr⟩
      · exact (uniformRootAt_iff_schema ψ M ν t).mpr
          ⟨q, rightPart a, rightPart_active a ha, ht⟩
  · rintro ⟨x, hx, hψx⟩
    rcases hx with (rfl | hroot | hbelow | habove | hmid)
    · refine ⟨zeroCandidateFormula ψ, ?_, (sat_zeroCandidateFormula M ν hψ hdb).mpr hψx⟩
      simp [candidateFormulas]
    · obtain ⟨s, a, ha, hr⟩ := (uniformRootAt_iff_schema ψ M ν x).mp hroot
      refine ⟨schemaFormula hQE .root ψ s, ?_,
        (sat_schemaFormula hQE .root M ν hψ hdb s).mpr ⟨a, ha, x, hr, hψx⟩⟩
      simp [candidateFormulas, rootFormulas]
    · obtain ⟨r, hr, rfl⟩ := hbelow
      obtain ⟨s, a, ha, hs⟩ := (uniformRootAt_iff_schema ψ M ν r).mp hr
      refine ⟨schemaFormula hQE .below ψ s, ?_,
        (sat_schemaFormula hQE .below M ν hψ hdb s).mpr ⟨a, ha, r, hs, hψx⟩⟩
      simp [candidateFormulas, rootFormulas]
    · obtain ⟨r, hr, rfl⟩ := habove
      obtain ⟨s, a, ha, hs⟩ := (uniformRootAt_iff_schema ψ M ν r).mp hr
      refine ⟨schemaFormula hQE .above ψ s, ?_,
        (sat_schemaFormula hQE .above M ν hψ hdb s).mpr ⟨a, ha, r, hs, hψx⟩⟩
      simp [candidateFormulas, rootFormulas]
    · obtain ⟨r, t, hr, ht, rfl⟩ := hmid
      obtain ⟨s, a, ha, hs⟩ := (uniformRootAt_iff_schema ψ M ν r).mp hr
      obtain ⟨q, b, hb, hq⟩ := (uniformRootAt_iff_schema ψ M ν t).mp ht
      refine ⟨midpointSchemaFormula hQE ψ s q, ?_, ?_⟩
      · simp only [candidateFormulas, List.mem_cons, List.mem_append]
        right
        apply List.mem_flatMap.mpr
        refine ⟨s, mem_schemas ψ s, ?_⟩
        apply List.mem_map.mpr
        exact ⟨q, mem_schemas ψ q, rfl⟩
      · apply (sat_midpointSchemaFormula hQE M ν hψ hdb s q).mpr
        refine ⟨Fin.append a b, append_active a b ha hb, r, t, ?_, ?_, hψx⟩
        · simpa only [leftPart_append] using hs
        · simpa only [rightPart_append] using hq

end

end RV.Extensions.RQC.Syntax.Compiler
