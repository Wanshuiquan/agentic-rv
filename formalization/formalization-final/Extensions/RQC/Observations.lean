module

public import Extensions.RQC.Polynomial
public import Proof

@[expose] public section

namespace RV.Extensions.RQC

noncomputable section
open scoped Classical

/-- Agreement on equality to each possible database value. -/
def DomainAgreement (A : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ a ∈ A, x = a ↔ y = a

theorem DomainAgreement.symm {A : Finset ℝ} {x y : ℝ}
    (h : DomainAgreement A x y) : DomainAgreement A y x :=
  fun a ha => (h a ha).symm

theorem DomainAgreement.mem_iff {A S : Finset ℝ} {x y : ℝ}
    (h : DomainAgreement A x y) (hS : S ⊆ A) : x ∈ S ↔ y ∈ S := by
  constructor
  · intro hx
    have hy := (h x (hS hx)).mp rfl
    simpa only [hy] using hx
  · intro hy
    have hx := (h y (hS hy)).mpr rfl
    simpa only [hx] using hy

theorem tuple_mem_iff_of_domainAgreement {ι : Type} (A : Finset ℝ)
    (R : Finset (ι → ℝ)) (x y : ι → ℝ)
    (hR : ∀ a ∈ R, ∀ i, a i ∈ A)
    (h : ∀ i, DomainAgreement A (x i) (y i)) : x ∈ R ↔ y ∈ R := by
  constructor
  · intro hx
    have heq : y = x := funext (fun i => (h i (x i) (hR x hx i)).mp rfl)
    simpa only [heq] using hx
  · intro hy
    have heq : x = y := funext (fun i => (h i (y i) (hR y hy i)).mpr rfl)
    simpa only [heq] using hy

/-- A polynomial coordinate only needs equality tests against the finite domain. -/
def coordinateObservations {σ : Vocabulary} (M : EventSequence σ)
    (p : Polynomial ℝ) : Finset (Polynomial ℝ) :=
  M.activeDomain.image (fun a => p - Polynomial.C a)

/-- The two sign observations sufficient for every ordered-field comparison. -/
def SameSigns (ps : Finset (Polynomial ℝ)) (x y : ℝ) : Prop :=
  ∀ p ∈ ps, (p.eval x = 0 ↔ p.eval y = 0) ∧ (0 < p.eval x ↔ 0 < p.eval y)

theorem SameSigns.mono {ps qs : Finset (Polynomial ℝ)} {x y : ℝ}
    (h : SameSigns qs x y) (hsub : ps ⊆ qs) : SameSigns ps x y :=
  fun p hp => h p (hsub hp)

theorem domainAgreement_of_coordinateObservations {σ : Vocabulary}
    (M : EventSequence σ) (p : Polynomial ℝ) (x y : ℝ)
    (h : SameSigns (coordinateObservations M p) x y) :
    DomainAgreement M.activeDomain (p.eval x) (p.eval y) := by
  intro a ha
  have hz := (h (p - Polynomial.C a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)).1
  simpa only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] using hz

/-- Extend a polynomial valuation by a fixed active-domain witness. -/
def extendPolynomial {V : Type} (ρ : V → Polynomial ℝ) (a : ℝ) :
    Option V → Polynomial ℝ
  | none => Polynomial.C a
  | some v => ρ v

theorem eval_extendPolynomial {V : Type} (ρ : V → Polynomial ℝ) (a x : ℝ) :
    (fun v => (extendPolynomial ρ a v).eval x) =
      extend (fun v => (ρ v).eval x) a := by
  funext v
  cases v <;> simp [extendPolynomial, extend]

/-- Finite polynomial observations for an active-domain formula.
The unrestricted existential branch is unused: correctness requires `OnlyAdom`.
This collection depends on the database and is not a uniform output formula. -/
def observations {σ : Vocabulary} (M : EventSequence σ) :
    {V : Type} → (V → Polynomial ℝ) → FOFormula σ V → Finset (Polynomial ℝ)
  | _, ρ, .atom a => {a.difference.interpret ρ}
  | _, ρ, .rel _r z xs => coordinateObservations M (ρ z) ∪
      Finset.univ.biUnion (fun i => coordinateObservations M (ρ (xs i)))
  | _, ρ, .time v => coordinateObservations M (ρ v)
  | _, ρ, .data v => coordinateObservations M (ρ v)
  | _, ρ, .neg φ => observations M ρ φ
  | _, ρ, .conj φ ψ => observations M ρ φ ∪ observations M ρ ψ
  | _, _, .ex _ => ∅
  | _, ρ, .exAdom φ => M.activeDomain.biUnion (fun a =>
      observations M (extendPolynomial ρ a) φ)

/-- Uniform syntactic degree bound for all observations of a formula. -/
def observationDegree {σ : Vocabulary} : {V : Type} → FOFormula σ V → Nat
  | _, .atom a => a.difference.degreeBound
  | _, .rel _ _ _ | _, .time _ | _, .data _ => 1
  | _, .neg φ => observationDegree φ
  | _, .conj φ ψ => max (observationDegree φ) (observationDegree ψ)
  | _, .ex φ | _, .exAdom φ => observationDegree φ

theorem coordinateObservations_natDegree_le {σ : Vocabulary}
    (M : EventSequence σ) (q : Polynomial ℝ) (hq : q.natDegree ≤ 1)
    {p : Polynomial ℝ} (hp : p ∈ coordinateObservations M q) : p.natDegree ≤ 1 := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hq (by simp))

theorem observations_natDegree_le {σ : Vocabulary} (M : EventSequence σ)
    {V : Type} (φ : FOFormula σ V) :
    ∀ (ρ : V → Polynomial ℝ), (∀ v, (ρ v).natDegree ≤ 1) →
      ∀ p ∈ observations M ρ φ, p.natDegree ≤ observationDegree φ := by
  induction φ with
  | atom a =>
      intro ρ hρ p hp
      have heq : p = a.difference.interpret ρ := Finset.mem_singleton.mp hp
      subst p
      exact Poly.natDegree_interpret_le ρ hρ a.difference
  | rel r z xs =>
      intro ρ hρ p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact coordinateObservations_natDegree_le M (ρ z) (hρ z) hp
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
        exact coordinateObservations_natDegree_le M (ρ (xs i)) (hρ (xs i)) hi
  | time v =>
      intro ρ hρ p hp
      exact coordinateObservations_natDegree_le M (ρ v) (hρ v) hp
  | data v =>
      intro ρ hρ p hp
      exact coordinateObservations_natDegree_le M (ρ v) (hρ v) hp
  | neg φ ih => exact ih
  | conj φ ψ ihφ ihψ =>
      intro ρ hρ p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (ihφ ρ hρ p hp).trans (Nat.le_max_left _ _)
      · exact (ihψ ρ hρ p hp).trans (Nat.le_max_right _ _)
  | ex φ ih =>
      intro ρ hρ p hp
      exact False.elim (Finset.notMem_empty p hp)
  | exAdom φ ih =>
      intro ρ hρ p hp
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hp
      apply ih (extendPolynomial ρ a) _ p ha
      intro v
      cases v with
      | none => simp [extendPolynomial]
      | some v => exact hρ v

/-- Equal observations preserve the complete active-domain formula, including
all finite quantifier alternations and occurrences of the varying coordinate
in database relations. -/
theorem sat_iff_of_sameSigns {σ : Vocabulary} (M : EventSequence σ)
    {V : Type} (φ : FOFormula σ V) (hφ : OnlyAdom φ) :
    ∀ (ρ : V → Polynomial ℝ) (x y : ℝ),
      SameSigns (observations M ρ φ) x y →
      (FOFormula.sat M 0 (fun v => (ρ v).eval x) φ ↔
       FOFormula.sat M 0 (fun v => (ρ v).eval y) φ) := by
  induction φ with
  | atom a =>
      intro ρ x y h
      have hs := h (a.difference.interpret ρ) (Finset.mem_singleton_self _)
      apply ArithAtom.eval_iff_of_difference_sign a
      · simpa only [Poly.eval_interpret] using hs.1
      · simpa only [Poly.eval_interpret] using hs.2
  | rel r z xs =>
      intro ρ x y h
      have hz : DomainAgreement M.activeDomain ((ρ z).eval x) ((ρ z).eval y) :=
        domainAgreement_of_coordinateObservations M (ρ z) x y
          (h.mono Finset.subset_union_left)
      have hxs : ∀ i, DomainAgreement M.activeDomain
          ((ρ (xs i)).eval x) ((ρ (xs i)).eval y) := by
        intro i
        apply domainAgreement_of_coordinateObservations M (ρ (xs i)) x y
        apply h.mono
        intro p hp
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, hp⟩)
      have htuple := tuple_mem_iff_of_domainAgreement M.activeDomain
        (flattenedRelation M r)
        (Fin.cons ((ρ z).eval x) (fun i => (ρ (xs i)).eval x))
        (Fin.cons ((ρ z).eval y) (fun i => (ρ (xs i)).eval y))
        (fun _ ha i => flattenedEntry_mem_activeDomain M r ha i)
        (fun i => Fin.cases hz hxs i)
      simpa only [mem_flattenedRelation_iff_holds, Fin.cons_zero, Fin.cons_succ,
        FOFormula.sat] using htuple
  | time v =>
      intro ρ x y h
      exact (domainAgreement_of_coordinateObservations M (ρ v) x y h).mem_iff
        (times_subset_activeDomain M)
  | data v =>
      intro ρ x y h
      exact (domainAgreement_of_coordinateObservations M (ρ v) x y h).mem_iff
        (dataDomain_subset_activeDomain M)
  | neg φ ih =>
      intro ρ x y h
      cases hφ with
      | neg hφ => exact not_congr (ih hφ ρ x y h)
  | conj φ ψ ihφ ihψ =>
      intro ρ x y h
      cases hφ with
      | conj hφ hψ =>
        exact and_congr (ihφ hφ ρ x y (h.mono Finset.subset_union_left))
          (ihψ hψ ρ x y (h.mono Finset.subset_union_right))
  | ex φ ih => cases hφ
  | exAdom φ ih =>
      intro ρ x y h
      cases hφ with
      | exAdom hφ =>
        apply exists_congr
        intro a
        apply and_congr_right
        intro ha
        have hs : SameSigns (observations M (extendPolynomial ρ a) φ) x y := by
          apply h.mono
          intro p hp
          exact Finset.mem_biUnion.mpr ⟨a, ha, hp⟩
        simpa only [eval_extendPolynomial] using ih hφ (extendPolynomial ρ a) x y hs

end
end RV.Extensions.RQC
