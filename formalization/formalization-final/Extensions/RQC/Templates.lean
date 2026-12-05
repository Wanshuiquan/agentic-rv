module

public import Extensions.RQC.Observations

@[expose] public section

/-!
# Database-independent schemas for observation polynomials

An observation template has finitely many active-domain parameter slots. Its
syntax is chosen from the formula alone. Instantiation, not the template,
depends on the event sequence. This separates the finite semantic collection
from the uniform syntactic schema needed by the RQC construction.
-/
namespace RV.Extensions.RQC

noncomputable section
open scoped Classical

inductive ObservationTemplate : Type → Type 1 where
  | atom {V : Type} : Poly V → ObservationTemplate V
  | bind {V : Type} : ObservationTemplate (Option V) → ObservationTemplate V

namespace ObservationTemplate

def slots : {V : Type} → ObservationTemplate V → Nat
  | _, .atom _ => 0
  | _, .bind t => t.slots + 1

def instantiate {σ : Vocabulary} (M : EventSequence σ) :
    {V : Type} → (V → Polynomial ℝ) → ObservationTemplate V → Finset (Polynomial ℝ)
  | _, ρ, .atom p => {p.interpret ρ}
  | _, ρ, .bind t => M.activeDomain.biUnion (fun a =>
      instantiate M (extendPolynomial ρ a) t)

/-- A parameter tuple gives all active-domain choices for one template. -/
def realize : {V : Type} → (t : ObservationTemplate V) →
    (V → Polynomial ℝ) → (Fin t.slots → ℝ) → Polynomial ℝ
  | _, .atom p, ρ, _ => p.interpret ρ
  | _, .bind t, ρ, a => t.realize (extendPolynomial ρ (a (0 : Fin (t.slots + 1)))) (fun i => a i.succ)

theorem mem_instantiate_iff {σ : Vocabulary} (M : EventSequence σ)
    {V : Type} (t : ObservationTemplate V) (ρ : V → Polynomial ℝ)
    (p : Polynomial ℝ) :
    p ∈ t.instantiate M ρ ↔
      ∃ a : Fin t.slots → ℝ, (∀ i, a i ∈ M.activeDomain) ∧ t.realize ρ a = p := by
  induction t with
  | atom q =>
      constructor
      · intro hp
        have heq : p = q.interpret ρ := Finset.mem_singleton.mp hp
        exact ⟨Fin.elim0, (fun i => Fin.elim0 i), heq.symm⟩
      · rintro ⟨a, _, heq⟩
        exact Finset.mem_singleton.mpr heq.symm
  | bind t ih =>
      constructor
      · intro hp
        obtain ⟨a, ha, hp⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨as, has, heq⟩ := (ih (extendPolynomial ρ a)).mp hp
        refine ⟨Fin.cons a as, ?_, ?_⟩
        · intro i
          exact Fin.cases ha has i
        · change t.realize (extendPolynomial ρ a) as = p
          exact heq
      · rintro ⟨as, has, heq⟩
        apply Finset.mem_biUnion.mpr
        refine ⟨as (0 : Fin (t.slots + 1)), has (0 : Fin (t.slots + 1)), ?_⟩
        apply (ih (extendPolynomial ρ (as (0 : Fin (t.slots + 1))))).mpr
        exact ⟨(fun i => as i.succ), (fun i => has i.succ), heq⟩

/-- The root-selection degree bound is also a property of the template alone. -/
def degreeBound : {V : Type} → ObservationTemplate V → Nat
  | _, .atom p => p.degreeBound
  | _, .bind t => t.degreeBound

theorem natDegree_realize_le {V : Type} (t : ObservationTemplate V)
    (ρ : V → Polynomial ℝ) (hρ : ∀ v, (ρ v).natDegree ≤ 1)
    (a : Fin t.slots → ℝ) : (t.realize ρ a).natDegree ≤ t.degreeBound := by
  induction t with
  | atom p => exact Poly.natDegree_interpret_le ρ hρ p
  | bind t ih =>
      apply ih
      intro v
      cases v with
      | none => simp [extendPolynomial]
      | some v => exact hρ v

/-- Flatten all active-domain slots into ordinary named parameters. -/
def body : {V : Type} → (t : ObservationTemplate V) → Poly (Fin t.slots ⊕ V)
  | _, .atom p => p.rename Sum.inr
  | _, .bind t => t.body.rename (fun v => match v with
      | .inl i => .inl i.succ
      | .inr none => .inl (0 : Fin (t.slots + 1))
      | .inr (some v) => .inr v)

theorem interpret_body {V : Type} (t : ObservationTemplate V)
    (ρ : V → Polynomial ℝ) (a : Fin t.slots → ℝ) :
    t.body.interpret (Sum.elim (fun i => Polynomial.C (a i)) ρ) = t.realize ρ a := by
  induction t with
  | atom p => simp [body, realize, Poly.interpret_rename]
  | bind t ih =>
      rw [body, Poly.interpret_rename]
      change t.body.interpret _ =
        t.realize (extendPolynomial ρ (a (0 : Fin (t.slots + 1)))) (fun i => a i.succ)
      rw [← ih]
      congr 1
      funext v
      cases v with
      | inl i => rfl
      | inr v => cases v <;> rfl

theorem degreeBound_body {V : Type} (t : ObservationTemplate V) :
    t.body.degreeBound = t.degreeBound := by
  induction t with
  | atom p => simp [body, degreeBound, Poly.degreeBound_rename]
  | bind t ih => simpa only [body, degreeBound, Poly.degreeBound_rename] using ih

end ObservationTemplate

/-- Schema for comparing one coordinate with an active-domain parameter. -/
def coordinateTemplate {V : Type} (v : V) : ObservationTemplate V :=
  .bind (.atom (.sub (.var (some v)) (.var none)))

theorem mem_coordinateTemplate_iff {σ : Vocabulary} {V : Type}
    (M : EventSequence σ) (ρ : V → Polynomial ℝ) (v : V) (p : Polynomial ℝ) :
    p ∈ (coordinateTemplate v).instantiate M ρ ↔
      p ∈ coordinateObservations M (ρ v) := by
  simp [coordinateTemplate, ObservationTemplate.instantiate,
    coordinateObservations, Poly.interpret, extendPolynomial, eq_comm]

/-- A finite list of schemas, with no dependence on the database or valuation. -/
def observationTemplates {σ : Vocabulary} :
    {V : Type} → FOFormula σ V → List (ObservationTemplate V)
  | _, .atom a => [.atom a.difference]
  | _, .rel _ z xs => coordinateTemplate z :: List.ofFn (fun i => coordinateTemplate (xs i))
  | _, .time v | _, .data v => [coordinateTemplate v]
  | _, .neg φ => observationTemplates φ
  | _, .conj φ ψ => observationTemplates φ ++ observationTemplates ψ
  | _, .ex _ => []
  | _, .exAdom φ => (observationTemplates φ).map ObservationTemplate.bind

/-- The semantic polynomial collection is exactly the instantiation of the
fixed finite list of syntactic templates. -/
theorem mem_observations_iff_template {σ : Vocabulary} (M : EventSequence σ)
    {V : Type} (φ : FOFormula σ V) :
    ∀ (ρ : V → Polynomial ℝ) (p : Polynomial ℝ),
      p ∈ observations M ρ φ ↔
        ∃ t ∈ observationTemplates φ, p ∈ t.instantiate M ρ := by
  induction φ with
  | atom a => intro ρ p; simp [observations, observationTemplates, ObservationTemplate.instantiate]
  | rel r z xs =>
      intro ρ p
      constructor
      · intro hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact ⟨coordinateTemplate z, List.mem_cons_self,
            (mem_coordinateTemplate_iff M ρ z p).mpr hp⟩
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
          refine ⟨coordinateTemplate (xs i), ?_,
            (mem_coordinateTemplate_iff M ρ (xs i) p).mpr hi⟩
          exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      · rintro ⟨t, ht, hp⟩
        rcases List.mem_cons.mp ht with ht | ht
        · subst t
          exact Finset.mem_union_left _ ((mem_coordinateTemplate_iff M ρ z p).mp hp)
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, (mem_coordinateTemplate_iff M ρ (xs i) p).mp hp⟩)
  | time v =>
      intro ρ p
      simpa only [observations, observationTemplates, List.mem_singleton,
        exists_eq_left] using (mem_coordinateTemplate_iff M ρ v p).symm
  | data v =>
      intro ρ p
      simpa only [observations, observationTemplates, List.mem_singleton,
        exists_eq_left] using (mem_coordinateTemplate_iff M ρ v p).symm
  | neg φ ih => exact ih
  | conj φ ψ ihφ ihψ =>
      intro ρ p
      simp only [observations, Finset.mem_union, ihφ, ihψ,
        observationTemplates, List.mem_append]
      aesop
  | ex φ ih => intro ρ p; simp [observations, observationTemplates]
  | exAdom φ ih =>
      intro ρ p
      constructor
      · intro hp
        obtain ⟨a, ha, hp⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨t, ht, hp⟩ := (ih (extendPolynomial ρ a) p).mp hp
        refine ⟨.bind t, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
        exact Finset.mem_biUnion.mpr ⟨a, ha, hp⟩
      · rintro ⟨t, ht, hp⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        obtain ⟨a, ha, hp⟩ := Finset.mem_biUnion.mp hp
        exact Finset.mem_biUnion.mpr
          ⟨a, ha, (ih (extendPolynomial ρ a) p).mpr ⟨u, hu, hp⟩⟩

end
end RV.Extensions.RQC
