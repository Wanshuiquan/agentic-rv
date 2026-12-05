module
public import Extensions.UniformTC0.Routes.LIA.ExplicitSlotSemantics
public import Extensions.UniformTC0.Routes.Formula.PolynomialFormulaDescriptor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.FormulaDescriptor
open RV.Extensions Structured Machines
open RV.Extensions.UniformTC0.LIA
open Formula DescriptorFamily GuardedBinderFamily RefEnvironmentMachine
open ExplicitOccurrenceSlots BoundedEnvironmentFamily ExplicitSlotSemantics
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n : Nat}

/-- Integer atoms require their own actual circuits, including congruences.
Database operations and finite quantifier machines share the physical layout. -/
structure Leaves (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n a b : Nat) where
  atom {v : Nat} {V : Type} (vars : Fin v ≃ V) (p : Atom V) :
    Certified (n := n) order vars a b
  rel {v : Nat} {V : Type} (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) : Certified (n := n) order vars a b
  time {v : Nat} {V : Type} (vars : Fin v ≃ V) (x : V) :
    Certified (n := n) order vars a b
  data {v : Nat} {V : Type} (vars : Fin v ≃ V) (x : V) :
    Certified (n := n) order vars a b

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (a b : Nat)

def compile (L : Leaves order n a b) : {V : Type} → {v : Nat} →
    (vars : Fin v ≃ V) → EmbeddedFormula σ V → Certified (n := n) order vars a b
  | _,_,vars,.atom p => L.atom vars p
  | _,_,vars,.rel r z xs => L.rel vars r z xs
  | _,_,vars,.time x => L.time vars x
  | _,_,vars,.data x => L.data vars x
  | _,_,vars,.neg φ => BoundedEnvironmentFamily.neg order vars a b (compile L vars φ)
  | _,_,vars,.conj φ ψ => BoundedEnvironmentFamily.conj order vars a b
      (compile L vars φ) (compile L vars ψ)
  | _,_,vars,.ex _ => BoundedEnvironmentFamily.constant order vars a b false
  | _,_,vars,.exAdom φ => BoundedEnvironmentFamily.existsActive order vars a b
      (compile L (optionVars vars) φ)

/-- Leaf correctness on every valid integer input, for every runtime reference
 environment. Full-language totality is supplied by the integer validator. -/
structure Correct (L : Leaves order n a b) : Prop where
  atom : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (p : Atom V)
    (s : Env σ n V) (x : FixedInput σ n (Layout.capacity s.level))
    (hx : IntegerInput.IntegerValid x) (bits : Fin (Layout.width σ n s.level) → Bool),
    Layout.Represents order x bits →
    (((L.atom vars p).family.source s).eval bits = true ↔
      p.eval (fun v => refInt x (s.value v)))
  rel : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) (s : Env σ n V)
    (x : FixedInput σ n (Layout.capacity s.level)) (hx : IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n s.level) → Bool), Layout.Represents order x bits →
    (((L.rel vars r z xs).family.source s).eval bits = true ↔
      (IntegerInput.toIntDatabase x).holds r (refInt x (s.value z))
        (fun i => refInt x (s.value (xs i))))
  time : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (q : V) (s : Env σ n V)
    (x : FixedInput σ n (Layout.capacity s.level)) (hx : IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n s.level) → Bool), Layout.Represents order x bits →
    (((L.time vars q).family.source s).eval bits = true ↔
      refInt x (s.value q) ∈ (IntegerInput.toIntDatabase x).times)
  data : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (q : V) (s : Env σ n V)
    (x : FixedInput σ n (Layout.capacity s.level)) (hx : IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n s.level) → Bool), Layout.Represents order x bits →
    (((L.data vars q).family.source s).eval bits = true ↔
      refInt x (s.value q) ∈ (IntegerInput.toIntDatabase x).dataDomain)

theorem eval_compile (L : Leaves order n a b) (hL : Correct order a b L)
    {V : Type} (φ : EmbeddedFormula σ V) (hφ : φ.OnlyAdom)
    {v : Nat} (vars : Fin v ≃ V) (s : Env σ n V)
    (x : FixedInput σ n (Layout.capacity s.level)) (hx : IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n s.level) → Bool) (hr : Layout.Represents order x bits) :
    ((compile order a b L vars φ).family.source s).eval bits = true ↔
      EmbeddedFormula.sat (IntegerInput.toIntDatabase x)
        (fun v => refInt x (s.value v)) φ := by
  induction hφ generalizing v with
  | atom p => exact hL.atom vars p s x hx bits hr
  | rel r z xs => exact hL.rel vars r z xs s x hx bits hr
  | time q => exact hL.time vars q s x hx bits hr
  | data q => exact hL.data vars q s x hx bits hr
  | neg h ih =>
      change (ThresholdCircuit.neg _).eval bits = true ↔ ¬ _
      simp only [ThresholdCircuit.eval, Bool.not_eq_true', Bool.eq_false_iff]
      exact not_congr (ih vars s x hx bits hr)
  | conj h j ih ij =>
      change (ThresholdCircuit.and2 _ _).eval bits = true ↔ _ ∧ _
      rw [ThresholdCircuit.eval_and2]
      exact and_congr (ih vars s x hx bits hr) (ij vars s x hx bits hr)
  | @exAdom V φ h ih =>
      change ((GuardedBinderFamily.existsActive order vars a b
        (compile order a b L (optionVars vars) φ).family).source s).eval bits = true ↔ _
      rw [GuardedBinderFamily.eval_existsActive]
      constructor
      · rintro ⟨i,hi,hb⟩
        rw [hr] at hi
        have ha := (ExplicitStructuredFO.eval_activeCircuit order x i).mp hi
        refine ⟨refInt x (slotRef order i),
          (coversIntegerActiveDomain order x hx _).mpr ⟨i,ha,rfl⟩,?_⟩
        have henv : (fun v => refInt x ((RefEnvironmentMachine.extend order ⟨s,i⟩).value v)) =
            extendInt (fun v => refInt x (s.value v)) (refInt x (slotRef order i)) := by
          funext v
          cases v <;> rfl
        simpa only [henv] using (ih (optionVars vars) (RefEnvironmentMachine.extend order ⟨s,i⟩)
          x hx bits hr).mp hb
      · rintro ⟨z,hz,hb⟩
        obtain ⟨i,hi,he⟩ := (coversIntegerActiveDomain order x hx z).mp hz
        refine ⟨i,?_,?_⟩
        · rw [hr]
          exact (ExplicitStructuredFO.eval_activeCircuit order x i).mpr hi
        apply (ih (optionVars vars) (RefEnvironmentMachine.extend order ⟨s,i⟩)
          x hx bits hr).mpr
        have henv : (fun v => refInt x ((RefEnvironmentMachine.extend order ⟨s,i⟩).value v)) =
            extendInt (fun v => refInt x (s.value v)) z := by
          funext v
          cases v <;> simp [RefEnvironmentMachine.extend,Structured.FiniteExpansion.extendReference,
            extendInt,he]
        rw [henv]
        exact hb

end
end RV.Extensions.UniformTC0.Routes.LIA.FormulaDescriptor
