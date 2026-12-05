module
public import Extensions.UniformTC0.Routes.Formula.BoundedEnvironmentFamily
public import Extensions.UniformTC0.Routes.Formula.PolynomialStructuredLeaf

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialFormulaDescriptor
open RV.Extensions Structured Machines DescriptorFamily GuardedBinderFamily
open RefEnvironmentMachine ExplicitOccurrenceSlots BoundedEnvironmentFamily
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n : Nat}

/-- Four concrete leaf compiler interfaces. No formula/quantifier machine is
an assumption: those are constructed below. A closed theorem must instantiate
all four fields with actual descriptors and source contracts. -/
structure Leaves (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n a b : Nat) where
  atom {v : Nat} {V : Type} (vars : Fin v ≃ V) (p : ArithAtom V) :
    Certified (n := n) order vars a b
  rel {v : Nat} {V : Type} (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) : Certified (n := n) order vars a b
  time {v : Nat} {V : Type} (vars : Fin v ≃ V) (x : V) :
    Certified (n := n) order vars a b
  data {v : Nat} {V : Type} (vars : Fin v ≃ V) (x : V) :
    Certified (n := n) order vars a b

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (a b : Nat)

def compile (L : Leaves order n a b) : {V : Type} → {v : Nat} →
    (vars : Fin v ≃ V) → FOFormula σ V → Certified (n := n) order vars a b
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

/-- Original source expansion, used only to state semantic equivalence. -/
def referenceSource {V : Type} (φ : FOFormula σ V) (s : Env σ n V) :
    StructuredCircuit σ n (Layout.capacity s.level) :=
  RealSourceDescriptor.realize (PolynomialStructuredLeaf.leaf order)
    (RealSourceDescriptor.describe (slotRef (n := n) order) φ s.value)

structure Correct (L : Leaves order n a b) : Prop where
  atom : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (p : ArithAtom V)
    (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool),
    ((L.atom vars p).family.source s).eval bits =
      (referenceSource order (.atom p) s).eval (Layout.project order bits)
  rel : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool),
    ((L.rel vars r z xs).family.source s).eval bits =
      (referenceSource order (.rel r z xs) s).eval (Layout.project order bits)
  time : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (x : V)
    (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool),
    ((L.time vars x).family.source s).eval bits =
      (referenceSource order (.time x) s).eval (Layout.project order bits)
  data : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (x : V)
    (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool),
    ((L.data vars x).family.source s).eval bits =
      (referenceSource order (.data x) s).eval (Layout.project order bits)

@[simp] theorem source_neg (L : Leaves order n a b) {V : Type} {v : Nat}
    (vars : Fin v ≃ V) (φ : FOFormula σ V) (s : Env σ n V) :
    ((compile order a b L vars (.neg φ)).family.source s) =
      .neg ((compile order a b L vars φ).family.source s) := rfl
@[simp] theorem source_conj (L : Leaves order n a b) {V : Type} {v : Nat}
    (vars : Fin v ≃ V) (φ ψ : FOFormula σ V) (s : Env σ n V) :
    ((compile order a b L vars (.conj φ ψ)).family.source s) =
      ThresholdCircuit.and2 ((compile order a b L vars φ).family.source s)
        ((compile order a b L vars ψ).family.source s) := rfl
@[simp] theorem source_ex (L : Leaves order n a b) {V : Type} {v : Nat}
    (vars : Fin v ≃ V) (φ : FOFormula σ (Option V)) (s : Env σ n V) :
    ((compile order a b L vars (.ex φ)).family.source s) = .const false := rfl

@[simp] theorem referenceSource_neg {V : Type} (φ : FOFormula σ V) (s : Env σ n V) :
    referenceSource order (.neg φ) s = .neg (referenceSource order φ s) := rfl
@[simp] theorem referenceSource_conj {V : Type} (φ ψ : FOFormula σ V) (s : Env σ n V) :
    referenceSource order (.conj φ ψ) s = ThresholdCircuit.and2
      (referenceSource order φ s) (referenceSource order ψ s) := by
  unfold referenceSource
  simp only [RealSourceDescriptor.describe,RealSourceDescriptor.realize,
    ThresholdCircuit.and2,ThresholdCircuit.andMany]
  congr 1
  funext i
  fin_cases i <;> rfl
@[simp] theorem referenceSource_ex {V : Type} (φ : FOFormula σ (Option V)) (s : Env σ n V) :
    referenceSource order (.ex φ) s = .const false := rfl
@[simp] theorem referenceSource_exAdom {V : Type} (φ : FOFormula σ (Option V))
    (s : Env σ n V) :
    referenceSource order (.exAdom φ) s = ThresholdCircuit.orMany (fun i =>
      ThresholdCircuit.and2 (ExplicitStructuredFO.activeCircuit order i)
        (referenceSource order φ (RefEnvironmentMachine.extend order ⟨s,i⟩))) := by
  unfold referenceSource
  simp only [RealSourceDescriptor.describe,RealSourceDescriptor.realize,
    ThresholdCircuit.orMany,ThresholdCircuit.and2,ThresholdCircuit.andMany]
  congr 1
  funext i
  congr 1
  funext j
  fin_cases j
  · rfl
  · change RealSourceDescriptor.realize _
        (RealSourceDescriptor.describe _ φ (FiniteExpansion.extendReference s.value (slotRef order i))) =
      RealSourceDescriptor.realize _
        (RealSourceDescriptor.describe _ φ (RefEnvironmentMachine.extend order ⟨s,i⟩).value)
    have he : FiniteExpansion.extendReference s.value (slotRef order i) =
        (RefEnvironmentMachine.extend order (⟨s,i⟩ : BoundInput σ n V)).value := by
      funext x
      cases x <;> rfl
    rw [he]

/-- Exact semantic preservation of the actual fixed-record formula compiler.
Only the four leaf correctness statements are parameters. In particular all
activity guards, binding updates and formula navigation are proved here. -/
theorem eval_compile (L : Leaves order n a b) (hL : Correct order a b L) :
    ∀ {V : Type} (φ : FOFormula σ V) {v : Nat} (vars : Fin v ≃ V)
      (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool),
    ((compile order a b L vars φ).family.source s).eval bits =
      (referenceSource order φ s).eval (Layout.project order bits) := by
  intro V φ
  induction φ with
  | atom p => intro v vars s bits; exact hL.atom vars p s bits
  | rel r z xs => intro v vars s bits; exact hL.rel vars r z xs s bits
  | time x => intro v vars s bits; exact hL.time vars x s bits
  | data x => intro v vars s bits; exact hL.data vars x s bits
  | neg φ ih =>
      intro v vars s bits
      rw [source_neg,referenceSource_neg]
      change Bool.not (((compile order a b L vars φ).family.source s).eval bits) =
        Bool.not ((referenceSource order φ s).eval (Layout.project order bits))
      rw [ih vars s bits]
  | conj φ ψ ihφ ihψ =>
      intro v vars s bits
      rw [source_conj,referenceSource_conj]
      apply Bool.eq_iff_iff.mpr
      rw [ThresholdCircuit.eval_and2,ThresholdCircuit.eval_and2,
        ihφ vars s bits,ihψ vars s bits]
  | ex φ ih => intro v vars s bits; rw [source_ex,referenceSource_ex]; rfl
  | exAdom φ ih =>
      intro v vars s bits
      apply Bool.eq_iff_iff.mpr
      change ((GuardedBinderFamily.existsActive order vars a b
        (compile order a b L (optionVars vars) φ).family).source s).eval bits = true ↔ _
      rw [GuardedBinderFamily.eval_existsActive,referenceSource_exAdom,ThresholdCircuit.eval_orMany]
      apply exists_congr
      intro i
      rw [ThresholdCircuit.eval_and2, ih (optionVars vars) (RefEnvironmentMachine.extend order ⟨s,i⟩) bits]

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialFormulaDescriptor
