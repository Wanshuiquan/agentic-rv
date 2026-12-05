module
public import Extensions.UniformTC0.Routes.Formula.DescriptorSubstitution

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorSubstitution
open RV.Extensions ThresholdCircuit Machines DescriptorQueryMachine DescriptorBinary
open Arithmetic.ArithmeticSourceDescriptor
noncomputable section
variable {S T : Type} {m p u w : Nat}

/-- Substitution preserves a concrete semantic source contract. The only
bridge obligation says which leaf circuit is selected at an outer input;
the selection machine itself is an explicit argument of `descriptor`. -/
def contract (D : Descriptor S m) (E : Descriptor T p) (root : S → T)
    (R : WordLinearWitness (nodeEncoding D.fields) (nodeEncoding E.fields) root)
    (H : SourceContract D u) (K : SourceContract E w)
    (feed : Fin u → ThresholdCircuit w)
    (hroot : ∀ {i s}, H.Related (.input i) s → K.Related (feed i) (root s)) :
    SourceContract (descriptor D E root R) w where
  Related C s :=
    (s.stage.val = 0 ∧ ∃ A, H.Related A s.left ∧ C = subst feed A) ∨
    (s.stage.val ≠ 0 ∧ K.Related C s.right)
  tag := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      cases A with
      | input i => simpa [descriptor, metadata, hz, ht, sourceTag, subst] using K.tag (hroot ha)
      | const b => simp [descriptor, metadata, hz, ht, sourceTag, subst]
      | neg A => simp [descriptor, metadata, hz, ht, sourceTag, subst]
      | threshold a t c => simp [descriptor, metadata, hz, ht, sourceTag, subst]
    · simpa [descriptor, metadata, hz] using K.tag ha
  arity := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      have hh := H.arity ha
      cases A with
      | input i => simpa [descriptor, metadata, hz, ht, sourceTag, subst] using K.arity (hroot ha)
      | const b => simpa [descriptor, metadata, hz, ht, sourceTag, subst, arity] using hh
      | neg A => simpa [descriptor, metadata, hz, ht, sourceTag, subst, arity] using hh
      | threshold a t c => simpa [descriptor, metadata, hz, ht, sourceTag, subst, arity] using hh
    · simpa [descriptor, metadata, hz] using K.arity ha
  cutoff := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      have hh := H.cutoff ha
      cases A with
      | input i => simpa [descriptor, metadata, hz, ht, sourceTag, subst] using K.cutoff (hroot ha)
      | const b => simpa [descriptor, metadata, hz, ht, sourceTag, subst, cutoff] using hh
      | neg A => simpa [descriptor, metadata, hz, ht, sourceTag, subst, cutoff] using hh
      | threshold a t c => simpa [descriptor, metadata, hz, ht, sourceTag, subst, cutoff] using hh
    · simpa [descriptor, metadata, hz] using K.cutoff ha
  input := by
    rintro i s (⟨hz,A,ha,he⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      cases A with
      | input j =>
        have hk := hroot ha
        have he' : feed j = .input i := he.symm
        rw [he'] at hk
        simpa [descriptor, metadata, hz, ht, sourceTag] using K.input hk
      | const b => cases he
      | neg A => cases he
      | threshold a t c => cases he
    · simpa [descriptor, metadata, hz] using K.input ha
  constant := by
    rintro b s (⟨hz,A,ha,he⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      cases A with
      | input j =>
        have hk := hroot ha
        have he' : feed j = .const b := he.symm
        rw [he'] at hk
        simpa [descriptor, metadata, hz, ht, sourceTag] using K.constant hk
      | const c =>
        cases he
        simpa [descriptor, metadata, hz, ht, sourceTag] using H.constant ha
      | neg A => cases he
      | threshold a t c => cases he
    · simpa [descriptor, metadata, hz] using K.constant ha
  child := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩) i
    · have ht := H.tag ha
      cases A with
      | input j =>
        right
        refine ⟨by simp [descriptor, child, hz, ht, sourceTag], ?_⟩
        simpa [descriptor, child, hz, ht, sourceTag, subst] using K.child (hroot ha) i
      | const b => exact Fin.elim0 i
      | neg A =>
        left
        refine ⟨by simp [descriptor, child, hz, ht, sourceTag], A, ?_, rfl⟩
        simpa [descriptor, child, hz, ht, sourceTag, Arithmetic.ArithmeticSourceDescriptor.child] using H.child ha i
      | threshold a t c =>
        left
        refine ⟨by simp [descriptor, child, hz, ht, sourceTag], c i, ?_, rfl⟩
        simpa [descriptor, child, hz, ht, sourceTag, Arithmetic.ArithmeticSourceDescriptor.child] using H.child ha i
    · right
      refine ⟨by simp [descriptor, child, hz], ?_⟩
      simpa [descriptor, child, hz] using K.child ha i
  exponent_child := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩) i
    · have ht := H.tag ha
      cases A with
      | input j => simp [descriptor, child, hz, ht, sourceTag]
      | const b => exact Fin.elim0 i
      | neg A => simpa [descriptor, child, hz, ht, sourceTag] using H.exponent_child ha i
      | threshold a t c => simpa [descriptor, child, hz, ht, sourceTag] using H.exponent_child ha i
    · simp [descriptor, child, hz]

theorem related_root (D : Descriptor S m) (E : Descriptor T p) (root : S → T)
    (R : WordLinearWitness (nodeEncoding D.fields) (nodeEncoding E.fields) root)
    (H : SourceContract D u) (K : SourceContract E w)
    (feed : Fin u → ThresholdCircuit w)
    (hroot : ∀ {i s}, H.Related (.input i) s → K.Related (feed i) (root s))
    {C : ThresholdCircuit u} {s : S} (h : H.Related C s) :
    (contract D E root R H K feed hroot).Related (subst feed C) ⟨s,root s,0⟩ :=
  Or.inl ⟨rfl,C,h,rfl⟩

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorSubstitution
