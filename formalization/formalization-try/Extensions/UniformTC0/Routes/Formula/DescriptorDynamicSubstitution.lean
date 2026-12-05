module
public import Extensions.UniformTC0.Routes.Formula.DescriptorSubstitutionCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorDynamicSubstitution
open RV.Extensions ThresholdCircuit Machines DescriptorQueryMachine DescriptorBinary
open Arithmetic.ArithmeticSourceDescriptor
open DescriptorSubstitution
noncomputable section
variable {S T : Type} {m p u w : Nat}

/-- Substitution whose leaf circuits are selected from context retained in the
outer state.  The stability premise is exactly what is needed when an outer
child step descends below a non-input gate. -/
def contract (D : Descriptor S m) (E : Descriptor T p) (root : S → T)
    (R : WordLinearWitness (nodeEncoding D.fields) (nodeEncoding E.fields) root)
    (H : SourceContract D u) (K : SourceContract E w)
    (feed : S → Fin u → ThresholdCircuit w)
    (stable : ∀ {C s}, H.Related C s →
      ∀ i : Fin (Arithmetic.ArithmeticSourceDescriptor.arity C), feed (D.child s i.val) = feed s)
    (hroot : ∀ {i s}, H.Related (.input i) s → K.Related (feed s i) (root s)) :
    SourceContract (DescriptorSubstitution.descriptor D E root R) w where
  Related C s :=
    (s.stage.val = 0 ∧ ∃ A, H.Related A s.left ∧ C = subst (feed s.left) A) ∨
    (s.stage.val ≠ 0 ∧ K.Related C s.right)
  tag := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      cases A with
      | input i => simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag, subst] using K.tag (hroot ha)
      | const b => simp [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag, subst]
      | neg A => simp [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag, subst]
      | threshold a t c => simp [DescriptorSubstitution.descriptor,
          DescriptorSubstitution.metadata, hz, ht, sourceTag, subst]
    · simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata, hz] using K.tag ha
  arity := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      have hh := H.arity ha
      cases A with
      | input i => simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag, subst] using K.arity (hroot ha)
      | const b => simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag, subst, Arithmetic.ArithmeticSourceDescriptor.arity] using hh
      | neg A => simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag, subst, Arithmetic.ArithmeticSourceDescriptor.arity] using hh
      | threshold a t c => simpa [DescriptorSubstitution.descriptor,
          DescriptorSubstitution.metadata, hz, ht, sourceTag, subst,
          Arithmetic.ArithmeticSourceDescriptor.arity] using hh
    · simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata, hz] using K.arity ha
  cutoff := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      have hh := H.cutoff ha
      cases A with
      | input i => simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag, subst] using K.cutoff (hroot ha)
      | const b => simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag, subst, Arithmetic.ArithmeticSourceDescriptor.cutoff] using hh
      | neg A => simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag, subst, Arithmetic.ArithmeticSourceDescriptor.cutoff] using hh
      | threshold a t c => simpa [DescriptorSubstitution.descriptor,
          DescriptorSubstitution.metadata, hz, ht, sourceTag, subst,
          Arithmetic.ArithmeticSourceDescriptor.cutoff] using hh
    · simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata, hz] using K.cutoff ha
  input := by
    rintro i s (⟨hz,A,ha,he⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      cases A with
      | input j =>
        have hk := hroot ha
        have he' : feed s.left j = .input i := he.symm
        rw [he'] at hk
        simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag] using K.input hk
      | const b => cases he
      | neg A => cases he
      | threshold a t c => cases he
    · simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata, hz] using K.input ha
  constant := by
    rintro b s (⟨hz,A,ha,he⟩ | ⟨hz,ha⟩)
    · have ht := H.tag ha
      cases A with
      | input j =>
        have hk := hroot ha
        have he' : feed s.left j = .const b := he.symm
        rw [he'] at hk
        simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag] using K.constant hk
      | const c =>
        cases he
        simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata,
          hz, ht, sourceTag] using H.constant ha
      | neg A => cases he
      | threshold a t c => cases he
    · simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.metadata, hz] using K.constant ha
  child := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩) i
    · have ht := H.tag ha
      cases A with
      | input j =>
        right
        refine ⟨by simp [DescriptorSubstitution.descriptor,
          DescriptorSubstitution.child, hz, ht, sourceTag], ?_⟩
        simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.child,
          hz, ht, sourceTag, subst] using K.child (hroot ha) i
      | const b => exact Fin.elim0 i
      | neg A =>
        left
        refine ⟨by simp [DescriptorSubstitution.descriptor,
          DescriptorSubstitution.child, hz, ht, sourceTag], A, ?_, ?_⟩
        · simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.child,
            hz, ht, sourceTag, Arithmetic.ArithmeticSourceDescriptor.child] using H.child ha i
        · simp only [Arithmetic.ArithmeticSourceDescriptor.child, subst,
            DescriptorSubstitution.descriptor, DescriptorSubstitution.child, hz,
            ht, sourceTag, if_pos]
          norm_num
          rw [stable ha i]
      | threshold a t c =>
        left
        refine ⟨by simp [DescriptorSubstitution.descriptor,
          DescriptorSubstitution.child, hz, ht, sourceTag], c i, ?_, ?_⟩
        · simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.child,
            hz, ht, sourceTag, Arithmetic.ArithmeticSourceDescriptor.child] using H.child ha i
        · simp only [Arithmetic.ArithmeticSourceDescriptor.child, subst,
            DescriptorSubstitution.descriptor, DescriptorSubstitution.child, hz,
            ht, sourceTag, if_pos]
          norm_num
          rw [stable ha i]
    · right
      refine ⟨by simp [DescriptorSubstitution.descriptor, DescriptorSubstitution.child, hz], ?_⟩
      simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.child, hz] using K.child ha i
  exponent_child := by
    rintro C s (⟨hz,A,ha,rfl⟩ | ⟨hz,ha⟩) i
    · have ht := H.tag ha
      cases A with
      | input j => simp [DescriptorSubstitution.descriptor, DescriptorSubstitution.child,
          hz, ht, sourceTag]
      | const b => exact Fin.elim0 i
      | neg A => simpa [DescriptorSubstitution.descriptor, DescriptorSubstitution.child,
          hz, ht, sourceTag] using H.exponent_child ha i
      | threshold a t c => simpa [DescriptorSubstitution.descriptor,
          DescriptorSubstitution.child, hz, ht, sourceTag] using H.exponent_child ha i
    · simp [DescriptorSubstitution.descriptor, DescriptorSubstitution.child, hz]

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorDynamicSubstitution
