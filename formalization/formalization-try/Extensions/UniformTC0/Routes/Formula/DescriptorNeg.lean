module

public import Extensions.UniformTC0.Routes.Formula.DescriptorBinaryCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorNeg
open RV.Extensions DescriptorQueryMachine DescriptorBinary
noncomputable section
variable {S T : Type} {m p w : Nat}

def source (left right : ThresholdCircuit w) (stage : Fin 3) : ThresholdCircuit w :=
  if stage.val = 0 then .neg left
  else if stage.val = 1 then left else right

/-- Unary negation uses the same actual record transitions as binary composition.
The unused right state stays certified and never needs to be fabricated. -/
def descriptor (D : Descriptor S m) (E : Descriptor T p) :
    Descriptor (State S T) (m+(p+1)) :=
  { DescriptorBinary.descriptor D E 0 with
    tag := metadata 2 D.tag E.tag
    arity := metadata 1 D.arity E.arity
    tagMachine := metadataWitness D E 2 D.tagMachine E.tagMachine
    arityMachine := metadataWitness D E 1 D.arityMachine E.arityMachine }

def contract (D : Descriptor S m) (E : Descriptor T p)
    (H : SourceContract D w) (K : SourceContract E w) :
    SourceContract (descriptor D E) w where
  Related C s := ∃ A B, H.Related A s.left ∧ K.Related B s.right ∧
    C = source A B s.stage
  tag := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩
    fin_cases j
    · rfl
    · simpa [source, descriptor, DescriptorBinary.descriptor, metadata] using H.tag ha
    · simpa [source, descriptor, DescriptorBinary.descriptor, metadata] using K.tag hb
  arity := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩
    fin_cases j
    · rfl
    · simpa [source, descriptor, DescriptorBinary.descriptor, metadata] using H.arity ha
    · simpa [source, descriptor, DescriptorBinary.descriptor, metadata] using K.arity hb
  cutoff := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩
    fin_cases j
    · rfl
    · simpa [source, descriptor, DescriptorBinary.descriptor, metadata] using H.cutoff ha
    · simpa [source, descriptor, DescriptorBinary.descriptor, metadata] using K.cutoff hb
  input := by
    rintro i ⟨l,r,j⟩ ⟨A,B,ha,hb,he⟩
    fin_cases j
    · simp [source] at he
    · simp [source] at he
      subst A
      simpa [descriptor, DescriptorBinary.descriptor, metadata] using H.input ha
    · simp [source] at he
      subst B
      simpa [descriptor, DescriptorBinary.descriptor, metadata] using K.input hb
  constant := by
    rintro b ⟨l,r,j⟩ ⟨A,B,ha,hb,he⟩
    fin_cases j
    · simp [source] at he
    · simp [source] at he
      subst A
      simpa [descriptor, DescriptorBinary.descriptor, metadata] using H.constant ha
    · simp [source] at he
      subst B
      simpa [descriptor, DescriptorBinary.descriptor, metadata] using K.constant hb
  child := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩ i
    fin_cases j
    · have hi : i = (0 : Fin 1) := by
        apply Fin.ext
        have hi : i.val < 1 := i.isLt
        simp only [Fin.val_zero]
        omega
      subst i
      exact ⟨A,B,ha,hb,by simp [source, descriptor, DescriptorBinary.descriptor,
        child, Arithmetic.ArithmeticSourceDescriptor.child]⟩
    · exact ⟨Arithmetic.ArithmeticSourceDescriptor.child A i, B,
        H.child ha i,hb,by simp [source, descriptor, DescriptorBinary.descriptor, child]⟩
    · exact ⟨A, Arithmetic.ArithmeticSourceDescriptor.child B i,
        ha,K.child hb i,by simp [source, descriptor, DescriptorBinary.descriptor, child]⟩
  exponent_child := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩ i
    fin_cases j
    · simp [descriptor, DescriptorBinary.descriptor, child]
    · simpa [descriptor, DescriptorBinary.descriptor, child] using H.exponent_child ha i
    · simp [descriptor, DescriptorBinary.descriptor, child]

theorem related_root (D : Descriptor S m) (E : Descriptor T p)
    (H : SourceContract D w) (K : SourceContract E w)
    {A B : ThresholdCircuit w} {l : S} {r : T}
    (ha : H.Related A l) (hb : K.Related B r) :
    (contract D E H K).Related (.neg A) ⟨l,r,0⟩ :=
  ⟨A,B,ha,hb,rfl⟩

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorNeg
