module

public import Extensions.UniformTC0.Routes.Formula.DescriptorBinary

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorBinary
open RV.Extensions DescriptorQueryMachine
noncomputable section
variable {S T : Type} {m p w : Nat}

def source (cutoff : Nat) (left right : ThresholdCircuit w) (stage : Fin 3) : ThresholdCircuit w :=
  if stage.val = 0 then .threshold 2 cutoff ![left,right]
  else if stage.val = 1 then left else right

/-- Exact binary source composition, with both parked component states
certified. Its allocation exponent is carried by the left component. -/
def contract (D : Descriptor S m) (E : Descriptor T p) (cutoff : Nat)
    (H : SourceContract D w) (K : SourceContract E w) :
    SourceContract (descriptor D E cutoff) w where
  Related C s := ∃ A B, H.Related A s.left ∧ K.Related B s.right ∧
    C = source cutoff A B s.stage
  tag := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩
    fin_cases j
    · rfl
    · simpa [source, descriptor, metadata] using H.tag ha
    · simpa [source, descriptor, metadata] using K.tag hb
  arity := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩
    fin_cases j
    · rfl
    · simpa [source, descriptor, metadata] using H.arity ha
    · simpa [source, descriptor, metadata] using K.arity hb
  cutoff := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩
    fin_cases j
    · rfl
    · simpa [source, descriptor, metadata] using H.cutoff ha
    · simpa [source, descriptor, metadata] using K.cutoff hb
  input := by
    rintro i ⟨l,r,j⟩ ⟨A,B,ha,hb,he⟩
    fin_cases j
    · simp [source] at he
    · simp [source] at he
      subst A
      simpa [descriptor, metadata] using H.input ha
    · simp [source] at he
      subst B
      simpa [descriptor, metadata] using K.input hb
  constant := by
    rintro b ⟨l,r,j⟩ ⟨A,B,ha,hb,he⟩
    fin_cases j
    · simp [source] at he
    · simp [source] at he
      subst A
      simpa [descriptor, metadata] using H.constant ha
    · simp [source] at he
      subst B
      simpa [descriptor, metadata] using K.constant hb
  child := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩ i
    fin_cases j
    · have hi : i.val < 2 := i.isLt
      have hcases : i.val = 0 ∨ i.val = 1 := by omega
      rcases hcases with hz | ho
      · have hi0 : i = (0 : Fin 2) := Fin.ext hz
        subst i
        exact ⟨A,B,ha,hb,by simp [source, descriptor, child,
          Arithmetic.ArithmeticSourceDescriptor.child]⟩
      · have hi1 : i = (1 : Fin 2) := Fin.ext ho
        subst i
        exact ⟨A,B,ha,hb,by simp [source, descriptor, child,
          Arithmetic.ArithmeticSourceDescriptor.child]⟩
    · exact ⟨Arithmetic.ArithmeticSourceDescriptor.child A i, B,
        H.child ha i,hb,by simp [source, descriptor, child]⟩
    · exact ⟨A, Arithmetic.ArithmeticSourceDescriptor.child B i,
        ha,K.child hb i,by simp [source, descriptor, child]⟩
  exponent_child := by
    rintro C ⟨l,r,j⟩ ⟨A,B,ha,hb,rfl⟩ i
    fin_cases j
    · simp [descriptor, child]
    · simpa [descriptor, child] using H.exponent_child ha i
    · simp [descriptor, child]

theorem related_root (D : Descriptor S m) (E : Descriptor T p) (cutoff : Nat)
    (H : SourceContract D w) (K : SourceContract E w)
    {A B : ThresholdCircuit w} {l : S} {r : T}
    (ha : H.Related A l) (hb : K.Related B r) :
    (contract D E cutoff H K).Related (.threshold 2 cutoff ![A,B]) ⟨l,r,0⟩ :=
  ⟨A,B,ha,hb,rfl⟩

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorBinary
