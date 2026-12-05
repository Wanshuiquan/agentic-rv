module
public import Extensions.UniformTC0.Routes.Formula.DescriptorContext
public import Extensions.UniformTC0.Routes.Formula.DescriptorSubstitutionCorrect
public import Extensions.UniformTC0.Routes.Formula.WordComparisonDescriptorQuery
public import Extensions.UniformTC0.Routes.Formula.PolynomialLeafFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.WordComparisonFamily
open RV.Extensions Structured Machines DescriptorQueryMachine DescriptorFamily
open RefEnvironmentMachine RefEnvironmentCarrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

abbrev Context (σ : Vocabulary) (n : Nat) (V : Type) :=
  DescriptorContext.State (Env σ n V) Arithmetic.WordComparisonDescriptorQuery.State

def outer (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :=
  DescriptorContext.descriptor (fields (n := n) order vars) Arithmetic.WordComparisonDescriptorQuery.descriptor

def replacementQuery (s : Context σ n V) : Env σ n V × Nat :=
  (s.context,s.node.index+s.node.index+s.node.side)

def replacementWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (nodeEncoding (outer (n := n) order vars).fields)
      (rawEncoding order vars) replacementQuery := by
  let C := DescriptorContext.contextWitness (fields (n := n) order vars) Arithmetic.WordComparisonDescriptorQuery.descriptor
  let N := DescriptorContext.nodeWitness (fields (n := n) order vars)
    Arithmetic.WordComparisonDescriptorQuery.descriptor
  let J := N.comp (Arithmetic.WordComparisonDescriptorQuery.nodeField 4)
  let B := N.comp (Arithmetic.WordComparisonDescriptorQuery.nodeField 3)
  let I := NumericAdapter.add (NumericAdapter.add J J) B
  let f := fun i (s : Context σ n V) => rawFields order vars (replacementQuery s) i
  have F : ∀ i, WordLinearWitness (nodeEncoding (outer order vars).fields)
      Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (C.comp (fieldWitness order vars j)).outputCongr Computability.encodeNat
        (f (j.castAdd 1)) (by intro s; simp [f,rawFields,replacementQuery])
    · simp only [f,rawFields,Fin.append_right]
      exact Fin.cases I (fun j => Fin.elim0 j) j
  exact (WordLinearWitness.record _ f F).outputCongr (rawEncoding order vars)
    replacementQuery (by intro s; rfl)

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (F : Family (rawEncoding (n := n) order vars) (Layout.width σ n) (fun q => q.1.level))

def replacement (s : Context σ n V) : F.State := F.root (replacementQuery s)

def descriptor := DescriptorSubstitution.descriptor (outer order vars) F.descriptor
  (replacement order vars F) ((replacementWitness order vars).comp F.rootMachine)

def fixedContract (wordWidth : Env σ n V → Nat) (a b k : Nat)
    (value : V → ValueRef σ n (Layout.capacity k)) :
    SourceContract (descriptor order vars F) (Layout.width σ n k) := by
  let s : Env σ n V := ⟨k,value⟩
  let H := DescriptorContext.contract (fields order vars) Arithmetic.WordComparisonDescriptorQuery.descriptor
    (Arithmetic.WordComparisonDescriptorQuery.contract (wordWidth s) (a+b*k)) s
  let feed : Fin (wordWidth s+wordWidth s) → ThresholdCircuit (Layout.width σ n k) :=
    Fin.addCases (fun i => F.source (s,i.val+i.val))
      (fun i => F.source (s,i.val+i.val+1))
  refine DescriptorSubstitution.contract (outer order vars) F.descriptor
    (replacement order vars F) ((replacementWitness order vars).comp F.rootMachine)
    H (F.contract k) feed ?_
  intro i state h
  rcases state with ⟨context,node⟩
  rcases h with ⟨hc,d,he,hn⟩
  dsimp at hc hn
  subst context
  subst node
  cases d <;> try cases he
  rename_i side j
  cases side
  · simpa [feed,Arithmetic.WordComparisonDescriptor.inputIndex,replacement,replacementQuery,
      Arithmetic.WordComparisonDescriptorQuery.ofNode,Arithmetic.WordComparisonMachine.code]
      using F.related (s,j.val+j.val)
  · change (F.contract k).Related
      ((Fin.addCases (motive := fun _ => ThresholdCircuit (Layout.width σ n k)) (fun i : Fin (wordWidth s) => F.source (s,i.val+i.val))
        (fun i : Fin (wordWidth s) => F.source (s,i.val+i.val+1))) (Fin.natAdd (wordWidth s) j))
      (F.root (s,j.val+j.val+1))
    rw [Fin.addCases_right]
    exact F.related (s,j.val+j.val+1)

def contract (wordWidth : Env σ n V → Nat) (a b k : Nat) :
    SourceContract (descriptor order vars F) (Layout.width σ n k) :=
  DescriptorContext.unionContract _ (fixedContract order vars F wordWidth a b k)

def outerRoot (r : Arithmetic.WordComparisonDescriptorQuery.Root) (wordWidth : Env σ n V → Nat) (a b : Nat)
    (s : Env σ n V) : Context σ n V :=
  ⟨s,Arithmetic.WordComparisonDescriptorQuery.rootState r (a+b*s.level) (wordWidth s)⟩

def outerRootWitness (r : Arithmetic.WordComparisonDescriptorQuery.Root) (wordWidth : Env σ n V → Nat) (a b : Nat)
    (W : WordLinearWitness (encoding order vars) Computability.encodeNat wordWidth) :
    WordLinearWitness (encoding order vars) (nodeEncoding (outer (n := n) order vars).fields)
      (outerRoot r wordWidth a b) := by
  let C := (WordLinearWitness.record (1+v*5) (fun i (s : Env σ n V) => fields order vars s i)
    (fieldWitness order vars)).outputCongr (encoding order vars) id (by intro s; rfl)
  let P := (RefEnvironmentCarrier.powerWitness (n := n) order vars a b 1).outputCongr
    Computability.encodeNat (fun s => 2^(a+b*s.level)) (by intro s; simp)
  exact DescriptorContext.rootWitness (fields order vars) Arithmetic.WordComparisonDescriptorQuery.descriptor C
    (Arithmetic.WordComparisonDescriptorQuery.rootWitness r _ _ P W)

def source (r : Arithmetic.WordComparisonDescriptorQuery.Root) (wordWidth : Env σ n V → Nat) (s : Env σ n V) :
    ThresholdCircuit (Layout.width σ n s.level) :=
  ThresholdCircuit.subst (Fin.addCases (fun i => F.source (s,i.val+i.val))
    (fun i => F.source (s,i.val+i.val+1))) (Arithmetic.WordComparisonDescriptor.realize (Arithmetic.WordComparisonDescriptorQuery.rootNode r (wordWidth s)))

def family (r : Arithmetic.WordComparisonDescriptorQuery.Root) (wordWidth : Env σ n V → Nat) (a b : Nat)
    (W : WordLinearWitness (encoding order vars) Computability.encodeNat wordWidth) :
    Family (encoding (n := n) order vars) (Layout.width σ n) Env.level where
  State := DescriptorBinary.State (Context σ n V) F.State
  fieldCount := ((1+v*5)+5)+(F.fieldCount+1)
  descriptor := descriptor order vars F
  root s := ⟨outerRoot r wordWidth a b s,replacement order vars F (outerRoot r wordWidth a b s),0⟩
  rootMachine := DescriptorSubstitution.rootWitness (outer order vars) F.descriptor
    (replacement order vars F) ((replacementWitness order vars).comp F.rootMachine)
    (outerRootWitness order vars r wordWidth a b W)
  source := source order vars F r wordWidth
  contract := contract order vars F wordWidth a b
  related s := by
    refine ⟨s.value,?_⟩
    exact Or.inl ⟨rfl,_,⟨rfl,Arithmetic.WordComparisonDescriptorQuery.rootNode r (wordWidth s),rfl,rfl⟩,rfl⟩

@[simp] theorem family_exponent (r : Arithmetic.WordComparisonDescriptorQuery.Root) (wordWidth : Env σ n V → Nat) (a b : Nat)
    (W : WordLinearWitness (encoding order vars) Computability.encodeNat wordWidth)
    (s : Env σ n V) :
    (family order vars F r wordWidth a b W).descriptor.exponent
      ((family order vars F r wordWidth a b W).root s) = a+b*s.level := rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.WordComparisonFamily
