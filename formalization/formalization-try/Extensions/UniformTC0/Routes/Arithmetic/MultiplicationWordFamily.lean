module
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryRoot
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationWordFamilySemantics
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapFamily
public import Extensions.UniformTC0.Routes.Formula.DescriptorChoice
public import Extensions.UniformTC0.Routes.Formula.PolynomialRootMachine

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationWordFamily
open RV.Extensions Structured ThresholdCircuit Machines
open Formula Formula.DescriptorQueryMachine Formula.DescriptorFamily
open Formula.RefEnvironmentMachine Formula.RefEnvironmentCarrier
open Formula.BoundedWordFamily
open DyadicExplicitMultiplication DyadicMultiplicationNumeric
open MultiplicationQueryDescriptor MultiplicationQueryRoot
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type} {k : Env σ n V → Nat}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

abbrev Bits := Formula.InterleavedBitFamily.Bits (n := n) order vars

def operandIndexWitness
    (P : WordLinearWitness (rawEncoding (n := n) order vars) Computability.encodeNat
      (fun q : Env σ n V × Nat => 2^(k q.1))) :
    WordLinearWitness (rawEncoding (n := n) order vars) Computability.encodeNat
      (fun q : Env σ n V × Nat => q.2 % 2^(k q.1)) :=
  NumericAdapter.low P (RefEnvironmentCarrier.slotWitness (n := n) order vars)

def concatBits (L R : Word order vars (fun s => 2^(k s))) : Bits (n := n) order vars := by
  let P := (RefEnvironmentCarrier.parentWitness (n := n) order vars).comp L.widthWitness
  let J := operandIndexWitness order vars P
  let M := Formula.InterleavedBitFamily.indexWitness order vars J
  exact choose (NumericAdapter.less (RefEnvironmentCarrier.slotWitness (n := n) order vars) P)
    (reindex L.bits.family (fun q : Env σ n V × Nat => (q.1,q.2 % 2^(k q.1))) M)
    (reindex R.bits.family (fun q : Env σ n V × Nat => (q.1,q.2 % 2^(k q.1))) M)

theorem concatBits_source (L R : Word order vars (fun s => 2^(k s)))
    (s : Env σ n V) (i : Fin (columnSlots (k s))) :
    (concatBits order vars L R).source (s,i.val) =
      SignedRationalSource.multiplierFeed
        (L.toWord order vars s).bit (R.toWord order vars s).bit i := by
  let j := Fin.cast (columnSlots_eq (k s)) i
  have hi : i = Fin.cast (columnSlots_eq (k s)).symm j := by apply Fin.ext; rfl
  rw [hi]
  refine Fin.addCases (motive := fun j : Fin (2^(k s)+2^(k s)) =>
    (concatBits order vars L R).source
        (s,(Fin.cast (columnSlots_eq (k s)).symm j).val) =
      SignedRationalSource.multiplierFeed
        (L.toWord order vars s).bit (R.toWord order vars s).bit
          (Fin.cast (columnSlots_eq (k s)).symm j))
    (fun a => ?_) (fun b => ?_) j
  · simp only [concatBits,choose_source,reindex,Function.comp_apply,Fin.val_cast,
      SignedRationalSource.multiplierFeed,Word.toWord]
    rw [show (Fin.cast _ (Fin.castAdd (2^(k s)) a)) =
      Fin.castAdd (2^(k s)) a by apply Fin.ext; rfl]
    rw [Fin.append_left,if_pos (by simp [a.isLt])]
    congr 2
    simpa using Nat.mod_eq_of_lt a.isLt
  · simp only [concatBits,choose_source,reindex,Function.comp_apply,Fin.val_cast,
      SignedRationalSource.multiplierFeed,Word.toWord]
    rw [show (Fin.cast _ (Fin.natAdd (2^(k s)) b)) =
      Fin.natAdd (2^(k s)) b by apply Fin.ext; rfl]
    rw [Fin.append_right,if_neg (by simp)]
    change R.bits.family.source (s,(2^(k s)+b.val)%2^(k s)) =
      R.bits.family.source (s,b.val)
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt b.isLt]

def Context := Formula.DescriptorContext.State (Env σ n V)
  MultiplicationQueryDescriptor.State

def outer := Formula.DescriptorContext.descriptor (RefEnvironmentMachine.fields (n := n) order vars)
  (MultiplicationQueryDescriptor.descriptor σ n)

def replacementQuery (s : Context (σ := σ) (n := n) (V := V)) : Env σ n V × Nat :=
  (s.context,MultiplicationQueryDescriptor.sourceInput σ n s.node)

def replacementWitness (L R : Word order vars (fun s => 2^(k s))) :
    WordLinearWitness (nodeEncoding (outer (σ := σ) (n := n) order vars).fields)
      (rawEncoding (n := n) order vars) (replacementQuery (σ := σ) (n := n)) :=
  (AdditionGapFamily.leafQueryWitness (RefEnvironmentMachine.fields (n := n) order vars)
    (MultiplicationQueryDescriptor.descriptor σ n)).outputCongr
      (rawEncoding (n := n) order vars) (replacementQuery (σ := σ) (n := n)) (by intro s; rfl)

def replacement (L R : Word order vars (fun s => 2^(k s)))
    (s : Context (σ := σ) (n := n) (V := V)) : (concatBits order vars L R).State :=
  (concatBits order vars L R).root (replacementQuery s)

def descriptor (L R : Word order vars (fun s => 2^(k s))) :=
  Formula.DescriptorSubstitution.descriptor (outer (σ := σ) (n := n) order vars)
    (concatBits order vars L R).descriptor (replacement order vars L R)
    ((replacementWitness order vars L R).comp (concatBits order vars L R).rootMachine)

def rootQueryWitness (L : Word order vars (fun s => 2^(k s))) :
    WordLinearWitness (rawEncoding (n := n) order vars)
      (MultiplicationQueryAddress.encoding σ n)
      (fun q : Env σ n V × Nat => (k q.1,0,q.2)) := by
  let P := RefEnvironmentCarrier.parentWitness (n := n) order vars
  let K0 := P.comp L.widthWitness
  let E := K0.outputCongr (fun e => Computability.encodeNat (2^e))
    (fun q : Env σ n V × Nat => k q.1) (by intro q; rfl)
  let A := (PowerAffine.witness 0 0 3 (Model.Timed.widthOffset σ n)).reindex
    (fun e => Computability.encodeNat (2^e)) id (by intro e; simp)
  let K1 := E.comp A
  let W := K1.outputCongr Computability.encodeNat
    (fun q : Env σ n V × Nat => Layout.width σ n (k q.1)) (by
      intro q
      simp only [Function.comp_apply,id_eq]
      rw [Model.Timed.width_eq_pow]
      apply congrArg Computability.encodeNat
      apply congrArg (fun e : Nat => 2^e)
      omega)
  let I := RefEnvironmentCarrier.slotWitness (n := n) order vars
  let f : Fin 3 → (Env σ n V × Nat) → Nat := fun i q =>
    MultiplicationQueryAddress.fields σ n (k q.1,0,q.2) i
  have F : ∀ i, WordLinearWitness (rawEncoding (n := n) order vars)
      Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i) i
    · exact W.outputCongr Computability.encodeNat (f 0) (by intro q; rfl)
    · exact (Formula.DescriptorBinary.literal _ 0).outputCongr
        Computability.encodeNat (f 1) (by intro q; rfl)
    · exact I.outputCongr Computability.encodeNat (f 2) (by intro q; rfl)
  exact (WordLinearWitness.record 3 f F).outputCongr
    (MultiplicationQueryAddress.encoding σ n)
    (fun q : Env σ n V × Nat => (k q.1,0,q.2)) (by
      intro q
      exact MultiplicationQueryAddress.encode_fields σ n (k q.1,0,q.2))

def outerRoot (q : Env σ n V × Nat) : Context (σ := σ) (n := n) (V := V) :=
  ⟨q.1,rawRoot (k q.1) q.2⟩

def outerRootWitness (L : Word order vars (fun s => 2^(k s))) :
    WordLinearWitness (rawEncoding (n := n) order vars)
      (nodeEncoding (outer (σ := σ) (n := n) order vars).fields) (outerRoot (k := k)) :=
  Formula.DescriptorContext.rootWitness (RefEnvironmentMachine.fields (n := n) order vars)
    (MultiplicationQueryDescriptor.descriptor σ n)
    (RefEnvironmentCarrier.parentWitness (n := n) order vars)
    (MultiplicationQueryRoot.witness (fun q => k q.1) Prod.snd
      (rootQueryWitness order vars L))

def productFamily (L R : Word order vars (fun s => 2^(k s))) :
    Family (rawEncoding (n := n) order vars) (Layout.width σ n) (fun q : Env σ n V × Nat => q.1.level) := by
  let H := concatBits order vars L R
  let D := MultiplicationQueryDescriptor.descriptor σ n
  let CD := outer (σ := σ) (n := n) order vars
  let QW := replacementWitness order vars L R
  let RR := QW.comp H.rootMachine
  let SD := descriptor order vars L R
  exact {
    State := Formula.DescriptorBinary.State (Context (σ := σ) (n := n) (V := V)) H.State
    fieldCount := ((1+v*5)+8)+(H.fieldCount+1)
    descriptor := SD
    root := fun q => ⟨outerRoot (k := k) q,replacement order vars L R (outerRoot (k := k) q),0⟩
    rootMachine := Formula.DescriptorSubstitution.rootWitness CD H.descriptor
      (replacement order vars L R) RR (outerRootWitness order vars L)
    source := fun q => subst (fun i => H.source (q.1,i.val))
      (realize (rawNode (k q.1) q.2))
    contract := fun level => Formula.DescriptorContext.unionContract SD
      (fun xs : {s : Env σ n V // s.level = level} => by
        rcases xs with ⟨s,hs⟩
        exact hs ▸ Formula.DescriptorSubstitution.contract CD H.descriptor
          (replacement order vars L R) RR
          (Formula.DescriptorContext.contract (RefEnvironmentMachine.fields (n := n) order vars) D
            (MultiplicationQueryDescriptor.sourceContract σ n (k s)) s)
          (H.contract s.level)
          (fun i => H.source (s,i.val)) (by
            intro i state h
            rcases state with ⟨context,node⟩
            rcases h with ⟨hc,hn⟩
            dsimp only at hc
            subst context
            have hi := (MultiplicationQueryDescriptor.sourceContract σ n (k s)).input hn
            change MultiplicationQueryDescriptor.sourceInput σ n node = i.val at hi
            change (H.contract s.level).Related (H.source (s,i.val))
              (H.root (s,MultiplicationQueryDescriptor.sourceInput σ n node))
            rw [hi]
            exact H.related (s,i.val)))
    related := fun q => by
      refine ⟨⟨q.1,rfl⟩,?_⟩
      apply Formula.DescriptorSubstitution.related_root CD H.descriptor
        (replacement order vars L R) RR
        (Formula.DescriptorContext.contract (RefEnvironmentMachine.fields (n := n) order vars) D
          (MultiplicationQueryDescriptor.sourceContract σ n (k q.1)) q.1)
        (H.contract q.1.level) (fun i => H.source (q.1,i.val))
      · intro i state h
        rcases state with ⟨context,node⟩
        rcases h with ⟨hc,hn⟩
        dsimp only at hc
        subst context
        have hi := (MultiplicationQueryDescriptor.sourceContract σ n (k q.1)).input hn
        change MultiplicationQueryDescriptor.sourceInput σ n node = i.val at hi
        change (H.contract q.1.level).Related (H.source (q.1,i.val))
          (H.root (q.1,MultiplicationQueryDescriptor.sourceInput σ n node))
        rw [hi]
        exact H.related (q.1,i.val)
      · exact ⟨rfl,⟨rfl,heq_of_eq rfl⟩⟩
  }


def outputGuard (L : Word order vars (fun s => 2^(k s))) :
    BoolLinearWitness (rawEncoding (n := n) order vars)
      (fun q : Env σ n V × Nat => decide (q.2 < outputWidth (k q.1))) :=
  NumericAdapter.less (RefEnvironmentCarrier.slotWitness (n := n) order vars)
    ((RefEnvironmentCarrier.parentWitness (n := n) order vars).comp
      (Formula.PolynomialRootMachine.productWidth L.widthWitness))

def falseFamily : Family (rawEncoding (n := n) order vars) (Layout.width σ n)
    (fun q : Env σ n V × Nat => q.1.level) :=
  DescriptorFamily.constant (fun q : Env σ n V × Nat => q.1.level) 0 1 false
    (((RefEnvironmentCarrier.parentWitness (n := n) order vars).comp
      (RefEnvironmentCarrier.powerWitness order vars 0 1 1)).outputCongr
        Computability.encodeNat (fun q : Env σ n V × Nat => 2^q.1.level)
        (by intro q; simp))

def totalFamily (L R : Word order vars (fun s => 2^(k s))) :
    Family (rawEncoding (n := n) order vars) (Layout.width σ n)
      (fun q : Env σ n V × Nat => q.1.level) :=
  DescriptorFamily.choose (outputGuard order vars L)
    (productFamily order vars L R) (falseFamily order vars)

theorem productFamily_source_inside (L R : Word order vars (fun s => 2^(k s)))
    (s : Env σ n V) (j : Fin (outputWidth (k s))) :
    (productFamily order vars L R).source (s,j.val) =
      SignedRationalSource.productBit
        (L.toWord order vars s).bit (R.toWord order vars s).bit j := by
  change subst (fun i : Fin (columnSlots (k s)) =>
      (show ThresholdCircuit (Layout.width σ n s.level) from
        (concatBits order vars L R).source (s,i.val)))
      (realize (rawNode (k s) j.val)) = _
  rw [rawNode_eq_root,realize_root]
  unfold SignedRationalSource.productBit
  congr 1
  funext i
  exact concatBits_source order vars L R s i

theorem totalFamily_source (L R : Word order vars (fun s => 2^(k s)))
    (q : Env σ n V × Nat) :
    (totalFamily order vars L R).source q =
      MultiplicationWordFamilySemantics.source order vars L R q := by
  unfold totalFamily
  rw [DescriptorFamily.choose_source]
  unfold MultiplicationWordFamilySemantics.source
  by_cases h : q.2 < outputWidth (k q.1)
  · rw [if_pos (by simp [h]),dif_pos h]
    exact productFamily_source_inside order vars L R q.1 ⟨q.2,h⟩
  · rw [if_neg (by simp [h]),dif_neg h]
    rfl

def mul (L R : Word order vars (fun s => 2^(k s))) :
    Word order vars (fun s => outputWidth (k s)) where
  bits := {
    family := totalFamily order vars L R
    depth := MultiplicationWordFamilySemantics.depth order vars L R
    budget := MultiplicationWordFamilySemantics.budget order vars L R
    polynomial := MultiplicationWordFamilySemantics.budget_poly order vars L R
    depth_le q := by
      rw [totalFamily_source]
      exact MultiplicationWordFamilySemantics.source_depth order vars L R q
    size_le q := by
      rw [totalFamily_source]
      exact MultiplicationWordFamilySemantics.source_size order vars L R q
  }
  widthWitness := Formula.PolynomialRootMachine.productWidth L.widthWitness
  widthBudget := MultiplicationWordFamilySemantics.widthBudget order vars L
  widthPolynomial := MultiplicationWordFamilySemantics.widthBudget_poly order vars L
  width_le := MultiplicationWordFamilySemantics.width_le order vars L

theorem mul_value (L R : Word order vars (fun s => 2^(k s)))
    (s : Env σ n V) (input : Fin (Layout.width σ n s.level) → Bool) :
    ((mul order vars L R).toWord order vars s).value input =
      (L.toWord order vars s).value input*(R.toWord order vars s).value input := by
  unfold Word.toWord RationalBundle.Word.value
  change Structured.Arithmetic.binaryValue (fun j : Fin (outputWidth (k s)) =>
    ((totalFamily order vars L R).source (s,j.val)).eval input) = _
  simp only [totalFamily_source]
  exact MultiplicationWordFamilySemantics.source_value order vars L R s input

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationWordFamily
