module
public import Extensions.UniformTC0.Routes.Formula.PolynomialLeafCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialLeafFamily
open RV.Extensions Structured Machines Arithmetic ThresholdCircuit
open RefEnvironmentMachine RefEnvironmentCarrier DescriptorFamily ExplicitOccurrenceSlots
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

 theorem rawBit_depth (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (x : V) (part : Fin 3) (q : Query σ n V) :
    ((rawBit order vars a b x part).source q).depth ≤ 2 := by
  change (ValueRefDescriptor.realize order (ValueRefDescriptor.root order _ _)).depth ≤ 2
  rw [ValueRefDescriptor.realize_root]
  exact Leaves.ValidatorExplicit.depth_refBit_le order _ _

 theorem rawBit_size (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (x : V) (part : Fin 3) (q : Query σ n V) :
    ((rawBit order vars a b x part).source q).size ≤ 1+3*Layout.capacity q.1.level := by
  change (ValueRefDescriptor.realize order (ValueRefDescriptor.root order _ _)).size ≤ _
  rw [ValueRefDescriptor.realize_root]
  cases q.1.value x with
  | inl c => simp [Leaves.ValidatorExplicit.refBit,Leaves.ValidatorExplicit.inputWire,ThresholdCircuit.size]
  | inr u =>
    simp [Leaves.ValidatorExplicit.refBit,Leaves.ValidatorExplicit.inputWire,
      size_orMany,size_and2,ThresholdCircuit.size]
    omega

 theorem binary2_depth {X I : Type} {ix : X → List Bool} {width : I → Nat}
    {index : X → I} (F G : Family ix width index) (q : X) {d e : Nat}
    (hf : (F.source q).depth ≤ d) (hg : (G.source q).depth ≤ e) :
    ((binary 2 F G).source q).depth ≤ max d e+1 :=
  (depth_and2_le _ _).trans (by omega)

 theorem binary2_size {X I : Type} {ix : X → List Bool} {width : I → Nat}
    {index : X → I} (F G : Family ix width index) (q : X) :
    ((binary 2 F G).source q).size = 1+(F.source q).size+(G.source q).size :=
  size_and2 _ _

 theorem variableBit_depth (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (x : V) (part : Fin 3) (q : Query σ n V) :
    ((variableBit order vars a b x part).source q).depth ≤ 5 := by
  have hd := rawBit_depth (n := n) order vars a b x
  unfold variableBit
  apply (binary2_depth _ _ q (d := 0) (e := 4) (by rfl) ?_).trans (by decide)
  split
  · apply (binary2_depth _ _ q (d := 3) (e := 2) ?_ (hd 1 q)).trans (by decide)
    change 1+((rawBit order vars a b x 0).source q).depth ≤ 3
    have := hd 0 q
    omega
  · split
    · exact (binary2_depth _ _ q (hd 0 q) (hd 1 q)).trans (by decide)
    · exact (hd 2 q).trans (by decide)

 theorem variableBit_size (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (x : V) (part : Fin 3) (q : Query σ n V) :
    ((variableBit order vars a b x part).source q).size ≤ 6+6*Layout.capacity q.1.level := by
  have hs := rawBit_size (n := n) order vars a b x
  unfold variableBit
  rw [binary2_size]
  change 1+1+_ ≤ _
  split
  · rw [binary2_size]
    change 1+1+(1+(1+_)+_) ≤ _
    have := hs 0 q
    have := hs 1 q
    omega
  · split
    · rw [binary2_size]
      have := hs 0 q
      have := hs 1 q
      omega
    · have := hs 2 q
      omega

@[simp] theorem variableBit_exponent (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) (x : V) (part : Fin 3) (q : Query σ n V) :
    (variableBit order vars a b x part).descriptor.exponent
      ((variableBit order vars a b x part).root q) = a+b*q.1.level := rfl

@[simp] theorem constantBit_exponent (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) (r : ℚ) (part : Fin 3) (q : Query σ n V) :
    (constantBit order vars a b r part).descriptor.exponent
      ((constantBit order vars a b r part).root q) = a+b*q.1.level := rfl

@[simp] theorem constantBit_depth (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) (r : ℚ) (part : Fin 3) (q : Query σ n V) :
    ((constantBit order vars a b r part).source q).depth = 0 := rfl

@[simp] theorem constantBit_size (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) (r : ℚ) (part : Fin 3) (q : Query σ n V) :
    ((constantBit order vars a b r part).source q).size = 1 := rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialLeafFamily
