module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorPaddingQuery
public import Extensions.UniformTC0.Routes.Formula.DescriptorFamily
public import Extensions.UniformTC0.Routes.Machines.LayoutMask
public import Extensions.UniformTC0.Routes.Machines.WordIdentityRun
public import Extensions.UniformTC0.Routes.Leaves.PolynomialValidator

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorFamily

open Structured Layout Machines
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine Formula.DescriptorFamily
open ValidatorDescriptorQuery
noncomputable section
variable {σ : Vocabulary} {n : Nat}

def inputEncoding (σ : Vocabulary) (n : Nat) (k : Nat) :=
  Computability.encodeNat (width σ n k)

def capacityMachine (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (inputEncoding σ n) Computability.encodeNat (fun k => 2^k) :=
  (LayoutMask.affine σ n 1 0).outputCongr Computability.encodeNat (fun k => 2^k)
    (by intro k; simp)

def widthMachine (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (inputEncoding σ n) Computability.encodeNat (fun k => width σ n k) :=
  (WordIdentity.witness (inputEncoding σ n)).outputCongr Computability.encodeNat
    (fun k => width σ n k) (by intro k; rfl)

inductive SimpleRoot where
  | unique | nonempty | rowOwner | active

def simpleNode (kind : SimpleRoot) (k : Nat) :
    ValidatorDescriptorSimple.Node σ n (capacity k) :=
  match kind with
  | .unique => .uniqueRoot
  | .nonempty => .nonemptyRoot
  | .rowOwner => .rowRel
  | .active => .activeRoot

def simpleRootState (kind : SimpleRoot) (k : Nat) : SimpleState σ n :=
  ⟨k,simpleNode kind k⟩

def simpleRootFieldMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (kind : SimpleRoot) (i : Fin 5) :
    WordLinearWitness (inputEncoding σ n) Computability.encodeNat
      (fun k => simpleFields (simpleRootState (σ := σ) (n := n) kind k) i) := by
  by_cases h : i = 0
  · subst i
    exact (capacityMachine σ n).outputCongr Computability.encodeNat
      (fun k => simpleFields (simpleRootState (σ := σ) (n := n) kind k) 0)
      (by intro k; simp [simpleFields,simpleRootState])
  · let v := simpleFields (simpleRootState (σ := σ) (n := n) kind 0) i
    refine (WordConstant.witness (inputEncoding σ n) (Computability.encodeNat v)).outputCongr
      Computability.encodeNat
      (fun k => simpleFields (simpleRootState (σ := σ) (n := n) kind k) i) ?_
    intro k
    apply congrArg Computability.encodeNat
    fin_cases i <;> cases kind <;> simp_all [v,simpleFields,simpleRootState,simpleNode,
      ValidatorDescriptorSimpleMachine.code]

def simpleRootMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (kind : SimpleRoot) :
    WordLinearWitness (inputEncoding σ n)
      (nodeEncoding (simpleFields (σ := σ) (n := n)))
      (simpleRootState (σ := σ) (n := n) kind) := by
  exact (WordLinearWitness.record 5
    (fun i k => simpleFields (simpleRootState (σ := σ) (n := n) kind k) i)
    (simpleRootFieldMachine order kind)).outputCongr
      (nodeEncoding (simpleFields (σ := σ) (n := n)))
      (simpleRootState (σ := σ) (n := n) kind) (by intro k; rfl)

def simpleSource (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    SimpleRoot → (k : Nat) → ThresholdCircuit (width σ n k)
  | .unique => fun _ => ValidatorExplicit.uniqueQuery order
  | .nonempty => fun _ => ValidatorExplicit.nonempty order
  | .rowOwner => fun _ => ValidatorExplicit.rowOwner order
  | .active => fun _ => ValidatorExplicit.queryActive order

def simpleFamily (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (kind : SimpleRoot) :
    Family (inputEncoding σ n) (width σ n) id where
  State := SimpleState σ n
  fieldCount := 5
  descriptor := simpleDescriptor order n
  root := simpleRootState kind
  rootMachine := simpleRootMachine order kind
  source := simpleSource order kind
  contract := simpleContract order n
  related k := by
    cases kind
    · exact simpleContract_uniqueRoot order n k
    · exact simpleContract_nonemptyRoot order n k
    · exact simpleContract_rowRoot order n k
    · exact simpleContract_activeRoot order n k

def allCellsRootState (k : Nat) : AllCellsState σ n := ⟨k,.root⟩

def allCellsRootFieldMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i : Fin 10) :
    WordLinearWitness (inputEncoding σ n) Computability.encodeNat
      (fun k => allCellsFields order (allCellsRootState (σ := σ) (n := n) k) i) := by
  by_cases h : i = 0
  · subst i
    exact (capacityMachine σ n).outputCongr Computability.encodeNat
      (fun k => allCellsFields order (allCellsRootState (σ := σ) (n := n) k) 0)
      (by intro k; simp [allCellsFields,allCellsRootState])
  · let v := allCellsFields order (allCellsRootState (σ := σ) (n := n) 0) i
    refine (WordConstant.witness (inputEncoding σ n) (Computability.encodeNat v)).outputCongr
      Computability.encodeNat
      (fun k => allCellsFields order (allCellsRootState (σ := σ) (n := n) k) i) ?_
    intro k
    apply congrArg Computability.encodeNat
    fin_cases i <;> simp_all [v,allCellsFields,allCellsRootState,
      ValidatorDescriptorAllCellsMachine.code,
      ValidatorDescriptorAllCellsMachine.relationArityOf]

def allCellsRootMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness (inputEncoding σ n) (nodeEncoding (allCellsFields order))
      (allCellsRootState (σ := σ) (n := n)) :=
  (WordLinearWitness.record 10
    (fun i k => allCellsFields order (allCellsRootState (σ := σ) (n := n) k) i)
    (allCellsRootFieldMachine order)).outputCongr
      (nodeEncoding (allCellsFields order)) (allCellsRootState (σ := σ) (n := n))
      (by intro k; rfl)

def allCellsFamily (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Family (inputEncoding σ n) (width σ n) id where
  State := AllCellsState σ n
  fieldCount := 10
  descriptor := allCellsDescriptor order
  root := allCellsRootState
  rootMachine := allCellsRootMachine order
  source _ := ValidatorExplicit.allCellsCanonical order
  contract := allCellsContract order
  related k := allCellsContract_root order k

def paddingBaseRoot (σ : Vocabulary) (n k : Nat) :
    ValidatorDescriptorPaddingQuery.BaseState := ⟨k,width σ n k⟩

def paddingBaseRootMachine (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (inputEncoding σ n)
      (nodeEncoding ValidatorDescriptorPaddingQuery.baseFields)
      (paddingBaseRoot σ n) := by
  let f : Fin 2 → Nat → Nat := ![fun k => 2^k,fun k => width σ n k]
  have W : ∀ i, WordLinearWitness (inputEncoding σ n) Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases (capacityMachine σ n) (fun j => Fin.cases (widthMachine σ n)
      (fun z => Fin.elim0 z) j) i
  exact (WordLinearWitness.record 2 f W).outputCongr
    (nodeEncoding ValidatorDescriptorPaddingQuery.baseFields)
    (paddingBaseRoot σ n) (by intro k; rfl)

def paddingRootMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness (inputEncoding σ n)
      (nodeEncoding (ValidatorDescriptorPaddingQuery.paddingDescriptor (n := n) order).fields)
      (fun k => ⟨paddingBaseRoot σ n k,
        ValidatorDescriptorPaddingQuery.rootLeaf (n := n) order (paddingBaseRoot σ n k) 0,0⟩) :=
  DescriptorFanout.rootWitness
    (ValidatorDescriptorPaddingQuery.baseDescriptor σ n)
    (ValidatorDescriptorPaddingQuery.leafDescriptor σ n)
    (ValidatorDescriptorPaddingQuery.rootLeaf (n := n) order)
    (ValidatorDescriptorPaddingQuery.rootMachine (n := n) order)
    (paddingBaseRootMachine σ n)

def paddingFamily (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Family (inputEncoding σ n) (width σ n) id where
  State := DescriptorBinary.State ValidatorDescriptorPaddingQuery.BaseState
    ValidatorDescriptorPaddingQuery.LeafState
  fieldCount := 2+(3+1)
  descriptor := ValidatorDescriptorPaddingQuery.paddingDescriptor order
  root k := ⟨paddingBaseRoot σ n k,
    ValidatorDescriptorPaddingQuery.rootLeaf (n := n) order (paddingBaseRoot σ n k) 0,0⟩
  rootMachine := paddingRootMachine order
  source _ := paddingCircuit order
  contract := ValidatorDescriptorPaddingQuery.paddingContract order
  related k := ValidatorDescriptorPaddingQuery.padding_related_root order

/-- Five non-arithmetic legality blocks, as a concrete nested conjunction family. -/
def structuralValidatorFamily (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Family (inputEncoding σ n) (width σ n) id :=
  binary 2
    (binary 2
      (binary 2 (allCellsFamily order) (simpleFamily order .unique))
      (binary 2 (simpleFamily order .nonempty) (simpleFamily order .rowOwner)))
    (simpleFamily order .active)

/-- Add any exact timestamp-distinctness family without rebuilding its arithmetic descriptor. -/
def legalityFamily (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (inputEncoding σ n) (width σ n) id) :
    Family (inputEncoding σ n) (width σ n) id :=
  binary 2 (structuralValidatorFamily order) timestamps

/-- Canonical padding and all six legality blocks in one actual descriptor family. -/
def totalValidatorFamily (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (inputEncoding σ n) (width σ n) id) :
    Family (inputEncoding σ n) (width σ n) id :=
  binary 2 (paddingFamily order) (legalityFamily order timestamps)


theorem eval_structuralValidatorFamily
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (bits : Fin (width σ n k) → Bool) :
    ((structuralValidatorFamily (n := n) order).source k).eval bits = true ↔
      (ValidatorExplicit.allCellsCanonical order).eval bits = true ∧
      (ValidatorExplicit.uniqueQuery order).eval bits = true ∧
      (ValidatorExplicit.nonempty order).eval bits = true ∧
      (ValidatorExplicit.rowOwner order).eval bits = true ∧
      (ValidatorExplicit.queryActive order).eval bits = true := by
  change (ThresholdCircuit.and2
    (ThresholdCircuit.and2
      (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical order)
        (ValidatorExplicit.uniqueQuery order))
      (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
        (ValidatorExplicit.rowOwner order)))
    (ValidatorExplicit.queryActive order)).eval bits = true ↔ _
  simp only [ThresholdCircuit.eval_and2]
  tauto

theorem eval_legalityFamily
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (inputEncoding σ n) (width σ n) id)
    (ht : ∀ k, timestamps.source k = PolynomialValidator.timestampsDistinct order)
    (k : Nat) (bits : Fin (width σ n k) → Bool) :
    ((legalityFamily (n := n) order timestamps).source k).eval bits = true ↔
      (PolynomialValidator.validator order).eval bits = true := by
  change (ThresholdCircuit.and2 ((structuralValidatorFamily (n := n) order).source k)
    (timestamps.source k)).eval bits = true ↔ _
  rw [ThresholdCircuit.eval_and2, ht k, eval_structuralValidatorFamily order k]
  simp [PolynomialValidator.validator, RV.Extensions.ThresholdCircuit.eval_andMany,
    Fin.forall_fin_succ]
  tauto

theorem eval_totalValidatorFamily_iff_validImage
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (inputEncoding σ n) (width σ n) id)
    (ht : ∀ k, timestamps.source k = PolynomialValidator.timestampsDistinct order)
    (k : Nat) (bits : Fin (width σ n k) → Bool) :
    ((totalValidatorFamily (n := n) order timestamps).source k).eval bits = true ↔
      Layout.ValidImage order bits := by
  change (ThresholdCircuit.and2 (paddingCircuit order)
    ((legalityFamily (n := n) order timestamps).source k)).eval bits = true ↔ _
  rw [ThresholdCircuit.eval_and2, eval_legalityFamily order timestamps ht k,
    Layout.eval_paddingCircuit, PolynomialValidator.eval_validator_iff_valid_image]
  simp [Layout.ValidImage]


theorem eval_legalityFamily_of_eval
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (inputEncoding σ n) (width σ n) id)
    (ht : ∀ k bits, (timestamps.source k).eval bits = true ↔
      (PolynomialValidator.timestampsDistinct (n := n) (k := k) order).eval bits = true)
    (k : Nat) (bits : Fin (width σ n k) → Bool) :
    ((legalityFamily (n := n) order timestamps).source k).eval bits = true ↔
      (PolynomialValidator.validator order).eval bits = true := by
  change (ThresholdCircuit.and2 ((structuralValidatorFamily (n := n) order).source k)
    (timestamps.source k)).eval bits = true ↔ _
  rw [ThresholdCircuit.eval_and2, eval_structuralValidatorFamily order k, ht k bits]
  simp [PolynomialValidator.validator, RV.Extensions.ThresholdCircuit.eval_andMany,
    Fin.forall_fin_succ]
  tauto

theorem eval_totalValidatorFamily_of_eval_iff_validImage
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (inputEncoding σ n) (width σ n) id)
    (ht : ∀ k bits, (timestamps.source k).eval bits = true ↔
      (PolynomialValidator.timestampsDistinct (n := n) (k := k) order).eval bits = true)
    (k : Nat) (bits : Fin (width σ n k) → Bool) :
    ((totalValidatorFamily (n := n) order timestamps).source k).eval bits = true ↔
      Layout.ValidImage order bits := by
  change (ThresholdCircuit.and2 (paddingCircuit order)
    ((legalityFamily (n := n) order timestamps).source k)).eval bits = true ↔ _
  rw [ThresholdCircuit.eval_and2, eval_legalityFamily_of_eval order timestamps ht k,
    Layout.eval_paddingCircuit, PolynomialValidator.eval_validator_iff_valid_image]
  simp [Layout.ValidImage]


end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorFamily
