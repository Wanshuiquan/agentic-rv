module
public import Extensions.UniformTC0.Routes.Formula.OccurrenceReferenceMachine
public import Extensions.UniformTC0.Routes.Machines.LayoutMask

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.RefEnvironmentMachine
open RV.Extensions Structured Machines
open OccurrenceReferenceMachine ExplicitOccurrenceSlots
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

/-- A formula-fixed number of reference addresses, with runtime capacity. -/
structure Env (σ : Vocabulary) (n : Nat) (V : Type) where
  level : Nat
  value : V → ValueRef σ n (Layout.capacity level)

def fields (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (s : Env σ n V) : Fin (1+v*5) → Nat :=
  Fin.append ![2^s.level]
    (fun j => referenceFields order (s.value (vars j.divNat)) j.modNat)

@[simp] theorem fields_zero (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (s : Env σ n V) : fields order vars s 0 = 2^s.level := by
  change fields order vars s ((0 : Fin 1).castAdd (v*5)) = _
  rw [fields,Fin.append_left]
  rfl

def encoding (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (s : Env σ n V) : List Bool := RecordProjection.encodeRecord (fields order vars s)

def fieldWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (j : Fin (1+v*5)) : WordLinearWitness (encoding (n := n) order vars)
      Computability.encodeNat (fun s => fields order vars s j) :=
  (RecordProjection.witness j).reindex (encoding order vars) (fields order vars)
    (by intro s; rfl)

@[simp] theorem fields_reference (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (s : Env σ n V) (i : Fin v) (b : Fin 5) :
    fields order vars s (Fin.natAdd 1 (finProdFinEquiv (i,b))) =
      referenceFields order (s.value (vars i)) b := by
  simp only [fields,Fin.append_right]
  have h := finProdFinEquiv.symm_apply_apply (i,b)
  exact congrArg (fun q => referenceFields order (s.value (vars q.1)) q.2) h

def selectField (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (x : V) (b : Fin 5) : WordLinearWitness (encoding (n := n) order vars)
      Computability.encodeNat (fun s => referenceFields order (s.value x) b) :=
  (fieldWitness order vars (Fin.natAdd 1 (finProdFinEquiv (vars.symm x,b)))).outputCongr
    Computability.encodeNat (fun s => referenceFields order (s.value x) b)
    (by intro s; simp)

def select (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (x : V) : WordLinearWitness (encoding (n := n) order vars)
      RecordProjection.encodeRecord (fun s => referenceFields order (s.value x)) :=
  WordLinearWitness.record 5 _ (selectField order vars x)

def optionVars (vars : Fin v ≃ V) : Fin (v+1) ≃ Option V :=
  (finSuccEquiv v).trans (Equiv.optionCongr vars)

@[simp] theorem optionVars_zero (vars : Fin v ≃ V) : optionVars vars 0 = none := by
  simp [optionVars]
@[simp] theorem optionVars_succ (vars : Fin v ≃ V) (i : Fin v) :
    optionVars vars i.succ = some (vars i) := by simp [optionVars]

structure BoundInput (σ : Vocabulary) (n : Nat) (V : Type) where
  env : Env σ n V
  slot : Fin (slotCount σ (Layout.capacity env.level))

def boundFields (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (q : BoundInput σ n V) : Fin ((1+v*5)+1) → Nat :=
  Fin.append (fields order vars q.env) ![q.slot.val]

@[simp] theorem boundFields_zero (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (q : BoundInput σ n V) : boundFields order vars q 0 = 2^q.env.level := by
  change boundFields order vars q ((0 : Fin (1+v*5)).castAdd 1) = _
  rw [boundFields,Fin.append_left,fields_zero]

def boundEncoding (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (q : BoundInput σ n V) : List Bool := RecordProjection.encodeRecord (boundFields order vars q)

def boundFieldWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (j : Fin ((1+v*5)+1)) : WordLinearWitness (boundEncoding (n := n) order vars)
      Computability.encodeNat (fun q => boundFields order vars q j) :=
  (RecordProjection.witness j).reindex (boundEncoding order vars) (boundFields order vars)
    (by intro q; rfl)

def parentWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (boundEncoding (n := n) order vars) (encoding order vars) BoundInput.env := by
  let f := fun i (q : BoundInput σ n V) => fields order vars q.env i
  have W : ∀ i, WordLinearWitness (boundEncoding order vars) Computability.encodeNat (f i) :=
    fun i => (boundFieldWitness order vars (i.castAdd 1)).outputCongr Computability.encodeNat
      (f i) (by intro q; simp [f,boundFields])
  exact (WordLinearWitness.record _ f W).outputCongr (encoding order vars)
    BoundInput.env (by intro q; rfl)

def slotQueryWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (boundEncoding (n := n) order vars) OccurrenceSlotQuery.encoding
      (fun q => ⟨q.env.level,q.slot.val⟩) := by
  let f : Fin 2 → BoundInput σ n V → Nat := ![fun q => 2^q.env.level,fun q => q.slot.val]
  have W : ∀ i, WordLinearWitness (boundEncoding order vars) Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
    · exact (boundFieldWitness order vars (0 : Fin ((1+v*5)+1))).outputCongr
        Computability.encodeNat (f 0) (by intro q; simp [f])
    · exact (boundFieldWitness order vars (Fin.natAdd (1+v*5) (0 : Fin 1))).outputCongr
        Computability.encodeNat (f 1) (by intro q; simp [f,boundFields,Fin.append_right])
  exact (WordLinearWitness.record 2 f W).outputCongr OccurrenceSlotQuery.encoding
    (fun q => ⟨q.env.level,q.slot.val⟩) (by intro q; rfl)

def extend (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (q : BoundInput σ n V) : Env σ n (Option V) :=
  ⟨q.env.level,fun x => x.elim (slotRef order q.slot) q.env.value⟩

def newReferenceWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (boundEncoding (n := n) order vars) RecordProjection.encodeRecord
      (fun q => referenceFields order (slotRef (n := n) order q.slot)) :=
  ((slotQueryWitness order vars).comp (OccurrenceReferenceMachine.witness order)).outputCongr
    RecordProjection.encodeRecord (fun q => referenceFields order (slotRef order q.slot))
    (by intro q; rw [Function.comp_apply,record_exact])

def extendField (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (i : Fin (v+1)) (b : Fin 5) :
    WordLinearWitness (boundEncoding (n := n) order vars) Computability.encodeNat
      (fun q => referenceFields order ((extend order q).value (optionVars vars i)) b) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ((newReferenceWitness order vars).comp (RecordProjection.witness b)).outputCongr
      Computability.encodeNat
      (fun q => referenceFields order ((extend order q).value (optionVars vars 0)) b)
      (by intro q; simp [extend])
  · exact ((parentWitness order vars).comp (selectField order vars (vars j) b)).outputCongr
      Computability.encodeNat
      (fun q => referenceFields order ((extend order q).value (optionVars vars j.succ)) b)
      (by intro q; simp [extend])

def extendWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (boundEncoding (n := n) order vars) (encoding order (optionVars vars))
      (extend order) := by
  let f := fun i (q : BoundInput σ n V) => fields order (optionVars vars) (extend order q) i
  have W : ∀ i, WordLinearWitness (boundEncoding order vars) Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.cases ?_ (fun z => Fin.elim0 z) j
      exact (boundFieldWitness order vars 0).outputCongr Computability.encodeNat (f 0)
        (by intro q; simp [f,extend])
    · exact (extendField order vars j.divNat j.modNat).outputCongr Computability.encodeNat
        (f (Fin.natAdd 1 j)) (by intro q; simp [f,fields,Fin.append_right])
  exact (WordLinearWitness.record _ f W).outputCongr (encoding order (optionVars vars))
    (extend order) (by intro q; rfl)

/-- Initial free-variable references and the selected query timestamp. -/
def initial (σ : Vocabulary) (n k : Nat) : Env σ n (Option (Fin n)) :=
  ⟨k,environmentRef⟩

def initialRefFields (x : Option (Fin n)) : Fin 5 → Nat :=
  match x with
  | none => ![3,0,0,0,0]
  | some i => ![2,0,0,0,i.val]

@[simp] theorem referenceFields_initial
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) (x : Option (Fin n)) :
    referenceFields order ((initial σ n k).value x) = initialRefFields x := by
  cases x <;> rfl

def initialVars (n : Nat) : Fin (n+1) ≃ Option (Fin n) := optionVars (Equiv.refl _)

/-- Formula constants are finite control; capacity is read from the supplied
power word and all output fields are explicitly serialized. -/
def initialPowerWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n : Nat) :
    WordLinearWitness (fun k => Computability.encodeNat (2^k))
      (encoding order (initialVars n)) (initial σ n) := by
  let f := fun i k => fields order (initialVars n) (initial σ n k) i
  have W : ∀ i, WordLinearWitness (fun k => Computability.encodeNat (2^k))
      Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.cases ?_ (fun z => Fin.elim0 z) j
      exact (WordIdentity.witness (fun k => Computability.encodeNat (2^k))).outputCongr
        Computability.encodeNat (f 0) (by intro k; simp [f,initial])
    · exact (DescriptorBinary.literal _
        (initialRefFields (initialVars n j.divNat) j.modNat)).outputCongr Computability.encodeNat
        (f (Fin.natAdd 1 j)) (by intro k; simp [f,fields,Fin.append_right])
  exact (WordLinearWitness.record _ f W).outputCongr (encoding order (initialVars n))
    (initial σ n) (by intro k; rfl)

/-- The initial environment is constructed from the actual normalized input
length. No environment or level is supplied for free. -/
def initialWidthWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n : Nat) :
    WordLinearWitness (fun k => Computability.encodeNat (Layout.width σ n k))
      (encoding order (initialVars n)) (initial σ n) := by
  let P := (LayoutMask.affine σ n 1 0).outputCongr
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact P.comp (initialPowerWitness order n)

theorem bitQuery_fields (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (r : ValueRef σ n (Layout.capacity k)) (b : RatWire (Layout.capacity k)) :
    Arithmetic.ValueRefRootMachine.fields (Arithmetic.ValueRefRootMachine.ofRef order r b) =
      ![2^k,referenceFields order r 0,referenceFields order r 1,referenceFields order r 2,
        referenceFields order r 3,referenceFields order r 4,
        Arithmetic.ValueRefDescriptorQuery.bitPart b,Arithmetic.ValueRefDescriptorQuery.bitIndex b] := by
  rcases r with (i | (⟨r,i,j,a⟩ | v)) | u <;> rfl

/-- Select one formula variable and prepare its physical/query bit root.
Both the reference address and the selected bit are copied by actual machines. -/
def bitQueryWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    {X : Type} {ix : X → List Bool} {state : X → Env σ n V}
    (W : WordLinearWitness ix (encoding order vars) state) (x : V)
    (bit : (q : X) → RatWire (Layout.capacity (state q).level))
    (P : WordLinearWitness ix Computability.encodeNat
      (fun q => Arithmetic.ValueRefDescriptorQuery.bitPart (bit q)))
    (B : WordLinearWitness ix Computability.encodeNat
      (fun q => Arithmetic.ValueRefDescriptorQuery.bitIndex (bit q))) :
    WordLinearWitness ix Arithmetic.ValueRefRootMachine.encoding
      (fun q => Arithmetic.ValueRefRootMachine.ofRef order ((state q).value x) (bit q)) := by
  let f : Fin 8 → X → Nat := ![fun q => 2^(state q).level,
    fun q => referenceFields order ((state q).value x) 0,
    fun q => referenceFields order ((state q).value x) 1,
    fun q => referenceFields order ((state q).value x) 2,
    fun q => referenceFields order ((state q).value x) 3,
    fun q => referenceFields order ((state q).value x) 4,
    fun q => Arithmetic.ValueRefDescriptorQuery.bitPart (bit q),
    fun q => Arithmetic.ValueRefDescriptorQuery.bitIndex (bit q)]
  have L : WordLinearWitness ix Computability.encodeNat (f 0) :=
    (W.comp (fieldWitness order vars 0)).outputCongr Computability.encodeNat (f 0)
      (by intro q; simp [f])
  have F : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    exact Fin.cases L (Fin.cases (W.comp (selectField order vars x 0))
      (Fin.cases (W.comp (selectField order vars x 1))
      (Fin.cases (W.comp (selectField order vars x 2))
      (Fin.cases (W.comp (selectField order vars x 3))
      (Fin.cases (W.comp (selectField order vars x 4))
      (Fin.cases P (Fin.cases B (fun j => Fin.elim0 j)))))))) i
  exact (WordLinearWitness.record 8 f F).outputCongr Arithmetic.ValueRefRootMachine.encoding
    (fun q => Arithmetic.ValueRefRootMachine.ofRef order ((state q).value x) (bit q)) (by
      intro q
      rw [Arithmetic.ValueRefRootMachine.encoding,bitQuery_fields]
      apply congrArg RecordProjection.encodeRecord
      funext j
      fin_cases j <;> rfl)

/-- The selected reference bit is connected to its concrete leaf descriptor. -/
def bitRootWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    {X : Type} {ix : X → List Bool} {state : X → Env σ n V}
    (W : WordLinearWitness ix (encoding order vars) state) (x : V)
    (bit : (q : X) → RatWire (Layout.capacity (state q).level))
    (P : WordLinearWitness ix Computability.encodeNat
      (fun q => Arithmetic.ValueRefDescriptorQuery.bitPart (bit q)))
    (B : WordLinearWitness ix Computability.encodeNat
      (fun q => Arithmetic.ValueRefDescriptorQuery.bitIndex (bit q))) :
    WordLinearWitness ix Arithmetic.ValueRefDescriptorQuery.encoding
      (fun q => Arithmetic.ValueRefDescriptorQuery.ofNode
        (Arithmetic.ValueRefDescriptor.root order ((state q).value x) (bit q))) :=
  ((bitQueryWitness order vars W x bit P B).comp (Arithmetic.ValueRefRootMachine.witness σ n)).outputCongr
    Arithmetic.ValueRefDescriptorQuery.encoding
    (fun q => Arithmetic.ValueRefDescriptorQuery.ofNode
      (Arithmetic.ValueRefDescriptor.root order ((state q).value x) (bit q)))
    (by intro q; rw [Function.comp_apply,Arithmetic.ValueRefRootMachine.root_ofRef])

end
end RV.Extensions.UniformTC0.Routes.Formula.RefEnvironmentMachine
