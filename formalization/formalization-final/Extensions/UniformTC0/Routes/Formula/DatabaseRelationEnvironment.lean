module

public import Extensions.UniformTC0.Routes.Formula.DatabaseFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DatabaseRelationEnvironment

open RV.Extensions Structured Machines Machines.NumericExpression DescriptorFamily
open RefEnvironmentMachine ExplicitOccurrenceSlots GuardedBinderFamily OccurrenceReferenceMachine
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

/-- The timestamp selected by a padded occurrence slot.  On a data slot this
is its first product coordinate; the time-prefix case is total as well. -/
def selectedTime (q : BoundInput σ n V) : Fin (Layout.capacity q.env.level) :=
  if h : q.slot.val < Layout.capacity q.env.level then ⟨q.slot.val,h⟩
  else (unrankData q.slot (Nat.le_of_not_gt h)).2.1

/-- The row selected by a data slot.  Prefix slots get the harmless row zero. -/
def selectedRow (q : BoundInput σ n V) : Fin (Layout.capacity q.env.level) :=
  if h : q.slot.val < Layout.capacity q.env.level then
    ⟨0,by simp [Layout.capacity]⟩
  else (unrankData q.slot (Nat.le_of_not_gt h)).2.2.1

def timeReference (q : BoundInput σ n V) : ValueRef σ n (Layout.capacity q.env.level) :=
  occurrenceRef (.inl (selectedTime q))

def dataReference (r : σ.Rel) (k : Fin (σ.arity r)) (q : BoundInput σ n V) :
    ValueRef σ n (Layout.capacity q.env.level) :=
  occurrenceRef (.inr ⟨r,selectedTime q,selectedRow q,k⟩)

@[simp] theorem selectedTime_dataSlot (s : Env σ n V)
    (p : DataCoordinate σ (Layout.capacity s.level)) :
    selectedTime (⟨s,dataSlot p⟩ : BoundInput σ n V) = p.2.1 := by
  unfold selectedTime
  rw [dif_neg (by simp [dataSlot])]
  exact congrArg (fun x => x.2.1) (unrankData_dataSlot p)

@[simp] theorem selectedRow_dataSlot (s : Env σ n V)
    (p : DataCoordinate σ (Layout.capacity s.level)) :
    selectedRow (⟨s,dataSlot p⟩ : BoundInput σ n V) = p.2.2.1 := by
  unfold selectedRow
  rw [dif_neg (by simp [dataSlot])]
  exact congrArg (fun x => x.2.2.1) (unrankData_dataSlot p)

abbrev E := OccurrenceSlotQuery.E

def timeExpr : E :=
  .ifLess (.field 1) (.power 0) (.field 1) (OccurrenceSlotQuery.coordinates 1)

def rowExpr : E :=
  .ifLess (.field 1) (.power 0) (.literal 0) (OccurrenceSlotQuery.coordinates 2)

def guardPredicate (r : σ.Rel) : Predicate 2 2 :=
  .and (.neg (.less (.field 1) (.power 0)))
    (.and (.equal (OccurrenceSlotQuery.coordinates 0) (.literal (order.symm r).val))
      (.equal (OccurrenceSlotQuery.coordinates 3) (.literal 0)))

@[simp] theorem dataSlot_unrankData (i : Fin (slotCount σ (Layout.capacity k)))
    (h : Layout.capacity k ≤ i.val) :
    dataSlot (unrankData i h) = i := by
  apply Fin.ext
  simp [dataSlot,unrankData,rankData,Nat.add_sub_of_le h]

/-- The coordinate guard selects exactly one padded argument-zero slot for
 each time/row pair of the fixed relation. -/
theorem eval_guardPredicate_iff (r : σ.Rel) (q : BoundInput σ n V) :
    (OccurrenceSlotQuery.environment σ).evaluatePredicate (guardPredicate order r)
        ⟨q.env.level,q.slot.val⟩ = true ↔
      ∃ i j, q.slot = dataSlot (order.symm r,(i,(j,Layout.zArgument))) := by
  by_cases h : q.slot.val < Layout.capacity q.env.level
  · have h' : q.slot.val < 2^q.env.level := by simpa [Layout.capacity] using h
    constructor
    · intro hg
      change (!decide (q.slot.val < 2^q.env.level) && _) = true at hg
      simp [h'] at hg
    · rintro ⟨i,j,hq⟩
      have hv := congrArg Fin.val hq
      simp [dataSlot,Layout.capacity] at hv
      omega
  · have hn : Layout.capacity q.env.level ≤ q.slot.val := Nat.le_of_not_gt h
    have h' : ¬ q.slot.val < 2^q.env.level := by simpa [Layout.capacity] using h
    let p := unrankData q.slot hn
    have hc := OccurrenceSlotQuery.coordinates_exact q.slot hn
    have hc0 := congrFun hc 0
    have hc3 := congrFun hc 3
    change (!decide (q.slot.val < 2^q.env.level) &&
      (decide ((OccurrenceSlotQuery.environment σ).evaluate
        (OccurrenceSlotQuery.coordinates 0) ⟨q.env.level,q.slot.val⟩ =
          (order.symm r).val) &&
       decide ((OccurrenceSlotQuery.environment σ).evaluate
        (OccurrenceSlotQuery.coordinates 3) ⟨q.env.level,q.slot.val⟩ = 0))) = true ↔ _
    rw [hc0,hc3]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_three]
    simp only [h',decide_false,Bool.not_false,Bool.true_and,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨hr,ha⟩
      refine ⟨p.2.1,p.2.2.1,?_⟩
      have hp : p = (order.symm r,(p.2.1,(p.2.2.1,Layout.zArgument))) := by
        apply Prod.ext
        · exact Fin.ext hr
        · apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · exact Fin.ext (by simpa [Layout.zArgument] using ha)
      rw [← hp]
      exact (dataSlot_unrankData q.slot hn).symm
    · rintro ⟨i,j,hq⟩
      have hv : q.slot.val =
          (dataSlot (order.symm r,(i,(j,Layout.zArgument))) :
            Fin (slotCount σ (Layout.capacity q.env.level))).val := congrArg Fin.val hq
      have hp' : p = (order.symm r,(i,(j,Layout.zArgument))) := by
        dsimp [p,unrankData]
        apply Equiv.injective dataEquiv
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change q.slot.val - Layout.capacity q.env.level =
          (rankData (order.symm r,(i,(j,Layout.zArgument)))).val
        rw [hv]
        simp [dataSlot]
      change p.1.val = (order.symm r).val ∧ p.2.2.2.val = 0
      rw [hp']
      simp [Layout.zArgument]

@[simp] theorem eval_timeExpr (q : BoundInput σ n V) :
    (OccurrenceSlotQuery.environment σ).evaluate timeExpr ⟨q.env.level,q.slot.val⟩ =
      (selectedTime q).val := by
  by_cases h : q.slot.val < Layout.capacity q.env.level
  · have h' : q.slot.val < 2^q.env.level := by simpa [Layout.capacity] using h
    change (if q.slot.val < 2^q.env.level then q.slot.val else
      (OccurrenceSlotQuery.environment σ).evaluate
        (OccurrenceSlotQuery.coordinates 1) ⟨q.env.level,q.slot.val⟩) = _
    rw [if_pos h']
    simp [selectedTime,h]
  · have h' : ¬ q.slot.val < 2^q.env.level := by simpa [Layout.capacity] using h
    have hc := OccurrenceSlotQuery.coordinates_exact q.slot (Nat.le_of_not_gt h)
    have hc1 := congrFun hc 1
    change (if q.slot.val < 2^q.env.level then q.slot.val else
      (OccurrenceSlotQuery.environment σ).evaluate
        (OccurrenceSlotQuery.coordinates 1) ⟨q.env.level,q.slot.val⟩) = _
    rw [if_neg h',hc1]
    simp [selectedTime,h]

@[simp] theorem eval_rowExpr (q : BoundInput σ n V) :
    (OccurrenceSlotQuery.environment σ).evaluate rowExpr ⟨q.env.level,q.slot.val⟩ =
      (selectedRow q).val := by
  by_cases h : q.slot.val < Layout.capacity q.env.level
  · have h' : q.slot.val < 2^q.env.level := by simpa [Layout.capacity] using h
    change (if q.slot.val < 2^q.env.level then 0 else
      (OccurrenceSlotQuery.environment σ).evaluate
        (OccurrenceSlotQuery.coordinates 2) ⟨q.env.level,q.slot.val⟩) = _
    rw [if_pos h']
    simp [selectedRow,h]
  · have h' : ¬ q.slot.val < 2^q.env.level := by simpa [Layout.capacity] using h
    have hc := OccurrenceSlotQuery.coordinates_exact q.slot (Nat.le_of_not_gt h)
    have hc2 := congrFun hc 2
    change (if q.slot.val < 2^q.env.level then 0 else
      (OccurrenceSlotQuery.environment σ).evaluate
        (OccurrenceSlotQuery.coordinates 2) ⟨q.env.level,q.slot.val⟩) = _
    rw [if_neg h',hc2]
    simp [selectedRow,h]

/-- Actual fixed-time reference fields, decoded from the chosen slot. -/
def timeFields (q : BoundInput σ n V) : Fin 5 → Nat :=
  referenceFields order (timeReference q)

def dataFields (r : σ.Rel) (k : Fin (σ.arity r)) (q : BoundInput σ n V) : Fin 5 → Nat :=
  referenceFields order (dataReference r k q)

def timeFieldsWitness (vars : Fin v ≃ V) :
    WordLinearWitness (boundEncoding (n := n) order vars) RecordProjection.encodeRecord
      (timeFields (n := n) (V := V) order) := by
  let Q := slotQueryWitness (n := n) order vars
  let T := Q.comp ((OccurrenceSlotQuery.environment σ).compile timeExpr)
  let f : Fin 5 → BoundInput σ n V → Nat :=
    ![fun _ => 0,fun _ => 0,fun q => (selectedTime q).val,fun _ => 0,fun _ => 0]
  have W : ∀ i, WordLinearWitness (boundEncoding (n := n) order vars)
      Computability.encodeNat (f i) := by
    intro i
    exact Fin.cases (DescriptorBinary.literal _ 0)
      (Fin.cases (DescriptorBinary.literal _ 0)
      (Fin.cases (T.outputCongr Computability.encodeNat (f 2) (by intro q; exact congrArg Computability.encodeNat (eval_timeExpr q)))
      (Fin.cases (DescriptorBinary.literal _ 0)
      (Fin.cases (DescriptorBinary.literal _ 0) (fun j => Fin.elim0 j))))) i
  exact (WordLinearWitness.record 5 f W).outputCongr RecordProjection.encodeRecord
    (timeFields order) (by
      intro q
      apply congrArg RecordProjection.encodeRecord
      funext i
      fin_cases i <;> simp [f,timeFields,timeReference,referenceFields,occurrenceRef])

def dataFieldsWitness (vars : Fin v ≃ V) (r : σ.Rel) (k : Fin (σ.arity r)) :
    WordLinearWitness (boundEncoding (n := n) order vars) RecordProjection.encodeRecord
      (dataFields (n := n) (V := V) order r k) := by
  let Q := slotQueryWitness (n := n) order vars
  let T := Q.comp ((OccurrenceSlotQuery.environment σ).compile timeExpr)
  let R := Q.comp ((OccurrenceSlotQuery.environment σ).compile rowExpr)
  let f : Fin 5 → BoundInput σ n V → Nat :=
    ![fun _ => 1,fun _ => (order.symm r).val,fun q => (selectedTime q).val,
      fun q => (selectedRow q).val,fun _ => k.val]
  have W : ∀ i, WordLinearWitness (boundEncoding (n := n) order vars)
      Computability.encodeNat (f i) := by
    intro i
    exact Fin.cases (DescriptorBinary.literal _ 1)
      (Fin.cases (DescriptorBinary.literal _ (order.symm r).val)
      (Fin.cases (T.outputCongr Computability.encodeNat (f 2) (by intro q; exact congrArg Computability.encodeNat (eval_timeExpr q)))
      (Fin.cases (R.outputCongr Computability.encodeNat (f 3) (by intro q; exact congrArg Computability.encodeNat (eval_rowExpr q)))
      (Fin.cases (DescriptorBinary.literal _ k.val) (fun j => Fin.elim0 j))))) i
  exact (WordLinearWitness.record 5 f W).outputCongr RecordProjection.encodeRecord
    (dataFields order r k) (by
      intro q
      apply congrArg RecordProjection.encodeRecord
      funext i
      fin_cases i <;> simp [f,dataFields,dataReference,referenceFields,occurrenceRef])

/-- The reference-field witnesses with their target exposed in the exact
form required by `generatedEquality`.  Keeping these aliases explicit avoids
semireducible unfolding in downstream dependent applications. -/
def timeReferenceWitness (vars : Fin v ≃ V) :
    WordLinearWitness (boundEncoding (n := n) order vars) RecordProjection.encodeRecord
      (fun q => referenceFields order (timeReference q)) := by
  exact (timeFieldsWitness (n := n) order vars).outputCongr
    RecordProjection.encodeRecord (fun q => referenceFields order (timeReference q))
    (by intro q; rfl)

def dataReferenceWitness (vars : Fin v ≃ V) (r : σ.Rel) (k : Fin (σ.arity r)) :
    WordLinearWitness (boundEncoding (n := n) order vars) RecordProjection.encodeRecord
      (fun q => referenceFields order (dataReference r k q)) := by
  exact (dataFieldsWitness (n := n) order vars r k).outputCongr
    RecordProjection.encodeRecord (fun q => referenceFields order (dataReference r k q))
    (by intro q; rfl)

/-- A two-variable environment pairing a generated database reference with an
existing formula variable. -/
def pairEnv (generated : (q : BoundInput σ n V) →
    ValueRef σ n (Layout.capacity q.env.level)) (x : V) (q : BoundInput σ n V) :
    Env σ n (Fin 2) := ⟨q.env.level,![generated q,q.env.value x]⟩

def pairVars : Fin 2 ≃ Fin 2 := Equiv.refl _

def pairEnvWitness (vars : Fin v ≃ V)
    (generated : (q : BoundInput σ n V) → ValueRef σ n (Layout.capacity q.env.level))
    (G : WordLinearWitness (boundEncoding (n := n) order vars)
      RecordProjection.encodeRecord (fun q => referenceFields order (generated q)))
    (x : V) :
    WordLinearWitness (boundEncoding (n := n) order vars)
      (encoding order pairVars) (pairEnv generated x) := by
  let f := fun i (q : BoundInput σ n V) => fields order pairVars (pairEnv generated x q) i
  have W : ∀ i, WordLinearWitness (boundEncoding order vars)
      Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.cases ?_ (fun z => Fin.elim0 z) j
      exact (boundFieldWitness order vars 0).outputCongr Computability.encodeNat (f 0)
        (by intro q; simp [f,pairEnv])
    · have h : j.divNat = 0 ∨ j.divNat = 1 := by omega
      by_cases h0 : j.divNat = 0
      · exact (G.comp (RecordProjection.witness j.modNat)).outputCongr
          Computability.encodeNat (f (Fin.natAdd 1 j)) (by
            intro q; simp [f,fields,Fin.append_right,pairEnv,h0,pairVars])
      · have h1 : j.divNat = 1 := h.resolve_left h0
        exact ((parentWitness order vars).comp (selectField order vars x j.modNat)).outputCongr
          Computability.encodeNat (f (Fin.natAdd 1 j)) (by
            intro q; simp [f,fields,Fin.append_right,pairEnv,h1,pairVars])
  exact (WordLinearWitness.record _ f W).outputCongr (encoding order pairVars)
    (pairEnv generated x) (by intro q; rfl)

/-- A total constant-source family recognizing slots whose decoded relation is
`r` and whose padded argument coordinate is zero.  It is computed from the
actual slot record by the numeric-expression transducers. -/
def coordinateGuard (vars : Fin v ≃ V) (a b : Nat) (r : σ.Rel) :
    BoundFamily (n := n) order vars := by
  let A : BoundInput σ n V → Bool := fun q =>
    (OccurrenceSlotQuery.environment σ).evaluatePredicate (guardPredicate order r)
      ⟨q.env.level,q.slot.val⟩
  let Q := slotQueryWitness (n := n) order vars
  let P : BoolLinearWitness (boundEncoding order vars) A :=
    (Q.thenBool ((OccurrenceSlotQuery.environment σ).compilePredicate
      (guardPredicate order r))).congr (by intro q; rfl)
  let L := (boundFieldWitness (n := n) order vars 0).outputCongr
    Computability.encodeNat (fun q => 2^q.env.level) (by intro q; simp)
  let Z : WordLinearWitness (boundEncoding order vars) Computability.encodeNat
      (fun q => if A q then 1 else 0) :=
    (WordLinearWitness.ite P (DescriptorBinary.literal _ 1)
      (DescriptorBinary.literal _ 0)).outputCongr Computability.encodeNat
        (fun q => if A q then 1 else 0) (by intro q; by_cases h : A q <;> simp [h])
  exact {
    State := DescriptorTerminal.State
    fieldCount := 3
    descriptor := DescriptorTerminal.descriptor a b
    root := fun q => ⟨q.env.level,false,if A q then 1 else 0⟩
    rootMachine := DescriptorTerminal.rootWitness false L Z
    source := fun q => .const (A q)
    contract := fun k => DescriptorTerminal.contract (Layout.width σ n k) a b
    related := fun q => Or.inr ⟨A q,rfl,rfl,by by_cases h : A q <;> simp [h]⟩ }

/-- Reindex a reusable equality family by an actually serialized pair
consisting of one generated database reference and one existing reference. -/
def generatedEquality (E : DatabaseFamily.Equality order n a b)
    (vars : Fin v ≃ V)
    (generated : (q : BoundInput σ n V) → ValueRef σ n (Layout.capacity q.env.level))
    (G : WordLinearWitness (boundEncoding (n := n) order vars)
      RecordProjection.encodeRecord (fun q => referenceFields order (generated q)))
    (x : V) : BoundFamily (n := n) order vars :=
  DescriptorFamily.reindex (E.equal pairVars (0 : Fin 2) (1 : Fin 2)).family
    (pairEnv generated x) (pairEnvWitness order vars generated G x)

def timeEquality (E : DatabaseFamily.Equality order n a b)
    (vars : Fin v ≃ V) (x : V) : BoundFamily (n := n) order vars :=
  generatedEquality order E vars timeReference (timeReferenceWitness order vars) x

def argumentEquality (E : DatabaseFamily.Equality order n a b)
    (vars : Fin v ≃ V) (r : σ.Rel) (k : Fin (σ.arity r)) (x : V) :
    BoundFamily (n := n) order vars :=
  generatedEquality order E vars (dataReference r k)
    (dataReferenceWitness order vars r k) x


/-- The exact time-and-row activity mask for the coordinates retained by the
selected slot.  Unlike the generic data activity family, this remains valid
for nullary relation symbols, whose argument-zero coordinate is padding. -/
def rowActivity (vars : Fin v ≃ V) (a b : Nat) (r : σ.Rel) :
    BoundFamily (n := n) order vars := by
  let d : (q : BoundInput σ n V) → ActivityDescriptor.Node σ q.env.level :=
    fun q => .both (order.symm r) (selectedTime q) (selectedRow q)
  let f : Fin 5 → BoundInput σ n V → Nat :=
    ![fun q => 2^q.env.level,fun _ => 2,fun _ => (order.symm r).val,
      fun q => (selectedTime q).val,fun q => (selectedRow q).val]
  let Q := slotQueryWitness (n := n) order vars
  let T := Q.comp ((OccurrenceSlotQuery.environment σ).compile timeExpr)
  let R := Q.comp ((OccurrenceSlotQuery.environment σ).compile rowExpr)
  have W : ∀ i, WordLinearWitness (boundEncoding order vars)
      Computability.encodeNat (f i) := by
    intro i
    exact Fin.cases ((boundFieldWitness order vars 0).outputCongr
      Computability.encodeNat (f 0) (by intro q; simp [f]))
      (Fin.cases (DescriptorBinary.literal _ 2)
      (Fin.cases (DescriptorBinary.literal _ (order.symm r).val)
      (Fin.cases (T.outputCongr Computability.encodeNat (f 3)
        (by intro q; exact congrArg Computability.encodeNat (eval_timeExpr q)))
      (Fin.cases (R.outputCongr Computability.encodeNat (f 4)
        (by intro q; exact congrArg Computability.encodeNat (eval_rowExpr q)))
        (fun j => Fin.elim0 j))))) i
  let rootW : WordLinearWitness (boundEncoding order vars)
      ActivityDescriptorQuery.encoding
      (fun q => ActivityDescriptorQuery.ofNode (d q)) :=
    (WordLinearWitness.record 5 f W).outputCongr ActivityDescriptorQuery.encoding
      (fun q => ActivityDescriptorQuery.ofNode (d q)) (by
        intro q
        apply congrArg RecordProjection.encodeRecord
        funext i
        fin_cases i <;> simp [f,d,ActivityDescriptorQuery.ofNode,
          ActivityDescriptorQuery.fields])
  exact {
    State := ActivityDescriptorQuery.State
    fieldCount := 5
    descriptor := ActivityDescriptorQuery.descriptor σ n a b
    root := fun q => ActivityDescriptorQuery.ofNode (d q)
    rootMachine := rootW
    source := fun q => ActivityDescriptor.realize order (d q)
    contract := fun k => ActivityDescriptorQuery.contract σ n k a b order
    related := fun q => ⟨d q,rfl,rfl⟩ }

def boundConstant (vars : Fin v ≃ V) (a b : Nat) (c : Bool) :
    BoundFamily (n := n) order vars :=
  DescriptorFamily.constant (fun q : BoundInput σ n V => q.env.level) a b c
    ((boundFieldWitness order vars 0).outputCongr
      Computability.encodeNat (fun q => 2^q.env.level)
      (by intro q; simp))

def conjunctionList (vars : Fin v ≃ V) (a b : Nat) :
    List (BoundFamily (n := n) order vars) → BoundFamily (n := n) order vars
  | [] => boundConstant order vars a b true
  | F :: Fs => DescriptorFamily.binary 2 F (conjunctionList vars a b Fs)

def relationBody (E : DatabaseFamily.Equality order n a b)
    (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) : BoundFamily (n := n) order vars :=
  conjunctionList order vars a b
    ([coordinateGuard order vars a b r,rowActivity order vars a b r,
      timeEquality order E vars z] ++
      List.ofFn (fun k => argumentEquality order E vars r k (xs k)))

/-- Actual correlated database-relation family.  The outer fanout chooses one
padded argument-zero slot.  Every comparison below is generated from its same
retained time and row coordinates. -/
def relationFamily (E : DatabaseFamily.Equality order n a b)
    (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) : EnvFamily (n := n) order vars :=
  GuardedBinderFamily.fanout order vars a b (relationBody order E vars r z xs)

@[simp] theorem relationFamily_source
    (E : DatabaseFamily.Equality order n a b)
    (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) (s : Env σ n V) :
    (relationFamily order E vars r z xs).source s =
      ThresholdCircuit.orMany (fun i =>
        (relationBody order E vars r z xs).source ⟨s,i⟩) := rfl


end
end RV.Extensions.UniformTC0.Routes.Formula.DatabaseRelationEnvironment
