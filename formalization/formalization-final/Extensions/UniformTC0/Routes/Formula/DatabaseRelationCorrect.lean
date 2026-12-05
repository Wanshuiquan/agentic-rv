module

public import Extensions.UniformTC0.Routes.Formula.DatabaseRelationFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DatabaseRelationCorrect

open RV.Extensions Structured Machines DescriptorFamily GuardedBinderFamily
open RefEnvironmentMachine ExplicitOccurrenceSlots
open DatabaseFamily DatabaseRelationEnvironment DatabaseRelationFamily
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable {order : Fin (Fintype.card σ.Rel) ≃ σ.Rel} {a b : Nat}

theorem eval_conjunctionList (vars : Fin v ≃ V)
    (Fs : List (BoundFamily (n := n) order vars)) (q : BoundInput σ n V)
    (bits : Fin (Layout.width σ n q.env.level) → Bool) :
    ((conjunctionList order vars a b Fs).source q).eval bits = true ↔
      ∀ F ∈ Fs, (F.source q).eval bits = true := by
  induction Fs with
  | nil => simp [conjunctionList,boundConstant,DescriptorFamily.constant,ThresholdCircuit.eval]
  | cons F Fs ih =>
      change (ThresholdCircuit.and2 (F.source q)
        ((conjunctionList order vars a b Fs).source q)).eval bits = true ↔ _
      rw [ThresholdCircuit.eval_and2,ih]
      simp only [List.mem_cons]
      aesop

theorem eval_generatedEquality (E : Equality order n a b)
    (eqC : (k : Nat) → ValueRef σ n (Layout.capacity k) →
      ValueRef σ n (Layout.capacity k) → StructuredCircuit σ n (Layout.capacity k))
    (hE : EqualityCorrect E eqC) (vars : Fin v ≃ V)
    (generated : (q : BoundInput σ n V) → ValueRef σ n (Layout.capacity q.env.level))
    (G : WordLinearWitness (boundEncoding (n := n) order vars)
      RecordProjection.encodeRecord (fun q => OccurrenceReferenceMachine.referenceFields order (generated q)))
    (x : V) (q : BoundInput σ n V)
    (bits : Fin (Layout.width σ n q.env.level) → Bool) :
    ((generatedEquality order E vars generated G x).source q).eval bits =
      (eqC q.env.level (generated q) (q.env.value x)).eval
        (Layout.project order bits) := by
  change ((E.equal pairVars (0 : Fin 2) (1 : Fin 2)).family.source
    (pairEnv generated x q)).eval bits = _
  simpa [pairEnv,pairVars] using hE.equal pairVars (0 : Fin 2) (1 : Fin 2)
    (pairEnv generated x q) bits

theorem eval_rowActivity (vars : Fin v ≃ V) (r : σ.Rel)
    (q : BoundInput σ n V) (bits : Fin (Layout.width σ n q.env.level) → Bool) :
    ((rowActivity order vars a b r).source q).eval bits = true ↔
      (timeMaskCircuit (selectedTime q)).eval (Layout.project order bits) = true ∧
      (rowMaskCircuit r (selectedTime q) (selectedRow q)).eval
        (Layout.project order bits) = true := by
  change (ActivityDescriptor.realize order
    (.both (order.symm r) (selectedTime q) (selectedRow q))).eval bits = true ↔ _
  simp [ActivityDescriptor.realize,ThresholdCircuit.eval_and2,timeMaskCircuit,rowMaskCircuit,
    Leaves.ValidatorExplicit.eval_inputWire_structured]

theorem eval_coordinateGuard (vars : Fin v ≃ V) (r : σ.Rel)
    (q : BoundInput σ n V) (bits : Fin (Layout.width σ n q.env.level) → Bool) :
    ((coordinateGuard order vars a b r).source q).eval bits = true ↔
      ∃ i j, q.slot = dataSlot (order.symm r,(i,(j,Layout.zArgument))) := by
  change (ThresholdCircuit.const
    ((OccurrenceSlotQuery.environment σ).evaluatePredicate (guardPredicate order r)
      ⟨q.env.level,q.slot.val⟩)).eval bits = true ↔ _
  simp only [ThresholdCircuit.eval]
  exact eval_guardPredicate_iff order r q

set_option maxHeartbeats 4000000 in
theorem relation_correct (E : Equality order n a b)
    (eqC : (k : Nat) → ValueRef σ n (Layout.capacity k) →
      ValueRef σ n (Layout.capacity k) → StructuredCircuit σ n (Layout.capacity k))
    (hE : EqualityCorrect E eqC) (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((relation E vars r z xs).family.source s).eval bits =
      (Structured.relationLeaf (eqC s.level) r (s.value z)
        (fun k => s.value (xs k))).eval (Layout.project order bits) := by
  apply Bool.eq_iff_iff.mpr
  change ((relationFamily order E vars r z xs).source s).eval bits = true ↔ _
  rw [relationFamily_source,ThresholdCircuit.eval_orMany]
  unfold Structured.relationLeaf
  rw [ThresholdCircuit.eval_orMany]
  constructor
  · rintro ⟨slot,hbody⟩
    have hall := (eval_conjunctionList (a := a) (b := b) vars _ ⟨s,slot⟩ bits).mp hbody
    have hg := hall (coordinateGuard order vars a b r) (by simp)
    obtain ⟨i,j,hslot⟩ := (eval_coordinateGuard (a := a) (b := b) vars r ⟨s,slot⟩ bits).mp hg
    change slot = dataSlot (order.symm r,(i,(j,Layout.zArgument))) at hslot
    have hr := hall (rowActivity order vars a b r) (by simp)
    have ht := hall (timeEquality order E vars z) (by simp)
    have ha : ∀ k, ((argumentEquality order E vars r k (xs k)).source ⟨s,slot⟩).eval bits = true := by
      intro k
      apply hall
      simp
    have htimeSel : selectedTime (⟨s,slot⟩ : BoundInput σ n V) = i := by
      rw [hslot]
      exact selectedTime_dataSlot s (order.symm r,(i,(j,Layout.zArgument)))
    have hrowSel : selectedRow (⟨s,slot⟩ : BoundInput σ n V) = j := by
      rw [hslot]
      exact selectedRow_dataSlot s (order.symm r,(i,(j,Layout.zArgument)))
    have hr' := (eval_rowActivity (a := a) (b := b) vars r
      (⟨s,slot⟩ : BoundInput σ n V) bits).mp hr
    rw [htimeSel,hrowSel] at hr'
    change ((generatedEquality order E vars timeReference
      (timeReferenceWitness order vars) z).source
      (⟨s,slot⟩ : BoundInput σ n V)).eval bits = true at ht
    have htimeEval := eval_generatedEquality E eqC hE vars timeReference
      (timeReferenceWitness order vars) z (⟨s,slot⟩ : BoundInput σ n V) bits
    have ht' := htimeEval.symm.trans ht
    have ha' : ∀ k, (eqC s.level
        (occurrenceRef (.inr ⟨r,i,j,k⟩)) (s.value (xs k))).eval
        (Layout.project order bits) = true := by
      intro k
      have hak := ha k
      change ((generatedEquality order E vars (dataReference r k)
        (dataReferenceWitness order vars r k) (xs k)).source
        (⟨s,slot⟩ : BoundInput σ n V)).eval bits = true at hak
      have hargEval := eval_generatedEquality E eqC hE vars (dataReference r k)
        (dataReferenceWitness order vars r k) (xs k)
        (⟨s,slot⟩ : BoundInput σ n V) bits
      have hak' := hargEval.symm.trans hak
      simpa [dataReference,htimeSel,hrowSel] using hak'
    refine ⟨i,?_⟩
    rw [ThresholdCircuit.eval_and2,ThresholdCircuit.eval_and2,
      ThresholdCircuit.eval_orMany]
    refine ⟨?_,?_,⟨j,?_⟩⟩
    · simpa using hr'.1
    · simpa [timeReference,htimeSel] using ht'
    · rw [ThresholdCircuit.eval_and2,ThresholdCircuit.eval_andMany]
      exact ⟨by simpa using hr'.2,ha'⟩
  · rintro ⟨i,hi⟩
    rw [ThresholdCircuit.eval_and2,ThresholdCircuit.eval_and2,
      ThresholdCircuit.eval_orMany] at hi
    obtain ⟨htime,heq, j,hj⟩ := hi
    rw [ThresholdCircuit.eval_and2,ThresholdCircuit.eval_andMany] at hj
    refine ⟨dataSlot (order.symm r,(i,(j,Layout.zArgument))),?_⟩
    let q : BoundInput σ n V :=
      ⟨s,dataSlot (order.symm r,(i,(j,Layout.zArgument)))⟩
    let Fs := [coordinateGuard order vars a b r,rowActivity order vars a b r,
      timeEquality order E vars z] ++
      List.ofFn (fun k => argumentEquality order E vars r k (xs k))
    change ((conjunctionList order vars a b Fs).source q).eval bits = true
    apply (eval_conjunctionList (a := a) (b := b) vars Fs q bits).mpr
    intro F hF
    simp only [Fs,List.mem_append,List.mem_cons,List.mem_ofFn] at hF
    rcases hF with (rfl | rfl | rfl | hfalse) | ⟨k,rfl⟩
    · dsimp only [q]
      apply (eval_coordinateGuard (a := a) (b := b) vars r
        (⟨s,dataSlot (order.symm r,(i,(j,Layout.zArgument)))⟩ : BoundInput σ n V)
        bits).mpr
      exact ⟨i,j,rfl⟩
    · dsimp only [q]
      apply (eval_rowActivity (a := a) (b := b) vars r
        (⟨s,dataSlot (order.symm r,(i,(j,Layout.zArgument)))⟩ : BoundInput σ n V)
        bits).mpr
      simpa using And.intro htime hj.1
    · dsimp only [q]
      change ((generatedEquality order E vars timeReference
        (timeReferenceWitness order vars) z).source
        (⟨s,dataSlot (order.symm r,(i,(j,Layout.zArgument)))⟩ : BoundInput σ n V)).eval
        bits = true
      have htimeEval := eval_generatedEquality E eqC hE vars timeReference
        (timeReferenceWitness order vars) z
        (⟨s,dataSlot (order.symm r,(i,(j,Layout.zArgument)))⟩ : BoundInput σ n V) bits
      apply htimeEval.trans
      simpa [timeReference] using heq
    · contradiction
    · dsimp only [q]
      change ((generatedEquality order E vars (dataReference r k)
        (dataReferenceWitness order vars r k) (xs k)).source
        (⟨s,dataSlot (order.symm r,(i,(j,Layout.zArgument)))⟩ : BoundInput σ n V)).eval
        bits = true
      have hargEval := eval_generatedEquality E eqC hE vars (dataReference r k)
        (dataReferenceWitness order vars r k) (xs k)
        (⟨s,dataSlot (order.symm r,(i,(j,Layout.zArgument)))⟩ : BoundInput σ n V) bits
      apply hargEval.trans
      simpa [dataReference] using hj.2 k

end
end RV.Extensions.UniformTC0.Routes.Formula.DatabaseRelationCorrect
