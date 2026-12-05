module
public import Extensions.UniformTC0.Routes.Formula.ActivityRootMachine
public import Extensions.UniformTC0.Routes.Arithmetic.ValueRefRootMachine

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.OccurrenceReferenceMachine
open RV.Extensions Structured Machines Machines.NumericExpression
open ExplicitOccurrenceSlots OccurrenceSlotQuery
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {k : Nat}

/-- Formula environments store these five numeric address fields. -/
def referenceFields {n N : Nat} (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ValueRef σ n N → Fin 5 → Nat
  | .inl (.inl i) => ![0,0,i.val,0,0]
  | .inl (.inr (.inl ⟨r,i,j,a⟩)) => ![1,(order.symm r).val,i.val,j.val,a.val]
  | .inl (.inr (.inr v)) => ![2,0,0,0,v.val]
  | .inr _ => ![3,0,0,0,0]

abbrev E := Expr 2 2

def dataField (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : E :=
  .ifLess (.field 1) (.power 0) (.literal 0)
    (.ifLess (coordinates 3) (ActivityRootMachine.relationArity order) (.literal 1) (.literal 0))

def record (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Fin 5 → E :=
  let d := dataField order
  ![d,.ifEqual d (.literal 1) (coordinates 0) (.literal 0),
    .ifLess (.field 1) (.power 0) (.field 1) (coordinates 1),
    .ifEqual d (.literal 1) (coordinates 2) (.literal 0),
    .ifEqual d (.literal 1) (coordinates 3) (.literal 0)]

def witness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness encoding RecordProjection.encodeRecord
      (fun q i => (environment σ).evaluate (record order i) q) :=
  (environment σ).compileRecord 5 (record order)

theorem record_exact {n : Nat} (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : Fin (slotCount σ (Layout.capacity k))) :
    (fun i => (environment σ).evaluate (record order i) ⟨k,s.val⟩) =
      referenceFields order (slotRef (n := n) order s) := by
  by_cases h : s.val < Layout.capacity k
  · have h' : s.val < 2^k := h
    funext i
    fin_cases i <;> simp [record,dataField,environment,Environment.evaluate,Expr.eval,
      fields,slotRef,h,h',referenceFields,occurrenceRef]
  · have h' : ¬ s.val < 2^k := h
    let p := unrankData s (Nat.le_of_not_gt h)
    have hc := coordinates_exact s (Nat.le_of_not_gt h)
    have hc0 : (environment σ).evaluate (coordinates 0) ⟨k,s.val⟩ = p.1.val := congrFun hc 0
    have hc1 : (environment σ).evaluate (coordinates 1) ⟨k,s.val⟩ = p.2.1.val := congrFun hc 1
    have hc2 : (environment σ).evaluate (coordinates 2) ⟨k,s.val⟩ = p.2.2.1.val := congrFun hc 2
    have hc3 : (environment σ).evaluate (coordinates 3) ⟨k,s.val⟩ = p.2.2.2.val := congrFun hc 3
    have hr : (environment σ).evaluate (ActivityRootMachine.relationArity order) ⟨k,s.val⟩ =
        σ.arity (order p.1) := eval_finiteLookup _ _ _ _ p.1 hc0
    have hd : (environment σ).evaluate (dataField order) ⟨k,s.val⟩ =
        if p.2.2.2.val < σ.arity (order p.1) then 1 else 0 := by
      change (if s.val < 2^k then 0 else
        if (environment σ).evaluate (coordinates 3) ⟨k,s.val⟩ <
          (environment σ).evaluate (ActivityRootMachine.relationArity order) ⟨k,s.val⟩ then 1 else 0) = _
      rw [if_neg h',hc3,hr]
    funext i
    fin_cases i
    all_goals simp only [record, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val]
    all_goals simp only [Environment.evaluate, Expr.eval] at hd hc0 hc1 hc2 hc3 ⊢
    all_goals try rw [hd] <;> try rw [hc0] <;> try rw [hc1] <;> try rw [hc2] <;> try rw [hc3]
    all_goals by_cases ha : p.2.2.2.val < σ.arity (order p.1)
    all_goals simp [slotRef,h,referenceFields,occurrenceRef,ha,p,environment,fields,h'] at *
    all_goals simp_all [Expr.eval,Layout.capacity]
    all_goals exact fun hh => False.elim (h hh)

end
end RV.Extensions.UniformTC0.Routes.Formula.OccurrenceReferenceMachine
