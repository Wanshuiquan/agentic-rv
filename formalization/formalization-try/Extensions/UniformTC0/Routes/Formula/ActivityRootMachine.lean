module
public import Extensions.UniformTC0.Routes.Formula.ActivityDescriptorQuery

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.ActivityRootMachine
open RV.Extensions Structured Machines Machines.NumericExpression
open ExplicitOccurrenceSlots OccurrenceSlotQuery
noncomputable section
variable {σ : Vocabulary} {k : Nat}

abbrev E := Expr 2 2

def relationArity (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : E :=
  finiteLookup (fun r => σ.arity (order r)) (coordinates 0)

def stage (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (dataOnly : Bool) : E :=
  .ifLess (.field 1) (.power 0) (.literal (if dataOnly then 0 else 1))
    (.ifLess (coordinates 3) (relationArity order) (.literal 2) (.literal 0))

def rootRecord (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (dataOnly : Bool) : Fin 5 → E :=
  let j := stage order dataOnly
  ![.field 0,j,
    .ifEqual j (.literal 2) (coordinates 0) (.literal 0),
    .ifEqual j (.literal 1) (.field 1)
      (.ifEqual j (.literal 2) (coordinates 1) (.literal 0)),
    .ifEqual j (.literal 2) (coordinates 2) (.literal 0)]

def root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (dataOnly : Bool)
    (q : Query) : ActivityDescriptorQuery.State :=
  let r := fun i => (environment σ).evaluate (rootRecord order dataOnly i) q
  ⟨q.level,r 1,r 2,r 3,r 4⟩

def witness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (dataOnly : Bool) :
    WordLinearWitness encoding ActivityDescriptorQuery.encoding (root order dataOnly) :=
  ((environment σ).compileRecord 5 (rootRecord order dataOnly)).outputCongr
    ActivityDescriptorQuery.encoding (root order dataOnly) (by intro q; rfl)

theorem root_exact (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (dataOnly : Bool)
    (s : Fin (slotCount σ (Layout.capacity k))) :
    root order dataOnly ⟨k,s.val⟩ =
      ActivityDescriptorQuery.ofNode (ActivityDescriptor.root order dataOnly s) := by
  by_cases h : s.val < Layout.capacity k
  · have h' : s.val < 2^k := h
    cases dataOnly <;>
      simp [root, rootRecord, stage, ActivityDescriptor.root, ActivityDescriptorQuery.ofNode,
        Environment.evaluate, Expr.eval, environment, fields, Layout.capacity, h, h']
  · have h' : ¬ s.val < 2^k := h
    let p := unrankData s (Nat.le_of_not_gt h)
    have hc := coordinates_exact s (Nat.le_of_not_gt h)
    have hc0 : (environment σ).evaluate (coordinates 0) ⟨k,s.val⟩ = p.1.val := congrFun hc 0
    have hc1 : (environment σ).evaluate (coordinates 1) ⟨k,s.val⟩ = p.2.1.val := congrFun hc 1
    have hc2 : (environment σ).evaluate (coordinates 2) ⟨k,s.val⟩ = p.2.2.1.val := congrFun hc 2
    have hc3 : (environment σ).evaluate (coordinates 3) ⟨k,s.val⟩ = p.2.2.2.val := congrFun hc 3
    have hr : (environment σ).evaluate (relationArity order) ⟨k,s.val⟩ = σ.arity (order p.1) :=
      eval_finiteLookup _ _ _ _ p.1 hc0
    have hs : (environment σ).evaluate (stage order dataOnly) ⟨k,s.val⟩ =
        if p.2.2.2.val < σ.arity (order p.1) then 2 else 0 := by
      change (if s.val < 2^k then _ else
        if (environment σ).evaluate (coordinates 3) ⟨k,s.val⟩ <
          (environment σ).evaluate (relationArity order) ⟨k,s.val⟩ then 2 else 0) = _
      rw [if_neg h',hc3,hr]
    unfold root
    simp only [rootRecord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four]
    change ActivityDescriptorQuery.State.mk k
      ((environment σ).evaluate (stage order dataOnly) ⟨k,s.val⟩)
      (if (environment σ).evaluate (stage order dataOnly) ⟨k,s.val⟩ = 2 then
        (environment σ).evaluate (coordinates 0) ⟨k,s.val⟩ else 0)
      (if (environment σ).evaluate (stage order dataOnly) ⟨k,s.val⟩ = 1 then s.val else
        if (environment σ).evaluate (stage order dataOnly) ⟨k,s.val⟩ = 2 then
          (environment σ).evaluate (coordinates 1) ⟨k,s.val⟩ else 0)
      (if (environment σ).evaluate (stage order dataOnly) ⟨k,s.val⟩ = 2 then
        (environment σ).evaluate (coordinates 2) ⟨k,s.val⟩ else 0) = _
    rw [hs,hc0,hc1,hc2]
    by_cases ha : p.2.2.2.val < σ.arity (order p.1)
    all_goals simp [ActivityDescriptor.root,h,ActivityDescriptorQuery.ofNode,p,ha] at *

end
end RV.Extensions.UniformTC0.Routes.Formula.ActivityRootMachine
