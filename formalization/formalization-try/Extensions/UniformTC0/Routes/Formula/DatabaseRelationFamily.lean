module

public import Extensions.UniformTC0.Routes.Formula.DatabaseRelationEnvironment

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DatabaseRelationFamily

open RV.Extensions Structured Machines DescriptorFamily GuardedBinderFamily
open RefEnvironmentMachine ExplicitOccurrenceSlots BoundedEnvironmentFamily
open DatabaseRelationEnvironment
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable {order : Fin (Fintype.card σ.Rel) ≃ σ.Rel} {a b : Nat}

theorem conjunctionList_depth_le (vars : Fin v ≃ V) (d : Nat)
    (Fs : List (BoundFamily (n := n) order vars))
    (q : BoundInput σ n V) (h : ∀ F ∈ Fs, (F.source q).depth ≤ d) :
    ((conjunctionList order vars a b Fs).source q).depth ≤ Fs.length*(d+1) := by
  induction Fs with
  | nil => simp [conjunctionList,boundConstant,DescriptorFamily.constant,ThresholdCircuit.depth]
  | cons F Fs ih =>
      change (ThresholdCircuit.and2 (F.source q)
        ((conjunctionList order vars a b Fs).source q)).depth ≤ _
      refine (ThresholdCircuit.depth_and2_le _ _).trans ?_
      have hf := h F (by simp)
      have hr := ih (fun G hG => h G (by simp [hG]))
      have hm : max (F.source q).depth
          ((conjunctionList order vars a b Fs).source q).depth ≤
          d + Fs.length*(d+1) := by
        apply (Nat.max_le).2
        constructor
        · exact hf.trans (Nat.le_add_right _ _)
        · exact hr.trans (Nat.le_add_left _ _)
      simp only [List.length_cons]
      nlinarith

theorem conjunctionList_size_le (vars : Fin v ≃ V) (B : Nat)
    (Fs : List (BoundFamily (n := n) order vars))
    (q : BoundInput σ n V) (h : ∀ F ∈ Fs, (F.source q).size ≤ B) :
    ((conjunctionList order vars a b Fs).source q).size ≤ 1+Fs.length*(B+2) := by
  induction Fs with
  | nil => simp [conjunctionList,boundConstant,DescriptorFamily.constant,ThresholdCircuit.size]
  | cons F Fs ih =>
      change (ThresholdCircuit.and2 (F.source q)
        ((conjunctionList order vars a b Fs).source q)).size ≤ _
      rw [ThresholdCircuit.size_and2]
      have hf := h F (by simp)
      have hr := ih (fun G hG => h G (by simp [hG]))
      simp only [List.length_cons]
      nlinarith

private theorem component_depth
    (E : DatabaseFamily.Equality order n a b)
    (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) (q : BoundInput σ n V)
    (F : BoundFamily (n := n) order vars)
    (hF : F ∈ ([coordinateGuard order vars a b r,rowActivity order vars a b r,
      timeEquality order E vars z] ++
      List.ofFn (fun k => argumentEquality order E vars r k (xs k)))) :
    (F.source q).depth ≤ (E.equal pairVars (0 : Fin 2) (1 : Fin 2)).depth + 1 := by
  simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.mem_ofFn] at hF
  rcases hF with (rfl | rfl | rfl | h) | ⟨k,rfl⟩
  · simp [coordinateGuard,ThresholdCircuit.depth]
  · change (ActivityDescriptor.realize order
      (.both (order.symm r) (selectedTime q) (selectedRow q))).depth ≤ _
    refine (ThresholdCircuit.depth_and2_le _ _).trans ?_
    have h₁ : (Leaves.ValidatorExplicit.inputWire (n := n) order
        (.inl (selectedTime q))).depth ≤ 0 := by
      simp [Leaves.ValidatorExplicit.inputWire,ThresholdCircuit.depth]
    have h₂ : (Leaves.ValidatorExplicit.inputWire (n := n) order
        (.inr (.inr (.inl ⟨order (order.symm r),selectedTime q,selectedRow q⟩)))).depth ≤ 0 := by
      simp [Leaves.ValidatorExplicit.inputWire,ThresholdCircuit.depth]
    have hd : 0 < (E.equal pairVars (0 : Fin 2) (1 : Fin 2)).depth+1 := by omega
    omega
  · exact (E.equal pairVars (0 : Fin 2) (1 : Fin 2)).depth_le
      (pairEnv timeReference z q) |>.trans (Nat.le_add_right _ _)
  · contradiction
  · exact (E.equal pairVars (0 : Fin 2) (1 : Fin 2)).depth_le
      (pairEnv (dataReference r k) (xs k) q) |>.trans (Nat.le_add_right _ _)

private theorem component_size
    (E : DatabaseFamily.Equality order n a b)
    (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) (q : BoundInput σ n V)
    (F : BoundFamily (n := n) order vars)
    (hF : F ∈ ([coordinateGuard order vars a b r,rowActivity order vars a b r,
      timeEquality order E vars z] ++
      List.ofFn (fun k => argumentEquality order E vars r k (xs k)))) :
    (F.source q).size ≤
      (E.equal pairVars (0 : Fin 2) (1 : Fin 2)).budget
        (Layout.capacity q.env.level) + 3 := by
  simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.mem_ofFn] at hF
  rcases hF with (rfl | rfl | rfl | h) | ⟨k,rfl⟩
  · simp [coordinateGuard,ThresholdCircuit.size]
  · change (ActivityDescriptor.realize order
      (.both (order.symm r) (selectedTime q) (selectedRow q))).size ≤ _
    simp [ActivityDescriptor.realize,Leaves.ValidatorExplicit.inputWire,
      ThresholdCircuit.size]
  · exact (E.equal pairVars (0 : Fin 2) (1 : Fin 2)).size_le
      (pairEnv timeReference z q) |>.trans (Nat.le_add_right _ _)
  · contradiction
  · exact (E.equal pairVars (0 : Fin 2) (1 : Fin 2)).size_le
      (pairEnv (dataReference r k) (xs k) q) |>.trans (Nat.le_add_right _ _)

/-- Polynomially bounded actual descriptor family for a database relation.
All generated argument references share the selected time and row. -/
def relation (E : DatabaseFamily.Equality order n a b)
    (vars : Fin v ≃ V) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V) : Certified (n := n) order vars a b where
  family := relationFamily order E vars r z xs
  root_exponent := by intro s; rfl
  depth := (3+σ.arity r)*((E.equal pairVars (0 : Fin 2) (1 : Fin 2)).depth+2)+1
  budget := fun N => 1+slotCount σ N *
    (1+(3+σ.arity r)*((E.equal pairVars (0 : Fin 2) (1 : Fin 2)).budget N+5))
  polynomial := Arithmetic.PolyBound.one_add
    (Arithmetic.PolyBound.mul (slotCount_poly σ)
      (Arithmetic.PolyBound.one_add
        (Arithmetic.PolyBound.mul
          (Arithmetic.PolyBound.const (3+σ.arity r))
          (Arithmetic.PolyBound.add
            (E.equal pairVars (0 : Fin 2) (1 : Fin 2)).polynomial
            (Arithmetic.PolyBound.const 5)))))
  depth_le s := by
    rw [relationFamily_source,ThresholdCircuit.depth_orMany]
    have hs : Finset.univ.sup (fun i : Fin (slotCount σ (Layout.capacity s.level)) =>
        ((relationBody order E vars r z xs).source ⟨s,i⟩).depth) ≤
        (3+σ.arity r)*((E.equal pairVars (0 : Fin 2) (1 : Fin 2)).depth+2) := by
      apply Finset.sup_le
      intro i _
      let Fs := [coordinateGuard order vars a b r,rowActivity order vars a b r,
        timeEquality order E vars z] ++
        List.ofFn (fun k => argumentEquality order E vars r k (xs k))
      have h := conjunctionList_depth_le (σ := σ) (n := n) (order := order)
        (a := a) (b := b) vars
        ((E.equal pairVars (0 : Fin 2) (1 : Fin 2)).depth+1) Fs ⟨s,i⟩
        (component_depth E vars r z xs ⟨s,i⟩)
      change ((relationBody order E vars r z xs).source ⟨s,i⟩).depth ≤ _ at h ⊢
      have hlen : Fs.length = 3+σ.arity r := by simp [Fs]; omega
      rw [hlen] at h
      simpa [Nat.add_assoc] using h
    omega
  size_le s := by
    rw [relationFamily_source,ThresholdCircuit.size_orMany]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _i : Fin (slotCount σ (Layout.capacity s.level)),
          (1+(3+σ.arity r)*
            ((E.equal pairVars (0 : Fin 2) (1 : Fin 2)).budget
              (Layout.capacity s.level)+5)) := by
        apply Finset.sum_le_sum
        intro i _
        let Fs := [coordinateGuard order vars a b r,rowActivity order vars a b r,
          timeEquality order E vars z] ++
          List.ofFn (fun k => argumentEquality order E vars r k (xs k))
        have h := conjunctionList_size_le (σ := σ) (n := n) (order := order)
          (a := a) (b := b) vars
          ((E.equal pairVars (0 : Fin 2) (1 : Fin 2)).budget
            (Layout.capacity s.level)+3) Fs ⟨s,i⟩
          (component_size E vars r z xs ⟨s,i⟩)
        change ((relationBody order E vars r z xs).source ⟨s,i⟩).size ≤ _ at h ⊢
        have hlen : Fs.length = 3+σ.arity r := by simp [Fs]; omega
        rw [hlen] at h
        simpa [Nat.add_assoc] using h
      _ = slotCount σ (Layout.capacity s.level) *
          (1+(3+σ.arity r)*
            ((E.equal pairVars (0 : Fin 2) (1 : Fin 2)).budget
              (Layout.capacity s.level)+5)) := by simp

end
end RV.Extensions.UniformTC0.Routes.Formula.DatabaseRelationFamily
