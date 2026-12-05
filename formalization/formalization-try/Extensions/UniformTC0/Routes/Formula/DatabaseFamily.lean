module

public import Extensions.UniformTC0.Routes.Formula.BoundedEnvironmentFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DatabaseFamily

open RV.Extensions Structured Machines DescriptorFamily GuardedBinderFamily
open RefEnvironmentMachine ExplicitOccurrenceSlots BoundedEnvironmentFamily

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable {order : Fin (Fintype.card σ.Rel) ≃ σ.Rel} {a b : Nat}

/-- The database leaves only require a reusable equality family.  Arithmetic
implementations can provide this interface without depending on the database
enumeration logic. -/
structure Equality (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n a b : Nat) where
  equal {v : Nat} {V : Type} (vars : Fin v ≃ V) (x y : V) :
    Certified (n := n) order vars a b

structure EqualityCorrect (E : Equality order n a b)
    (eqC : (k : Nat) → ValueRef σ n (Layout.capacity k) →
      ValueRef σ n (Layout.capacity k) →
      StructuredCircuit σ n (Layout.capacity k)) : Prop where
  equal : ∀ {v : Nat} {V : Type} (vars : Fin v ≃ V) (x y : V)
    (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool),
    ((E.equal vars x y).family.source s).eval bits =
      (eqC s.level (s.value x) (s.value y)).eval (Layout.project order bits)

/-- Bind one occurrence slot, mask it by the selected activity predicate, and
compare the bound reference with an existing environment reference. -/
def guardedEquality (E : Equality order n a b) (vars : Fin v ≃ V)
    (x : V) (dataOnly : Bool) : BoundFamily (n := n) order vars :=
  DescriptorFamily.binary 2 (activity order vars a b dataOnly)
    (boundBody order vars (E.equal (optionVars vars) none (some x)).family)

/-- Enumerate the rectangular occurrence layout with a data-only activity
mask.  Padding and time-prefix slots are rejected by the activity descriptor. -/
def dataFamily (E : Equality order n a b) (vars : Fin v ≃ V) (x : V) :
    EnvFamily (n := n) order vars :=
  fanout order vars a b (guardedEquality E vars x true)

@[simp] theorem dataFamily_source (E : Equality order n a b)
    (vars : Fin v ≃ V) (x : V) (s : Env σ n V) :
    (dataFamily E vars x).source s = ThresholdCircuit.orMany (fun i =>
      ThresholdCircuit.and2 ((activity order vars a b true).source ⟨s,i⟩)
        ((E.equal (optionVars vars) none (some x)).family.source
          (RefEnvironmentMachine.extend order ⟨s,i⟩))) := rfl


theorem dataFamily_source_safe (E : Equality order n a b)
    (vars : Fin v ≃ V) (x : V) (s : Env σ n V) :
    (dataFamily E vars x).source s = ThresholdCircuit.orMany (fun i =>
      ThresholdCircuit.and2 ((activity order vars a b true).source ⟨s,i⟩)
        ((boundBody order vars
          (E.equal (optionVars vars) none (some x)).family).source ⟨s,i⟩)) := rfl

/-- The time prefix is exactly all active slots minus the data-only slots. -/
def timeGuard (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) : BoundFamily (n := n) order vars :=
  DescriptorFamily.binary 2 (activity order vars a b false)
    (DescriptorFamily.neg (activity order vars a b true))

def timeEquality (E : Equality order n a b) (vars : Fin v ≃ V) (x : V) :
    BoundFamily (n := n) order vars :=
  DescriptorFamily.binary 2 (timeGuard order vars a b)
    (boundBody order vars (E.equal (optionVars vars) none (some x)).family)

def timeFamily (E : Equality order n a b) (vars : Fin v ≃ V) (x : V) :
    EnvFamily (n := n) order vars :=
  fanout order vars a b (timeEquality E vars x)

@[simp] theorem timeFamily_source (E : Equality order n a b)
    (vars : Fin v ≃ V) (x : V) (s : Env σ n V) :
    (timeFamily E vars x).source s = ThresholdCircuit.orMany (fun i =>
      ThresholdCircuit.and2
        (ThresholdCircuit.and2
          ((activity order vars a b false).source ⟨s,i⟩)
          (.neg ((activity order vars a b true).source ⟨s,i⟩)))
        ((E.equal (optionVars vars) none (some x)).family.source
          (RefEnvironmentMachine.extend order ⟨s,i⟩))) := rfl

theorem timeFamily_source_safe (E : Equality order n a b)
    (vars : Fin v ≃ V) (x : V) (s : Env σ n V) :
    (timeFamily E vars x).source s = ThresholdCircuit.orMany (fun i =>
      ThresholdCircuit.and2
        ((timeGuard order vars a b).source ⟨s,i⟩)
        ((boundBody order vars
          (E.equal (optionVars vars) none (some x)).family).source ⟨s,i⟩)) := rfl

def data (E : Equality order n a b) (vars : Fin v ≃ V) (x : V) :
    Certified (n := n) order vars a b where
  family := dataFamily E vars x
  root_exponent s := rfl
  depth := (E.equal (optionVars vars) none (some x)).depth + 3
  budget := fun N => 1 + slotCount σ N *
    ((E.equal (optionVars vars) none (some x)).budget N + 4)
  polynomial := Arithmetic.PolyBound.one_add
    (Arithmetic.PolyBound.mul (slotCount_poly σ)
      (Arithmetic.PolyBound.add
        (E.equal (optionVars vars) none (some x)).polynomial
        (Arithmetic.PolyBound.const 4)))
  depth_le s := by
    rw [dataFamily_source,ThresholdCircuit.depth_orMany]
    have hs : Finset.univ.sup (fun i : Fin (slotCount σ (Layout.capacity s.level)) =>
        (ThresholdCircuit.and2 ((activity order vars a b true).source ⟨s,i⟩)
          ((E.equal (optionVars vars) none (some x)).family.source
            (RefEnvironmentMachine.extend order ⟨s,i⟩))).depth) ≤
        (E.equal (optionVars vars) none (some x)).depth + 2 := by
      apply Finset.sup_le
      intro i _
      refine (ThresholdCircuit.depth_and2_le _ _).trans ?_
      have ha := activity_depth_le order vars a b true (⟨s,i⟩ : BoundInput σ n V)
      have he := (E.equal (optionVars vars) none (some x)).depth_le
        (RefEnvironmentMachine.extend order ⟨s,i⟩)
      omega
    omega
  size_le s := by
    rw [dataFamily_source,ThresholdCircuit.size_orMany]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _i : Fin (slotCount σ (Layout.capacity s.level)),
          ((E.equal (optionVars vars) none (some x)).budget
            (Layout.capacity s.level) + 4) := by
        apply Finset.sum_le_sum
        intro i _
        rw [ThresholdCircuit.size_and2]
        have ha := activity_size_le order vars a b true (⟨s,i⟩ : BoundInput σ n V)
        have he0 := (E.equal (optionVars vars) none (some x)).size_le
          (RefEnvironmentMachine.extend order ⟨s,i⟩)
        have he : ((E.equal (optionVars vars) none (some x)).family.source
            (RefEnvironmentMachine.extend order ⟨s,i⟩)).size ≤
            (E.equal (optionVars vars) none (some x)).budget
              (Layout.capacity s.level) := by
          simpa [RefEnvironmentMachine.extend] using he0
        omega
      _ = slotCount σ (Layout.capacity s.level) *
          ((E.equal (optionVars vars) none (some x)).budget
            (Layout.capacity s.level) + 4) := by simp

theorem data_correct (E : Equality order n a b)
    (eqC : (k : Nat) → ValueRef σ n (Layout.capacity k) →
      ValueRef σ n (Layout.capacity k) → StructuredCircuit σ n (Layout.capacity k))
    (hE : EqualityCorrect E eqC)
    (vars : Fin v ≃ V) (x : V) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((data E vars x).family.source s).eval bits =
      (ExplicitRelationalLeaves.dataLeaf order (eqC s.level)
        (s.value x)).eval (Layout.project order bits) := by
  change ((dataFamily E vars x).source s).eval bits = _
  rw [dataFamily_source_safe]
  unfold ExplicitRelationalLeaves.dataLeaf
  apply Bool.eq_iff_iff.mpr
  rw [ThresholdCircuit.eval_orMany,ThresholdCircuit.eval_orMany]
  apply exists_congr
  intro i
  rw [ThresholdCircuit.eval_and2,ThresholdCircuit.eval_and2]
  rw [show ((activity order vars a b true).source ⟨s,i⟩).eval bits =
      (ExplicitRelationalLeaves.dataActiveCircuit order i).eval
        (Layout.project order bits) from
    ActivityDescriptor.eval_root order true i bits]
  have heq :
      ((boundBody order vars
        (E.equal (optionVars vars) none (some x)).family).source ⟨s,i⟩).eval bits =
      (eqC s.level (slotRef order i) (s.value x)).eval
        (Layout.project order bits) := by
    simpa [boundBody,DescriptorFamily.reindex,RefEnvironmentMachine.extend] using
      hE.equal (optionVars vars) none (some x)
        (RefEnvironmentMachine.extend order ⟨s,i⟩) bits
  rw [heq]

def time (E : Equality order n a b) (vars : Fin v ≃ V) (x : V) :
    Certified (n := n) order vars a b where
  family := timeFamily E vars x
  root_exponent s := rfl
  depth := (E.equal (optionVars vars) none (some x)).depth + 5
  budget := fun N => 1 + slotCount σ N *
    ((E.equal (optionVars vars) none (some x)).budget N + 9)
  polynomial := Arithmetic.PolyBound.one_add
    (Arithmetic.PolyBound.mul (slotCount_poly σ)
      (Arithmetic.PolyBound.add
        (E.equal (optionVars vars) none (some x)).polynomial
        (Arithmetic.PolyBound.const 9)))
  depth_le s := by
    rw [timeFamily_source,ThresholdCircuit.depth_orMany]
    have hs : Finset.univ.sup (fun i : Fin (slotCount σ (Layout.capacity s.level)) =>
        (ThresholdCircuit.and2
          (ThresholdCircuit.and2
            ((activity order vars a b false).source ⟨s,i⟩)
            (.neg ((activity order vars a b true).source ⟨s,i⟩)))
          ((E.equal (optionVars vars) none (some x)).family.source
            (RefEnvironmentMachine.extend order ⟨s,i⟩))).depth) ≤
        (E.equal (optionVars vars) none (some x)).depth + 4 := by
      apply Finset.sup_le
      intro i _
      refine (ThresholdCircuit.depth_and2_le _ _).trans ?_
      have hall := activity_depth_le order vars a b false (⟨s,i⟩ : BoundInput σ n V)
      have hdata := activity_depth_le order vars a b true (⟨s,i⟩ : BoundInput σ n V)
      have hg := ThresholdCircuit.depth_and2_le
        ((activity order vars a b false).source ⟨s,i⟩)
        (.neg ((activity order vars a b true).source ⟨s,i⟩))
      have he := (E.equal (optionVars vars) none (some x)).depth_le
        (RefEnvironmentMachine.extend order ⟨s,i⟩)
      simp only [ThresholdCircuit.depth] at hg
      omega
    omega
  size_le s := by
    rw [timeFamily_source,ThresholdCircuit.size_orMany]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _i : Fin (slotCount σ (Layout.capacity s.level)),
          ((E.equal (optionVars vars) none (some x)).budget
            (Layout.capacity s.level) + 9) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [ThresholdCircuit.size_and2,ThresholdCircuit.size]
        have hall := activity_size_le order vars a b false (⟨s,i⟩ : BoundInput σ n V)
        have hdata := activity_size_le order vars a b true (⟨s,i⟩ : BoundInput σ n V)
        have he0 := (E.equal (optionVars vars) none (some x)).size_le
          (RefEnvironmentMachine.extend order ⟨s,i⟩)
        have he : ((E.equal (optionVars vars) none (some x)).family.source
            (RefEnvironmentMachine.extend order ⟨s,i⟩)).size ≤
            (E.equal (optionVars vars) none (some x)).budget
              (Layout.capacity s.level) := by
          simpa [RefEnvironmentMachine.extend] using he0
        omega
      _ = slotCount σ (Layout.capacity s.level) *
          ((E.equal (optionVars vars) none (some x)).budget
            (Layout.capacity s.level) + 9) := by simp


theorem time_correct (E : Equality order n a b)
    (eqC : (k : Nat) → ValueRef σ n (Layout.capacity k) →
      ValueRef σ n (Layout.capacity k) → StructuredCircuit σ n (Layout.capacity k))
    (hE : EqualityCorrect E eqC)
    (vars : Fin v ≃ V) (x : V) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((time E vars x).family.source s).eval bits =
      (Structured.timeLeaf (eqC s.level) (s.value x)).eval
        (Layout.project order bits) := by
  change ((timeFamily E vars x).source s).eval bits = _
  rw [timeFamily_source_safe]
  change (ThresholdCircuit.orMany (fun i => ThresholdCircuit.and2
    (ThresholdCircuit.and2 ((activity order vars a b false).source ⟨s,i⟩)
      (.neg ((activity order vars a b true).source ⟨s,i⟩)))
    ((boundBody order vars
      (E.equal (optionVars vars) none (some x)).family).source ⟨s,i⟩))).eval bits = _
  unfold Structured.timeLeaf
  apply Bool.eq_iff_iff.mpr
  rw [ThresholdCircuit.eval_orMany,ThresholdCircuit.eval_orMany]
  constructor
  · rintro ⟨i,hi⟩
    rw [ThresholdCircuit.eval_and2,ThresholdCircuit.eval_and2,
      ThresholdCircuit.eval] at hi
    have hall : ((activity order vars a b false).source ⟨s,i⟩).eval bits =
        (ExplicitStructuredFO.activeCircuit order i).eval
          (Layout.project order bits) := by
      exact ActivityDescriptor.eval_root order false i bits
    have hdata : ((activity order vars a b true).source ⟨s,i⟩).eval bits =
        (ExplicitRelationalLeaves.dataActiveCircuit order i).eval
          (Layout.project order bits) := by
      exact ActivityDescriptor.eval_root order true i bits
    have heq :
        ((boundBody order vars
          (E.equal (optionVars vars) none (some x)).family).source ⟨s,i⟩).eval bits =
        (eqC s.level (slotRef order i) (s.value x)).eval
          (Layout.project order bits) := by
      simpa [boundBody,DescriptorFamily.reindex,RefEnvironmentMachine.extend] using
        hE.equal (optionVars vars) none (some x)
          (RefEnvironmentMachine.extend order ⟨s,i⟩) bits
    rw [hall,hdata,heq] at hi
    by_cases ht : i.val < Layout.capacity s.level
    · let j : Fin (Layout.capacity s.level) := ⟨i.val,ht⟩
      have hij : i = timeSlot j := Fin.ext rfl
      have href : slotRef (n := n) order i = occurrenceRef (.inl j) := by
        rw [hij,slotRef_timeSlot]
      rw [href] at hi
      refine ⟨j,?_⟩
      rw [ThresholdCircuit.eval_and2]
      simpa [hij,ExplicitStructuredFO.activeCircuit,
        ExplicitRelationalLeaves.dataActiveCircuit,ThresholdCircuit.eval,
        timeSlot] using hi
    · have heq :
          (ExplicitStructuredFO.activeCircuit (n := n) order i).eval
              (Layout.project order bits) =
          (ExplicitRelationalLeaves.dataActiveCircuit (n := n) order i).eval
              (Layout.project order bits) := by
        unfold ExplicitStructuredFO.activeCircuit ExplicitRelationalLeaves.dataActiveCircuit
        simp only [ht, ↓reduceDIte]
      rw [heq] at hi
      cases hbit : (ExplicitRelationalLeaves.dataActiveCircuit (n := n) order i).eval
          (Layout.project order bits) <;> simp [hbit] at hi
  · rintro ⟨j,hj⟩
    refine ⟨timeSlot j,?_⟩
    rw [ThresholdCircuit.eval_and2,ThresholdCircuit.eval_and2,ThresholdCircuit.eval]
    have hall : ((activity order vars a b false).source
        ⟨s,timeSlot j⟩).eval bits =
        (ExplicitStructuredFO.activeCircuit order (timeSlot j)).eval
          (Layout.project order bits) := by
      exact ActivityDescriptor.eval_root order false (timeSlot j) bits
    have hdata : ((activity order vars a b true).source
        ⟨s,timeSlot j⟩).eval bits =
        (ExplicitRelationalLeaves.dataActiveCircuit order (timeSlot j)).eval
          (Layout.project order bits) := by
      exact ActivityDescriptor.eval_root order true (timeSlot j) bits
    have heq :
        ((boundBody order vars
          (E.equal (optionVars vars) none (some x)).family).source
            ⟨s,timeSlot j⟩).eval bits =
        (eqC s.level (slotRef order (timeSlot j)) (s.value x)).eval
          (Layout.project order bits) := by
      simpa [boundBody,DescriptorFamily.reindex,RefEnvironmentMachine.extend] using
        hE.equal (optionVars vars) none (some x)
          (RefEnvironmentMachine.extend order ⟨s,timeSlot j⟩) bits
    rw [hall,hdata,heq,slotRef_timeSlot]
    simpa [ExplicitStructuredFO.activeCircuit,ExplicitRelationalLeaves.dataActiveCircuit,
      ThresholdCircuit.eval,timeSlot,RefEnvironmentMachine.extend] using hj

end
end RV.Extensions.UniformTC0.Routes.Formula.DatabaseFamily
