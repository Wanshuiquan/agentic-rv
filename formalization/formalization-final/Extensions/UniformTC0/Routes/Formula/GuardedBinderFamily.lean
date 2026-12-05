module
public import Extensions.UniformTC0.Routes.Formula.DescriptorFamily
public import Extensions.UniformTC0.Routes.Formula.RefEnvironmentCarrier
public import Extensions.UniformTC0.Routes.Formula.ActivityRootMachine

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.GuardedBinderFamily
open RV.Extensions Structured Machines DescriptorQueryMachine DescriptorFamily
open RefEnvironmentMachine ExplicitOccurrenceSlots
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

abbrev EnvFamily (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :=
  Family (encoding (n := n) order vars) (Layout.width σ n) Env.level
abbrev BoundFamily (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :=
  Family (boundEncoding (n := n) order vars) (Layout.width σ n)
    (fun q : BoundInput σ n V => q.env.level)

def activity (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (dataOnly : Bool := false) : BoundFamily (n := n) order vars where
  State := ActivityDescriptorQuery.State
  fieldCount := 5
  descriptor := ActivityDescriptorQuery.descriptor σ n a b
  root q := ActivityRootMachine.root order dataOnly ⟨q.env.level,q.slot.val⟩
  rootMachine := (slotQueryWitness order vars).comp (ActivityRootMachine.witness order dataOnly)
  source q := ActivityDescriptor.realize order (ActivityDescriptor.root order dataOnly q.slot)
  contract k := ActivityDescriptorQuery.contract σ n k a b order
  related q := ⟨ActivityDescriptor.root order dataOnly q.slot,rfl,
    ActivityRootMachine.root_exact order dataOnly q.slot⟩

def boundBody (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (F : EnvFamily (n := n) order (optionVars vars)) : BoundFamily (n := n) order vars :=
  reindex F (RefEnvironmentMachine.extend order) (extendWitness order vars)

/-- Fixed syntax body, preceded by the activity mask of the chosen occurrence. -/
def guardedBody (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (F : EnvFamily (n := n) order (optionVars vars)) :
    BoundFamily (n := n) order vars :=
  binary 2 (activity order vars a b) (boundBody order vars F)

def rootAt (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (F : BoundFamily (n := n) order vars) (s : Env σ n V) (i : Nat) : F.State :=
  F.root (RefEnvironmentCarrier.normalize (s,i))

def rootAtWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (F : BoundFamily (n := n) order vars) :
    WordLinearWitness (RefEnvironmentCarrier.rawEncoding order vars)
      (nodeEncoding F.descriptor.fields) (fun q => rootAt order vars F q.1 q.2) :=
  (RefEnvironmentCarrier.normalizeWitness order vars).comp F.rootMachine

/-- Every candidate root is computed from the parent record and its slot.
Invalid slot numbers have a total fallback, but the source contract only
traverses the actual root arity. -/
def fanout (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (F : BoundFamily (n := n) order vars) : EnvFamily (n := n) order vars where
  State := DescriptorBinary.State (Env σ n V) F.State
  fieldCount := (1+v*5)+(F.fieldCount+1)
  descriptor := DescriptorFanout.descriptor (RefEnvironmentCarrier.descriptor order vars a b)
    F.descriptor (rootAt order vars F) (rootAtWitness order vars F)
  root s := ⟨s,rootAt order vars F s 0,0⟩
  rootMachine := DescriptorFanout.rootWitness (RefEnvironmentCarrier.descriptor order vars a b)
    F.descriptor (rootAt order vars F) (rootAtWitness order vars F)
    (WordIdentity.witness _)
  source s := .threshold (slotCount σ (Layout.capacity s.level)) 1
    (fun i => F.source ⟨s,i⟩)
  contract k := DescriptorFanout.contract (RefEnvironmentCarrier.descriptor order vars a b)
    F.descriptor (rootAt order vars F) (rootAtWitness order vars F) (F.contract k)
  related s := by
    left
    refine ⟨rfl,fun i => F.source ⟨s,i⟩,?_,rfl⟩
    intro i
    have he : RefEnvironmentCarrier.normalize (s,i.val) = (⟨s,i⟩ : BoundInput σ n V) := by
      have hi : i.val < slotCount σ (Layout.capacity s.level) := i.isLt
      simp [RefEnvironmentCarrier.normalize,hi]
    simpa only [rootAt,he] using F.related ⟨s,i⟩

def existsActive (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (F : EnvFamily (n := n) order (optionVars vars)) :
    EnvFamily (n := n) order vars :=
  fanout order vars a b (guardedBody order vars a b F)

@[simp] theorem fanout_exponent (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) (F : BoundFamily (n := n) order vars) (s : Env σ n V) :
    (fanout order vars a b F).descriptor.exponent ((fanout order vars a b F).root s) =
      a+b*s.level := rfl

 theorem activity_depth_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) (dataOnly : Bool) (q : BoundInput σ n V) :
    ((activity order vars a b dataOnly).source q).depth ≤ 1 := by
  change (ActivityDescriptor.realize order (ActivityDescriptor.root order dataOnly q.slot)).depth ≤ 1
  generalize ActivityDescriptor.root order dataOnly q.slot = d
  cases d <;> simp [ActivityDescriptor.realize,Leaves.ValidatorExplicit.inputWire,
    ThresholdCircuit.depth,ThresholdCircuit.and2]

 theorem activity_size_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) (dataOnly : Bool) (q : BoundInput σ n V) :
    ((activity order vars a b dataOnly).source q).size ≤ 3 := by
  change (ActivityDescriptor.realize order (ActivityDescriptor.root order dataOnly q.slot)).size ≤ 3
  generalize ActivityDescriptor.root order dataOnly q.slot = d
  cases d <;> simp [ActivityDescriptor.realize,Leaves.ValidatorExplicit.inputWire,
    ThresholdCircuit.size]


 theorem existsActive_source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) (F : EnvFamily (n := n) order (optionVars vars))
    (s : Env σ n V) :
    (existsActive order vars a b F).source s = ThresholdCircuit.orMany
      (fun i => ThresholdCircuit.and2 ((activity order vars a b false).source ⟨s,i⟩)
        (F.source (RefEnvironmentMachine.extend order ⟨s,i⟩))) := rfl
 theorem eval_existsActive (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b : Nat) (F : EnvFamily (n := n) order (optionVars vars))
    (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((existsActive order vars a b F).source s).eval bits = true ↔
      ∃ i : Fin (slotCount σ (Layout.capacity s.level)),
        (ExplicitStructuredFO.activeCircuit (n := n) order i).eval
          (Layout.project order bits) = true ∧
        (F.source (RefEnvironmentMachine.extend order ⟨s,i⟩)).eval bits = true := by
  change (ThresholdCircuit.orMany (fun i => ThresholdCircuit.and2
    ((activity order vars a b false).source ⟨s,i⟩)
    (F.source (RefEnvironmentMachine.extend order ⟨s,i⟩)))).eval bits = true ↔ _
  simp only [ThresholdCircuit.eval_orMany,ThresholdCircuit.eval_and2]
  apply exists_congr
  intro i
  rw [show ((activity order vars a b false).source ⟨s,i⟩).eval bits =
    (ExplicitStructuredFO.activeCircuit order i).eval (Layout.project order bits) from
    ActivityDescriptor.eval_root order false i bits]

 theorem existsActive_depth_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b d : Nat) (F : EnvFamily (n := n) order (optionVars vars))
    (s : Env σ n V)
    (h : ∀ i, (F.source (RefEnvironmentMachine.extend order ⟨s,i⟩)).depth ≤ d) :
    ((existsActive order vars a b F).source s).depth ≤ d+3 := by
  rw [existsActive_source]
  rw [ThresholdCircuit.depth_orMany]
  have hb : Finset.univ.sup (fun i : Fin (slotCount σ (Layout.capacity s.level)) =>
      (ThresholdCircuit.and2 ((activity order vars a b false).source ⟨s,i⟩)
        (F.source (RefEnvironmentMachine.extend order ⟨s,i⟩))).depth) ≤ d+2 := by
    apply Finset.sup_le
    intro i _
    apply (ThresholdCircuit.depth_and2_le _ _).trans
    have ha := activity_depth_le order vars a b false (⟨s,i⟩ : BoundInput σ n V)
    have hd := h i
    omega
  omega

 theorem existsActive_size_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (vars : Fin v ≃ V) (a b B : Nat) (F : EnvFamily (n := n) order (optionVars vars))
    (s : Env σ n V)
    (h : ∀ i, (F.source (RefEnvironmentMachine.extend order ⟨s,i⟩)).size ≤ B) :
    ((existsActive order vars a b F).source s).size ≤
      1+slotCount σ (Layout.capacity s.level)*(B+4) := by
  rw [existsActive_source]
  rw [ThresholdCircuit.size_orMany]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin (slotCount σ (Layout.capacity s.level)), (B+4) := by
      apply Finset.sum_le_sum
      intro i _
      rw [ThresholdCircuit.size_and2]
      have ha := activity_size_le order vars a b false (⟨s,i⟩ : BoundInput σ n V)
      have hs := h i
      omega
    _ = slotCount σ (Layout.capacity s.level)*(B+4) := by simp

end
end RV.Extensions.UniformTC0.Routes.Formula.GuardedBinderFamily
