module
public import Extensions.UniformTC0.Routes.Formula.RefEnvironmentMachine
public import Extensions.UniformTC0.Routes.Formula.DescriptorFanout

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.RefEnvironmentCarrier
open RV.Extensions Structured Machines Machines.NumericExpression
open RefEnvironmentMachine ExplicitOccurrenceSlots DescriptorQueryMachine
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

def env (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    Environment (encoding (n := n) order vars) (1+v*5) 1 where
  value := fun i s => fields order vars s i
  exponent := fun _ s => s.level
  valueMachine := fieldWitness order vars
  powerMachine := fun _ => (fieldWitness order vars 0).outputCongr Computability.encodeNat
    (fun s => 2^s.level) (by intro s; simp)

def countExpr (σ : Vocabulary) : Expr (1+v*5) 1 :=
  .add (.power 0) (Leaves.ValidatorWireAddressExpr.scale (Fintype.card σ.Rel)
    (.shift 0 (.shift 0 (.literal (Layout.argumentSlots σ)))))

theorem evaluate_count (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (s : Env σ n V) : (env order vars).evaluate (countExpr σ) s =
      slotCount σ (Layout.capacity s.level) := by
  simp [env,countExpr,Environment.evaluate,Expr.eval,slotCount,Layout.capacity]
  ring_nf
  simp

def countWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (encoding (n := n) order vars) Computability.encodeNat
      (fun s => slotCount σ (Layout.capacity s.level)) :=
  ((env order vars).compile (countExpr σ)).outputCongr Computability.encodeNat
    (fun s => slotCount σ (Layout.capacity s.level))
    (by intro s; rw [evaluate_count])

def powerWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b d : Nat) : WordLinearWitness (encoding (n := n) order vars) Computability.encodeNat
      (fun s => 2^((a+b*s.level)*d)) := by
  let P := (fieldWitness (n := n) order vars 0).outputCongr (fun k => Computability.encodeNat (2^k))
    Env.level (by intro s; simp)
  let A := (PowerAffine.witness 0 0 (b*d) (a*d)).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^((a+b*s.level)*d))
    (by intro s; simp only [Function.comp_apply,id_eq]; congr 2 <;> ring)

def rawFields (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (q : Env σ n V × Nat) : Fin ((1+v*5)+1) → Nat :=
  Fin.append (fields order vars q.1) ![q.2]
def rawEncoding (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (q : Env σ n V × Nat) : List Bool := RecordProjection.encodeRecord (rawFields order vars q)

def rawFieldWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (i : Fin ((1+v*5)+1)) : WordLinearWitness (rawEncoding (n := n) order vars)
      Computability.encodeNat (fun q => rawFields order vars q i) :=
  (RecordProjection.witness i).reindex (rawEncoding order vars) (rawFields order vars)
    (by intro q; rfl)

def parentWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (rawEncoding (n := n) order vars) (encoding order vars) Prod.fst := by
  let f := fun i (q : Env σ n V × Nat) => fields order vars q.1 i
  have W : ∀ i, WordLinearWitness (rawEncoding order vars) Computability.encodeNat (f i) :=
    fun i => (rawFieldWitness order vars (i.castAdd 1)).outputCongr Computability.encodeNat (f i)
      (by intro q; simp [f,rawFields])
  exact (WordLinearWitness.record _ f W).outputCongr (encoding order vars) Prod.fst
    (by intro q; rfl)

def slotWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (rawEncoding (n := n) order vars) Computability.encodeNat Prod.snd :=
  (rawFieldWitness order vars (Fin.natAdd (1+v*5) (0 : Fin 1))).outputCongr
    Computability.encodeNat Prod.snd (by intro q; simp [rawFields,Fin.append_right])

/-- A positive slot count follows from the timestamp prefix, including empty schemas. -/
theorem count_pos (σ : Vocabulary) (k : Nat) : 0 < slotCount σ (Layout.capacity k) := by
  have : 0 < Layout.capacity k := by unfold Layout.capacity; positivity
  unfold slotCount
  omega

def normalize (q : Env σ n V × Nat) : BoundInput σ n V :=
  ⟨q.1,if h : q.2 < slotCount σ (Layout.capacity q.1.level) then ⟨q.2,h⟩
    else ⟨0,count_pos σ q.1.level⟩⟩

def normalizeWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (rawEncoding (n := n) order vars) (boundEncoding order vars) normalize := by
  let P := parentWitness (n := n) order vars
  let J := slotWitness (n := n) order vars
  let C := P.comp (countWitness order vars)
  let G := NumericAdapter.less J C
  let B := WordLinearWitness.ite G J (DescriptorBinary.literal _ 0)
  have BN : WordLinearWitness (rawEncoding order vars) Computability.encodeNat
      (fun q : Env σ n V × Nat => (normalize q).slot.val) :=
    B.outputCongr Computability.encodeNat (fun q => (normalize q).slot.val)
      (by intro q; by_cases h : q.2 < slotCount σ (Layout.capacity q.1.level) <;> simp [normalize,h])
  let f := fun i (q : Env σ n V × Nat) => boundFields order vars (normalize q) i
  have W : ∀ i, WordLinearWitness (rawEncoding order vars) Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (rawFieldWitness order vars (j.castAdd 1)).outputCongr Computability.encodeNat
        (f (j.castAdd 1)) (by intro q; simp [f,boundFields,rawFields,normalize])
    · simp only [f,boundFields,Fin.append_right]
      exact Fin.cases BN (fun j => Fin.elim0 j) j
  exact (WordLinearWitness.record _ f W).outputCongr (boundEncoding order vars) normalize
    (by intro q; rfl)

def extendTotal (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (q : Env σ n V × Nat) :
    Env σ n (Option V) := RefEnvironmentMachine.extend order (normalize q)

def extendTotalWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (rawEncoding (n := n) order vars) (encoding order (optionVars vars))
      (extendTotal order) :=
  (normalizeWitness order vars).comp (extendWitness order vars)

@[simp] theorem extendTotal_valid (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : Env σ n V) (i : Fin (slotCount σ (Layout.capacity s.level))) :
    extendTotal order (s,i.val) = RefEnvironmentMachine.extend order ⟨s,i⟩ := by
  simp [extendTotal,normalize,i.isLt]

/-- Only its root arity/cutoff and field/power machines are used by fanout.
All child transitions retain the environment. -/
def descriptor (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) : Descriptor (Env σ n V) (1+v*5) where
  fields := fields order vars
  tag := fun _ => 3
  arity s := slotCount σ (Layout.capacity s.level)
  cutoff := fun _ => 1
  inputIndex := fun _ => 0
  constantBit := fun _ => 0
  child := fun s _ => s
  exponent s := a+b*s.level
  tagMachine := DescriptorBinary.literal _ 3
  arityMachine := countWitness order vars
  cutoffMachine := DescriptorBinary.literal _ 1
  inputMachine := DescriptorBinary.literal _ 0
  constantMachine := DescriptorBinary.literal _ 0
  childMachine := parentWitness order vars
  powerMachine := powerWitness order vars a b

end
end RV.Extensions.UniformTC0.Routes.Formula.RefEnvironmentCarrier
