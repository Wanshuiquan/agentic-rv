module

public import Extensions.UniformTC0.Routes.LIA.SignedCongruenceDispatch
public import Extensions.UniformTC0.Routes.Formula.RefEnvironmentMachine
public import Extensions.UniformTC0.Routes.Formula.DescriptorSubstitutionCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.SignedReferenceContext

open RV.Extensions Structured Machines
open Formula Formula.DescriptorQueryMachine Formula.RefEnvironmentMachine
open Formula.OccurrenceReferenceMachine
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

/-- A dependent reference together with its normalized level.  This is the
context retained while the congruence descriptor descends through its gates. -/
structure Context where
  level : Nat
  reference : ValueRef σ n (Layout.capacity level)

def fields (q : Context (σ := σ) (n := n)) : Fin 6 → Nat :=
  Fin.cons (2^q.level) (referenceFields order q.reference)

abbrev encoding := nodeEncoding (fields (σ := σ) (n := n) order)
abbrev childEncoding := Formula.DescriptorQueryMachine.childEncoding
  (fields (σ := σ) (n := n) order)

def fieldWitness (i : Fin 6) : WordLinearWitness (encoding (σ := σ) (n := n) order)
    Computability.encodeNat (fun q => fields order q i) :=
  (RecordProjection.witness i).reindex (encoding order) (fields order) (by intro q; rfl)

def parentWitness : WordLinearWitness (childEncoding (σ := σ) (n := n) order)
    (encoding order) Prod.fst := by
  let f := fun i (q : Context (σ := σ) (n := n) × Nat) => fields order q.1 i
  have W : ∀ i, WordLinearWitness (childEncoding order) Computability.encodeNat (f i) := by
    intro i
    exact ((RecordProjection.witness (i.castAdd 1)).reindex (childEncoding order)
      (fun q => Fin.append (fields order q.1) ![q.2]) (by intro q; rfl)).outputCongr
      Computability.encodeNat (f i) (by intro q; simp [f])
  exact (WordLinearWitness.record 6 f W).outputCongr (encoding order) Prod.fst
    (by intro q; rfl)

def descriptor (a b : Nat) : Descriptor (Context (σ := σ) (n := n)) 6 where
  fields := fields order
  tag := fun _ => 1
  arity := fun _ => 0
  cutoff := fun _ => 0
  inputIndex := fun _ => 0
  constantBit := fun _ => 0
  child := fun q _ => q
  exponent := fun q => a+b*q.level
  tagMachine := DescriptorBinary.literal _ 1
  arityMachine := DescriptorBinary.literal _ 0
  cutoffMachine := DescriptorBinary.literal _ 0
  inputMachine := DescriptorBinary.literal _ 0
  constantMachine := DescriptorBinary.literal _ 0
  childMachine := parentWitness order
  powerMachine := fun d =>
    let P := (fieldWitness order 0).outputCongr (fun k => Computability.encodeNat (2^k))
      Context.level (by intro q; rfl)
    let A := (PowerAffine.witness 0 0 (b*d) (a*d)).reindex
      (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
    (P.comp A).outputCongr Computability.encodeNat
      (fun q => 2^((a+b*q.level)*d)) (by
        intro q; simp only [Function.comp_apply,id_eq]; congr 2 <;> ring)

def contract (a b width : Nat) : SourceContract (descriptor (σ := σ) (n := n) order a b) width where
  Related C _ := C = .const false
  tag := by rintro _ _ rfl; rfl
  arity := by rintro _ _ rfl; rfl
  cutoff := by rintro _ _ rfl; rfl
  input := by rintro i _ h; cases h
  constant := by rintro c _ h; cases h; rfl
  child := by rintro _ _ rfl i; exact Fin.elim0 i
  exponent_child := by rintro _ _ rfl i; exact Fin.elim0 i

def ofEnv (x : V) (s : Env σ n V) : Context (σ := σ) (n := n) :=
  ⟨s.level,s.value x⟩

def rootWitness (vars : Fin v ≃ V) (x : V) :
    WordLinearWitness (RefEnvironmentMachine.encoding order vars) (encoding order)
      (ofEnv (σ := σ) (n := n) x) := by
  let f := fun i (s : Env σ n V) => fields order (ofEnv x s) i
  have W : ∀ i, WordLinearWitness (RefEnvironmentMachine.encoding order vars)
      Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (RefEnvironmentMachine.fieldWitness order vars 0).outputCongr
        Computability.encodeNat (f 0) (by intro s; rfl)
    · exact (RefEnvironmentMachine.selectField order vars x j).outputCongr
        Computability.encodeNat (f j.succ) (by intro s; rfl)
  exact (WordLinearWitness.record 6 f W).outputCongr (encoding order) (ofEnv x)
    (by intro s; rfl)

end
end RV.Extensions.UniformTC0.Routes.LIA.SignedReferenceContext
