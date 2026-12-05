module
public import Extensions.UniformTC0.Routes.Formula.DescriptorBinaryCorrect
public import Extensions.UniformTC0.Routes.Machines.PowerAffineRun

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorTerminal
open RV.Extensions Machines DescriptorQueryMachine
noncomputable section

structure State where
  level : Nat
  input : Bool
  value : Nat

def fields (s : State) : Fin 3 → Nat := ![2^s.level,if s.input then 0 else 1,s.value]
abbrev encoding := nodeEncoding fields

def fieldWitness (i : Fin 3) : WordLinearWitness encoding Computability.encodeNat
    (fun s => fields s i) :=
  (RecordProjection.witness i).reindex encoding fields (by intro s; rfl)

def childMachine : WordLinearWitness (childEncoding fields) encoding Prod.fst := by
  let f := fun i (q : State × Nat) => fields q.1 i
  have W : ∀ i, WordLinearWitness (childEncoding fields) Computability.encodeNat (f i) :=
    fun i => ((RecordProjection.witness (i.castAdd 1)).reindex (childEncoding fields)
      (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)).outputCongr
      Computability.encodeNat (f i) (by intro q; simp [f])
  exact (WordLinearWitness.record 3 f W).outputCongr encoding Prod.fst (by intro q; rfl)

def powerMachine (a b d : Nat) : WordLinearWitness encoding Computability.encodeNat
    (fun s => 2^((a+b*s.level)*d)) := by
  let P := (fieldWitness 0).outputCongr (fun k => Computability.encodeNat (2^k))
    State.level (by intro s; rfl)
  let A := (PowerAffine.witness 0 0 (b*d) (a*d)).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^((a+b*s.level)*d))
    (by intro s; simp only [Function.comp_apply,id_eq]; congr 2 <;> ring)

def descriptor (a b : Nat) : Descriptor State 3 where
  fields := fields
  tag s := if s.input then 0 else 1
  arity := fun _ => 0
  cutoff := fun _ => 0
  inputIndex := State.value
  constantBit := State.value
  child := fun s _ => s
  exponent s := a+b*s.level
  tagMachine := fieldWitness 1
  arityMachine := DescriptorBinary.literal _ 0
  cutoffMachine := DescriptorBinary.literal _ 0
  inputMachine := fieldWitness 2
  constantMachine := fieldWitness 2
  childMachine := childMachine
  powerMachine := powerMachine a b

def contract (w a b : Nat) : SourceContract (descriptor a b) w where
  Related C s :=
    (∃ i : Fin w, C = .input i ∧ s.input = true ∧ s.value = i.val) ∨
    (∃ c : Bool, C = .const c ∧ s.input = false ∧ s.value = if c then 1 else 0)
  tag := by
    rintro C s (⟨i,rfl,hi,hv⟩ | ⟨c,rfl,hi,hv⟩) <;> simp [descriptor,hi,sourceTag]
  arity := by
    rintro C s (⟨i,rfl,hi,hv⟩ | ⟨c,rfl,hi,hv⟩) <;> rfl
  cutoff := by
    rintro C s (⟨i,rfl,hi,hv⟩ | ⟨c,rfl,hi,hv⟩) <;> rfl
  input := by
    rintro i s (⟨j,he,hi,hv⟩ | ⟨c,he,hi,hv⟩)
    · cases he; exact hv
    · cases he
  constant := by
    rintro c s (⟨j,he,hi,hv⟩ | ⟨d,he,hi,hv⟩)
    · cases he
    · cases he; exact hv
  child := by
    rintro C s (⟨i,rfl,hi,hv⟩ | ⟨c,rfl,hi,hv⟩) j <;> exact Fin.elim0 j
  exponent_child := by intro C s h i; rfl

def rootWitness {X : Type} {ix : X → List Bool} {level value : X → Nat}
    (input : Bool)
    (L : WordLinearWitness ix Computability.encodeNat (fun x => 2^(level x)))
    (V : WordLinearWitness ix Computability.encodeNat value) :
    WordLinearWitness ix encoding (fun x => ⟨level x,input,value x⟩) := by
  let f : Fin 3 → X → Nat := ![fun x => 2^(level x),fun _ => if input then 0 else 1,value]
  have W : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    exact Fin.cases L (Fin.cases (DescriptorBinary.literal _ (if input then 0 else 1))
      (Fin.cases V (fun j => Fin.elim0 j))) i
  exact (WordLinearWitness.record 3 f W).outputCongr encoding
    (fun x => ⟨level x,input,value x⟩) (by intro x; rfl)

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorTerminal
