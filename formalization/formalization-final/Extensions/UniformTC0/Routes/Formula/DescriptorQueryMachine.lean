module

public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler
public import Extensions.UniformTC0.Routes.Machines.BoundedQueryScan

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open Machines Machines.NumericExpression

noncomputable section

/-- A source descriptor is serialized as a fixed number of numeric fields.
The selected child slot is appended as one extra field. -/
def nodeEncoding {S : Type} {m : Nat} (fields : S → Fin m → Nat) (s : S) :=
  RecordProjection.encodeRecord (fields s)

def childEncoding {S : Type} {m : Nat} (fields : S → Fin m → Nat) (q : S × Nat) :=
  RecordProjection.encodeRecord (Fin.append (fields q.1) ![q.2])

/-- All operations used by the generic local table are actual machines.
Tag codes: input 0, constant 1, negation 2, threshold 3. Powers are computed
from the serialized descriptor; their exponent is only a semantic index. -/
structure Descriptor (S : Type) (m : Nat) where
  fields : S → Fin m → Nat
  tag : S → Nat
  arity : S → Nat
  cutoff : S → Nat
  inputIndex : S → Nat
  constantBit : S → Nat
  child : S → Nat → S
  exponent : S → Nat
  tagMachine : WordLinearWitness (nodeEncoding fields) Computability.encodeNat tag
  arityMachine : WordLinearWitness (nodeEncoding fields) Computability.encodeNat arity
  cutoffMachine : WordLinearWitness (nodeEncoding fields) Computability.encodeNat cutoff
  inputMachine : WordLinearWitness (nodeEncoding fields) Computability.encodeNat inputIndex
  constantMachine : WordLinearWitness (nodeEncoding fields) Computability.encodeNat constantBit
  childMachine : WordLinearWitness (childEncoding fields) (nodeEncoding fields)
    (fun q => child q.1 q.2)
  powerMachine : ∀ d, WordLinearWitness (nodeEncoding fields) Computability.encodeNat
    (fun s => 2 ^ (exponent s * d))

structure Query (S : Type) where
  node : S
  gate : Nat
  parameter : Nat

variable {S : Type} {m : Nat}

def values (D : Descriptor S m) (q : Query S) : Fin (m+2) → Nat :=
  Fin.append (D.fields q.node) ![q.gate,q.parameter]

def encoding (D : Descriptor S m) (q : Query S) : List Bool :=
  RecordProjection.encodeRecord (values D q)

def fieldWitness (D : Descriptor S m) (i : Fin (m+2)) :
    WordLinearWitness (encoding D) Computability.encodeNat (fun q => values D q i) :=
  (RecordProjection.witness i).reindex (encoding D) (values D) (by intro q; rfl)

def nodeWitness (D : Descriptor S m) :
    WordLinearWitness (encoding D) (nodeEncoding D.fields) Query.node := by
  let W := WordLinearWitness.record m (fun i (q : Query S) => D.fields q.node i)
    (fun i => (fieldWitness D (i.castAdd 2)).outputCongr Computability.encodeNat
      (fun q => D.fields q.node i) (by intro q; simp [values]))
  exact W.outputCongr (nodeEncoding D.fields) Query.node (by intro q; rfl)

def gateWitness (D : Descriptor S m) :
    WordLinearWitness (encoding D) Computability.encodeNat Query.gate :=
  (fieldWitness D (Fin.natAdd m (0 : Fin 2))).outputCongr Computability.encodeNat
    Query.gate (by intro q; rw [values, Fin.append_right]; rfl)

def parameterWitness (D : Descriptor S m) :
    WordLinearWitness (encoding D) Computability.encodeNat Query.parameter :=
  (fieldWitness D (Fin.natAdd m (1 : Fin 2))).outputCongr Computability.encodeNat
    Query.parameter (by intro q; rw [values, Fin.append_right]; rfl)

/-- Metadata, both query fields, and a dyadic block allowance, all computed
from the same original query word. -/
def environment (D : Descriptor S m) (d : Nat) : Environment (encoding D) 7 1 where
  value := ![fun q => D.tag q.node, fun q => D.arity q.node,
    fun q => D.cutoff q.node, fun q => D.inputIndex q.node,
    fun q => D.constantBit q.node, Query.gate, Query.parameter]
  exponent := fun _ q => D.exponent q.node * (d+1)
  valueMachine := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))))))) i
    · exact (nodeWitness D).comp D.tagMachine
    · exact (nodeWitness D).comp D.arityMachine
    · exact (nodeWitness D).comp D.cutoffMachine
    · exact (nodeWitness D).comp D.inputMachine
    · exact (nodeWitness D).comp D.constantMachine
    · exact gateWitness D
    · exact parameterWitness D
  powerMachine := fun _ => (nodeWitness D).comp (D.powerMachine (d+1))

/-- Assemble a complete next query, charging every descriptor field copy. -/
def assemble {X : Type} {ix : X → List Bool} (D : Descriptor S m)
    {node : X → S} {gate parameter : X → Nat}
    (N : WordLinearWitness ix (nodeEncoding D.fields) node)
    (G : WordLinearWitness ix Computability.encodeNat gate)
    (P : WordLinearWitness ix Computability.encodeNat parameter) :
    WordLinearWitness ix (encoding D) (fun x => ⟨node x,gate x,parameter x⟩) := by
  let f : Fin (m+2) → X → Nat := Fin.append
    (fun i x => D.fields (node x) i) ![gate,parameter]
  have W : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [f, Fin.append_left, Function.comp_def] using
        N.comp ((RecordProjection.witness j).reindex (nodeEncoding D.fields)
          D.fields (by intro s; rfl))
    · simp only [f, Fin.append_right]
      exact Fin.cases G (Fin.cases P (fun i => Fin.elim0 i)) j
  exact (WordLinearWitness.record (m+2) f W).outputCongr (encoding D)
    (fun x => ⟨node x,gate x,parameter x⟩) (by
      intro x
      congr 1
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [f, encoding, values]
      · fin_cases j <;> simp [f, encoding, values, Fin.append_right])

/-- Build the child-machine input from a descriptor and an actually computed
slot; appending a semantic slot without this machine would be insufficient. -/
def selectChild {X : Type} {ix : X → List Bool} (D : Descriptor S m)
    {node : X → S} {slot : X → Nat}
    (N : WordLinearWitness ix (nodeEncoding D.fields) node)
    (I : WordLinearWitness ix Computability.encodeNat slot) :
    WordLinearWitness ix (nodeEncoding D.fields) (fun x => D.child (node x) (slot x)) := by
  let f : Fin (m+1) → X → Nat := Fin.append
    (fun i x => D.fields (node x) i) ![slot]
  have W : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [f, Fin.append_left, Function.comp_def] using
        N.comp ((RecordProjection.witness j).reindex (nodeEncoding D.fields)
          D.fields (by intro s; rfl))
    · simp only [f, Fin.append_right]
      exact Fin.cases I (fun i => Fin.elim0 i) j
  let A := (WordLinearWitness.record (m+1) f W).outputCongr (childEncoding D.fields)
    (fun x => (node x,slot x)) (by
      intro x
      congr 1
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [f, childEncoding]
      · fin_cases j; simp [f, childEncoding, Fin.append_right])
  exact A.comp D.childMachine

abbrev E := Expr 7 1
abbrev P := Predicate 7 1

def block (D : Descriptor S m) (d : Nat) (s : S) : Nat := 2^(D.exponent s*(d+1))

def next (D : Descriptor S m) (reduceParameter : Bool) (d : Nat) (q : Query S) : Query S :=
  ⟨D.child q.node (q.gate / block D d q.node), q.gate % block D d q.node,
    if reduceParameter then q.parameter % block D d q.node else q.parameter⟩

def nextWitness (D : Descriptor S m) (reduceParameter : Bool) (d : Nat) :
    WordLinearWitness (encoding D) (encoding D) (next D reduceParameter d) := by
  let env := environment D d
  let C := selectChild D (nodeWitness D) (env.compile (.high 0 (.field 5)))
  let G := env.compile (.low 0 (.field 5))
  cases reduceParameter
  · exact assemble D C G (parameterWitness D)
  · exact assemble D C G (env.compile (.low 0 (.field 6)))

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
