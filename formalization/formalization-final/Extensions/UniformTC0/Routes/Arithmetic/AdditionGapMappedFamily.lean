module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapFamily
public import Extensions.UniformTC0.Routes.Formula.DescriptorContext
public import Extensions.UniformTC0.Routes.Formula.DescriptorSubstitutionCorrect
public import Extensions.UniformTC0.Routes.Formula.DescriptorFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapMappedFamily
open RV.Extensions Machines
open Formula DescriptorQueryMachine DescriptorFamily
open AdditionGapDescriptor AdditionGapDescriptorQuery AdditionGapRootMachine
open RV.Extensions.UniformTC0.Layout.AdditionSpec
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type} {c : Nat}

def queryFields (cf : C → Fin c → Nat) (q : C × Nat) : Fin (c+1) → Nat :=
  Fin.append (cf q.1) ![q.2]

abbrev queryEncoding (cf : C → Fin c → Nat) := nodeEncoding (queryFields cf)

/-- The context and requested bit are both retained in the serialized query. -/
def contextQueryWitness (cf : C → Fin c → Nat) :
    WordLinearWitness (queryEncoding cf) (nodeEncoding cf) Prod.fst := by
  let f := fun i (q : C × Nat) => cf q.1 i
  have W : ∀ i, WordLinearWitness (queryEncoding cf) Computability.encodeNat (f i) := by
    intro i
    exact ((RecordProjection.witness (i.castAdd 1)).reindex (queryEncoding cf)
      (queryFields cf) (by intro q; rfl)).outputCongr Computability.encodeNat (f i)
      (by intro q; simp [f,queryFields])
  exact (WordLinearWitness.record c f W).outputCongr (nodeEncoding cf) Prod.fst
    (by intro q; rfl)

def bitQueryWitness (cf : C → Fin c → Nat) :
    WordLinearWitness (queryEncoding cf) Computability.encodeNat Prod.snd :=
  ((RecordProjection.witness (Fin.natAdd c 0)).reindex (queryEncoding cf)
    (queryFields cf) (by intro q; rfl)).outputCongr Computability.encodeNat Prod.snd
    (by intro q; simp [queryFields])

/-- At an outer input node, construct the exact context-index query accepted by
an operand-bit family. -/
def leafQueryWitness (cf : C → Fin c → Nat)
    (D : DescriptorQueryMachine.Descriptor S m) (leafIndex : S → Nat)
    (IW : WordLinearWitness (nodeEncoding D.fields) Computability.encodeNat leafIndex) :
    WordLinearWitness (DescriptorContext.encoding cf D) (queryEncoding cf)
      (fun s => (s.context,leafIndex s.node)) := by
  let CW := DescriptorContext.contextWitness cf D
  let IW := (DescriptorContext.nodeWitness cf D).comp IW
  let f := fun i (s : DescriptorContext.State C S) =>
    queryFields cf (s.context,leafIndex s.node) i
  have W : ∀ i, WordLinearWitness (DescriptorContext.encoding cf D)
      Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (CW.comp ((RecordProjection.witness j).reindex (nodeEncoding cf) cf
        (by intro x; rfl))).outputCongr Computability.encodeNat (f (j.castAdd 1))
        (by intro s; simp [f,queryFields])
    · exact Fin.cases
        (IW.outputCongr Computability.encodeNat (f (Fin.natAdd c 0))
          (by intro s; simp [f,queryFields]))
        (fun j => Fin.elim0 j) j
  exact (WordLinearWitness.record (c+1) f W).outputCongr (queryEncoding cf)
    (fun s => (s.context,leafIndex s.node)) (by intro s; rfl)

variable {I : Type} {width : I → Nat} {index : C → I}

/-- A concrete carry-lookahead addition family. `L` supplies its `a+b` operand
bits: slots below `a` are the left word and the remaining slots are the right
word. The resulting source is substitution into the exact padded-adder tree. -/
def family (cf : C → Fin c → Nat)
    (level a b cap : C → Nat)
    (leafIndex : AdditionGapDescriptorQuery.State → Nat)
    (feed : ∀ x : C, Fin (a x+b x) → Nat)
    (IW : WordLinearWitness AdditionGapDescriptorQuery.encoding Computability.encodeNat leafIndex)
    (hpow : ∀ x, cap x = 2^(level x))
    (hcap : ∀ x, columns (a x) (b x) ≤ cap x)
    (hmap : ∀ (x : C) (i : Fin (a x+b x)) (s : AdditionGapDescriptorQuery.State),
      (AdditionGapDescriptorQuery.contract (a x) (b x) (cap x) (level x)
        (hpow x) (hcap x)).Related (.input i) s → leafIndex s = feed x i)
    (L : Family (queryEncoding cf) width (fun q => index q.1))
    (P : WordLinearWitness (queryEncoding cf) Computability.encodeNat
      (fun q => cap q.1))
    (A : WordLinearWitness (queryEncoding cf) Computability.encodeNat
      (fun q => a q.1))
    (B : WordLinearWitness (queryEncoding cf) Computability.encodeNat
      (fun q => b q.1))
    (out : C × Nat → Nat)
    (Q : WordLinearWitness (queryEncoding cf) Computability.encodeNat out)
    (hq : ∀ q : C × Nat, out q < columns (a q.1) (b q.1))
    : Family (queryEncoding cf) width (fun q => index q.1) := by
  let D := AdditionGapDescriptorQuery.descriptor
  let CD := DescriptorContext.descriptor cf D
  let QW := leafQueryWitness cf D leafIndex IW
  let R := QW.comp L.rootMachine
  let SD := DescriptorSubstitution.descriptor CD L.descriptor
    (fun s => L.root (s.context,leafIndex s.node)) R
  let outerRoot := fun q : C × Nat =>
    DescriptorContext.State.mk q.1 (rootState (level q.1) (a q.1) (b q.1) (out q) (hq q))
  let PP : WordLinearWitness (queryEncoding cf) Computability.encodeNat
      (fun q => 2^(level q.1)) := P.outputCongr Computability.encodeNat _ (by
        intro q; rw [← hpow q.1])
  let AR := AdditionGapRootMachine.witness (fun q => level q.1) (fun q => a q.1)
    (fun q => b q.1) out hq PP A B Q
  let AR0 : WordLinearWitness (queryEncoding cf) (nodeEncoding D.fields)
      (fun q => rootState (level q.1) (a q.1) (b q.1) (out q) (hq q)) :=
    AR.outputCongr (nodeEncoding D.fields) _ (by intro q; rfl)
  let OR : WordLinearWitness (queryEncoding cf) (nodeEncoding CD.fields) outerRoot :=
    DescriptorContext.rootWitness cf D (contextQueryWitness cf) AR0
  exact {
    State := DescriptorBinary.State (DescriptorContext.State C AdditionGapDescriptorQuery.State) L.State
    fieldCount := (c+11)+(L.fieldCount+1)
    descriptor := SD
    root := fun q => ⟨outerRoot q,L.root (q.1,leafIndex (outerRoot q).node),0⟩
    rootMachine := DescriptorSubstitution.rootWitness CD L.descriptor
      (fun s => L.root (s.context,leafIndex s.node)) R OR
    source := fun q => ThresholdCircuit.subst (fun i => L.source (q.1,feed q.1 i))
      (AdditionGapDescriptor.realize (hcap q.1) (directSystem (a q.1+b q.1))
        (directLeaf (a q.1) (b q.1))
        (AdditionGapDescriptor.root (a q.1) (b q.1) (cap q.1) _ ⟨out q,hq q⟩))
    contract := fun i => DescriptorContext.unionContract SD
      (fun xi : {x : C // index x = i} => by
        rcases xi with ⟨x,hx⟩
        exact hx ▸ DescriptorSubstitution.contract CD L.descriptor
          (fun s => L.root (s.context,leafIndex s.node)) R
          (DescriptorContext.contract cf D
            (AdditionGapDescriptorQuery.contract (a x) (b x) (cap x) (level x)
              (hpow x) (hcap x)) x)
          (L.contract (index x)) (fun j => L.source (x,feed x j)) (by
            intro j s hs
            rcases hs with ⟨hc,hs⟩
            have hm := hmap x j s.node hs
            simpa [hc,hm] using L.related (x,feed x j)))
    related := fun q => ⟨⟨q.1,rfl⟩,DescriptorSubstitution.related_root CD L.descriptor
      (fun s => L.root (s.context,leafIndex s.node)) R
      (DescriptorContext.contract cf D
        (AdditionGapDescriptorQuery.contract (a q.1) (b q.1) (cap q.1) (level q.1)
          (hpow q.1) (hcap q.1)) q.1)
      (L.contract (index q.1)) (fun i => L.source (q.1,feed q.1 i)) (by
        intro i s hs
        rcases hs with ⟨hc,hs⟩
        have hm := hmap q.1 i s.node hs
        simpa [hc,hm] using L.related (q.1,feed q.1 i))
      ⟨rfl,AdditionGapRootMachine.root_related (a q.1) (b q.1) (cap q.1)
        (level q.1) (out q) (hpow q.1) (hcap q.1) (hq q)⟩⟩
  }

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapMappedFamily
