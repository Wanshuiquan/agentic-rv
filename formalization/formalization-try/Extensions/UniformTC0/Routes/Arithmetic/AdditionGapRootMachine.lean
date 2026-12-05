module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapSourceContract

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapRootMachine
open RV.Extensions Machines
open RV.Extensions.UniformTC0.Layout.AdditionSpec
open AdditionGapDescriptor AdditionGapDescriptorQuery
open Formula.DescriptorQueryMachine
noncomputable section

def numericLiteral {X : Type} (ix : X → List Bool) (n : Nat) :
    WordLinearWitness ix Computability.encodeNat (fun _ => n) :=
  (WordConstant.witness ix (Computability.encodeNat n)).outputCongr
    Computability.encodeNat (fun _ => n) (by intro x; rfl)

def rootState (level a b q : Nat) (hq : q < columns a b) : State :=
  ofGate level 15 (outputGate a b ⟨q,hq⟩)

@[simp] theorem rootState_fields (level a b q : Nat) (hq : q < columns a b) :
    fields (rootState level a b q hq) = ![2^level,a,b,0,15,10,q,0,0,q,0] := by
  funext i
  fin_cases i <;> rfl

/-- Actual fixed-schema preparation of a padded-adder output root. -/
def witness {X : Type} {ix : X → List Bool}
    (level a b q : X → Nat) (hq : ∀ x, q x < columns (a x) (b x))
    (P : WordLinearWitness ix Computability.encodeNat (fun x => 2^(level x)))
    (A : WordLinearWitness ix Computability.encodeNat a)
    (B : WordLinearWitness ix Computability.encodeNat b)
    (Q : WordLinearWitness ix Computability.encodeNat q) :
    WordLinearWitness ix AdditionGapDescriptorQuery.encoding
      (fun x => rootState (level x) (a x) (b x) (q x) (hq x)) := by
  let z := numericLiteral ix 0
  let f := numericLiteral ix 15
  let t := numericLiteral ix 10
  let W : ∀ i : Fin 11, WordLinearWitness ix Computability.encodeNat
      (fun x => fields (rootState (level x) (a x) (b x) (q x) (hq x)) i) := by
    intro i
    exact Fin.cases P (fun i =>
      Fin.cases A (fun i =>
      Fin.cases B (fun i =>
      Fin.cases z (fun i =>
      Fin.cases f (fun i =>
      Fin.cases t (fun i =>
      Fin.cases Q (fun i =>
      Fin.cases z (fun i =>
      Fin.cases z (fun i =>
      Fin.cases Q (fun i =>
      Fin.cases z (fun i => Fin.elim0 i) i) i) i) i) i) i) i) i) i) i) i
  exact (WordLinearWitness.record 11 _ W).outputCongr
    AdditionGapDescriptorQuery.encoding
    (fun x => rootState (level x) (a x) (b x) (q x) (hq x)) (by intro x; rfl)

@[simp] theorem root_related (a b cap level q : Nat) (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (hq : q < columns a b) :
    (contract a b cap level hpow hcap).Related
      (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
        (AdditionGapDescriptor.root a b cap _ ⟨q,hq⟩))
      (rootState level a b q hq) := by
  left
  exact ⟨15, outputGate a b ⟨q,hq⟩, rfl, rfl⟩

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapRootMachine
