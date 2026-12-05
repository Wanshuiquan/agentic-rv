module

public import Extensions.Structured.NumericWires
public import Extensions.Structured.Arithmetic.PolynomialFamily

@[expose] public section

namespace RV.Extensions.Structured

open Arithmetic ThresholdCircuit

def componentIndex : NumericComponent → Fin 3
  | .positive => 0
  | .negative => 1
  | .denominator => 2

def indexComponent (i : Fin 3) : NumericComponent :=
  if i = 0 then .positive else if i = 1 then .negative else .denominator

@[simp] theorem indexComponent_componentIndex (c : NumericComponent) :
    indexComponent (componentIndex c) = c := by
  cases c <;> decide

def numericVariable {m : Nat} (v : Fin m × NumericComponent) : Fin (m*3) :=
  finProdFinEquiv (v.1, componentIndex v.2)

/-- Each virtual magnitude input is supplied by real field bits and sign gates. -/
noncomputable def numericFeed {σ : Vocabulary} {n m N : Nat}
    (ρ : Fin m → ValueRef σ n N) :
    Fin ((m*3)*N) → ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  fun i =>
    let vk := finProdFinEquiv.symm i
    let vc := finProdFinEquiv.symm vk.1
    componentBitCircuit (ρ vc.1) (indexComponent vc.2) vk.2

@[simp] theorem numericFeed_at {σ : Vocabulary} {n m N : Nat}
    (ρ : Fin m → ValueRef σ n N) (v : Fin m) (c : NumericComponent) (k : Fin N) :
    numericFeed ρ (finProdFinEquiv (numericVariable (v,c),k)) =
      componentBitCircuit (ρ v) c k := by
  simp [numericFeed, numericVariable]

theorem inputNat_numericFeed {σ : Vocabulary} {n m N : Nat}
    (x : FixedInput σ n N) (h : x.Valid) (ρ : Fin m → ValueRef σ n N)
    (v : Fin m) (c : NumericComponent) :
    inputNat (fun i => (numericFeed ρ i).eval x.wireBits) (numericVariable (v,c)) =
      componentValue (x.refRat (ρ v)) c := by
  simp only [inputNat, numericFeed_at]
  exact componentBitCircuit_value x h (ρ v) c

theorem depth_numericFeed_le {σ : Vocabulary} {n m N : Nat}
    (ρ : Fin m → ValueRef σ n N) (i : Fin ((m*3)*N)) :
    (numericFeed ρ i).depth ≤ 4 :=
  depth_componentBitCircuit_le _ _ _

theorem size_numericFeed_le {σ : Vocabulary} {n m N : Nat}
    (ρ : Fin m → ValueRef σ n N) (i : Fin ((m*3)*N)) :
    (numericFeed ρ i).size ≤ 4 + 6*N :=
  size_componentBitCircuit_le _ _ _

end RV.Extensions.Structured
