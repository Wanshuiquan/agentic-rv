module

public import Extensions.UniformTC0.Routes.Leaves.FieldEquality
public import Extensions.UniformTC0.Routes.Machines.PresburgerPredicates
public import Extensions.UniformTC0.Routes.Totalization.Endpoint

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform

open Model Machines.PresburgerPredicates
open Totalization

local infixr:35 " ∧ᵖ " => Predicate.conj
local infixr:30 " ∨ᵖ " => Predicate.disj
local prefix:40 "¬ᵖ " => Predicate.neg

abbrev E := Predicate.eq
abbrev L := Predicate.lt

def evenLength : Predicate := .rem 2 1 0 0 0 (by decide)
def zeroGate : Predicate := E 0 1 0 0
def residue (r : Nat) : Predicate := .rem 9 0 1 0 r (by decide)
def childResidue (r : Nat) : Predicate := .rem 9 0 0 1 r (by decide)

def validGate : Predicate := evenLength ∧ᵖ L (-9) 2 0 2
def blockGate : Predicate := evenLength ∧ᵖ L (-9) 2 0 0
def rootGate : Predicate := evenLength ∧ᵖ E (-9) 2 0 0

public def anyResidue (rs : List Nat) : Predicate :=
  rs.foldr (fun r p => residue r ∨ᵖ p) (E 0 0 0 1)


/-- Fixed arithmetic description of the edges of the flat nine-gate blocks. -/
def connected (w parent child : Nat) : Prop :=
  (parent < 9*w ∧
    (((parent%9=2 ∨ parent%9=3 ∨ parent%9=4 ∨ parent%9=6) ∧ parent=child+2) ∨
     ((parent%9=4 ∨ parent%9=6 ∨ parent%9=8) ∧ parent=child+1) ∨
     (parent%9=5 ∧ parent=child+5) ∨ (parent%9=5 ∧ parent=child+4) ∨
     (parent%9=7 ∧ parent=child+5) ∨ (parent%9=7 ∧ parent=child+6))) ∨
  (parent=9*w ∧ child<parent ∧ child%9=6)

public theorem connected_lt {w parent child : Nat} (h : connected w parent child) :
    child < parent := by
  rcases h with ⟨_,h⟩ | ⟨_,_,_⟩
  · rcases h with h|h|h|h|h|h <;> rcases h with ⟨_,h⟩ <;> omega
  · omega

/-- The same flat equality DAG with its gate labels exposed directly by
residue.  This form is convenient for the local-query proof and contains no
choice of a block enumeration. -/
noncomputable def directCircuit (w : Nat) : IndexedCircuit (w+w) where
  gateCount := w*9+1
  kind g :=
    if h : g.val < w*9 then
      match g.val%9 with
      | 0 => .input ⟨g.val/9, by
          have hd : g.val/9 < w := by
            rw [Nat.div_lt_iff_lt_mul (by omega : 0<9)]
            simpa [Nat.mul_comm] using h
          omega⟩
      | 1 => .input ⟨w+g.val/9, by
          have hd : g.val/9 < w := by
            rw [Nat.div_lt_iff_lt_mul (by omega : 0<9)]
            simpa [Nat.mul_comm] using h
          omega⟩
      | 2 | 3 => .neg
      | 4 | 5 | 7 => .threshold 2
      | 6 | 8 => .threshold 1
      | _ => .const false
    else .threshold w
  edge p c := by classical exact decide (connected w p.val c.val)
  output := ⟨w*9, by omega⟩
  edge_lt := by
    classical
    intro parent child h
    exact connected_lt (of_decide_eq_true h)

@[simp] theorem directCircuit_edge_iff (w : Nat)
    (p c : Fin (directCircuit w).gateCount) :
    (directCircuit w).edge p c = true ↔ connected w p.val c.val := by
  simp [directCircuit]

/-- The complete direct-connection table for equal adjacent fields.  On an
even length `N=2w`, block gate `9i+r` is selected by its fixed residue `r`;
the final gate `9w` is the conjunction root.  Odd lengths describe the actual
one-gate rejecting circuit used by totalization. -/
def table : Table where
  gateExists := validGate ∨ᵖ (¬ᵖ evenLength ∧ᵖ zeroGate)
  isOutput := rootGate ∨ᵖ (¬ᵖ evenLength ∧ᵖ zeroGate)
  isInput := blockGate ∧ᵖ
    ((residue 0 ∧ᵖ E 0 1 (-9) 0) ∨ᵖ
     (residue 1 ∧ᵖ E (-9) (-2) 18 (-2)))
  isConstFalse := ¬ᵖ evenLength ∧ᵖ zeroGate
  isConstTrue := E 0 0 0 1
  isNeg := blockGate ∧ᵖ anyResidue [2,3]
  isThreshold := evenLength ∧ᵖ
    ((blockGate ∧ᵖ anyResidue [4,5,7] ∧ᵖ E 0 0 1 2) ∨ᵖ
     (blockGate ∧ᵖ anyResidue [6,8] ∧ᵖ E 0 0 1 1) ∨ᵖ
     (rootGate ∧ᵖ E (-1) 0 2 0))
  edge := evenLength ∧ᵖ
    ((blockGate ∧ᵖ
      ((anyResidue [2,3,4,6] ∧ᵖ E 0 1 (-1) 2) ∨ᵖ
        (anyResidue [4,6,8] ∧ᵖ E 0 1 (-1) 1) ∨ᵖ
        (residue 5 ∧ᵖ E 0 1 (-1) 5) ∨ᵖ
        (residue 5 ∧ᵖ E 0 1 (-1) 4) ∨ᵖ
        (residue 7 ∧ᵖ E 0 1 (-1) 5) ∨ᵖ
        (residue 7 ∧ᵖ E 0 1 (-1) 6))) ∨ᵖ
     (rootGate ∧ᵖ childResidue 6 ∧ᵖ L 0 (-1) 1 0))

@[simp] theorem evenLength_eval (n g h : Nat) :
    evenLength.eval (n,g,h) = decide (n % 2 = 0) := by
  simp [evenLength, Predicate.eval]

/-- The table has an actual serialized finite machine before any semantic
identification with the indexed circuit. -/
noncomputable def localMachine :
    Machines.BoolLinearWitness LocalQuery.encode table.answers.answer := table.witness

end RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform
