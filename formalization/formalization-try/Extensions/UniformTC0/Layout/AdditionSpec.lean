module

public import Extensions.Structured.Arithmetic.Addition
public import Extensions.UniformTC0.Layout.Basic

@[expose] public section

/-!
# Explicit local gate coordinates for isolated binary addition

This is a mathematical direct-connection specification for a carry-lookahead
adder.  Gate names are fixed tuples, their ranks are mixed-radix arithmetic,
and the edge predicate uses only tag tests, equality, and comparisons of the
column coordinates.  It is not a timed-machine construction.
-/

namespace RV.Extensions.UniformTC0.Layout.AdditionSpec

open RV.Extensions Structured.Arithmetic

/-- Columns `0 .. max a b` include the final carry column. -/
def columns (a b : Nat) : Nat := max a b + 1

@[simp] theorem columns_pos (a b : Nat) : 0 < columns a b := by
  simp [columns]

/-- Sixteen padded tags, with eleven fixed gate kinds, with rectangular padding in the remaining fields:
left input, right input, generate, propagate, carry interval, carry OR,
three literal negations, odd-parity minterm, and output OR. -/
structure Gate (a b : Nat) where
  tag : Fin 16
  column : Fin (columns a b)
  source : Fin (columns a b)
  variant : Fin 4
deriving DecidableEq

/-- Exact padded gate-name space. -/
def gateCount (a b : Nat) : Nat := 64 * (columns a b) ^ 2

def gateProduct {a b : Nat} (g : Gate a b) :=
  (g.tag, (g.column, (g.source, g.variant)))

def gateOfProduct {a b : Nat}
    (g : Fin 16 × (Fin (columns a b) × (Fin (columns a b) × Fin 4))) : Gate a b :=
  ⟨g.1, g.2.1, g.2.2.1, g.2.2.2⟩

@[simp] theorem gateOfProduct_gateProduct {a b : Nat} (g : Gate a b) :
    gateOfProduct (gateProduct g) = g := by cases g; rfl

@[simp] theorem gateProduct_gateOfProduct {a b : Nat}
    (g : Fin 16 × (Fin (columns a b) × (Fin (columns a b) × Fin 4))) :
    gateProduct (gateOfProduct g) = g := by rcases g with ⟨t,j,i,v⟩; rfl

def gateStructEquiv {a b : Nat} :
    Gate a b ≃ Fin 16 × (Fin (columns a b) × (Fin (columns a b) × Fin 4)) where
  toFun := gateProduct
  invFun := gateOfProduct
  left_inv := gateOfProduct_gateProduct
  right_inv := gateProduct_gateOfProduct

def gateTailEquiv {a b : Nat} :
    (Fin (columns a b) × (Fin (columns a b) × Fin 4)) ≃
      Fin (columns a b * (columns a b * 4)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def gateEquiv {a b : Nat} : Gate a b ≃ Fin (gateCount a b) :=
  gateStructEquiv |>.trans
    (((Equiv.prodCongr (Equiv.refl _) gateTailEquiv).trans finProdFinEquiv).trans
      (finCongr (by simp [gateCount]; ring)))

/-- Arithmetic name of a gate.  No enumeration of a finite type occurs. -/
def rank {a b : Nat} (g : Gate a b) : Fin (gateCount a b) := gateEquiv g

def unrank {a b : Nat} (q : Fin (gateCount a b)) : Gate a b := gateEquiv.symm q

@[simp] theorem unrank_rank {a b : Nat} (g : Gate a b) : unrank (rank g) = g :=
  gateEquiv.symm_apply_apply g

@[simp] theorem rank_unrank {a b : Nat} (q : Fin (gateCount a b)) :
    rank (unrank q) = q := gateEquiv.apply_symm_apply q

/-- Concrete four-field address arithmetic. -/
theorem rank_val {a b : Nat} (g : Gate a b) :
    (rank g).val =
      ((g.tag.val * columns a b + g.column.val) * columns a b +
        g.source.val) * 4 + g.variant.val := by
  simp [rank, gateEquiv, gateStructEquiv, gateTailEquiv, gateProduct,
    finProdFinEquiv]
  ring

/-- Quadratic number of padded gate names in the original two input widths. -/
theorem gateCount_le_quadratic (a b : Nat) :
    gateCount a b ≤ 256 * (a + b + 1) ^ 2 := by
  have hm : max a b ≤ a + b := max_le (by omega) (by omega)
  have hc : columns a b ≤ 2 * (a + b + 1) := by
    simp only [columns]
    omega
  have hs := Nat.mul_self_le_mul_self hc
  unfold gateCount
  nlinarith

def zeroColumn (a b : Nat) : Fin (columns a b) := ⟨0, columns_pos a b⟩
def zeroVariant : Fin 4 := ⟨0, by omega⟩

def mkGate (a b tag : Nat) (htag : tag < 16)
    (j i : Fin (columns a b)) (v : Fin 4) : Gate a b :=
  ⟨⟨tag, htag⟩, j, i, v⟩

def leftGate (a b : Nat) (j : Fin (columns a b)) : Gate a b :=
  mkGate a b 0 (by omega) j (zeroColumn a b) zeroVariant

def rightGate (a b : Nat) (j : Fin (columns a b)) : Gate a b :=
  mkGate a b 1 (by omega) j (zeroColumn a b) zeroVariant

def generateGate (a b : Nat) (j : Fin (columns a b)) : Gate a b :=
  mkGate a b 2 (by omega) j (zeroColumn a b) zeroVariant

def propagateGate (a b : Nat) (j : Fin (columns a b)) : Gate a b :=
  mkGate a b 3 (by omega) j (zeroColumn a b) zeroVariant

def intervalGate (a b : Nat) (j i : Fin (columns a b)) : Gate a b :=
  mkGate a b 4 (by omega) j i zeroVariant

def carryGate (a b : Nat) (j : Fin (columns a b)) : Gate a b :=
  mkGate a b 5 (by omega) j (zeroColumn a b) zeroVariant

def negLeftGate (a b : Nat) (j : Fin (columns a b)) : Gate a b :=
  mkGate a b 6 (by omega) j (zeroColumn a b) zeroVariant

def negRightGate (a b : Nat) (j : Fin (columns a b)) : Gate a b :=
  mkGate a b 7 (by omega) j (zeroColumn a b) zeroVariant

def negCarryGate (a b : Nat) (j : Fin (columns a b)) : Gate a b :=
  mkGate a b 8 (by omega) j (zeroColumn a b) zeroVariant

def parityGate (a b : Nat) (j : Fin (columns a b)) (v : Fin 4) : Gate a b :=
  mkGate a b 9 (by omega) j (zeroColumn a b) v

def outputGate (a b : Nat) (j : Fin (columns a b)) : Gate a b :=
  mkGate a b 10 (by omega) j (zeroColumn a b) zeroVariant

def literalGate (a b : Nat) (j : Fin (columns a b))
    (slot : Fin 3) (positive : Bool) : Gate a b :=
  match slot.val, positive with
  | 0, true => leftGate a b j
  | 0, false => negLeftGate a b j
  | 1, true => rightGate a b j
  | 1, false => negRightGate a b j
  | _, true => carryGate a b j
  | _, false => negCarryGate a b j

/-- The four satisfying assignments of three-bit odd parity. -/
def oddMask : Fin 4 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 7

/-- An edge is a pair of explicit gate tuples. -/
structure Arc (a b : Nat) where
  parent : Gate a b
  child : Gate a b
deriving DecidableEq

/-- Complete local direct-connection relation.  Carry into column `j` is the
OR over `i<j` of `generate i` and every `propagate h`, `i<h<j`.  Negation
nodes make the four odd-parity minterms ordinary threshold AND gates. -/
def Connected {a b : Nat} (e : Arc a b) : Prop :=
  (∃ j, e.parent = generateGate a b j ∧
      (e.child = leftGate a b j ∨ e.child = rightGate a b j)) ∨
  (∃ j, e.parent = propagateGate a b j ∧
      (e.child = leftGate a b j ∨ e.child = rightGate a b j)) ∨
  (∃ j i, i.val < j.val ∧ e.parent = intervalGate a b j i ∧
      (e.child = generateGate a b i ∨
        ∃ h, i.val < h.val ∧ h.val < j.val ∧
          e.child = propagateGate a b h)) ∨
  (∃ j i, i.val < j.val ∧ e.parent = carryGate a b j ∧
      e.child = intervalGate a b j i) ∨
  (e.parent.tag.val = 6 ∧ e.child = leftGate a b e.parent.column) ∨
  (e.parent.tag.val = 7 ∧ e.child = rightGate a b e.parent.column) ∨
  (e.parent.tag.val = 8 ∧ e.child = carryGate a b e.parent.column) ∨
  (∃ (j : Fin (columns a b)) (v : Fin 4) (slot : Fin 3),
      e.parent = parityGate a b j v ∧
      e.child = literalGate a b j slot ((oddMask v).testBit slot.val)) ∨
  (∃ j v, e.parent = outputGate a b j ∧
      e.child = parityGate a b j v)

/-- Every coordinate except the two input tags has a fixed Boolean operation. -/
inductive Operation (inputWidth : Nat)
  | input (i : Fin inputWidth)
  | const (b : Bool)
  | andGate
  | orGate

deriving DecidableEq

/-- Local interpretation of a gate name.  High padded input columns are false.
The remaining cases depend only on the fixed tag. -/
def operation (a b : Nat) (g : Gate a b) : Operation (a + b) :=
  if hleft : g = leftGate a b g.column then
    if h : g.column.val < a then
      .input ((⟨g.column.val, h⟩ : Fin a).castAdd b)
    else .const false
  else if hright : g = rightGate a b g.column then
    if h : g.column.val < b then
      .input ((⟨g.column.val, h⟩ : Fin b).natAdd a)
    else .const false
  else if g.tag.val = 2 ∨ g.tag.val = 4 ∨ g.tag.val = 9 then .andGate
  else .orGate

/-- All arithmetic used by a connection query is visible in the tuple fields:
only bounded tag equality and order comparisons on column/source occur. -/
theorem connected_ext {a b : Nat} {e₁ e₂ : Arc a b}
    (hp : e₁.parent = e₂.parent) (hc : e₁.child = e₂.child) :
    Connected e₁ ↔ Connected e₂ := by
  cases e₁
  cases e₂
  simp_all

end RV.Extensions.UniformTC0.Layout.AdditionSpec
