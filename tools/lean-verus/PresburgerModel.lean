import CrvBlock5.RqcLIA
import NumericModel
import TraceMembershipModel

namespace LeanVerus.Presburger

/-- The nonrecursive payloads of the Rust formula and polynomial binder views
retain only variable identities. The `Option` index is erased by the Rust
storage encoding, in which entering a binder shifts the enclosing indices. -/
inductive PolyView (V : Type) where
  | constant
  | var (v : V)
  | addOrSub (a b : PolyView V)
  | mul (a b : PolyView V)

inductive BinderView : Type → Type 1 where
  | rel {V : Type} : BinderView V
  | tp {V : Type} : V → BinderView V
  | cmp {V : Type} : PolyView V → PolyView V → BinderView V
  | congr {V : Type} : PolyView V → BinderView V
  | unary {V : Type} : BinderView V → BinderView V
  | binary {V : Type} : BinderView V → BinderView V → BinderView V
  | exAdom {V : Type} : BinderView (Option V) → BinderView V
  | exZ {V : Type} : BinderView (Option V) → BinderView V

def polyView : CRV.IntPoly V → PolyView V
  | .const _ => .constant
  | .var v => .var v
  | .add a b | .sub a b => .addOrSub (polyView a) (polyView b)
  | .mul a b => .mul (polyView a) (polyView b)

def atomView : CRV.IntArithAtom V → BinderView V
  | .cmp _ a b => .cmp (polyView a) (polyView b)
  | .congr p _ _ _ => .congr (polyView p)

def binderView {σ : RV.Vocabulary} : {V : Type} → CRV.IntFormula σ V → BinderView V
  | _, .atom a => atomView a
  | _, .rel _ _ => .rel
  | _, .tp v => .tp v
  | _, .neg p | _, .prev _ p | _, .once _ p | _, .next _ p | _, .eventually _ p =>
      .unary (binderView p)
  | _, .conj p q | _, .disj p q | _, .since _ p q | _, .until _ p q =>
      .binary (binderView p) (binderView q)
  | _, .exAdom p => .exAdom (binderView p)
  | _, .exZ p => .exZ (binderView p)

inductive ProjectView where
  | leaf
  | unary (p : ProjectView)
  | binary (p q : ProjectView)
  | project

def projectView {σ : RV.Vocabulary} : {V : Type} → CRV.LiaQueryPlan σ V → ProjectView
  | _, .atom _ | _, .rel _ _ | _, .tp _ => .leaf
  | _, .neg p | _, .adom p | _, .prev _ p | _, .once _ p | _, .next _ p | _, .eventually _ p =>
      .unary (projectView p)
  | _, .conj p q | _, .disj p q | _, .since _ p q | _, .until _ p q =>
      .binary (projectView p) (projectView q)
  | _, .project _ => .project

def affineQueryView {σ : RV.Vocabulary} {V : Type} :
    CRV.LiaExecutableQuery σ V → Option ProjectView
  | .affine p => some (projectView p)
  | .parametric _ | .neg _ | .conj _ _ | .disj _ _ | .adom _
  | .prev _ _ | .next _ _ | .once _ _ | .eventually _ _ | .since _ _ _ | .until _ _ _ => none

def projectFree : ProjectView → Bool
  | .leaf => true
  | .unary p => projectFree p
  | .binary p q => projectFree p && projectFree q
  | .project => false

theorem projectFree_projection {σ : RV.Vocabulary} {V : Type} (p : CRV.LiaQueryPlan σ V) :
    projectFree (projectView p) = p.NoProject := by
  induction p <;> simp [projectView, projectFree, CRV.LiaQueryPlan.NoProject, *]

/-- Lean's congruence constructor includes a proof of positive modulus. The
Rust AST retains the modulus and checks this condition at compile ingress. -/
def atomModuliValid : CRV.IntArithAtom V → Bool
  | .cmp .. => true
  | .congr _ m _ _ => decide (0 < m)

def moduliValid {σ : RV.Vocabulary} : {V : Type} → CRV.IntFormula σ V → Bool
  | _, .atom a => atomModuliValid a
  | _, .rel _ _ | _, .tp _ => true
  | _, .neg p | _, .exAdom p | _, .exZ p | _, .prev _ p | _, .once _ p
  | _, .next _ p | _, .eventually _ p => moduliValid p
  | _, .conj p q | _, .disj p q | _, .since _ p q | _, .until _ p q =>
      moduliValid p && moduliValid q

theorem moduli_ok {σ : RV.Vocabulary} {V : Type} (f : CRV.IntFormula σ V) :
    moduliValid f = true := by
  induction f <;> simp [moduliValid, *]
  case atom a => cases a <;> simp [atomModuliValid, *]

def binderIndex (ix : V → Nat) (v : Option V) : Nat := v.elim 0 (fun x => ix x + 1)

theorem bindsWhere_lift (ix : V → Nat) (depth : Nat) (v : Option V) :
    v.elim false (fun x => decide (ix x = depth)) =
      decide (binderIndex ix v = depth + 1) := by
  cases v <;> simp [binderIndex]

/-- Physical snapshot rows keyed by the Rust relation name. A separate
encoding maps these names to a Lean vocabulary's relation identifiers. -/
structure SnapshotStorage where
  relations : List (String × List (List Int))

/-- A runtime snapshot uses a list of relation tables, each of which is a list
of tuples. Membership is independent of relation names and tuple order. -/
def snapshotContains (relations : List (List (List Int))) (value : Int) : Prop :=
  ∃ (r : Fin relations.length) (row : Fin (relations.get r).length)
    (col : Fin ((relations.get r).get row).length), ((relations.get r).get row).get col = value

theorem snapshotContains_flatten (relations : List (List (List Int))) (value : Int) :
    snapshotContains relations value ↔ value ∈ relations.flatten.flatten := by
  simp only [snapshotContains, List.mem_flatten]
  simp only [List.mem_iff_get]
  constructor
  · rintro ⟨r, row, col, h⟩
    exact ⟨_, ⟨_, ⟨r, rfl⟩, ⟨row,rfl⟩⟩, ⟨col,h⟩⟩
  · rintro ⟨_, ⟨_, ⟨r,rfl⟩, ⟨row,rfl⟩⟩, ⟨col,h⟩⟩
    exact ⟨r,row,col,h⟩

open LeanVerus.Numeric

def pairHorizonAdd (a b : Option Pair) : Option Pair := do
  let x ← a
  let y ← b
  return rat_add x y

def pairHorizonMax (a b : Option Pair) : Option Pair := do
  let x ← a
  let y ← b
  return if rat_le x y then y else x

theorem pairHorizonAdd_value (a b : Option Pair)
    (ha : ∀ x ∈ a, rat_wf x) (hb : ∀ y ∈ b, rat_wf y) :
    (pairHorizonAdd a b).map value = CRV.Horizon.add (a.map value) (b.map value) := by
  cases a <;> cases b <;> simp [pairHorizonAdd, CRV.Horizon.add, value_add, ha, hb] at *

theorem pairHorizonMax_value (a b : Option Pair)
    (ha : ∀ x ∈ a, rat_wf x) (hb : ∀ y ∈ b, rat_wf y) :
    (pairHorizonMax a b).map value = CRV.Horizon.max (a.map value) (b.map value) := by
  cases a <;> cases b <;> simp [pairHorizonMax, CRV.Horizon.max] at *
  rename_i a b
  by_cases h : rat_le a b
  · rw [ite_eq_left h, max_eq_right ((rat_le_iff ha hb).mp h)]
  · rw [ite_eq_right h, max_eq_left (le_of_not_ge (fun he => h ((rat_le_iff ha hb).mpr he)))]

def checkedHorizon {σ : RV.Vocabulary} {V : Type} (f : CRV.IntFormula σ V) : CRV.Horizon × CRV.Horizon :=
  if f.wellFormedQ then f.horizon else (none, none)

end LeanVerus.Presburger
