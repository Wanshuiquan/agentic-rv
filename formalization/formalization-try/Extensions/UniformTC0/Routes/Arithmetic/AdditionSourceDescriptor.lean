module

public import Extensions.UniformTC0.Layout.AdditionEvaluation
public import Extensions.UniformTC0.Model.Unroll
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitDescriptor

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionSourceDescriptor

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Layout.AdditionSpec
open RV.Extensions.UniformTC0.Routes.Arithmetic
open ArithmeticSourceDescriptor

noncomputable section

structure System (w : Nat) where
  State : Type
  realize : State → ThresholdCircuit w
  arity : State → Nat
  cutoff : State → Nat
  tag : State → ArithmeticSourceDescriptor.Tag
  child? : State → Nat → Option State
  arity_realize : ∀ u, ArithmeticSourceDescriptor.arity (realize u) = arity u
  cutoff_realize : ∀ u, ArithmeticSourceDescriptor.cutoff (realize u) = cutoff u
  tag_realize : ∀ u, ArithmeticSourceDescriptor.tag (realize u) = tag u
  child_some_lt : ∀ {u i v}, child? u i = some v → i < arity u
  child_realize : ∀ {u i v} (h : child? u i = some v),
    ArithmeticSourceDescriptor.child (realize u)
      ⟨i, by rw [arity_realize]; exact child_some_lt h⟩ = realize v

theorem child_congr {w : Nat} {C D : ThresholdCircuit w} (h : C = D)
    (i : Nat) (hi : i < ArithmeticSourceDescriptor.arity C)
    (hj : i < ArithmeticSourceDescriptor.arity D) :
    ArithmeticSourceDescriptor.child C ⟨i, hi⟩ =
      ArithmeticSourceDescriptor.child D ⟨i, hj⟩ := by
  subst D
  rfl

abbrev C (a b : Nat) := circuit a b

inductive Node (a b : Nat) (Leaf : Type) where
  | gate (fuel : Nat) (index : Fin (gateCount a b))
  | fan (fuel : Nat) (parent : Fin (gateCount a b))
  | leaf (value : Leaf)
  | constant (value : Bool)

def root (a b : Nat) (Leaf : Type) (q : Fin (columns a b)) : Node a b Leaf :=
  .gate 15 (rank (outputGate a b q))

def realize {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) : Node a b L.State → ThresholdCircuit w
  | .gate 0 index =>
      match (C a b).kind index with
      | .input i => L.realize (leafAt i)
      | .const value => .const value
      | .neg => .const true
      | .threshold c => .const (decide (c = 0))
  | .gate (fuel + 1) index =>
      match (C a b).kind index with
      | .input i => L.realize (leafAt i)
      | .const value => .const value
      | .neg => .neg (realize L leafAt (.fan fuel index))
      | .threshold c => .threshold (gateCount a b) c fun child =>
          if (C a b).edge index child then realize L leafAt (.gate fuel child)
          else .const false
  | .fan fuel parent =>
      orMany fun child : Fin (gateCount a b) =>
        if (C a b).edge parent child then
          subst (fun i => L.realize (leafAt i)) ((C a b).unroll fuel child)
        else .const false
  | .leaf value => L.realize value
  | .constant value => .const value
termination_by u => match u with
  | .gate fuel _ => 2 * fuel + 1
  | .fan fuel _ => 2 * fuel
  | .leaf _ | .constant _ => 0

@[simp] def arity {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) : Node a b L.State → Nat
  | .gate 0 index =>
      match (C a b).kind index with
      | .input i => L.arity (leafAt i)
      | _ => 0
  | .gate (_ + 1) index =>
      match (C a b).kind index with
      | .input i => L.arity (leafAt i)
      | .const _ => 0
      | .neg => 1
      | .threshold _ => gateCount a b
  | .fan _ _ => gateCount a b
  | .leaf value => L.arity value
  | .constant _ => 0

@[simp] def cutoff {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) : Node a b L.State → Nat
  | .gate 0 index =>
      match (C a b).kind index with
      | .input i => L.cutoff (leafAt i)
      | _ => 0
  | .gate (_ + 1) index =>
      match (C a b).kind index with
      | .input i => L.cutoff (leafAt i)
      | .threshold c => c
      | _ => 0
  | .fan _ _ => 1
  | .leaf value => L.cutoff value
  | .constant _ => 0

@[simp] def nodeTag {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) : Node a b L.State → ArithmeticSourceDescriptor.Tag
  | .gate 0 index =>
      match (C a b).kind index with
      | .input i => L.tag (leafAt i)
      | _ => .constant
  | .gate (_ + 1) index =>
      match (C a b).kind index with
      | .input i => L.tag (leafAt i)
      | .const _ => .constant
      | .neg => .negation
      | .threshold _ => .threshold
  | .fan _ _ => .threshold
  | .leaf value => L.tag value
  | .constant _ => .constant

def child? {w a b : Nat} (L : System w) (leafAt : Fin (a + b) → L.State) :
    Node a b L.State → Nat → Option (Node a b L.State)
  | .gate 0 index, slot =>
      match (C a b).kind index with
      | .input i => (L.child? (leafAt i) slot).map .leaf
      | _ => none
  | .gate (fuel + 1) index, slot =>
      match (C a b).kind index with
      | .input i => (L.child? (leafAt i) slot).map .leaf
      | .const _ => none
      | .neg => if slot = 0 then some (.fan fuel index) else none
      | .threshold _ =>
          if hs : slot < gateCount a b then
            let child : Fin (gateCount a b) := ⟨slot, hs⟩
            if (C a b).edge index child then some (.gate fuel child)
            else some (.constant false)
          else none
  | .fan fuel parent, slot =>
      if hs : slot < gateCount a b then
        let child : Fin (gateCount a b) := ⟨slot, hs⟩
        if (C a b).edge parent child then some (.gate fuel child)
        else some (.constant false)
      else none
  | .leaf value, slot => (L.child? value slot).map .leaf
  | .constant _, _ => none

theorem realize_gate_eq_subst_unroll {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) (fuel : Nat)
    (index : Fin (gateCount a b)) :
    realize L leafAt (.gate fuel index) =
      subst (fun i => L.realize (leafAt i)) ((C a b).unroll fuel index) := by
  induction fuel generalizing index with
  | zero =>
      cases h : (C a b).kind index <;>
        simp [realize, IndexedCircuit.unroll, ThresholdCircuit.subst, h]
  | succ fuel ih =>
      cases h : (C a b).kind index <;>
        simp [realize, IndexedCircuit.unroll, ThresholdCircuit.subst, h, ih, orMany] <;>
        funext i <;> split <;> simp_all [ThresholdCircuit.subst]

theorem realize_root_eq {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) (q : Fin (columns a b)) :
    realize L leafAt (root a b L.State q) =
      subst (fun i => L.realize (leafAt i))
        ((C a b).unroll 15 (rank (outputGate a b q))) := by
  rw [show root a b L.State q =
    (.gate 15 (rank (outputGate a b q)) : Node a b L.State) by rfl]
  exact realize_gate_eq_subst_unroll L leafAt 15 _

theorem arity_realize {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) (u : Node a b L.State) :
    ArithmeticSourceDescriptor.arity (realize L leafAt u) = arity L leafAt u := by
  cases u with
  | leaf value => simpa [realize] using L.arity_realize value
  | constant value => simp [realize, ArithmeticSourceDescriptor.arity]
  | fan fuel parent =>
      simp [realize, orMany, ArithmeticSourceDescriptor.arity]
  | gate fuel index =>
      cases fuel with
      | zero =>
          cases hk : (C a b).kind index with
          | input i => simpa [realize, hk] using L.arity_realize (leafAt i)
          | const value => simp [realize, hk, ArithmeticSourceDescriptor.arity]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.arity]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.arity]
      | succ fuel =>
          cases hk : (C a b).kind index with
          | input i => simpa [realize, hk] using L.arity_realize (leafAt i)
          | const value => simp [realize, hk, ArithmeticSourceDescriptor.arity]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.arity]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.arity]

theorem cutoff_realize {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) (u : Node a b L.State) :
    ArithmeticSourceDescriptor.cutoff (realize L leafAt u) = cutoff L leafAt u := by
  cases u with
  | leaf value => simpa [realize] using L.cutoff_realize value
  | constant value => simp [realize, ArithmeticSourceDescriptor.cutoff]
  | fan fuel parent =>
      simp [realize, orMany, ArithmeticSourceDescriptor.cutoff]
  | gate fuel index =>
      cases fuel with
      | zero =>
          cases hk : (C a b).kind index with
          | input i => simpa [realize, hk] using L.cutoff_realize (leafAt i)
          | const value => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
      | succ fuel =>
          cases hk : (C a b).kind index with
          | input i => simpa [realize, hk] using L.cutoff_realize (leafAt i)
          | const value => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]

theorem tag_realize {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) (u : Node a b L.State) :
    ArithmeticSourceDescriptor.tag (realize L leafAt u) = nodeTag L leafAt u := by
  cases u with
  | leaf value => simpa [realize] using L.tag_realize value
  | constant value => simp [realize, ArithmeticSourceDescriptor.tag]
  | fan fuel parent => simp [realize, orMany, ArithmeticSourceDescriptor.tag]
  | gate fuel index =>
      cases fuel with
      | zero =>
          cases hk : (C a b).kind index with
          | input i => simpa [realize, hk] using L.tag_realize (leafAt i)
          | const value => simp [realize, hk, ArithmeticSourceDescriptor.tag]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.tag]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.tag]
      | succ fuel =>
          cases hk : (C a b).kind index with
          | input i => simpa [realize, hk] using L.tag_realize (leafAt i)
          | const value => simp [realize, hk, ArithmeticSourceDescriptor.tag]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.tag]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.tag]

theorem child?_some_lt {w a b slot : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) {u v : Node a b L.State}
    (hchild : child? L leafAt u slot = some v) :
    slot < arity L leafAt u := by
  cases u with
  | constant value => simp [child?] at hchild
  | leaf value =>
      simp only [child?] at hchild
      rcases Option.map_eq_some_iff.mp hchild with ⟨next, hn, rfl⟩
      exact L.child_some_lt hn
  | fan fuel parent =>
      simp only [child?] at hchild
      split at hchild
      · assumption
      · contradiction
  | gate fuel index =>
      cases fuel with
      | zero =>
          cases hk : (C a b).kind index with
          | input i =>
              simp only [child?, hk] at hchild
              rcases Option.map_eq_some_iff.mp hchild with ⟨next, hn, rfl⟩
              simpa [arity, hk] using L.child_some_lt hn
          | const value => simp [child?, hk] at hchild
          | neg => simp [child?, hk] at hchild
          | threshold c => simp [child?, hk] at hchild
      | succ fuel =>
          cases hk : (C a b).kind index with
          | input i =>
              simp only [child?, hk] at hchild
              rcases Option.map_eq_some_iff.mp hchild with ⟨next, hn, rfl⟩
              simpa [arity, hk] using L.child_some_lt hn
          | const value => simp [child?, hk] at hchild
          | neg =>
              by_cases hs : slot = 0
              · simpa [arity, hk, hs]
              · simp [child?, hk, hs] at hchild
          | threshold c =>
              by_cases hs : slot < gateCount a b
              · simpa [arity, hk]
              · simp [child?, hk, hs] at hchild

theorem child?_realize {w a b slot : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) {u v : Node a b L.State}
    (hchild : child? L leafAt u slot = some v) :
    ArithmeticSourceDescriptor.child (realize L leafAt u)
      ⟨slot, by
        rw [arity_realize L leafAt u]
        exact child?_some_lt L leafAt hchild⟩ =
      realize L leafAt v := by
  cases u with
  | constant value => simp [child?] at hchild
  | leaf value =>
      simp only [child?] at hchild
      rcases Option.map_eq_some_iff.mp hchild with ⟨next, hn, rfl⟩
      let hs : slot < ArithmeticSourceDescriptor.arity (L.realize value) := by
        rw [L.arity_realize]
        exact L.child_some_lt hn
      calc
        _ = ArithmeticSourceDescriptor.child (L.realize value) ⟨slot, hs⟩ :=
          child_congr (realize.eq_4 L leafAt value) _ _ _
        _ = L.realize next := L.child_realize hn
        _ = realize L leafAt (.leaf next) := (realize.eq_4 L leafAt next).symm
  | fan fuel parent =>
      simp only [child?] at hchild
      split at hchild
      next hs =>
        split at hchild
        next hedge =>
          cases hchild
          let D := orMany fun child : Fin (gateCount a b) =>
            if (C a b).edge parent child then
              subst (fun i => L.realize (leafAt i)) ((C a b).unroll fuel child)
            else .const false
          have hD : realize L leafAt (.fan fuel parent) = D := realize.eq_3 _ _ _ _
          have hsD : slot < ArithmeticSourceDescriptor.arity D := by
            simp [D, orMany, ArithmeticSourceDescriptor.arity]
            exact hs
          calc
            _ = ArithmeticSourceDescriptor.child D ⟨slot, hsD⟩ :=
              child_congr hD _ _ _
            _ = subst (fun i => L.realize (leafAt i))
                ((C a b).unroll fuel ⟨slot, hs⟩) := by
              simp [D, orMany, ArithmeticSourceDescriptor.child, hedge]
            _ = realize L leafAt (.gate fuel ⟨slot, hs⟩) :=
              (realize_gate_eq_subst_unroll L leafAt fuel _).symm
        next hedge =>
          cases hchild
          let D := orMany fun child : Fin (gateCount a b) =>
            if (C a b).edge parent child then
              subst (fun i => L.realize (leafAt i)) ((C a b).unroll fuel child)
            else .const false
          have hD : realize L leafAt (.fan fuel parent) = D := realize.eq_3 _ _ _ _
          have hsD : slot < ArithmeticSourceDescriptor.arity D := by
            simp [D, orMany, ArithmeticSourceDescriptor.arity]
            exact hs
          calc
            _ = ArithmeticSourceDescriptor.child D ⟨slot, hsD⟩ :=
              child_congr hD _ _ _
            _ = .const false := by
              simp [D, orMany, ArithmeticSourceDescriptor.child, hedge]
            _ = realize L leafAt (.constant false) := (realize.eq_5 _ _ _).symm
      next => contradiction
  | gate fuel index =>
      cases fuel with
      | zero =>
          cases hk : (C a b).kind index with
          | input i =>
              simp only [child?, hk] at hchild
              rcases Option.map_eq_some_iff.mp hchild with ⟨next, hn, rfl⟩
              have hD : realize L leafAt (.gate 0 index) = L.realize (leafAt i) := by
                rw [realize.eq_1, hk]
              let hs : slot < ArithmeticSourceDescriptor.arity (L.realize (leafAt i)) := by
                rw [L.arity_realize]
                exact L.child_some_lt hn
              calc
                _ = ArithmeticSourceDescriptor.child (L.realize (leafAt i)) ⟨slot, hs⟩ :=
                  child_congr hD _ _ _
                _ = L.realize next := L.child_realize hn
                _ = realize L leafAt (.leaf next) := (realize.eq_4 _ _ _).symm
          | const value => simp [child?, hk] at hchild
          | neg => simp [child?, hk] at hchild
          | threshold c => simp [child?, hk] at hchild
      | succ fuel =>
          cases hk : (C a b).kind index with
          | input i =>
              simp only [child?, hk] at hchild
              rcases Option.map_eq_some_iff.mp hchild with ⟨next, hn, rfl⟩
              have hD : realize L leafAt (.gate (fuel+1) index) =
                  L.realize (leafAt i) := by rw [realize.eq_2, hk]
              let hs : slot < ArithmeticSourceDescriptor.arity (L.realize (leafAt i)) := by
                rw [L.arity_realize]
                exact L.child_some_lt hn
              calc
                _ = ArithmeticSourceDescriptor.child (L.realize (leafAt i)) ⟨slot, hs⟩ :=
                  child_congr hD _ _ _
                _ = L.realize next := L.child_realize hn
                _ = realize L leafAt (.leaf next) := (realize.eq_4 _ _ _).symm
          | const value => simp [child?, hk] at hchild
          | neg =>
              by_cases hs : slot = 0
              · subst slot
                simp [child?, hk] at hchild
                cases hchild
                have hD : realize L leafAt (.gate (fuel+1) index) =
                    .neg (realize L leafAt (.fan fuel index)) := by rw [realize.eq_2, hk]
                have hsD : 0 < ArithmeticSourceDescriptor.arity
                    (.neg (realize L leafAt (.fan fuel index))) := by simp
                calc
                  _ = ArithmeticSourceDescriptor.child
                      (.neg (realize L leafAt (.fan fuel index))) ⟨0, hsD⟩ :=
                    child_congr hD _ _ _
                  _ = realize L leafAt (.fan fuel index) := rfl
              · simp [child?, hk, hs] at hchild
          | threshold c =>
              by_cases hs : slot < gateCount a b
              · let next : Fin (gateCount a b) := ⟨slot, hs⟩
                by_cases hedge : (C a b).edge index next = true
                · simp [child?, hk, hs, next, hedge] at hchild
                  cases hchild
                  let D : ThresholdCircuit w := .threshold (gateCount a b) c fun child =>
                    if (C a b).edge index child then realize L leafAt (.gate fuel child)
                    else .const false
                  have hD : realize L leafAt (.gate (fuel+1) index) = D := by
                    rw [realize.eq_2, hk]
                  have hsD : slot < ArithmeticSourceDescriptor.arity D := by simpa [D]
                  calc
                    _ = ArithmeticSourceDescriptor.child D ⟨slot, hsD⟩ :=
                      child_congr hD _ _ _
                    _ = realize L leafAt (.gate fuel ⟨slot, hs⟩) := by
                      simp [D, ArithmeticSourceDescriptor.child, next, hedge]
                · simp [child?, hk, hs, next, hedge] at hchild
                  cases hchild
                  let D : ThresholdCircuit w := .threshold (gateCount a b) c fun child =>
                    if (C a b).edge index child then realize L leafAt (.gate fuel child)
                    else .const false
                  have hD : realize L leafAt (.gate (fuel+1) index) = D := by
                    rw [realize.eq_2, hk]
                  have hsD : slot < ArithmeticSourceDescriptor.arity D := by simpa [D]
                  calc
                    _ = ArithmeticSourceDescriptor.child D ⟨slot, hsD⟩ :=
                      child_congr hD _ _ _
                    _ = .const false := by
                      simp [D, ArithmeticSourceDescriptor.child, next, hedge]
                    _ = realize L leafAt (.constant false) := (realize.eq_5 _ _ _).symm
              · simp [child?, hk, hs] at hchild

def sourceSystem {w a b : Nat} (L : System w)
    (leafAt : Fin (a + b) → L.State) : System w where
  State := Node a b L.State
  realize := realize L leafAt
  arity := arity L leafAt
  cutoff := cutoff L leafAt
  tag := nodeTag L leafAt
  child? := child? L leafAt
  arity_realize := arity_realize L leafAt
  cutoff_realize := cutoff_realize L leafAt
  tag_realize := tag_realize L leafAt
  child_some_lt := child?_some_lt L leafAt
  child_realize := child?_realize L leafAt

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionSourceDescriptor
