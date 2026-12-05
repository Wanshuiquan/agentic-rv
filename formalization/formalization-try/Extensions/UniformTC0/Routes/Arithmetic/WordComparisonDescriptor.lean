module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitDescriptor
public import Extensions.UniformTC0.Routes.Arithmetic.SignedRationalSource

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.WordComparisonDescriptor

open RV.Extensions ThresholdCircuit ArithmeticSourceDescriptor

/-- Fixed constructor set; the bit width and bit positions are data. -/
inductive Node (w : Nat) where
  | equal | less
  | lessAt (i : Fin w) | differing (i : Fin w) | higher (i : Fin w)
  | equalAt (i : Fin w) | positivePair (i : Fin w) | negativePair (i : Fin w)
  | negated (side : Bool) (i : Fin w)
  | input (side : Bool) (i : Fin w)
  | truth
  deriving DecidableEq

def arity : Node w → Nat
  | .equal | .less | .higher _ => w
  | .lessAt _ | .differing _ | .equalAt _ | .positivePair _ | .negativePair _ => 2
  | .negated _ _ => 1
  | .input _ _ | .truth => 0

def cutoff : Node w → Nat
  | .equal | .higher _ => w
  | .less | .equalAt _ => 1
  | .lessAt _ | .differing _ | .positivePair _ | .negativePair _ => 2
  | .negated _ _ | .input _ _ | .truth => 0

def tag : Node w → Tag
  | .input _ _ => .input
  | .truth => .constant
  | .negated _ _ => .negation
  | _ => .threshold

def children : (d : Node w) → Fin (arity d) → Node w
  | .equal => fun i => .equalAt i
  | .less => fun i => .lessAt i
  | .lessAt i => ![.differing i, .higher i]
  | .differing i => ![.negated false i, .input true i]
  | .higher i => fun j => if i.val < j.val then .equalAt j else .truth
  | .equalAt i => ![.positivePair i, .negativePair i]
  | .positivePair i => ![.input false i, .input true i]
  | .negativePair i => ![.negated false i, .negated true i]
  | .negated side i => fun _ => .input side i
  | .input _ _ | .truth => Fin.elim0

def inputIndex (side : Bool) (i : Fin w) : Fin (w+w) :=
  if side then i.natAdd w else i.castAdd w

def realize : Node w → ThresholdCircuit (w+w)
  | .equal => andMany fun i : Fin w => bitEq (i.castAdd w) (i.natAdd w)
  | .less => Structured.Arithmetic.unsignedLT (fun i : Fin w => i.castAdd w)
      (fun i : Fin w => i.natAdd w)
  | .lessAt i => and2
      (and2 (.neg (.input (i.castAdd w))) (.input (i.natAdd w)))
      (andMany fun j : Fin w => if i.val < j.val then bitEq (j.castAdd w) (j.natAdd w)
        else .const true)
  | .differing i => and2 (.neg (.input (i.castAdd w))) (.input (i.natAdd w))
  | .higher i => andMany fun j : Fin w =>
      if i.val < j.val then bitEq (j.castAdd w) (j.natAdd w) else .const true
  | .equalAt i => bitEq (i.castAdd w) (i.natAdd w)
  | .positivePair i => and2 (.input (i.castAdd w)) (.input (i.natAdd w))
  | .negativePair i => and2 (.neg (.input (i.castAdd w))) (.neg (.input (i.natAdd w)))
  | .negated side i => .neg (.input (inputIndex side i))
  | .input side i => .input (inputIndex side i)
  | .truth => .const true

def transition (d : Node w) : ThresholdCircuit (w+w) :=
  match d with
  | .input side i => .input (inputIndex side i)
  | .truth => .const true
  | .negated side i => .neg (realize (.input side i))
  | d => .threshold (arity d) (cutoff d) (fun i => realize (children d i))

/-- One finite-control transition reconstructs the exact original source tree. -/
theorem transition_correct (d : Node w) : realize d = transition d := by
  cases d <;> simp [realize, transition, children, arity, cutoff, inputIndex,
    Structured.Arithmetic.unsignedLT, bitEq, andMany, orMany, and2, or2]
  all_goals try { funext q; fin_cases q <;> rfl }
  all_goals { funext q; split <;> rfl }

@[simp] theorem arity_realize (d : Node w) :
    ArithmeticSourceDescriptor.arity (realize d) = arity d := by
  cases d <;> rfl

@[simp] theorem tag_realize (d : Node w) :
    ArithmeticSourceDescriptor.tag (realize d) = tag d := by
  cases d <;> rfl

@[simp] theorem cutoff_realize (d : Node w) :
    ArithmeticSourceDescriptor.cutoff (realize d) = cutoff d := by
  cases d <;> rfl

/-- Actual child selection including rejection of invalid slots. -/
def child? (d : Node w) (slot : Nat) : Option (Node w) :=
  if h : slot < arity d then some (children d ⟨slot,h⟩) else none

theorem child_realize (d : Node w) (slot : Fin (arity d)) :
    ArithmeticSourceDescriptor.child (realize d)
      ⟨slot.val, by rw [arity_realize]; exact slot.isLt⟩ = realize (children d slot) := by
  cases d with
  | equal => rfl
  | less => rfl
  | lessAt i => fin_cases slot <;> rfl
  | differing i => fin_cases slot <;> rfl
  | higher i =>
    change (if i.val < slot.val then bitEq _ _ else .const true) =
      realize (if i.val < slot.val then .equalAt slot else .truth)
    split <;> rfl
  | equalAt i => fin_cases slot <;> rfl
  | positivePair i => fin_cases slot <;> rfl
  | negativePair i => fin_cases slot <;> rfl
  | negated side i => rfl
  | input side i => exact Fin.elim0 slot
  | truth => exact Fin.elim0 slot

theorem child?_realize (d : Node w) (slot : Nat) :
    (child? d slot).map realize = ArithmeticSourceDescriptor.subtree (realize d) [slot] := by
  unfold child? ArithmeticSourceDescriptor.subtree
  simp only [arity_realize]
  split
  next h =>
    simp only [Option.map_some, ArithmeticSourceDescriptor.subtree_nil]
    exact congrArg some (child_realize d ⟨slot,h⟩).symm
  next h => rfl

/-- Substitution exposes the two operand words at the skeleton's input leaves. -/
def realizeWith (left right : Fin w → ThresholdCircuit n) (d : Node w) :
    ThresholdCircuit n := subst (Fin.append left right) (realize d)

@[simp] theorem realizeWith_input (left right : Fin w → ThresholdCircuit n)
    (side : Bool) (i : Fin w) :
    realizeWith left right (.input side i) = if side then right i else left i := by
  cases side
  · simp [realizeWith, realize, inputIndex, subst]
  · exact Fin.append_right left right i

@[simp] theorem realizeWith_less (left right : Fin w → ThresholdCircuit n) :
    realizeWith left right .less = SignedRationalSource.circuitLT left right := rfl

@[simp] theorem realizeWith_equal (left right : Fin w → ThresholdCircuit n) :
    realizeWith left right .equal =
      andMany (fun i => SignedRationalSource.circuitEq (left i) (right i)) := by
  simp [realizeWith, realize, subst, bitEq, SignedRationalSource.circuitEq,
    andMany, and2, orMany, or2]
  funext i
  congr 1
  funext j
  fin_cases j <;> simp [subst] <;> funext q <;> fin_cases q <;>
    simp [subst]
  all_goals
    have hi : i.addNat w = Fin.natAdd w i := by ext; simp [Nat.add_comm]
    rw [hi]
    exact Fin.append_right left right i

@[simp] theorem eval_equal (left right : Fin w → ThresholdCircuit n) (x : Fin n → Bool) :
    (realizeWith left right .equal).eval x = true ↔ ∀ i, (left i).eval x = (right i).eval x := by
  simp

@[simp] theorem eval_less (left right : Fin w → ThresholdCircuit n) (x : Fin n → Bool) :
    (realizeWith left right .less).eval x = true ↔
      Structured.Arithmetic.binaryValue (fun i => (left i).eval x) <
        Structured.Arithmetic.binaryValue (fun i => (right i).eval x) := by
  simp

end RV.Extensions.UniformTC0.Routes.Arithmetic.WordComparisonDescriptor
