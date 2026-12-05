module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitDyadic

@[expose] public section

/-!
# Exact structural descriptors for explicit multiplication sources

This file exposes the complete threshold-formula source tree independently of
its later fixed-radix layout.  Addresses are root-to-node paths.  In
particular, `child` is a total dependent map whose domain is exactly the
reported arity, so an arithmetic query can descend without an arbitrary
finite-type equivalence.
-/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic
namespace ArithmeticSourceDescriptor

open RV.Extensions

inductive Tag where
  | input
  | constant
  | negation
  | threshold
  deriving DecidableEq, Repr

variable {n : Nat}

abbrev Circuit (n : Nat) := ThresholdCircuit n

@[simp] def tag : Circuit n → Tag
  | .input _ => .input
  | .const _ => .constant
  | .neg _ => .negation
  | .threshold _ _ _ => .threshold

/-- The exact number of children of a source node. -/
@[simp] def arity : Circuit n → Nat
  | .input _ => 0
  | .const _ => 0
  | .neg _ => 1
  | .threshold a _ _ => a

/-- The threshold cutoff.  It is zero on non-threshold nodes. -/
@[simp] def cutoff : Circuit n → Nat
  | .threshold _ t _ => t
  | _ => 0

@[simp] def inputIndex : Circuit n → Option (Fin n)
  | .input i => some i
  | _ => none

@[simp] def constantValue : Circuit n → Option Bool
  | .const b => some b
  | _ => none

/-- Exact child-source map, with its domain forced by `arity`. -/
@[simp] def child (C : Circuit n) : Fin (arity C) → Circuit n :=
  match C with
  | .input _ => Fin.elim0
  | .const _ => Fin.elim0
  | .neg D => fun _ => D
  | .threshold _ _ children => children

structure Descriptor (n : Nat) where
  tag : Tag
  arity : Nat
  cutoff : Nat
  inputIndex : Option (Fin n)
  constantValue : Option Bool
  child : Fin arity → Circuit n

/-- All locally visible source data at one node. -/
def describe (C : Circuit n) : Descriptor n where
  tag := tag C
  arity := arity C
  cutoff := cutoff C
  inputIndex := inputIndex C
  constantValue := constantValue C
  child := child C

@[simp] theorem describe_tag (C : Circuit n) : (describe C).tag = tag C := rfl
@[simp] theorem describe_arity (C : Circuit n) : (describe C).arity = arity C := rfl
@[simp] theorem describe_cutoff (C : Circuit n) : (describe C).cutoff = cutoff C := rfl
@[simp] theorem describe_child (C : Circuit n) : (describe C).child = child C := rfl

/-- Follow a root-to-node path.  An invalid child number is rejected. -/
def subtree : Circuit n → List Nat → Option (Circuit n)
  | C, [] => some C
  | C, i :: rest =>
      if h : i < arity C then subtree (child C ⟨i, h⟩) rest else none

@[simp] theorem subtree_nil (C : Circuit n) : subtree C [] = some C := rfl

@[simp] theorem subtree_cons_child (C : Circuit n) (i : Fin (arity C)) (rest : List Nat) :
    subtree C (i.val :: rest) = subtree (child C i) rest := by
  simp only [subtree, i.isLt, ↓reduceDIte]

/-- Append one exact child number to a relative path. -/
def childSource (path : List Nat) {C : Circuit n} (_ : subtree C path ≠ none)
    (i : Nat) : List Nat := path ++ [i]

@[simp] theorem childSource_eq (path : List Nat) {C : Circuit n}
    (h : subtree C path ≠ none) (i : Nat) :
    childSource path h i = path ++ [i] := rfl

/-- At a node already reached by `path`, appending a valid child index reaches
exactly the circuit reported by the node's dependent child map. -/
theorem subtree_append_child {root C : Circuit n} {path : List Nat}
    (hC : subtree root path = some C) (i : Fin (arity C)) :
    subtree root (path ++ [i.val]) = some (child C i) := by
  induction path generalizing root with
  | nil =>
      simp only [subtree_nil] at hC
      cases hC
      exact subtree_cons_child C i []
  | cons a path ih =>
      simp only [subtree] at hC
      split at hC
      next h =>
        simp only [List.cons_append, subtree]
        rw [dif_pos h]
        exact ih hC
      next h => simp at hC

end ArithmeticSourceDescriptor

namespace DyadicExplicitMultiplication

open ArithmeticSourceDescriptor

/-- Exact source node reached inside one requested multiplication output bit. -/
noncomputable def sourceNode (k : Nat) (q : Fin (outputWidth k)) (path : List Nat) :
    Option (ThresholdCircuit (columnSlots k)) :=
  subtree (bit k q) path

@[simp] theorem sourceNode_root (k : Nat) (q : Fin (outputWidth k)) :
    sourceNode k q [] = some (bit k q) := rfl

/-- Every valid local child query is the corresponding extended source path. -/
theorem sourceNode_child (k : Nat) (q : Fin (outputWidth k))
    {path : List Nat} {C : ThresholdCircuit (columnSlots k)}
    (hC : sourceNode k q path = some C) (i : Fin (arity C)) :
    sourceNode k q (path ++ [i.val]) = some (child C i) :=
  subtree_append_child hC i

end DyadicExplicitMultiplication
end RV.Extensions.UniformTC0.Routes.Arithmetic
