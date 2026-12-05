module

public import Extensions.Structured.Arithmetic.PolynomialFamily
public import Extensions.Structured.Arithmetic.Comparison
public import Extensions.Structured.Arithmetic.Addition

@[expose] public section

namespace RV.Extensions.Structured.Arithmetic

open RV.Extensions RV.Extensions.ThresholdCircuit

/-- A natural-valued predicate computed by polynomial-size constant-depth formulas. -/
structure NatPredicateCircuitFamily (arity : Nat) where
  semantics : (Fin arity → Nat) → Prop
  circuit : ∀ N, ThresholdCircuit (arity*N)
  depthBound : Nat
  depth_le : ∀ N, (circuit N).depth ≤ depthBound
  sizeBound : Nat → Nat
  size_poly : PolyBound sizeBound
  size_le : ∀ N, (circuit N).size ≤ sizeBound N
  correct : ∀ N (x : Fin (arity*N) → Bool),
    (circuit N).eval x = true ↔ semantics (inputNat x)

namespace NatCircuitFamily

noncomputable section

/-- Zero extension changes the width, while preserving the represented value. -/
def paddedBit (F : NatCircuitFamily arity) (N w : Nat) (i : Fin w) :
    ThresholdCircuit (arity*N) :=
  if h : i.val < F.width N then F.bit N ⟨i.val,h⟩ else .const false

theorem paddedBit_value (F : NatCircuitFamily arity) (N w : Nat)
    (hw : F.width N ≤ w) (x : Fin (arity*N) → Bool) :
    binaryValue (fun i : Fin w => (F.paddedBit N w i).eval x) = F.semantics (inputNat x) := by
  have hbits : (fun i : Fin w => (F.paddedBit N w i).eval x) =
      binaryPad w (fun i => (F.bit N i).eval x) := by
    funext i
    dsimp only [paddedBit,binaryPad]
    split <;> rfl
  rw [hbits,binaryValue_pad hw,F.correct N x]

theorem depth_paddedBit_le (F : NatCircuitFamily arity) (N w : Nat) (i : Fin w) :
    (F.paddedBit N w i).depth ≤ F.depthBound := by
  dsimp only [paddedBit]
  split
  · exact F.depth_le N _
  · simp [ThresholdCircuit.depth]

theorem size_paddedBit_le (F : NatCircuitFamily arity) (N w : Nat) (i : Fin w) :
    (F.paddedBit N w i).size ≤ 1+F.sizeBound N := by
  dsimp only [paddedBit]
  split
  · exact (F.size_le N _).trans (by omega)
  · simp [ThresholdCircuit.size]

/-- The comparator sees two equally padded vectors, with static positions. -/
def comparisonFeed (F G : NatCircuitFamily arity) (N : Nat) :
    Fin ((F.width N+G.width N)+(F.width N+G.width N)) → ThresholdCircuit (arity*N) :=
  pairFeed (F.paddedBit N (F.width N+G.width N)) (G.paddedBit N (F.width N+G.width N))

theorem depth_comparisonFeed_le (F G : NatCircuitFamily arity) (N : Nat) (i) :
    (comparisonFeed F G N i).depth ≤ max F.depthBound G.depthBound := by
  refine Fin.addCases ?_ ?_ i
  · intro k
    simpa only [comparisonFeed,pairFeed,Fin.addCases_left] using
      (depth_paddedBit_le F N _ k).trans (Nat.le_max_left F.depthBound G.depthBound)
  · intro k
    simpa only [comparisonFeed,pairFeed,Fin.addCases_right] using
      (depth_paddedBit_le G N _ k).trans (Nat.le_max_right F.depthBound G.depthBound)

theorem size_comparisonFeed_le (F G : NatCircuitFamily arity) (N : Nat) (i) :
    (comparisonFeed F G N i).size ≤ 1+F.sizeBound N+G.sizeBound N := by
  refine Fin.addCases ?_ ?_ i
  · intro k
    simpa only [comparisonFeed,pairFeed,Fin.addCases_left] using
      (size_paddedBit_le F N _ k).trans
        (show 1+F.sizeBound N ≤ 1+F.sizeBound N+G.sizeBound N by omega)
  · intro k
    simpa only [comparisonFeed,pairFeed,Fin.addCases_right] using
      (size_paddedBit_le G N _ k).trans
        (show 1+G.sizeBound N ≤ 1+F.sizeBound N+G.sizeBound N by omega)

theorem comparisonFeed_left_value (F G : NatCircuitFamily arity) (N : Nat)
    (x : Fin (arity*N) → Bool) :
    binaryValue (fun i : Fin (F.width N+G.width N) =>
      (comparisonFeed F G N (i.castAdd (F.width N+G.width N))).eval x) =
        F.semantics (inputNat x) := by
  simp only [comparisonFeed,pairFeed,Fin.addCases_left]
  exact paddedBit_value F N _ (by omega) x

theorem comparisonFeed_right_value (F G : NatCircuitFamily arity) (N : Nat)
    (x : Fin (arity*N) → Bool) :
    binaryValue (fun i : Fin (F.width N+G.width N) =>
      (comparisonFeed F G N (i.natAdd (F.width N+G.width N))).eval x) =
        G.semantics (inputNat x) := by
  simp only [comparisonFeed,pairFeed,Fin.addCases_right]
  exact paddedBit_value G N _ (by omega) x

/-- Exact unsigned order for arbitrary polynomial-width natural families. -/
def lt (F G : NatCircuitFamily arity) : NatPredicateCircuitFamily arity where
  semantics env := F.semantics env < G.semantics env
  circuit N := subst (comparisonFeed F G N)
    (unsignedLT (fun i : Fin (F.width N+G.width N) => i.castAdd (F.width N+G.width N))
      (fun i => i.natAdd (F.width N+G.width N)))
  depthBound := 6+max F.depthBound G.depthBound
  depth_le := by
    intro N
    refine (depth_subst_le _ _ _ (depth_comparisonFeed_le F G N)).trans ?_
    exact Nat.add_le_add_right (depth_unsignedLT_le _ _) _
  sizeBound N := (1+(F.width N+G.width N)*(6+9*(F.width N+G.width N))) *
    (1+F.sizeBound N+G.sizeBound N)
  size_poly := by
    have hw := PolyBound.add F.width_poly G.width_poly
    exact PolyBound.mul
      (PolyBound.one_add (PolyBound.mul hw
        (PolyBound.add (PolyBound.const 6) (PolyBound.scale 9 hw))))
      (PolyBound.add (PolyBound.one_add F.size_poly) G.size_poly)
  size_le := by
    intro N
    refine (size_subst_le _ _ (1+F.sizeBound N+G.sizeBound N) (by omega)
      (size_comparisonFeed_le F G N)).trans ?_
    exact Nat.mul_le_mul_right _ (size_unsignedLT_le _ _)
  correct := by
    intro N x
    rw [eval_subst,eval_unsignedLT,comparisonFeed_left_value,comparisonFeed_right_value]

/-- Exact equality after zero-extending the shorter output vector. -/
def eq (F G : NatCircuitFamily arity) : NatPredicateCircuitFamily arity where
  semantics env := F.semantics env = G.semantics env
  circuit N := subst (comparisonFeed F G N)
    (equalBits (fun i : Fin (F.width N+G.width N) => i.castAdd (F.width N+G.width N))
      (fun i => i.natAdd (F.width N+G.width N)))
  depthBound := 4+max F.depthBound G.depthBound
  depth_le := by
    intro N
    refine (depth_subst_le _ _ _ (depth_comparisonFeed_le F G N)).trans ?_
    exact Nat.add_le_add_right (depth_equalBits_le _ _) _
  sizeBound N := (1+9*(F.width N+G.width N)) * (1+F.sizeBound N+G.sizeBound N)
  size_poly := by
    exact PolyBound.mul
      (PolyBound.one_add (PolyBound.scale 9 (PolyBound.add F.width_poly G.width_poly)))
      (PolyBound.add (PolyBound.one_add F.size_poly) G.size_poly)
  size_le := by
    intro N
    have hs := size_subst_le (comparisonFeed F G N)
      (equalBits (fun i : Fin (F.width N+G.width N) => i.castAdd (F.width N+G.width N))
        (fun i => i.natAdd (F.width N+G.width N)))
      (1+F.sizeBound N+G.sizeBound N) (by omega) (size_comparisonFeed_le F G N)
    simpa only [size_equalBits] using hs
  correct := by
    intro N x
    rw [eval_subst,eval_equalBits_binaryValue,comparisonFeed_left_value,comparisonFeed_right_value]

end
end NatCircuitFamily

namespace NatPredicateCircuitFamily

/-- Predicate negation adds one gate and preserves all family bounds. -/
def not (P : NatPredicateCircuitFamily arity) : NatPredicateCircuitFamily arity where
  semantics env := ¬P.semantics env
  circuit N := .neg (P.circuit N)
  depthBound := 1+P.depthBound
  depth_le N := Nat.add_le_add_left (P.depth_le N) 1
  sizeBound N := 1+P.sizeBound N
  size_poly := PolyBound.one_add P.size_poly
  size_le N := Nat.add_le_add_left (P.size_le N) 1
  correct := by
    intro N x
    have hc := P.correct N x
    cases hv : (P.circuit N).eval x <;> simp_all [ThresholdCircuit.eval]

end NatPredicateCircuitFamily

namespace NatCircuitFamily

/-- Non-strict order is the negation of reverse strict order. -/
noncomputable def le (F G : NatCircuitFamily arity) : NatPredicateCircuitFamily arity :=
  { (G.lt F).not with
    semantics := fun env => F.semantics env ≤ G.semantics env
    correct := by
      intro N x
      exact ((G.lt F).not.correct N x).trans (by
        change (¬ G.semantics (inputNat x) < F.semantics (inputNat x)) ↔ _
        exact Nat.not_lt) }

end NatCircuitFamily
end RV.Extensions.Structured.Arithmetic
