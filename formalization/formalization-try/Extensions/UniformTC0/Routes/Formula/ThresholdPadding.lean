module

public import Extensions.Route3.Circuits

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.ThresholdPadding
open RV.Extensions ThresholdCircuit
variable {w old new : Nat}

/-- A partial inverse assigns every padded child either a unique old child or
false. The injection hypotheses are purely finite indexing identities. -/
def children (decode : Fin new → Option (Fin old))
    (child : Fin old → ThresholdCircuit w) (j : Fin new) : ThresholdCircuit w :=
  match decode j with
  | some i => child i
  | none => .const false

theorem sum_decode {M : Type} [AddCommMonoid M]
    (encode : Fin old → Fin new) (decode : Fin new → Option (Fin old))
    (left : ∀ i, decode (encode i) = some i)
    (right : ∀ j i, decode j = some i → encode i = j)
    (f : Fin old → M) :
    (∑ j, match decode j with | some i => f i | none => 0) = ∑ i, f i := by
  symm
  apply Finset.sum_bij_ne_zero (fun i _ _ => encode i)
  · intros; exact Finset.mem_univ _
  · intro i _ _ j _ _ hij
    have he := congrArg decode hij
    rw [left, left] at he
    exact Option.some.inj he
  · intro j _ hj
    cases hd : decode j with
    | none => simp [hd] at hj
    | some i =>
      refine ⟨i, Finset.mem_univ _, ?_, right j i hd⟩
      simpa [hd] using hj
  · intro i _ _
    simp [left]

theorem eval_threshold (encode : Fin old → Fin new)
    (decode : Fin new → Option (Fin old))
    (left : ∀ i, decode (encode i) = some i)
    (right : ∀ j i, decode j = some i → encode i = j)
    (child : Fin old → ThresholdCircuit w) (cutoff : Nat) (input : Fin w → Bool) :
    (ThresholdCircuit.threshold new cutoff (children decode child)).eval input =
      (ThresholdCircuit.threshold old cutoff child).eval input := by
  simp only [ThresholdCircuit.eval]
  congr 2
  have hs := sum_decode encode decode left right
    (fun i => if (child i).eval input then (1 : Nat) else 0)
  convert hs using 1
  apply Finset.sum_congr rfl
  intro j _
  cases hd : decode j <;> simp [children, hd, ThresholdCircuit.eval]

theorem depth_children_le (decode : Fin new → Option (Fin old))
    (child : Fin old → ThresholdCircuit w) (depth : Nat)
    (h : ∀ i, (child i).depth ≤ depth) (j : Fin new) :
    (children decode child j).depth ≤ depth := by
  cases hd : decode j with
  | none => simp [children, hd, ThresholdCircuit.depth]
  | some i => simpa [children, hd] using h i

theorem depth_threshold_le (decode : Fin new → Option (Fin old))
    (child : Fin old → ThresholdCircuit w) (cutoff depth : Nat)
    (h : ∀ i, (child i).depth ≤ depth) :
    (ThresholdCircuit.threshold new cutoff (children decode child)).depth ≤ depth+1 := by
  change 1 + Finset.univ.sup (fun j => (children decode child j).depth) ≤ _
  have hs := Finset.sup_le (s := Finset.univ)
    (fun j _ => depth_children_le decode child depth h j)
  omega

theorem size_children_le (decode : Fin new → Option (Fin old))
    (child : Fin old → ThresholdCircuit w) (bound : Nat) (hpos : 0 < bound)
    (h : ∀ i, (child i).size ≤ bound) (j : Fin new) :
    (children decode child j).size ≤ bound := by
  cases hd : decode j with
  | none => simp [children, hd, ThresholdCircuit.size]; omega
  | some i => simpa [children, hd] using h i

theorem size_threshold_le (decode : Fin new → Option (Fin old))
    (child : Fin old → ThresholdCircuit w) (cutoff bound : Nat) (hpos : 0 < bound)
    (h : ∀ i, (child i).size ≤ bound) :
    (ThresholdCircuit.threshold new cutoff (children decode child)).size ≤ 1+new*bound := by
  change 1 + ∑ j, (children decode child j).size ≤ _
  have hs : (∑ j, (children decode child j).size) ≤ ∑ _j : Fin new, bound :=
    Finset.sum_le_sum (fun j _ => size_children_le decode child bound hpos h j)
  simpa using Nat.add_le_add_left hs 1

end RV.Extensions.UniformTC0.Routes.Formula.ThresholdPadding
