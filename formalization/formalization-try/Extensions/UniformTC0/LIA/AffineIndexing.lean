module

public import Extensions.UniformTC0.LIA.AffineCongruenceCircuit

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions

namespace Affine

/-- Count syntactic variable occurrences, retaining duplicates. This count is
independent of the number of available input cells. -/
@[reducible] def occurrenceCount {V : Type u} : Affine V → Nat
  | .const _ => 0
  | .var _ => 1
  | .add p q => p.occurrenceCount + q.occurrenceCount
  | .neg p => p.occurrenceCount
  | .smul _ p => p.occurrenceCount

def occurrenceRef {V : Type u} : (p : Affine V) → Fin p.occurrenceCount → V
  | .const _, i => Fin.elim0 i
  | .var v, _ => v
  | .add p q, i => Fin.addCases p.occurrenceRef q.occurrenceRef i
  | .neg p, i => p.occurrenceRef i
  | .smul _ p, i => p.occurrenceRef i

def indexed {V : Type u} : (p : Affine V) → Affine (Fin p.occurrenceCount)
  | .const z => .const z
  | .var _ => .var ⟨0, by simp [occurrenceCount]⟩
  | .add p q => .add
      (p.indexed.rename (Fin.castAdd q.occurrenceCount))
      (q.indexed.rename (Fin.natAdd p.occurrenceCount))
  | .neg p => .neg p.indexed
  | .smul c p => .smul c p.indexed

@[simp] theorem occurrenceCount_rename {V : Type u} {W : Type v}
    (p : Affine V) (f : V → W) :
    (p.rename f).occurrenceCount = p.occurrenceCount := by
  induction p <;> simp_all [rename, occurrenceCount]

@[simp] theorem eval_indexed {V : Type u} (p : Affine V) (ν : V → Int) :
    p.indexed.eval (fun i => ν (p.occurrenceRef i)) = p.eval ν := by
  induction p with
  | const z => rfl
  | var v => rfl
  | add p q ihp ihq =>
      simpa only [indexed, eval, occurrenceRef, eval_rename, Fin.addCases_left,
        Fin.addCases_right] using congrArg₂ (fun x y : Int => x + y) ihp ihq
  | neg p ih => simpa [indexed, eval, occurrenceRef] using congrArg Neg.neg ih
  | smul c p ih => simpa [indexed, eval, occurrenceRef] using congrArg (c * ·) ih

end Affine

noncomputable section

namespace Congruence

def indexed {V : Type u} (c : Congruence V) : Congruence (Fin c.term.occurrenceCount) where
  modulus := c.modulus
  positive := c.positive
  residue := c.residue
  term := c.term.indexed

@[simp] theorem eval_indexed {V : Type u} (c : Congruence V) (ν : V → Int) :
    c.indexed.eval (fun i => ν (c.term.occurrenceRef i)) ↔ c.eval ν := by
  simp [indexed, eval]

/-- Constant coefficient depends on the fixed atom's syntax alone. -/
def circuitCoefficient {V : Type u} (c : Congruence V) : Nat :=
  1 + c.modulus ^ c.term.occurrenceCount *
    (3 + c.term.occurrenceCount * (8 + 2 * (1 + c.modulus * (4 + 2 * c.modulus))))

@[simp] theorem circuitCoefficient_rename {V : Type u} {W : Type v}
    (c : Congruence V) (f : V → W) :
    (c.rename f).circuitCoefficient = c.circuitCoefficient := by
  simp [rename, circuitCoefficient]

end Congruence

/-- A compiler using only the atom's variable occurrences, even when `V` is
an input-sized set of numeric-cell references. -/
def occurrenceCongruenceCircuit {V : Type u} {w : Nat} (b : Nat)
    (c : Congruence V) (wire : V → Fin (b + 1) → Fin w) : ThresholdCircuit w :=
  affineCongruenceCircuit b c.indexed (fun i => wire (c.term.occurrenceRef i))

theorem eval_occurrenceCongruenceCircuit {V : Type u} {w b : Nat}
    (c : Congruence V) (wire : V → Fin (b + 1) → Fin w) (input : Fin w → Bool) :
    (occurrenceCongruenceCircuit b c wire).eval input = true ↔
      c.eval (fun v => signedMagnitudeValue (fun j => input (wire v j))) := by
  rw [occurrenceCongruenceCircuit, eval_affineCongruenceCircuit]
  exact c.eval_indexed (fun v => signedMagnitudeValue (fun j => input (wire v j)))

theorem depth_occurrenceCongruenceCircuit_le {V : Type u} {w : Nat}
    (b : Nat) (c : Congruence V) (wire : V → Fin (b + 1) → Fin w) :
    (occurrenceCongruenceCircuit b c wire).depth ≤ 9 :=
  depth_affineCongruenceCircuit_le b c.indexed _

theorem size_occurrenceCongruenceCircuit_poly {V : Type u} {w : Nat}
    (b : Nat) (c : Congruence V) (wire : V → Fin (b + 1) → Fin w) :
    (occurrenceCongruenceCircuit b c wire).size ≤ c.circuitCoefficient * (b + 1)^2 := by
  have hc : Fintype.card (Fin c.term.occurrenceCount → Fin c.modulus) =
      c.modulus ^ c.term.occurrenceCount := by
    rw [Fintype.card_fun]
    simp
  have h := size_affineCongruenceCircuit_poly b c.indexed
    (fun i => wire (c.term.occurrenceRef i))
  change (occurrenceCongruenceCircuit b c wire).size ≤
    (1 + Fintype.card (Fin c.term.occurrenceCount → Fin c.modulus) *
      (3 + c.term.occurrenceCount * (8 + 2 * (1 + c.modulus * (4 + 2 * c.modulus))))) *
        (b + 1)^2 at h
  rw [hc] at h
  exact h

end
end RV.Extensions.UniformTC0.LIA
