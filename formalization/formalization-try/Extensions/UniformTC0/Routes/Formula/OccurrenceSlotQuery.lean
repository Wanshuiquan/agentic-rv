module
public import Extensions.UniformTC0.Routes.Formula.ExplicitOccurrenceSlots
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler
public import Extensions.UniformTC0.Routes.Formula.DescriptorBinary

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.OccurrenceSlotQuery
open RV.Extensions Machines Machines.NumericExpression ExplicitOccurrenceSlots
noncomputable section

/-- Removing the time prefix needs only a dyadic split and predecessor. -/
def removePrefix {f p : Nat} (a : Expr f p) (capacity : Fin p) : Expr f p :=
  .add (.low capacity a) (.shift capacity (.predecessor (.high capacity a)))

theorem sub_eq_split (a M : Nat) (h : M ≤ a) :
    a - M = a % M + (a / M - 1) * M := by
  by_cases hz : M = 0
  · simp [hz]
  have hq : 1 ≤ a/M := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa using h)
  have hm : M ≤ (a/M)*M := by nlinarith
  calc
    a-M = (a%M+(a/M)*M)-M := by rw [Nat.mod_add_div']
    _ = a%M+((a/M)*M-M) := Nat.add_sub_assoc hm _
    _ = a%M+(a/M-1)*M := by rw [Nat.sub_mul]; simp

@[simp] theorem eval_removePrefix {f p : Nat} (a : Expr f p) (capacity : Fin p)
    (v : Fin f → Nat) (e : Fin p → Nat) (h : 2^(e capacity) ≤ a.eval v e) :
    (removePrefix a capacity).eval v e = a.eval v e - 2^(e capacity) := by
  exact (sub_eq_split _ _ h).symm

/-- Query input contains only capacity and the original occurrence slot. -/
structure Query where
  level : Nat
  slot : Nat

def fields (q : Query) : Fin 2 → Nat := ![2^q.level,q.slot]
def encoding (q : Query) : List Bool := RecordProjection.encodeRecord (fields q)

def environment (σ : Vocabulary) : Environment encoding 2 2 where
  value := fun i q => fields q i
  exponent := ![Query.level,fun _ => Layout.argumentExponent σ]
  valueMachine := fun i => (RecordProjection.witness i).reindex encoding fields
    (by intro q; rfl)
  powerMachine := fun i => Fin.cases
    ((RecordProjection.witness (0 : Fin 2)).reindex encoding fields (by intro q; rfl))
    (Fin.cases (DescriptorBinary.literal _ (2^Layout.argumentExponent σ))
      (fun j => Fin.elim0 j)) i

abbrev E := Expr 2 2
def suffix : E := removePrefix (.field 1) 0
/-- Relation, time, row, argument; decoding uses only powers of two. -/
def coordinates : Fin 4 → E :=
  ![.high 0 (.high 0 (.high 1 suffix)),
    .low 0 (.high 0 (.high 1 suffix)),
    .low 0 (.high 1 suffix), .low 1 suffix]

def coordinatesWitness (σ : Vocabulary) :
    WordLinearWitness encoding RecordProjection.encodeRecord
      (fun q i => (environment σ).evaluate (coordinates i) q) :=
  (environment σ).compileRecord 4 coordinates

theorem evaluate_suffix (σ : Vocabulary) (q : Query) (h : 2^q.level ≤ q.slot) :
    (environment σ).evaluate suffix q = q.slot-2^q.level := by
  exact eval_removePrefix (.field 1) 0 _ _ h

/-- The compiled record agrees with the existing active-domain enumeration. -/
theorem coordinates_exact {σ : Vocabulary} {k : Nat}
    (s : Fin (slotCount σ (Layout.capacity k)))
    (h : Layout.capacity k ≤ s.val) :
    let p := unrankData s h
    (fun i => (environment σ).evaluate (coordinates i) ⟨k,s.val⟩) =
      ![p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.val] := by
  dsimp only
  let N := Layout.capacity k
  let A := Layout.argumentSlots σ
  let q := s.val-N
  have hs := evaluate_suffix σ (Query.mk k s.val) h
  funext i
  fin_cases i
  · change (environment σ).evaluate suffix ⟨k,s.val⟩ / A / N / N = q / (N*(N*A))
    rw [hs]
    simp [q, N, A, Layout.capacity, Nat.div_div_eq_div_mul, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc]
  · change (environment σ).evaluate suffix ⟨k,s.val⟩ / A / N % N = q % (N*(N*A)) / (N*A)
    rw [hs, Nat.mod_mul_left_div_self]
    simp [q, N, Layout.capacity, Nat.div_div_eq_div_mul, Nat.mul_comm]
  · change (environment σ).evaluate suffix ⟨k,s.val⟩ / A % N = q % (N*(N*A)) % (N*A) / A
    rw [hs, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self]
    rfl
  · change (environment σ).evaluate suffix ⟨k,s.val⟩ % A = q % (N*(N*A)) % (N*A) % A
    rw [hs, Nat.mod_mul_left_mod q N (N*A), Nat.mod_mul_left_mod q N A]
    rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.OccurrenceSlotQuery
