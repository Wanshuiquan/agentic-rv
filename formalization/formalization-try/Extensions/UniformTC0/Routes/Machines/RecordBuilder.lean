module

public import Extensions.UniformTC0.Routes.Machines.RecordProjectionComplete
public import Extensions.UniformTC0.Routes.Machines.NumericAdapter

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines

@[simp] theorem encodeRecord_zero (q : Fin 0 → Nat) :
    RecordProjection.encodeRecord q = [] := by
  simp [RecordProjection.encodeRecord]

theorem encodeRecord_succ {n : Nat} (q : Fin (n+1) → Nat) :
    RecordProjection.encodeRecord q = Model.LocalQuery.encodeField (q 0) ++
      RecordProjection.encodeRecord (fun i : Fin n => q i.succ) := by
  simp [RecordProjection.encodeRecord, List.ofFn_succ]

namespace WordLinearWitness

/-- Assemble any formula-fixed finite record from independently computed
numeric fields. Every field computation and serialization is an actual run. -/
def record {X : Type} {ix : X → List Bool} (n : Nat)
    (f : Fin n → X → Nat)
    (W : ∀ i, WordLinearWitness ix Computability.encodeNat (f i)) :
    WordLinearWitness ix RecordProjection.encodeRecord (fun x i => f i x) := by
  induction n with
  | zero =>
      exact (WordConstant.witness ix []).outputCongr
        RecordProjection.encodeRecord (fun x i => f i x) (by intro x; simp)
  | succ n ih =>
      let head := (W 0).comp FieldEncoding.numeric
      let tail := ih (fun i => f i.succ) (fun i => W i.succ)
      exact (head.fork tail).outputCongr RecordProjection.encodeRecord
        (fun x i => f i x) (by intro x; rw [encodeRecord_succ]; rfl)

/-- A fixed number of actual word-machine iterations, with all copying and
output-length factors inherited from serial composition. -/
def iterate {X : Type} {ix : X → List Bool} {f : X → X}
    (W : WordLinearWitness ix ix f) (count : Nat) :
    WordLinearWitness ix ix (f^[count]) := by
  induction count with
  | zero => exact WordIdentity.witness ix
  | succ count ih =>
      exact (ih.comp W).outputCongr ix (f^[count+1]) (by
        intro x
        simp only [Function.comp_apply, Function.iterate_succ_apply'])

end WordLinearWitness
end RV.Extensions.UniformTC0.Routes.Machines
