module

public import Extensions.UniformTC0.Routes.Machines.RecordProjectionComplete
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryEncoding

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.RecordProjection
open Embedding
open Arithmetic.MultiplicationQuery

/-- The fourteen numeric components of a multiplication source address. -/
def sourceFields {k : Nat} (address : SourceAddress k) : Fin 14 → Nat :=
  Fin.cases address.output.val (fun i : Fin 13 =>
    Fin.cases address.path.length.val (fun slot : Fin 12 => address.path.slot slot) i)

@[simp] theorem sourceFields_zero {k : Nat} (address : SourceAddress k) :
    sourceFields address 0 = address.output.val := rfl

@[simp] theorem sourceFields_one {k : Nat} (address : SourceAddress k) :
    sourceFields address 1 = address.path.length.val := rfl

@[simp] theorem sourceFields_slot {k : Nat} (address : SourceAddress k) (i : Fin 12) :
    sourceFields address ⟨i.val+2, by omega⟩ = address.path.slot i := by
  rfl

@[simp] theorem sourceAddress_encoding_eq_record {k : Nat} (address : SourceAddress k) :
    address.encoding = encodeRecord (sourceFields address) := by
  simp [SourceAddress.encoding, encodeRecord, sourceFields, List.ofFn_succ,
    Model.LocalQuery.encodeField, List.append_assoc]

/-- Every one of the fourteen source-address coordinates is available through
an actual clean linear transducer. -/
noncomputable def sourceWitness {k : Nat} (j : Fin 14) :
    WordLinearWitness SourceAddress.encoding Computability.encodeNat
      (fun address : SourceAddress k => sourceFields address j) := by
  let W := witness14 j
  refine
    { program := W.program
      coefficient := W.coefficient
      coefficient_pos := W.coefficient_pos
      outputCoefficient := W.outputCoefficient
      output_length := ?_
      run := ?_ }
  · intro address
    simpa using W.output_length (sourceFields address)
  · intro address
    simpa using W.run (sourceFields address)

end RV.Extensions.UniformTC0.Routes.Machines.RecordProjection
