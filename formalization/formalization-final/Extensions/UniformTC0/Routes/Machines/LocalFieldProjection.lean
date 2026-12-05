module

public import Extensions.UniformTC0.Routes.Machines.RecordProjectionComplete
public import Extensions.UniformTC0.Routes.Machines.LocalCasesWitness
public import Extensions.UniformTC0.Routes.Machines.WordConditional

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.LocalFieldProjection

def pairFields (q : LocalCases.Pair) : Fin 2 → Nat := ![q.1, q.2]
def tripleFields (q : LocalCases.Triple) : Fin 3 → Nat := ![q.1, q.2.1, q.2.2]

@[simp] theorem pairRecord_eq (q : LocalCases.Pair) :
    RecordProjection.encodeRecord (pairFields q) = LocalCases.pairEncoding q := by
  simp [RecordProjection.encodeRecord, pairFields, LocalCases.pairEncoding, List.ofFn_succ]

@[simp] theorem tripleRecord_eq (q : LocalCases.Triple) :
    RecordProjection.encodeRecord (tripleFields q) = NumericQueries.encoding q := by
  simp [RecordProjection.encodeRecord, tripleFields, NumericQueries.encoding, List.ofFn_succ]

noncomputable def pair (j : Fin 2) : WordLinearWitness LocalCases.pairEncoding Computability.encodeNat
    (fun q => pairFields q j) :=
  (RecordProjection.witness j).reindex LocalCases.pairEncoding pairFields
    (by intro q; exact (pairRecord_eq q).symm)

noncomputable def triple (j : Fin 3) : WordLinearWitness NumericQueries.encoding Computability.encodeNat
    (fun q => tripleFields q j) :=
  (RecordProjection.witness j).reindex NumericQueries.encoding tripleFields
    (by intro q; exact (tripleRecord_eq q).symm)

end RV.Extensions.UniformTC0.Routes.Machines.LocalFieldProjection
