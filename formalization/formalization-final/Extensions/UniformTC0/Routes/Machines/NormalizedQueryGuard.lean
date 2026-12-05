module

public import Extensions.UniformTC0.Routes.Machines.DFAWitness
public import Extensions.UniformTC0.Routes.Machines.LocalFieldProjection
public import Extensions.UniformTC0.Routes.Machines.RestrictedWitness
public import Extensions.UniformTC0.Routes.Totalization.WidthFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.NormalizedQueryGuard
open Model.Timed Totalization
open RV.Extensions.UniformTC0.Routes.Totalization

/-- The first serialized field is the actual input width, even though the
semantic index records its unique normalized level. -/
def encoding (σ : Vocabulary) (n : Nat) (q : LocalCases.Triple) : List Bool :=
  NumericQueries.encoding (Layout.width σ n q.1, q.2.1, q.2.2)

def Valid (σ : Vocabulary) (n : Nat) (q : LocalCases.Triple) : Prop :=
  Layout.width σ n (normalizedLevel σ n q.1) = q.1

instance (σ : Vocabulary) (n : Nat) : DecidablePred (Valid σ n) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

/-- Read and test the actual length field, consuming the whole query payload. -/
noncomputable def widthTest (σ : Vocabulary) (n : Nat) :
    BoolLinearWitness NumericQueries.encoding (fun q => decide (Valid σ n q)) := by
  let W := DFAWitness.normalizedWidthOf σ n (LocalFieldProjection.triple 0)
  exact W.congr (by
    intro q
    apply Bool.eq_iff_iff.mpr
    change dyadicWidthAnswer σ n q.1 = true ↔ decide (Valid σ n q) = true
    rw [dyadicWidthAnswer_eq_true_iff, decide_eq_true_eq]
    unfold Valid
    rw [normalizedWidth_check]
    exact ⟨fun ⟨k,h⟩ => ⟨k,h.symm⟩, fun ⟨k,h⟩ => ⟨k,h.symm⟩⟩)

/-- Use a level-indexed machine after checking the actual width. The change
of semantic index is justified by identical input words, not a free runtime
computation of `normalizedLevel`. Invalid widths execute the supplied fallback. -/
noncomputable def totalize (σ : Vocabulary) (n : Nat)
    {answer fallback : LocalCases.Triple → Bool}
    (W : BoolLinearWitness (encoding σ n) answer)
    (F : BoolLinearWitness NumericQueries.encoding fallback) :
    BoolLinearWitness NumericQueries.encoding (fun q =>
      if Valid σ n q then answer (normalizedLevel σ n q.1, q.2.1, q.2.2)
      else fallback q) := by
  let select (q : {q : LocalCases.Triple // Valid σ n q}) : LocalCases.Triple :=
    (normalizedLevel σ n q.val.1, q.val.2.1, q.val.2.2)
  let restricted := ((WordLinearWitness.ofBool W).reindex
    (fun q : {q : LocalCases.Triple // Valid σ n q} => NumericQueries.encoding q.val)
    select (by
      intro q
      simp only [encoding, select]
      rw [q.property])).toBool
  let C := widthTest σ n
  let accepted := BoolLinearWitness.under (Valid σ n) C restricted
  let rejected := C.combine F (fun valid result => !valid && result)
  exact (accepted.combine rejected (· || ·)).congr (by
    intro q
    by_cases h : Valid σ n q <;> simp [select, h])

end RV.Extensions.UniformTC0.Routes.Machines.NormalizedQueryGuard
