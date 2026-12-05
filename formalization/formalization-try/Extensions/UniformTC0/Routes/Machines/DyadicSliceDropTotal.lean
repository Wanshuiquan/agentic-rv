module

public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropRun
public import Extensions.UniformTC0.Routes.Machines.LocalCasesWitness

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop

theorem drop_total_correct (n x y : Nat) :
    answer (Computability.encodeNat n,Computability.encodeNat x,
      Computability.encodeNat y)=true ↔
    ∃ k : Nat, n=2^k ∧ y=x/(2^k) := by
  constructor
  · intro h
    unfold answer at h
    split at h
    · contradiction
    · rename_i k hk
      have hw := (exponent?_eq_some_iff _ k).mp hk
      rw [← Model.Timed.encodeNat_pow_two] at hw
      have hn : n=2^k := by
        simpa only [Computability.decode_encodeNat] using
          congrArg Computability.decodeNat hw
      simp only [NumericQueries.value_encodeNat,decide_eq_true_eq] at h
      exact ⟨k,hn,h.symm⟩
  · rintro ⟨k,rfl,hy⟩
    simp only [answer_numeric,decide_eq_true_eq]
    exact hy.symm

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- The same actual machine rejects non-dyadic first fields and implements the
full quotient relation. There is no valid-width promise in its specification. -/
noncomputable def dropTotalWitness : BoolLinearWitness NumericQueries.encoding
    (fun q => decide (∃ k : Nat, q.1=2^k ∧ q.2.2=q.2.1/(2^k))) := by
  classical
  apply dropWitness.congr
  intro q
  exact Bool.eq_iff_iff.mpr (by simpa using drop_total_correct q.1 q.2.1 q.2.2)

end RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop
