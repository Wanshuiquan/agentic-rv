module

public import Extensions.UniformTC0.NRACompletion
public import Extensions.UniformTC0.Model.BinaryDirectConnection

@[expose] public section

/-!
# Explicit stronger real-arithmetic target

The total language includes malformed-input rejection.  The local-query
machine is a finite multitape machine with a proved linear bound in the
binary query length.  The model file documents the additional convention
bridge needed before calling this standard random-access DLOGTIME uniformity.
This file states a goal; it does not assume or prove it.
-/

namespace RV.Extensions.UniformTC0

/-- Full fixed-formula real arithmetic on total structured binary inputs,
with a timed local circuit-description machine. -/
def NRABinaryUniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (n : Nat) (φ : MFOLTL σ (Fin n)),
    Model.InBinaryDirectConnectionUniformTC0 (NRATotalLanguage φ)

end RV.Extensions.UniformTC0
