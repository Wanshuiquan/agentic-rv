module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationAffineIndexed
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryAddressMachine

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationAffineIndexedMachine

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryAddress
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitAffineIndexed
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication


theorem radix_pow_eq (k d : Nat) :
    (affineRadix k)^d = 2^((64+32*k)*d) := by
  rw [affineRadix, affineExponent, ← pow_mul]

/-- The `d`th fixed compiler-radix power is generated directly from the
serialized normalized width.  The affine mask emits
`2^((32*d)k + 64*d)`, exactly `(2^(64+32k))^d`. -/
noncomputable def radixPowerWitness (σ : Vocabulary) (n : Nat) (d : Nat) :
    WordLinearWitness (encoding σ n) Computability.encodeNat
      (fun q => (affineRadix q.1)^d) := by
  let W := (levelWitness σ n).comp (LayoutMask.affine σ n (32*d) (64*d))
  exact W.outputCongr Computability.encodeNat (fun q => (affineRadix q.1)^d) (by
    intro q
    change Computability.encodeNat (2^(32*d*q.1 + 64*d)) =
      Computability.encodeNat ((affineRadix q.1)^d)
    rw [radix_pow_eq]
    have he : 32*d*q.1 + 64*d = (64+32*q.1)*d := by ring
    rw [he])


/-- Typed fixed-depth API used by the descriptor walker. -/
noncomputable def depthPowerWitness (σ : Vocabulary) (n : Nat) (d : Fin 14) :
    WordLinearWitness (encoding σ n) Computability.encodeNat
      (fun q => (affineRadix q.1)^d.val) :=
  radixPowerWitness σ n d.val

/-- The queried gate is inside the allocated depth-twelve compiler block. -/
noncomputable def gateRangeWitness (σ : Vocabulary) (n : Nat) :
    BoolLinearWitness (encoding σ n)
      (fun q => decide (q.2.1 < (affineRadix q.1)^13)) := by
  exact NumericAdapter.less (fieldWitness σ n 1) (radixPowerWitness σ n 13)

/-- Quotient by a fixed radix power, implemented by the actual dyadic HIGH
transducer.  This is the next high-order path digit when `d` is the remaining
compiler depth. -/
noncomputable def gateHighWitness (σ : Vocabulary) (n d : Nat) :
    WordLinearWitness (encoding σ n) Computability.encodeNat
      (fun q => q.2.1 / (affineRadix q.1)^d) := by
  let P := (radixPowerWitness σ n d).outputCongr Computability.encodeNat
    (fun q => 2^((64+32*q.1)*d)) (by
      intro q
      simp [radix_pow_eq])
  exact (NumericAdapter.high P (fieldWitness σ n 1)).outputCongr
    Computability.encodeNat (fun q => q.2.1 / (affineRadix q.1)^d) (by
      intro q
      simp [fields, radix_pow_eq])


/-- Remainder modulo a fixed radix power, implemented by the actual dyadic
LOW transducer. -/
noncomputable def gateLowWitness (σ : Vocabulary) (n d : Nat) :
    WordLinearWitness (encoding σ n) Computability.encodeNat
      (fun q => q.2.1 % (affineRadix q.1)^d) := by
  let P := (radixPowerWitness σ n d).outputCongr Computability.encodeNat
    (fun q => 2^((64+32*q.1)*d)) (by
      intro q
      simp [radix_pow_eq])
  exact (NumericAdapter.low P (fieldWitness σ n 1)).outputCongr
    Computability.encodeNat (fun q => q.2.1 % (affineRadix q.1)^d) (by
      intro q
      simp [fields, radix_pow_eq])


/-- Port and gate validation are both performed by actual machines over the
same serialized input. -/
noncomputable def addressRangeWitness (σ : Vocabulary) (n : Nat) :
    BoolLinearWitness (encoding σ n) (fun q =>
      decide (q.2.2 < outputWidth q.1) &&
      decide (q.2.1 < (affineRadix q.1)^13)) :=
  (portInRangeWitness σ n).combine (gateRangeWitness σ n) (· && ·)

end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationAffineIndexedMachine
