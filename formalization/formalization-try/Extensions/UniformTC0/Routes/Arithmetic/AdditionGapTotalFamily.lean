module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapBounds
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapInterleaved
public import Extensions.UniformTC0.Routes.Formula.BoundedBitFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapTotalFamily
open RV.Extensions Structured Machines
open Formula DescriptorFamily RefEnvironmentMachine RefEnvironmentCarrier InterleavedBitFamily
open RV.Extensions.UniformTC0.Layout AdditionSpec
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

def columnsWitness {a b : Env σ n V → Nat}
    (A : WordLinearWitness (encoding order vars) Computability.encodeNat a)
    (B : WordLinearWitness (encoding order vars) Computability.encodeNat b) :
    WordLinearWitness (rawEncoding order vars) Computability.encodeNat
      (fun q => columns (a q.1) (b q.1)) := by
  let P := RefEnvironmentCarrier.parentWitness (n:=n) order vars
  let AR := P.comp A
  let BR := P.comp B
  let one := DescriptorBinary.literal (rawEncoding (n:=n) order vars) 1
  exact (WordLinearWitness.ite (NumericAdapter.less AR BR)
    (NumericAdapter.add BR one) (NumericAdapter.add AR one)).outputCongr
      Computability.encodeNat (fun q => columns (a q.1) (b q.1)) (by
        intro q
        by_cases h : a q.1 < b q.1
        · simp [h, columns, max_eq_right (Nat.le_of_lt h)]
        · simp [h, columns, max_eq_left (Nat.le_of_not_gt h)])

def validWitness {a b : Env σ n V → Nat}
    (A : WordLinearWitness (encoding order vars) Computability.encodeNat a)
    (B : WordLinearWitness (encoding order vars) Computability.encodeNat b) :
    BoolLinearWitness (rawEncoding order vars)
      (fun q => decide (q.2 < columns (a q.1) (b q.1))) :=
  NumericAdapter.less (slotWitness order vars) (columnsWitness order vars A B)

def normalized (a b : Env σ n V → Nat) (q : Env σ n V × Nat) : Nat :=
  if q.2 < columns (a q.1) (b q.1) then q.2 else 0

def normalizedWitness {a b : Env σ n V → Nat}
    (A : WordLinearWitness (encoding order vars) Computability.encodeNat a)
    (B : WordLinearWitness (encoding order vars) Computability.encodeNat b) :
    WordLinearWitness (rawEncoding order vars) Computability.encodeNat (normalized a b) :=
  (WordLinearWitness.ite (validWitness order vars A B) (slotWitness order vars)
    (DescriptorBinary.literal _ 0)).outputCongr Computability.encodeNat (normalized a b) (by
      intro q
      simp [normalized])

theorem normalized_lt (a b : Env σ n V → Nat) (q : Env σ n V × Nat) :
    normalized a b q < columns (a q.1) (b q.1) := by
  simp [normalized]
  split
  · assumption
  · exact columns_pos _ _

/-- Total, zero-padded addition bit family. Invalid columns take an actual
constant-false descriptor branch. -/
def family {a b level cap : Env σ n V → Nat}
    (L R : Bits (n:=n) order vars)
    (A : WordLinearWitness (encoding order vars) Computability.encodeNat a)
    (B : WordLinearWitness (encoding order vars) Computability.encodeNat b)
    (P : WordLinearWitness (rawEncoding order vars) Computability.encodeNat
      (fun q => cap q.1))
    (hpow : ∀ s, cap s = 2^(level s))
    (hcap : ∀ s, columns (a s) (b s) ≤ cap s) : Bits (n:=n) order vars :=
  let operands := interleave order vars L R
  let core := AdditionGapInterleaved.family (fields order vars) level a b cap hpow hcap operands
    P ((RefEnvironmentCarrier.parentWitness order vars).comp A)
      ((RefEnvironmentCarrier.parentWitness order vars).comp B)
    (normalized a b) (normalizedWitness order vars A B) (normalized_lt a b)
  let zero := DescriptorFamily.constant (fun q : Env σ n V × Nat => q.1.level) 0 1 false
    (PolynomialLeafFamily.levelWitness order vars)
  DescriptorFamily.choose (validWitness order vars A B) core zero

@[simp] theorem source_valid {a b level cap : Env σ n V → Nat}
    (L R : Bits (n:=n) order vars)
    (A : WordLinearWitness (encoding order vars) Computability.encodeNat a)
    (B : WordLinearWitness (encoding order vars) Computability.encodeNat b)
    (P : WordLinearWitness (rawEncoding order vars) Computability.encodeNat
      (fun q => cap q.1))
    (hpow : ∀ s, cap s = 2^(level s)) (hcap : ∀ s, columns (a s) (b s) ≤ cap s)
    (s : Env σ n V) (q : Nat) (hq : q < columns (a s) (b s)) :
    (family order vars L R A B P hpow hcap).source (s,q) =
      ThresholdCircuit.subst
        (Fin.addCases (fun j : Fin (a s) => L.source (s,j.val))
          (fun j : Fin (b s) => R.source (s,j.val)))
        (AdditionGapDescriptor.realize (hcap s) (AdditionGapDescriptorQuery.directSystem (a s+b s))
          (AdditionGapDescriptorQuery.directLeaf (a s) (b s))
          (AdditionGapDescriptor.root (a s) (b s) (cap s) _ ⟨q,hq⟩)) := by
  simp [family,DescriptorFamily.choose,normalized,hq,InterleavedBitFamily.source_even,
    InterleavedBitFamily.source_odd]
  simp only [AdditionGapInterleaved.family, AdditionGapMappedFamily.family]
  congr 2
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have heq : Fin.addCases (fun j : Fin (a s) => j.val+j.val)
          (fun j : Fin (b s) => j.val+j.val+1) (Fin.castAdd (b s) j) = j.val+j.val :=
        Fin.addCases_left j
      have hfeed : Fin.addCases (fun j : Fin (a s) => L.source (s,j.val))
          (fun j : Fin (b s) => R.source (s,j.val)) (Fin.castAdd (b s) j) =
          L.source (s,j.val) := Fin.addCases_left j
      rw [heq,hfeed]
      exact InterleavedBitFamily.source_even order vars L R s j.val
    · have heq : Fin.addCases (fun j : Fin (a s) => j.val+j.val)
          (fun j : Fin (b s) => j.val+j.val+1) (Fin.natAdd (a s) j) = j.val+j.val+1 :=
        Fin.addCases_right j
      have hfeed : Fin.addCases (fun j : Fin (a s) => L.source (s,j.val))
          (fun j : Fin (b s) => R.source (s,j.val)) (Fin.natAdd (a s) j) =
          R.source (s,j.val) := Fin.addCases_right j
      rw [heq,hfeed]
      exact InterleavedBitFamily.source_odd order vars L R s j.val
  · congr 2
    rw [normalized]
    exact if_pos hq

@[simp] theorem source_invalid {a b level cap : Env σ n V → Nat}
    (L R : Bits (n:=n) order vars)
    (A : WordLinearWitness (encoding order vars) Computability.encodeNat a)
    (B : WordLinearWitness (encoding order vars) Computability.encodeNat b)
    (P : WordLinearWitness (rawEncoding order vars) Computability.encodeNat
      (fun q => cap q.1))
    (hpow : ∀ s, cap s = 2^(level s)) (hcap : ∀ s, columns (a s) (b s) ≤ cap s)
    (s : Env σ n V) (q : Nat) (hq : columns (a s) (b s) ≤ q) :
    (family order vars L R A B P hpow hcap).source (s,q) = .const false := by
  simp [family,DescriptorFamily.choose,validWitness,hq,Nat.not_lt.mpr hq,
    DescriptorFamily.constant]

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapTotalFamily
