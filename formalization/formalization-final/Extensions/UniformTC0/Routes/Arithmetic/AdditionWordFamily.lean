module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapTotalFamily
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionWordCapacity
public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSourcePolyBound

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionWordFamily
open RV.Extensions Structured ThresholdCircuit Machines
open Formula Formula.BoundedWordFamily Formula.RefEnvironmentMachine
open Formula.RefEnvironmentCarrier Formula.InterleavedBitFamily
open RV.Extensions.UniformTC0.Layout AdditionSpec
open AdditionGapTotalFamily
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

def outputWidthWitness {a b : Env σ n V → Nat}
    (A : WordLinearWitness (encoding order vars) Computability.encodeNat a)
    (B : WordLinearWitness (encoding order vars) Computability.encodeNat b) :
    WordLinearWitness (encoding order vars) Computability.encodeNat
      (fun s => Structured.Arithmetic.additionWidth (a s) (b s)) := by
  let one := DescriptorBinary.literal (encoding (n:=n) order vars) 1
  let sum := NumericAdapter.add (NumericAdapter.add A B) one
  exact (NumericAdapter.add sum sum).outputCongr Computability.encodeNat _ (by
    intro s
    simp only [Structured.Arithmetic.additionWidth_eq]
    ring)

def widthBudget {a b : Env σ n V → Nat}
    (L : Word order vars a) (R : Word order vars b) (N : Nat) : Nat :=
  2*(L.widthBudget N+R.widthBudget N+1)

theorem widthBudget_poly {a b : Env σ n V → Nat}
    (L : Word order vars a) (R : Word order vars b) :
    Arithmetic.PolyBound (widthBudget order vars L R) :=
  Arithmetic.PolyBound.scale 2
    (Arithmetic.PolyBound.succ (Arithmetic.PolyBound.add L.widthPolynomial R.widthPolynomial))

theorem width_le {a b : Env σ n V → Nat}
    (L : Word order vars a) (R : Word order vars b) (s : Env σ n V) :
    Structured.Arithmetic.additionWidth (a s) (b s) ≤
      widthBudget order vars L R (Layout.capacity s.level) := by
  rw [Structured.Arithmetic.additionWidth_eq]
  unfold widthBudget
  gcongr <;> [exact L.width_le s; exact R.width_le s]

def capBudget (A B N : Nat) : Nat := 2^A*N^B

def bitBudget {a b : Env σ n V → Nat}
    (L : Word order vars a) (R : Word order vars b) (A B N : Nat) : Nat :=
  1 + AdditionGapBounds.sourceBudget (capBudget A B N) *
    (1+L.bits.budget N+R.bits.budget N)

theorem bitBudget_poly {a b : Env σ n V → Nat}
    (L : Word order vars a) (R : Word order vars b) (A B : Nat) :
    Arithmetic.PolyBound (bitBudget order vars L R A B) := by
  unfold bitBudget AdditionGapBounds.sourceBudget capBudget AdditionGapDescriptor.paddedGateCount
  apply Arithmetic.PolyBound.one_add
  apply Arithmetic.PolyBound.mul
  · apply PolynomialSource.PolyBound.pow
    · apply Arithmetic.PolyBound.add
      · exact Arithmetic.PolyBound.const 2
      · apply Arithmetic.PolyBound.scale 64
        apply PolynomialSource.PolyBound.pow
        exact Arithmetic.PolyBound.scale (2^A)
          (PolynomialSource.PolyBound.pow Arithmetic.PolyBound.id B)
  · exact Arithmetic.PolyBound.add
      (Arithmetic.PolyBound.one_add L.bits.polynomial) R.bits.polynomial

private theorem cap_eq (A B : Nat) (s : Env σ n V) :
    2^(A+B*s.level) = capBudget A B (Layout.capacity s.level) := by
  unfold capBudget Layout.capacity
  rw [pow_add]
  congr 1
  rw [← pow_mul]
  congr 1
  exact Nat.mul_comm _ _


noncomputable def polyCoeff {f : Nat → Nat} (h : Arithmetic.PolyBound f) : Nat :=
  Classical.choose h
noncomputable def polyDegree {f : Nat → Nat} (h : Arithmetic.PolyBound f) : Nat :=
  Classical.choose (Classical.choose_spec h)
theorem poly_le {f : Nat → Nat} (h : Arithmetic.PolyBound f) (N : Nat) :
    f N ≤ polyCoeff h*(N+1)^polyDegree h :=
  Classical.choose_spec (Classical.choose_spec h) N

/-- Actual total carry-lookahead addition, including a constant-false branch
for every bit beyond the mathematical carry column. -/
def add {a b : Env σ n V → Nat} (L : Word order vars a) (R : Word order vars b) :
    Word order vars (fun s => Structured.Arithmetic.additionWidth (a s) (b s)) := by
  let cf := polyCoeff L.widthPolynomial
  let kf := polyDegree L.widthPolynomial
  let cg := polyCoeff R.widthPolynomial
  let kg := polyDegree R.widthPolynomial
  have hf := poly_le L.widthPolynomial
  have hg := poly_le R.widthPolynomial
  let c := cf+cg+1
  let e := kf+kg
  let A0 := AdditionWordCapacity.exponentOffset c e
  let B0 := AdditionWordCapacity.exponentSlope c e
  let level := fun s : Env σ n V => A0+B0*s.level
  let cap := fun s : Env σ n V => 2^(level s)
  have hcap : ∀ s, columns (a s) (b s) ≤ cap s := by
    intro s
    exact AdditionWordCapacity.pair_le_power cf kf cg kg hf hg s.level (a s) (b s)
      (by simpa [Layout.capacity] using L.width_le s)
      (by simpa [Layout.capacity] using R.width_le s)
  let P0 := (RefEnvironmentCarrier.powerWitness (n:=n) order vars A0 B0 1).outputCongr
    Computability.encodeNat cap (by intro x; simp [cap,level])
  let P := (RefEnvironmentCarrier.parentWitness order vars).comp P0
  let F := AdditionGapTotalFamily.family order vars L.bits.family R.bits.family
    L.widthWitness R.widthWitness P (show ∀ s, cap s = 2^(level s) from by intro s; rfl) hcap
  refine {
    bits := {
      family := F
      depth := 15+(L.bits.depth+R.bits.depth)
      budget := bitBudget order vars L R A0 B0
      polynomial := bitBudget_poly order vars L R A0 B0
      depth_le := ?_
      size_le := ?_
    }
    widthWitness := outputWidthWitness order vars L.widthWitness R.widthWitness
    widthBudget := widthBudget order vars L R
    widthPolynomial := widthBudget_poly order vars L R
    width_le := width_le order vars L R
  }
  · intro q
    by_cases hq : q.2 < columns (a q.1) (b q.1)
    · rw [AdditionGapTotalFamily.source_valid order vars L.bits.family R.bits.family
          L.widthWitness R.widthWitness P (show ∀ s, cap s = 2^(level s) from by intro s; rfl) hcap q.1 q.2 hq]
      apply (ThresholdCircuit.depth_subst_le _ _ (L.bits.depth+R.bits.depth) ?_).trans
      · have ho := AdditionGapBounds.depth_root (hcap q.1) ⟨q.2,hq⟩
        omega
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [Fin.addCases_left] using
            (L.bits.depth_le (q.1,j.val)).trans (Nat.le_add_right _ _)
        · simpa only [Fin.addCases_right] using
            (R.bits.depth_le (q.1,j.val)).trans (Nat.le_add_left _ _)
    · rw [AdditionGapTotalFamily.source_invalid order vars L.bits.family R.bits.family
          L.widthWitness R.widthWitness P (show ∀ s, cap s = 2^(level s) from by intro s; rfl) hcap q.1 q.2
          (Nat.le_of_not_gt hq)]
      exact Nat.zero_le _
  · intro q
    let N := Layout.capacity q.1.level
    let operandBudget := 1+L.bits.budget N+R.bits.budget N
    have hB : 1 ≤ operandBudget := by
      dsimp [operandBudget]
      exact (Nat.le_add_right 1 (L.bits.budget N)).trans
        (Nat.le_add_right (1+L.bits.budget N) (R.bits.budget N))
    by_cases hq : q.2 < columns (a q.1) (b q.1)
    · rw [AdditionGapTotalFamily.source_valid order vars L.bits.family R.bits.family
          L.widthWitness R.widthWitness P (show ∀ s, cap s = 2^(level s) from by intro s; rfl) hcap q.1 q.2 hq]
      apply (ThresholdCircuit.size_subst_le _ _ operandBudget hB ?_).trans
      · calc
          _ ≤ AdditionGapBounds.sourceBudget (cap q.1) * operandBudget :=
            Nat.mul_le_mul_right _ (AdditionGapBounds.size_root (hcap q.1) ⟨q.2,hq⟩)
          _ ≤ bitBudget order vars L R A0 B0 N := by
            rw [show cap q.1 = capBudget A0 B0 N by
              simpa [cap,level,N] using cap_eq A0 B0 q.1]
            change AdditionGapBounds.sourceBudget (capBudget A0 B0 N) * operandBudget ≤
              1 + AdditionGapBounds.sourceBudget (capBudget A0 B0 N) *
                (1+L.bits.budget N+R.bits.budget N)
            rw [show operandBudget = 1+L.bits.budget N+R.bits.budget N by rfl]
            exact Nat.le_add_left _ _
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · have hj : (L.bits.family.source (q.1,j.val)).size ≤ operandBudget := by
            have h := L.bits.size_le (q.1,j.val)
            dsimp [operandBudget,N] at h ⊢
            omega
          have heq : Fin.addCases
              (fun j : Fin (a q.1) => L.bits.family.source (q.1,j.val))
              (fun j : Fin (b q.1) => R.bits.family.source (q.1,j.val))
              (Fin.castAdd (b q.1) j) = L.bits.family.source (q.1,j.val) :=
            Fin.addCases_left j
          rw [heq]
          exact hj
        · have hj : (R.bits.family.source (q.1,j.val)).size ≤ operandBudget := by
            have h := R.bits.size_le (q.1,j.val)
            dsimp [operandBudget,N] at h ⊢
            omega
          have heq : Fin.addCases
              (fun j : Fin (a q.1) => L.bits.family.source (q.1,j.val))
              (fun j : Fin (b q.1) => R.bits.family.source (q.1,j.val))
              (Fin.natAdd (a q.1) j) = R.bits.family.source (q.1,j.val) :=
            Fin.addCases_right j
          rw [heq]
          exact hj
    · rw [AdditionGapTotalFamily.source_invalid order vars L.bits.family R.bits.family
          L.widthWitness R.widthWitness P (show ∀ s, cap s = 2^(level s) from by intro s; rfl) hcap q.1 q.2
          (Nat.le_of_not_gt hq)]
      change 1 ≤ bitBudget order vars L R A0 B0 N
      unfold bitBudget
      omega

/-- The total padded output word has exactly the natural-number sum value. -/
theorem add_value {a b : Env σ n V → Nat} (L : Word order vars a) (R : Word order vars b)
    (s : Env σ n V) (input : Fin (Layout.width σ n s.level) → Bool) :
    ((add order vars L R).toWord order vars s).value input =
      (L.toWord order vars s).value input+(R.toWord order vars s).value input := by
  let cf := polyCoeff L.widthPolynomial
  let kf := polyDegree L.widthPolynomial
  let cg := polyCoeff R.widthPolynomial
  let kg := polyDegree R.widthPolynomial
  have hf := poly_le L.widthPolynomial
  have hg := poly_le R.widthPolynomial
  let c := cf+cg+1
  let e := kf+kg
  let A0 := AdditionWordCapacity.exponentOffset c e
  let B0 := AdditionWordCapacity.exponentSlope c e
  let level := fun x : Env σ n V => A0+B0*x.level
  let cap := fun x : Env σ n V => 2^(level x)
  have hcap : ∀ x, columns (a x) (b x) ≤ cap x := by
    intro x
    exact AdditionWordCapacity.pair_le_power cf kf cg kg hf hg x.level (a x) (b x)
      (by simpa [Layout.capacity] using L.width_le x)
      (by simpa [Layout.capacity] using R.width_le x)
  let P0 := (RefEnvironmentCarrier.powerWitness (n:=n) order vars A0 B0 1).outputCongr
    Computability.encodeNat cap (by intro x; simp [cap,level])
  let P := (RefEnvironmentCarrier.parentWitness order vars).comp P0
  let F := AdditionGapTotalFamily.family order vars L.bits.family R.bits.family
    L.widthWitness R.widthWitness P (show ∀ x, cap x = 2^(level x) from by intro x; rfl) hcap
  let feed : Fin (a s+b s) → ThresholdCircuit (Layout.width σ n s.level) :=
    Fin.addCases (fun j => L.bits.family.source (s,j.val))
      (fun j => R.bits.family.source (s,j.val))
  let evalFeed : Fin (a s+b s) → Bool := fun i => (feed i).eval input
  have hfamily : (add order vars L R).bits.family = F := by
    simp only [add,F]
    congr
  unfold Word.toWord RationalBundle.Word.value
  rw [hfamily]
  change Structured.Arithmetic.binaryValue (fun j : Fin (Structured.Arithmetic.additionWidth (a s) (b s)) =>
    (F.source (s,j.val)).eval input) = _
  have hw : columns (a s) (b s) ≤ Structured.Arithmetic.additionWidth (a s) (b s) := by
    rw [Structured.Arithmetic.additionWidth_eq]
    simp [columns]
    omega
  have hout : (fun j : Fin (Structured.Arithmetic.additionWidth (a s) (b s)) =>
      (F.source (s,j.val)).eval input) =
      Structured.Arithmetic.binaryPad (Structured.Arithmetic.additionWidth (a s) (b s))
        (fun j : Fin (columns (a s) (b s)) =>
          AdditionArithmetic.boolSumBit (leftWord (a s) (b s) evalFeed)
            (rightWord (a s) (b s) evalFeed) j.val) := by
    funext j
    unfold Structured.Arithmetic.binaryPad
    split
    next hj =>
      rw [AdditionGapTotalFamily.source_valid order vars L.bits.family R.bits.family
        L.widthWitness R.widthWitness P (show ∀ x, cap x = 2^(level x) from by intro x; rfl) hcap s j.val hj]
      exact AdditionGapSemantics.eval_substituted_root (hcap s) ⟨j.val,hj⟩ feed input
    next hj =>
      rw [AdditionGapTotalFamily.source_invalid order vars L.bits.family R.bits.family
        L.widthWitness R.widthWitness P (show ∀ x, cap x = 2^(level x) from by intro x; rfl) hcap s j.val
        (Nat.le_of_not_gt hj)]
      rfl
  rw [hout,Structured.Arithmetic.binaryValue_pad hw]
  calc
    Structured.Arithmetic.binaryValue (fun j : Fin (columns (a s) (b s)) =>
        AdditionArithmetic.boolSumBit (leftWord (a s) (b s) evalFeed)
          (rightWord (a s) (b s) evalFeed) j.val) =
      Structured.Arithmetic.binaryValue (fun j : Fin (a s) => evalFeed (j.castAdd (b s))) +
        Structured.Arithmetic.binaryValue (fun j : Fin (b s) => evalFeed (j.natAdd (a s))) := by
          rw [← AdditionSpec.allOutputs_binaryValue (a s) (b s) evalFeed]
          congr 1
          funext j
          exact (AdditionSpec.circuitAt_output_eq_boolSumBit (a s) (b s) evalFeed j).symm
    _ = _ := by
      unfold evalFeed feed
      congr 1
      · apply congrArg Structured.Arithmetic.binaryValue
        funext j
        rw [Fin.addCases_left]
      · apply congrArg Structured.Arithmetic.binaryValue
        funext j
        rw [Fin.addCases_right]

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionWordFamily
