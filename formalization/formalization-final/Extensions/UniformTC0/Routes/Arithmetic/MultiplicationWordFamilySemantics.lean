module
public import Extensions.UniformTC0.Routes.Formula.WordOperations
public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSourcePolyBound

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationWordFamilySemantics
open RV.Extensions Structured ThresholdCircuit
open Formula Formula.RefEnvironmentMachine RationalBundle
open DyadicExplicitMultiplication DyadicExplicitUniformIndexed
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type} {k : Env σ n V → Nat}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
variable (L R : BoundedWordFamily.Word order vars (fun s => 2^(k s)))

def source (q : Env σ n V × Nat) : ThresholdCircuit (Layout.width σ n q.1.level) :=
  if h : q.2 < outputWidth (k q.1) then
    SignedRationalSource.productBit (L.toWord order vars q.1).bit (R.toWord order vars q.1).bit ⟨q.2,h⟩
  else .const false

theorem source_inside (s : Env σ n V) (j : Fin (outputWidth (k s))) :
    source order vars L R (s,j.val) =
      SignedRationalSource.productBit (L.toWord order vars s).bit (R.toWord order vars s).bit j := by
  simp only [source,j.isLt,dif_pos]

theorem source_value (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    Structured.Arithmetic.binaryValue (fun j : Fin (outputWidth (k s)) =>
      (source order vars L R (s,j.val)).eval bits) =
      (L.toWord order vars s).value bits*(R.toWord order vars s).value bits := by
  simp only [source_inside]
  exact SignedRationalSource.productBits_value _ _ bits

def depth := 12+L.bits.depth+R.bits.depth

theorem source_depth (q : Env σ n V × Nat) :
    (source order vars L R q).depth ≤ depth order vars L R := by
  unfold source
  split
  · unfold SignedRationalSource.productBit
    apply (depth_subst_le _ _ (L.bits.depth+R.bits.depth) ?_).trans
    · have h := depth_uniformBit_le (k q.1) ⟨q.2,by assumption⟩
      dsimp [depth]
      omega
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [SignedRationalSource.multiplierFeed,Fin.append_left,BoundedWordFamily.Word.toWord] using
          (L.bits.depth_le (q.1,j.val)).trans (Nat.le_add_right _ _)
      · simpa only [SignedRationalSource.multiplierFeed,Fin.append_right,BoundedWordFamily.Word.toWord] using
          (R.bits.depth_le (q.1,j.val)).trans (Nat.le_add_left _ _)
  · exact Nat.zero_le _

def budget (N : Nat) := 1+uniformSourcePolynomial (L.widthBudget N)*(1+L.bits.budget N+R.bits.budget N)

theorem budget_poly : Arithmetic.PolyBound (budget order vars L R) :=
  Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul
    (PolynomialSource.PolyBound.uniformSourcePolynomial_comp L.widthPolynomial)
    (Arithmetic.PolyBound.add (Arithmetic.PolyBound.one_add L.bits.polynomial) R.bits.polynomial))

theorem uniformSourcePolynomial_mono : Monotone uniformSourcePolynomial := by
  intro a b hab
  unfold uniformSourcePolynomial
  dsimp only
  gcongr

theorem source_size (q : Env σ n V × Nat) :
    (source order vars L R q).size ≤ budget order vars L R (Layout.capacity q.1.level) := by
  let B := 1+L.bits.budget (Layout.capacity q.1.level)+R.bits.budget (Layout.capacity q.1.level)
  have hB : 1 ≤ B := by dsimp [B]; omega
  unfold source
  split
  · unfold SignedRationalSource.productBit
    apply (size_subst_le _ _ B hB ?_).trans
    · have hs := (size_uniformBit_le (k q.1) ⟨q.2,by assumption⟩).trans
        (uniformSourceBudget_le_polynomial (k q.1))
      have hm := uniformSourcePolynomial_mono (L.width_le q.1)
      exact (Nat.mul_le_mul_right B (hs.trans hm)).trans (Nat.le_add_left _ _)
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have h := L.bits.size_le (q.1,j.val)
        dsimp only at h
        simpa only [SignedRationalSource.multiplierFeed,Fin.append_left,BoundedWordFamily.Word.toWord] using
          (show (L.bits.family.source (q.1,j.val)).size ≤ B by dsimp [B]; omega)
      · have h := R.bits.size_le (q.1,j.val)
        dsimp only at h
        simpa only [SignedRationalSource.multiplierFeed,Fin.append_right,BoundedWordFamily.Word.toWord] using
          (show (R.bits.family.source (q.1,j.val)).size ≤ B by dsimp [B]; omega)
  · change 1 ≤ budget order vars L R _
    unfold budget
    omega

def widthBudget (N : Nat) := (2*L.widthBudget N+1)*(4*L.widthBudget N+4)

theorem widthBudget_poly : Arithmetic.PolyBound (widthBudget order vars L) :=
  Arithmetic.PolyBound.mul (PolynomialSource.PolyBound.affine 2 1 L.widthPolynomial)
    (PolynomialSource.PolyBound.affine 4 4 L.widthPolynomial)

theorem width_le (s : Env σ n V) :
    outputWidth (k s) ≤ widthBudget order vars L (Layout.capacity s.level) := by
  apply (PolynomialSource.outputWidth_le_operandPolynomial (k s)).trans
  unfold widthBudget
  gcongr <;> exact L.width_le s

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationWordFamilySemantics
