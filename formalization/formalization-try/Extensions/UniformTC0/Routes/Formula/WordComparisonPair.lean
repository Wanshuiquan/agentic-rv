module
public import Extensions.UniformTC0.Routes.Formula.WordComparisonFamily
public import Extensions.UniformTC0.Routes.Formula.InterleavedBitFamily
public import Extensions.UniformTC0.Routes.Formula.BoundedEnvironmentFamily
public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSourceBounds

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.WordComparisonPair
open RV.Extensions Structured Machines DescriptorFamily RefEnvironmentMachine RefEnvironmentCarrier
open Arithmetic Arithmetic.WordComparisonDescriptorQuery Arithmetic.RationalBundle
open InterleavedBitFamily
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (L R : Bits (n := n) order vars)

def word (F : Bits (n := n) order vars) (s : Env σ n V) (w : Nat) :
    Word (Layout.width σ n s.level) w := ⟨fun i => F.source (s,i.val)⟩

def compareWords (r : Root) {w z : Nat} (L R : Word z w) : ThresholdCircuit z :=
  match r with | .equal => L.equal R | .less => L.less R

def family (r : Root) (wordWidth : Env σ n V → Nat) (a b : Nat)
    (W : WordLinearWitness (RefEnvironmentMachine.encoding order vars)
      Computability.encodeNat wordWidth) :=
  WordComparisonFamily.family order vars (interleave order vars L R) r wordWidth a b W

theorem subst_binary {u w : Nat} (feed : Fin u → ThresholdCircuit w)
    (c : Nat) (A B : ThresholdCircuit u) :
    ThresholdCircuit.subst feed (.threshold 2 c ![A,B]) =
      .threshold 2 c ![ThresholdCircuit.subst feed A,ThresholdCircuit.subst feed B] := by
  rw [ThresholdCircuit.subst]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem subst_bitEq {u w : Nat} (feed : Fin u → ThresholdCircuit w) (i j : Fin u) :
    ThresholdCircuit.subst feed (ThresholdCircuit.bitEq i j) =
      SignedRationalSource.circuitEq (feed i) (feed j) := by
  unfold ThresholdCircuit.bitEq SignedRationalSource.circuitEq ThresholdCircuit.or2
    ThresholdCircuit.and2 ThresholdCircuit.orMany ThresholdCircuit.andMany
  rw [subst_binary,subst_binary,subst_binary]
  rfl

 theorem source_pair (r : Root) (wordWidth : Env σ n V → Nat) (a b : Nat)
    (W : WordLinearWitness (RefEnvironmentMachine.encoding order vars)
      Computability.encodeNat wordWidth) (s : Env σ n V) :
    (family order vars L R r wordWidth a b W).source s =
      compareWords r (word order vars L s (wordWidth s)) (word order vars R s (wordWidth s)) := by
  have hf : (Fin.addCases (motive := fun _ => ThresholdCircuit (Layout.width σ n s.level))
      (fun i : Fin (wordWidth s) => (interleave order vars L R).source (s,i.val+i.val))
      (fun i : Fin (wordWidth s) => (interleave order vars L R).source (s,i.val+i.val+1))) =
      Fin.append (fun i : Fin (wordWidth s) => L.source (s,i.val))
        (fun i : Fin (wordWidth s) => R.source (s,i.val)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left,Fin.append_left,source_even]
    · simp only [Fin.addCases_right,Fin.append_right,source_odd]
  change ThresholdCircuit.subst _ (WordComparisonDescriptor.realize (rootNode r (wordWidth s))) = _
  rw [hf]
  cases r with
  | less => rfl
  | equal =>
    change ThresholdCircuit.threshold (wordWidth s) (wordWidth s)
      (fun i => ThresholdCircuit.subst _ (ThresholdCircuit.bitEq (i.castAdd _) (i.natAdd _))) = _
    change _ = ThresholdCircuit.threshold (wordWidth s) (wordWidth s)
      (fun i : Fin (wordWidth s) => SignedRationalSource.circuitEq (n := Layout.width σ n s.level) (L.source (s,i.val)) (R.source (s,i.val)))
    congr 1
    funext i
    rw [subst_bitEq,Fin.append_left,Fin.append_right]

 theorem depth_le (r : Root) (wordWidth : Env σ n V → Nat) (a b : Nat)
    (W : WordLinearWitness (RefEnvironmentMachine.encoding order vars)
      Computability.encodeNat wordWidth) (s : Env σ n V) (d : Nat)
    (hl : ∀ j, (L.source (s,j)).depth ≤ d) (hr : ∀ j, (R.source (s,j)).depth ≤ d) :
    ((family order vars L R r wordWidth a b W).source s).depth ≤ 6+d := by
  rw [source_pair]
  cases r with
  | equal => exact (PolynomialSource.Word.depth_equal _ _ (fun i => hl i.val)
      (fun i => hr i.val)).trans (by omega)
  | less => exact PolynomialSource.Word.depth_less _ _ (fun i => hl i.val) (fun i => hr i.val)

 theorem size_le (r : Root) (wordWidth : Env σ n V → Nat) (a b : Nat)
    (W : WordLinearWitness (RefEnvironmentMachine.encoding order vars)
      Computability.encodeNat wordWidth) (s : Env σ n V) (B : Nat) (hB : 1 ≤ B)
    (hl : ∀ j, (L.source (s,j)).size ≤ B) (hr : ∀ j, (R.source (s,j)).size ≤ B) :
    ((family order vars L R r wordWidth a b W).source s).size ≤
      (1+wordWidth s*(12+12*wordWidth s))*B := by
  rw [source_pair]
  cases r with
  | equal =>
    apply (PolynomialSource.Word.size_equal _ _ (fun i => hl i.val) (fun i => hr i.val)).trans
    calc
      1+wordWidth s*(5+6*B) ≤ B+wordWidth s*(12*B) :=
        Nat.add_le_add hB (Nat.mul_le_mul_left _ (by omega))
      _ = (1+wordWidth s*12)*B := by ring
      _ ≤ (1+wordWidth s*(12+12*wordWidth s))*B :=
        Nat.mul_le_mul_right B (by nlinarith)
  | less =>
    apply (PolynomialSource.Word.size_less _ _ hB (fun i => hl i.val) (fun i => hr i.val)).trans
    exact Nat.mul_le_mul_right B (by nlinarith)

end
end RV.Extensions.UniformTC0.Routes.Formula.WordComparisonPair
