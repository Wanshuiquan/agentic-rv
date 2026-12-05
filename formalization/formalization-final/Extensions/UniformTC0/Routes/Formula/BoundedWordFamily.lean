module
public import Extensions.UniformTC0.Routes.Formula.BoundedBitFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.BoundedWordFamily
open RV.Extensions Structured Machines DescriptorFamily RefEnvironmentMachine RefEnvironmentCarrier
open Arithmetic
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

structure Word (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (width : Env σ n V → Nat) where
  bits : BoundedBitFamily.Certified (n := n) order vars
  widthWitness : WordLinearWitness (encoding order vars) Computability.encodeNat width
  widthBudget : Nat → Nat
  widthPolynomial : Arithmetic.PolyBound widthBudget
  width_le : ∀ s, width s ≤ widthBudget (Layout.capacity s.level)

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

def Word.toWord {width : Env σ n V → Nat} (F : Word order vars width) (s : Env σ n V) :
    RationalBundle.Word (Layout.width σ n s.level) (width s) :=
  ⟨fun i => F.bits.family.source (s,i.val)⟩

/-- Zero-padding is an actual computed branch of the descriptor. -/
def clipped {width : Env σ n V → Nat} (F : Word order vars width) :
    BoundedBitFamily.Certified (n := n) order vars where
  family := choose
    (NumericAdapter.less (slotWitness order vars)
      ((RefEnvironmentCarrier.parentWitness order vars).comp F.widthWitness))
    F.bits.family
    (DescriptorFamily.constant (fun q : Env σ n V × Nat => q.1.level) 0 1 false
      (PolynomialLeafFamily.levelWitness order vars))
  depth := F.bits.depth
  budget N := F.bits.budget N+1
  polynomial := Arithmetic.PolyBound.succ F.bits.polynomial
  depth_le q := by
    change (if decide (q.2 < width q.1) then F.bits.family.source q else .const false).depth ≤ _
    split
    · exact F.bits.depth_le q
    · exact Nat.zero_le _
  size_le q := by
    change (if decide (q.2 < width q.1) then F.bits.family.source q else .const false).size ≤ _
    split
    · exact (F.bits.size_le q).trans (Nat.le_add_right _ _)
    · change 1 ≤ F.bits.budget (Layout.capacity q.1.level)+1
      omega

@[simp] theorem clipped_source {width : Env σ n V → Nat} (F : Word order vars width)
    (q : Env σ n V × Nat) :
    (clipped order vars F).family.source q =
      if h : q.2 < width q.1 then F.bits.family.source q else .const false := by
  simp [clipped,choose,DescriptorFamily.constant]

 theorem clipped_inside {width : Env σ n V → Nat} (F : Word order vars width)
    (s : Env σ n V) (i : Fin (width s)) :
    (clipped order vars F).family.source (s,i.val) = F.bits.family.source (s,i.val) := by
  rw [clipped_source]
  exact if_pos i.isLt

 theorem clipped_outside {width : Env σ n V → Nat} (F : Word order vars width)
    (s : Env σ n V) (i : Nat) (h : width s ≤ i) :
    (clipped order vars F).family.source (s,i) = .const false := by
  rw [clipped_source]
  exact if_neg (Nat.not_lt.mpr h)

/-- Widening a word only changes its public width; each new bit is a concrete
false terminal generated through the clipping branch. -/
def pad {width target : Env σ n V → Nat} (F : Word order vars width)
    (W : WordLinearWitness (encoding order vars) Computability.encodeNat target)
    (budget : Nat → Nat) (hp : Arithmetic.PolyBound budget)
    (hb : ∀ s, target s ≤ budget (Layout.capacity s.level)) : Word order vars target where
  bits := clipped order vars F
  widthWitness := W
  widthBudget := budget
  widthPolynomial := hp
  width_le := hb

 theorem pad_value {width target : Env σ n V → Nat} (F : Word order vars width)
    (W : WordLinearWitness (encoding order vars) Computability.encodeNat target)
    (budget : Nat → Nat) (hp : Arithmetic.PolyBound budget)
    (hb : ∀ s, target s ≤ budget (Layout.capacity s.level))
    (s : Env σ n V) (h : width s ≤ target s)
    (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((pad order vars F W budget hp hb).toWord order vars s).value bits =
      (F.toWord order vars s).value bits := by
  unfold Word.toWord RationalBundle.Word.value
  change Structured.Arithmetic.binaryValue (fun i =>
    ((clipped order vars F).family.source (s,i.val)).eval bits) = _
  have he : (fun i : Fin (target s) =>
      ((clipped order vars F).family.source (s,i.val)).eval bits) =
      Structured.Arithmetic.binaryPad (target s) (fun i : Fin (width s) => (F.bits.family.source (s,i.val)).eval bits) := by
    funext i
    rw [clipped_source]
    unfold Structured.Arithmetic.binaryPad
    split <;> rfl
  rw [he]
  exact Structured.Arithmetic.binaryValue_pad h _

end
end RV.Extensions.UniformTC0.Routes.Formula.BoundedWordFamily
