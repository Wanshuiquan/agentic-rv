module
public import Extensions.UniformTC0.Routes.LIA.SignedReferenceFamily
public import Extensions.UniformTC0.Routes.LIA.AtomTransport
public import Extensions.UniformTC0.LIA.AffineCongruenceCircuit

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.AffineCongruenceFamily
open RV.Extensions Structured ThresholdCircuit
open RV.Extensions.UniformTC0.LIA
open Formula Formula.RefEnvironmentMachine Formula.BoundedEnvironmentFamily
open ExplicitSlotSemantics
open SignedReferenceSubstitution
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

private theorem modulus_le_power (m : Nat) : m ≤ 2^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; have := Nat.two_pow_pos m; omega

def disj {a b : Nat} (vars : Fin v ≃ V)
    (F G : Certified (n := n) order vars a b) : Certified (n := n) order vars a b where
  family := Formula.DescriptorFamily.binary 1 F.family G.family
  root_exponent s := F.root_exponent s
  depth := F.depth+G.depth+1
  budget := fun N => 1+F.budget N+G.budget N
  polynomial := Arithmetic.PolyBound.add
    (Arithmetic.PolyBound.one_add F.polynomial) G.polynomial
  depth_le s := by
    change (ThresholdCircuit.or2 (F.family.source s) (G.family.source s)).depth ≤ _
    apply (ThresholdCircuit.depth_or2_le _ _).trans
    have hf := F.depth_le s
    have hg := G.depth_le s
    omega
  size_le s := by
    change (ThresholdCircuit.or2 (F.family.source s) (G.family.source s)).size ≤ _
    rw [ThresholdCircuit.size_or2]
    have hf := F.size_le s
    have hg := G.size_le s
    omega

def conjunction {a b : Nat} (vars : Fin v ≃ V) :
    List (Certified (n := n) order vars a b) → Certified (n := n) order vars a b
  | [] => constant order vars a b true
  | F :: Fs => conj order vars a b F (conjunction vars Fs)

def disjunction {a b : Nat} (vars : Fin v ≃ V) :
    List (Certified (n := n) order vars a b) → Certified (n := n) order vars a b
  | [] => constant order vars a b false
  | F :: Fs => disj order vars F (disjunction vars Fs)

@[simp] theorem eval_disj {a b : Nat} (vars : Fin v ≃ V)
    (F G : Certified (n := n) order vars a b) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((disj order vars F G).family.source s).eval bits = true ↔
      (F.family.source s).eval bits = true ∨ (G.family.source s).eval bits = true := by
  change (ThresholdCircuit.or2 (F.family.source s) (G.family.source s)).eval bits = true ↔ _
  exact ThresholdCircuit.eval_or2 bits _ _

@[simp] theorem eval_conjunction {a b : Nat} (vars : Fin v ≃ V)
    (Fs : List (Certified (n := n) order vars a b)) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((conjunction order vars Fs).family.source s).eval bits = true ↔
      ∀ F ∈ Fs, (F.family.source s).eval bits = true := by
  induction Fs with
  | nil => simp [conjunction,BoundedEnvironmentFamily.constant,
      Formula.DescriptorFamily.constant,ThresholdCircuit.eval]
  | cons F Fs ih =>
      change (ThresholdCircuit.and2 (F.family.source s)
        ((conjunction order vars Fs).family.source s)).eval bits = true ↔ _
      rw [ThresholdCircuit.eval_and2,ih]
      simp only [List.mem_cons]
      aesop

@[simp] theorem eval_disjunction {a b : Nat} (vars : Fin v ≃ V)
    (Fs : List (Certified (n := n) order vars a b)) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((disjunction order vars Fs).family.source s).eval bits = true ↔
      ∃ F ∈ Fs, (F.family.source s).eval bits = true := by
  induction Fs with
  | nil => simp [disjunction,BoundedEnvironmentFamily.constant,
      Formula.DescriptorFamily.constant,ThresholdCircuit.eval]
  | cons F Fs ih =>
      rw [disjunction,eval_disj,ih]
      simp only [List.mem_cons]
      aesop

/-- One residue-vector branch.  Every reference test is an actual selected-bit
substitution into the signed fixed-modulus circuit. -/
def branch {a b : Nat} (vars : Fin v ≃ V) (c : Congruence V)
    (r : Fin v → Fin c.modulus) : Certified (n := n) order vars a b :=
  BoundedEnvironmentFamily.conj order vars a b
    (constant order vars a b (decide ((c.rename vars.symm).eval (fun i => (r i : Nat)))))
    (conjunction order vars (List.ofFn (fun i : Fin v =>
      SignedReferenceFamily.certified order vars (vars i) a b c.modulus
        c.modulus (r i) c.positive)))

/-- Finite disjunction over all residue vectors modulo the fixed modulus. -/
def family {a b : Nat} (vars : Fin v ≃ V) (c : Congruence V) :
    Certified (n := n) order vars a b :=
  disjunction order vars (List.ofFn (fun j : Fin (Fintype.card (Fin v → Fin c.modulus)) =>
    branch order vars c ((Fintype.equivFin (Fin v → Fin c.modulus)).symm j)))

private theorem eval_branch {a b : Nat} (vars : Fin v ≃ V) (c : Congruence V)
    (r : Fin v → Fin c.modulus) (s : Env σ n V)
    (x : FixedInput σ n (Layout.capacity s.level))
    (hx : IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n s.level) → Bool)
    (hr : Layout.Represents order x bits) :
    ((branch (a := a) (b := b) order vars c r).family.source s).eval bits = true ↔
      (c.rename vars.symm).eval (fun i => (r i : Nat)) ∧
      ∀ i, refInt x (s.value (vars i)) % (c.modulus : Int) = (r i : Nat) := by
  unfold branch
  change (ThresholdCircuit.and2 _ _).eval bits = true ↔ _
  rw [ThresholdCircuit.eval_and2]
  change (decide ((c.rename vars.symm).eval (fun i => (r i : Nat))) = true ∧
      ((conjunction order vars (List.ofFn (fun i : Fin v =>
        SignedReferenceFamily.certified order vars (vars i) a b c.modulus
          c.modulus (r i) c.positive))).family.source s).eval bits = true) ↔ _
  rw [decide_eq_true_eq,eval_conjunction]
  apply and_congr Iff.rfl
  constructor
  · intro h i
    have hi := h (SignedReferenceFamily.certified order vars (vars i) a b c.modulus
      c.modulus (r i) c.positive) (by simp)
    have hcorr := SignedReferenceSubstitution.source_correct_refInt order
      c.modulus c.modulus (r i) c.positive (modulus_le_power c.modulus)
      s (vars i) x hx bits hr
    have hcert :
        ((SignedReferenceFamily.certified order vars (vars i) a b c.modulus
          c.modulus (r i) c.positive).family.source s).eval bits = true ↔
        refInt x (s.value (vars i)) % (c.modulus : Int) =
          ((r i : Nat) : Int) % (c.modulus : Int) := by
      simpa [SignedReferenceFamily.certified,SignedReferenceFamily.family] using hcorr
    have hi' := hcert.mp hi
    rwa [Int.emod_eq_of_lt (a := ((r i : Nat) : Int)) (by omega)
      (by exact_mod_cast (r i).isLt)] at hi'
  · intro h F hF
    simp only [List.mem_ofFn] at hF
    obtain ⟨i,rfl⟩ := hF
    have hcorr := SignedReferenceSubstitution.source_correct_refInt order
      c.modulus c.modulus (r i) c.positive (modulus_le_power c.modulus)
      s (vars i) x hx bits hr
    have hcert :
        ((SignedReferenceFamily.certified order vars (vars i) a b c.modulus
          c.modulus (r i) c.positive).family.source s).eval bits = true ↔
        refInt x (s.value (vars i)) % (c.modulus : Int) =
          ((r i : Nat) : Int) % (c.modulus : Int) := by
      simpa [SignedReferenceFamily.certified,SignedReferenceFamily.family] using hcorr
    apply hcert.mpr
    rw [Int.emod_eq_of_lt (a := ((r i : Nat) : Int)) (by omega)
      (by exact_mod_cast (r i).isLt)]
    simpa only using h i

/-- Exact semantics of the actual finite residue-vector descriptor family. -/
theorem family_correct {a b : Nat} (vars : Fin v ≃ V) (c : Congruence V)
    (s : Env σ n V) (x : FixedInput σ n (Layout.capacity s.level))
    (hx : IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n s.level) → Bool)
    (hr : Layout.Represents order x bits) :
    ((family (a := a) (b := b) order vars c).family.source s).eval bits = true ↔
      c.eval (fun z => refInt x (s.value z)) := by
  let ν : Fin v → Int := fun i => refInt x (s.value (vars i))
  rw [family,eval_disjunction]
  simp only [List.mem_ofFn, exists_exists_eq_and]
  constructor
  · rintro ⟨j,hj⟩
    let r := (Fintype.equivFin (Fin v → Fin c.modulus)).symm j
    have hb := (eval_branch (a := a) (b := b) order vars c r s x hx bits hr).mp hj
    have hc : (c.rename vars.symm).eval ν := by
      apply ((c.rename vars.symm).eval_iff_of_modEq ν (fun i => (r i : Nat)) ?_).mpr hb.1
      intro i
      rw [Int.emod_eq_of_lt (a := ((r i : Nat) : Int)) (by omega)
        (by exact_mod_cast (r i).isLt)]
      exact hb.2 i
    simpa [ν] using hc
  · intro hc
    have hc' : (c.rename vars.symm).eval ν := by simpa [ν] using hc
    have hm : (0 : Int) < c.modulus := by exact_mod_cast c.positive
    let r : Fin v → Fin c.modulus := fun i =>
      ⟨(ν i % (c.modulus : Int)).toNat, by
        have h₀ := Int.emod_nonneg (ν i) (ne_of_gt hm)
        have h₁ := Int.emod_lt_of_pos (ν i) hm
        omega⟩
    refine ⟨(Fintype.equivFin (Fin v → Fin c.modulus)) r, ?_⟩
    rw [Equiv.symm_apply_apply]
    apply (eval_branch (a := a) (b := b) order vars c r s x hx bits hr).mpr
    have hres : ∀ i, ν i % (c.modulus : Int) = (r i : Nat) := by
      intro i
      dsimp [r]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hm))]
    constructor
    · apply ((c.rename vars.symm).eval_iff_of_modEq ν (fun i => (r i : Nat)) ?_).mp hc'
      intro i
      rw [Int.emod_eq_of_lt (a := ((r i : Nat) : Int)) (by omega)
        (by exact_mod_cast (r i).isLt)]
      exact hres i
    · exact hres

/-- The concrete congruence-leaf package consumed by the complete LIA atom
transport. -/
def leaves (a b : Nat) : AtomTransport.CongruenceLeaves order n a b where
  family vars c := family (a := a) (b := b) order vars c
  correct vars c s x hx bits hr := family_correct order vars c s x hx bits hr

end
end RV.Extensions.UniformTC0.Routes.LIA.AffineCongruenceFamily
