module

public import Extensions.TC0Investigation.TypedResearch20261126.Gates.Normalized
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.BitProjection

@[expose] public section

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Gates

open RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

variable {Atom : Type u}

/-- Formula compilation with exactly two completed rationals at each node. -/
def compile (valuation : Atom → Bool) : BoolFormula Atom → Int → List Int
  | .lit a, w => pushWord w (valuation a)
  | .and lhs rhs, w => compile valuation lhs w ++ compile valuation rhs (4*w) ++ andWord w
  | .or lhs rhs, w => compile valuation lhs w ++ compile valuation rhs (4*w) ++ orWord w

theorem typedFold_compile (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w r : Int) (hr : 5 ≤ r) (hrw : r ≤ w-5) (k : Nat) :
    typedFold (compile valuation φ w) (false,r,k) =
      (false,r+(if φ.eval valuation then 2*w else 0),k+2*φ.size) := by
  induction φ generalizing w r k with
  | lit a =>
      change typedFold (pushWord w (valuation a)) (false,r,k) =
        (false,r+(if valuation a then 2*w else 0),k+2)
      exact typedFold_pushWord w r hr hrw (valuation a) k
  | and lhs rhs ihL ihR =>
      let b := lhs.eval valuation
      let c := rhs.eval valuation
      have hx0 : 5 ≤ r+(if b then 2*w else 0) := by cases b <;> simp <;> omega
      have hx4 : r+(if b then 2*w else 0) ≤ 4*w-5 := by cases b <;> simp <;> omega
      rw [compile, typedFold_append, typedFold_append, ihL w r hr hrw k,
        ihR (4*w) (r+(if b then 2*w else 0)) hx0 hx4 (k+2*lhs.size)]
      rw [show (2:Int)*(4*w)=8*w by ring]
      simpa [BoolFormula.eval,BoolFormula.size,b,c,Nat.mul_add,Nat.add_assoc,
        Nat.add_comm,Nat.add_left_comm] using
        typedFold_andWord w r hr hrw b c (k+2*lhs.size+2*rhs.size)
  | or lhs rhs ihL ihR =>
      let b := lhs.eval valuation
      let c := rhs.eval valuation
      have hx0 : 5 ≤ r+(if b then 2*w else 0) := by cases b <;> simp <;> omega
      have hx4 : r+(if b then 2*w else 0) ≤ 4*w-5 := by cases b <;> simp <;> omega
      rw [compile, typedFold_append, typedFold_append, ihL w r hr hrw k,
        ihR (4*w) (r+(if b then 2*w else 0)) hx0 hx4 (k+2*lhs.size)]
      rw [show (2:Int)*(4*w)=8*w by ring]
      simpa [BoolFormula.eval,BoolFormula.size,b,c,Nat.mul_add,Nat.add_assoc,
        Nat.add_comm,Nat.add_left_comm] using
        typedFold_orWord w r hr hrw b c (k+2*lhs.size+2*rhs.size)

theorem typedSafeFold_compile (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w r : Int) (hr : 5 ≤ r) (hrw : r ≤ w-5) (heven : w%2=0) (k : Nat) :
    typedSafeFold (false,r,k) (compile valuation φ w) := by
  induction φ generalizing w r k with
  | lit a => exact typedSafeFold_pushWord w r hr hrw heven (valuation a) k
  | and lhs rhs ihL ihR =>
      let b := lhs.eval valuation
      let c := rhs.eval valuation
      have hx0 : 5 ≤ r+(if b then 2*w else 0) := by cases b <;> simp <;> omega
      have hx4 : r+(if b then 2*w else 0) ≤ 4*w-5 := by cases b <;> simp <;> omega
      have he4 : (4*w)%2=0 := by omega
      rw [compile,typedSafeFold_append,typedSafeFold_append]
      refine ⟨⟨ihL w r hr hrw heven k, ?_⟩, ?_⟩
      · rw [typedFold_compile valuation lhs w r hr hrw k]
        exact ihR (4*w) _ hx0 hx4 he4 _
      · rw [typedFold_append,typedFold_compile valuation lhs w r hr hrw k,
          typedFold_compile valuation rhs (4*w) _ hx0 hx4 _]
        rw [show (2:Int)*(4*w)=8*w by ring]
        exact typedSafeFold_andWord w r hr hrw heven b c _
  | or lhs rhs ihL ihR =>
      let b := lhs.eval valuation
      let c := rhs.eval valuation
      have hx0 : 5 ≤ r+(if b then 2*w else 0) := by cases b <;> simp <;> omega
      have hx4 : r+(if b then 2*w else 0) ≤ 4*w-5 := by cases b <;> simp <;> omega
      have he4 : (4*w)%2=0 := by omega
      rw [compile,typedSafeFold_append,typedSafeFold_append]
      refine ⟨⟨ihL w r hr hrw heven k, ?_⟩, ?_⟩
      · rw [typedFold_compile valuation lhs w r hr hrw k]
        exact ihR (4*w) _ hx0 hx4 he4 _
      · rw [typedFold_append,typedFold_compile valuation lhs w r hr hrw k,
          typedFold_compile valuation rhs (4*w) _ hx0 hx4 _]
        rw [show (2:Int)*(4*w)=8*w by ring]
        exact typedSafeFold_orWord w r hr hrw heven b c _

/-- The weight coefficient; the additive overhead is four per node. -/
def weightCoefficient : BoolFormula Atom → Nat
  | .lit _ => 16
  | .and lhs rhs => weightCoefficient lhs + 4*weightCoefficient rhs + 28
  | .or lhs rhs => weightCoefficient lhs + 4*weightCoefficient rhs + 22

theorem compile_sum (valuation : Atom → Bool) (φ : BoolFormula Atom) (w : Int) :
    (compile valuation φ w).sum = (weightCoefficient φ : Int)*w+4*φ.size := by
  induction φ generalizing w with
  | lit a => cases h : valuation a <;> simp [compile,pushWord,h,weightCoefficient,BoolFormula.size] <;> ring
  | and lhs rhs ihL ihR =>
      simp only [compile,List.sum_append,ihL,ihR,andWord,List.sum_cons,List.sum_nil,
        weightCoefficient,BoolFormula.size,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
  | or lhs rhs ihL ihR =>
      simp only [compile,List.sum_append,ihL,ihR,orWord,List.sum_cons,List.sum_nil,
        weightCoefficient,BoolFormula.size,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring

theorem compile_weights (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w : Int) (hw : 0<w) (heven : w%2=0) :
    ∀ a ∈ compile valuation φ w, 0<a ∧ a%2=0 := by
  induction φ generalizing w with
  | lit a =>
      intro x hx
      cases h : valuation a <;> simp [compile,pushWord,h] at hx
      · rcases hx with rfl | rfl <;> constructor <;> omega
      · rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> omega
  | and lhs rhs ihL ihR =>
      intro a ha
      simp only [compile,List.mem_append] at ha
      rcases ha with (ha|ha)|ha
      · exact ihL w hw heven a ha
      · exact ihR (4*w) (by omega) (by omega) a ha
      · simp only [andWord,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> omega
  | or lhs rhs ihL ihR =>
      intro a ha
      simp only [compile,List.mem_append] at ha
      rcases ha with (ha|ha)|ha
      · exact ihL w hw heven a ha
      · exact ihR (4*w) (by omega) (by omega) a ha
      · simp only [orWord,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> omega

end RV.Extensions.TC0Investigation.TypedResearch20261126.Gates
