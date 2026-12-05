module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapInterleaved
public import Extensions.UniformTC0.Routes.Formula.WordOperations

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionWordCapacity
open RV.Extensions Structured
open RV.Extensions.UniformTC0.Layout.AdditionSpec
noncomputable section

/-- Fixed affine exponent selected from two polynomial width certificates. -/
def exponentOffset (c e : Nat) := Nat.log 2 (c+1)+1+e
def exponentSlope (_c e : Nat) := e

theorem coefficient_le_power (c : Nat) :
    c+1 ≤ 2^(Nat.log 2 (c+1)+1) := by
  exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (b:=2) (by omega) (c+1))

theorem capacity_succ_le (level : Nat) :
    2^level+1 ≤ 2^(level+1) := by
  rw [pow_succ]
  have hp : 0 < 2^level := pow_pos (by omega) _
  omega

/-- Two polynomial bounds at `2^level`, plus one carry column, fit in one
formula-fixed affine power of two. -/
theorem pair_le_power {f g : Nat → Nat} (cf kf cg kg : Nat)
    (hf : ∀ N, f N ≤ cf*(N+1)^kf) (hg : ∀ N, g N ≤ cg*(N+1)^kg)
    (level x y : Nat) (hx : x ≤ f (2^level)) (hy : y ≤ g (2^level)) :
    columns x y ≤ 2^(exponentOffset (cf+cg+1) (kf+kg) +
      exponentSlope (cf+cg+1) (kf+kg)*level) := by
  let N := 2^level
  let e := kf+kg
  let c := cf+cg+1
  have hbase : 1 ≤ N+1 := Nat.succ_le_succ (Nat.zero_le N)
  have hpf : (N+1)^kf ≤ (N+1)^e := by
    rw [show e=kf+kg by rfl,pow_add]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hpg : (N+1)^kg ≤ (N+1)^e := by
    rw [show e=kg+kf by simp [e,Nat.add_comm],pow_add]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hxy : x+y+1 ≤ c*(N+1)^e := by
    have h1 := (hx.trans (hf N))
    have h2 := (hy.trans (hg N))
    have hp : 1 ≤ (N+1)^e := one_le_pow₀ hbase
    dsimp [c]
    nlinarith
  have hc := coefficient_le_power c
  have hn := capacity_succ_le level
  have hne : (N+1)^e ≤ 2^((level+1)*e) := by
    have := Nat.pow_le_pow_left hn e
    simpa [N,←pow_mul] using this
  calc
    columns x y ≤ x+y+1 := by simp [columns]
    _ ≤ c*(N+1)^e := hxy
    _ ≤ (c+1)*(N+1)^e := by gcongr <;> omega
    _ ≤ 2^(Nat.log 2 (c+1)+1) * 2^((level+1)*e) := Nat.mul_le_mul hc hne
    _ = 2^(exponentOffset c e + exponentSlope c e*level) := by
      rw [←pow_add]
      congr 1
      unfold exponentOffset exponentSlope
      ring

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionWordCapacity
