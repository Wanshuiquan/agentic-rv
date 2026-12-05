module

public import Extensions.UniformTC0.Routes.Arithmetic.ComparisonFamily
public import Extensions.UniformTC0.Routes.Composition.Depth

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

noncomputable section

/-- Logical level of a gate in the six-layer unsigned-comparison DAG. -/
def level (w : Nat) (gate : Nat) : Nat :=
  if gate < 2*w then 0
  else if gate < 4*w then 1
  else if gate < 6*w then 2
  else if gate < 7*w then 3
  else if gate < 8*w then 4
  else 5

theorem level_le_five (w gate : Nat) : level w gate ≤ 5 := by
  by_cases h2 : gate < 2*w
  · simp [level, h2]
  by_cases h4 : gate < 4*w
  · simp [level, h2, h4]
  by_cases h6 : gate < 6*w
  · simp [level, h2, h4, h6]
  by_cases h7 : gate < 7*w
  · simp [level, h2, h4, h6, h7]
  by_cases h8 : gate < 8*w <;> simp [level, h2, h4, h6, h7, h8]

@[simp] theorem level_of_lt_two {w gate : Nat} (h : gate < 2*w) :
    level w gate = 0 := by simp [level, h]

@[simp] theorem level_of_two_four {w gate : Nat}
    (h0 : 2*w ≤ gate) (h1 : gate < 4*w) : level w gate = 1 := by
  simp [level, Nat.not_lt.mpr h0, h1]

@[simp] theorem level_of_four_six {w gate : Nat}
    (h0 : 4*w ≤ gate) (h1 : gate < 6*w) : level w gate = 2 := by
  simp [level, show ¬gate < 2*w by omega, Nat.not_lt.mpr h0, h1]

@[simp] theorem level_of_six_seven {w gate : Nat}
    (h0 : 6*w ≤ gate) (h1 : gate < 7*w) : level w gate = 3 := by
  simp [level, show ¬gate < 2*w by omega, show ¬gate < 4*w by omega,
    Nat.not_lt.mpr h0, h1]

@[simp] theorem level_of_seven_eight {w gate : Nat}
    (h0 : 7*w ≤ gate) (h1 : gate < 8*w) : level w gate = 4 := by
  simp [level, show ¬gate < 2*w by omega, show ¬gate < 4*w by omega,
    show ¬gate < 6*w by omega, Nat.not_lt.mpr h0, h1]

@[simp] theorem level_of_eight_le {w gate : Nat} (h : 8*w ≤ gate) :
    level w gate = 5 := by
  simp [level, show ¬gate < 2*w by omega, show ¬gate < 4*w by omega,
    show ¬gate < 6*w by omega, show ¬gate < 7*w by omega,
    Nat.not_lt.mpr h]

/-- Every direct wire descends one of the explicit comparison layers. -/
theorem connected_level_lt {w parent child : Nat}
    (h : connected w parent child) :
    level w child < level w parent := by
  rcases h with h | h | h | h | h | h | h
  · rcases h with ⟨hp0, hp1, rfl⟩
    rw [level_of_two_four hp0 (by omega), level_of_lt_two (by omega)]
    omega
  · rcases h with ⟨hp0, hp1, rfl⟩
    rw [level_of_two_four (by omega) hp1, level_of_lt_two (by omega)]
    omega
  · rcases h with ⟨hp0, hp1, hc⟩
    rcases hc with rfl | rfl
    · rw [level_of_four_six hp0 (by omega), level_of_two_four (by omega) (by omega)]
      omega
    · rw [level_of_four_six hp0 (by omega), level_of_two_four (by omega) (by omega)]
      omega
  · rcases h with ⟨hp0, hp1, hc⟩
    rcases hc with rfl | rfl
    · rw [level_of_four_six (by omega) hp1, level_of_lt_two (by omega)]
      omega
    · rw [level_of_four_six (by omega) hp1, level_of_lt_two (by omega)]
      omega
  · rcases h with ⟨hp0, hp1, hc⟩
    rcases hc with rfl | rfl
    · rw [level_of_six_seven hp0 hp1, level_of_four_six (by omega) (by omega)]
      omega
    · rw [level_of_six_seven hp0 hp1, level_of_four_six (by omega) (by omega)]
      omega
  · rcases h with ⟨hp0, hp1, hc⟩
    rw [level_of_seven_eight hp0 hp1]
    rcases hc with rfl | rfl | ⟨hc0, hc1, horder⟩
    · rw [level_of_two_four (by omega) (by omega)]
      omega
    · rw [level_of_lt_two (by omega)]
      omega
    · rw [level_of_six_seven hc0 hc1]
      omega
  · rcases h with ⟨rfl, hc0, hc1⟩
    rw [level_of_eight_le (le_refl _), level_of_seven_eight hc0 hc1]
    omega

/-- A path consumes at least one logical level at each edge. -/
theorem edgePath_length_le_level {w length : Nat}
    {parent child : Fin (gateCount w)}
    (path : (circuit w).EdgePath length parent child) :
    length ≤ level w parent.val := by
  induction length generalizing parent child with
  | zero => omega
  | succ length ih =>
      obtain ⟨middle, hedge, rest⟩ :=
        RV.Extensions.UniformTC0.Routes.Composition.edgePath_succ_inv _ path
      have hconnected : connected w parent.val middle.val :=
        (circuit_edge_iff w parent middle).mp hedge
      have hlevel := connected_level_lt hconnected
      have hrest := ih rest
      omega

/-- The unsigned comparison circuit has at most five edges on every path,
independently of the bit width. -/
theorem circuit_depthAtMost (w : Nat) : (circuit w).DepthAtMost 5 := by
  intro parent child path
  have hlength := edgePath_length_le_level path
  have hlevel := level_le_five w parent.val
  omega

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison
