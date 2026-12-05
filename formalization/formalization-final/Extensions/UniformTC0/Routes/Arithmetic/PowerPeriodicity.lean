module

public import Extensions.UniformTC0.Routes.Arithmetic.PowerWeightPredicates
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.PowerWeightPredicates

theorem exists_power_cycle (m : Nat) (hm : 0 < m) :
    ∃ a p : Nat, 0 < p ∧
      ∀ i : Nat, (2 ^ (a + i + p)) % m = (2 ^ (a + i)) % m := by
  let f : Nat → Fin m := fun i => ⟨2 ^ i % m, Nat.mod_lt _ hm⟩
  obtain ⟨x, y, hxy, hfy⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hxy_mod : (2 ^ x) % m = (2 ^ y) % m := by
    simpa [f] using congrArg (fun z : Fin m => z.val) hfy
  have shift {u v : Nat} (h : (2 ^ u) % m = (2 ^ v) % m) :
      ∀ i : Nat, (2 ^ (v + i)) % m = (2 ^ (u + i)) % m := by
    intro i
    calc
      (2 ^ (v + i)) % m = ((2 ^ v) * (2 ^ i)) % m := by
        rw [pow_add]
      _ = (((2 ^ v) % m) * ((2 ^ i) % m)) % m := by
        conv_lhs => rw [Nat.mul_mod]
      _ = (((2 ^ u) % m) * ((2 ^ i) % m)) % m := by
        rw [h]
      _ = ((2 ^ u) * (2 ^ i)) % m := by
        conv_lhs => rw [← Nat.mul_mod]
      _ = (2 ^ (u + i)) % m := by
        rw [pow_add]
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · refine ⟨x, y - x, Nat.sub_pos_of_lt hlt, ?_⟩
    intro i
    have harg : x + i + (y - x) = y + i := by omega
    rw [harg]
    exact shift hxy_mod i
  · refine ⟨y, x - y, Nat.sub_pos_of_lt hlt, ?_⟩
    intro i
    have harg : y + i + (x - y) = x + i := by omega
    rw [harg]
    exact shift hxy_mod.symm i

theorem power_cycle_remainder (m a p : Nat) (hp : 0 < p)
    (hc : ∀ i : Nat, (2 ^ (a + i + p)) % m = (2 ^ (a + i)) % m)
    (j : Nat) :
    (2 ^ (a + j)) % m = (2 ^ (a + (j % p))) % m := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n < p
      · rw [Nat.mod_eq_of_lt hn]
      · have hpn : p ≤ n := by omega
        have hlt : n - p < n := by omega
        have hcycle : (2 ^ (a + n)) % m = (2 ^ (a + (n - p))) % m := by
          have h := hc (n - p)
          have harg : a + (n - p) + p = a + n := by omega
          rw [harg] at h
          exact h
        have hrec := ih (n - p) hlt
        have hmod : (n - p) % p = n % p := by
          calc
            (n - p) % p = ((n - p) + p) % p := by
              rw [Nat.add_mod, Nat.mod_self, Nat.add_zero]
              exact (Nat.mod_eq_of_lt (Nat.mod_lt (n - p) hp)).symm
            _ = n % p := by
              rw [show (n - p) + p = n by omega]
        calc
          (2 ^ (a + n)) % m = (2 ^ (a + (n - p))) % m := hcycle
          _ = (2 ^ (a + (n - p) % p)) % m := hrec
          _ = (2 ^ (a + n % p)) % m := by rw [hmod]

end RV.Extensions.UniformTC0.Routes.Arithmetic.PowerWeightPredicates
