module

public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.GateGadgets

@[expose] public section

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

lemma abs_sub_abs_le_abs_sub_int (u v : Int) :
    |(|u| - |v|)| ≤ |u - v| := by
  simp only [abs_eq_max_neg]
  omega

theorem foldAbs_nonexpansive (as : List Int) (x y : Int) :
    |foldAbs as x - foldAbs as y| ≤ |x - y| := by
  induction as generalizing x y with
  | nil => simp [foldAbs]
  | cons a as ih =>
      have hstep :
          |foldAbs (a :: as) x - foldAbs (a :: as) y|
            = |(foldAbs as |x - a|) - (foldAbs as |y - a|)| := by
        simp [foldAbs]
      rw [hstep]
      calc
        |(foldAbs as |x - a|) - (foldAbs as |y - a|)|
            ≤ |(|x - a| - |y - a|)| :=
          ih |x - a| |y - a|
        _ ≤ |x - y| := by
          have h := abs_sub_abs_le_abs_sub_int (x - a) (y - a)
          have hsub : (x - a) - (y - a) = x - y := by ring
          simpa [hsub] using h

lemma abs_emod_two_eq_one_of_odd_sub_even {u a : Int}
    (hu : u % 2 = 1) (ha : a % 2 = 0) :
    |u - a| % 2 = 1 := by
  by_cases h : 0 ≤ u - a
  · rw [abs_of_nonneg h]
    omega
  · have h' : u - a ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h']
    omega

theorem foldAbs_parity_odd : ∀ (as : List Int) (x : Int),
    x % 2 = 1 → (∀ a ∈ as, a % 2 = 0) → foldAbs as x % 2 = 1
  | [], x, hx, _ => by
      simpa [foldAbs] using hx
  | a :: as, x, hx, has => by
      have ha : a % 2 = 0 := has a (by simp)
      have has' : ∀ b ∈ as, b % 2 = 0 := by
        intro b hb
        exact has b (by simp [hb])
      have hx' : |x - a| % 2 = 1 :=
        abs_emod_two_eq_one_of_odd_sub_even hx ha
      have hrec := foldAbs_parity_odd as |x - a| hx' has'
      simpa [foldAbs] using hrec

lemma abs_emod_two_eq_zero_of_odd_sub_odd {u v : Int}
    (hu : u % 2 = 1) (hv : v % 2 = 1) :
    |u - v| % 2 = 0 := by
  by_cases h : 0 ≤ u - v
  · rw [abs_of_nonneg h]
    omega
  · have h' : u - v ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h']
    omega

theorem foldAbs_close_even (as : List Int) (x y : Int)
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (has : ∀ a ∈ as, a % 2 = 0)
    (hxy : |x - y| ≤ 2) :
    |foldAbs as x - foldAbs as y| = 0 ∨
      |foldAbs as x - foldAbs as y| = 2 := by
  have hpar : |foldAbs as x - foldAbs as y| % 2 = 0 :=
    abs_emod_two_eq_zero_of_odd_sub_odd
      (foldAbs_parity_odd as x hx has)
      (foldAbs_parity_odd as y hy has)
  have hnonexp : |foldAbs as x - foldAbs as y| ≤ |x - y| :=
    foldAbs_nonexpansive as x y
  have hle : |foldAbs as x - foldAbs as y| ≤ 2 := le_trans hnonexp hxy
  have hge : 0 ≤ |foldAbs as x - foldAbs as y| := abs_nonneg _
  have hcases :
      |foldAbs as x - foldAbs as y| = 0 ∨
        |foldAbs as x - foldAbs as y| = 1 ∨
          |foldAbs as x - foldAbs as y| = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · exact Or.inl h0
  · exfalso
    rw [h1] at hpar
    norm_num at hpar
  · exact Or.inr h2

lemma foldAbs_append (as bs : List Int) (x : Int) :
    foldAbs (as ++ bs) x = foldAbs bs (foldAbs as x) := by
  simp [foldAbs, List.foldl_append]

theorem foldAbs_append_eq (as bs : List Int) (x y : Int)
    (h : foldAbs as x = foldAbs as y) :
    foldAbs (as ++ bs) x = foldAbs (as ++ bs) y := by
  calc
    foldAbs (as ++ bs) x = foldAbs bs (foldAbs as x) :=
      foldAbs_append as bs x
    _ = foldAbs bs (foldAbs as y) := by rw [h]
    _ = foldAbs (as ++ bs) y := by rw [foldAbs_append]

end RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra
