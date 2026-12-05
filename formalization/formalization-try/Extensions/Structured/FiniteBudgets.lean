module

public import Extensions.Structured.Arithmetic.PolynomialFamily

@[expose] public section

namespace RV.Extensions.Structured.Arithmetic.PolyBound

/-- A finite list of polynomially bounded functions has a polynomially bounded
pointwise sum.  The empty list denotes the zero function. -/
theorem listSum (fs : List (Nat → Nat)) (hfs : ∀ f ∈ fs, PolyBound f) :
    PolyBound (fun N => (fs.map (fun f => f N)).sum) := by
  induction fs with
  | nil =>
      simpa using const 0
  | cons f fs ih =>
      have hf : PolyBound f := hfs f (by simp)
      have htail : ∀ g ∈ fs, PolyBound g := by
        intro g hg
        exact hfs g (by simp [hg])
      simpa using add hf (ih htail)

/-- Every member of a list is bounded pointwise by the list's total sum. -/
theorem le_listSum_of_mem {fs : List (Nat → Nat)} {f : Nat → Nat}
    (hf : f ∈ fs) (N : Nat) :
    f N ≤ (fs.map (fun g => g N)).sum := by
  induction fs with
  | nil => simp at hf
  | cons g fs ih =>
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · simp
      · have hle := ih hf
        simp only [List.map_cons, List.sum_cons]
        omega

private theorem finsetSum {ι : Type} (s : Finset ι) (f : ι → Nat → Nat)
    (hf : ∀ i ∈ s, PolyBound (f i)) :
    PolyBound (fun N => ∑ i ∈ s, f i N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using const 0
  | @insert i s hi ih =>
      have hfi : PolyBound (f i) := hf i (by simp)
      have htail : ∀ j ∈ s, PolyBound (f j) := by
        intro j hj
        exact hf j (by simp [hj])
      simpa [Finset.sum_insert hi] using add hfi (ih htail)

/-- A sum indexed by any finite type preserves polynomial boundedness. -/
theorem fintypeSum {ι : Type} [Fintype ι] (f : ι → Nat → Nat)
    (hf : ∀ i, PolyBound (f i)) :
    PolyBound (fun N => ∑ i, f i N) := by
  classical
  simpa using finsetSum Finset.univ f (fun i _ => hf i)

/-- Every summand is pointwise bounded by its finite-type sum. -/
theorem le_fintypeSum {ι : Type} [Fintype ι] (f : ι → Nat → Nat)
    (i : ι) (N : Nat) :
    f i N ≤ ∑ j, f j N := by
  classical
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (f j N)) (Finset.mem_univ i)

end RV.Extensions.Structured.Arithmetic.PolyBound
