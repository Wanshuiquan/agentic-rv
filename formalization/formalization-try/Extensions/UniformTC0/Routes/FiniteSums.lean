module

public import Extensions.UniformTC0.Model.Evaluation

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes

theorem sum_embedding_support {a m : Nat} (e : Fin a → Fin m) (hinj : Function.Injective e)
    (f : Fin m → Nat) (g : Fin a → Nat)
    (hfg : ∀ j, f (e j) = g j)
    (hout : ∀ i, (∀ j, e j ≠ i) → f i = 0) :
    (∑ i, f i) = ∑ j, g j := by
  let s : Finset (Fin m) := Finset.univ.image e
  have hsub : s ⊆ Finset.univ := Finset.subset_univ s
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin m)), i ∉ s → f i = 0 := by
    intro i _ his
    exact hout i (by
      intro j hj
      exact his (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
  have h1 : (∑ i ∈ s, f i) = ∑ i, f i :=
    Finset.sum_subset hsub hzero
  have h2 : (∑ i ∈ s, f i) = ∑ j, g j := by
    dsimp [s]
    have hinj' : ∀ x ∈ (Finset.univ : Finset (Fin a)),
        ∀ y ∈ (Finset.univ : Finset (Fin a)), e x = e y → x = y := by
      intro x _ y _ hxy
      exact hinj hxy
    rw [Finset.sum_image hinj']
    simp [hfg]
  exact h1.symm.trans h2

theorem sum_two_points {m : Nat} (a b : Fin m) (hne : a ≠ b) (v : Fin m → Bool) :
    (∑ i : Fin m, if (i = a ∨ i = b) ∧ v i = true then (1 : Nat) else 0)
      = (if v a then 1 else 0) + (if v b then 1 else 0) := by
  have hsum (x : Fin m) (c : Nat) :
      (∑ i : Fin m, if i = x then c else 0) = c := by
    simpa using
      (Finset.sum_eq_single (s := Finset.univ)
        (f := fun i : Fin m => if i = x then c else 0)
        (a := x)
        (by intro y _ hyx; simp [hyx])
        (by intro hx; exact False.elim (hx (Finset.mem_univ x))))

  have hterm : ∀ i : Fin m,
      (if (i = a ∨ i = b) ∧ v i = true then (1 : Nat) else 0)
        = (if i = a then (if v a then 1 else 0) else 0)
          + (if i = b then (if v b then 1 else 0) else 0) := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp [hne]
    · by_cases hib : i = b
      · subst hib
        simp [hne, hne.symm]
      · simp [hia, hib]

  calc
    (∑ i : Fin m, if (i = a ∨ i = b) ∧ v i = true then (1 : Nat) else 0)
        = (∑ i : Fin m,
            ((if i = a then (if v a then 1 else 0) else 0) +
             (if i = b then (if v b then 1 else 0) else 0))) := by
          exact Finset.sum_congr rfl (by intro i _; exact hterm i)
    _ = (∑ i : Fin m, if i = a then (if v a then 1 else 0) else 0)
          + (∑ i : Fin m, if i = b then (if v b then 1 else 0) else 0) := by
          rw [Finset.sum_add_distrib]
    _ = (if v a then 1 else 0) + (if v b then 1 else 0) := by
          rw [hsum a (if v a then 1 else 0), hsum b (if v b then 1 else 0)]

theorem sum_two_points_family {m k : Nat} (a b : Fin m) (hne : a ≠ b)
    (e : Fin k → Fin m) (hinj : Function.Injective e)
    (ha : ∀ j, e j ≠ a) (hb : ∀ j, e j ≠ b)
    (p : Fin k → Prop) [DecidablePred p] (v : Fin m → Bool) :
    (∑ x : Fin m,
        if ((x = a ∨ x = b) ∨ ∃ j, p j ∧ e j = x) ∧ v x = true
        then (1 : Nat) else 0) =
      (if v a then 1 else 0) + (if v b then 1 else 0) +
        (∑ j : Fin k, if p j ∧ v (e j) = true then (1 : Nat) else 0) := by
  classical
  have hpoint : ∀ x : Fin m,
      (if (((x = a ∨ x = b) ∨ ∃ j : Fin k, p j ∧ e j = x) ∧ v x = true)
          then (1 : Nat) else 0) =
        (if (x = a ∨ x = b) ∧ v x = true then (1 : Nat) else 0) +
          (if (∃ j : Fin k, p j ∧ e j = x) ∧ v x = true then
            (1 : Nat) else 0) := by
    intro x
    by_cases hv : v x = true
    · by_cases hA : x = a ∨ x = b
      · by_cases hB : ∃ j : Fin k, p j ∧ e j = x
        · exfalso
          rcases hB with ⟨j, _hpj, hej⟩
          rcases hA with hxa | hxb
          · exact ha j (hej.trans hxa)
          · exact hb j (hej.trans hxb)
        · simp [hv, hA, hB]
      · by_cases hB : ∃ j : Fin k, p j ∧ e j = x
        · simp [hv, hA, hB]
        · simp [hv, hA, hB]
    · simp [hv]
  have hsplit :
      (∑ x : Fin m,
          if (((x = a ∨ x = b) ∨ ∃ j : Fin k, p j ∧ e j = x) ∧ v x = true)
          then (1 : Nat) else 0) =
        (∑ x : Fin m,
          if (x = a ∨ x = b) ∧ v x = true then (1 : Nat) else 0) +
        (∑ x : Fin m,
          if (∃ j : Fin k, p j ∧ e j = x) ∧ v x = true then
            (1 : Nat) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact hpoint x
  have hleft :
      (∑ x : Fin m, if (x = a ∨ x = b) ∧ v x = true then
        (1 : Nat) else 0) =
        (if v a then 1 else 0) + (if v b then 1 else 0) := by
    simpa using sum_two_points a b hne v
  have hright :
      (∑ x : Fin m, if (∃ j : Fin k, p j ∧ e j = x) ∧ v x = true then
        (1 : Nat) else 0) =
        (∑ j : Fin k, if p j ∧ v (e j) = true then (1 : Nat) else 0) := by
    refine sum_embedding_support e hinj
      (fun x : Fin m =>
        if (∃ j : Fin k, p j ∧ e j = x) ∧ v x = true then (1 : Nat) else 0)
      (fun j : Fin k => if p j ∧ v (e j) = true then (1 : Nat) else 0) ?_ ?_
    · intro j
      have hiff : (∃ j' : Fin k, p j' ∧ e j' = e j) ↔ p j := by
        constructor
        · rintro ⟨j', hpj', hej'⟩
          have hjj' : j' = j := hinj hej'
          simpa [hjj'] using hpj'
        · intro hpj
          exact ⟨j, hpj, rfl⟩
      simp [hiff]
    · intro i hout_i
      have hnone : ¬ ∃ j : Fin k, p j ∧ e j = i := by
        rintro ⟨j, _hpj, hej⟩
        exact hout_i j hej
      simp [hnone]
  calc
    (∑ x : Fin m,
        if (((x = a ∨ x = b) ∨ ∃ j : Fin k, p j ∧ e j = x) ∧ v x = true)
        then (1 : Nat) else 0)
        = (∑ x : Fin m,
            if (x = a ∨ x = b) ∧ v x = true then (1 : Nat) else 0) +
          (∑ x : Fin m,
            if (∃ j : Fin k, p j ∧ e j = x) ∧ v x = true then
              (1 : Nat) else 0) := hsplit
    _ = ((if v a then 1 else 0) + (if v b then 1 else 0)) +
          (∑ x : Fin m,
            if (∃ j : Fin k, p j ∧ e j = x) ∧ v x = true then
              (1 : Nat) else 0) := by rw [hleft]
    _ = ((if v a then 1 else 0) + (if v b then 1 else 0)) +
          (∑ j : Fin k, if p j ∧ v (e j) = true then (1 : Nat) else 0) := by
      rw [hright]

end RV.Extensions.UniformTC0.Routes
