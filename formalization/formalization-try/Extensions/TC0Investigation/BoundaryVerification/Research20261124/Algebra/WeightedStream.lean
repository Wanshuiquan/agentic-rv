module

public import Extensions.TC0Investigation.BoundaryVerification.Construction.RunFold
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.Safety

@[expose] public section

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification.Construction
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

def weightRun (a : Int) : Nat := (a / 2 - 1).toNat

/-- A positive even fold instruction becomes a run of ones ending in zero.
These runs need not be individual canonical natural fields. -/
def weightBits (ws : List Int) : List Bool :=
  runEncoding (ws.map weightRun) 0

theorem runWeight_weightRun (a : Int) (hp : 0 < a) (he : a % 2 = 0) :
    runWeight (weightRun a) = a := by
  have hdecomp : 2 * (a / 2) = a := by omega
  have hnonneg : 0 ≤ a / 2 - 1 := by omega
  unfold runWeight weightRun
  rw [Int.toNat_of_nonneg hnonneg]
  omega


theorem oddAbsFold_map_weightRun (ws : List Int) (u : Int)
    (hws : ∀ a ∈ ws, 0 < a ∧ a % 2 = 0) :
    oddAbsFold u (ws.map weightRun) = foldAbs ws u := by
  induction ws generalizing u with
  | nil =>
      simp [oddAbsFold, foldAbs]
  | cons a as ih =>
      have ha : 0 < a ∧ a % 2 = 0 := hws a (by simp)
      have htail : ∀ b ∈ as, 0 < b ∧ b % 2 = 0 := by
        intro b hb
        exact hws b (by simp [hb])
      have hr : runWeight (weightRun a) = a :=
        runWeight_weightRun a ha.1 ha.2
      simp only [List.map_cons, oddAbsFold, oddAbsStep, foldAbs, List.foldl_cons]
      rw [hr]
      simpa [oddAbsFold, foldAbs] using ih (|u - a|) htail


theorem oddNoBad_map_weightRun_iff (ws : List Int) (u : Int)
    (hws : ∀ a ∈ ws, 0 < a ∧ a % 2 = 0) :
    OddNoBad u (ws.map weightRun) ↔ noBadFold u ws := by
  induction ws generalizing u with
  | nil =>
      simp [OddNoBad, noBadFold]
  | cons a as ih =>
      have ha : 0 < a ∧ a % 2 = 0 := hws a (by simp)
      have htail : ∀ b ∈ as, 0 < b ∧ b % 2 = 0 := by
        intro b hb
        exact hws b (by simp [hb])
      have hr : runWeight (weightRun a) = a :=
        runWeight_weightRun a ha.1 ha.2
      simp only [List.map_cons, OddNoBad, oddAbsStep, noBadFold]
      rw [hr]
      constructor
      · intro h
        exact ⟨h.1, (ih (u := |u - a|) htail).1 h.2⟩
      · intro h
        exact ⟨h.1, (ih (u := |u - a|) htail).2 h.2⟩


theorem sum_map_weightRun_succ (ws : List Int)
    (hws : ∀ a ∈ ws, 0 < a ∧ a % 2 = 0) :
    2 * ((ws.map (fun a => weightRun a + 1)).sum : Int) = ws.sum := by
  induction ws with
  | nil =>
      simp
  | cons a as ih =>
      have ha : 0 < a ∧ a % 2 = 0 := hws a (by simp)
      have htail : ∀ b ∈ as, 0 < b ∧ b % 2 = 0 := by
        intro b hb
        exact hws b (by simp [hb])
      have hr : runWeight (weightRun a) = a :=
        runWeight_weightRun a ha.1 ha.2
      have hr' : 2 * ((weightRun a : Int) + 1) = a := by
        simpa [runWeight] using hr
      have hih :
          2 * ((as.map (fun a => weightRun a + 1)).sum : Int) = as.sum :=
        ih htail
      simp only [List.map_cons, List.sum_cons]
      simp only [Nat.cast_add, Nat.cast_one]
      omega


theorem weightBits_append (xs ys : List Int) :
    weightBits (xs ++ ys) = weightBits xs ++ weightBits ys := by
  simp [weightBits, runEncoding, List.map_append, List.flatMap_append]

theorem weightBits_length_twice (ws : List Int)
    (hws : ∀ a ∈ ws, 0 < a ∧ a % 2 = 0) :
    2 * ((weightBits ws).length : Int) = ws.sum := by
  have hlen : (weightBits ws).length =
      (ws.map (fun a => weightRun a + 1)).sum := by
    clear hws
    induction ws with
    | nil => simp [weightBits, runEncoding]
    | cons a rest ih =>
        simp only [weightBits, runEncoding, List.map_cons, List.flatMap_cons,
          List.replicate_zero, List.append_nil, List.length_append,
          List.length_replicate, List.length_singleton, List.sum_cons] at *
        omega
  rw [hlen]
  exact sum_map_weightRun_succ ws hws

theorem weightBits_fields_iff (ws : List Int)
    (hws : ∀ a ∈ ws, 0 < a ∧ a % 2 = 0) :
    (∃ xs : List Nat, weightBits ws = xs.flatMap encodeNat) ↔
      foldAbs ws 1 = 1 ∧ noBadFold 1 ws := by
  unfold weightBits
  rw [runEncoding_fields_iff_runFold,
    oddAbsFold_map_weightRun ws 1 hws, oddNoBad_map_weightRun_iff ws 1 hws]
  norm_num

theorem weightBits_boundary_iff (ws : List Int)
    (hws : ∀ a ∈ ws, 0 < a ∧ a % 2 = 0) :
    NatStreamBoundary (weightBits ws) (weightBits ws).length ↔
      foldAbs ws 1 = 1 ∧ noBadFold 1 ws := by
  rw [natStreamBoundary_iff_take]
  simp only [le_refl, List.take_length, true_and]
  exact weightBits_fields_iff ws hws

end RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra
