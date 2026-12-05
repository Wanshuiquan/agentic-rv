module

public import Extensions.UniformTC0.LIA.FiniteSyntax
public import Extensions.UniformTC0.LIA.SamplingBoundary
public import Extensions.UniformTC0.LIA.Symbolic.ScaledSubstitution

@[expose] public section

/-!
# Finite scaled candidate templates

A template packages the active-domain parameters, a positive scale, an affine
numerator, and the arithmetic residue guard under which that numerator denotes
an integer candidate.  It is the symbolic form consumed by one-step RQC.
-/

namespace RV.Extensions.UniformTC0.LIA

noncomputable section

variable (σ : Vocabulary) (V : Type u)

structure ScaledTemplate where
  arity : Nat
  scale : Nat
  positive : 0 < scale
  numerator : Affine (Fin arity ⊕ V)
  guard : EmbeddedFormula σ (Fin arity ⊕ V)
  guardOnlyAdom : guard.OnlyAdom
  guardDivisible : ∀ (M : IntEventDatabase σ) (ν : Fin arity ⊕ V → Int),
    EmbeddedFormula.sat M ν guard → (scale : Int) ∣ numerator.eval ν

namespace ScaledTemplate

variable {σ V}

/-- Lift the free variables of a matrix past a template's active-domain
parameters while preserving its distinguished variable. -/
def liftBody (T : ScaledTemplate σ V)
    (body : EmbeddedFormula σ (Option V)) :
    EmbeddedFormula σ (Option (Fin T.arity ⊕ V)) :=
  body.rename (Option.map Sum.inr)

/-- Test one scaled candidate after choosing all of its active-domain
parameters. -/
def matrix (T : ScaledTemplate σ V)
    (body : EmbeddedFormula σ (Option V)) :
    EmbeddedFormula σ (Fin T.arity ⊕ V) :=
  .conj T.guard
    (ScaledSubstitution.instantiateBound T.scale T.positive T.numerator
      (T.liftBody body))

/-- Close a candidate template by active-domain quantification only. -/
def compile (T : ScaledTemplate σ V)
    (body : EmbeddedFormula σ (Option V)) : EmbeddedFormula σ V :=
  EmbeddedFormula.bindMany T.arity (T.matrix body)

theorem liftBody_onlyAdom (T : ScaledTemplate σ V)
    {body : EmbeddedFormula σ (Option V)} (hbody : body.OnlyAdom) :
    (T.liftBody body).OnlyAdom :=
  EmbeddedFormula.onlyAdom_rename hbody _

theorem matrix_onlyAdom (T : ScaledTemplate σ V)
    {body : EmbeddedFormula σ (Option V)} (hbody : body.OnlyAdom) :
    (T.matrix body).OnlyAdom :=
  .conj T.guardOnlyAdom
    (ScaledSubstitution.instantiateBound_onlyAdom
      T.scale T.positive T.numerator (T.liftBody_onlyAdom hbody))

theorem compile_onlyAdom (T : ScaledTemplate σ V)
    {body : EmbeddedFormula σ (Option V)} (hbody : body.OnlyAdom) :
    (T.compile body).OnlyAdom :=
  EmbeddedFormula.onlyAdom_bindMany T.arity (T.matrix body)
    (T.matrix_onlyAdom hbody)

theorem matrix_correct (T : ScaledTemplate σ V)
    {body : EmbeddedFormula σ (Option V)} (hbody : body.OnlyAdom)
    (M : IntEventDatabase σ) (ν : V → Int)
    (values : Fin T.arity → Int) (y : Int)
    (hy : (T.scale : Int) * y =
      T.numerator.eval (Sum.elim values ν)) :
    EmbeddedFormula.sat M (Sum.elim values ν) (T.matrix body) ↔
      EmbeddedFormula.sat M (Sum.elim values ν) T.guard ∧
        EmbeddedFormula.sat M (extendInt ν y) body := by
  simp only [matrix, EmbeddedFormula.sat]
  apply and_congr Iff.rfl
  rw [ScaledSubstitution.instantiateBound_correct
    T.scale T.positive T.numerator (T.liftBody_onlyAdom hbody)
    M (Sum.elim values ν) y hy]
  change EmbeddedFormula.sat M (extendInt (Sum.elim values ν) y)
      (body.rename (Option.map Sum.inr)) ↔ _
  rw [EmbeddedFormula.sat_rename]
  have henv :
      (fun x => extendInt (Sum.elim values ν) y (Option.map Sum.inr x)) =
        extendInt ν y := by
    funext x
    cases x <;> rfl
  rw [henv]

theorem compile_correct (T : ScaledTemplate σ V)
    {body : EmbeddedFormula σ (Option V)} (hbody : body.OnlyAdom)
    (M : IntEventDatabase σ) (ν : V → Int) :
    EmbeddedFormula.sat M ν (T.compile body) ↔
      ∃ values : Fin T.arity → Int,
        (∀ i, values i ∈ M.activeDomain) ∧
        EmbeddedFormula.sat M (Sum.elim values ν) T.guard ∧
        ∃ y : Int,
          (T.scale : Int) * y = T.numerator.eval (Sum.elim values ν) ∧
          EmbeddedFormula.sat M (extendInt ν y) body := by
  rw [compile, EmbeddedFormula.sat_bindMany]
  apply exists_congr
  intro values
  apply and_congr Iff.rfl
  constructor
  · intro hmatrix
    have hguard := hmatrix.1
    obtain ⟨y, hy⟩ := T.guardDivisible M (Sum.elim values ν) hguard
    refine ⟨hguard, y, hy.symm, ?_⟩
    exact (T.matrix_correct hbody M ν values y hy.symm).mp hmatrix |>.2
  · rintro ⟨hguard, y, hy, hbodyy⟩
    exact (T.matrix_correct hbody M ν values y hy).mpr ⟨hguard, hbodyy⟩

/-- The always-true guard, used by unconditional residue representatives. -/
def trueGuard {W : Type u} : EmbeddedFormula σ W :=
  .atom (.eq (.const 0) (.const 0))

theorem trueGuard_onlyAdom {W : Type u} :
    (trueGuard (σ := σ) (W := W)).OnlyAdom := .atom _

/-- Guard asserting that an affine numerator has the selected fixed residue. -/
def residueGuard {W : Type u} (d : Nat) (hd : 0 < d)
    (t : Affine W) (r : Nat) : EmbeddedFormula σ W :=
  .atom (.congr { modulus := d, positive := hd, residue := r, term := t })

/-- Add the scaled integer offset `d*j` to a numerator. -/
def addOffset {W : Type u} (d : Nat) (t : Affine W) (j : Int) : Affine W :=
  .add t (.const ((d : Int) * j))

/-- One residue branch for `floor(t/d) + j`. -/
def floorBranch (k : Nat) (d : Nat) (hd : 0 < d)
    (t : Affine (Fin k ⊕ V)) (j : Int) (r : Nat) : ScaledTemplate σ V :=
    { arity := k
      scale := d
      positive := hd
      numerator := addOffset d (.add t (.const (-(r : Int)))) j
      guard := residueGuard d hd t r
      guardOnlyAdom := .atom _
      guardDivisible := by
        intro M ν h
        change (d : Int) ∣ t.eval ν - (r : Int) at h
        change (d : Int) ∣
          (t.eval ν - (r : Int)) + (d : Int) * j
        exact h.add ⟨j, rfl⟩ }

/-- Residue branches for `floor(t/d) + j`.  The branch `r` uses
`d*y = t-r+d*j` and the guard `t ≡ r (mod d)`. -/
def floorAtOffset (k : Nat) (d : Nat) (hd : 0 < d)
    (t : Affine (Fin k ⊕ V)) (j : Int) : List (ScaledTemplate σ V) :=
  (List.range d).map (floorBranch k d hd t j)

/-- One residue branch for `-(t/d) + j`. -/
def negFloorBranch (k : Nat) (d : Nat) (hd : 0 < d)
    (t : Affine (Fin k ⊕ V)) (j : Int) (r : Nat) : ScaledTemplate σ V :=
    { arity := k
      scale := d
      positive := hd
      numerator := addOffset d (.add (.neg t) (.const (r : Int))) j
      guard := residueGuard d hd t r
      guardOnlyAdom := .atom _
      guardDivisible := by
        intro M ν h
        change (d : Int) ∣ t.eval ν - (r : Int) at h
        change (d : Int) ∣
          -t.eval ν + (r : Int) + (d : Int) * j
        rcases h with ⟨q, hq⟩
        refine ⟨-q + j, ?_⟩
        calc
          -t.eval ν + (r : Int) + (d : Int) * j =
              -(t.eval ν - (r : Int)) + (d : Int) * j := by ring
          _ = -((d : Int) * q) + (d : Int) * j := by rw [hq]
          _ = (d : Int) * (-q + j) := by ring }

/-- Residue branches for `-(t/d) + j`.  The branch `r` uses
`d*y = -t+r+d*j` and the same guard `t ≡ r (mod d)`. -/
def negFloorAtOffset (k : Nat) (d : Nat) (hd : 0 < d)
    (t : Affine (Fin k ⊕ V)) (j : Int) : List (ScaledTemplate σ V) :=
  (List.range d).map (negFloorBranch k d hd t j)

theorem residueGuard_correct {W : Type u} (M : IntEventDatabase σ)
    (ν : W → Int) (d : Nat) (hd : 0 < d) (t : Affine W) (r : Nat) :
    EmbeddedFormula.sat M ν (residueGuard (σ := σ) d hd t r) ↔
      (d : Int) ∣ t.eval ν - (r : Int) := by
  rfl

theorem floor_residue_equation {d r : Nat} (hd : 0 < d) {z j : Int}
    (hr : z % (d : Int) = (r : Int)) :
    (d : Int) * (z / (d : Int) + j) =
      z - (r : Int) + (d : Int) * j := by
  have hdiv := Int.emod_add_mul_ediv z (d : Int)
  rw [hr] at hdiv
  linarith

theorem negFloor_residue_equation {d r : Nat} (hd : 0 < d) {z j : Int}
    (hr : z % (d : Int) = (r : Int)) :
    (d : Int) * (-(z / (d : Int)) + j) =
      -z + (r : Int) + (d : Int) * j := by
  have hdiv := Int.emod_add_mul_ediv z (d : Int)
  rw [hr] at hdiv
  linarith

theorem actual_residue_lt (d : Nat) (hd : 0 < d) (z : Int) :
    Int.toNat (z % (d : Int)) < d := by
  have hnonneg : 0 ≤ z % (d : Int) :=
    Int.emod_nonneg z (by exact_mod_cast (ne_of_gt hd))
  have hlt : z % (d : Int) < d :=
    Int.emod_lt_of_pos z (by exact_mod_cast hd)
  omega

theorem actual_residue_cast (d : Nat) (hd : 0 < d) (z : Int) :
    ((Int.toNat (z % (d : Int)) : Nat) : Int) = z % (d : Int) := by
  rw [Int.toNat_of_nonneg]
  exact Int.emod_nonneg z (by exact_mod_cast (ne_of_gt hd))

/-- The fixed radius `m` offsets `-m,...,m`. -/
def radiusOffsets (m : Nat) : List Int :=
  (List.range (2 * m + 1)).map fun n => (n : Int) - (m : Int)

theorem radiusOffsets_mem_of_bounds {m : Nat} {j : Int}
    (hlo : -(m : Int) ≤ j) (hhi : j ≤ (m : Int)) :
    j ∈ radiusOffsets m := by
  have hnon : 0 ≤ j + (m : Int) := by linarith
  let n : Nat := Int.toNat (j + (m : Int))
  have hn : ((n : Nat) : Int) = j + (m : Int) := by
    dsimp [n]
    rw [Int.toNat_of_nonneg hnon]
  have hnlt : n < 2 * m + 1 := by
    have : (n : Int) < ((2 * m + 1 : Nat) : Int) := by omega
    exact_mod_cast this
  have hmem : ((n : Int) - (m : Int)) ∈
      (List.range (2 * m + 1)).map
        (fun q : Nat => (q : Int) - (m : Int)) :=
    List.mem_map_of_mem (List.mem_range.mpr hnlt)
  simpa [radiusOffsets, List.map_map, Function.comp_def, hn] using hmem

def floorNeighborhood (k : Nat) (d : Nat) (hd : 0 < d)
    (t : Affine (Fin k ⊕ V)) (m : Nat) : List (ScaledTemplate σ V) :=
  (radiusOffsets m).flatMap (floorAtOffset (σ := σ) (V := V) k d hd t)

def negFloorNeighborhood (k : Nat) (d : Nat) (hd : 0 < d)
    (t : Affine (Fin k ⊕ V)) (m : Nat) : List (ScaledTemplate σ V) :=
  (radiusOffsets m).flatMap (negFloorAtOffset (σ := σ) (V := V) k d hd t)

theorem floorNeighborhood_cover (k d : Nat) (hd : 0 < d)
    (t : Affine (Fin k ⊕ V)) (m : Nat) (M : IntEventDatabase σ)
    (ν : V → Int) (as : Fin k → Int)
    (has : ∀ i, as i ∈ M.activeDomain) {y : Int}
    (hy : y ∈ Finset.Icc
      (t.eval (Sum.elim as ν) / (d : Int) - (m : Int))
      (t.eval (Sum.elim as ν) / (d : Int) + (m : Int))) :
    ∃ S ∈ floorNeighborhood (σ := σ) (V := V) k d hd t m,
      ∃ values : Fin S.arity → Int,
        (∀ i, values i ∈ M.activeDomain) ∧
        EmbeddedFormula.sat M (Sum.elim values ν) S.guard ∧
        (S.scale : Int) * y = S.numerator.eval (Sum.elim values ν) := by
  let z := t.eval (Sum.elim as ν)
  let j := y - z / (d : Int)
  let r := Int.toNat (z % (d : Int))
  have hj : j ∈ radiusOffsets m := by
    rw [Finset.mem_Icc] at hy
    dsimp only [j, z]
    exact radiusOffsets_mem_of_bounds (by omega) (by omega)
  have hr : r < d := actual_residue_lt d hd z
  refine ⟨floorBranch (σ := σ) (V := V) k d hd t j r,
    ?_, as, has, ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨j, hj,
      List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩⟩
  · change EmbeddedFormula.sat M (Sum.elim as ν)
      (residueGuard (σ := σ) d hd t r)
    rw [residueGuard_correct]
    change (d : Int) ∣ z - (r : Int)
    have hrz : (r : Int) = z % (d : Int) := actual_residue_cast d hd z
    refine ⟨z / (d : Int), ?_⟩
    rw [hrz]
    linarith [Int.emod_add_mul_ediv z (d : Int)]
  · change (d : Int) * y = z - (r : Int) + (d : Int) * j
    have hrz : z % (d : Int) = (r : Int) :=
      (actual_residue_cast d hd z).symm
    rw [← floor_residue_equation hd hrz]
    dsimp only [j]
    ring

theorem negFloorNeighborhood_cover (k d : Nat) (hd : 0 < d)
    (t : Affine (Fin k ⊕ V)) (m : Nat) (M : IntEventDatabase σ)
    (ν : V → Int) (as : Fin k → Int)
    (has : ∀ i, as i ∈ M.activeDomain) {y : Int}
    (hy : y ∈ Finset.Icc
      (-(t.eval (Sum.elim as ν) / (d : Int)) - (m : Int))
      (-(t.eval (Sum.elim as ν) / (d : Int)) + (m : Int))) :
    ∃ S ∈ negFloorNeighborhood (σ := σ) (V := V) k d hd t m,
      ∃ values : Fin S.arity → Int,
        (∀ i, values i ∈ M.activeDomain) ∧
        EmbeddedFormula.sat M (Sum.elim values ν) S.guard ∧
        (S.scale : Int) * y = S.numerator.eval (Sum.elim values ν) := by
  let z := t.eval (Sum.elim as ν)
  let j := y + z / (d : Int)
  let r := Int.toNat (z % (d : Int))
  have hj : j ∈ radiusOffsets m := by
    rw [Finset.mem_Icc] at hy
    dsimp only [j, z]
    exact radiusOffsets_mem_of_bounds (by omega) (by omega)
  have hr : r < d := actual_residue_lt d hd z
  refine ⟨negFloorBranch (σ := σ) (V := V) k d hd t j r,
    ?_, as, has, ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨j, hj,
      List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩⟩
  · change EmbeddedFormula.sat M (Sum.elim as ν)
      (residueGuard (σ := σ) d hd t r)
    rw [residueGuard_correct]
    change (d : Int) ∣ z - (r : Int)
    have hrz : (r : Int) = z % (d : Int) := actual_residue_cast d hd z
    refine ⟨z / (d : Int), ?_⟩
    rw [hrz]
    linarith [Int.emod_add_mul_ediv z (d : Int)]
  · change (d : Int) * y = -z + (r : Int) + (d : Int) * j
    have hrz : z % (d : Int) = (r : Int) :=
      (actual_residue_cast d hd z).symm
    rw [← negFloor_residue_equation hd hrz]
    dsimp only [j]
    ring

/-- One unconditional representative. -/
def residueRepresentative (r : Nat) : ScaledTemplate σ V :=
    { arity := 0
      scale := 1
      positive := by omega
      numerator := .const (r : Int)
      guard := trueGuard
      guardOnlyAdom := trueGuard_onlyAdom
      guardDivisible := by simp }

/-- Unconditional representatives `0,...,m-1` for the no-cut case. -/
def residueRepresentatives (m : Nat) : List (ScaledTemplate σ V) :=
  (List.range m).map residueRepresentative

theorem residueRepresentatives_cover (m : Nat) (M : IntEventDatabase σ)
    (ν : V → Int) {y : Int} (hy : y ∈ Finset.Ico 0 (m : Int)) :
    ∃ S ∈ residueRepresentatives (m := m) (σ := σ) (V := V),
      ∃ values : Fin S.arity → Int,
        (∀ i, values i ∈ M.activeDomain) ∧
        EmbeddedFormula.sat M (Sum.elim values ν) S.guard ∧
        (S.scale : Int) * y = S.numerator.eval (Sum.elim values ν) := by
  rw [Finset.mem_Ico] at hy
  let r := y.toNat
  have hr : r < m := by
    rw [Int.toNat_lt hy.1]
    exact hy.2
  refine ⟨residueRepresentative (σ := σ) (V := V) r, ?_, Fin.elim0,
    fun i => Fin.elim0 i, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
  · simp [residueRepresentative, trueGuard, EmbeddedFormula.sat,
      Atom.eval, Affine.eval]
  · simp [residueRepresentative, Affine.eval, r, Int.toNat_of_nonneg hy.1]

end ScaledTemplate

/-- Compile a finite family of heterogeneous-arity templates. -/
def compileTemplates (templates : List (ScaledTemplate σ V))
    (body : EmbeddedFormula σ (Option V)) : EmbeddedFormula σ V :=
  EmbeddedFormula.anyList (templates.map (fun T => T.compile body))

theorem compileTemplates_onlyAdom (templates : List (ScaledTemplate σ V))
    {body : EmbeddedFormula σ (Option V)} (hbody : body.OnlyAdom) :
    (compileTemplates σ V templates body).OnlyAdom := by
  apply EmbeddedFormula.onlyAdom_anyList
  intro φ hφ
  simp only [List.mem_map] at hφ
  rcases hφ with ⟨T, _hT, rfl⟩
  exact T.compile_onlyAdom hbody

theorem compileTemplates_correct (templates : List (ScaledTemplate σ V))
    {body : EmbeddedFormula σ (Option V)} (hbody : body.OnlyAdom)
    (M : IntEventDatabase σ) (ν : V → Int) :
    EmbeddedFormula.sat M ν (compileTemplates σ V templates body) ↔
      ∃ T ∈ templates, ∃ values : Fin T.arity → Int,
        (∀ i, values i ∈ M.activeDomain) ∧
        EmbeddedFormula.sat M (Sum.elim values ν) T.guard ∧
        ∃ y : Int,
          (T.scale : Int) * y = T.numerator.eval (Sum.elim values ν) ∧
          EmbeddedFormula.sat M (extendInt ν y) body := by
  rw [compileTemplates, EmbeddedFormula.sat_anyList]
  constructor
  · rintro ⟨φ, hφ, hsφ⟩
    simp only [List.mem_map] at hφ
    rcases hφ with ⟨T, hT, rfl⟩
    exact ⟨T, hT, (T.compile_correct hbody M ν).mp hsφ⟩
  · rintro ⟨T, hT, hsT⟩
    refine ⟨T.compile body, List.mem_map.mpr ⟨T, hT, rfl⟩, ?_⟩
    exact (T.compile_correct hbody M ν).mpr hsT

/-- Semantic coverage contract for a finite list of symbolic templates.  This
is the exact remaining statement supplied by cut-and-residue sampling. -/
def TemplatesCover (templates : List (ScaledTemplate σ V))
    (body : EmbeddedFormula σ (Option V)) : Prop :=
  ∀ (M : IntEventDatabase σ) (ν : V → Int),
    (∃ T ∈ templates, ∃ values : Fin T.arity → Int,
      (∀ i, values i ∈ M.activeDomain) ∧
      EmbeddedFormula.sat M (Sum.elim values ν) T.guard ∧
      ∃ y : Int,
        (T.scale : Int) * y = T.numerator.eval (Sum.elim values ν) ∧
        EmbeddedFormula.sat M (extendInt ν y) body) ↔
      ∃ x : Int, EmbeddedFormula.sat M (extendInt ν x) body

/-- Turn a proved finite symbolic cover into the one-step RQC contract. -/
def oneStepOfTemplates (templates : List (ScaledTemplate σ V))
    {body : EmbeddedFormula σ (Option V)} (hbody : body.OnlyAdom)
    (hcover : TemplatesCover σ V templates body) : OneStepResult body where
  output := compileTemplates σ V templates body
  onlyAdom := compileTemplates_onlyAdom σ V templates hbody
  correct := by
    intro M ν
    exact (compileTemplates_correct σ V templates hbody M ν).trans
      ((hcover M ν).trans Iff.rfl)

end
end RV.Extensions.UniformTC0.LIA
