module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitLoops
public import Extensions.UniformTC0.Routes.Leaves.NormalizedWire
public import Extensions.UniformTC0.NRA.Validator

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit

open Structured ThresholdCircuit Layout
open RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitLoops

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

/-- An explicit normalized input leaf, addressed only through the tuple rank. -/
def inputWire (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (w : Wire σ n (capacity k)) : ThresholdCircuit (width σ n k) :=
  .input (rank (wireAddress order w))

@[simp] theorem eval_inputWire_project
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (w : Wire σ n (capacity k)) :
    (inputWire order w).eval bits = NRA.atWire (project order bits) w := by
  simp [inputWire, ThresholdCircuit.eval, NRA.atWire, project]

@[simp] theorem eval_inputWire_inputAt
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (w : Wire σ n (capacity k)) :
    (inputWire order w).eval bits =
      (NRA.inputAt w).eval (project order bits) := by
  rw [eval_inputWire_project, NRA.eval_inputAt]

@[simp] theorem eval_inputWire_structured
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (w : Wire σ n (capacity k)) :
    (inputWire order w).eval bits =
      (Structured.inputWire w).eval (project order bits) := by
  rw [eval_inputWire_project]
  rfl

@[simp] theorem eval_structured_inputWire_project
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (w : Wire σ n (capacity k)) :
    (Structured.inputWire w).eval (project order bits) =
      NRA.atWire (project order bits) w := by
  rfl

/-- Explicit normalized rational-cell canonicality check. -/
def cellCanonical (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (c : RatCell σ n (capacity k)) : ThresholdCircuit (width σ n k) :=
  and2
    (orMany fun b : Fin (capacity k) => inputWire order (.inr (.inl (c, .inr (.inr b)))))
    (or2 (.neg (inputWire order (.inr (.inl (c, .inl ())))))
      (orMany fun b : Fin (capacity k) => inputWire order (.inr (.inl (c, .inr (.inl b))))))

@[simp] theorem eval_cellCanonical
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (c : RatCell σ n (capacity k)) :
    (cellCanonical order c).eval bits = true ↔
      NRA.CellCanonical (project order bits) c := by
  rw [show (cellCanonical order c).eval bits =
      (NRA.cellCanonicalCircuit c).eval (project order bits) by
    apply Bool.eq_iff_iff.mpr
    simp [cellCanonical, NRA.cellCanonicalCircuit,
      NRA.denominatorPositiveCircuit, NRA.canonicalSignCircuit,
      ThresholdCircuit.eval]]
  exact NRA.eval_cellCanonicalCircuit (project order bits) c

/-- All physical numeric cells, with explicit padded schema coordinates. -/
def allCellsCanonical (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) :=
  allCells order (cellCanonical order)

@[simp] theorem eval_allCellsCanonical
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (allCellsCanonical order).eval bits = true ↔
      ∀ c, NRA.CellCanonical (project order bits) c := by
  exact eval_allCells_iff order (cellCanonical order) bits _
    (eval_cellCanonical order bits)

/-- Explicit one-hot query selector. -/
def uniqueQuery (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) :=
  and2
    (.threshold (capacity k) 1 fun i => inputWire order (.inr (.inr (.inr i))))
    (.neg (.threshold (capacity k) 2 fun i => inputWire order (.inr (.inr (.inr i)))))

@[simp] theorem eval_uniqueQuery
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (uniqueQuery order).eval bits = true ↔
      NRA.UniqueQuery (project order bits) := by
  simp only [uniqueQuery, eval_and2, ThresholdCircuit.eval,
    Bool.not_eq_true_eq_eq_false, decide_eq_true_eq, decide_eq_false_iff_not,
    eval_inputWire_project]
  change (1 ≤ ∑ i, if NRA.queryBit (project order bits) i then 1 else 0) ∧
      ¬(2 ≤ ∑ i, if NRA.queryBit (project order bits) i then 1 else 0) ↔
    ∃! i, NRA.queryBit (project order bits) i = true
  simp only [Finset.sum_boole]
  let S := Finset.univ.filter fun i => NRA.queryBit (project order bits) i = true
  change (1 ≤ S.card ∧ ¬ 2 ≤ S.card) ↔ ∃! i, NRA.queryBit (project order bits) i = true
  constructor
  · rintro ⟨hone, htwo⟩
    have hc : S.card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    have hiq : NRA.queryBit (project order bits) i = true := by
      have : i ∈ S := by simp [hi]
      simpa [S] using this
    refine ⟨i, hiq, ?_⟩
    intro j hj
    have hjmem : j ∈ S := by simp [S, hj]
    rw [hi] at hjmem
    simpa using hjmem
  · rintro ⟨i, hi, hu⟩
    have hS : S = {i} := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨hu j, fun hji => hji ▸ hi⟩
    simp [hS]

/-- At least one timestamp slot is active. -/
def nonempty (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) :=
  orMany fun i : Fin (capacity k) => inputWire order (.inl i)

@[simp] theorem eval_nonempty
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (nonempty order).eval bits = true ↔
      ∃ i, NRA.atWire (project order bits) (.inl i) = true := by
  simp [nonempty]

/-- One row-presence bit implies its owning timestamp bit. -/
def rowOwnerAt (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : σ.Rel) (i j : Fin (capacity k)) : ThresholdCircuit (width σ n k) :=
  or2 (.neg (inputWire order (.inr (.inr (.inl ⟨r, i, j⟩)))))
    (inputWire order (.inl i))

@[simp] theorem eval_rowOwnerAt
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (r : σ.Rel) (i j : Fin (capacity k)) :
    (rowOwnerAt order r i j).eval bits = true ↔
      (NRA.atWire (project order bits) (.inr (.inr (.inl ⟨r, i, j⟩))) = true →
        NRA.atWire (project order bits) (.inl i) = true) := by
  cases hp : NRA.atWire (project order bits)
      (.inr (.inr (.inl ⟨r, i, j⟩))) <;>
    cases ht : NRA.atWire (project order bits) (.inl i) <;>
    simp [rowOwnerAt, ThresholdCircuit.eval, hp, ht]

/-- Explicit fixed-schema row-owner loop. -/
def rowOwner (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) :=
  rowOwners order (rowOwnerAt order)

@[simp] theorem eval_rowOwner
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (rowOwner order).eval bits = true ↔
      ∀ (r : σ.Rel) (i j : Fin (capacity k)),
        NRA.atWire (project order bits) (.inr (.inr (.inl ⟨r, i, j⟩))) = true →
          NRA.atWire (project order bits) (.inl i) = true := by
  exact eval_rowOwners_iff order (rowOwnerAt order) bits _
    (eval_rowOwnerAt order bits)

/-- The selected query timestamp must be active. -/
def queryActive (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) :=
  orMany fun i : Fin (capacity k) =>
    and2 (inputWire order (.inr (.inr (.inr i))))
      (inputWire order (.inl i))

@[simp] theorem eval_queryActive
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (hq : NRA.UniqueQuery (project order bits)) :
    (queryActive order).eval bits = true ↔
      NRA.atWire (project order bits)
        (.inl (NRA.selectedQuery (project order bits) hq)) = true := by
  simpa [queryActive, NRA.queryActiveCircuit, NRA.eval_inputAt] using
    (NRA.eval_queryActiveCircuit (project order bits) hq)

/-- Explicit normalized bit circuit for a numeric reference. -/
def refBit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (capacity k)) (b : RatWire (capacity k)) : ThresholdCircuit (width σ n k) :=
  match r with
  | .inl c => inputWire order (.inr (.inl (c, b)))
  | .inr _ => orMany fun i : Fin (capacity k) =>
      and2 (inputWire order (.inr (.inr (.inr i))))
        (inputWire order (.inr (.inl (.inl i, b))))

@[simp] theorem eval_refBit_project
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (r : ValueRef σ n (capacity k)) (b : RatWire (capacity k)) :
    (refBit order r b).eval bits =
      (Structured.refBitCircuit r b).eval (project order bits) := by
  apply Bool.eq_iff_iff.mpr
  cases r <;> simp [refBit, Structured.refBitCircuit, ThresholdCircuit.eval]

/-- Explicit normalized component bit. -/
def componentBit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (capacity k)) (c : NumericComponent) (b : Fin (capacity k)) :
    ThresholdCircuit (width σ n k) :=
  match c with
  | .positive => and2 (.neg (refBit order r (.inl ())))
      (refBit order r (.inr (.inl b)))
  | .negative => and2 (refBit order r (.inl ()))
      (refBit order r (.inr (.inl b)))
  | .denominator => refBit order r (.inr (.inr b))

@[simp] theorem eval_componentBit_project
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (r : ValueRef σ n (capacity k))
    (c : NumericComponent) (b : Fin (capacity k)) :
    (componentBit order r c b).eval bits =
      (Structured.componentBitCircuit r c b).eval (project order bits) := by
  apply Bool.eq_iff_iff.mpr
  cases c <;> simp [componentBit, Structured.componentBitCircuit,
    ThresholdCircuit.eval]

/-- Explicit normalized feed for the repository arithmetic atom family. -/
def numericFeed {m : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ρ : Fin m → ValueRef σ n (capacity k)) :
    Fin ((m * 3) * (capacity k)) → ThresholdCircuit (width σ n k) := fun i =>
  let vk := finProdFinEquiv.symm i
  let vc := finProdFinEquiv.symm vk.1
  componentBit order (ρ vc.1) (indexComponent vc.2) vk.2

@[simp] theorem eval_numericFeed_project {m : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (ρ : Fin m → ValueRef σ n (capacity k)) (i : Fin ((m*3)*(capacity k))) :
    (numericFeed order ρ i).eval bits =
      (Structured.numericFeed ρ i).eval (project order bits) := by
  simp [numericFeed, Structured.numericFeed]

/-- Arithmetic atom compilation whose physical leaves all have explicit tuple
addresses. -/
def compileAtom {m : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (a : ArithAtom (Fin m)) (ρ : Fin m → ValueRef σ n (capacity k)) :
    ThresholdCircuit (width σ n k) :=
  subst (numericFeed order ρ) ((atomFamily a).circuit (capacity k))

@[simp] theorem eval_compileAtom_project {m : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (a : ArithAtom (Fin m))
    (ρ : Fin m → ValueRef σ n (capacity k)) :
    (compileAtom order a ρ).eval bits =
      (Structured.compileAtom a ρ).eval (project order bits) := by
  simp only [compileAtom, Structured.compileAtom, eval_subst]
  congr 1
  funext i
  exact eval_numericFeed_project order bits ρ i

/-- Equality of two timestamp rational values, with explicit normalized input
addresses throughout its arithmetic feed. -/
def timestampEquality (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) : ThresholdCircuit (width σ n k) :=
  compileAtom order Structured.equalityAtom ![Sum.inl (.inl i), Sum.inl (.inl j)]

@[simp] theorem eval_timestampEquality_project
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (i j : Fin (capacity k)) :
    (timestampEquality order i j).eval bits =
      (NRA.timestampEquality (σ := σ) (n := n) i j).eval (project order bits) := by
  simp [timestampEquality, NRA.timestampEquality]

/-- One timestamp-distinctness implication. -/
def timestampDistinctAt (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) : ThresholdCircuit (width σ n k) :=
  if i = j then .const true
  else orMany ![.neg (inputWire order (.inl i)),
    .neg (inputWire order (.inl j)), .neg (timestampEquality order i j)]

@[simp] theorem eval_timestampDistinctAt_project
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) (i j : Fin (capacity k)) :
    (timestampDistinctAt order i j).eval bits =
      (NRA.timestampDistinctPairCircuit (σ := σ) (n := n) i j).eval
        (project order bits) := by
  by_cases h : i = j
  · subst j
    simp [timestampDistinctAt, NRA.timestampDistinctPairCircuit,
      ThresholdCircuit.eval]
  · rw [timestampDistinctAt, if_neg h,
      NRA.timestampDistinctPairCircuit, if_neg h]
    apply Bool.eq_iff_iff.mpr
    simp only [eval_orMany]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      fin_cases q <;> simpa [ThresholdCircuit.eval] using hq
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      fin_cases q <;> simpa [ThresholdCircuit.eval] using hq

/-- Explicit square timestamp-pair loop. -/
def timestampsDistinct (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) :=
  timestampPairs (timestampDistinctAt order)

/-- Complete six-way normalized validator tree with no size-dependent arbitrary
enumeration in its definition. -/
def validator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) :=
  andMany ![allCellsCanonical order, uniqueQuery order, nonempty order,
    rowOwner order, queryActive order, timestampsDistinct order]

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit

open Structured ThresholdCircuit Layout
open RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitLoops

noncomputable section
variable {σ : Vocabulary} {n k : Nat}

@[simp] theorem eval_timestampDistinctAt
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool)
    (hcell : ∀ c, NRA.CellCanonical (project order bits) c)
    (hq : NRA.UniqueQuery (project order bits))
    (i j : Fin (capacity k)) :
    (timestampDistinctAt order i j).eval bits = true ↔
      (NRA.decode (project order bits) hcell hq).timeActive i = true →
      (NRA.decode (project order bits) hcell hq).timeActive j = true →
      ((NRA.decode (project order bits) hcell hq).time i).value =
        ((NRA.decode (project order bits) hcell hq).time j).value → i = j := by
  rw [eval_timestampDistinctAt_project]
  exact NRA.eval_timestampDistinctPairCircuit (project order bits) hcell hq i j

@[simp] theorem eval_timestampsDistinct
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool)
    (hcell : ∀ c, NRA.CellCanonical (project order bits) c)
    (hq : NRA.UniqueQuery (project order bits)) :
    (timestampsDistinct order).eval bits = true ↔
      let x := NRA.decode (project order bits) hcell hq
      ∀ i j, x.timeActive i = true → x.timeActive j = true →
        (x.time i).value = (x.time j).value → i = j := by
  exact eval_timestampPairs_iff (timestampDistinctAt order) bits _
    (eval_timestampDistinctAt order bits hcell hq)

/-- Exact semantics of the six-way explicit normalized validator.  Every
size-dependent validator loop and every physical input leaf has an arithmetic
address; the legacy dense enumeration occurs only inside the semantic
`project` appearing in this specification. -/
@[simp] theorem eval_validator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (validator order).eval bits = true ↔
      NRA.WellFormed (project order bits) := by
  simp only [validator, eval_andMany, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · intro h
    have hc := (eval_allCellsCanonical order bits).mp (h 0)
    have hq := (eval_uniqueQuery order bits).mp (h 1)
    refine {
      cellCanonical := hc
      uniqueQuery := hq
      nonempty := (eval_nonempty order bits).mp (h 2)
      rowOwner := (eval_rowOwner order bits).mp (h 3)
      queryActive := (eval_queryActive order bits hq).mp (h 4)
      timeDistinct := (eval_timestampsDistinct order bits hc hq).mp (h 5) }
  · intro h slot
    fin_cases slot
    · exact (eval_allCellsCanonical order bits).mpr h.cellCanonical
    · exact (eval_uniqueQuery order bits).mpr h.uniqueQuery
    · exact (eval_nonempty order bits).mpr h.nonempty
    · exact (eval_rowOwner order bits).mpr h.rowOwner
    · exact (eval_queryActive order bits h.uniqueQuery).mpr h.queryActive
    · exact (eval_timestampsDistinct order bits h.cellCanonical h.uniqueQuery).mpr
        h.timeDistinct

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit

open Structured Layout ThresholdCircuit

noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- Exact semantic image recognized by the explicit normalized validator half. -/
theorem eval_validator_iff_valid_image
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (validator order).eval bits = true ↔
      ∃ x : FixedInput σ n (capacity k),
        x.Valid ∧ Represents order x bits := by
  rw [eval_validator]
  constructor
  · intro h
    let x := NRA.decode (project order bits) h.cellCanonical h.uniqueQuery
    refine ⟨x, NRA.decoded_valid (project order bits) h, ?_⟩
    exact (NRA.decode_wireBits (project order bits) h.cellCanonical h.uniqueQuery).symm
  · rintro ⟨x, hx, hrep⟩
    unfold Represents at hrep
    rw [hrep]
    exact NRA.wellFormed_wireBits x hx

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit
