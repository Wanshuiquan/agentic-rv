module

public import Extensions.UniformTC0.Model.RandomAccess.StandardModel
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

open Computability Turing

namespace RV.Extensions.UniformTC0.Model.RandomAccess

structure FiniteAlphabetTM2 where
  tm : FinTM2
  [alphabetFintype : ∀ k, Fintype (tm.Γ k)]
  inputAlphabet : tm.Γ tm.k₀ ≃ Bool
  outputAlphabet : tm.Γ tm.k₁ ≃ Bool

attribute [instance] FiniteAlphabetTM2.alphabetFintype

namespace FiniteAlphabetTM2

variable (S : FiniteAlphabetTM2)

noncomputable local instance tmKDecidableEq : DecidableEq S.tm.K := S.tm.kDecidableEq
local instance tmKFintype : Fintype S.tm.K := S.tm.kFin
noncomputable local instance tmLambdaDecidableEq : DecidableEq S.tm.Λ := Classical.decEq _
local instance tmLambdaFintype : Fintype S.tm.Λ := S.tm.ΛFin
noncomputable local instance tmStateDecidableEq : DecidableEq S.tm.σ := Classical.decEq _
local instance tmStateFintype : Fintype S.tm.σ := S.tm.σFin

abbrev Cell := Σ k, S.tm.Γ k
abbrev Symbol := S.Cell ⊕ (Bool ⊕ Unit)
abbrev WorkTape := S.tm.K ⊕ Fin 2

def bottom : S.Symbol := .inr (.inr ())
def cell (value : S.Cell) : S.Symbol := .inl value
def bit (value : Bool) : S.Symbol := .inr (.inl value)
def simulated (k : S.tm.K) : S.WorkTape := .inl k
def scratch : S.WorkTape := .inr 0
def address : S.WorkTape := .inr 1

noncomputable instance symbolDecidableEq : DecidableEq S.Symbol := Classical.decEq _
noncomputable instance cellFintype : Fintype S.Cell := Fintype.ofFinite S.Cell

noncomputable def ProgramPoint :=
  { q : Option (TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ) // q ∈ TM2.stmts S.tm.m Finset.univ }

noncomputable instance programPointDecidableEq : DecidableEq S.ProgramPoint :=
  Classical.decEq _
noncomputable instance programPointFintype : Fintype S.ProgramPoint :=
  Fintype.ofFinset (TM2.stmts S.tm.m Finset.univ) (fun _ => Iff.rfl)

noncomputable def root (l : S.tm.Λ) : S.ProgramPoint := by
  classical
  refine ⟨some (S.tm.m l), ?_⟩
  unfold TM2.stmts
  exact Finset.some_mem_insertNone.2
    (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_self⟩)

noncomputable def point (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (hq : some q ∈ TM2.stmts S.tm.m Finset.univ) : S.ProgramPoint := ⟨some q, hq⟩

noncomputable def descend (p : S.ProgramPoint)
    (parent child : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (hp : p.1 = some parent) (hc : child ∈ TM2.stmts₁ parent) : S.ProgramPoint :=
  S.point child (TM2.stmts_trans hc (by rw [← hp]; exact p.2))

inductive Control where
  | boot
  | scan
  | scanWrite (bit : Bool)
  | restore
  | restoreWrite (bit : Bool)
  | simulate (state : S.tm.σ) (point : S.ProgramPoint)
  | pushWrite (state : S.tm.σ) (next : S.ProgramPoint) (value : S.Cell)
  | answered (answer : Bool)


noncomputable instance controlDecidableEq : DecidableEq S.Control := Classical.decEq _

noncomputable def controlList : List S.Control :=
  [.boot, .scan, .restore] ++
  (Finset.univ.toList.map Control.scanWrite) ++
  (Finset.univ.toList.map Control.restoreWrite) ++
  ((Finset.univ ×ˢ Finset.univ).toList.map fun x => Control.simulate x.1 x.2) ++
  ((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).toList.map fun x =>
    Control.pushWrite x.1 x.2.1 x.2.2) ++
  (Finset.univ.toList.map Control.answered)

noncomputable instance controlFintype : Fintype S.Control :=
  Fintype.ofList S.controlList (by
    intro x
    cases x <;> simp [controlList])

noncomputable def decodeCell (k : S.tm.K) : Option S.Symbol → Option (S.tm.Γ k)
  | some (.inl ⟨k', value⟩) =>
      if h : k' = k then some (h ▸ value) else none
  | _ => none

def action (obs : Standard.Observation S.WorkTape S.Symbol)
    (next : Option S.Control) : Standard.Action S.Control S.WorkTape S.Symbol where
  next := next
  inputMove := .stay
  write := obs.work
  move := fun _ => .stay

noncomputable def transition :
    S.Control → Standard.Observation S.WorkTape S.Symbol →
      Standard.Action S.Control S.WorkTape S.Symbol := by
  classical
  intro control obs
  let keep := S.action obs
  cases control with
  | boot =>
      exact {
        next := some .scan
        inputMove := .stay
        write := fun tape => match tape with
          | .inl _ => some S.bottom
          | .inr 0 => some S.bottom
          | .inr 1 => none
        move := fun _ => .stay }
  | scan =>
      cases obs.sequentialInput with
      | none => exact keep (some .restore)
      | some b =>
          exact {
            next := some (.scanWrite b)
            inputMove := .right
            write := obs.work
            move := fun tape => if tape = S.scratch then .left else .stay }
  | scanWrite b =>
      exact {
        next := some .scan
        inputMove := .stay
        write := fun tape => if tape = S.scratch then some (S.bit b) else obs.work tape
        move := fun _ => .stay }
  | restore =>
      match obs.work S.scratch with
      | some (.inr (.inl b)) =>
          exact {
            next := some (.restoreWrite b)
            inputMove := .stay
            write := fun tape => if tape = S.scratch then none else obs.work tape
            move := fun tape =>
              if tape = S.scratch then .right
              else if tape = S.simulated S.tm.k₀ then .left
              else .stay }
      | some (.inr (.inr ())) => exact keep (some (.simulate S.tm.initialState (S.root S.tm.main)))
      | _ => exact keep (some (.answered false))
  | restoreWrite b =>
      exact {
        next := some .restore
        inputMove := .stay
        write := fun tape =>
          if tape = S.simulated S.tm.k₀ then
            some (S.cell ⟨S.tm.k₀, S.inputAlphabet.symm b⟩)
          else obs.work tape
        move := fun _ => .stay }
  | pushWrite state next value =>
      exact {
        next := some (.simulate state next)
        inputMove := .stay
        write := fun tape =>
          if tape = S.simulated value.1 then some (S.cell value) else obs.work tape
        move := fun _ => .stay }
  | answered _ => exact keep none
  | simulate state point =>
      match hp : point.1 with
      | none => exact keep (some (.answered false))
      | some statement =>
        cases hq : statement with
        | push k f q =>
            let next := S.descend point statement q hp (by rw [hq]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
            exact {
              next := some (.pushWrite state next ⟨k, f state⟩)
              inputMove := .stay
              write := obs.work
              move := fun tape => if tape = S.simulated k then .left else .stay }
        | peek k f q =>
            let next := S.descend point statement q hp (by rw [hq]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
            exact keep (some (.simulate
              (f state (S.decodeCell k (obs.work (S.simulated k)))) next))
        | pop k f q =>
            let next := S.descend point statement q hp (by rw [hq]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
            let value := S.decodeCell k (obs.work (S.simulated k))
            exact {
              next := some (.simulate (f state value) next)
              inputMove := .stay
              write := fun tape =>
                if tape = S.simulated k ∧ value.isSome then none else obs.work tape
              move := fun tape =>
                if tape = S.simulated k ∧ value.isSome then .right else .stay }
        | load f q =>
            let next := S.descend point statement q hp (by rw [hq]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
            exact keep (some (.simulate (f state) next))
        | branch f q r =>
            let nextQ := S.descend point statement q hp (by rw [hq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
            let nextR := S.descend point statement r hp (by rw [hq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))
            exact keep (some (.simulate state (if f state then nextQ else nextR)))
        | goto f => exact keep (some (.simulate state (S.root (f state))))
        | halt =>
            let answer :=
              (S.decodeCell S.tm.k₁ (obs.work (S.simulated S.tm.k₁))).map
                S.outputAlphabet |>.getD false
            exact keep (some (.answered answer))

noncomputable def compile : Standard.Machine where
  Q := S.Control
  K := S.WorkTape
  Γ := S.Symbol
  boolOfSymbol := fun
    | .inr (.inl b) => b
    | _ => false
  address := S.address
  start := .boot
  answer := fun
    | .answered a => some a
    | _ => none
  transition := S.transition

end FiniteAlphabetTM2

end RV.Extensions.UniformTC0.Model.RandomAccess
