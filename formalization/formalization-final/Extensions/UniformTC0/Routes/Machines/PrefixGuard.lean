module

public import Extensions.UniformTC0.Routes.Machines.LinearClosure

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.PrefixGuard

open Embedding

local instance prefixFinK (A : BoolMachine) : Fintype A.K := A.kFin
local instance prefixFinLabel (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance prefixFinState (A : BoolMachine) : Fintype A.σ := A.σFin

def headerMatches : List Bool → List Bool → Bool
  | [], _ => true
  | b :: header, word => decide (word.head? = some b) && headerMatches header word.tail

theorem matches_append (header word : List Bool) : headerMatches header (header ++ word) = true := by
  induction header <;> simp_all [headerMatches]

def readStmt (A : BoolMachine) (next : TM2.Stmt (fun _ : A.K => Bool)
    (Sum Bool A.Λ) (A.σ × Bool)) : List Bool →
      TM2.Stmt (fun _ : A.K => Bool) (Sum Bool A.Λ) (A.σ × Bool)
  | [] => next
  | b :: bits => .pop A.k₀ (fun s v => (s.1, s.2 && decide (v = some b)))
      (readStmt A next bits)

def liftStmt (A : BoolMachine) : TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ →
    TM2.Stmt (fun _ : A.K => Bool) (Sum Bool A.Λ) (A.σ × Bool)
  | .push k f q => .push k (fun s => f s.1) (liftStmt A q)
  | .peek k f q => .peek k (fun s v => (f s.1 v, s.2)) (liftStmt A q)
  | .pop k f q => .pop k (fun s v => (f s.1 v, s.2)) (liftStmt A q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt A q)
  | .branch f q r => .branch (fun s => f s.1) (liftStmt A q) (liftStmt A r)
  | .goto f => .goto (fun s => .inr (f s.1))
  | .halt => .halt

def program (A : BoolMachine) (header : List Bool) : BoolMachine where
  K := A.K
  k₀ := A.k₀
  k₁ := A.k₁
  Λ := Sum Bool A.Λ
  main := .inl false
  σ := A.σ × Bool
  initialState := (A.initialState, true)
  m
    | .inl false => readStmt A
        (.branch Prod.snd
          (.goto (fun _ => .inr A.main)) (.goto (fun _ => .inl true))) header
    | .inl true => .pop A.k₀ (fun s v => (s.1, v.isNone)) <|
        .branch Prod.snd
          (.push A.k₁ (fun _ => false) <|
            .load (fun _ => (A.initialState, true)) .halt)
          (.goto (fun _ => .inl true))
    | .inr l => liftStmt A (A.m l)

abbrev machine (A : BoolMachine) (header : List Bool) := (program A header).finTM2

def embed (A : BoolMachine) (header : List Bool) (c : A.Cfg) : (machine A header).Cfg where
  l := c.l.map Sum.inr
  var := (c.var, true)
  stk := c.stk

theorem readStmt_stepAux (A : BoolMachine) (next : TM2.Stmt (fun _ : A.K => Bool)
    (Sum Bool A.Λ) (A.σ × Bool)) (header : List Bool) (s : A.σ) (good : Bool)
    (store : A.K → List Bool) :
    TM2.stepAux (readStmt A next header) (s,good) store =
      TM2.stepAux next (s, good && headerMatches header (store A.k₀))
        (Function.update store A.k₀ ((store A.k₀).drop header.length)) := by
  induction header generalizing good store with
  | nil => simp [readStmt, headerMatches]
  | cons b bits ih =>
    simp only [readStmt, TM2.stepAux]
    rw [ih]
    simp [headerMatches, Function.update_self, Function.update_idem, Bool.and_assoc,
      List.drop_tail]

theorem liftStmt_stepAux (A : BoolMachine) (header : List Bool)
    (stmt : TM2.Stmt (fun _ : A.K => Bool) A.Λ A.σ) (s : A.σ)
    (store : A.K → List Bool) :
    TM2.stepAux (liftStmt A stmt) (s,true) store =
      embed A header (TM2.stepAux stmt s store) := by
  induction stmt generalizing s store with
  | push k f q ih => exact ih s _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f s <;> simp only [liftStmt, TM2.stepAux, h]
      · exact ihr s store
      · exact ihq s store
  | goto f => rfl
  | halt => rfl

theorem step_embed (A : BoolMachine) (header : List Bool) (c : A.Cfg) :
    (machine A header).step (embed A header c) = (A.finTM2.step c).map (embed A header) := by
  rcases c with ⟨l,s,store⟩
  cases l with
  | none => rfl
  | some l =>
    change some (TM2.stepAux (liftStmt A (A.m l)) (s,true) store) = _
    rw [liftStmt_stepAux]
    rfl

def runEmbedded (A : BoolMachine) (header : List Bool) {c z : A.Cfg} {bound : Nat}
    (h : EvalsToInTime A.finTM2.step c (some z) bound) (hpos : 0 < h.steps) :
    EvalsToInTime (machine A header).step (embed A header c) (some (embed A header z)) bound :=
  positiveSimulationRun A.finTM2.step (machine A header).step (embed A header) (embed A header)
    (by
      intro c z hz
      exact (step_embed A header c).trans (congrArg (Option.map (embed A header)) hz)) (by intros; rfl) h hpos

end RV.Extensions.UniformTC0.Routes.Machines.PrefixGuard
