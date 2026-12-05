module

public import Extensions.UniformTC0.Routes.Machines.PairQueryComplete
public import Extensions.UniformTC0.Routes.Machines.PrefixGuardWitness

@[expose] public section

open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.LocalCases
open Model

abbrev Pair := Nat × Nat
abbrev Triple := Nat × Nat × Nat

def pairEncoding (q : Pair) : List Bool :=
  LocalQuery.encodeField q.1 ++ LocalQuery.encodeField q.2

/-- The complete local table, including every out-of-range test supplied by
its case predicate. These predicates will be implemented by finite machines. -/
structure Answers where
  gateExists : Pair → Bool
  isOutput : Pair → Bool
  isInput : Triple → Bool
  isConstFalse : Pair → Bool
  isConstTrue : Pair → Bool
  isNeg : Pair → Bool
  isThreshold : Triple → Bool
  edge : Triple → Bool

def Answers.answer (a : Answers) : LocalQuery → Bool
  | .gateExists n g => a.gateExists (n,g)
  | .isOutput n g => a.isOutput (n,g)
  | .isInput n g i => a.isInput (n,g,i)
  | .isConst n g false => a.isConstFalse (n,g)
  | .isConst n g true => a.isConstTrue (n,g)
  | .isNeg n g => a.isNeg (n,g)
  | .isThreshold n g k => a.isThreshold (n,g,k)
  | .edge n g h => a.edge (n,g,h)

structure Witnesses (a : Answers) where
  gateExists : BoolLinearWitness pairEncoding a.gateExists
  isOutput : BoolLinearWitness pairEncoding a.isOutput
  isInput : BoolLinearWitness NumericQueries.encoding a.isInput
  isConstFalse : BoolLinearWitness pairEncoding a.isConstFalse
  isConstTrue : BoolLinearWitness pairEncoding a.isConstTrue
  isNeg : BoolLinearWitness pairEncoding a.isNeg
  isThreshold : BoolLinearWitness NumericQueries.encoding a.isThreshold
  edge : BoolLinearWitness NumericQueries.encoding a.edge

def select_gateExists : LocalQuery → Option Pair
  | .gateExists n g => some (n,g)
  | _ => none

def guarded_gateExists {a : Answers} (w : Witnesses a) :
    BoolLinearWitness LocalQuery.encode
      (fun q => ((select_gateExists q).map a.gateExists).getD false) :=
  PrefixGuard.guardedWitness w.gateExists [false,false,false] LocalQuery.encode select_gateExists
    (by
      intro q y h
      cases q <;> simp_all [select_gateExists, LocalQuery.encode, pairEncoding, List.append_assoc]
      all_goals first
      | subst y; rfl
      | split at h <;> simp_all [LocalQuery.encode, pairEncoding, List.append_assoc]
        subst y; rfl)
    (by
      intro q h
      cases q <;> simp_all [select_gateExists, LocalQuery.encode, PrefixGuard.headerMatches]
      all_goals split at h <;> simp_all [LocalQuery.encode, PrefixGuard.headerMatches])

def select_isOutput : LocalQuery → Option Pair
  | .isOutput n g => some (n,g)
  | _ => none

def guarded_isOutput {a : Answers} (w : Witnesses a) :
    BoolLinearWitness LocalQuery.encode
      (fun q => ((select_isOutput q).map a.isOutput).getD false) :=
  PrefixGuard.guardedWitness w.isOutput [false,false,true] LocalQuery.encode select_isOutput
    (by
      intro q y h
      cases q <;> simp_all [select_isOutput, LocalQuery.encode, pairEncoding, List.append_assoc]
      all_goals first
      | subst y; rfl
      | split at h <;> simp_all [LocalQuery.encode, pairEncoding, List.append_assoc]
        subst y; rfl)
    (by
      intro q h
      cases q <;> simp_all [select_isOutput, LocalQuery.encode, PrefixGuard.headerMatches]
      all_goals split at h <;> simp_all [LocalQuery.encode, PrefixGuard.headerMatches])

def select_isInput : LocalQuery → Option Triple
  | .isInput n g i => some (n,g,i)
  | _ => none

def guarded_isInput {a : Answers} (w : Witnesses a) :
    BoolLinearWitness LocalQuery.encode
      (fun q => ((select_isInput q).map a.isInput).getD false) :=
  PrefixGuard.guardedWitness w.isInput [false,true,false] LocalQuery.encode select_isInput
    (by
      intro q y h
      cases q <;> simp_all [select_isInput, LocalQuery.encode, NumericQueries.encoding, List.append_assoc]
      all_goals first
      | subst y; rfl
      | split at h <;> simp_all [LocalQuery.encode, NumericQueries.encoding, List.append_assoc]
        subst y; rfl)
    (by
      intro q h
      cases q <;> simp_all [select_isInput, LocalQuery.encode, PrefixGuard.headerMatches]
      all_goals split at h <;> simp_all [LocalQuery.encode, PrefixGuard.headerMatches])

def select_isConstFalse : LocalQuery → Option Pair
  | .isConst n g false => some (n,g)
  | _ => none

def guarded_isConstFalse {a : Answers} (w : Witnesses a) :
    BoolLinearWitness LocalQuery.encode
      (fun q => ((select_isConstFalse q).map a.isConstFalse).getD false) :=
  PrefixGuard.guardedWitness w.isConstFalse [false,true,true,false] LocalQuery.encode select_isConstFalse
    (by
      intro q y h
      cases q <;> simp_all [select_isConstFalse, LocalQuery.encode, pairEncoding, List.append_assoc]
      all_goals first
      | subst y; rfl
      | split at h <;> simp_all [LocalQuery.encode, pairEncoding, List.append_assoc]
        subst y; rfl)
    (by
      intro q h
      cases q <;> simp_all [select_isConstFalse, LocalQuery.encode, PrefixGuard.headerMatches]
      all_goals split at h <;> simp_all [LocalQuery.encode, PrefixGuard.headerMatches])

def select_isConstTrue : LocalQuery → Option Pair
  | .isConst n g true => some (n,g)
  | _ => none

def guarded_isConstTrue {a : Answers} (w : Witnesses a) :
    BoolLinearWitness LocalQuery.encode
      (fun q => ((select_isConstTrue q).map a.isConstTrue).getD false) :=
  PrefixGuard.guardedWitness w.isConstTrue [false,true,true,true] LocalQuery.encode select_isConstTrue
    (by
      intro q y h
      cases q <;> simp_all [select_isConstTrue, LocalQuery.encode, pairEncoding, List.append_assoc]
      all_goals first
      | subst y; rfl
      | split at h <;> simp_all [LocalQuery.encode, pairEncoding, List.append_assoc]
        subst y; rfl)
    (by
      intro q h
      cases q <;> simp_all [select_isConstTrue, LocalQuery.encode, PrefixGuard.headerMatches]
      all_goals split at h <;> simp_all [LocalQuery.encode, PrefixGuard.headerMatches])

def select_isNeg : LocalQuery → Option Pair
  | .isNeg n g => some (n,g)
  | _ => none

def guarded_isNeg {a : Answers} (w : Witnesses a) :
    BoolLinearWitness LocalQuery.encode
      (fun q => ((select_isNeg q).map a.isNeg).getD false) :=
  PrefixGuard.guardedWitness w.isNeg [true,false,false] LocalQuery.encode select_isNeg
    (by
      intro q y h
      cases q <;> simp_all [select_isNeg, LocalQuery.encode, pairEncoding, List.append_assoc]
      all_goals first
      | subst y; rfl
      | split at h <;> simp_all [LocalQuery.encode, pairEncoding, List.append_assoc]
        subst y; rfl)
    (by
      intro q h
      cases q <;> simp_all [select_isNeg, LocalQuery.encode, PrefixGuard.headerMatches]
      all_goals split at h <;> simp_all [LocalQuery.encode, PrefixGuard.headerMatches])

def select_isThreshold : LocalQuery → Option Triple
  | .isThreshold n g k => some (n,g,k)
  | _ => none

def guarded_isThreshold {a : Answers} (w : Witnesses a) :
    BoolLinearWitness LocalQuery.encode
      (fun q => ((select_isThreshold q).map a.isThreshold).getD false) :=
  PrefixGuard.guardedWitness w.isThreshold [true,false,true] LocalQuery.encode select_isThreshold
    (by
      intro q y h
      cases q <;> simp_all [select_isThreshold, LocalQuery.encode, NumericQueries.encoding, List.append_assoc]
      all_goals first
      | subst y; rfl
      | split at h <;> simp_all [LocalQuery.encode, NumericQueries.encoding, List.append_assoc]
        subst y; rfl)
    (by
      intro q h
      cases q <;> simp_all [select_isThreshold, LocalQuery.encode, PrefixGuard.headerMatches]
      all_goals split at h <;> simp_all [LocalQuery.encode, PrefixGuard.headerMatches])

def select_edge : LocalQuery → Option Triple
  | .edge n g h => some (n,g,h)
  | _ => none

def guarded_edge {a : Answers} (w : Witnesses a) :
    BoolLinearWitness LocalQuery.encode
      (fun q => ((select_edge q).map a.edge).getD false) :=
  PrefixGuard.guardedWitness w.edge [true,true,false] LocalQuery.encode select_edge
    (by
      intro q y h
      cases q <;> simp_all [select_edge, LocalQuery.encode, NumericQueries.encoding, List.append_assoc]
      all_goals first
      | subst y; rfl
      | split at h <;> simp_all [LocalQuery.encode, NumericQueries.encoding, List.append_assoc]
        subst y; rfl)
    (by
      intro q h
      cases q <;> simp_all [select_edge, LocalQuery.encode, PrefixGuard.headerMatches]
      all_goals split at h <;> simp_all [LocalQuery.encode, PrefixGuard.headerMatches])

end RV.Extensions.UniformTC0.Routes.Machines.LocalCases
