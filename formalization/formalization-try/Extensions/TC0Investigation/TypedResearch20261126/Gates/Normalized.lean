module

public import Extensions.TC0Investigation.TypedResearch20261126.Gates.Transitions

@[expose] public section

set_option maxHeartbeats 4000000

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Gates

def pushWord (w : Int) (b : Bool) : List Int :=
  (if b then [3*w,5*w] else [4*w,4*w]) ++ [4*w,4*w+4]

def orWord (w : Int) : List Int := [3*w,7*w,w,3*w,4*w,4*w+4]

def andWord (w : Int) : List Int := [11*w,3*w,7*w,w,3*w,3*w+4]

theorem typedFold_pushWord (w r : Int) (hr : 5 ≤ r) (hrw : r ≤ w-5)
    (b : Bool) (k : Nat) :
    typedFold (pushWord w b) (false,r,k) =
      (false,r+(if b then 2*w else 0),k+2) := by
  cases b <;> simp (disch := omega) only [pushWord,typedFold, List.foldl_cons, List.foldl_nil, List.cons_append, List.nil_append, typedStep, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ite_eq_left, ite_eq_right, Prod.mk.injEq] <;> simp_all <;> omega

theorem typedFold_orWord (w r : Int) (hr : 5 ≤ r) (hrw : r ≤ w-5)
    (b c : Bool) (k : Nat) :
    typedFold (orWord w)
      (false,r+(if b then 2*w else 0)+(if c then 8*w else 0),k) =
      (false,r+(if b || c then 2*w else 0),k+2) := by
  cases b <;> cases c <;>
    simp (disch := omega) only [orWord,typedFold, List.foldl_cons, List.foldl_nil, List.cons_append, List.nil_append, typedStep, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ite_eq_left, ite_eq_right, Prod.mk.injEq] <;> simp_all <;> omega

theorem typedFold_andWord (w r : Int) (hr : 5 ≤ r) (hrw : r ≤ w-5)
    (b c : Bool) (k : Nat) :
    typedFold (andWord w)
      (false,r+(if b then 2*w else 0)+(if c then 8*w else 0),k) =
      (false,r+(if b && c then 2*w else 0),k+2) := by
  cases b <;> cases c <;>
    simp (disch := omega) only [andWord,typedFold, List.foldl_cons, List.foldl_nil, List.cons_append, List.nil_append, typedStep, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ite_eq_left, ite_eq_right, Prod.mk.injEq] <;> simp_all <;> omega

macro "typed_gate_safe_step" : tactic => `(tactic|
  constructor <;> first
    | (solve | norm_num [typedSafeStep] <;> omega)
    | (simp (disch := omega) only [typedStep, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false, ite_eq_left, ite_eq_right]))

theorem typedSafeFold_pushWord (w r : Int) (hr : 5 ≤ r) (hrw : r ≤ w-5)
    (heven : w % 2 = 0) (b : Bool) (k : Nat) :
    typedSafeFold (false,r,k) (pushWord w b) := by
  cases b <;> simp only [pushWord, Bool.false_eq_true, ite_true, ite_false,
    List.cons_append, List.nil_append]
  all_goals
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    exact True.intro

theorem typedSafeFold_orWord (w r : Int) (hr : 5 ≤ r) (hrw : r ≤ w-5)
    (heven : w % 2 = 0) (b c : Bool) (k : Nat) :
    typedSafeFold (false,r+(if b then 2*w else 0)+(if c then 8*w else 0),k)
      (orWord w) := by
  cases b <;> cases c <;> simp only [orWord, Bool.false_eq_true, ite_true, ite_false]
  all_goals
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    exact True.intro

theorem typedSafeFold_andWord (w r : Int) (hr : 5 ≤ r) (hrw : r ≤ w-5)
    (heven : w % 2 = 0) (b c : Bool) (k : Nat) :
    typedSafeFold (false,r+(if b then 2*w else 0)+(if c then 8*w else 0),k)
      (andWord w) := by
  cases b <;> cases c <;> simp only [andWord, Bool.false_eq_true, ite_true, ite_false]
  all_goals
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    typed_gate_safe_step
    exact True.intro

end RV.Extensions.TC0Investigation.TypedResearch20261126.Gates
