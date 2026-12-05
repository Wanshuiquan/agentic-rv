module

public import Extensions.UniformTC0.Routes.Machines.FieldEncodingRun
public import Extensions.UniformTC0.Routes.Machines.WordPairWitness
public import Extensions.UniformTC0.Routes.Machines.WordConstant
public import Extensions.UniformTC0.Routes.Machines.WordConditional
public import Extensions.UniformTC0.Routes.Machines.PresburgerPredicates

@[expose] public section

open Computability

namespace RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter

def numericTriple {X : Type} {ix : X → List Bool} {f g h : X → Nat}
    (A : WordLinearWitness ix Computability.encodeNat f)
    (B : WordLinearWitness ix Computability.encodeNat g)
    (C : WordLinearWitness ix Computability.encodeNat h) :
    WordLinearWitness ix NumericQueries.encoding (fun x => (f x, g x, h x)) := by
  let AF := A.comp FieldEncoding.numeric
  let BF := B.comp FieldEncoding.numeric
  let CF := C.comp FieldEncoding.numeric
  let W := (AF.fork BF).fork CF
  exact W.outputCongr NumericQueries.encoding (fun x => (f x, g x, h x)) (by
    intro x
    rfl)

def numericPair {X : Type} {ix : X → List Bool} {f g : X → Nat}
    (A : WordLinearWitness ix Computability.encodeNat f)
    (B : WordLinearWitness ix Computability.encodeNat g) :
    WordLinearWitness ix NumericQueries.encoding (fun x => (f x, g x, 0)) := by
  let W := (A.comp FieldEncoding.numeric).fork (B.comp FieldEncoding.numeric)
  let W0 := W.appendConst [false]
  exact W0.outputCongr NumericQueries.encoding (fun x => (f x, g x, 0)) (by
    intro x
    rfl)

noncomputable def equal {X : Type} {ix : X → List Bool} {f g : X → Nat}
    (A : WordLinearWitness ix Computability.encodeNat f)
    (B : WordLinearWitness ix Computability.encodeNat g) :
    BoolLinearWitness ix (fun x => decide (f x = g x)) := by
  let P : PresburgerPredicates.Predicate := .eq 1 (-1) 0 0
  let W := (numericPair A B).thenBool P.tripleWitness
  exact W.congr (by
    intro x
    simp [W, P, PresburgerPredicates.Predicate.eval, AffineQueries.form]
    omega)

noncomputable def less {X : Type} {ix : X → List Bool} {f g : X → Nat}
    (A : WordLinearWitness ix Computability.encodeNat f)
    (B : WordLinearWitness ix Computability.encodeNat g) :
    BoolLinearWitness ix (fun x => decide (f x < g x)) := by
  let P : PresburgerPredicates.Predicate := .lt 1 (-1) 0 0
  let W := (numericPair A B).thenBool P.tripleWitness
  exact W.congr (by
    intro x
    simp [W, P, PresburgerPredicates.Predicate.eval, AffineQueries.form])

end RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter
