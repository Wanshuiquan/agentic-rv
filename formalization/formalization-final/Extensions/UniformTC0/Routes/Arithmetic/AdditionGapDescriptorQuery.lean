module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapMachine
public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect
public import Extensions.UniformTC0.Routes.Machines.PowerAffineRun

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
open RV.Extensions Machines Machines.NumericExpression
open Formula.DescriptorQueryMachine
noncomputable section

/-- Fixed-schema runtime state for the padded carry-lookahead source. -/
@[ext] structure State where
  level : Nat
  leftWidth : Nat
  rightWidth : Nat
  stage : Nat
  fuel : Nat
  tag : Nat
  column : Nat
  source : Nat
  variant : Nat
  gap : Nat
  value : Nat

def fields (s : State) : Fin 11 → Nat :=
  ![2^s.level,s.leftWidth,s.rightWidth,s.stage,s.fuel,s.tag,s.column,
    s.source,s.variant,s.gap,s.value]
abbrev encoding := nodeEncoding fields
abbrev childEnc := childEncoding fields

abbrev E := Expr 11 3
abbrev CE := Expr 12 3

def fieldW (i : Fin 11) : WordLinearWitness encoding Computability.encodeNat
    (fun s => fields s i) :=
  (RecordProjection.witness i).reindex encoding fields (by intro s; rfl)

def env : Environment encoding 11 3 where
  value := fun i s => fields s i
  exponent := ![State.level, fun _ => 2, fun s => 3*s.level+6]
  valueMachine := fieldW
  powerMachine := by
    intro i
    refine Fin.cases (fieldW 0) ?_ i
    intro j
    refine Fin.cases ?_ ?_ j
    · exact ((WordConstant.witness encoding (Computability.encodeNat 4)).outputCongr
        Computability.encodeNat (fun _ : State => 2^2) (by intro s; rfl))
    · intro q
      refine Fin.cases ?_ (fun z => Fin.elim0 z) q
      let P := (fieldW 0).outputCongr (fun k => Computability.encodeNat (2^k))
        State.level (by intro s; rfl)
      let A := (PowerAffine.witness 0 0 3 6).reindex
        (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
      exact (P.comp A).outputCongr Computability.encodeNat
        (fun s => 2^(3*s.level+6)) (by intro s; rfl)

def childEnv : Environment childEnc 12 3 where
  value := fun i q => Fin.append (fields q.1) ![q.2] i
  exponent := ![fun q => q.1.level, fun _ => 2, fun q => 3*q.1.level+6]
  valueMachine := fun i => (RecordProjection.witness i).reindex childEnc
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)
  powerMachine := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact (RecordProjection.witness (0 : Fin 12)).reindex childEnc
        (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact ((WordConstant.witness childEnc (Computability.encodeNat 4)).outputCongr
          Computability.encodeNat (fun _ : State × Nat => 2^2) (by intro q; rfl))
      · intro z
        refine Fin.cases ?_ (fun q => Fin.elim0 q) z
        let P := ((RecordProjection.witness (0 : Fin 12)).reindex childEnc
          (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)).outputCongr
            (fun k => Computability.encodeNat (2^k)) (fun q => q.1.level) (by intro q; rfl)
        let A := (PowerAffine.witness 0 0 3 6).reindex
          (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
        exact (P.comp A).outputCongr Computability.encodeNat
          (fun q => 2^(3*q.1.level+6)) (by intro q; rfl)

-- Common conditional combinators and canonical-input tests.
def eqE (a b yes no : Expr m p) : Expr m p := .ifEqual a b yes no
def ltE (a b yes no : Expr m p) : Expr m p := .ifLess a b yes no

def columnsE : E := ltE (.field 1) (.field 2) (.add (.field 2) (.literal 1))
  (.add (.field 1) (.literal 1))
def inputTag : E := eqE (.field 5) (.literal 0) (.literal 1)
  (eqE (.field 5) (.literal 1) (.literal 2) (.literal 0))
def inputSide : E := eqE inputTag (.literal 1)
  (ltE (.field 6) (.field 1) (.literal 1) (.literal 0))
  (eqE inputTag (.literal 2)
    (ltE (.field 6) (.field 2) (.literal 2) (.literal 0)) (.literal 0))

def activeTag : E := ltE (.field 5) (.literal 11) (.literal 1) (.literal 0)
def negTag : E := eqE (.field 5) (.literal 6) (.literal 1)
  (eqE (.field 5) (.literal 7) (.literal 1)
    (eqE (.field 5) (.literal 8) (.literal 1) (.literal 0)))
def cutoffGate : E := eqE (.field 5) (.literal 2) (.literal 2)
  (eqE (.field 5) (.literal 4) (.field 9)
    (eqE (.field 5) (.literal 9) (.literal 3) (.literal 1)))

def kindExpr : E := eqE (.field 3) (.literal 1) (.literal 0)
  (eqE (.field 3) (.literal 2) (.literal 1)
    (eqE inputSide (.literal 0)
      (eqE inputTag (.literal 0)
        (eqE activeTag (.literal 1)
          (eqE (.field 4) (.literal 0) (.literal 1)
            (eqE negTag (.literal 1) (.literal 2) (.literal 3)))
          (.literal 1))
        (.literal 1))
      (.literal 0)))
def arityExpr : E := eqE (.field 3) (.literal 0)
  (eqE inputTag (.literal 0)
    (eqE activeTag (.literal 1)
      (eqE (.field 4) (.literal 0) (.literal 0)
        (eqE negTag (.literal 1) (.literal 1) (.power 2)))
      (.literal 0))
    (.literal 0)) (.literal 0)
def cutoffExpr : E := eqE kindExpr (.literal 3) cutoffGate (.literal 0)
def inputExpr : E := eqE (.field 3) (.literal 1) (.field 10)
  (eqE inputSide (.literal 1) (.field 6)
    (eqE inputSide (.literal 2) (.add (.field 1) (.field 6)) (.literal 0)))
def constantExpr : E := eqE (.field 3) (.literal 2) (.field 10)
  (eqE (.field 4) (.literal 0)
    (eqE negTag (.literal 1) (.literal 1)
      (eqE cutoffGate (.literal 0) (.literal 1) (.literal 0))) (.literal 0))

-- Decode a child slot in the cap,4,cap,cap,16 mixed radix.
def cGap : CE := .low 0 (.field 11)
def cAfterGap : CE := .high 0 (.field 11)
def cVariant : CE := .low 1 cAfterGap
def cAfterVariant : CE := .high 1 cAfterGap
def cSource : CE := .low 0 cAfterVariant
def cAfterSource : CE := .high 0 cAfterVariant
def cColumn : CE := .low 0 cAfterSource
def cTag : CE := .high 0 cAfterSource
def cColumns : CE := ltE (.field 1) (.field 2) (.add (.field 2) (.literal 1))
  (.add (.field 1) (.literal 1))
def cValidGap : CE := ltE cSource cColumn
  (eqE (.add cSource cGap) cColumn (.literal 1) (.literal 0))
  (eqE cGap (.literal 0) (.literal 1) (.literal 0))
def cValid : CE := ltE cTag (.literal 16)
  (ltE cColumn cColumns (ltE cSource cColumns cValidGap (.literal 0)) (.literal 0)) (.literal 0)
def canonicalChild (tag : Nat) : CE := eqE cTag (.literal tag)
  (eqE cSource (.literal 0) (eqE cVariant (.literal 0) (.literal 1) (.literal 0)) (.literal 0)) (.literal 0)
def sameColumn : CE := eqE cColumn (.field 6) (.literal 1) (.literal 0)

def parentSourceZero : CE := eqE (.field 7) (.literal 0) (.literal 1) (.literal 0)
def parentVariantZero : CE := eqE (.field 8) (.literal 0) (.literal 1) (.literal 0)
def parentCanonical : CE := eqE parentSourceZero (.literal 1) parentVariantZero (.literal 0)

def edge23 : CE := eqE parentCanonical (.literal 1)
  (eqE sameColumn (.literal 1)
    (eqE (canonicalChild 0) (.literal 1) (.literal 1)
      (eqE (canonicalChild 1) (.literal 1) (.literal 1) (.literal 0))) (.literal 0))
  (.literal 0)
def edge4 : CE := eqE parentVariantZero (.literal 1)
  (ltE (.field 7) (.field 6)
    (eqE cTag (.literal 2)
      (eqE cColumn (.field 7)
        (eqE cSource (.literal 0)
          (eqE cVariant (.literal 0) (.literal 1) (.literal 0)) (.literal 0))
        (.literal 0))
      (eqE cTag (.literal 3)
        (ltE (.field 7) cColumn
          (ltE cColumn (.field 6)
            (eqE cSource (.literal 0)
              (eqE cVariant (.literal 0) (.literal 1) (.literal 0)) (.literal 0))
            (.literal 0))
          (.literal 0))
        (.literal 0)))
    (.literal 0))
  (.literal 0)
def edge5 : CE := eqE parentCanonical (.literal 1)
  (eqE cTag (.literal 4)
    (eqE cColumn (.field 6) (ltE cSource (.field 6)
      (eqE cVariant (.literal 0) (.literal 1) (.literal 0)) (.literal 0)) (.literal 0))
    (.literal 0))
  (.literal 0)

def edgeNeg (childTag : Nat) : CE := eqE sameColumn (.literal 1)
  (eqE (canonicalChild childTag) (.literal 1) (.literal 1) (.literal 0)) (.literal 0)
def parityAllowed (v childTag : Nat) : Bool :=
  match v, childTag with
  | 0,0 | 1,1 | 2,5 | 3,0 | 3,1 | 3,5 => true
  | 0,7 | 0,8 | 1,6 | 1,8 | 2,6 | 2,7 => true
  | _,_ => false
def parityFor (v : Nat) : CE :=
  let allowed : List Nat := [0,1,5,6,7,8].filter (parityAllowed v)
  allowed.foldr (fun t rest => eqE (canonicalChild t) (.literal 1) (.literal 1) rest) (.literal 0)
def edge9 : CE := eqE parentSourceZero (.literal 1)
  (eqE sameColumn (.literal 1)
  (eqE (.field 8) (.literal 0) (parityFor 0)
    (eqE (.field 8) (.literal 1) (parityFor 1)
      (eqE (.field 8) (.literal 2) (parityFor 2) (parityFor 3)))) (.literal 0)) (.literal 0)
def edge10 : CE := eqE parentCanonical (.literal 1)
  (eqE cTag (.literal 9)
  (eqE cColumn (.field 6) (eqE cSource (.literal 0) (.literal 1) (.literal 0)) (.literal 0)) (.literal 0)) (.literal 0)
def edgeBit : CE := eqE (.field 5) (.literal 2) edge23
  (eqE (.field 5) (.literal 3) edge23
    (eqE (.field 5) (.literal 4) edge4
      (eqE (.field 5) (.literal 5) edge5
        (eqE (.field 5) (.literal 6) (edgeNeg 0)
          (eqE (.field 5) (.literal 7) (edgeNeg 1)
            (eqE (.field 5) (.literal 8) (edgeNeg 5)
              (eqE (.field 5) (.literal 9) edge9
                (eqE (.field 5) (.literal 10) edge10 (.literal 0)))))))))

def cNegTag : CE := eqE (.field 5) (.literal 6) (.literal 1)
  (eqE (.field 5) (.literal 7) (.literal 1)
    (eqE (.field 5) (.literal 8) (.literal 1) (.literal 0)))

def nextStage : CE := eqE cNegTag (.literal 1) (.literal 0)
  (eqE cValid (.literal 1) (eqE edgeBit (.literal 1) (.literal 0) (.literal 2)) (.literal 2))
def nextTag : CE := eqE cNegTag (.literal 1)
  (eqE (.field 5) (.literal 6) (.literal 0)
    (eqE (.field 5) (.literal 7) (.literal 1) (.literal 5))) cTag
def nextColumn : CE := eqE cNegTag (.literal 1) (.field 6) cColumn
def nextSource : CE := eqE cNegTag (.literal 1) (.literal 0) cSource
def nextVariant : CE := eqE cNegTag (.literal 1) (.literal 0) cVariant
def nextGap : CE := eqE cNegTag (.literal 1) (.field 6) cGap

def childRecord : Fin 11 → CE :=
  ![.field 0,.field 1,.field 2,nextStage,.predecessor (.field 4),nextTag,
    nextColumn,nextSource,nextVariant,nextGap,.literal 0]

def child (s : State) (slot : Nat) : State :=
  ⟨s.level,s.leftWidth,s.rightWidth,childEnv.evaluate nextStage (s,slot),
    childEnv.evaluate (.predecessor (.field 4)) (s,slot),childEnv.evaluate nextTag (s,slot),
    childEnv.evaluate nextColumn (s,slot),childEnv.evaluate nextSource (s,slot),
    childEnv.evaluate nextVariant (s,slot),childEnv.evaluate nextGap (s,slot),0⟩

def childMachine : WordLinearWitness childEnc encoding (fun q => child q.1 q.2) :=
  (childEnv.compileRecord 11 childRecord).outputCongr encoding
    (fun q => child q.1 q.2) (by intro q; rfl)

def powerMachine (d : Nat) : WordLinearWitness encoding Computability.encodeNat
    (fun s => 2^((3*s.level+6)*d)) := by
  let P := (fieldW 0).outputCongr (fun k => Computability.encodeNat (2^k))
    State.level (by intro s; rfl)
  let A := (PowerAffine.witness 0 0 (3*d) (6*d)).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^((3*s.level+6)*d)) (by intro s; simp only [Function.comp_apply, id_eq]; congr 2 <;> ring)

def descriptor : Descriptor State 11 where
  fields := fields
  tag := env.evaluate kindExpr
  arity := env.evaluate arityExpr
  cutoff := env.evaluate cutoffExpr
  inputIndex := env.evaluate inputExpr
  constantBit := env.evaluate constantExpr
  child := child
  exponent s := 3*s.level+6
  tagMachine := env.compile kindExpr
  arityMachine := env.compile arityExpr
  cutoffMachine := env.compile cutoffExpr
  inputMachine := env.compile inputExpr
  constantMachine := env.compile constantExpr
  childMachine := childMachine
  powerMachine := powerMachine

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
