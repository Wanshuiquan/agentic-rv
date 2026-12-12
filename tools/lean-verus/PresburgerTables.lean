import CrvBlock5.RqcLIA

open Lean

namespace LeanVerus.Presburger

/-- Constructor layouts account for boxed Rust children, erased proof
arguments, stored de Bruijn indices and relation-argument vectors. -/
inductive Shape where
  | tuple (variant : String) (fields : List (String × Bool))
  | record (variant : String) (fields : List (String × String))

def Shape.names : Shape → List (String × Bool)
  | .tuple _ f => f
  | .record _ fields => fields.map (fun (_, v) => (v, false))

def child (v : String) : String × Bool := (v, true)
def plain (v : String) : String × Bool := (v, false)
def erased : String × Bool := ("_", false)

def shapeFor (type : Name) (ctor : Name) : Option Shape :=
  let v := ctor.getString!
  if type == ``CRV.IntPoly then
    match v with
    | "const" => some (.tuple "Const" [plain "n"])
    | "var" => some (.tuple "Var" [plain "v"])
    | "add" => some (.tuple "Add" [child "p", child "q"])
    | "sub" => some (.tuple "Sub" [child "p", child "q"])
    | "mul" => some (.tuple "Mul" [child "p", child "q"])
    | _ => none
  else if type == ``CRV.IntArithAtom then
    match v with
    | "cmp" => some (.record "Cmp" [("op","op"), ("lhs","p"), ("rhs","q")])
    | "congr" => some (.record "Congr" [("expr","p"), ("modulus","modulus"), ("","_"), ("rem","rem")])
    | _ => none
  else if type == ``CRV.ConstIntAffineExpr then
    match v with
    | "const" => some (.tuple "Const" [plain "n"])
    | "var" => some (.tuple "Var" [plain "v"])
    | "add" => some (.tuple "Add" [child "p", child "q"])
    | "sub" => some (.tuple "Sub" [child "p", child "q"])
    | "smul" => some (.tuple "Smul" [plain "n", child "p"])
    | _ => none
  else if type == ``CRV.ConstIntAtom then
    match v with
    | "cmp" => some (.record "Cmp" [("op","op"), ("lhs","p"), ("rhs","q")])
    | "congr" => some (.record "Congr" [("expr","p"), ("modulus","modulus"), ("","_"), ("rem","rem")])
    | _ => none
  else if type == ``CRV.ParametricLiaAtom then
    match v with
    | "cmp" => some (.record "Cmp" [("slope","slope"),("bound","bound"),("op","op")])
    | "congr" => some (.record "Congr" [("slope","slope"),("intercept","intercept"),
      ("modulus","modulus"),("", "_"),("rem","rem")])
    | _ => none
  else if type == ``CRV.ParametricLiaMatrix then
    match v with
    | "atom" => some (.tuple "Atom" [plain "a"])
    | "neg" => some (.tuple "Neg" [child "p"])
    | "conj" => some (.tuple "Conj" [child "p",child "q"])
    | "disj" => some (.tuple "Disj" [child "p",child "q"])
    | _ => none
  else if type == ``CRV.LiaExecutableQuery then
    match v with
    | "affine" => some (.tuple "Affine" [plain "p"])
    | "parametric" => some (.tuple "Parametric" [plain "p"])
    | "neg" => some (.tuple "Neg" [child "p"])
    | "conj" => some (.tuple "Conj" [child "p", child "q"])
    | "disj" => some (.tuple "Disj" [child "p", child "q"])
    | "adom" => some (.tuple "Adom" [child "p"])
    | "prev" => some (.tuple "Prev" [plain "i", child "p"])
    | "once" => some (.tuple "Once" [plain "i", child "p"])
    | "next" => some (.tuple "Next" [plain "i", child "p"])
    | "eventually" => some (.tuple "Eventually" [plain "i", child "p"])
    | "since" => some (.tuple "Since" [plain "i", child "p", child "q"])
    | "until" => some (.tuple "Until" [plain "i", child "p", child "q"])
    | _ => none
  else if type == ``CRV.IntFormula || type == ``CRV.LiaQueryPlan then
    match v with
    | "atom" => some (.tuple "Atom" [plain "a"])
    | "rel" => some (.record "Rel" [("rel","rel"),("args","args")])
    | "tp" => some (.tuple "Tp" [plain "v"])
    | "neg" => some (.tuple "Neg" [child "p"])
    | "conj" => some (.tuple "Conj" [child "p",child "q"])
    | "disj" => some (.tuple "Disj" [child "p",child "q"])
    | "prev" => some (.tuple "Prev" [plain "i",child "p"])
    | "once" => some (.tuple "Once" [plain "i",child "p"])
    | "next" => some (.tuple "Next" [plain "i",child "p"])
    | "eventually" => some (.tuple "Eventually" [plain "i",child "p"])
    | "since" => some (.tuple "Since" [plain "i",child "p",child "q"])
    | "until" => some (.tuple "Until" [plain "i",child "p",child "q"])
    | "exAdom" => some (.tuple "ExAdom" [child "p"])
    | "exZ" => some (.tuple "ExZ" [child "p"])
    | "adom" => some (.tuple "Adom" [child "p"])
    | "project" => some (.tuple "Project" [child "p"])
    | _ => none
  else none

def Shape.pattern (shape : Shape) (ty : String) (used : List String) : String :=
  let arg (name : String) := if used.contains name then name else "_"
  match shape with
  | .tuple ctor fields =>
      ty ++ "::" ++ ctor ++ "(" ++ String.intercalate ", " (fields.map (arg ∘ Prod.fst)) ++ ")"
  | .record ctor fields =>
      let kept := fields.filterMap fun (label, v) =>
        if !label.isEmpty && used.contains v then some (if label == v then label else label ++ ": " ++ v) else none
      ty ++ "::" ++ ctor ++ " { " ++ String.intercalate ", " (kept ++ [".."]) ++ " }"

def identifiers (s : String) : List String :=
  (s.map fun c => if c.isAlphanum || c == '_' then c else ' ').splitOn " "

end LeanVerus.Presburger
