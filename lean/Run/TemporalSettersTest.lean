import EcmaEngine.Everywhere
import Run.TemporalRunsTest

/-!
# Which steps of Temporal set a field

What `TemporalRecordsTest` asks of all steps of the program: which of them set a field with one of some names, and what kind of Record stands there. The kernel takes stock Lean
about fifteen seconds for each question, so they are asked in modules that are checked beside each other. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- What a step of an algorithm does to Records. -/
inductive Touch where
  /-- It makes a Record of this schema, with these values in the order of the table. -/
  | makes (schema : Name)
  /-- It sets this field of what this alias stands for. -/
  | sets (x f : Name)
  /-- It sets a field by a computed name. -/
  | setsAny
  /-- It sets a field of something that is no alias. -/
  | setsOther
deriving DecidableEq

/-- What an algorithm does to Records. -/
def touches : Look Touch := {
  expr := fun | .record k _ _ => [.makes k] | _ => []
  step := fun
    | .set _ (.field (.var x) f) _ => [.sets x f]
    | .set _ (.field _ _) _ => [.setsOther]
    | .act _ .setFieldNamed _ => [.setsAny]
    | _ => [] }

/-- The algorithms that set a field by a computed name. -/
def settersOfAny : List Name := (later.algs.toList.filter fun (_, a) => (found touches a).contains .setsAny).map (·.1)

/-- The steps that set one of some fields: the algorithm and the alias, or `none` for something that is no alias. -/
def settersOf (fs : List Name) : List (Name × Option Name) := later.algs.toList.flatMap fun (id, a) => (found { step := fun
  | .set _ (.field e f) _ => if fs.contains f then [(id, match e with | .var x => some x | _ => none)] else []
  | _ => [] } a : List (Name × Option Name))

/-- What an expression makes: a Record of a schema, or an object, for `n%"Object"`; the header of an operation says what it returns. -/
def madeBy : Expr → Option Name
  | .record k _ _ => some k
  | .returnIfAbrupt e | .mustBeNormal e => madeBy e
  | .call f _ => if Nat.beq f n%"OrdinaryCreateFromConstructor" then some n%"Object" else (later.algs.find? f).bind fun a => match a.returns with
    | .record k | .either [.completion .normal (.record k), .completion .throw_ .any] => some k
    | _ => none
  | _ => none

/-- Whether an alias of an algorithm only ever stands for a Record of this schema: as its parameter, and wherever it gets a value. -/
def isAlways (k : Name) (id x : Name) : Bool := match later.algs.find? id with
  | none => false
  | some a =>
    let given := a.params.filterMap fun p => if Nat.beq p.name x then some (match p.type with | .record k' => some k' | _ => none) else none
    let found := found { step := fun
      | .let_ _ y e | .set _ (.var y) e => if Nat.beq x y then [madeBy e] else []
      | .forEach _ y _ _ => if Nat.beq x y then [none] else []
      | .lets _ ys _ => if ys.contains x then [none] else []
      | _ => [] } a
    match given ++ found with
    | [] => false
    | ks => ks.all (· == some k)

/-- Whether every step that sets one of these fields sets that of another kind of Record, or of an object. -/
def onlyOthers (fs : List Name) (others : List Name) : Bool := (settersOf fs).all fun
  | (id, some x) => others.any fun k => isAlways k id x
  | (_, none) => false

end Run.TemporalTest
