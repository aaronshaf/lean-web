import EcmaEngine.Everywhere

/-!
# What an algorithm uses

The uses of fields, slots, operations, errors and intrinsic objects in the steps of an algorithm, each as one number, and the errors that it throws. Who may use what is in `UsesTest`; this module has no theorem, so that
who asks for another program doesn't wait for that. -/

namespace EcmaEngine.UsesTest

open Ecma Ecma.Notation Everywhere

/-! ## What a use is -/

/-- The ways to use something that has a name. -/
inductive Way where
  /-- `_x_.[[F]]`: a field, or an internal slot, is read. -/
  | reads
  /-- "Set _x_.[[F]] to …" -/
  | sets
  /-- `[[F]]` in a list of the internal slots that a new object gets. -/
  | gives
  /-- "_x_ has a [[F]] internal slot", or a field. -/
  | asks
  /-- `F(…)`, a call of an operation. -/
  | calls
  /-- `_env_.F(…)`, a call of a method of a Record. -/
  | callsMethod
  /-- `_O_.[[F]](…)`, a call of an internal method of an object. -/
  | callsInternal
  /-- "Throw a *TypeError* exception", "a newly created *TypeError* object". -/
  | makesError
  /-- One of the primitives that change an object's properties, or that normalize Strings. -/
  | does
  /-- `%X%`: a step names an intrinsic object. -/
  | names
deriving DecidableEq

/-- A use of something as one number, so that a table finds it. -/
def use (way : Way) (x : Name) : Name :=
  let n := match way with
    | .reads => 0 | .sets => 1 | .gives => 2 | .asks => 3 | .calls => 4 | .callsMethod => 5 | .callsInternal => 6 | .makesError => 7 | .does => 8 | .names => 9
  x * 16 + n

/-- The names of some primitives. -/
def nameOfPrim : Prim → Option Name
  | .normalize => some n%"normalize"
  | .localeCompare => some n%"localeCompare"
  | .listSeparator => some n%"listSeparator"
  | .timeZoneName => some n%"timeZoneName"
  | .newSymbol => some n%"newSymbol"
  | _ => none

def nameOfAction : Action → Option Name
  | .createDataProperty | .createAccessorProperty => some n%"createProperty"
  | .replaceWithAccessor | .replaceWithData | .setAttributes => some n%"changeProperty"
  | .removeOwnProperty => some n%"removeProperty"
  | _ => none

def ofExpr : Expr → List Name
  | .field _ f => [use .reads f]
  | .lit (.field f) => [use .gives f]
  | .lit (.intrinsic x) => [use .names x]
  | .call f _ => [use .calls f]
  | .method _ m _ => [use .callsMethod m]
  | .internalMethod _ m _ => [use .callsInternal m]
  | .prim .newError (.lit (.enum x) :: _) => [use .makesError x]
  | .prim p _ => ((nameOfPrim p).map (use .does)).toList
  | _ => []

def ofCond : Cond → List Name
  | .hasSlot _ f | .hasField _ f => [use .asks f]
  | _ => []

def ofStep : Step → List Name
  | .set _ (.field _ f) _ => [use .sets f]
  | .throw_ _ x => [use .makesError x]
  | .act _ a _ => ((nameOfAction a).map (use .does)).toList
  | _ => []

/-- All uses in an algorithm. -/
def usesOf (a : Alg) : List Name := found { expr := ofExpr, cond := ofCond, step := ofStep } a

/-- The errors that a step throws or creates. -/
def errors : Look Name := {
  expr := fun | .prim .newError (.lit (.enum x) :: _) => [x] | _ => []
  step := fun | .throw_ _ x => [x] | _ => [] }

/-- The errors of §20.5.5 but EvalError, and AggregateError (§20.5.7). -/
def isThrown (x : Name) : Bool := [n%"RangeError", n%"ReferenceError", n%"SyntaxError", n%"TypeError", n%"URIError", n%"AggregateError"].contains x

end EcmaEngine.UsesTest
