import Ecma.Gen.Es2026.Clauses.EcmascriptSpecificationTypes
import Ecma.Gen.Es2026.Clauses.TypedarrayObjects
import EcmaEngine.PrimTest

/-!
# Steps that a test runs

What the tests of corrected steps share: the kernel runs an algorithm of the standard with each profile, and what the algorithm calls and
is not about the test only gives a value.
-/

namespace EcmaEngine.StepsTest

open Ecma Ecma.Notation Machine EcmaEngine.Test

/-! ## Steps, and how they end -/

/-- “Let _x_ be” an object with these slots. -/
def object (x : Name) (slots : List (Name × Expr)) : List Notation.Step :=
  .let_ 1 x (.prim .newObject [.list (slots.map fun (f, _) => .lit (.field f))]) :: slots.map fun (f, e) => .set 1 (.field (var x) f) e

/-- An execution context with a realm for errors: the prototype of a *TypeError* is an object there, and that of a *RangeError* is
*null*. -/
def inRealm : List Notation.Step := [
  .let_ 1 n%"realm" (.record n%"Realm Record" [n%"Intrinsics"] [
    .record n%"Record" [n%"TypeError.prototype", n%"RangeError.prototype"] [.prim .newObject [.list []], .lit .null]]),
  .let_ 1 n%"context" (.prim .newContext []),
  .set 1 (.prim .component [var n%"context", .lit (.enum n%"Realm")]) (var n%"realm"),
  .act 1 .pushContext [var n%"context"]]

/-- What comes of these steps, which return the value of _e_. -/
def main (steps : List Notation.Step) (e : Expr) : Alg :=
  { alg n%"Main" [] (inRealm ++ steps ++ [.return_ 2 e]) with completion := true }

/-- What a value is. -/
inductive What where
  | undefined | integer (n : Int) | number (x : Binary64) | bigint (n : Int) | object | typeError | rangeError | other
deriving DecidableEq

/-- How the steps end. -/
inductive End where
  | returns (v : What) | throws (v : What) | stops
deriving DecidableEq

def what {p : Profile} (σ : (model p).Store) : Value (model p) → What
  | .undefined => .undefined
  | .math (.int n) => .integer n
  | .num x => .number x
  | .big n => .bigint n
  | .obj o => match (model p).field σ o n%"ErrorData", (model p).field σ o n%"Prototype" with
    | .absent, _ => .object
    | _, .null => .rangeError
    | _, _ => .typeError
  | _ => .other

/-- How a run of `main` ends, with a profile and with these algorithms. -/
def endOf (p : Profile) (algs : List Alg) (main : Alg) : End :=
  let P := lower
    { algs := .ofEntries ((main :: Ecma.Gen.Es2026.«ThrowCompletion» :: PrimTest.completion :: algs).map fun a => (a.id, a))
      tables := .ofEntries [(n%"table-the-typedarray-constructors:Constructor Name and Intrinsic:Element Size",
        Ecma.Gen.Es2026.«table-the-typedarray-constructors:Constructor Name and Intrinsic:Element Size»)]
      symbols := [n%"Symbol.replace"] } PrimTest.parser
  match start P (host p) n%"Main" [] (0 : Nat) with
  | .error _ => .stops
  | .ok c => match run 1000 P (host p) c [] with
    | .done (.completion t v _) c _ => match Nat.beq t n%"throw" with
      | true => .throws (what c.store v)
      | false => .returns (what c.store v)
    | _ => .stops

/-- How it ends with each profile, in this order: V8, SpiderMonkey, JavaScriptCore, test262, and ES2026's text (`strict-spec`). -/
def byProfile (algs : List Alg) (main : Alg) : List End :=
  [Profile.v8, .spidermonkey, .javascriptcore, .test262, .strictSpec].map fun p => endOf p algs main

/-- An operation that gives a value. -/
def gives (id : Name) (params : List Name) (e : Expr) : Alg := alg id params [.return_ 1 e]

/-- An operation that can throw: the value is an exception, or what it gives. -/
def completes (id : Name) (params : List Name) (e : Expr) : Alg := { gives id params e with completion := true }

/-- A call of a built-in function, for an object with these slots as the *this* value. -/
def calls (behaviour : Name) (slots : List (Name × Expr)) (args : List Expr) : Alg :=
  main (object n%"O" slots ++ [.let_ 1 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm behaviour), .list []])])
    (.prim .evaluateBuiltin [var n%"F", var n%"O", .list args, none_])

def field (x f : Name) : Expr := .field (var x) f

/-- “ThrowCompletion(7)”: where the steps get to something that no test needs. -/
def seven : Expr := .call n%"ThrowCompletion" [num 7]

end EcmaEngine.StepsTest
