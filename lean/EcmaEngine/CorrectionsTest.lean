import Ecma.Gen.Es2026.Clauses.ArraybufferObjects
import Ecma.Gen.Es2026.Clauses.AtomicsObject
import Ecma.Gen.Es2026.Clauses.BuiltInExoticObjectInternalMethodsAndSlots
import Ecma.Gen.Es2026.Clauses.EcmascriptSpecificationTypes
import Ecma.Gen.Es2026.Clauses.SharedarraybufferObjects
import Ecma.Gen.Es2026.Clauses.TestingAndComparisonOperations
import Ecma.Gen.Es2026.Clauses.TypeConversion
import Ecma.Gen.Es2026.Clauses.TypedarrayObjects
import Ecma.Meta.Decide
import EcmaEngine.PrimTest

/-!
# Corrections of steps

The kernel runs steps that are generated differently from how ES2026 writes them (spec 010 FR7, DIFFERENCES.md), those of a
profile with each profile. What they call and is not about the correction only gives a value here. What a program sees of
corrections is in `tests/profiles/` and in test262.
-/

namespace EcmaEngine.CorrectionsTest

open Ecma Ecma.Notation Machine EcmaEngine.Test

/-! ## `==` with a Boolean -/

/-- ToPrimitive of an object whose conversion throws: “Return ThrowCompletion(7).” -/
def throwingToPrimitive : Alg :=
  { id := n%"ToPrimitive", clause := n%"test", params := [{ name := n%"input" }], completion := true
    body := .steps [.return_ 1 (.call n%"ThrowCompletion" [num 7])] }

/-- `x == O`, or `O == x`, for an object _O_ and a literal. -/
def compare (id : Name) (x : Lit) (first : Bool) : Alg :=
  let args := match first with | true => [.lit x, var n%"O"] | false => [var n%"O", .lit x]
  { id, clause := n%"test", params := [], completion := true
    body := .steps [.let_ 1 n%"O" (.prim .newObject [.list []]), .return_ 2 (.call n%"IsLooselyEqual" args)] }

/-- ES2026's `==`, with these comparisons. -/
def program : Machine.Program :=
  lower { algs := .ofEntries ([Ecma.Gen.Es2026.«IsLooselyEqual», Ecma.Gen.Es2026.«SameType», Ecma.Gen.Es2026.«ToNumber»,
    Ecma.Gen.Es2026.«ThrowCompletion», throwingToPrimitive, compare n%"BooleanFirst" (.bool true) true, compare n%"BooleanLast" (.bool false) false].map
      fun a => (a.id, a)) } PrimTest.parser

/-- Whether an algorithm ends with an exception. -/
def throws (main : Name) : Bool :=
  match outcomeOf program 200 main [] with
  | .throws _ => true
  | _ => false

/-- spec 010 FR7, spec 011 FR4 (§7.2.13, steps 9 and 10): `true == o` and `o == false` give the program the exception that
the conversion of `o` throws. As ES2026 writes these steps, the run stops at an assertion. -/
theorem loosely_equal_throws : throws n%"BooleanFirst" = true ∧ throws n%"BooleanLast" = true := by kernel_decides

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
        Ecma.Gen.Es2026.«table-the-typedarray-constructors:Constructor Name and Intrinsic:Element Size»)] } PrimTest.parser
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

/-! ## Elements of a buffer that became shorter -/

/-- RevalidateAtomicAccess for the byte 12, in an Int32Array of a buffer that has so many bytes now. -/
def revalidate (bytes : Int) (length : Expr) : List End :=
  byProfile [Ecma.Gen.Es2026.«RevalidateAtomicAccess», Ecma.Gen.Es2026.«MakeTypedArrayWithBufferWitnessRecord»,
      Ecma.Gen.Es2026.«IsTypedArrayOutOfBounds», Ecma.Gen.Es2026.«TypedArrayElementSize», Ecma.Gen.Es2026.«IsDetachedBuffer»,
      Ecma.Gen.Es2026.«ArrayBufferByteLength», Ecma.Gen.Es2026.«IsGrowableSharedArrayBuffer», Ecma.Gen.Es2026.«IsSharedArrayBuffer»]
    (main (object n%"buffer" [(n%"ArrayBufferData", .prim .newDataBlock [num bytes]), (n%"ArrayBufferByteLength", num bytes)] ++
        object n%"array" [(n%"ViewedArrayBuffer", var n%"buffer"), (n%"ByteOffset", num 0), (n%"ArrayLength", length),
          (n%"TypedArrayName", .lit (.string u%"Int32Array"))])
      (.call n%"RevalidateAtomicAccess" [var n%"array", num 12]))

/-- spec 010 FR7 (§25.4.3.4, `atomics-after-a-resize`, `atomics-error-after-a-resize`): all four bytes of the element have to be there,
where ES2026 only asks for the first one. The error is a *RangeError*, as in the text, or a *TypeError* in V8 and JavaScriptCore; when
the array itself is out of bounds, it is a *TypeError* for all. -/
theorem elements_have_all_their_bytes :
    let auto : Expr := .lit (.enum n%"auto")
    revalidate 16 auto = .replicate 5 (.returns .other) ∧
    [revalidate 15 auto, revalidate 13 auto, revalidate 12 auto, revalidate 0 auto] =
      .replicate 4 [.throws .typeError, .throws .rangeError, .throws .typeError, .throws .rangeError, .throws .rangeError] ∧
    revalidate 15 (num 4) = .replicate 5 (.throws .typeError) := by
  kernel_decides

end EcmaEngine.CorrectionsTest
