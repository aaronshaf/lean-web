import Ecma.Gen.Es2026.Clauses.ArrayObjects
import Ecma.Gen.Es2026.Clauses.ArraybufferObjects
import Ecma.Gen.Es2026.Clauses.AtomicsObject
import Ecma.Gen.Es2026.Clauses.BuiltInExoticObjectInternalMethodsAndSlots
import Ecma.Gen.Es2026.Clauses.DataviewObjects
import Ecma.Gen.Es2026.Clauses.EcmascriptSpecificationTypes
import Ecma.Gen.Es2026.Clauses.Iteration
import Ecma.Gen.Es2026.Clauses.OrdinaryObjectInternalMethodsAndInternalSlots
import Ecma.Gen.Es2026.Clauses.PromiseObjects
import Ecma.Gen.Es2026.Clauses.RegexpRegularExpressionObjects
import Ecma.Gen.Es2026.Clauses.SharedarraybufferObjects
import Ecma.Gen.Es2026.Clauses.SourceText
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

/-! ## What the steps call -/

/-- An operation that gives a value. -/
def gives (id : Name) (params : List Name) (e : Expr) : Alg := alg id params [.return_ 1 e]

/-- An operation that can throw: the value is an exception, or what it gives. -/
def completes (id : Name) (params : List Name) (e : Expr) : Alg := { gives id params e with completion := true }

/-- A call of a built-in function, for an object with these slots as the *this* value. -/
def calls (behaviour : Name) (slots : List (Name × Expr)) (args : List Expr) : Alg :=
  main (object n%"O" slots ++ [.let_ 1 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm behaviour), .list []])])
    (.prim .evaluateBuiltin [var n%"F", var n%"O", .list args, none_])

def field (x f : Name) : Expr := .field (var x) f

/-! ## TypedArrays that became shorter -/

/-- An array of BigInts whose elements are gone after its length was read, and `Set`, which throws what it should store. -/
def gone : List Alg := [
  completes n%"ValidateTypedArray" [n%"O", n%"order"] (var n%"O"),
  gives n%"TypedArrayLength" [n%"taRecord"] (field n%"taRecord" n%"Length"),
  completes n%"ToIntegerOrInfinity" [n%"argument"] (.prim .toMath [var n%"argument"]),
  completes n%"ToBigInt" [n%"argument"] (var n%"argument"),
  gives n%"IsValidIntegerIndex" [n%"O", n%"index"] (.lit (.bool true)),
  completes n%"TypedArrayCreateSameType" [n%"exemplar", n%"length"] (var n%"exemplar"),
  completes n%"TypedArraySpeciesCreate" [n%"exemplar", n%"argumentList"] (var n%"exemplar"),
  completes n%"ToString" [n%"argument"] (var n%"argument"),
  completes n%"Get" [n%"O", n%"P"] none_,
  completes n%"Set" [n%"O", n%"P", n%"V", n%"Throw"] (.call n%"ThrowCompletion" [var n%"V"]),
  gives n%"IsCallable" [n%"argument"] (.lit (.bool true)),
  completes n%"Call" [n%"F", n%"V", n%"argumentsList"] (.lit (.bool true)),
  gives n%"ToBoolean" [n%"argument"] (var n%"argument")]

def slots : List (Name × Expr) := [(n%"Length", num 2), (n%"ContentType", .lit (.enum n%"bigint"))]

/-- spec 010 FR7 (§23.2.3.36, step 12.d; §23.2.3.10, step 11.a; `elements-that-are-gone`, `filter-keeps-zero`): `with(1, 5n)` and
`filter` store *undefined* for an element that is gone, which is no BigInt, so storing it throws, and the program gets the
exception. As ES2026 writes these steps, the run stops at an assertion. JavaScriptCore's `filter` stores 0 there. -/
theorem elements_that_are_gone :
    byProfile (Ecma.Gen.Es2026.«%TypedArray.prototype.with%» :: gone)
      (calls n%"%TypedArray.prototype.with%" slots [.lit (.number (.rational 1 1)), .lit (.bigint 5)]) =
        .replicate 5 (.throws .undefined) ∧
    byProfile (Ecma.Gen.Es2026.«%TypedArray.prototype.filter%» :: gone)
      (calls n%"%TypedArray.prototype.filter%" slots [none_, none_]) =
        [.throws .undefined, .throws .undefined, .throws (.bigint 0), .throws .undefined, .throws .undefined] := by
  kernel_decides

/-! ## A match from inside of a surrogate pair -/

/-- What `exec` with the flags `gu` gives for *"index"* or for *"0"*, which is a text and stands as its length here. It begins at this
*"lastIndex"*, in two characters beyond U+FFFF, that is, in four code units. The pattern matches `size` characters wherever it is asked. -/
def execAt (key : Utf16) (lastIndex size : Int) : List End :=
  let pattern : List Notation.Step := [.return_ 1 (.record n%"MatchState" [n%"EndIndex", n%"Captures"]
    [.prim .add [var n%"index", num size], .list []])]
  let regExp := object n%"R" [(n%"OriginalFlags", .lit (.string u%"gu")), (n%"RegExpMatcher", .call n%"MatcherOf" []),
    (n%"RegExpRecord", .record n%"RegExp Record" [n%"CapturingGroupsCount"] [num 0])]
  let value := match key == u%"index" with
    | true => var n%"V"
    | false => .prim .stringLength [var n%"V"]
  let keeps : Alg := { alg n%"CreateDataPropertyOrThrow" [n%"O", n%"P", n%"V"] [
    .if_ 1 (.is (var n%"P") (.lit (.string key))) [.set 2 (field n%"O" n%"Found") value] [], .return_ 3 none_] with completion := true }
  byProfile [Ecma.Gen.Es2026.«RegExpBuiltinExec», Ecma.Gen.Es2026.«GetStringIndex», Ecma.Gen.Es2026.«GetMatchString»,
      Ecma.Gen.Es2026.«StringToCodePoints», Ecma.Gen.Es2026.«CodePointAt», Ecma.Gen.Es2026.«UTF16SurrogatePairToCodePoint», keeps,
      gives n%"MatcherOf" [] (.closure false [{ name := n%"input" }, { name := n%"index" }] [] pattern),
      completes n%"Get" [n%"O", n%"P"] (num lastIndex), completes n%"ToLength" [n%"argument"] (.prim .toNumber [var n%"argument"]),
      completes n%"Set" [n%"O", n%"P", n%"V", n%"Throw"] none_, gives n%"HasGroupNames" [n%"R"] (.lit (.bool false)),
      completes n%"ArrayCreate" [n%"length"] (.prim .newObject [.list [.lit (.field n%"Found")]])]
    (main regExp (.field (.returnIfAbrupt
      (.call n%"RegExpBuiltinExec" [var n%"R", .lit (.string (.ofUnits [0xD83D, 0xDE00, 0xD83D, 0xDE01]))])) n%"Found"))

/-- spec 010 FR7 (§22.2.7.2, `last-index-inside-a-pair`): a match that begins between the two halves of a character has the whole
character, and its index is that of the first half. As ES2026 writes the steps, its text is the second half alone, and for a match of
nothing the run stops at an assertion. -/
theorem a_match_has_whole_characters :
    let same : What → List End := fun v => .replicate 5 (.returns v)
    (execAt u%"index" 1 1, execAt u%"0" 1 1) = (same (.number (.zero false)), same (.integer 2)) ∧
    (execAt u%"index" 1 0, execAt u%"0" 1 0) = (same (.number (.zero false)), same (.integer 0)) ∧
    (execAt u%"0" 2 1, execAt u%"0" 3 1) = (same (.integer 2), same (.integer 2)) := by
  kernel_decides

/-! ## An array of one element -/

/-- “ThrowCompletion(7)”: where the steps get to something that no test needs. -/
def seven : Expr := .call n%"ThrowCompletion" [num 7]

/-- `sort()` of an array with so many elements. -/
def sortOf (length : Int) : List End :=
  byProfile [Ecma.Gen.Es2026.«%Array.prototype.sort%», completes n%"ToObject" [n%"argument"] (var n%"argument"),
      completes n%"LengthOfArrayLike" [n%"obj"] (field n%"obj" n%"Length"),
      completes n%"SortIndexedProperties" [n%"obj", n%"len", n%"SortCompare", n%"holes"] seven]
    (calls n%"%Array.prototype.sort%" [(n%"Length", num length)] [none_])

/-- spec 010 FR7 (§23.1.3.30, `sort-of-one-element`): the only element of an array is neither read nor written. -/
theorem sort_of_one_element :
    sortOf 0 = .replicate 5 (.returns .object) ∧ sortOf 1 = .replicate 5 (.returns .object) ∧
    sortOf 2 = .replicate 5 (.throws (.integer 7)) := by
  kernel_decides

/-! ## What came after ES2026, by profile -/

/-- spec 010 FR7, spec 012 FR8, FR9 (§25.3.4.2, §25.3.4.3, `data-view-out-of-bounds`): the length and the start of a DataView that is out of
bounds. -/
theorem data_view_out_of_bounds :
    let algs := [Ecma.Gen.Es2026.«%get DataView.prototype.byteLength%», Ecma.Gen.Es2026.«%get DataView.prototype.byteOffset%»,
      Ecma.Gen.Es2026.«RequireInternalSlot», gives n%"MakeDataViewWithBufferWitnessRecord" [n%"obj", n%"order"] (num 0),
      gives n%"IsViewOutOfBounds" [n%"viewRecord"] (.lit (.bool true))]
    let slots := [(n%"DataView", num 0), (n%"ViewedArrayBuffer", num 0)]
    let expected : List End :=
      [.throws .typeError, .throws .typeError, .throws .typeError, .returns (.number (.zero false)), .throws .typeError]
    byProfile algs (calls n%"%get DataView.prototype.byteLength%" slots []) = expected ∧
    byProfile algs (calls n%"%get DataView.prototype.byteOffset%" slots []) = expected := by
  kernel_decides

/-- `take` or `drop` of an iterator with this limit. With a good one they get to GetIteratorDirect. -/
def limited (function : Alg) (limit : NumberLit) : List End :=
  byProfile [function, Ecma.Gen.Es2026.«ToIntegerOrInfinity», completes n%"ToNumber" [n%"argument"] (var n%"argument"),
      completes n%"IteratorClose" [n%"iteratorRecord", n%"completion"] (var n%"completion"),
      completes n%"GetIteratorDirect" [n%"obj"] seven]
    (calls function.id [] [.lit (.number limit)])

/-- spec 010 FR7, spec 012 FR8 (§27.1.3.3.2, §27.1.3.3.11, `limit-of-an-iterator`): a finite limit has to be a safe integer, but not for
V8, and not in the text. -/
theorem limit_of_an_iterator :
    [Ecma.Gen.Es2026.«%Iterator.prototype.take%», Ecma.Gen.Es2026.«%Iterator.prototype.drop%»].all (fun f =>
      limited f (.rational 9007199254740991 1) = .replicate 5 (.throws (.integer 7)) ∧
      limited f (.infinity false) = .replicate 5 (.throws (.integer 7)) ∧
      limited f (.rational 9007199254740992 1) =
        [.throws (.integer 7), .throws .rangeError, .throws .rangeError, .throws .rangeError, .throws (.integer 7)]) = true := by
  kernel_decides

/-- spec 010 FR7, spec 012 FR8 (§27.2.4.8, `promise-try-without-a-wrap`): PromiseResolve makes the promise of a function that
returns, but in V8 and in the text NewPromiseCapability does, before the function is called. -/
theorem promise_try_without_a_wrap :
    byProfile [Ecma.Gen.Es2026.«%Promise.try%», completes n%"Call" [n%"F", n%"V", n%"argumentsList"] (num 5),
        completes n%"NewPromiseCapability" [n%"C"] seven, completes n%"PromiseResolve" [n%"C", n%"x"] (var n%"x")]
      (calls n%"%Promise.try%" [] [none_]) =
    [.throws (.integer 7), .returns (.integer 5), .returns (.integer 5), .returns (.integer 5), .throws (.integer 7)] := by
  kernel_decides

end EcmaEngine.CorrectionsTest
