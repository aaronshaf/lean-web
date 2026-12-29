import Ecma.Gen.Es2026.Clauses.ArrayObjects
import Ecma.Gen.Es2026.Clauses.ArraybufferObjects
import Ecma.Gen.Es2026.Clauses.AtomicsObject
import Ecma.Gen.Es2026.Clauses.BuiltInExoticObjectInternalMethodsAndSlots
import Ecma.Gen.Es2026.Clauses.SharedarraybufferObjects
import Ecma.Gen.Es2026.Clauses.TestingAndComparisonOperations
import Ecma.Gen.Es2026.Clauses.TypeConversion
import Ecma.Gen.Es2026.Clauses.TypedarrayObjects
import Ecma.Meta.Decide
import EcmaEngine.StepsTest

/-!
# Corrections of steps

The kernel runs steps that are generated differently from how ES2026 writes them (spec 010 FR7, DIFFERENCES.md), those of a
profile with each profile. What a program sees of corrections is in `tests/profiles/` and in test262.
-/

namespace EcmaEngine.CorrectionsTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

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

/-! ## An array of one element -/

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

end EcmaEngine.CorrectionsTest
