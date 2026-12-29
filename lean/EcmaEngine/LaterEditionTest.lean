import Ecma.Gen.Es2026.Clauses.DataviewObjects
import Ecma.Gen.Es2026.Clauses.Iteration
import Ecma.Gen.Es2026.Clauses.OrdinaryObjectInternalMethodsAndInternalSlots
import Ecma.Gen.Es2026.Clauses.PromiseObjects
import Ecma.Gen.Es2026.Clauses.TypeConversion
import Ecma.Meta.Decide
import EcmaEngine.StepsTest

/-!
# What came after ES2026, by profile

The kernel runs steps that are generated differently from how ES2026 writes them (spec 010 FR7, DIFFERENCES.md), those of a
profile with each profile. What a program sees of corrections is in `tests/profiles/` and in test262.
-/

namespace EcmaEngine.LaterEditionTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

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

end EcmaEngine.LaterEditionTest
