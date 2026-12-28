import Ecma.Gen.Es2026.Clauses.DateObjects
import Ecma.Gen.Es2026.Clauses.NumberObjects
import Ecma.Gen.Es2026.Clauses.BigintObjects
import Ecma.Gen.Es2026.Clauses.OwnOperations
import Ecma.Gen.Es2026.Clauses.SourceText
import Ecma.Gen.Es2026.Clauses.StringObjects
import EcmaEngine.PrimTest

/-!
# Tests of numbers and dates in the format of the locale

The kernel runs the steps behind the functions `toLocaleString`, which every profile answers in English (spec 012 FR8). What is
expected here is what V8, SpiderMonkey and JavaScriptCore print.
-/

namespace EcmaEngine.LocaleTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test
open EcmaEngine.PrimTest (str asks big)

/-- Whether an operation gives a String. -/
def gives (id operation : Name) (args : List Expr) (expected : Utf16) : Alg :=
  alg id [] (asks (.is (.call operation args) (str expected)))

/-- Whether a function of a prototype gives a String for a *this* value and arguments. -/
def callOn (id behaviour : Name) (this : Expr) (args : List Expr) (expected : Utf16) : Alg := alg id [] (
  .let_ 1 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm behaviour), .list []]) ::
  .let_ 2 n%"result" (.prim .evaluateBuiltin [var n%"F", this, .list args, none_]) ::
  asks (.is (.field (var n%"result") n%"Value") (str expected)))

def number (n d : Nat) (negative : Bool := false) : Expr :=
  let x := .prim .toNumber [.prim .div [num n, num d]]
  match negative with
  | true => .prim .neg [x]
  | false => x

/-- What an operation is asked, and the String that it has to give. -/
def cases : List (Name × List Expr × Utf16) := [
  (n%"NumberInLocale", [number 1234567 1], u%"1,234,567"), (n%"NumberInLocale", [number 12345678 10000], u%"1,234.568"),
  (n%"NumberInLocale", [number 10005 10000], u%"1.001"), (n%"NumberInLocale", [number 5 10000], u%"0.001"),
  (n%"NumberInLocale", [number 49 100000], u%"0"), (n%"NumberInLocale", [number 9999995 10000], u%"1,000"),
  (n%"NumberInLocale", [number 25 10], u%"2.5"), (n%"NumberInLocale", [number (10 ^ 21) 1], u%"1,000,000,000,000,000,000,000"),
  (n%"NumberInLocale", [number 0 1], u%"0"), (n%"NumberInLocale", [number 0 1 true], u%"-0"),
  (n%"NumberInLocale", [number 4 10000 true], u%"-0"), (n%"NumberInLocale", [number 1000 1 true], u%"-1,000"),
  (n%"NumberInLocale", [.lit (.number .nan)], u%"NaN"), (n%"NumberInLocale", [.lit (.number (.infinity true))], u%"-∞"),
  (n%"BigIntInLocale", [big (-1234567)], u%"-1,234,567"), (n%"BigIntInLocale", [big 0], u%"0")]

def date (t : Nat) (withDate withTime : Bool) (negative : Bool := false) : List Expr :=
  [number t 1 negative, .lit (.bool withDate), .lit (.bool withTime)]

/-- The same for dates, by their time values: the first of January 1970, a millisecond before it, an afternoon in 2023, and the
last day of 1 BC, whose year in the calendar of the standard is 0. -/
def dates : List (Name × List Expr × Utf16) := [
  (n%"DateInLocale", date 0 true true, u%"1/1/1970, 12:00:00 AM"),
  (n%"DateInLocale", date 1 true true true, u%"12/31/1969, 11:59:59 PM"),
  (n%"DateInLocale", date 1700000000000 true false, u%"11/14/2023"),
  (n%"DateInLocale", date 1700000000000 false true, u%"10:13:20 PM"),
  (n%"DateInLocale", date 62135596800001 true true true, u%"12/31/1, 11:59:59 PM"),
  (n%"DateInLocale", [.lit (.number .nan), .lit (.bool true), .lit (.bool true)], u%"Invalid Date")]

open Ecma.Gen.Es2026 in
/-- What the steps for dates call. The name of the time zone is `UTC`, which is no offset. -/
def dateAlgorithms : List Alg := [«DateInLocale», «LocalTime», «SystemTimeZoneIdentifier»,
  alg n%"IsTimeZoneOffsetString" [n%"offsetString"] [.return_ 1 (.lit (.bool false))],
  «GetNamedTimeZoneOffsetNanoseconds», «YearFromTime», «MonthFromTime», «DateFromTime», «HourFromTime», «MinFromTime»,
  «SecFromTime», «DayWithinYear», «Day», «InLeapYear», «DaysInYear», «DayFromYear», «TimeFromYear», «ToZeroPaddedDecimalString»,
  «StringPad»]

def program : Machine.Program :=
  lower { algs := .ofEntries ((dateAlgorithms ++ [Ecma.Gen.Es2026.«NumberInLocale», Ecma.Gen.Es2026.«BigIntInLocale»,
      Ecma.Gen.Es2026.«InThousands», Ecma.Gen.Es2026.«%Number.prototype.toLocaleString%», Ecma.Gen.Es2026.«ThisNumberValue»,
      callOn n%"Default" n%"%Number.prototype.toLocaleString%" (number 1000 1) [none_, none_] u%"1,000",
      callOn n%"German" n%"%Number.prototype.toLocaleString%" (number 1000 1) [str u%"de"] u%"1.000",
      callOn n%"WithOptions" n%"%Number.prototype.toLocaleString%" (number 1000 1) [none_, .record n%"Object" [] []] u%"1000"] ++
      (cases ++ dates).zipIdx.map fun ((operation, args, expected), i) => gives i operation args expected).map
        fun (a : Alg) => (a.id, a)) }
    { parse := fun _ _ _ _ => .error (.syntaxError 0) }

/-- The cases that do not give what they should, among those from `first` on. -/
def wrong (first count budget : Nat) : List Nat :=
  (List.range' first count).filter fun i => match outcomeOf program budget i [] with
    | .returns (.ofNat n) _ _ => !Nat.beq n 1
    | _ => true

/-- spec 012 FR8 (§21.1.3.4, §21.2.3.2): Numbers and BigInts in English, with at most three digits after the point. -/
theorem numbers_in_the_default_locale : wrong 0 cases.length 400 = [] := by decide +kernel

/-- spec 012 FR8 (§21.4.4.38 to §21.4.4.40): dates in English and in UTC, with twelve hours twice a day. -/
theorem dates_in_the_default_locale : wrong cases.length dates.length 400 = [] := by decide +kernel

/-- spec 012 FR8 (§21.1.3.4): what another locale and options ask for is not known. -/
theorem other_locales_are_not_known :
    outcomeOf program 400 n%"Default" [] = .returns 1 38 0 ∧
    outcomeOf program 400 n%"German" [] = .stops (.unsupported n%"locales") ∧
    outcomeOf program 400 n%"WithOptions" [] = .stops (.unsupported n%"locales") := by
  decide +kernel

end EcmaEngine.LocaleTest
