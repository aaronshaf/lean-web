import Ecma.Gen.Es2026.Clauses.EcmascriptSpecificationTypes
import Ecma.Gen.Es2026.Clauses.TestingAndComparisonOperations
import Ecma.Gen.Es2026.Clauses.TypeConversion
import EcmaEngine.PrimTest

/-!
# Corrections that test262 has no test for

The steps that are generated differently from how ES2026 writes them (spec 010 FR7, DIFFERENCES.md) are tested by
test262 where it has a test. Here the kernel runs the others.
-/

namespace EcmaEngine.CorrectionsTest

open Ecma Ecma.Notation Machine EcmaEngine.Test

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
theorem loosely_equal_throws : throws n%"BooleanFirst" = true ∧ throws n%"BooleanLast" = true := by decide +kernel

end EcmaEngine.CorrectionsTest
