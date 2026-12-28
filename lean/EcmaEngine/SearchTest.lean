import EcmaEngine.PrimTest

/-!
# Tests of searches through a List

The text has four: "contains an element _x_ such that", "every element", "exactly one element", and "the element such that". One
whose condition calls nothing is a single instruction, and one with a call in it is a loop. The kernel runs both, with the same
condition, and they give the same.
-/

namespace EcmaEngine.SearchTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

/-- Runs steps with « 3, 5, 8, 5 » as _xs_ and a condition on _x_ for a number _n_: `x > n`, or `x = n`. -/
def over (id : Name) (direct : Bool) (op : Compare) (body : Cond → List Notation.Step) : Alg := alg id [n%"n"] (
  .let_ 1 n%"xs" (.list ([3, 5, 8, 5].map num)) ::
  body (match direct with
    | true => .compare op (var n%"x") (var n%"n")
    | false => .is (.call (match op with | .gt => n%"Greater" | _ => n%"Same") [var n%"x", var n%"n"]) (num 1)))

/-- An operation that says whether two numbers compare so. -/
def asOperation (id : Name) (op : Compare) : Alg := alg id [n%"x", n%"n"] [
  .if_ 1 (.compare op (var n%"x") (var n%"n")) [.return_ 2 (num 1)] [], .return_ 3 (num 0)]

/-- The four searches. The first gives the element that it found, or 0; the second whether each one is greater; the third the only
element that is _n_, or 0; the fourth the first element that is greater. -/
def searches (direct : Bool) (any all one the : Name) : List Alg := [
  over any direct .gt fun c => [.if_ 2 (.exists_ n%"x" (var n%"xs") c) [.return_ 3 (var n%"x")] [], .return_ 4 (num 0)],
  over all direct .gt fun c => [.if_ 2 (.forall_ n%"x" (var n%"xs") c) [.return_ 3 (num 1)] [], .return_ 4 (num 0)],
  over one direct .eq fun c => [.if_ 2 (.existsOne n%"x" (var n%"xs") c) [.return_ 3 (var n%"x")] [], .return_ 4 (num 0)],
  over the direct .gt fun c => [.return_ 2 (.find n%"x" (var n%"xs") c)]]

def program : Machine.Program :=
  lower { algs := .ofEntries ((searches true n%"Any" n%"All" n%"One" n%"The" ++
      searches false n%"AnyByCalls" n%"AllByCalls" n%"OneByCalls" n%"TheByCalls" ++
      [asOperation n%"Greater" .gt, asOperation n%"Same" .eq]).map fun a => (a.id, a)) } PrimTest.parser

/-- What an algorithm returns for each of these numbers; *none* where an assertion fails. -/
def results (main : Name) : List (Option Int) :=
  ([0, 3, 4, 5, 7, 8, 9] : List Int).map fun n => match outcomeOf program 1000 main [n] with
    | .returns r _ _ => some r
    | _ => none

/-- spec 011 FR2, FR4: a search finds the first element for which the condition holds, "exactly one" is neither none nor two, and the
alias has the element afterwards. A search in one step and a loop with calls agree. -/
theorem searches_in_one_step_and_in_loops :
    results n%"Any" = [some 3, some 5, some 5, some 8, some 8, some 0, some 0] ∧
    results n%"All" = [some 1, some 0, some 0, some 0, some 0, some 0, some 0] ∧
    results n%"One" = [some 0, some 3, some 0, some 0, some 0, some 8, some 0] ∧
    results n%"The" = [some 3, some 5, some 5, some 8, some 8, none, none] ∧
    results n%"AnyByCalls" = results n%"Any" ∧ results n%"AllByCalls" = results n%"All" ∧
    results n%"OneByCalls" = results n%"One" ∧ results n%"TheByCalls" = results n%"The" := by
  decide +kernel

/-- spec 011 FR4: how many steps a search over four elements takes, in one step and in a loop. -/
example : (outcomeOf program 1000 n%"All" [0], outcomeOf program 1000 n%"AllByCalls" [0]) =
    (.returns 1 4 0, .returns 1 34 0) := by decide +kernel

end EcmaEngine.SearchTest
