import Ecma.Meta.Decide
import Ecma.Machine.QuantityCorrect
import EcmaEngine.PrimTest

/-!
# Tests of Numbers beside mathematical values

An algorithm of a text that has both in one sentence says so (`Notation.Alg.quantities`). Each sentence is run by the kernel in such an algorithm,
with a Number and with the mathematical value that it has, and in an algorithm of ECMA-262, where the two are never the same.
-/

namespace EcmaEngine.QuantityTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test EcmaEngine.PrimTest

/-! ## Values -/

/-- The Number value for `n / d`, and *NaN*, *-0*𝔽 and the infinities. -/
def number (n : Int) (d : Nat := 1) : Expr := .lit (.number (.rational n d))
def nan : Expr := .lit (.number .nan)
def negativeZero : Expr := .lit (.number .negativeZero)
def infinite (negative : Bool) : Expr := .lit (.number (.infinity negative))
def math (n : Int) (d : Nat := 1) : Expr := .lit (.math n d)
def infinity (negative : Bool) : Expr := .lit (.infinity negative)

/-! ## Sentences -/

/-- "If `c`, return 1. Return 0", in an algorithm of a text that has both kinds of numbers together, or of one that hasn't. -/
def asked (quantities : Bool) (c : Cond) : Outcome :=
  outcomeOf (lower { algs := .ofEntries [(n%"Ask", { alg n%"Ask" [] (asks c) with quantities })] } parser) 100 n%"Ask" []

/-- Whether a condition holds in such an algorithm; *none* when it has no meaning there. -/
def holds (c : Cond) (quantities : Bool := true) : Option Bool :=
  match asked quantities c with
  | .returns n _ _ => some (n == 1)
  | _ => none

/-- Whether each of the conditions holds. -/
def all (cs : List Cond) (quantities : Bool := true) : Bool := cs.all fun c => holds c quantities == some true
def none (cs : List Cond) (quantities : Bool := true) : Bool := cs.all fun c => holds c quantities == some false

def is (a b : Expr) : Cond := .is a b
def cmp (op : Notation.Compare) (a b : Expr) : Cond := .compare op a b

/-- spec 011 FR16: "`a` is `b`", "is one of" and "contains", between a Number and a mathematical value: the Number is the mathematical value that it
has. Both zeros are 0, an infinity is an infinity, and *NaN* is nothing but *NaN*. Two Numbers are compared as before: the two zeros are not the same.
-/
theorem a_number_is_its_value :
    all [is (number 0) (math 0), is (math 0) (number 0), is negativeZero (math 0), is (number 1 2) (math 1 2), is (infinite false) (infinity false),
      is (infinite true) (infinity true), is nan nan, is (number 3) (number 3), is negativeZero negativeZero,
      .isOneOf (number 2) [math 1, math 2], .isOneOf (math 2) [nan, number 2], .contains (.list [math 1, math 2]) (number 2),
      .contains (.list [number 1, number 2]) (math 2)] = true ∧
    none [is (number 1) (math 0), is nan (math 0), is nan (infinity false), is (infinite false) (infinity true), is (infinite false) (math 5),
      is negativeZero (number 0), .isOneOf (number 2) [math 1, none_, str u%"2"], .isOneOf nan [math 0, math 1],
      .contains (.list [math 1, math 2]) nan] = true := by kernel_decides

/-- spec 011 FR16: the comparisons, by value, with the infinities at the ends. With *NaN* they are false, and ≠ is true. -/
theorem numbers_are_compared_by_value :
    all [cmp .lt (number (-1)) (math 0), cmp .le negativeZero (math 0), cmp .ge (math 0) negativeZero, cmp .eq (number 1 2) (math 1 2),
      cmp .ne (number 1) (math 2), cmp .gt (infinite false) (math 1000), cmp .lt (infinite true) (math (-1000)),
      cmp .le (infinite false) (infinity false),
      cmp .lt (math 3) (number 7 2), cmp .ne nan (math 0), cmp .ne (math 0) nan, cmp .lt (number 1) (number 2),
      cmp .eq negativeZero (number 0)] = true ∧
    none [cmp .lt nan (math 0), cmp .le nan (math 0), cmp .gt nan (math 0), cmp .ge (math 0) nan, cmp .eq nan (math 0), cmp .eq nan nan,
      cmp .lt (number 1) (math 0), cmp .lt (infinite false) (infinity false)] = true := by kernel_decides

/-- spec 011 FR16: "is 0", "is an integer from 0 to 255" and "is a Number from 0 to 1" ask how much a Number is. "is a Number" and "is a
mathematical value" ask what a value is, so the answer is another one for each, and no Number is "a mathematical value from 0 to 1". -/
theorem types_that_ask_how_much :
    let unit : Ty := .interval (.kind .mathematicalValue) (.math 0 1) (.math 1 1)
    let share : Ty := .interval .number (.math 0 1) (.math 1 1)
    let octet : Ty := .interval (.kind .integer) (.math 0 1) (.math 255 1)
    all [.isA (number 0) (.lit (.math 0 1)), .isA (number 5) (.kind .integer), .isA (math 5) (.kind .integer), .isA (number 5) (.kind .positiveInteger),
      .isA (number 1 2) (.either [.lit (.math 0 1), .lit (.math 1 2)]), .isA (number 5) .number, .isA (math 5) (.kind .mathematicalValue),
      .isA (number 1 2) share, .isA (number 7) octet, .isA (math 7) octet, .isA (math 1 2) unit] = true ∧
    none [.isA (number 1 2) (.kind .integer), .isA (number (-5)) (.kind .nonNegativeInteger), .isA nan (.kind .integer),
      .isA (infinite false) (.kind .integer),
      .isA nan (.lit (.math 0 1)), .isA (math 5) .number, .isA (number 5) (.kind .mathematicalValue),
      .isA (number 1 2) unit, .isA (number 2) share, .isA (number 300) octet, .isA (number 1 2) octet, .isA (math 1 2) share] = true := by kernel_decides

/-! ## Arithmetic -/

/-- What an expression is, as a sentence that says so about it: the value, and that it is a mathematical value or a Number. -/
def gives (e : Expr) (v : Expr) (isNumber : Bool := false) : Cond :=
  .and [.isA e (match isNumber with | true => .number | false => .kind .mathematicalValue), is e v]

/-- Whether an expression stops the run. -/
def stops (e : Expr) (quantities : Bool := true) : Bool :=
  match asked quantities (is e (math 0)) with
  | .stops _ => true
  | _ => false

def third : Expr := number 1 3
def huge : Expr := number (2 ^ 60)

/-- spec 011 FR16: with a mathematical value beside it, a Number is the value that it has, and the result is exact: 2^60 + 1 is no Number. Without
one, two Numbers are added as Numbers. -/
theorem arithmetic_by_value :
    all [gives (.prim .add [number 1, math 2]) (math 3), gives (.prim .add [math 1 2, number 1 2]) (math 1),
      gives (.prim .add [huge, math 1]) (math (2 ^ 60 + 1)), gives (.prim .sub [math 0, number 5]) (math (-5)),
      gives (.prim .mul [math 3, number 1 2]) (math 3 2), gives (.prim .div [number 1, math 3]) (math 1 3),
      gives (.prim .pow [number 2, math 10]) (math 1024), gives (.prim .modulo [number (-1), math 256]) (math 255),
      gives (.prim .add [huge, number 1]) huge (isNumber := true),
      gives (.prim .div [number 1, number 3]) third (isNumber := true)] = true := by kernel_decides

/-- spec 011 FR16 (§5.2.6): the functions that are there for mathematical values only take Numbers as their values, with or without a mathematical
value beside them. -/
theorem functions_of_values :
    all [gives (.prim .abs [number (-5)]) (math 5), gives (.prim .floor [number (-5) 2]) (math (-3)),
      gives (.prim .truncate [number (-5) 2]) (math (-2)), gives (.prim .min [number 1, number 2, math 0]) (math 0),
      gives (.prim .max [number 1, number 2]) (math 2), gives (.prim .max [negativeZero, math 0]) (math 0),
      gives (.prim .modulo [number 7, number 4]) (math 3), gives (.prim .clamp [number 300, math 0, math 255]) (math 255),
      gives (.prim .closestInteger [number 5 2]) (math 3),
      gives (.prim .realFunction [.lit (.enum n%"square root"), number 16]) (.prim .realFunction [.lit (.enum n%"square root"), math 16])] = true := by
  kernel_decides

/-- spec 011 FR16 (§5.2.6): an infinity goes on where the result is defined, and "indeterminate forms are not defined". *NaN* has no value, so there
is no arithmetic with it. -/
theorem infinities_and_nan :
    all [is (.prim .add [infinite false, math 1]) (infinity false), is (.prim .sub [math 1, infinite false]) (infinity true),
      is (.prim .min [infinite false, math 5]) (math 5), is (.prim .max [.prim .min [infinite false, math 1], math 0]) (math 1),
      is (.prim .mul [infinite true, math (-2)]) (infinity false)] = true ∧
    [.prim .add [infinite false, infinity true], .prim .mul [infinite false, math 0], .prim .add [nan, math 1], .prim .min [nan, math 1],
      .prim .abs [nan], .prim .floor [infinite false]].all (stops ·) = true := by kernel_decides

/-! ## Looking for a value among others -/

/-- "Let _xs_ be « 1, 2, 3, 2 », do something with it, and return its elements as digits in base 1000." -/
def after (quantities : Bool) (steps : List Notation.Step) (result : Expr := var n%"xs") : Outcome :=
  let body := .let_ 1 n%"xs" (.list [math 1, math 2, math 3, math 2]) :: steps ++ digits result
  outcomeOf (lower { algs := .ofEntries [(n%"Do", { alg n%"Do" [] body with quantities })] } parser) 200 n%"Do" []

def returned : Outcome → Option Int
  | .returns n _ _ => some n
  | _ => Option.none

/-- spec 011 FR16: what looks for a value in a List looks for it by value: "Remove 2 from _xs_", "Replace the element of _xs_ that is 3 with 7", "the
index of 3", "how many are 2", "has duplicate entries". In an algorithm of ECMA-262 a Number is none of the elements. -/
theorem lists_are_searched_by_value :
    returned (after true [.act 2 .remove [number 2, var n%"xs"]]) = some 1003002 ∧
    returned (after true [.act 2 .replace [number 3, var n%"xs", math 7]]) = some 1002007002 ∧
    returned (after true [] (.list [.prim .indexOf [var n%"xs", number 3], .prim .occurrences [var n%"xs", number 2]])) = some 2002 ∧
    all [.pred .hasDuplicates [.list [math 1, number 1]]] = true ∧ none [.pred .hasDuplicates [.list [math 1, number 2]]] = true ∧
    returned (after false [.act 2 .remove [number 2, var n%"xs"]]) = some 1002003002 ∧
    returned (after false [] (.list [.prim .occurrences [var n%"xs", number 2]])) = some 0 := by kernel_decides

/-! ## The algorithms of ECMA-262 -/

/-- spec 011 FR16 (§5.2.6): "Numeric operators applied to mixed-type operands (such as a Number and a mathematical value) are not defined". An
algorithm that doesn't say that it has both keeps them apart: the one is never the other, and an operator with both stops the run. -/
theorem ecma262_keeps_them_apart :
    none [is (number 0) (math 0), .isOneOf (number 2) [math 1, math 2], .contains (.list [math 1, math 2]) (number 2), .isA (number 5) (.kind .integer),
      .isA (number 0) (.lit (.math 0 1))] (quantities := false) = true ∧
    holds (cmp .lt (number 1) (math 2)) (quantities := false) = Option.none ∧
    [.prim .add [number 1, math 2], .prim .abs [number 1], .prim .min [number 1, number 2]].all (stops · (quantities := false)) = true := by
  kernel_decides

/-! ## Closures -/

/-- "Let _f_ be a new Abstract Closure that returns whether a Number is 0": its steps stand in the text of the algorithm around it. -/
def within (quantities : Bool) : Outcome :=
  outcomeOf (lower { algs := .ofEntries [(n%"Outer", { alg n%"Outer" [] [
    .let_ 1 n%"f" (.closure false [{ name := n%"y" }] [] [.if_ 1 (is (var n%"y") (math 0)) [.return_ 2 (num 1)] [], .return_ 3 (num 0)]),
    .return_ 2 (.apply (var n%"f") [number 0])] with quantities })] } parser) 100 n%"Outer" []

/-- spec 011 FR16: the steps of a closure are steps of the text that it stands in. -/
theorem closures_too : returned (within true) = some 1 ∧ returned (within false) = some 0 := by kernel_decides

/-! ## Wrong ways -/

/-- As `isSame` says it: a Number is never a mathematical value. This was so in the web's algorithms before, and nothing told. -/
abbrev never : Value (model .v8) → Value (model .v8) → Bool := isSame

/-- With *NaN* as 0. -/
def nanAsZero : Value (model .v8) → Value (model .v8) → Bool
  | .num x, .math b | .math b, .num x => Math.same ((extendedValue x).getD (.int 0)) b
  | v, w => isSame v w

/-- With the mathematical value made a Number first, which rounds it. -/
def rounded : Value (model .v8) → Value (model .v8) → Bool
  | .num x, .math b | .math b, .num x => (model .v8).numIs x ((model .v8).numOf b)
  | v, w => isSame v w

/-- spec 011 FR16, spec 005 FR13: `isSameByValue_is` refuses ways that say it wrong: one that keeps the two kinds apart, one that takes *NaN* for 0,
and one that rounds. -/
theorem not_byValue : ¬ ByValue never ∧ ¬ ByValue nanAsZero ∧ ¬ ByValue rounded := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h ((model .v8).numOf (.int 0)) (.int 0)).1.mpr (by decide +kernel)) (by decide +kernel)
  · exact absurd ((h (model .v8).numNaN (.int 0)).1.mp (by decide +kernel)) (by decide +kernel)
  · exact absurd ((h ((model .v8).numOf (.int (2 ^ 60))) (.int (2 ^ 60 + 1))).1.mp (by decide +kernel)) (by decide +kernel)

end EcmaEngine.QuantityTest
