import Ecma.Gen.Es2026.Clauses.EcmascriptLanguageTypes
import EcmaEngine.PrimTest

/-!
# The steps of Number:: operations against IEEE 754

A program's `x * y` runs the steps that ES2026 writes for Number::multiply (§6.1.6.1.4), not the model's
multiplication. `EcmaEngine.laws` proves the model's operations to be those of IEEE 754-2019, which the standard says it
follows, but it says nothing about steps that contradict that. So the kernel runs the steps here, on every pair of the
Numbers where signs, zeros, infinities and rounding matter, and compares them with the model (spec 012 FR1, FR2).
-/

namespace EcmaEngine.NumberStepsTest

open Ecma Machine EcmaEngine.Test

/-- The operations of §6.1.6.1 as the standard writes them. -/
def numbers : Machine.Program :=
  lower { algs := .ofEntries ([Ecma.Gen.Es2026.«Number::unaryMinus», Ecma.Gen.Es2026.«Number::add»,
    Ecma.Gen.Es2026.«Number::subtract», Ecma.Gen.Es2026.«Number::multiply», Ecma.Gen.Es2026.«Number::divide»].map
      fun a => (a.id, a)) } PrimTest.parser

/-- What the steps of an operation return. -/
def run (operation : Name) (args : List Binary64) : Option Binary64 :=
  match start numbers (host .v8) operation (args.map .num) (0 : Nat) with
  | .error _ => none
  | .ok c => match Machine.run 100 numbers (host .v8) c [] with
    | .done (.num x) _ _ => some x
    | _ => none

/-- An integer, as a Number. -/
def int (n : Int) : Binary64 := .ofRat n

/-- *NaN*, the infinities, the zeros, 5, -5, -1/2, the largest Number and the smallest positive one. -/
def values : List Binary64 :=
  [.nan, .inf false, .inf true, .zero false, .zero true, int 5, int (-5), .ofRat (-1 / 2),
    .finite false 9007199254740991 2045 rfl, .finite false 1 0 rfl]

/-- Whether the steps give what the model gives, for every pair of `values`. -/
def agree (operation : Name) (model : Binary64 → Binary64 → Binary64) : Bool :=
  values.all fun x => values.all fun y => decide (run operation [x, y] = some (model x y))

set_option maxRecDepth 100000

/-- spec 012 FR1, FR2 (§6.1.6.1.1, §6.1.6.1.5, §6.1.6.1.7, §6.1.6.1.8): the standard's steps for negation, addition,
subtraction and division are IEEE 754's operations. -/
theorem steps_are_ieee :
    (values.all fun x => decide (run n%"Number::unaryMinus" [x] = some x.neg)) = true ∧
    agree n%"Number::add" Binary64.add = true ∧
    agree n%"Number::subtract" (fun x y => x.add y.neg) = true ∧
    agree n%"Number::divide" Binary64.div = true := by decide +kernel

/-- spec 012 FR1, FR2 (§6.1.6.1.4): so are its steps for multiplication, with the correction that DIFFERENCES.md lists. As ES2026
writes them, they give *+0*𝔽 for *+0*𝔽 times a negative Number. -/
theorem multiply_steps_are_ieee : agree n%"Number::multiply" Binary64.mul = true := by decide +kernel

end EcmaEngine.NumberStepsTest
