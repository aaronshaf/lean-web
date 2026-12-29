import Ecma.Machine.Prim.Basic

/-!
# Numbers beside mathematical values

ECMA-262 says which of the two each number is, and "numeric operators applied to mixed-type operands (such as a Number and a mathematical value) are
not defined" (§5.2.6). The standards of the web have both in one sentence: "If _iterationCount_ is less than zero", where _iterationCount_ is a
`double`, which is a Number here. In an algorithm of such a text (`Notation.Alg.quantities`) a Number beside a mathematical value counts by its value:

* it *is* the mathematical value that it has, so -0 is 0, and an infinity is an infinity; *NaN* has no value, so it's nothing but *NaN*;
* `<`, `≤`, `>`, `≥` and `=` compare the values, and are false with *NaN*;
* the operators of arithmetic take the value, and what they give is an extended mathematical value, exact. *NaN* has none, and "indeterminate forms
  are not defined" (§5.2.6), as +∞ - +∞ is: they stop the run.

Two Numbers with each other are as they are everywhere: with the operations of IEEE 754-2019 (§6.1.6.1).
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- The extended mathematical value of a Number (§5.2.6); *none* for *NaN*. -/
def extendedValue (x : M.Number) : Option Math :=
  match M.numView x with
  | .nan => none
  | .posInf => some .posInf
  | .negInf => some .negInf
  | .negZero | .real _ => M.numMath x

/-- `isSame`, where a Number and a mathematical value are the same when the value of the Number is that one. -/
def isSameByValue : Value M → Value M → Bool
  | .num x, .math b | .math b, .num x => match extendedValue x with
    | some a => Math.same a b
    | none => false
  | v, w => isSame v w

/-- What a search for an element compares with. Lowering tells it, with one argument more, when the text has Numbers and mathematical values
together. -/
@[inline] def sameIn (byValue : Bool) (v w : Value M) : Bool :=
  match byValue with
  | true => isSameByValue v w
  | false => isSame v w

/-- A Number as the extended mathematical value that it has; *NaN*, which has none, as ~absent~. Any other value is itself. -/
def asQuantity : Value M → Value M
  | .num x => match extendedValue x with
    | some a => .math a
    | none => .absent
  | v => v

/-- Whether a value is a mathematical value, one of the reals that aren't written out included. -/
def isMathematical : Value M → Bool
  | .math _ | .real _ => true
  | _ => false

/-- What the operands of an operator are, in a text that has Numbers and mathematical values together: a Number that counts by its value is the extended
mathematical value that it has. -/
def operands (p : Prim) (vs : List (Value M)) : List (Value M) :=
  match isOfMathematicalValues p || isArithmetic p && vs.any isMathematical with
  | true => vs.map asQuantity
  | false => vs

end Ecma.Machine
