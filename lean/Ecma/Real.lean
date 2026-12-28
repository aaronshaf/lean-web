import Ecma.Notation.Name

/-!
# Real numbers

A few algorithms speak of real numbers that are not rational: π, sines, logarithms, square roots (§21.3). No step computes one.
They are combined with the operators of §5.2.5, and then the text asks for "an implementation-approximated Number value
representing" the result, or for the Number nearest to a square root. So such a number is kept as it was said.
-/

namespace Ecma

/-- A real number, as an algorithm describes it. -/
inductive RealTerm where
  | rational (q : Rat)
  /-- π -/
  | pi
  /-- "the sine of", "the cube root of", …: a function, by its name in the text. -/
  | apply (f : Name) (x : RealTerm)
  /-- "the sum of squares of" some numbers (§21.3.2.19). -/
  | sumOfSquares (xs : List Rat)
  | neg (x : RealTerm)
  | add (x y : RealTerm)
  | sub (x y : RealTerm)
  | mul (x y : RealTerm)
  | div (x y : RealTerm)
deriving DecidableEq, Repr, Inhabited

end Ecma
