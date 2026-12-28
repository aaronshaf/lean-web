import Ecma.Notation.Name

/-!
# Real numbers

A few algorithms speak of real numbers that are not rational: π, sines, logarithms, square roots (§21.3). No step computes one.
They are combined with the operators of §5.2.5, and then the text asks for "an implementation-approximated Number value
representing" the result, or for the Number nearest to a square root. So such a number is kept as it was said, and so is an integer that is too large to compute.
-/

namespace Ecma

/-- A real number, as an algorithm describes it. -/
inductive RealTerm where
  | rational (q : Rat)
  /-- π -/
  | pi
  /-- "the sine of", "the cube root of", …: a function, by its name in the text. -/
  | apply (f : Name) (x : RealTerm)
  /-- 2 ^ `bits` + `offset`, where the power has too many bits to be written out (§21.2.2.1; `Ecma.NearPower`). It is an
  integer, and no step asks for its digits. -/
  | nearPower (bits : Nat) (offset : Int)
  /-- `q` × 10 ^ `e`, where the power has too many digits to be written out: a decimal literal can have any exponent
  (§7.1.4.1.2, §12.9.3.2). `q` is not 0. -/
  | decimal (q : Rat) (e : Int)
  /-- "the sum of squares of" some numbers (§21.3.2.19). -/
  | sumOfSquares (xs : List Rat)
  | neg (x : RealTerm)
  | add (x y : RealTerm)
  | sub (x y : RealTerm)
  | mul (x y : RealTerm)
  | div (x y : RealTerm)
deriving DecidableEq, Repr, Inhabited

end Ecma
