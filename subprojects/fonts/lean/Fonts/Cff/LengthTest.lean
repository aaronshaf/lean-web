import Fonts.Cff.LimitTest

/-!
# How long the numbers of a charstring can get
-/

namespace Fonts.Cff.LimitTest

open Fonts.FileTest Fonts.Cff.Test

/-- spec 064 FR10: numbers that grow without an end stop at a limit, by their numerators and by their denominators, and so does
the exponent of a decimal number. A larger limit lets them pass. -/
theorem lengths_of_numbers :
    let squares (count : Nat) : List UInt8 := (List.replicate count [12, 27, 12, 24]).flatten
    let limit := some (Fault.limit "digits of a number")
    refused ([n 100] ++ squares 28 ++ [22, 14]) = limit ∧ refused ([n 1, n 3, 12, 12] ++ squares 28 ++ [22, 14]) = limit ∧
    refused ([n 100] ++ squares 7 ++ [22, 14]) = none ∧ refused ([n 100] ++ squares 8 ++ [22, 14]) = limit ∧
    refused ([n 100] ++ squares 8 ++ [22, 14]) [] { mostBits := 2000 } = none ∧
    -- also one that nothing uses
    refused ([n 100] ++ squares 8 ++ [12, 18, n 0, 22, 14]) = limit := by
  decide +kernel

/-- spec 064 FR10: numbers that are short can have a sum that is not. These are 1/3, 1/5, 1/7 and so on: each is 1 divided by the last
number and 2, which is kept in the transient array. An operator can add them up, or one after the other the point that is drawn from. -/
theorem sums_of_numbers :
    let next : List UInt8 := [n 0, 12, 21, n 2, 12, 10, 12, 27, n 0, 12, 20, n 1, 12, 28, 12, 12]
    let all (each last : List UInt8) := [n 1, n 0, 12, 20] ++ (List.replicate 12 (next ++ each)).flatten ++ last ++ [14]
    let ends (glyph : List UInt8) (most : Nat) : Bool :=
      let get (most : Nat) := fault (glyphSteps (alone false glyph) 0 1000 none most)
      get most = none ∧ get (most - 1) = some (.limit "digits of a number")
    -- the common denominator of the first twelve has 30 bits after its first one, and so has the numerator of their sum
    ends (all [] [1, n 0, 22]) 30 ∧ ends (all [22] []) 60 ∧ ends (all [4] []) 60 := by
  decide +kernel

end Fonts.Cff.LimitTest
