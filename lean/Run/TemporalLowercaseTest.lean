import Run.TemporalRunsTest

/-!
# The ASCII-lowercase of a String

What the sentence of Temporal says of it, for each code unit up to U+00FF and some beyond. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- spec 010 FR10, FR12 (Temporal, `sec-ecmascript-language-types-string-type`): the ASCII-lowercase of a String has a small letter for each of A to
Z, and every other code unit as it was: the first 256, some beyond them, and halves of a pair. -/
theorem ascii_lowercase :
    let s := List.range 256 ++ [0x130, 0x212A, 0xFF21, 0xD801, 0xDC00, 0xDC00]
    (s.map fun c => [c]).all (fun s => unitsOf (.call n%"ASCIILowercase" [.lit (.string (.ofUnits s))]) ==
      some (s.map fun c => if 0x41 ≤ c && c ≤ 0x5A then c + 0x20 else c)) = true ∧
    unitsOf (.call n%"ASCIILowercase" [.lit (.string u%"ISO8601-Zz")]) = some u%"iso8601-zz".units := by decide +kernel

end Run.TemporalTest
