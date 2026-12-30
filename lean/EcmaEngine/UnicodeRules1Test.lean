import EcmaEngine.UnicodeGrammarTest

/-!
# The rules of Unicode patterns in Annex B, for the first 48 goals

They are those of the main text (`UnicodePatternsTest`). -/

namespace EcmaEngine.UnicodePatternsTest

open Ecma Ecma.Notation

theorem part0 : hasSameRules main annex (part 0) = true := by decide +kernel
theorem part1 : hasSameRules main annex (part 1) = true := by decide +kernel
theorem part2 : hasSameRules main annex (part 2) = true := by decide +kernel

end EcmaEngine.UnicodePatternsTest
