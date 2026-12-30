import EcmaEngine.UnicodeGrammarTest

/-!
# The rules of Unicode patterns in Annex B, for the other goals

They are those of the main text (`UnicodePatternsTest`). -/

namespace EcmaEngine.UnicodePatternsTest

open Ecma Ecma.Notation

theorem part3 : hasSameRules main annex (part 3) = true := by decide +kernel
theorem part4 : hasSameRules main annex (part 4) = true := by decide +kernel
theorem part5 : hasSameRules main annex (part 5) = true := by decide +kernel
theorem part6 : hasSameRules main annex (part 6) = true := by decide +kernel
theorem part7 : hasSameRules main annex (part 7) = true := by decide +kernel

end EcmaEngine.UnicodePatternsTest
