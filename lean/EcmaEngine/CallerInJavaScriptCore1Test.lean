import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of JavaScriptCore: the first four parts of the stacks

The others are in `CallerInJavaScriptCore2Test` (spec 003 FR17). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem javascriptcore0 : allowsAll .javascriptcore (part 0 (stacks 2)) = true := by decide +kernel
theorem javascriptcore1 : allowsAll .javascriptcore (part 1 (stacks 2)) = true := by decide +kernel
theorem javascriptcore2 : allowsAll .javascriptcore (part 2 (stacks 2)) = true := by decide +kernel
theorem javascriptcore3 : allowsAll .javascriptcore (part 3 (stacks 2)) = true := by decide +kernel

end EcmaEngine.CallerTest
