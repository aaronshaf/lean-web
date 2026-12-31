import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of JavaScriptCore: the last three parts of the stacks

The others are in `CallerInJavaScriptCore1Test` (spec 003 FR17). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem javascriptcore4 : allowsAll .javascriptcore (part 4 (stacks 2)) = true := by decide +kernel
theorem javascriptcore5 : allowsAll .javascriptcore (part 5 (stacks 2)) = true := by decide +kernel
theorem javascriptcore6 : allowsAll .javascriptcore (part 6 (stacks 2)) = true := by decide +kernel

end EcmaEngine.CallerTest
