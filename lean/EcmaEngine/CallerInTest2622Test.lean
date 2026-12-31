import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of test262: the last three parts of the stacks

The others are in `CallerInTest2621Test` (spec 003 FR17). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem test2624 : allowsAll .test262 (part 4 (stacks 2)) = true := by decide +kernel
theorem test2625 : allowsAll .test262 (part 5 (stacks 2)) = true := by decide +kernel
theorem test2626 : allowsAll .test262 (part 6 (stacks 2)) = true := by decide +kernel

end EcmaEngine.CallerTest
