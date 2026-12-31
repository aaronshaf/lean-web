import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of test262: the first four parts of the stacks

The others are in `CallerInTest2622Test` (spec 003 FR17). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem test2620 : allowsAll .test262 (part 0 (stacks 2)) = true := by decide +kernel
theorem test2621 : allowsAll .test262 (part 1 (stacks 2)) = true := by decide +kernel
theorem test2622 : allowsAll .test262 (part 2 (stacks 2)) = true := by decide +kernel
theorem test2623 : allowsAll .test262 (part 3 (stacks 2)) = true := by decide +kernel

end EcmaEngine.CallerTest
