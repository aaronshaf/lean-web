import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of V8: the first four parts of the stacks

The others are in `CallerInV82Test` (spec 003 FR17). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem v80 : allowsAll .v8 (part 0 (stacks 2)) = true := by decide +kernel
theorem v81 : allowsAll .v8 (part 1 (stacks 2)) = true := by decide +kernel
theorem v82 : allowsAll .v8 (part 2 (stacks 2)) = true := by decide +kernel
theorem v83 : allowsAll .v8 (part 3 (stacks 2)) = true := by decide +kernel

end EcmaEngine.CallerTest
