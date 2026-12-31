import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of V8: the last three parts of the stacks

The others are in `CallerInV81Test` (spec 003 FR17). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem v84 : allowsAll .v8 (part 4 (stacks 2)) = true := by decide +kernel
theorem v85 : allowsAll .v8 (part 5 (stacks 2)) = true := by decide +kernel
theorem v86 : allowsAll .v8 (part 6 (stacks 2)) = true := by decide +kernel

end EcmaEngine.CallerTest
