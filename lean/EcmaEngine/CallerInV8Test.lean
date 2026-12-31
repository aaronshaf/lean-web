import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of V8

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

/-- The seven parts of the stacks, each a theorem of its own. -/
theorem v80 : allowsAll .v8 (part 0 (stacks 2)) = true := by decide +kernel
theorem v81 : allowsAll .v8 (part 1 (stacks 2)) = true := by decide +kernel
theorem v82 : allowsAll .v8 (part 2 (stacks 2)) = true := by decide +kernel
theorem v83 : allowsAll .v8 (part 3 (stacks 2)) = true := by decide +kernel
theorem v84 : allowsAll .v8 (part 4 (stacks 2)) = true := by decide +kernel
theorem v85 : allowsAll .v8 (part 5 (stacks 2)) = true := by decide +kernel
theorem v86 : allowsAll .v8 (part 6 (stacks 2)) = true := by decide +kernel

theorem v8 : allows .v8 = true := allows_of_parts fun
  | 0, _ => v80
  | 1, _ => v81
  | 2, _ => v82
  | 3, _ => v83
  | 4, _ => v84
  | 5, _ => v85
  | 6, _ => v86

end EcmaEngine.CallerTest
