import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of test262

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

/-- The seven parts of the stacks, each a theorem of its own. -/
theorem test2620 : allowsAll .test262 (part 0 (stacks 2)) = true := by decide +kernel
theorem test2621 : allowsAll .test262 (part 1 (stacks 2)) = true := by decide +kernel
theorem test2622 : allowsAll .test262 (part 2 (stacks 2)) = true := by decide +kernel
theorem test2623 : allowsAll .test262 (part 3 (stacks 2)) = true := by decide +kernel
theorem test2624 : allowsAll .test262 (part 4 (stacks 2)) = true := by decide +kernel
theorem test2625 : allowsAll .test262 (part 5 (stacks 2)) = true := by decide +kernel
theorem test2626 : allowsAll .test262 (part 6 (stacks 2)) = true := by decide +kernel

theorem test262 : allows .test262 = true := allows_of_parts fun
  | 0, _ => test2620
  | 1, _ => test2621
  | 2, _ => test2622
  | 3, _ => test2623
  | 4, _ => test2624
  | 5, _ => test2625
  | 6, _ => test2626

end EcmaEngine.CallerTest
