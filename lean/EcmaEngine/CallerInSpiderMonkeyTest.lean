import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of SpiderMonkey

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

/-- The seven parts of the stacks, each a theorem of its own. -/
theorem spidermonkey0 : allowsAll .spidermonkey (part 0 (stacks 2)) = true := by decide +kernel
theorem spidermonkey1 : allowsAll .spidermonkey (part 1 (stacks 2)) = true := by decide +kernel
theorem spidermonkey2 : allowsAll .spidermonkey (part 2 (stacks 2)) = true := by decide +kernel
theorem spidermonkey3 : allowsAll .spidermonkey (part 3 (stacks 2)) = true := by decide +kernel
theorem spidermonkey4 : allowsAll .spidermonkey (part 4 (stacks 2)) = true := by decide +kernel
theorem spidermonkey5 : allowsAll .spidermonkey (part 5 (stacks 2)) = true := by decide +kernel
theorem spidermonkey6 : allowsAll .spidermonkey (part 6 (stacks 2)) = true := by decide +kernel

theorem spidermonkey : allows .spidermonkey = true := allows_of_parts fun
  | 0, _ => spidermonkey0
  | 1, _ => spidermonkey1
  | 2, _ => spidermonkey2
  | 3, _ => spidermonkey3
  | 4, _ => spidermonkey4
  | 5, _ => spidermonkey5
  | 6, _ => spidermonkey6

end EcmaEngine.CallerTest
