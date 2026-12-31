import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of SpiderMonkey: the first four parts of the stacks

The others are in `CallerInSpiderMonkey2Test` (spec 003 FR17). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem spidermonkey0 : allowsAll .spidermonkey (part 0 (stacks 2)) = true := by decide +kernel
theorem spidermonkey1 : allowsAll .spidermonkey (part 1 (stacks 2)) = true := by decide +kernel
theorem spidermonkey2 : allowsAll .spidermonkey (part 2 (stacks 2)) = true := by decide +kernel
theorem spidermonkey3 : allowsAll .spidermonkey (part 3 (stacks 2)) = true := by decide +kernel

end EcmaEngine.CallerTest
