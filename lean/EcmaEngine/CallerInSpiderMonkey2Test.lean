import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of SpiderMonkey: the last three parts of the stacks

The others are in `CallerInSpiderMonkey1Test` (spec 003 FR17). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem spidermonkey4 : allowsAll .spidermonkey (part 4 (stacks 2)) = true := by decide +kernel
theorem spidermonkey5 : allowsAll .spidermonkey (part 5 (stacks 2)) = true := by decide +kernel
theorem spidermonkey6 : allowsAll .spidermonkey (part 6 (stacks 2)) = true := by decide +kernel

end EcmaEngine.CallerTest
