import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of SpiderMonkey

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem spidermonkey : allows .spidermonkey = true := by decide +kernel

end EcmaEngine.CallerTest
