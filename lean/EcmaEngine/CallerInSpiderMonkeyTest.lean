import EcmaEngine.CallerInSpiderMonkey1Test
import EcmaEngine.CallerInSpiderMonkey2Test

/-!
# No strict function is a caller in the profile of SpiderMonkey

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem spidermonkey : allows .spidermonkey = true := allows_of_parts fun
  | 0, _ => spidermonkey0
  | 1, _ => spidermonkey1
  | 2, _ => spidermonkey2
  | 3, _ => spidermonkey3
  | 4, _ => spidermonkey4
  | 5, _ => spidermonkey5
  | 6, _ => spidermonkey6

end EcmaEngine.CallerTest
