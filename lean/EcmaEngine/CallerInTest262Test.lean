import EcmaEngine.CallerInTest2621Test
import EcmaEngine.CallerInTest2622Test

/-!
# No strict function is a caller in the profile of test262

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem test262 : allows .test262 = true := allows_of_parts fun
  | 0, _ => test2620
  | 1, _ => test2621
  | 2, _ => test2622
  | 3, _ => test2623
  | 4, _ => test2624
  | 5, _ => test2625
  | 6, _ => test2626

end EcmaEngine.CallerTest
