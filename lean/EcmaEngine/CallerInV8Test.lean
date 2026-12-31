import EcmaEngine.CallerInV81Test
import EcmaEngine.CallerInV82Test

/-!
# No strict function is a caller in the profile of V8

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem v8 : allows .v8 = true := allows_of_parts fun
  | 0, _ => v80
  | 1, _ => v81
  | 2, _ => v82
  | 3, _ => v83
  | 4, _ => v84
  | 5, _ => v85
  | 6, _ => v86

end EcmaEngine.CallerTest
