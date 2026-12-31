import EcmaEngine.CallerInJavaScriptCore1Test
import EcmaEngine.CallerInJavaScriptCore2Test

/-!
# No strict function is a caller in the profile of JavaScriptCore

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem javascriptcore : allows .javascriptcore = true := allows_of_parts fun
  | 0, _ => javascriptcore0
  | 1, _ => javascriptcore1
  | 2, _ => javascriptcore2
  | 3, _ => javascriptcore3
  | 4, _ => javascriptcore4
  | 5, _ => javascriptcore5
  | 6, _ => javascriptcore6

end EcmaEngine.CallerTest
