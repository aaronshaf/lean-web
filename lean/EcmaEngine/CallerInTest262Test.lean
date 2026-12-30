import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of test262

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem test262 : allows .test262 = true := by decide +kernel

end EcmaEngine.CallerTest
