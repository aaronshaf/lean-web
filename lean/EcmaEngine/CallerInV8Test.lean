import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of V8

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem v8 : allows .v8 = true := by decide +kernel

end EcmaEngine.CallerTest
