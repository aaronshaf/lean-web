import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of JavaScriptCore

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

theorem javascriptcore : allows .javascriptcore = true := by decide +kernel

end EcmaEngine.CallerTest
