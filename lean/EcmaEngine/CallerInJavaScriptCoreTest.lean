import EcmaEngine.CallerStacksTest

/-!
# No strict function is a caller in the profile of JavaScriptCore

For every stack that is two deep (`CallerTest`). -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

/-- The seven parts of the stacks, each a theorem of its own. -/
theorem javascriptcore0 : allowsAll .javascriptcore (part 0 (stacks 2)) = true := by decide +kernel
theorem javascriptcore1 : allowsAll .javascriptcore (part 1 (stacks 2)) = true := by decide +kernel
theorem javascriptcore2 : allowsAll .javascriptcore (part 2 (stacks 2)) = true := by decide +kernel
theorem javascriptcore3 : allowsAll .javascriptcore (part 3 (stacks 2)) = true := by decide +kernel
theorem javascriptcore4 : allowsAll .javascriptcore (part 4 (stacks 2)) = true := by decide +kernel
theorem javascriptcore5 : allowsAll .javascriptcore (part 5 (stacks 2)) = true := by decide +kernel
theorem javascriptcore6 : allowsAll .javascriptcore (part 6 (stacks 2)) = true := by decide +kernel

theorem javascriptcore : allows .javascriptcore = true := allows_of_parts fun
  | 0, _ => javascriptcore0
  | 1, _ => javascriptcore1
  | 2, _ => javascriptcore2
  | 3, _ => javascriptcore3
  | 4, _ => javascriptcore4
  | 5, _ => javascriptcore5
  | 6, _ => javascriptcore6

end EcmaEngine.CallerTest
