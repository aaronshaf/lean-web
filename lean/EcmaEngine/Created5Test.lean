import EcmaEngine.CreatedTest

/-!
# Functions 481 to 588 of a realm

Each is what CreateBuiltinFunction creates (`BuiltinFunctionTest`). -/

namespace EcmaEngine.BuiltinFunctionTest

open Ecma Ecma.Notation Machine EcmaEngine.FunctionsTest

theorem part12 : areCreated (part 12) = true := by decide +kernel
theorem part13 : areCreated (part 13) = true := by decide +kernel
theorem part14 : areCreated (part 14) = true := by decide +kernel

end EcmaEngine.BuiltinFunctionTest
