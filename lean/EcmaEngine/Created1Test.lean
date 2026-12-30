import EcmaEngine.CreatedTest

/-!
# Functions 1 to 120 of a realm

Each is what CreateBuiltinFunction creates (`BuiltinFunctionTest`). -/

namespace EcmaEngine.BuiltinFunctionTest

open Ecma Ecma.Notation Machine EcmaEngine.FunctionsTest

theorem part0 : areCreated (part 0) = true := by decide +kernel
theorem part1 : areCreated (part 1) = true := by decide +kernel
theorem part2 : areCreated (part 2) = true := by decide +kernel

end EcmaEngine.BuiltinFunctionTest
