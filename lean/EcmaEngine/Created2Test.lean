import EcmaEngine.CreatedTest

/-!
# Functions 121 to 240 of a realm

Each is what CreateBuiltinFunction creates (`BuiltinFunctionTest`). -/

namespace EcmaEngine.BuiltinFunctionTest

open Ecma Ecma.Notation Machine EcmaEngine.FunctionsTest

theorem part3 : areCreated (part 3) = true := by decide +kernel
theorem part4 : areCreated (part 4) = true := by decide +kernel
theorem part5 : areCreated (part 5) = true := by decide +kernel

end EcmaEngine.BuiltinFunctionTest
