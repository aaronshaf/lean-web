import EcmaEngine.Binary64.Bits
import EcmaEngine.PrimResult

/-!
# Tests of the Math object's primitives

Real numbers, which stay as they were said until a Number is asked for, and what V8 computes for them (§21.3). The kernel runs
them; the bits are those that Node 26.15.1 gives.
-/

namespace EcmaEngine.MathTest

open Ecma Ecma.Machine EcmaEngine.PrimResult

abbrev M : Model := model .v8

/-- What V8 answers for a function and Numbers, by their bits. -/
def v8 (f : Name) (xs : List Nat) : Option Nat :=
  (V8.Fdlibm.mathFunction f (xs.map Binary64.ofBits)).map Binary64.toBits

/-- spec 012 FR8 (§21.3.2): the trigonometric functions and their inverses, with an argument whose remainder by π/2 needs many
digits of π: `Math.sin(1e22)`. -/
theorem trigonometric_functions_of_v8 :
    v8 n%"%Math.sin%" [0x3FF0000000000000] = some 0x3FEAED548F090CEE ∧
    v8 n%"%Math.sin%" [0x4480F0CF064DD592] = some 0xBFEB453AB76BF397 ∧
    v8 n%"%Math.cos%" [0x412E848000000000] = some 0x3FEDF9DF9906D32C ∧
    v8 n%"%Math.tan%" [0x4000000000000000] = some 0xC0017AF62E0950F8 ∧
    v8 n%"%Math.asin%" [0xBFEFAE147AE147AE] = some 0xBFF6DE3C6F33D51D ∧
    v8 n%"%Math.acos%" [0x3FE6666666666666] = some 0x3FE973E83F5D5C9B ∧
    v8 n%"%Math.atan%" [0x3FE0000000000000] = some 0x3FDDAC670561BB4F ∧
    v8 n%"%Math.atan2%" [0xBFF0000000000000, 0xBFF0000000000000] = some 0xC002D97C7F3321D2 := by
  decide +kernel

/-- spec 012 FR8 (§21.3.2): the exponential function down to the smallest Number, logarithms, also of a subnormal Number, and
hyperbolic functions. -/
theorem exponential_functions_of_v8 :
    v8 n%"%Math.exp%" [0x3FF0000000000000] = some 0x4005BF0A8B145769 ∧ v8 n%"%Math.exp%" [0xC087480000000000] = some 1 ∧
    v8 n%"%Math.expm1%" [0x3EE4F8B588E368F1] = some 0x3EE4F8BC681CDFB6 ∧
    v8 n%"%Math.log%" [0x000012688B70E62B] = some 0xC0864E69394D9508 ∧
    v8 n%"%Math.log1p%" [0x3FE0000000000000] = some 0x3FD9F323ECBF984C ∧
    v8 n%"%Math.log2%" [0x4024000000000000] = some 0x400A934F0979A371 ∧
    v8 n%"%Math.log10%" [0x4008000000000000] = some 0x3FDE8927964FD5FD ∧
    v8 n%"%Math.sinh%" [0x3FF0000000000000] = some 0x3FF2CD9FC44EB982 ∧
    v8 n%"%Math.cosh%" [0x3FF0000000000000] = some 0x3FF8B07551D9F550 ∧
    v8 n%"%Math.tanh%" [0x3FD3333333333333] = some 0x3FD2A4DDA7D914FA ∧
    v8 n%"%Math.asinh%" [0x4000000000000000] = some 0x3FF719218313D087 ∧
    v8 n%"%Math.acosh%" [0x4000000000000000] = some 0x3FF5124271980434 ∧
    v8 n%"%Math.atanh%" [0x3FE0000000000000] = some 0x3FE193EA7AAD030A := by
  decide +kernel

/-- spec 012 FR8 (§21.3.2.9, §21.3.2.19): the cube root, and the length of a vector with three elements and with five, which V8
adds up in two ways. -/
theorem roots_of_v8 :
    v8 n%"%Math.cbrt%" [0x4000000000000000] = some 0x3FF428A2F98D728B ∧
    v8 n%"%Math.hypot%" [0x3FF0000000000000, 0x4000000000000000, 0x4008000000000000] = some 0x400DEEEA11683F48 ∧
    v8 n%"%Math.hypot%" [0x3FF0000000000000, 0x4000000000000000, 0x4008000000000000, 0x4010000000000000, 0x4014000000000000] =
      some 0x401DAA2FEFAAE1D8 ∧
    v8 n%"%Math.pow%" [0x3FF0000000000000, 0x4000000000000000] = none := by
  decide +kernel

def num (bits : Nat) : Value M := .num (Binary64.ofBits bits)
def math (n : Int) : Value M := .math (.int n)

/-- spec 011 FR2 (§5.2.5, §21.3): a real number that is not rational is what the steps said of it, and an approximation is asked
for with the function and the Numbers it was given. The nearest Number to a square root is exact, and one whose value nobody
can name stops the run. -/
theorem real_numbers :
    given (M := M) .realFunction [.val (.enum n%"sine"), .val (math 1)] = .value (.real (.apply n%"sine" (.rational 1))) ∧
    given (M := M) .mul [.val (.real .pi), .val (math 2)] = .value (.real (.mul .pi (.rational 2))) ∧
    given (M := M) .approximate [.val (.real .pi), .val (.enum n%"%Math.acos%"), .val (num 0xBFF0000000000000)] =
      .value (num 0x400921FB54442D18) ∧
    given (M := M) .approximate [.val (.real .pi), .val (.enum n%"%Math.pow%"), .val (num 0)] =
      .fault (.unsupported n%"%Math.pow%") ∧
    given (M := M) .toNumber [.val (.real (.apply n%"square root" (.rational 2)))] = .value (num 0x3FF6A09E667F3BCD) ∧
    given (M := M) .toNumber [.val (.real .pi)] = .fault (.stuck n%"argument types") := by
  decide +kernel

/-- Math.round, Math.floor, Math.ceil and Math.trunc of a Number that has a fraction (§21.3.2). -/
def integral (how : Name) (bits : Nat) : Given M := given .integral [.val (.enum how), .val (num bits)]

/-- spec 011 FR2 (§21.3.2.10, §21.3.2.11, §21.3.2.16, §21.3.2.29, §21.3.2.37): -2.5 and 2.5 in the four directions; halves go up. -/
theorem integral_numbers :
    integral n%"closest" 0xC004000000000000 = .value (num 0xC000000000000000) ∧
    integral n%"closest" 0x4004000000000000 = .value (num 0x4008000000000000) ∧
    integral n%"not greater" 0xC004000000000000 = .value (num 0xC008000000000000) ∧
    integral n%"not less" 0xC004000000000000 = .value (num 0xC000000000000000) ∧
    integral n%"toward zero" 0xC004000000000000 = .value (num 0xC000000000000000) ∧
    given (M := M) .leadingZeros [.val (num 0x3FF0000000000000)] = .value (math 31) ∧
    given (M := M) .leadingZeros [.val (num 0)] = .value (math 32) := by
  decide +kernel

end EcmaEngine.MathTest
