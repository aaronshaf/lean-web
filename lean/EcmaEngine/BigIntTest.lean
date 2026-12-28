import Ecma.Gen.Es2026.Clauses.BigintObjects
import Ecma.Gen.Es2026.Clauses.TypeConversion
import EcmaEngine.PrimTest

/-!
# Tests of BigInts

The kernel runs the steps of BigInt.asIntN and BigInt.asUintN (§21.2.2.1, §21.2.2.2) as ES2026 writes them.
-/

namespace EcmaEngine.BigIntTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test
open EcmaEngine.PrimTest (big)

/-- What a function of BigInt gives for a number of bits and a BigInt, as a mathematical value. -/
def callOn (id behaviour : Name) (bits n : Int) : Alg := alg id [] [
  .let_ 1 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm behaviour), .list []]),
  .let_ 2 n%"result" (.prim .evaluateBuiltin [var n%"F", none_, .list [.prim .toNumber [num bits], big n], none_]),
  .return_ 3 (.prim .toMath [.field (var n%"result") n%"Value"])]

def program : Machine.Program :=
  lower { algs := .ofEntries (([Ecma.Gen.Es2026.«%BigInt.asIntN%», Ecma.Gen.Es2026.«%BigInt.asUintN%»,
      Ecma.Gen.Es2026.«ToIndex», Ecma.Gen.Es2026.«ToBigInt», Ecma.Gen.Es2026.«ToPrimitive»,
      Ecma.Gen.Es2026.«ToIntegerOrInfinity», Ecma.Gen.Es2026.«ToNumber»,
      callOn n%"Int3Of25" n%"%BigInt.asIntN%" 3 25, callOn n%"Int3Of-27" n%"%BigInt.asIntN%" 3 (-27),
      callOn n%"Uint3Of-27" n%"%BigInt.asUintN%" 3 (-27),
      callOn n%"HugeOf1" n%"%BigInt.asIntN%" (2 ^ 53 - 1) 1, callOn n%"HugeOf0" n%"%BigInt.asIntN%" (2 ^ 53 - 1) 0,
      callOn n%"HugeOf-1" n%"%BigInt.asIntN%" (2 ^ 53 - 1) (-1),
      callOn n%"HugeUintOf1" n%"%BigInt.asUintN%" (2 ^ 53 - 1) 1,
      callOn n%"HugeUintOf-1" n%"%BigInt.asUintN%" (2 ^ 53 - 1) (-1)]).map fun (a : Alg) => (a.id, a)) }
    PrimTest.parser

/-- The integer that an algorithm returns. -/
def result (main : Name) : Option Int :=
  match outcomeOf program 200 main [] with
  | .returns n _ _ => some n
  | _ => none

/-- spec 012 FR7 (§21.2.2.1, §21.2.2.2): integers with 3 bits, with a sign and without one. -/
theorem integers_of_few_bits :
    result n%"Int3Of25" = some 1 ∧ result n%"Int3Of-27" = some (-3) ∧ result n%"Uint3Of-27" = some 5 := by
  decide +kernel

/-- spec 012 FR7, spec 011 FR8 (§21.2.2.1, §21.2.2.2): with 2^53 - 1 bits, no step writes 2^(2^53 - 1) out. Only a result that
has all of those bits stops the run. -/
theorem integers_of_many_bits :
    result n%"HugeOf1" = some 1 ∧ result n%"HugeOf0" = some 0 ∧ result n%"HugeOf-1" = some (-1) ∧
    result n%"HugeUintOf1" = some 1 ∧
    outcomeOf program 200 n%"HugeUintOf-1" [] = .stops (.limit n%"BigInt size") := by
  decide +kernel

end EcmaEngine.BigIntTest
