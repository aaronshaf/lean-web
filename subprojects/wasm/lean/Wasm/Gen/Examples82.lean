import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.rational 32 (FNMag.SUBNORM 1 (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NORM 933950268713705 (-16) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NORM 0 (-126) (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NAN 2251799813685248 (by decide +kernel)) = false := by compute
example : Spec.rational 32 (FNMag.NORM 0 (1 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NORM 4194304 (0 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NORM 8388607 (127 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NORM 2097152 (1 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.SUBNORM 0 (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NORM 0 (23 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NORM 4194304 (1 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NORM 0 (-1) (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NAN 1 (by decide +kernel)) = false := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.I64 NumType.I64 (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.reinterpret__ NumType.I32 NumType.F32 (BitVec.ofNat 32 4294967295) = some (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.POS (FNMag.NORM 2641629977702784 (2 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.I64 NumType.I32 (BitVec.ofNat 64 9223372036854775807) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.NEG FNMag.INF) = some (fN.NEG FNMag.INF) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 64 4503599627370496) := by compute
example : Spec.reinterpret__ NumType.I32 NumType.I64 (BitVec.ofNat 32 2147483647) = none := by compute
example : Spec.reinterpret__ NumType.I64 NumType.F32 (BitVec.ofNat 64 1) = none := by compute
example : Spec.reinterpret__ NumType.I64 NumType.F32 (BitVec.ofNat 64 9223372036854775808) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG FNMag.INF) = none := by compute
example : Spec.reinterpret__ NumType.I32 NumType.F64 (BitVec.ofNat 32 0) = none := by compute
example : Spec.reinterpret__ NumType.I64 NumType.I64 (BitVec.ofNat 64 9590956165903720369) = some (BitVec.ofNat 64 9590956165903720369) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.I32 NumType.I32 (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.POS (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.I32 NumType.I32 (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.reinterpret__ NumType.I64 NumType.F32 (BitVec.ofNat 64 0) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 3481272320) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.I32 NumType.I64 (BitVec.ofNat 32 3349720641) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.POS (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1325400063) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.POS (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some (BitVec.ofNat 64 4890909195324358657) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.POS (FNMag.NORM 0 (64 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.POS (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.NEG (FNMag.NORM 2097152 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.NEG (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 3472883711) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.POS (FNMag.NORM 0 (32 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 2147483649) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.POS (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 64 0) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute

end Wasm
