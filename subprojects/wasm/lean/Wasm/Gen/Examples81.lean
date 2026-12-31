import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS (FNMag.NORM 4503599625273344 (30 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 3204448256) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS (FNMag.NORM 4503599625273344 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.NEG (FNMag.NORM 1048576 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS FNMag.INF) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.NEG (FNMag.NORM 4503599625273344 (30 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1258291200) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.NEG (FNMag.NORM 0 (64 : Int) (by decide +kernel))) = some (BitVec.ofNat 64 14118784831806504960) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.POS (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 1 (63 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS (FNMag.NORM 4503599623176192 (30 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.NEG (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))) = some (BitVec.ofNat 64 14118784831806504959) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.POS (FNMag.NORM 1 (31 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1325400065) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 3217031168) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.NEG (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 2143289344) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.NEG (FNMag.NORM 1 (31 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 1 (31 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 64 4503599627370495) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.POS (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 2139095039) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 64 13832806255468478464) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.POS (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F64 (fN.NEG (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.POS FNMag.INF) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1061158912) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 2143289345) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I32 (fN.POS (FNMag.NORM 4550989 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1069904205) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute

end Wasm
