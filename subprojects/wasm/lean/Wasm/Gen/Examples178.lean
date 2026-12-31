import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NORM 3482471 (-4) (by decide +kernel))) = some [UInt8.ofNat 103, UInt8.ofNat 35, UInt8.ofNat 181, UInt8.ofNat 189] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.zbytes_ StorageType.I8 (BitVec.ofNat 8 0) = some [UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.zbytes_ StorageType.I64 (BitVec.ofNat 64 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.V128 (BitVec.ofNat 128 0) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.I16 (BitVec.ofNat 16 52257) = some [UInt8.ofNat 33, UInt8.ofNat 204] := by compute
example : Spec.zbytes_ StorageType.I16 (BitVec.ofNat 16 0) = some [UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.I32 (BitVec.ofNat 32 2147483648) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 191] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 239, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 232, UInt8.ofNat 63] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 8, UInt8.ofNat 192] := by compute
example : Spec.zbytes_ StorageType.I32 (BitVec.ofNat 32 2147483647) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 203] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 32, UInt8.ofNat 192] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 191] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 191] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 63] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 191] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.NORM 3615182826143264 (-2) (by decide +kernel))) = some [UInt8.ofNat 32, UInt8.ofNat 126, UInt8.ofNat 38, UInt8.ofNat 88, UInt8.ofNat 253, UInt8.ofNat 215, UInt8.ofNat 220, UInt8.ofNat 191] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 48, UInt8.ofNat 67] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64, UInt8.ofNat 191] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 4, UInt8.ofNat 64] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 232, UInt8.ofNat 191] := by compute

end Wasm
