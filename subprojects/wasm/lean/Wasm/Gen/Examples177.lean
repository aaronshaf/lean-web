import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.zbytes_ StorageType.I16 (BitVec.ofNat 16 32767) = some [UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.zbytes_ StorageType.I16 (BitVec.ofNat 16 1) = some [UInt8.ofNat 1, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.I8 (BitVec.ofNat 8 84) = some [UInt8.ofNat 84] := by compute
example : Spec.zbytes_ StorageType.V128 (BitVec.ofNat 128 158494220114315953972707761984661057812) = some [UInt8.ofNat 20, UInt8.ofNat 113, UInt8.ofNat 143, UInt8.ofNat 45, UInt8.ofNat 127, UInt8.ofNat 163, UInt8.ofNat 101, UInt8.ofNat 19, UInt8.ofNat 83, UInt8.ofNat 69, UInt8.ofNat 18, UInt8.ofNat 58, UInt8.ofNat 95, UInt8.ofNat 224, UInt8.ofNat 60, UInt8.ofNat 119] := by compute
example : Spec.zbytes_ StorageType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 16, UInt8.ofNat 128] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.I32 (BitVec.ofNat 32 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 63] := by compute
example : Spec.zbytes_ StorageType.I64 (BitVec.ofNat 64 9223372036854775807) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.I8 (BitVec.ofNat 8 1) = some [UInt8.ofNat 1] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.V128 (BitVec.ofNat 128 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.I16 (BitVec.ofNat 16 65535) = some [UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.I32 (BitVec.ofNat 32 0) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.I8 (BitVec.ofNat 8 127) = some [UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.I8 (BitVec.ofNat 8 128) = some [UInt8.ofNat 128] := by compute
example : Spec.zbytes_ StorageType.I32 (BitVec.ofNat 32 4294967295) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.I64 (BitVec.ofNat 64 18446744073709551615) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.I8 (BitVec.ofNat 8 255) = some [UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.I32 (BitVec.ofNat 32 663947937) = some [UInt8.ofNat 161, UInt8.ofNat 10, UInt8.ofNat 147, UInt8.ofNat 39] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 15, UInt8.ofNat 0] := by compute
example : Spec.zbytes_ StorageType.V128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.I64 (BitVec.ofNat 64 9223372036854775808) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 255] := by compute
example : Spec.zbytes_ StorageType.F32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 75] := by compute
example : Spec.zbytes_ StorageType.I64 (BitVec.ofNat 64 0) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute

end Wasm
