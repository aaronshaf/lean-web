import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.nbytes_ NumType.I32 (BitVec.ofNat 32 718644208) = some [UInt8.ofNat 240, UInt8.ofNat 163, UInt8.ofNat 213, UInt8.ofNat 42] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64] := by compute
example : Spec.nbytes_ NumType.I64 (BitVec.ofNat 64 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.I64 (BitVec.ofNat 64 9223372036854775807) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.I32 (BitVec.ofNat 32 2147483647) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.I32 (BitVec.ofNat 32 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.I32 (BitVec.ofNat 32 2147483648) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.I32 (BitVec.ofNat 32 0) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.I32 (BitVec.ofNat 32 4294967295) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64, UInt8.ofNat 63] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 4398102 (-62) (by decide +kernel))) = some [UInt8.ofNat 22, UInt8.ofNat 28, UInt8.ofNat 195, UInt8.ofNat 160] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.I64 (BitVec.ofNat 64 9223372036854775808) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64, UInt8.ofNat 192] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 1608409424635711 (24 : Int) (by decide +kernel))) = some [UInt8.ofNat 63, UInt8.ofNat 167, UInt8.ofNat 104, UInt8.ofNat 0, UInt8.ofNat 215, UInt8.ofNat 182, UInt8.ofNat 117, UInt8.ofNat 65] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 63] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 48, UInt8.ofNat 195] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 32, UInt8.ofNat 64] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 16, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.I64 (BitVec.ofNat 64 18446744073709551615) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 239, UInt8.ofNat 127] := by compute

end Wasm
