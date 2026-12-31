import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 16, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.I64 (BitVec.ofNat 64 18446744073709551615) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 239, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 8, UInt8.ofNat 64] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 32, UInt8.ofNat 192] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 7300989 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 125, UInt8.ofNat 103, UInt8.ofNat 239, UInt8.ofNat 63] := by compute
example : Spec.nbytes_ NumType.I64 (BitVec.ofNat 64 0) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.I64 (BitVec.ofNat 64 9983291200491070203) = some [UInt8.ofNat 251, UInt8.ofNat 162, UInt8.ofNat 141, UInt8.ofNat 254, UInt8.ofNat 115, UInt8.ofNat 198, UInt8.ofNat 139, UInt8.ofNat 138] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64, UInt8.ofNat 64] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 4, UInt8.ofNat 64] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 232, UInt8.ofNat 63] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 232, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 15, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 224, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 16, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 224, UInt8.ofNat 63] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 2389904793546383 (-8) (by decide +kernel))) = some [UInt8.ofNat 143, UInt8.ofNat 46, UInt8.ofNat 68, UInt8.ofNat 18, UInt8.ofNat 155, UInt8.ofNat 125, UInt8.ofNat 120, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 4, UInt8.ofNat 192] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 203] := by compute

end Wasm
