import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.fbytes_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 128] := by compute
example : Spec.fbytes_ 16 (fN.NEG FNMag.INF) = none := by compute
example : Spec.fbytes_ 16 (fN.POS FNMag.INF) = none := by compute
example : Spec.fbytes_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 4, UInt8.ofNat 64] := by compute
example : Spec.fbytes_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192] := by compute
example : Spec.fbytes_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 232, UInt8.ofNat 191] := by compute
example : Spec.fbytes_ 64 (fN.NEG (FNMag.NORM 1724825565504612 (510 : Int) (by decide +kernel))) = some [UInt8.ofNat 100, UInt8.ofNat 164, UInt8.ofNat 33, UInt8.ofNat 63, UInt8.ofNat 184, UInt8.ofNat 32, UInt8.ofNat 214, UInt8.ofNat 223] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 75] := by compute
example : Spec.fbytes_ 64 (fN.POS FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64, UInt8.ofNat 192] := by compute
example : Spec.fbytes_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.fbytes_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 191] := by compute
example : Spec.fbytes_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 191] := by compute
example : Spec.fbytes_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.fbytes_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 64 (fN.POS (FNMag.NORM 123229442438316 (3 : Int) (by decide +kernel))) = some [UInt8.ofNat 172, UInt8.ofNat 116, UInt8.ofNat 36, UInt8.ofNat 151, UInt8.ofNat 19, UInt8.ofNat 112, UInt8.ofNat 32, UInt8.ofNat 64] := by compute
example : Spec.fbytes_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 32, UInt8.ofNat 192] := by compute
example : Spec.fbytes_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 224, UInt8.ofNat 191] := by compute
example : Spec.fbytes_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 191] := by compute
example : Spec.fbytes_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 255] := by compute
example : Spec.fbytes_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.fbytes_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.fbytes_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.fbytes_ 32 (fN.NEG FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 255] := by compute
example : Spec.fbytes_ 64 (fN.NEG FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 255] := by compute
example : Spec.fbytes_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 63] := by compute
example : Spec.fbytes_ 32 (fN.POS FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 255] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 127] := by compute
example : Spec.fbytes_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64] := by compute

end Wasm
