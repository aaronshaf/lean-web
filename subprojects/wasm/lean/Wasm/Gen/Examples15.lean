import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.fbytes_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64, UInt8.ofNat 64] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 0] := by compute
example : Spec.fbytes_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 63] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64] := by compute
example : Spec.fbytes_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 63] := by compute
example : Spec.fceil_ Choices.example_1 16 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fceil_ Choices.example_2 32 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fceil_ Choices.example_4 64 (fN.POS (FNMag.NORM 3222768817128347 (24 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 3222768975872000 (24 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 16 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.POS (FNMag.NAN 7 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 32 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.NEG (FNMag.NAN 16 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 32 (fN.POS (FNMag.NORM 2631028 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 64 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fceil_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_5 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 64 (fN.NEG (FNMag.NORM 809555292972414 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_4 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fceil_ Choices.example_5 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_2 32 (fN.NEG (FNMag.NORM 3925881 (-32) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_3 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fceil_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = [fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = [fN.NEG FNMag.INF] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS FNMag.INF) = [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 2097489246548614 (-4) (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = [fN.NEG (FNMag.NORM 2097489246548614 (-4) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 7976885 (3 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = [fN.NEG (FNMag.NORM 7976885 (3 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 432752 (-3) (by decide +kernel))) = [fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 871882556772835 (-2) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.POS (FNMag.NORM 871882556772835 (-2) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2778878634790208 (765 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = [fN.POS FNMag.INF] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 526836 (-3) (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 220075429487847 (8 : Int) (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = [fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 459739 (-124) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = [fN.NEG (FNMag.NORM 459739 (-124) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = [fN.NEG FNMag.INF] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.NEG (FNMag.NAN 4194305 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.NEG FNMag.INF] := by compute
example : Spec.fcopysign_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = [fN.POS (FNMag.NAN 4194305 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = [fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 530796 (-93) (by decide +kernel))) (fN.NEG (FNMag.NORM 1566744 (31 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 530796 (-93) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = [fN.NEG FNMag.INF] := by compute
example : Spec.fcopysign_ 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = [fN.NEG FNMag.INF] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG FNMag.INF) = [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fcopysign_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-24) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_3 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = none := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1501199875790165 (-2) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.POS FNMag.INF) (fN.POS FNMag.INF) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = none := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.NORM 4103299847618551 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1234333355955535 (-1) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2796203 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1501199875790165 (1022 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 16 (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = none := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_3 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_3 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_5 64 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.POS (FNMag.NORM 3436358 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 3436358 (-22) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 325557 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 8075213 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 2814749767106560 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2796203 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2796203 (-1) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2796203 (21 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute

end Wasm
