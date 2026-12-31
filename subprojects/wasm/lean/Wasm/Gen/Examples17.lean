import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.fdiv_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2796203 (-1) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2796203 (21 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (53 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 2814749767106560 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 768880 (124 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 2 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 5033165 (21 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 549407432953488 (-510) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 8374246 (-93) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2106136 (93 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2702159776422298 (-2) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-51) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (104 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 64 (fN.POS (FNMag.NORM 2029330459863778 (16 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2142496293566828 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4350230307228559 (14 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_5 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_3 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1 (1021 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194306 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388606 (-1) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 844424930131968 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.NORM 3214517 (-2) (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (971 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1022 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_4 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_2 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (-24) (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fdiv_ Choices.example_1 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.feq_ 16 (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 16 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 16 (fN.POS FNMag.INF) (fN.POS FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 2 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 2858468278078520 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NAN 3 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 6 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 5 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 2 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NAN 4 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 2 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 6 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 4 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NAN 4 (by decide +kernel))) (fN.NEG (FNMag.NORM 2389137158935259 (-510) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NAN 5 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 16 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 4481665161595672 (-510) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 3 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 2813787 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NAN 5 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG FNMag.INF) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 6173577 (-32) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 16 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 6514954 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 2 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 3 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 2886807513962888 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NAN 2 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 2641710 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 16 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NAN 4 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 7612912 (-3) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.NAN 16 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 3 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 8 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.feq_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.fexp_ 64 (179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791 : Rat) = some (1023 : Int) := by compute
example : Spec.fexp_ 16 ((1 : Rat) / (2 : Rat)) = none := by compute
example : Spec.fexp_ 32 ((7 : Rat) / (5 : Rat)) = some (0 : Int) := by compute
example : Spec.fexp_ 64 ((1 : Rat) / (1 : Rat)) = some (0 : Int) := by compute
example : Spec.fexp_ 32 ((7 : Rat) / (2 : Rat)) = some (1 : Int) := by compute
example : Spec.fexp_ 64 (((-3) : Rat) / (2 : Rat)) = some (-1022) := by compute
example : Spec.fexp_ 16 (((-22) : Rat) / (7 : Rat)) = none := by compute
example : Spec.fexp_ 32 ((1 : Rat) / (170141183460469231731687303715884105728 : Rat)) = some (-126) := by compute
example : Spec.fexp_ 32 ((356148 : Rat) / (31 : Rat)) = some (13 : Int) := by compute
example : Spec.fexp_ 32 (((-340282366920938463463374607431768211456) : Rat) / (1 : Rat)) = some (-126) := by compute
example : Spec.fexp_ 32 (((-5) : Rat) / (2 : Rat)) = some (-126) := by compute
example : Spec.fexp_ 64 (((-1) : Rat) / (1 : Rat)) = some (-1022) := by compute
example : Spec.fexp_ 32 (340282366920938463463374607431768211456 : Rat) = some (128 : Int) := by compute
example : Spec.fexp_ 32 (((-1) : Rat) / (85070591730234615865843651857942052864 : Rat)) = some (-126) := by compute
example : Spec.fexp_ 16 (((-7) : Rat) / (5 : Rat)) = none := by compute
example : Spec.fexp_ 32 ((3 : Rat) / (2 : Rat)) = some (0 : Int) := by compute
example : Spec.fexp_ 32 ((3 : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = some (-126) := by compute
example : Spec.fexp_ 64 (((-179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791) : Rat) / (1 : Rat)) = some (-1022) := by compute
example : Spec.fexp_ 64 (((-3) : Rat) / (404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568 : Rat)) = some (-1022) := by compute
example : Spec.fexp_ 32 (((-1) : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = some (-126) := by compute
example : Spec.fexp_ 64 ((22 : Rat) / (7 : Rat)) = some (1 : Int) := by compute
example : Spec.fexp_ 64 ((0 : Rat) / (1 : Rat)) = some (-1022) := by compute
example : Spec.fexp_ 16 (((-1) : Rat) / (2 : Rat)) = none := by compute
example : Spec.fexp_ 16 ((100 : Rat) / (1 : Rat)) = none := by compute
example : Spec.fexp_ 16 ((5 : Rat) / (2 : Rat)) = none := by compute
example : Spec.fexp_ 32 ((3 : Rat) / (340282366920938463463374607431768211456 : Rat)) = some (-126) := by compute
example : Spec.fexp_ 32 (((-3) : Rat) / (340282366920938463463374607431768211456 : Rat)) = some (-126) := by compute
example : Spec.fexp_ 64 ((1 : Rat) / (404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568 : Rat)) = some (-1022) := by compute
example : Spec.fexp_ 64 ((179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792 : Rat) / (1 : Rat)) = some (1023 : Int) := by compute
example : Spec.fexp_ 32 ((-340282356779733661637539395458142568448) : Rat) = some (-126) := by compute
example : Spec.fexp_ 32 ((1 : Rat) / (85070591730234615865843651857942052864 : Rat)) = some (-126) := by compute
example : Spec.fexp_ 32 (((-1) : Rat) / (170141183460469231731687303715884105728 : Rat)) = some (-126) := by compute
example : Spec.ffloor_ Choices.example_2 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 16 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.ffloor_ Choices.example_3 64 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_4 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 16 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.ffloor_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_4 16 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.ffloor_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_4 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_4 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_3 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_3 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.NEG (FNMag.NAN 6 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_3 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_3 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.NORM 7480139 (-4) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_3 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_4 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute

end Wasm
