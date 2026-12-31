import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 5280888 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NAN 16 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NAN 16 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 6 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 3 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 3 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 2 (by decide +kernel))) (fN.POS (FNMag.NORM 5419352 (4 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 6 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 16 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 2 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 5432498 (-8) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 1087976391418726 (-3) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.NAN 5 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 6 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 6657875 (8 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 3 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NAN 4 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NAN 2 (by decide +kernel))) (fN.POS (FNMag.NORM 3452035088428696 (-2) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 3800467 (124 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 6 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 245740236722809 (-2) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NAN 7 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NAN 2 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 3 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NAN 2 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 2 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NAN 3 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 6 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fnearest_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_3 16 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fnearest_ Choices.example_4 64 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fnearest_ Choices.example_5 16 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_3 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 32 (fN.NEG (FNMag.NORM 8354931 (-4) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 32 (fN.POS (FNMag.NORM 4447909 (31 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4447909 (31 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_3 64 (fN.POS (FNMag.NORM 689237059356797 (-1020) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_3 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fnearest_ Choices.example_4 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 32 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_3 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_4 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.NEG (FNMag.NORM 3355257911146764 (4 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 3377699720527872 (4 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 32 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_3 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_2 64 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fnearest_ Choices.example_1 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fnearest_ Choices.example_1 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 16 (fN.NEG FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fneg_ 64 (fN.POS FNMag.INF) = [fN.NEG FNMag.INF] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 5509686 (62 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 5509686 (62 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 16 (fN.POS FNMag.INF) = [fN.NEG FNMag.INF] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = [fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 104194817606850 (1020 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 104194817606850 (1020 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = [fN.NEG (FNMag.NAN 4194305 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 8377514 (8 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 8377514 (8 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = [fN.POS (FNMag.NAN 4194305 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = [fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS FNMag.INF) = [fN.NEG FNMag.INF] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = [fN.POS (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = [fN.NEG (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = [fN.NEG (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 1691632037011194 (-16) (by decide +kernel))) = [fN.POS (FNMag.NORM 1691632037011194 (-16) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = [fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = [fN.NEG (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = [fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = [fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = [fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = [fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fneg_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fof (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F32, VALUE := Val.REF_EXN_ADDR 2 : GlobalInst }, { TYPE := GlobalType.mk none ValType.V128, VALUE := Val.REF_STRUCT_ADDR 0 : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk none (StorageType.REF none HeapType.EXTERN)))]) 4], TAGS := [1, 7], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [0, 7], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk none (StorageType.REF none HeapType.EXTERN)))]) 4], TAGS := [1, 7], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [0, 7], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.fof (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 16 : TagInst }, { TYPE := TypeUse.REC 4 : TagInst }], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none HeapType.FUNC), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.fof (State.mk { TAGS := [{ TYPE := TypeUse.REC 2 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none ValType.I64, VALUE := Val.REF_STRUCT_ADDR 2 : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 12042212095618196285) none) none, BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 4, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }, { TYPE := DefType.DEF (RecType.REC []) 16, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 1232793121) [] [] : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [{ TAG := 1, FIELDS := [] : ExnInst }] : Store } { LOCALS := [some (Val.REF_FUNC_ADDR 7), some (Val.VCONST VecType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105727))], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [some (Val.REF_FUNC_ADDR 7), some (Val.VCONST VecType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105727))], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.fof (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) none, BYTES := [UInt8.ofNat 255, UInt8.ofNat 128, UInt8.ofNat 34] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.FUNC [] [])]) 4, FIELDS := [] : ArrayInst }, { TYPE := DefType.DEF (RecType.REC []) 3, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [some (Val.REF_HOST_ADDR 3)], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [some (Val.REF_HOST_ADDR 3)], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.fof (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk (some Mut.MUT) ValType.I32, VALUE := Val.REF_EXTERN (Ref.REF_FUNC_ADDR 1) : GlobalInst }, { TYPE := GlobalType.mk none ValType.F32, VALUE := Val.REF_FUNC_ADDR 2 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.BOT, REFS := [] : ElemInst }, { TYPE := RefType.REF none HeapType.EXTERN, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : ArrayInst }, { TYPE := DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [])]) 0, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.fof (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.I32, VALUE := Val.REF_STRUCT_ADDR 2 : GlobalInst }, { TYPE := GlobalType.mk none ValType.F64, VALUE := Val.REF_EXN_ADDR 33 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 0, DefType.DEF (RecType.REC []) 2, DefType.DEF (RecType.REC []) 4], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 0, DefType.DEF (RecType.REC []) 2, DefType.DEF (RecType.REC []) 4], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.fof (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.I32, VALUE := Val.REF_FUNC_ADDR 0 : GlobalInst }, { TYPE := GlobalType.mk none ValType.F32, VALUE := Val.REF_HOST_ADDR 8 : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (some Share.SHARED), BYTES := [] : MemInst }], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 7060819214936744662) none) (RefType.REF none HeapType.BOT), REFS := [] : TableInst }, { TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF none (HeapType.DEF (RecType.REC []) 4)), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.NOFUNC, REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 4, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [0], GLOBALS := [], MEMS := [100, 0, 2], TABLES := [1], FUNCS := [2, 2, 1], DATAS := [1, 0, 2], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [0], GLOBALS := [], MEMS := [100, 0, 2], TABLES := [1], FUNCS := [2, 2, 1], DATAS := [1, 0, 2], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.fof (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [some (Val.REF_STRUCT_ADDR 1), none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [2], MEMS := [2], TABLES := [255, 2, 1], FUNCS := [255, 1, 33, 2, 0, 2, 31, 1, 0, 2, 1, 1, 1, 8, 1, 8], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [some (Val.REF_STRUCT_ADDR 1), none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [2], MEMS := [2], TABLES := [255, 2, 1], FUNCS := [255, 1, 33, 2, 0, 2, 31, 1, 0, 2, 1, 1, 1, 8, 1, 8], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.fof (State.mk { TAGS := [{ TYPE := TypeUse.IDX (BitVec.ofNat 32 1) : TagInst }, { TYPE := TypeUse.DEF (RecType.REC []) 8 : TagInst }], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 4, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, some (Val.REF_STRUCT_ADDR 0)], MODULE := { TYPES := [], TAGS := [1, 2, 1], GLOBALS := [], MEMS := [1, 2], TABLES := [1, 2, 255, 1], FUNCS := [1], DATAS := [1], ELEMS := [2, 2, 3], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [none, some (Val.REF_STRUCT_ADDR 0)], MODULE := { TYPES := [], TAGS := [1, 2, 1], GLOBALS := [], MEMS := [1, 2], TABLES := [1, 2, 255, 1], FUNCS := [1], DATAS := [1], ELEMS := [2, 2, 3], EXPORTS := [] : ModuleInst } : Frame } := by compute

end Wasm
