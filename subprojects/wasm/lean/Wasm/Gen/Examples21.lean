import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel)) := by compute
example : Spec.fminus_ 16 (fN.NEG FNMag.INF) = fN.POS FNMag.INF := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = fN.NEG (FNMag.NAN 1 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 1 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = fN.NEG (FNMag.NAN 8388607 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = fN.POS (FNMag.NAN 8388607 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = fN.POS (FNMag.NAN 4194304 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 1 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 42067778261502 (2 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 42067778261502 (2 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = fN.NEG (FNMag.NAN 4194305 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 4058206 (-31) (by decide +kernel))) = fN.NEG (FNMag.NORM 4058206 (-31) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = fN.NEG (FNMag.NAN 4194304 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG FNMag.INF) = fN.POS FNMag.INF := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS FNMag.INF) = fN.NEG FNMag.INF := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = fN.NEG (FNMag.NAN 1 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 1 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 1208333263609086 (-255) (by decide +kernel))) = fN.NEG (FNMag.NORM 1208333263609086 (-255) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG FNMag.INF) = fN.POS FNMag.INF := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = fN.POS (FNMag.NAN 4194305 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = fN.POS (FNMag.NAN 1 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (-126) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = fN.POS (FNMag.NAN 1 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fminus_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel)) := by compute
example : Spec.fminus_ 32 (fN.NEG (FNMag.NORM 1877225 (-32) (by decide +kernel))) = fN.POS (FNMag.NORM 1877225 (-32) (by decide +kernel)) := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 3940649673949184 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_1 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 780407486814675 (-1) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_1 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.POS (FNMag.NORM 5884755 (3 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2316414 (3 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1769735 (3 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_5 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 16 (fN.POS FNMag.INF) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.POS (FNMag.NORM 1180356667769838 (8 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4022334815340005 (8 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 32 (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_2 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.NEG FNMag.INF) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 1466816116059805 (-4) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (51 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 7498448 (-4) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1540802 (-2) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.POS FNMag.INF) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.NEG (FNMag.NORM 6764206 (-62) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (-22) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_4 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_4 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (-125) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NORM 2068191017354519 (2 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 3 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1048576 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 6291455 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 32 (fN.POS FNMag.INF) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 7892829 (2 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194302 (-126) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 3694824 (0 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 7340032 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 3 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370494 (-971) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 2 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 6244774 (4 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 6244772 (-122) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 7340032 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (-125) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_5 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.NORM 1085884802337885 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 3880627017192076 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.POS (FNMag.NORM 2161034 (-24) (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 3492428221440058 (8 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (51 : Int) (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_4 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_3 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fmul_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fnat 64 9223372036854775807 = none := by compute
example : Spec.fnat 16 32768 = none := by compute
example : Spec.fnat 32 8388608 = none := by compute
example : Spec.fnat 64 0 = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fnat 64 2 = some (fN.POS (FNMag.NORM 2 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fnat 32 256 = some (fN.POS (FNMag.NORM 256 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fnat 64 4503599627370495 = some (fN.POS (FNMag.NORM 4503599627370495 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fnat 64 2047 = some (fN.POS (FNMag.NORM 2047 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fnat 32 4294967295 = none := by compute
example : Spec.fnat 16 33 = none := by compute
example : Spec.fnat 16 1 = none := by compute
example : Spec.fnat 64 9007199254740991 = none := by compute
example : Spec.fnat 16 65536 = none := by compute
example : Spec.fnat 64 9007199254740992 = none := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NAN 4 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 2821857848713174 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 16 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 16 (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = BitVec.ofNat 32 0 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 5416728 (-2) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 4 (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = BitVec.ofNat 32 0 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 5280888 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS FNMag.INF) = BitVec.ofNat 32 1 := by compute
example : Spec.fne_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = BitVec.ofNat 32 1 := by compute

end Wasm
