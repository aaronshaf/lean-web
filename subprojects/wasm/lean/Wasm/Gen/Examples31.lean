import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.frelaxed_nmadd_ Choices.example_3 32 (fN.NEG (FNMag.NORM 2698350 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 6638430 (-8) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 6638430 (-8) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_3 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 1048576 (-1) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_3 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 7427657 (24 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 7427656 (24 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_2 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS FNMag.INF) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_5 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 2 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_2 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NORM 1 (-126) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (24 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 3187208464575061 (-24) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 3187208514906709 (28 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 562949953421310 (2 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_3 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4 (52 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NORM 795282108232378 (-24) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_4 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.POS (FNMag.NORM 2952754692339162 (32 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NORM 3810038832610915 (-3) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 562949953421312 (1 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_3 64 (fN.NEG FNMag.INF) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 7394331 (2 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_4 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_2 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 2293545 (31 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 1324669 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 993502 (1 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_4 32 (fN.POS (FNMag.NORM 7438866 (-62) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel)), fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 446536 (16 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_5 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_4 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_4 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.frelaxed_nmadd_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 3377699720527871 (by decide +kernel))] := by compute
example : Spec.fround_ 16 2 (1 : Int) = some FNMag.INF := by compute
example : Spec.fround_ 32 4294967295 (128 : Int) = some FNMag.INF := by compute
example : Spec.fround_ 16 32767 (32767 : Int) = some FNMag.INF := by compute
example : Spec.fround_ 32 16777217 (127 : Int) = some FNMag.INF := by compute
example : Spec.fround_ 32 1 (2 : Int) = some (FNMag.SUBNORM 1 (by decide +kernel)) := by compute
example : Spec.fround_ 64 2047 (-18446744073709551617) = some (FNMag.SUBNORM 2047 (by decide +kernel)) := by compute
example : Spec.fround_ 16 2 (-32768) = some FNMag.INF := by compute
example : Spec.fround_ 32 8388607 (-4294967296) = some (FNMag.SUBNORM 8388607 (by decide +kernel)) := by compute
example : Spec.fround_ 64 18446744073709551616 (1023 : Int) = some FNMag.INF := by compute
example : Spec.fround_ 16 32768 (32767 : Int) = some FNMag.INF := by compute
example : Spec.fround_ 64 9007199254740992 (-18446744073709551616) = none := by compute
example : Spec.fround_ 32 8388608 (128 : Int) = some FNMag.INF := by compute
example : Spec.fround_ 32 16777217 (0 : Int) = some (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fround_ 16 8 (-1) = some FNMag.INF := by compute
example : Spec.fround_ 64 0 (9223372036854775807 : Int) = some (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.fround_ 16 65535 (65535 : Int) = some FNMag.INF := by compute
example : Spec.fround_ 64 4503599627370495 (18446744073709551616 : Int) = some (FNMag.SUBNORM 4503599627370495 (by decide +kernel)) := by compute
example : Spec.fround_ 32 16777215 (2147483648 : Int) = some FNMag.INF := by compute
example : Spec.fround_ 64 9007199254740992 (-1022) = some (FNMag.NORM 0 (-1021) (by decide +kernel)) := by compute
example : Spec.fround_ 32 16777216 (-2147483649) = none := by compute
example : Spec.fround_ 32 8388608 (127 : Int) = some (FNMag.NORM 0 (127 : Int) (by decide +kernel)) := by compute
example : Spec.fround_ 64 9007199254740992 (1022 : Int) = some (FNMag.NORM 0 (1023 : Int) (by decide +kernel)) := by compute
example : Spec.fround_ 32 16777215 (-1) = some (FNMag.NORM 8388607 (-1) (by decide +kernel)) := by compute
example : Spec.fsame__ 32 16 (fN.POS (FNMag.NORM 0 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 16 64 (fN.POS FNMag.INF) = some (fN.POS FNMag.INF) := by compute
example : Spec.fsame__ 64 32 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.fsame__ 64 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.fsame__ 32 32 (fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 16 32 (fN.NEG FNMag.INF) = some (fN.NEG FNMag.INF) := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 16 16 (fN.POS FNMag.INF) = some (fN.POS FNMag.INF) := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NORM 0 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.fsame__ 32 32 (fN.NEG (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 32 (fN.NEG (FNMag.NORM 4503599626321920 (31 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.POS (FNMag.NORM 4503324749463552 (14 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 64 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 0 (64 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (64 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 32 (fN.POS (FNMag.NORM 1 (31 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 1 (31 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.NEG FNMag.INF) = some (fN.NEG FNMag.INF) := by compute
example : Spec.fsame__ 32 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-149) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 32 (fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.NORM 2497437412482935 (8 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2497437412482935 (8 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 32 (fN.POS (FNMag.NORM 4503599626321920 (31 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (32 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4503599090499584 (62 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 4051113 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2174924730925056 (-1) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 64 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 16 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NORM 0 (16 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 64 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS FNMag.INF) = some (fN.POS FNMag.INF) := by compute
example : Spec.fsame__ 32 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NORM 128 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NORM 0 (63 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (63 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NORM 3468599213892787 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NORM 256 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 16 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 1 (63 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 32 (fN.NEG (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 32 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 16 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 32 (fN.POS (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.POS (FNMag.NORM 68719476736 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NORM 0 (16 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 32 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 16 (fN.POS (FNMag.NORM 128 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NORM 4503462188417024 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4503599090499584 (127 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4503599090499584 (127 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 16 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NORM 4503324749463552 (14 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 16 (fN.NEG FNMag.INF) = some (fN.NEG FNMag.INF) := by compute
example : Spec.fsame__ 64 32 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 32 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (fN.NEG FNMag.INF) := by compute
example : Spec.fsame__ 32 16 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NORM 8388352 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NORM 252412 (3 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NORM 137438953472 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4503599090499584 (63 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 32 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 16 (fN.POS (FNMag.NORM 0 (16 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) := by compute
example : Spec.fsame__ 32 16 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 64 64 (fN.POS FNMag.INF) = some (fN.POS FNMag.INF) := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NORM 8388352 (14 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 16 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.fsame__ 32 64 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.fsame__ 32 16 (fN.POS (FNMag.NORM 8388096 (14 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 16 (fN.NEG (FNMag.NORM 4503530907893760 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 16 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.fsame__ 64 32 (fN.POS (FNMag.NORM 2097152 (31 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))) := by compute
example : Spec.fsamemag__ 32 64 (FNMag.SUBNORM 0 (by decide +kernel)) = some (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.fsamemag__ 16 16 FNMag.INF = some FNMag.INF := by compute
example : Spec.fsamemag__ 64 32 (FNMag.NORM 4503599625273344 (31 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (32 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NORM 0 (31 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (31 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 64 (FNMag.NAN 4194305 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 16 (FNMag.SUBNORM 1 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NAN 4194304 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 16 (FNMag.NAN 1 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NORM 8388607 (30 : Int) (by decide +kernel)) = some (FNMag.NORM 8388607 (30 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NORM 4194304 (0 : Int) (by decide +kernel)) = some (FNMag.NORM 4194304 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NORM 0 (-1) (by decide +kernel)) = some (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 16 (FNMag.SUBNORM 4503599627370495 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 64 (FNMag.NORM 1906679578052415 (-1) (by decide +kernel)) = some (FNMag.NORM 1906679578052415 (-1) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 16 32 FNMag.INF = some FNMag.INF := by compute
example : Spec.fsamemag__ 32 64 (FNMag.NORM 5507740 (62 : Int) (by decide +kernel)) = some (FNMag.NORM 2956945396858880 (62 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 16 (FNMag.NORM 137438953472 (15 : Int) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 32 FNMag.INF = some FNMag.INF := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NORM 8388607 (31 : Int) (by decide +kernel)) = some (FNMag.NORM 8388607 (31 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 64 (FNMag.NORM 0 (23 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (23 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NORM 0 (0 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 64 (FNMag.NAN 8388607 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 64 (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel)) = some (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NORM 8388607 (127 : Int) (by decide +kernel)) = some (FNMag.NORM 8388607 (127 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 32 (FNMag.NORM 0 (31 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (31 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 16 (FNMag.NORM 8388480 (15 : Int) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 64 (FNMag.NORM 1 (63 : Int) (by decide +kernel)) = some (FNMag.NORM 536870912 (63 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 64 (FNMag.NORM 0 (64 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (64 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 16 (FNMag.NORM 68719476736 (15 : Int) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 64 (FNMag.NORM 0 (1 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 64 (FNMag.NORM 2097152 (1 : Int) (by decide +kernel)) = some (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 16 (FNMag.NORM 8388352 (14 : Int) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 16 (FNMag.NORM 256 (15 : Int) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 64 (FNMag.NORM 0 (-1) (by decide +kernel)) = some (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 16 (FNMag.SUBNORM 0 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 16 (FNMag.NORM 4194304 (-1) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 64 (FNMag.NORM 0 (-126) (by decide +kernel)) = some (FNMag.NORM 0 (-126) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 32 (FNMag.NAN 2251799813685249 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 64 (FNMag.SUBNORM 4503599627370495 (by decide +kernel)) = some (FNMag.SUBNORM 4503599627370495 (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 64 (FNMag.NAN 1 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NORM 0 (32 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (32 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 32 (FNMag.NORM 4503599623176192 (30 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (31 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 16 (FNMag.NORM 0 (-1022) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 32 32 (FNMag.NORM 4194304 (1 : Int) (by decide +kernel)) = some (FNMag.NORM 4194304 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 64 (FNMag.NORM 0 (1 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 16 (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 16 (FNMag.NORM 0 (52 : Int) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 64 (FNMag.NAN 4503599627370495 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 32 (FNMag.NORM 4503599626321920 (31 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (32 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 32 64 (FNMag.SUBNORM 8388607 (by decide +kernel)) = some (FNMag.NORM 4503598553628672 (-127) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 32 (FNMag.NORM 4503599625273344 (30 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (31 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 16 FNMag.INF = some FNMag.INF := by compute
example : Spec.fsamemag__ 64 32 (FNMag.NORM 0 (0 : Int) (by decide +kernel)) = some (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 32 (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel)) = some (FNMag.NORM 2097152 (1 : Int) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 16 (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 64 (FNMag.NORM 2251799813685248 (-1) (by decide +kernel)) = some (FNMag.NORM 2251799813685248 (-1) (by decide +kernel)) := by compute
example : Spec.fsamemag__ 64 32 (FNMag.NAN 2251799813685248 (by decide +kernel)) = none := by compute
example : Spec.fsamemag__ 64 64 (FNMag.SUBNORM 1 (by decide +kernel)) = some (FNMag.SUBNORM 1 (by decide +kernel)) := by compute
example : Spec.fsize Fnn.F64 = 64 := by compute
example : Spec.fsize Fnn.F32 = 32 := by compute
example : Spec.fsqrt_ Choices.example_1 16 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fsqrt_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1865452045155277 (-1) (by decide +kernel))] := by compute

end Wasm
