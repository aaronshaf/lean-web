import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ffloor_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_3 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_3 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 64 (fN.POS (FNMag.NORM 183585156622563 (-255) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 32 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.ffloor_ Choices.example_5 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 32 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.ffloor_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_4 32 (fN.NEG (FNMag.NORM 1061244 (-4) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.ffloor_ Choices.example_3 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_3 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_3 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_2 64 (fN.NEG (FNMag.NORM 2463190611026439 (-510) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_5 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.ffloor_ Choices.example_1 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fge_ 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NAN 2 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 16 (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 211986 (-32) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 4739793 (-93) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 16 (fN.POS FNMag.INF) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 1045649 (31 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 141622855426657 (2 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NORM 1795659142843428 (3 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NORM 4496672419823791 (-2) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 5324068 (-93) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2237154 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NORM 3453910509638376 (-2) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 3050745139243458 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 1356819815109599 (8 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fge_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 16 (fN.POS FNMag.INF) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 16 (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS FNMag.INF) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NAN 16 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 725219720448269 (-16) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NAN 2 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 2530986829953672 (32 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 2253053757886575 (-4) (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 5877229 (-93) (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 4285090 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4778219 (32 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 1282350448139783 (3 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 1898566 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fgt_ 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fgt_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute

end Wasm
