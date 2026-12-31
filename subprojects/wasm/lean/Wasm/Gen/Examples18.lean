import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.fle_ 64 (fN.NEG (FNMag.NAN 3 (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NAN 3 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 16 (fN.POS FNMag.INF) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 867566170877301 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2018340450401498 (765 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 4659064 (-2) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 3796480000975685 (-2) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 1821385 (-24) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 389424627931571 (765 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 2917220 (8 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 2738708474837370 (-16) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 32 (fN.POS (FNMag.NORM 7615280 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fle_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.fle_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.float_ 64 (((-1) : Rat) / (404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568 : Rat)) = some (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.float_ 32 (((-7) : Rat) / (5 : Rat)) = some (fN.NEG (FNMag.NORM 3355443 (0 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 32 (100 : Rat) = some (fN.POS (FNMag.NORM 4718592 (6 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 32 ((7 : Rat) / (2 : Rat)) = some (fN.POS (FNMag.NORM 6291456 (1 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 16 (((-795007) : Rat) / (29 : Rat)) = none := by compute
example : Spec.float_ 16 ((3 : Rat) / (2 : Rat)) = none := by compute
example : Spec.float_ 32 ((-1) : Rat) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 16 ((0 : Rat) / (1 : Rat)) = none := by compute
example : Spec.float_ 64 ((7 : Rat) / (5 : Rat)) = some (fN.POS (FNMag.NORM 1801439850948198 (0 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 32 ((5 : Rat) / (2 : Rat)) = some (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 64 (((-3) : Rat) / (404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568 : Rat)) = some (fN.NEG (FNMag.SUBNORM 2 (by decide +kernel))) := by compute
example : Spec.float_ 32 ((22 : Rat) / (7 : Rat)) = some (fN.POS (FNMag.NORM 4793490 (1 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 32 (340282356779733661637539395458142568448 : Rat) = some (fN.POS FNMag.INF) := by compute
example : Spec.float_ 16 (((-22) : Rat) / (7 : Rat)) = none := by compute
example : Spec.float_ 32 (((-3) : Rat) / (2 : Rat)) = some (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 64 (((-1) : Rat) / (44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304 : Rat)) = some (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.float_ 32 ((-340282366920938463463374607431768211456) : Rat) = some (fN.NEG FNMag.INF) := by compute
example : Spec.float_ 32 ((3 : Rat) / (340282366920938463463374607431768211456 : Rat)) = some (fN.POS (FNMag.SUBNORM 6291456 (by decide +kernel))) := by compute
example : Spec.float_ 64 ((1 : Rat) / (2 : Rat)) = some (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.float_ 16 (((-5) : Rat) / (2 : Rat)) = none := by compute
example : Spec.float_ 16 (((-1) : Rat) / (2 : Rat)) = none := by compute
example : Spec.float_ 16 (1 : Rat) = none := by compute
example : Spec.float_ 32 ((1 : Rat) / (85070591730234615865843651857942052864 : Rat)) = some (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.float_ 32 ((1 : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.float_ 64 (((-1) : Rat) / (89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608 : Rat)) = some (fN.NEG (FNMag.SUBNORM 2251799813685248 (by decide +kernel))) := by compute
example : Spec.float_ 32 ((-340282356779733661637539395458142568447) : Rat) = some (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 64 ((179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791 : Rat) / (1 : Rat)) = some (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 64 (((-3) : Rat) / (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 : Rat)) = some (fN.NEG (FNMag.SUBNORM 3377699720527872 (by decide +kernel))) := by compute
example : Spec.float_ 32 (340282366920938463463374607431768211456 : Rat) = some (fN.POS FNMag.INF) := by compute
example : Spec.float_ 32 (((-86735) : Rat) / (71 : Rat)) = some (fN.NEG (FNMag.NORM 1618901 (10 : Int) (by decide +kernel))) := by compute
example : Spec.float_ 64 ((3 : Rat) / (404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568 : Rat)) = some (fN.POS (FNMag.SUBNORM 2 (by decide +kernel))) := by compute
example : Spec.float_ 64 (((-179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792) : Rat) / (1 : Rat)) = some (fN.NEG FNMag.INF) := by compute
example : Spec.float_ 64 ((1 : Rat) / (89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608 : Rat)) = some (fN.POS (FNMag.SUBNORM 2251799813685248 (by decide +kernel))) := by compute
example : Spec.float_ 32 ((0 : Rat) / (1 : Rat)) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NAN 16 (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 6277979 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 16 (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NAN 2 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 8 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS FNMag.INF) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 1903010885760065 (-1) (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 5011290 (93 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 7525352 (2 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 1528071501248521 (-3) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 945833041827675 (3 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4408369021960120 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 927392053108228 (8 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG FNMag.INF) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 8211098 (8 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 0) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.flt_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (BitVec.ofNat 32 1) := by compute
example : Spec.fma_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fma_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fma_ Choices.example_3 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = none := by compute

end Wasm
