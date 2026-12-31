import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F32 BinOp.Fnn.SUB (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.ADD (fN.NEG (FNMag.NORM 120560 (-1) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.SUB (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F32 BinOp.Fnn.MUL (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.MAX (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F32 BinOp.Fnn.MIN (fN.NEG FNMag.INF) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.MAX (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F64 BinOp.Fnn.DIV (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.MIN (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F64 BinOp.Fnn.MIN (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 3426746617560291 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 3426746617560291 (0 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F32 BinOp.Fnn.MUL (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.MIN (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MAX (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F64 BinOp.Fnn.MUL (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.binop_ Choices.example_5 NumType.F64 BinOp.Fnn.DIV (fN.POS FNMag.INF) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MIN (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.SUB (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.SUB (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 7186167 (-8) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4224723 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F64 BinOp.Fnn.COPYSIGN (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F32 BinOp.Fnn.MUL (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 2024887 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2024886 (-126) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.MAX (fN.NEG (FNMag.NORM 4073918321058925 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F64 BinOp.Fnn.MAX (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.I64 (BinOp.Inn.REM Sx.S) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 0) = some [] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.MUL (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F32 BinOp.Fnn.SUB (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1 (23 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F32 BinOp.Fnn.ADD (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.MAX (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.MAX (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F32 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F64 BinOp.Fnn.MIN (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.DIV (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1 (1022 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F32 BinOp.Fnn.MAX (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.binop_ Choices.example_4 NumType.F32 BinOp.Fnn.DIV (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.SUB (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F64 BinOp.Fnn.COPYSIGN (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.MIN (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F32 BinOp.Fnn.DIV (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388606 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MUL (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.COPYSIGN (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.MUL (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F32 BinOp.Fnn.MUL (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MIN (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.SUB (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.SUB (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MUL (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.MUL (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1048576 (0 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F32 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.ADD (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (2 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.I32 (BinOp.Inn.DIV Sx.S) (BitVec.ofNat 32 3179332083) (BitVec.ofNat 32 0) = some [] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.COPYSIGN (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.SUB (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (-126) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.DIV (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.ADD (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F64 BinOp.Fnn.ADD (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.DIV (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.SUB (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.COPYSIGN (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.SUB (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MIN (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.COPYSIGN (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MAX (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.ADD (fN.POS FNMag.INF) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.binop_ Choices.example_4 NumType.F64 BinOp.Fnn.MUL (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.SUB (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.ADD (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.SUB (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F64 BinOp.Fnn.ADD (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.COPYSIGN (fN.POS (FNMag.NORM 6347545 (-3) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 6347545 (-3) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.ADD (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F32 BinOp.Fnn.MUL (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MAX (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.ADD (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.MUL (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.MIN (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.bit true = BitVec.ofNat 1 1 := by compute
example : Spec.bit false = BitVec.ofNat 1 0 := by compute
example : Spec.bitand (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = BitVec.ofNat 1 0 := by compute
example : Spec.bitand (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = BitVec.ofNat 1 0 := by compute
example : Spec.bitand (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = BitVec.ofNat 1 0 := by compute
example : Spec.bitand (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = BitVec.ofNat 1 1 := by compute
example : Spec.bitor (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = BitVec.ofNat 1 1 := by compute
example : Spec.bitor (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = BitVec.ofNat 1 0 := by compute
example : Spec.bitor (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = BitVec.ofNat 1 1 := by compute
example : Spec.bitor (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = BitVec.ofNat 1 1 := by compute
example : Spec.bitxor (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = BitVec.ofNat 1 0 := by compute
example : Spec.bitxor (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = BitVec.ofNat 1 0 := by compute
example : Spec.bitxor (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = BitVec.ofNat 1 1 := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]) 0, DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))]) 0], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 0)) = some (InstrType.mk [ValType.I32, ValType.I64] [] [ValType.F32]) := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]) 0, DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))]) 0], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 1)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 2, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.RESULT (some ValType.F32)) = some (InstrType.mk [] [] [ValType.F32]) := by compute
example : Spec.blocktype_ (State.mk { TAGS := [{ TYPE := TypeUse.IDX (BitVec.ofNat 32 0) : TagInst }, { TYPE := TypeUse.REC 0 : TagInst }], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [some (Val.REF_EXTERN (Ref.REF_EXTERN (Ref.REF_I31_NUM (BitVec.ofNat 31 0))))], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 1)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 4 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F32, VALUE := Val.REF_EXTERN (Ref.REF_ARRAY_ADDR 1) : GlobalInst }, { TYPE := GlobalType.mk none ValType.BOT, VALUE := Val.REF_I31_NUM (BitVec.ofNat 31 1) : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.RESULT none) = some (InstrType.mk [] [] []) := by compute
example : Spec.blocktype_ (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 0 : TagInst }], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none HeapType.NONE), REFS := [] : TableInst }], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 33, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 1)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [some (Val.VCONST VecType.V128 (BitVec.ofNat 128 0)), some (Val.REF_EXN_ADDR 8)], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.RESULT (some ValType.I64)) = some (InstrType.mk [] [] [ValType.I64]) := by compute
example : Spec.blocktype_ (State.mk { TAGS := [{ TYPE := TypeUse.REC 2 : TagInst }, { TYPE := TypeUse.REC 4 : TagInst }], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 3, FIELDS := [] : ArrayInst }, { TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 1, DefType.DEF (RecType.REC []) 3], TAGS := [0, 1], GLOBALS := [], MEMS := [0, 33], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 3297891964)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, none, none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [0, 0, 2, 0, 2, 33, 7, 0, 2, 33, 3, 255, 100, 2, 0, 0], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 0)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.I64, VALUE := Val.REF_HOST_ADDR 1 : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 2621705928083014995) none) (some Share.SHARED), BYTES := [UInt8.ofNat 127] : MemInst }, { TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) (some (BitVec.ofNat 64 1))) (some Share.SHARED), BYTES := [UInt8.ofNat 127] : MemInst }], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [{ TYPE := RefType.REF none HeapType.NOEXTERN, REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 3, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [0, 0], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.RESULT (some (ValType.REF none HeapType.ANY))) = some (InstrType.mk [] [] [ValType.REF none HeapType.ANY]) := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : StructInst }, { TYPE := DefType.DEF (RecType.REC []) 1, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [some (Val.REF_HOST_ADDR 2)], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [2, 33, 3], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 4294967295)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none HeapType.FUNC), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 7, FIELDS := [] : StructInst }, { TYPE := DefType.DEF (RecType.REC []) 5, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, none, none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.RESULT (some (ValType.REF none HeapType.ARRAY))) = some (InstrType.mk [] [] [ValType.REF none HeapType.ARRAY]) := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 16, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 4294967295) [] [] : FuncInst }], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.BOT, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 255, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 2)) = none := by compute
example : Spec.bool false = 0 := by compute
example : Spec.bool true = 1 := by compute
example : Spec.canon_ 8 = none := by compute
example : Spec.canon_ 0 = none := by compute
example : Spec.canon_ 16 = none := by compute
example : Spec.canon_ 64 = some 2251799813685248 := by compute
example : Spec.canon_ 33 = none := by compute
example : Spec.canon_ 1 = none := by compute
example : Spec.canon_ 32 = some 4194304 := by compute
example : Spec.canon_ 128 = none := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NAN 16 (by decide +kernel))) = some false := by compute
example : Spec.canonical 16 (fN.NEG FNMag.INF) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some false := by compute
example : Spec.canonical 16 (fN.POS FNMag.INF) = some true := by compute
example : Spec.canonical 64 (fN.POS FNMag.INF) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some false := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some false := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 5268382 (2 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some false := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some false := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG FNMag.INF) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some false := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some false := by compute
example : Spec.canonical 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG FNMag.INF) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some false := by compute
example : Spec.canonical 32 (fN.POS FNMag.INF) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some false := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some false := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 3589255 (32 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 962658230139011 (-4) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some false := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some false := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 99719680926592 (-2) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some true := by compute
example : Spec.canonical 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some true := by compute
example : Spec.cbytes_ ConstType.I64 (BitVec.ofNat 64 0) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.cbytes_ ConstType.F32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 75] := by compute
example : Spec.cbytes_ ConstType.I64 (BitVec.ofNat 64 9223372036854775808) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.cbytes_ ConstType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.cbytes_ ConstType.F32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 255] := by compute
example : Spec.cbytes_ ConstType.I32 (BitVec.ofNat 32 2105735796) = some [UInt8.ofNat 116, UInt8.ofNat 250, UInt8.ofNat 130, UInt8.ofNat 125] := by compute
example : Spec.cbytes_ ConstType.V128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.cbytes_ ConstType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64] := by compute
example : Spec.cbytes_ ConstType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.cbytes_ ConstType.F32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.cbytes_ ConstType.I32 (BitVec.ofNat 32 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.cbytes_ ConstType.I64 (BitVec.ofNat 64 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.cbytes_ ConstType.F64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 15, UInt8.ofNat 128] := by compute
example : Spec.cbytes_ ConstType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute

end Wasm
