import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.binop_ Choices.example_5 NumType.I32 BinOp.Inn.AND (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) = some [BitVec.ofNat 32 1] := by compute
example : Spec.binop_ Choices.example_3 NumType.I32 BinOp.Inn.XOR (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483648) = some [BitVec.ofNat 32 2147483647] := by compute
example : Spec.binop_ Choices.example_3 NumType.I32 BinOp.Inn.ROTL (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483648) = some [BitVec.ofNat 32 1] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.MAX (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F32 BinOp.Fnn.MAX (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F64 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F64 BinOp.Fnn.MIN (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MIN (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.MIN (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F64 BinOp.Fnn.MAX (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.DIV (fN.POS (FNMag.NORM 4016311176722207 (-2) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4016311176722207 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.F64 BinOp.Fnn.MAX (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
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
example : Spec.blocktype_ (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 4 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F32, VALUE := Val.REF_EXTERN (Ref.REF_ARRAY_ADDR 1) : GlobalInst }, { TYPE := GlobalType.mk none ValType.BOT, VALUE := Val.REF_I31_NUM (BitVec.ofNat 31 1) : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none), BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 0)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 0 : TagInst }], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 6, FIELDS := [] : ArrayInst }], EXNS := [{ TAG := 2, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 2)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 4, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [1, 1], DATAS := [], ELEMS := [8, 1], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 1) [] [] : FuncInst }], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [{ TYPE := RefType.REF (some Null.NULL) HeapType.NOEXTERN, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 2, FIELDS := [Val.REF_NULL_ADDR] : ExnInst }, { TAG := 3, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 0)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, none, none], MODULE := { TYPES := [], TAGS := [2], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 4294967295)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) (some (BitVec.ofNat 64 0))) (RefType.REF none HeapType.BOT), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none (HeapType.REC 0), REFS := [] : ElemInst }, { TYPE := RefType.REF none HeapType.BOT, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 1, FIELDS := [] : ArrayInst }, { TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : ArrayInst }], EXNS := [{ TAG := 0, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [2], FUNCS := [2], DATAS := [], ELEMS := [2], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.RESULT none) = some (InstrType.mk [] [] []) := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk (some Mut.MUT) ValType.I64, VALUE := Val.REF_FUNC_ADDR 2 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 1, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 1271921610)) = none := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18200421066213655662) none) (RefType.REF none (HeapType.IDX (BitVec.ofNat 32 4294967295))), REFS := [] : TableInst }, { TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) (RefType.REF none HeapType.EXTERN), REFS := [] : TableInst }], FUNCS := [{ TYPE := DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.FUNC [] []), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.F64))]) 2, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 2, FIELDS := [FieldVal.PACK PackType.I8 (BitVec.ofNat 8 255)] : ArrayInst }, { TYPE := DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [])]) 1, FIELDS := [FieldVal.REF_FUNC_ADDR 2] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 0], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [1, 1, 255, 2, 2, 1, 0, 3, 1, 0, 2, 7, 0, 3, 0, 0], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.RESULT none) = some (InstrType.mk [] [] []) := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [0, 8, 7], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.RESULT (some ValType.V128)) = some (InstrType.mk [] [] [ValType.V128]) := by compute
example : Spec.blocktype_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : StructInst }], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 2, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BlockType.IDX (BitVec.ofNat 32 1)) = none := by compute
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

end Wasm
