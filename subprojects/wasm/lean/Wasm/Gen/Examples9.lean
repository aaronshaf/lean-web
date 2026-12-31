import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [BitVec.ofNat 32 2143289344] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 18442240474082181119] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 1258291200] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.F64 (CvtOp.Fnn_Fnn.PROMOTE (by decide +kernel)) (fN.NEG (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599090499584 (62 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [BitVec.ofNat 64 9223372036854775807] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [BitVec.ofNat 32 2147483649] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 4895412794951729151] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS FNMag.INF) = some [BitVec.ofNat 64 9218868437227405312] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 3212836864] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F64 NumType.I32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S) (fN.POS (FNMag.NORM 910700480305348 (-1) (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [BitVec.ofNat 32 4290772992] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 9218868437227405311] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [BitVec.ofNat 64 0] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 3223322624] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [BitVec.ofNat 64 0] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 3767633 (-16) (by decide +kernel))) = some [BitVec.ofNat 32 3082386769] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 13835058055282163712] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [BitVec.ofNat 64 9223372036854775809] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.NEG (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))) = some [] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 13836183955189006336] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F64 NumType.I32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 2] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 2] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.NEG (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 2147483776] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 1651942075658383 (24 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 13940292788787343503] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F64 NumType.F32 (CvtOp.Fnn_Fnn.DEMOTE (by decide +kernel)) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 1333788671] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.U) (fN.POS (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 9223371487098961920] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 4841369599423283200] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.I64 NumType.F32 (CvtOp.Inn_Fnn.CONVERT Sx.S) (BitVec.ofNat 64 3955634426955975002) = some [fN.POS (FNMag.NORM 6001906 (61 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [BitVec.ofNat 64 9223372036854775808] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [BitVec.ofNat 64 4503599627370495] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.I64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 9223372036854775808] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 4613937818241073152] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U) (fN.POS (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 9223372036854777856] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.TRUNC Sx.U) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 3225419776] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [BitVec.ofNat 32 3204448256] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 3472883712] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 4607182418800017408] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 3481272320] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [BitVec.ofNat 32 2147483648] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [BitVec.ofNat 32 8388607] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG FNMag.INF) = some [BitVec.ofNat 64 18442240474082181120] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [BitVec.ofNat 64 18444492273895866368] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U) (fN.POS FNMag.INF) = some [BitVec.ofNat 32 4294967295] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.POS (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 9223372036854774784] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F32 NumType.I64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U) (fN.NEG (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 0] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.POS (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 9223372036854774784] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 18442240474082181120] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 13832806255468478464] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 0 (32 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 1333788672] := by compute

end Wasm
