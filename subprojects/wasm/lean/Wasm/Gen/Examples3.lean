import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.atop_ 33 Atop.XOR (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.atop_ 33 Atop.XOR (BitVec.ofNat 33 1) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 0) := by compute
example : Spec.before (TypeUse.IDX (BitVec.ofNat 32 2161594835)) 1 = true := by compute
example : Spec.before (TypeUse.REC 0) 0 = false := by compute
example : Spec.before (TypeUse.REC 16) 2 = false := by compute
example : Spec.before (TypeUse.IDX (BitVec.ofNat 32 4294967295)) 0 = true := by compute
example : Spec.before (TypeUse.REC 16) 255 = true := by compute
example : Spec.before (TypeUse.DEF (RecType.REC []) 4) 1 = true := by compute
example : Spec.before (TypeUse.DEF (RecType.REC []) 5) 1 = true := by compute
example : Spec.before (TypeUse.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [TypeUse.REC 7, TypeUse.IDX (BitVec.ofNat 32 1)] (CompType.ARRAY (FieldType.mk (some Mut.MUT) StorageType.I32)), SubType.SUB none [TypeUse.IDX (BitVec.ofNat 32 1)] (CompType.STRUCT []), SubType.SUB (some Final.FINAL) [TypeUse.IDX (BitVec.ofNat 32 599433571), TypeUse.REC 3] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F64, ValType.REF none HeapType.ANY])]) 6) 2 = true := by compute
example : Spec.before (TypeUse.REC 7) 31 = true := by compute
example : Spec.before (TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.FUNC [] []), SubType.SUB none [] (CompType.FUNC [] [])]) 16) 1 = true := by compute
example : Spec.before (TypeUse.REC 3) 1 = false := by compute
example : Spec.before (TypeUse.REC 2) 2 = false := by compute
example : Spec.before (TypeUse.IDX (BitVec.ofNat 32 1)) 3 = true := by compute
example : Spec.before (TypeUse.IDX (BitVec.ofNat 32 0)) 8 = true := by compute
example : Spec.before (TypeUse.IDX (BitVec.ofNat 32 2)) 0 = true := by compute
example : Spec.before (TypeUse.REC 4) 1 = false := by compute
example : Spec.before (TypeUse.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [TypeUse.IDX (BitVec.ofNat 32 0), TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I32))]) 0] (CompType.STRUCT [FieldType.mk none StorageType.I16, FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.REC 6))])]) 0) 8 = true := by compute
example : Spec.before (TypeUse.REC 1) 0 = false := by compute
example : Spec.before (TypeUse.REC 0) 1 = true := by compute
example : Spec.before (TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.FUNC [] []), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I16)), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I8))]) 1) 8 = true := by compute
example : Spec.before (TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I8)), SubType.SUB none [] (CompType.STRUCT [])]) 2) 0 = true := by compute
example : Spec.before (TypeUse.DEF (RecType.REC []) 3) 0 = true := by compute
example : Spec.binop_ Choices.example_2 NumType.I32 BinOp.Inn.ROTR (BitVec.ofNat 32 0) (BitVec.ofNat 32 629885513) = some [BitVec.ofNat 32 0] := by compute
example : Spec.binop_ Choices.example_4 NumType.I64 BinOp.Inn.ADD (BitVec.ofNat 64 1751148840776610260) (BitVec.ofNat 64 9223372036854775808) = some [BitVec.ofNat 64 10974520877631386068] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.SUB (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.I32 BinOp.Inn.MUL (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) = some [BitVec.ofNat 32 0] := by compute
example : Spec.binop_ Choices.example_3 NumType.I64 BinOp.Inn.AND (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 14081913399489395300) = some [BitVec.ofNat 64 14081913399489395300] := by compute
example : Spec.binop_ Choices.example_2 NumType.I64 (BinOp.Inn.REM Sx.U) (BitVec.ofNat 64 14826190367302488720) (BitVec.ofNat 64 9223372036854775808) = some [BitVec.ofNat 64 5602818330447712912] := by compute
example : Spec.binop_ Choices.example_3 NumType.I32 BinOp.Inn.XOR (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 0) = some [BitVec.ofNat 32 2147483648] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.SUB (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.I32 (BinOp.Inn.SHR Sx.U) (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483648) = some [BitVec.ofNat 32 1] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.ADD (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.I64 BinOp.Inn.ROTL (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 1) = some [BitVec.ofNat 64 1] := by compute
example : Spec.binop_ Choices.example_5 NumType.F32 BinOp.Fnn.DIV (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.I64 BinOp.Inn.MUL (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615) = some [BitVec.ofNat 64 0] := by compute
example : Spec.binop_ Choices.example_3 NumType.F32 BinOp.Fnn.MAX (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.MIN (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.F64 BinOp.Fnn.ADD (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.I32 BinOp.Inn.ADD (BitVec.ofNat 32 1532468174) (BitVec.ofNat 32 2147483647) = some [BitVec.ofNat 32 3679951821] := by compute
example : Spec.binop_ Choices.example_4 NumType.I64 BinOp.Inn.SUB (BitVec.ofNat 64 0) (BitVec.ofNat 64 1060864327252193593) = some [BitVec.ofNat 64 17385879746457358023] := by compute
example : Spec.binop_ Choices.example_5 NumType.I32 BinOp.Inn.SHL (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483647) = some [BitVec.ofNat 32 2147483648] := by compute
example : Spec.binop_ Choices.example_3 NumType.I64 BinOp.Inn.SHL (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 0) = some [BitVec.ofNat 64 9223372036854775807] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.DIV (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 562949953421312 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.COPYSIGN (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.I32 BinOp.Inn.MUL (BitVec.ofNat 32 0) (BitVec.ofNat 32 4294967295) = some [BitVec.ofNat 32 0] := by compute
example : Spec.binop_ Choices.example_3 NumType.I64 BinOp.Inn.ROTL (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775807) = some [BitVec.ofNat 64 9223372036854775808] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.MIN (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_4 NumType.I32 BinOp.Inn.OR (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1) = some [BitVec.ofNat 32 2147483647] := by compute
example : Spec.binop_ Choices.example_3 NumType.I64 BinOp.Inn.ADD (BitVec.ofNat 64 11914817513628098831) (BitVec.ofNat 64 9223372036854775807) = some [BitVec.ofNat 64 2691445476773323022] := by compute
example : Spec.binop_ Choices.example_5 NumType.I64 (BinOp.Inn.DIV Sx.U) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775808) = some [BitVec.ofNat 64 1] := by compute
example : Spec.binop_ Choices.example_2 NumType.I32 BinOp.Inn.OR (BitVec.ofNat 32 0) (BitVec.ofNat 32 2147483648) = some [BitVec.ofNat 32 2147483648] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.MUL (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (53 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.I64 (BinOp.Inn.DIV Sx.U) (BitVec.ofNat 64 16562677625481383976) (BitVec.ofNat 64 18446744073709551615) = some [BitVec.ofNat 64 0] := by compute
example : Spec.binop_ Choices.example_5 NumType.F32 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.MAX (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.I64 BinOp.Inn.XOR (BitVec.ofNat 64 2509048659227079144) (BitVec.ofNat 64 0) = some [BitVec.ofNat 64 2509048659227079144] := by compute
example : Spec.binop_ Choices.example_4 NumType.I64 BinOp.Inn.OR (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 0) = some [BitVec.ofNat 64 9223372036854775807] := by compute
example : Spec.binop_ Choices.example_5 NumType.I32 BinOp.Inn.SUB (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483647) = some [BitVec.ofNat 32 1] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.MAX (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.MIN (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.I64 BinOp.Inn.SHL (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615) = some [BitVec.ofNat 64 0] := by compute
example : Spec.binop_ Choices.example_5 NumType.I32 (BinOp.Inn.SHR Sx.S) (BitVec.ofNat 32 2234681939) (BitVec.ofNat 32 0) = some [BitVec.ofNat 32 2234681939] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.DIV (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.I64 BinOp.Inn.SUB (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = some [BitVec.ofNat 64 0] := by compute
example : Spec.binop_ Choices.example_3 NumType.F64 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 1062654915961352 (16 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.I32 (BinOp.Inn.REM Sx.S) (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 3066475502) = some [BitVec.ofNat 32 918991853] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.SUB (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 3377699720527872 (1 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.ADD (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-2) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.I64 BinOp.Inn.ROTR (BitVec.ofNat 64 3316992242632617413) (BitVec.ofNat 64 13669999872888519483) = some [BitVec.ofNat 64 13910031395695999141] := by compute
example : Spec.binop_ Choices.example_3 NumType.I64 (BinOp.Inn.SHR Sx.S) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 2524071183444825499) = some [BitVec.ofNat 64 18446744073709551615] := by compute
example : Spec.binop_ Choices.example_2 NumType.F64 BinOp.Fnn.MUL (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370494 (-971) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.I64 (BinOp.Inn.REM Sx.U) (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = some [BitVec.ofNat 64 0] := by compute
example : Spec.binop_ Choices.example_2 NumType.F32 BinOp.Fnn.MUL (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (126 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F32 BinOp.Fnn.MAX (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_1 NumType.F64 BinOp.Fnn.COPYSIGN (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_3 NumType.F32 BinOp.Fnn.ADD (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388606 (22 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.I64 (BinOp.Inn.DIV Sx.U) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some [] := by compute
example : Spec.binop_ Choices.example_5 NumType.F32 BinOp.Fnn.MAX (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 7216729 (124 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 7216729 (124 : Int) (by decide +kernel))] := by compute
example : Spec.binop_ Choices.example_5 NumType.I32 (BinOp.Inn.DIV Sx.U) (BitVec.ofNat 32 2402749566) (BitVec.ofNat 32 2147483647) = some [BitVec.ofNat 32 1] := by compute
example : Spec.binop_ Choices.example_5 NumType.I64 (BinOp.Inn.DIV Sx.S) (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 15796443951349471953) = some [BitVec.ofNat 64 18446744073709551613] := by compute
example : Spec.binop_ Choices.example_5 NumType.F64 BinOp.Fnn.DIV (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1022 : Int) (by decide +kernel))] := by compute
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

end Wasm
