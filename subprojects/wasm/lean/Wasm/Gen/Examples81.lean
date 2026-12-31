import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 8, UInt8.ofNat 192] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 63] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 15, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 240, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 48, UInt8.ofNat 67] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 63] := by compute
example : Spec.nbytes_ NumType.F64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 239, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 75] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 248, UInt8.ofNat 191] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 255] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 63] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS FNMag.INF) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 127] := by compute
example : Spec.nbytes_ NumType.F32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 192, UInt8.ofNat 63] := by compute
example : Spec.nearz ((7 : Rat) / (5 : Rat)) = (1 : Int) := by compute
example : Spec.nearz (((-1) : Rat) / (1 : Rat)) = (-1) := by compute
example : Spec.nearz (1 : Rat) = (1 : Int) := by compute
example : Spec.nearz (((-3) : Rat) / (2 : Rat)) = (-2) := by compute
example : Spec.nearz ((100 : Rat) / (1 : Rat)) = (100 : Int) := by compute
example : Spec.nearz ((7 : Rat) / (2 : Rat)) = (4 : Int) := by compute
example : Spec.nearz ((22 : Rat) / (7 : Rat)) = (3 : Int) := by compute
example : Spec.nearz ((3 : Rat) / (2 : Rat)) = (2 : Int) := by compute
example : Spec.nearz (((-22) : Rat) / (7 : Rat)) = (-3) := by compute
example : Spec.nearz (((-7) : Rat) / (5 : Rat)) = (-1) := by compute
example : Spec.nearz ((332970 : Rat) / (100 : Rat)) = (3330 : Int) := by compute
example : Spec.nearz ((5 : Rat) / (2 : Rat)) = (2 : Int) := by compute
example : Spec.nearz (((-5) : Rat) / (2 : Rat)) = (-2) := by compute
example : Spec.nearz (((-1) : Rat) / (2 : Rat)) = (0 : Int) := by compute
example : Spec.nearz (0 : Rat) = (0 : Int) := by compute
example : Spec.nearz ((1 : Rat) / (2 : Rat)) = (0 : Int) := by compute
example : Spec.number [] = 0 := by compute
example : Spec.number [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0] = 10 := by compute
example : Spec.number [BitVec.ofNat 1 1, BitVec.ofNat 1 1] = 3 := by compute
example : Spec.number [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0] = 47754 := by compute
example : Spec.number [BitVec.ofNat 1 0, BitVec.ofNat 1 0] = 0 := by compute
example : Spec.number [BitVec.ofNat 1 0] = 0 := by compute
example : Spec.nunpack StorageType.I32 = some NumType.I32 := by compute
example : Spec.nunpack StorageType.I16 = some NumType.I32 := by compute
example : Spec.nunpack StorageType.I64 = some NumType.I64 := by compute
example : Spec.nunpack (StorageType.REF none HeapType.NOEXTERN) = none := by compute
example : Spec.nunpack StorageType.F32 = some NumType.F32 := by compute
example : Spec.nunpack StorageType.V128 = none := by compute
example : Spec.nunpack StorageType.BOT = none := by compute
example : Spec.nunpack StorageType.F64 = some NumType.F64 := by compute
example : Spec.nunpack StorageType.I8 = some NumType.I32 := by compute
example : Spec.opt_ (X := Nat) [2] = some (some 2) := by compute
example : Spec.opt_ (X := Nat) [] = some none := by compute
example : Spec.opt_ (X := Nat) [2, 2, 31, 1, 0, 1, 1, 2, 2, 2, 0, 2, 0, 0, 3, 2] = none := by compute
example : Spec.opt_ (X := Nat) [1, 2] = none := by compute
example : Spec.opt_ (X := Nat) [33] = some (some 33) := by compute
example : Spec.opt_ (X := Nat) [2, 2, 0] = none := by compute
example : Spec.ordered [Decl.GLOBAL (GlobalType.mk none ValType.BOT) [], Decl.DATA [UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 27, UInt8.ofNat 128, UInt8.ofNat 128, UInt8.ofNat 255, UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 128] DataMode.PASSIVE, Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 11129552479148473105) (some (BitVec.ofNat 64 10910252756871237814))) (some Share.SHARED))] = true := by compute
example : Spec.ordered [Decl.GLOBAL (GlobalType.mk none ValType.F32) [], Decl.DATA [] (DataMode.ACTIVE (BitVec.ofNat 32 2) [])] = true := by compute
example : Spec.ordered [Decl.FUNC (BitVec.ofNat 32 1) [Local.LOCAL ValType.F64, Local.LOCAL ValType.BOT] [Instr.ARRAY_GET none (BitVec.ofNat 32 1), Instr.ARRAY_NEW_DEFAULT (BitVec.ofNat 32 2), Instr.ARRAY_NEW_ELEM (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0)], Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) none)] = true := by compute
example : Spec.ordered [Decl.MEMORY (MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) none) none)] = true := by compute
example : Spec.ordered [Decl.TYPE (RecType.REC [SubType.SUB (some Final.FINAL) [TypeUse.IDX (BitVec.ofNat 32 2423468959)] (CompType.FUNC [] [ValType.BOT, ValType.I64])]), Decl.TYPE (RecType.REC []), Decl.IMPORT [] [] (ExternType.GLOBAL (GlobalType.mk none ValType.BOT))] = true := by compute
example : Spec.ordered [] = true := by compute
example : Spec.ordered [Decl.ELEM (RefType.REF (some Null.NULL) HeapType.NOEXN) [[Instr.LOOP (BlockType.IDX (BitVec.ofNat 32 0)) []]] ElemMode.DECLARE, Decl.TYPE (RecType.REC []), Decl.START (BitVec.ofNat 32 2989082999), Decl.IMPORT [] [] (ExternType.GLOBAL (GlobalType.mk none ValType.I32))] = true := by compute
example : Spec.ordered [Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) none), Decl.IMPORT [] [] (ExternType.FUNC (TypeUse.REC 4))] = false := by compute
example : Spec.ordered [Decl.EXPORT [Char.ofNat 0x00] (ExternIdx.FUNC (BitVec.ofNat 32 4294967295)), Decl.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) (RefType.REF none HeapType.ANY)) [], Decl.IMPORT [] [] (ExternType.MEM (MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) none))] = false := by compute
example : Spec.ordered [Decl.DATA [UInt8.ofNat 0] DataMode.PASSIVE, Decl.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) (RefType.REF none HeapType.NOEXN)) [], Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 3383289079667853440) none) none), Decl.IMPORT [] [] (ExternType.TAG (TypeUse.REC 7))] = false := by compute
example : Spec.ordered [Decl.DATA [UInt8.ofNat 128, UInt8.ofNat 39, UInt8.ofNat 127] (DataMode.ACTIVE (BitVec.ofNat 32 1) [Instr.VEXTTERNOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S (by decide +kernel)), Instr.STORE NumType.F64 none (BitVec.ofNat 32 2) { ALIGN := BitVec.ofNat 32 1, OFFSET := BitVec.ofNat 64 1 : MemArg }]), Decl.IMPORT [] [] (ExternType.MEM (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none) none)), Decl.ELEM (RefType.REF none HeapType.EQ) [] ElemMode.DECLARE, Decl.FUNC (BitVec.ofNat 32 2) [] []] = true := by compute
example : Spec.ordered [Decl.EXPORT [Char.ofNat 0x7F] (ExternIdx.TABLE (BitVec.ofNat 32 4294967295)), Decl.TYPE (RecType.REC []), Decl.IMPORT [] [] (ExternType.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) (RefType.REF none HeapType.STRUCT)))] = true := by compute
example : Spec.packfield_ StorageType.I16 (Val.REF_EXTERN (Ref.REF_EXTERN (Ref.REF_ARRAY_ADDR 33))) = none := by compute
example : Spec.packfield_ StorageType.I32 (Val.REF_FUNC_ADDR 2) = some (FieldVal.REF_FUNC_ADDR 2) := by compute
example : Spec.packfield_ StorageType.F64 (Val.REF_ARRAY_ADDR 18446744073709551616) = some (FieldVal.REF_ARRAY_ADDR 18446744073709551616) := by compute
example : Spec.packfield_ StorageType.I16 (Val.CONST NumType.I64 (BitVec.ofNat 64 4294967295)) = none := by compute
example : Spec.packfield_ StorageType.I8 (Val.REF_EXN_ADDR 7) = none := by compute
example : Spec.packfield_ StorageType.I8 (Val.CONST NumType.I32 (BitVec.ofNat 32 4294967295)) = some (FieldVal.PACK PackType.I8 (BitVec.ofNat 8 255)) := by compute
example : Spec.packfield_ StorageType.BOT (Val.CONST NumType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel)))) = some (FieldVal.CONST NumType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel)))) := by compute
example : Spec.packfield_ StorageType.F32 (Val.VCONST VecType.V128 (BitVec.ofNat 128 1)) = some (FieldVal.VCONST VecType.V128 (BitVec.ofNat 128 1)) := by compute
example : Spec.packfield_ StorageType.I64 (Val.REF_ARRAY_ADDR 0) = some (FieldVal.REF_ARRAY_ADDR 0) := by compute
example : Spec.packfield_ StorageType.F32 (Val.REF_I31_NUM (BitVec.ofNat 31 1073741824)) = some (FieldVal.REF_I31_NUM (BitVec.ofNat 31 1073741824)) := by compute
example : Spec.packfield_ StorageType.V128 Val.REF_NULL_ADDR = some FieldVal.REF_NULL_ADDR := by compute
example : Spec.packfield_ StorageType.I16 (Val.REF_HOST_ADDR 65535) = none := by compute
example : Spec.packfield_ (StorageType.REF none HeapType.STRUCT) (Val.REF_ARRAY_ADDR 0) = some (FieldVal.REF_ARRAY_ADDR 0) := by compute
example : Spec.packfield_ StorageType.I32 (Val.REF_I31_NUM (BitVec.ofNat 31 1)) = some (FieldVal.REF_I31_NUM (BitVec.ofNat 31 1)) := by compute
example : Spec.packfield_ StorageType.I32 (Val.REF_STRUCT_ADDR 2147483647) = some (FieldVal.REF_STRUCT_ADDR 2147483647) := by compute
example : Spec.perform [] = [] := by compute
example : Spec.perform [Act.AWR Ord.INIT (Location.LOC (Region.LEN 255) 1) (StoreVal.CONTENT [UInt8.ofNat 127, UInt8.ofNat 127]) (some Notears.NOTEARS), Act.ARD Ord.INIT (Location.LOC (Region.LEN 8) 31) (StoreVal.CONTENT []) none, Act.AWOKEN (Location.LOC (Region.LEN 1) 0), Act.ANOTIFY (Location.LOC (Region.LEN 1) 1) 7 3] = [Instr.PERFORM [Act.AWR Ord.INIT (Location.LOC (Region.LEN 255) 1) (StoreVal.CONTENT [UInt8.ofNat 127, UInt8.ofNat 127]) (some Notears.NOTEARS), Act.ARD Ord.INIT (Location.LOC (Region.LEN 8) 31) (StoreVal.CONTENT []) none, Act.AWOKEN (Location.LOC (Region.LEN 1) 0), Act.ANOTIFY (Location.LOC (Region.LEN 1) 1) 7 3]] := by compute
example : Spec.perform [Act.AWR Ord.SEQCST (Location.LOC (Region.DATA 2) 255) (StoreVal.LENGTH 2) none] = [Instr.PERFORM [Act.AWR Ord.SEQCST (Location.LOC (Region.DATA 2) 255) (StoreVal.LENGTH 2) none]] := by compute
example : Spec.perform [Act.ATIMEOUT (Location.LOC (Region.LEN 0) 2), Act.ARD Ord.SEQCST (Location.LOC (Region.LEN 1) 100) (StoreVal.CONTENT [UInt8.ofNat 0]) none] = [Instr.PERFORM [Act.ATIMEOUT (Location.LOC (Region.LEN 0) 2), Act.ARD Ord.SEQCST (Location.LOC (Region.LEN 1) 100) (StoreVal.CONTENT [UInt8.ofNat 0]) none]] := by compute
example : Spec.perform [Act.AWR Ord.INIT (Location.LOC (Region.LEN 1) 2) (StoreVal.CONTENT []) none, Act.ANOTIFY (Location.LOC (Region.LEN 1) 1) 31 31, Act.ANOTIFY (Location.LOC (Region.DATA 1) 1) 2 1] = [Instr.PERFORM [Act.AWR Ord.INIT (Location.LOC (Region.LEN 1) 2) (StoreVal.CONTENT []) none, Act.ANOTIFY (Location.LOC (Region.LEN 1) 1) 31 31, Act.ANOTIFY (Location.LOC (Region.DATA 1) 1) 2 1]] := by compute
example : Spec.pow2 (0 : Int) = some ((1 : Rat) / (1 : Rat)) := by compute
example : Spec.pow2 (-1) = some ((1 : Rat) / (2 : Rat)) := by compute
example : Spec.pow2 (-8) = some ((1 : Rat) / (256 : Rat)) := by compute
example : Spec.pow2 (1 : Int) = some ((2 : Rat) / (1 : Rat)) := by compute
example : Spec.prod [0, 8, 1, 2, 0, 0, 0, 3, 2, 0, 1, 0, 3, 1, 7, 1] = 0 := by compute
example : Spec.prod [] = 1 := by compute
example : Spec.prod [1, 33] = 33 := by compute
example : Spec.prod [0] = 0 := by compute
example : Spec.prod [2, 0] = 0 := by compute
example : Spec.prod [1, 255, 3] = 765 := by compute
example : Spec.promote__ Choices.example_4 64 32 (fN.POS (FNMag.NORM 2097152 (31 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_3 32 16 (fN.POS (FNMag.NORM 8388352 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_1 64 32 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 16 16 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.promote__ Choices.example_4 32 64 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 64 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 16 64 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.promote__ Choices.example_2 64 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 32 (fN.NEG (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 64 32 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 64 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 32 16 (fN.NEG (FNMag.NORM 128 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_5 64 32 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 32 32 (fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 64 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 64 64 (fN.POS (FNMag.NAN 2251799813685247 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 64 32 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_3 32 16 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_1 32 16 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_1 64 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 32 32 (fN.NEG (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 32 (fN.POS (FNMag.NORM 1 (31 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 64 16 (fN.POS (FNMag.NORM 4503530907893760 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_1 32 16 (fN.NEG (FNMag.NAN 4 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_5 64 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 32 32 (fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 32 64 (fN.POS (FNMag.NORM 3347295 (-2) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1797065319383040 (-2) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 32 16 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_2 64 16 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_1 64 32 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 64 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 64 (fN.NEG (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 536870912 (63 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 64 16 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_2 64 64 (fN.POS (FNMag.NORM 0 (64 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (64 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_3 64 16 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_4 64 16 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_3 32 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_3 32 64 (fN.NEG (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599090499584 (62 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 64 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 32 16 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_3 64 16 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_2 64 32 (fN.POS (FNMag.NORM 961385855757099 (32 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1790721 (32 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 64 32 (fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 64 32 (fN.NEG (FNMag.NORM 4503599623176192 (30 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 64 16 (fN.NEG (FNMag.NORM 4503462188417024 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_2 32 64 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.promote__ Choices.example_2 64 32 (fN.NEG (FNMag.NORM 2097152 (31 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 64 64 (fN.POS (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 32 64 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 64 16 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_4 64 16 (fN.NEG (FNMag.NORM 4503462188417024 (14 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_3 64 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 32 (fN.POS (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 64 32 (fN.NEG (FNMag.NORM 1048576 (31 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_3 64 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 64 32 (fN.POS (FNMag.NORM 1048576 (31 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 32 (fN.NEG (FNMag.NORM 4268168 (-93) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4268168 (-93) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 32 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 64 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 32 16 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_4 64 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 64 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 32 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 32 16 (fN.NEG (FNMag.NORM 8388352 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_5 64 16 (fN.POS (FNMag.NORM 4503324749463552 (14 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_3 64 16 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_1 64 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 32 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-149) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_3 32 16 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.promote__ Choices.example_2 32 64 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599090499584 (127 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 64 (fN.POS (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599090499584 (63 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 16 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_1 32 64 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 64 64 (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.promote__ Choices.example_3 64 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 64 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 32 16 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_1 64 16 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_2 64 32 (fN.POS (FNMag.NORM 4503599625273344 (31 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (32 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 64 16 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_4 64 64 (fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 64 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 16 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_5 32 16 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_3 64 32 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 64 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 64 16 (fN.NEG (FNMag.NORM 1522948661298161 (-1) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_5 32 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 64 32 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_3 64 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 64 16 (fN.NEG (FNMag.NORM 0 (16 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_4 64 16 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_2 32 32 (fN.POS (FNMag.NORM 1 (31 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1 (31 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 64 16 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_5 64 64 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.promote__ Choices.example_3 32 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 64 16 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_4 32 16 (fN.POS (FNMag.NORM 0 (16 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_3 32 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 64 32 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 64 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_4 64 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 64 (fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_2 32 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_5 64 16 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_1 64 16 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_2 32 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_3 32 16 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_2 32 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 64 64 (fN.NEG (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 16 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.promote__ Choices.example_5 32 64 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.promote__ Choices.example_1 32 32 (fN.POS (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))] := by compute
example : Spec.psize PackType.I16 = 16 := by compute
example : Spec.psize PackType.I8 = 8 := by compute
example : Spec.psizenn PackType.I16 = 16 := by compute
example : Spec.psizenn PackType.I8 = 8 := by compute
example : Spec.rational 64 FNMag.INF = false := by compute
example : Spec.rational 16 FNMag.INF = false := by compute
example : Spec.rational 32 (FNMag.NORM 0 (-1) (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NAN 3 (by decide +kernel)) = false := by compute
example : Spec.rational 32 (FNMag.NORM 0 (0 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NAN 4503599627370495 (by decide +kernel)) = false := by compute
example : Spec.rational 64 (FNMag.NORM 0 (-1022) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NORM 4194304 (-1) (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.SUBNORM 4503599627370495 (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.SUBNORM 0 (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NAN 1 (by decide +kernel)) = false := by compute
example : Spec.rational 64 (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NAN 8388607 (by decide +kernel)) = false := by compute
example : Spec.rational 64 (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NORM 94021 (0 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.SUBNORM 8388607 (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NAN 2251799813685249 (by decide +kernel)) = false := by compute
example : Spec.rational 64 (FNMag.NORM 2251799813685248 (-1) (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NORM 0 (52 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NAN 4194305 (by decide +kernel)) = false := by compute
example : Spec.rational 64 (FNMag.SUBNORM 1 (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NORM 0 (1 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 64 (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 FNMag.INF = false := by compute
example : Spec.rational 64 (FNMag.NORM 0 (0 : Int) (by decide +kernel)) = true := by compute
example : Spec.rational 32 (FNMag.NAN 4194304 (by decide +kernel)) = false := by compute

end Wasm
