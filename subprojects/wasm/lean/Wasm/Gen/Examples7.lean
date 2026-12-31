import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.clos_tagtype { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := [] : Context } (TypeUse.DEF (RecType.REC []) 16) = some (TypeUse.DEF (RecType.REC []) 16) := by compute
example : Spec.clos_tagtype { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := [] : Context } (TypeUse.REC 4) = some (TypeUse.REC 4) := by compute
example : Spec.clos_tagtype { TYPES := [], TAGS := [], GLOBALS := [GlobalType.mk none ValType.F64, GlobalType.mk none ValType.BOT], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [RefType.REF none HeapType.FUNC, RefType.REF none (HeapType.IDX (BitVec.ofNat 32 4294967295))], LOCALS := [], LABELS := [[], [], []], RETURN := none, REFS := [], RECS := [] : Context } (TypeUse.DEF (RecType.REC []) 2) = some (TypeUse.DEF (RecType.REC []) 2) := by compute
example : Spec.clos_tagtype { TYPES := [], TAGS := [TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.F64)), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I8)), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.F64))]) 6], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [DataType.OK, DataType.OK], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := [] : Context } (TypeUse.IDX (BitVec.ofNat 32 4294967295)) = some (TypeUse.IDX (BitVec.ofNat 32 4294967295)) := by compute
example : Spec.clos_tagtype { TYPES := [], TAGS := [TypeUse.IDX (BitVec.ofNat 32 4294967295), TypeUse.REC 1], GLOBALS := [], MEMS := [], TABLES := [TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF (some Null.NULL) HeapType.EQ), TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9288701426445810932) (some (BitVec.ofNat 64 0))) (RefType.REF (some Null.NULL) HeapType.NONE)], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [LocalType.mk Init.SET ValType.BOT, LocalType.mk Init.UNSET ValType.BOT, LocalType.mk Init.SET (ValType.REF (some Null.NULL) HeapType.EQ)], LABELS := [], RETURN := some [ValType.I32], REFS := [], RECS := [] : Context } (TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT []), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I16))]) 1) = some (TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT []), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I16))]) 1) := by compute
example : Spec.clos_tagtype { TYPES := [DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) StorageType.I16)), SubType.SUB none [TypeUse.DEF (RecType.REC []) 3] (CompType.STRUCT [FieldType.mk none StorageType.I32])]) 8], TAGS := [], GLOBALS := [GlobalType.mk none ValType.F32, GlobalType.mk (some Mut.MUT) ValType.I32], MEMS := [], TABLES := [], FUNCS := [], DATAS := [DataType.OK, DataType.OK], ELEMS := [], LOCALS := [], LABELS := [], RETURN := some [ValType.I64, ValType.I64, ValType.I64], REFS := [], RECS := [SubType.SUB (some Final.FINAL) [TypeUse.REC 4, TypeUse.DEF (RecType.REC []) 16] (CompType.ARRAY (FieldType.mk none (StorageType.REF none HeapType.EQ))), SubType.SUB none [TypeUse.IDX (BitVec.ofNat 32 4294967295), TypeUse.REC 1] (CompType.ARRAY (FieldType.mk none StorageType.I16))] : Context } (TypeUse.IDX (BitVec.ofNat 32 0)) = some (TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) StorageType.I16)), SubType.SUB none [TypeUse.DEF (RecType.REC []) 3] (CompType.STRUCT [FieldType.mk none StorageType.I32])]) 8) := by compute
example : Spec.clos_tagtype { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [LocalType.mk Init.UNSET ValType.V128, LocalType.mk Init.UNSET ValType.V128, LocalType.mk Init.UNSET ValType.I32], LABELS := [], RETURN := none, REFS := [], RECS := [] : Context } (TypeUse.REC 3) = some (TypeUse.REC 3) := by compute
example : Spec.clos_tagtype { TYPES := [], TAGS := [TypeUse.DEF (RecType.REC []) 1], GLOBALS := [GlobalType.mk none ValType.I32], MEMS := [MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none)], TABLES := [TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none (HeapType.IDX (BitVec.ofNat 32 2)))], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [LocalType.mk Init.SET ValType.V128], LABELS := [[]], RETURN := none, REFS := [BitVec.ofNat 32 2], RECS := [] : Context } (TypeUse.REC 6) = some (TypeUse.REC 6) := by compute
example : Spec.clos_tagtype { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [DefType.DEF (RecType.REC []) 4], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [BitVec.ofNat 32 0], RECS := [] : Context } (TypeUse.REC 0) = some (TypeUse.REC 0) := by compute
example : Spec.clos_valtype { TYPES := [DefType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]) 0, DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))]) 0], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))]) 0, DefType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]) 0], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := [] : Context } (ValType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 1))) = some (ValType.REF (some Null.NULL) (HeapType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]) 0))))]) 0)) := by compute
example : Spec.clos_valtype { TYPES := [], TAGS := [TypeUse.IDX (BitVec.ofNat 32 1)], GLOBALS := [GlobalType.mk none ValType.F64, GlobalType.mk none ValType.F64], MEMS := [MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none), MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) (some (BitVec.ofNat 64 1)))], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [[ValType.I32, ValType.I32], [ValType.I64, ValType.F64], [ValType.F32, ValType.REF (some Null.NULL) (HeapType.REC 8)]], RETURN := none, REFS := [], RECS := [SubType.SUB none [TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [])]) 1, TypeUse.REC 4] (CompType.STRUCT [FieldType.mk none StorageType.F32, FieldType.mk none StorageType.F64, FieldType.mk none StorageType.V128]), SubType.SUB (some Final.FINAL) [] (CompType.ARRAY (FieldType.mk none StorageType.I64)), SubType.SUB none [TypeUse.REC 2, TypeUse.IDX (BitVec.ofNat 32 0)] (CompType.ARRAY (FieldType.mk (some Mut.MUT) StorageType.I16))] : Context } (ValType.REF (some Null.NULL) HeapType.ANY) = some (ValType.REF (some Null.NULL) HeapType.ANY) := by compute
example : Spec.clos_valtype { TYPES := [DefType.DEF (RecType.REC []) 4, DefType.DEF (RecType.REC []) 2], TAGS := [TypeUse.DEF (RecType.REC []) 16, TypeUse.IDX (BitVec.ofNat 32 1), TypeUse.REC 2], GLOBALS := [GlobalType.mk none (ValType.REF none HeapType.FUNC)], MEMS := [], TABLES := [], FUNCS := [DefType.DEF (RecType.REC []) 1, DefType.DEF (RecType.REC []) 0, DefType.DEF (RecType.REC []) 5], DATAS := [], ELEMS := [RefType.REF none HeapType.NOFUNC, RefType.REF none HeapType.BOT, RefType.REF none HeapType.FUNC], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := [] : Context } ValType.F64 = some ValType.F64 := by compute
example : Spec.clos_valtype { TYPES := [DefType.DEF (RecType.REC []) 0], TAGS := [], GLOBALS := [GlobalType.mk none ValType.F32, GlobalType.mk none (ValType.REF none HeapType.NONE), GlobalType.mk none ValType.F32], MEMS := [], TABLES := [TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1748502627787922302) none) (RefType.REF none HeapType.NOEXTERN)], FUNCS := [], DATAS := [], ELEMS := [RefType.REF none HeapType.EXN, RefType.REF none HeapType.EQ, RefType.REF none HeapType.NONE], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := [] : Context } ValType.I64 = some ValType.I64 := by compute
example : Spec.clos_valtype { TYPES := [DefType.DEF (RecType.REC []) 2, DefType.DEF (RecType.REC []) 0, DefType.DEF (RecType.REC []) 0], TAGS := [TypeUse.REC 16, TypeUse.IDX (BitVec.ofNat 32 2)], GLOBALS := [], MEMS := [], TABLES := [TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.NOEXN), TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF none HeapType.ARRAY)], FUNCS := [DefType.DEF (RecType.REC []) 2, DefType.DEF (RecType.REC []) 4, DefType.DEF (RecType.REC []) 2], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := [SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.F32)), SubType.SUB none [] (CompType.FUNC [] [])] : Context } ValType.V128 = some ValType.V128 := by compute
example : Spec.clos_valtype { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none), MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none), MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) none)], TABLES := [TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 15678432757395745398) none) (RefType.REF none (HeapType.REC 1)), TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) (RefType.REF none (HeapType.DEF (RecType.REC []) 5)), TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) (RefType.REF none HeapType.FUNC)], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [LocalType.mk Init.SET ValType.V128, LocalType.mk Init.UNSET ValType.F32, LocalType.mk Init.SET ValType.V128], LABELS := [[], []], RETURN := none, REFS := [BitVec.ofNat 32 1], RECS := [] : Context } ValType.F32 = some ValType.F32 := by compute
example : Spec.clos_valtype { TYPES := [], TAGS := [], GLOBALS := [GlobalType.mk none (ValType.REF none HeapType.EXTERN), GlobalType.mk none ValType.I64], MEMS := [], TABLES := [TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) (RefType.REF (some Null.NULL) HeapType.ARRAY)], FUNCS := [], DATAS := [], ELEMS := [RefType.REF none HeapType.NOEXN], LOCALS := [LocalType.mk Init.UNSET ValType.F64, LocalType.mk Init.SET (ValType.REF none HeapType.BOT), LocalType.mk Init.SET ValType.I64], LABELS := [], RETURN := none, REFS := [], RECS := [] : Context } ValType.BOT = some ValType.BOT := by compute
example : Spec.clos_valtype { TYPES := [DefType.DEF (RecType.REC []) 1], TAGS := [], GLOBALS := [GlobalType.mk none ValType.F64, GlobalType.mk none ValType.BOT, GlobalType.mk none (ValType.REF none HeapType.FUNC)], MEMS := [], TABLES := [TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.NONE), TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 9808782287013120199) none) (RefType.REF none HeapType.BOT)], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := some [], REFS := [], RECS := [] : Context } ValType.F32 = some ValType.F32 := by compute
example : Spec.clos_valtype { TYPES := [], TAGS := [], GLOBALS := [GlobalType.mk none ValType.I64], MEMS := [], TABLES := [TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) (RefType.REF none HeapType.NOEXN)], FUNCS := [], DATAS := [], ELEMS := [RefType.REF none HeapType.NOEXTERN], LOCALS := [], LABELS := [[]], RETURN := none, REFS := [], RECS := [] : Context } ValType.I32 = some ValType.I32 := by compute
example : Spec.concat_ (X := Nat) [] = [] := by compute
example : Spec.concat_ (X := Nat) [[]] = [] := by compute
example : Spec.concat_ (X := Nat) [[], [], []] = [] := by compute
example : Spec.concat_ (X := Nat) [[], []] = [] := by compute
example : Spec.concat_ (X := Nat) [[], [2, 1], [0, 2]] = [2, 1, 0, 2] := by compute
example : Spec.concat_idctxt [{ TYPES := [], TAGS := [none, some [Char.ofNat 0x10FFFF, Char.ofNat 0x10000]], GLOBALS := [], MEMS := [none, none, none], TABLES := [none], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [[some [Char.ofNat 0x10000]], [none, none]], TYPEDEFS := [] : IdCtxt }] = { TYPES := [], TAGS := [none, some [Char.ofNat 0x10FFFF, Char.ofNat 0x10000]], GLOBALS := [], MEMS := [none, none, none], TABLES := [none], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [[some [Char.ofNat 0x10000]], [none, none]], TYPEDEFS := [] : IdCtxt } := by compute
example : Spec.concat_idctxt [] = { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt } := by compute
example : Spec.concat_idctxt [{ TYPES := [], TAGS := [none, none], GLOBALS := [], MEMS := [none, none], TABLES := [none], FUNCS := [none, none], DATAS := [none], ELEMS := [none, none], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt }, { TYPES := [], TAGS := [none], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [none, none], FIELDS := [], TYPEDEFS := [none, none] : IdCtxt }] = { TYPES := [], TAGS := [none, none, none], GLOBALS := [], MEMS := [none, none], TABLES := [none], FUNCS := [none, none], DATAS := [none], ELEMS := [none, none], LOCALS := [], LABELS := [none, none], FIELDS := [], TYPEDEFS := [none, none] : IdCtxt } := by compute
example : Spec.concatn_ (X := Nat) [[]] 33 = none := by compute
example : Spec.concatn_ (X := Nat) [] 1 = some [] := by compute
example : Spec.concatn_ (X := Nat) [] 2 = some [] := by compute
example : Spec.concatn_ (X := Nat) [[], []] 0 = some [] := by compute
example : Spec.concatn_ (X := Nat) [[31]] 33 = none := by compute
example : Spec.concatn_ (X := Nat) [] 0 = some [] := by compute
example : Spec.concatn_ (X := Nat) [[], []] 8 = none := by compute
example : Spec.concatn_ (X := Nat) [[100], [3]] 1 = some [100, 3] := by compute
example : Spec.concatopt_ (X := Nat) [] = [] := by compute
example : Spec.concatopt_ (X := Nat) [some 33, some 2] = [33, 2] := by compute
example : Spec.concatopt_ (X := Nat) [none, none, none] = [] := by compute
example : Spec.concatopt_ (X := Nat) [some 1] = [1] := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.V128 (BitVec.ofNat 128 0) = Instr.VCONST VecType.V128 (BitVec.ofNat 128 0) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.I32 (BitVec.ofNat 32 0) = Instr.CONST NumType.I32 (BitVec.ofNat 32 0) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.const ConstType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = Instr.VCONST VecType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.const ConstType.I64 (BitVec.ofNat 64 9223372036854775807) = Instr.CONST NumType.I64 (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.const ConstType.I64 (BitVec.ofNat 64 9223372036854775808) = Instr.CONST NumType.I64 (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.I32 (BitVec.ofNat 32 2147483648) = Instr.CONST NumType.I32 (BitVec.ofNat 32 2147483648) := by compute
example : Spec.const ConstType.I32 (BitVec.ofNat 32 4294967295) = Instr.CONST NumType.I32 (BitVec.ofNat 32 4294967295) := by compute
example : Spec.const ConstType.I64 (BitVec.ofNat 64 1) = Instr.CONST NumType.I64 (BitVec.ofNat 64 1) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) := by compute
example : Spec.const ConstType.V128 (BitVec.ofNat 128 1) = Instr.VCONST VecType.V128 (BitVec.ofNat 128 1) := by compute
example : Spec.const ConstType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = Instr.VCONST VecType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.const ConstType.I32 (BitVec.ofNat 32 2928922667) = Instr.CONST NumType.I32 (BitVec.ofNat 32 2928922667) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 1536490 (-3) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 1536490 (-3) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.V128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = Instr.VCONST VecType.V128 (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.I64 (BitVec.ofNat 64 0) = Instr.CONST NumType.I64 (BitVec.ofNat 64 0) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG FNMag.INF) = Instr.CONST NumType.F32 (fN.NEG FNMag.INF) := by compute
example : Spec.const ConstType.I64 (BitVec.ofNat 64 18446744073709551615) = Instr.CONST NumType.I64 (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.const ConstType.V128 (BitVec.ofNat 128 269301114016868458905599005641960398768) = Instr.VCONST VecType.V128 (BitVec.ofNat 128 269301114016868458905599005641960398768) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.const ConstType.I32 (BitVec.ofNat 32 2147483647) = Instr.CONST NumType.I32 (BitVec.ofNat 32 2147483647) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS FNMag.INF) = Instr.CONST NumType.F32 (fN.POS FNMag.INF) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.I32 (BitVec.ofNat 32 1) = Instr.CONST NumType.I32 (BitVec.ofNat 32 1) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 4196124 (4 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 4196124 (4 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.I64 (BitVec.ofNat 64 7838974881658287818) = Instr.CONST NumType.I64 (BitVec.ofNat 64 7838974881658287818) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS FNMag.INF) = Instr.CONST NumType.F64 (fN.POS FNMag.INF) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 64102719490391 (0 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 64102719490391 (0 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 2248917828591159 (-765) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 2248917828591159 (-765) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = Instr.CONST NumType.F32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = Instr.CONST NumType.F64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute
example : Spec.const ConstType.F64 (fN.NEG FNMag.INF) = Instr.CONST NumType.F64 (fN.NEG FNMag.INF) := by compute
example : Spec.cont (UInt8.ofNat 190) = some 62 := by compute
example : Spec.cont (UInt8.ofNat 193) = none := by compute
example : Spec.cont (UInt8.ofNat 218) = none := by compute
example : Spec.cont (UInt8.ofNat 191) = some 63 := by compute
example : Spec.cont (UInt8.ofNat 192) = none := by compute
example : Spec.cont (UInt8.ofNat 1) = none := by compute
example : Spec.cont (UInt8.ofNat 127) = none := by compute
example : Spec.cont (UInt8.ofNat 0) = none := by compute
example : Spec.cont (UInt8.ofNat 126) = none := by compute
example : Spec.cont (UInt8.ofNat 128) = some 0 := by compute
example : Spec.convert__ 16 32 Sx.S (BitVec.ofNat 16 65535) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 32 64 Sx.U (BitVec.ofNat 32 0) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.convert__ 1 16 Sx.S (BitVec.ofNat 1 1) = none := by compute
example : Spec.convert__ 1 32 Sx.U (BitVec.ofNat 1 0) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.convert__ 8 16 Sx.U (BitVec.ofNat 8 128) = none := by compute
example : Spec.convert__ 128 64 Sx.S (BitVec.ofNat 128 1) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 2 32 Sx.U (BitVec.ofNat 2 0) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.convert__ 0 64 Sx.S (BitVec.ofNat 0 0) = none := by compute
example : Spec.convert__ 64 64 Sx.S (BitVec.ofNat 64 0) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.convert__ 0 16 Sx.U (BitVec.ofNat 0 0) = none := by compute
example : Spec.convert__ 128 32 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (fN.POS FNMag.INF) := by compute
example : Spec.convert__ 8 32 Sx.S (BitVec.ofNat 8 0) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.convert__ 128 16 Sx.U (BitVec.ofNat 128 75921628550801063443427728605883766228) = none := by compute
example : Spec.convert__ 16 32 Sx.U (BitVec.ofNat 16 32768) = some (fN.POS (FNMag.NORM 0 (15 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 32 64 Sx.U (BitVec.ofNat 32 4294967295) = some (fN.POS (FNMag.NORM 4503599625273344 (31 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 32 32 Sx.U (BitVec.ofNat 32 1) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 32 16 Sx.S (BitVec.ofNat 32 2147483648) = none := by compute
example : Spec.convert__ 7 16 Sx.S (BitVec.ofNat 7 127) = none := by compute
example : Spec.convert__ 33 16 Sx.S (BitVec.ofNat 33 0) = none := by compute
example : Spec.convert__ 8 16 Sx.U (BitVec.ofNat 8 32) = none := by compute
example : Spec.convert__ 64 32 Sx.S (BitVec.ofNat 64 9223372036854775808) = some (fN.NEG (FNMag.NORM 0 (63 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 64 64 Sx.S (BitVec.ofNat 64 1) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 16 64 Sx.U (BitVec.ofNat 16 32767) = some (fN.POS (FNMag.NORM 4503324749463552 (14 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 32 64 Sx.S (BitVec.ofNat 32 1307281453) = some (fN.POS (FNMag.NORM 979536200073216 (30 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 32 32 Sx.S (BitVec.ofNat 32 2147483647) = some (fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 7 32 Sx.U (BitVec.ofNat 7 1) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 16 32 Sx.U (BitVec.ofNat 16 0) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.convert__ 7 16 Sx.U (BitVec.ofNat 7 64) = none := by compute
example : Spec.convert__ 2 32 Sx.U (BitVec.ofNat 2 2) = some (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 128 32 Sx.S (BitVec.ofNat 128 0) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.convert__ 16 32 Sx.S (BitVec.ofNat 16 1) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 2 64 Sx.S (BitVec.ofNat 2 1) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 64 64 Sx.S (BitVec.ofNat 64 18446744073709551615) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 16 64 Sx.U (BitVec.ofNat 16 52237) = some (fN.POS (FNMag.NORM 2675798985146368 (15 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 8 64 Sx.S (BitVec.ofNat 8 255) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 33 16 Sx.S (BitVec.ofNat 33 1) = none := by compute
example : Spec.convert__ 128 16 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) = none := by compute
example : Spec.convert__ 8 16 Sx.U (BitVec.ofNat 8 127) = none := by compute
example : Spec.convert__ 33 32 Sx.U (BitVec.ofNat 33 8268098608) = some (fN.POS (FNMag.NORM 7760022 (32 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 128 32 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (fN.POS (FNMag.NORM 0 (127 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 64 16 Sx.S (BitVec.ofNat 64 6380270494608573844) = none := by compute
example : Spec.convert__ 33 16 Sx.U (BitVec.ofNat 33 4294967296) = none := by compute
example : Spec.convert__ 64 32 Sx.U (BitVec.ofNat 64 9223372036854775807) = some (fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 33 32 Sx.U (BitVec.ofNat 33 4294967295) = some (fN.POS (FNMag.NORM 0 (32 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 8 64 Sx.U (BitVec.ofNat 8 1) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 33 64 Sx.U (BitVec.ofNat 33 8589934591) = some (fN.POS (FNMag.NORM 4503599626321920 (32 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 2 64 Sx.S (BitVec.ofNat 2 3) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 7 16 Sx.U (BitVec.ofNat 7 63) = none := by compute
example : Spec.convert__ 7 64 Sx.U (BitVec.ofNat 7 29) = some (fN.POS (FNMag.NORM 3659174697238528 (4 : Int) (by decide +kernel))) := by compute
example : Spec.convert__ 7 64 Sx.U (BitVec.ofNat 7 0) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.I32 ConstType.I32 (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.cpacknum_ StorageType.I8 ConstType.I32 (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 8 0) := by compute
example : Spec.cpacknum_ StorageType.I64 ConstType.I64 (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.I32 ConstType.I32 (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.cpacknum_ StorageType.I16 ConstType.I32 (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.cpacknum_ StorageType.I8 ConstType.I32 (BitVec.ofNat 32 1) = some (BitVec.ofNat 8 1) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.V128 ConstType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.cpacknum_ StorageType.I32 ConstType.I32 (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.cpacknum_ StorageType.I8 ConstType.I32 (BitVec.ofNat 32 844272177) = some (BitVec.ofNat 8 49) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.I64 ConstType.I64 (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.cpacknum_ StorageType.I64 ConstType.I64 (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.I64 ConstType.I64 (BitVec.ofNat 64 9555011098556348628) = some (BitVec.ofNat 64 9555011098556348628) := by compute
example : Spec.cpacknum_ StorageType.I64 ConstType.I64 (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.V128 ConstType.V128 (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.V128 ConstType.V128 (BitVec.ofNat 128 131847808553055669963701520126992218038) = some (BitVec.ofNat 128 131847808553055669963701520126992218038) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.V128 ConstType.V128 (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 1) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS FNMag.INF) = some (fN.POS FNMag.INF) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.V128 ConstType.V128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.V128 ConstType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS FNMag.INF) = some (fN.POS FNMag.INF) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.I64 ConstType.I64 (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 5922609 (3 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 5922609 (3 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 4332164589616643 (8 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4332164589616643 (8 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute

end Wasm
