import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.table (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 16002904006663300896) none), BYTES := [] : MemInst }], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) (RefType.REF none HeapType.NONE), REFS := [] : TableInst }, { TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.FUNC), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.table (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none), BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 1, DefType.DEF (RecType.REC []) 0, DefType.DEF (RecType.REC []) 16], TAGS := [2, 1, 2], GLOBALS := [0, 0, 1], MEMS := [0, 2, 7], TABLES := [], FUNCS := [100], DATAS := [], ELEMS := [1], EXPORTS := [{ NAME := [], ADDR := ExternAddr.MEM 1 : ExportInst }, { NAME := [], ADDR := ExternAddr.TAG 0 : ExportInst }] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.table (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 11321784391493270766) none) (RefType.REF none (HeapType.REC 3)), REFS := [] : TableInst }], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 0, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [7, 0], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2036596922) = none := by compute
example : Spec.table (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 1, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }, { TYPE := DefType.DEF (RecType.REC []) 3, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [])]) 0, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = none := by compute
example : Spec.tablesd [Decl.DATA [UInt8.ofNat 1, UInt8.ofNat 128, UInt8.ofNat 127] (DataMode.ACTIVE (BitVec.ofNat 32 2) [Instr.THROW_REF, Instr.VBITMASK (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)), Instr.TABLE_SIZE (BitVec.ofNat 32 2)])] = [] := by compute
example : Spec.tablesd [Decl.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 11335332415230313833) (some (BitVec.ofNat 64 1))) (RefType.REF (some Null.NULL) (HeapType.DEF (RecType.REC [SubType.SUB none [] (CompType.FUNC [] []), SubType.SUB none [] (CompType.STRUCT []), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.V128))]) 0))) [Instr.STRUCT_NEW (BitVec.ofNat 32 2), Instr.VLOAD VecType.V128 none (BitVec.ofNat 32 4203319833) { ALIGN := BitVec.ofNat 32 4294967295, OFFSET := BitVec.ofNat 64 1 : MemArg }, Instr.MEMORY_SIZE (BitVec.ofNat 32 4294967295)], Decl.EXPORT [] (ExternIdx.FUNC (BitVec.ofNat 32 585649726))] = [Table.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 11335332415230313833) (some (BitVec.ofNat 64 1))) (RefType.REF (some Null.NULL) (HeapType.DEF (RecType.REC [SubType.SUB none [] (CompType.FUNC [] []), SubType.SUB none [] (CompType.STRUCT []), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.V128))]) 0))) [Instr.STRUCT_NEW (BitVec.ofNat 32 2), Instr.VLOAD VecType.V128 none (BitVec.ofNat 32 4203319833) { ALIGN := BitVec.ofNat 32 4294967295, OFFSET := BitVec.ofNat 64 1 : MemArg }, Instr.MEMORY_SIZE (BitVec.ofNat 32 4294967295)]] := by compute
example : Spec.tablesd [] = [] := by compute
example : Spec.tablesd [Decl.START (BitVec.ofNat 32 0), Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none)), Decl.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF none HeapType.ARRAY)) []] = [Table.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF none HeapType.ARRAY)) []] := by compute
example : Spec.tablesd [Decl.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) (some (BitVec.ofNat 64 9223372036854775808))) (RefType.REF (some Null.NULL) HeapType.NOEXTERN)) [Instr.ARRAY_COPY (BitVec.ofNat 32 0) (BitVec.ofNat 32 1), Instr.TABLE_SET (BitVec.ofNat 32 2215083056)], Decl.DATA [] (DataMode.ACTIVE (BitVec.ofNat 32 4294967295) []), Decl.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.EXN)) []] = [Table.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) (some (BitVec.ofNat 64 9223372036854775808))) (RefType.REF (some Null.NULL) HeapType.NOEXTERN)) [Instr.ARRAY_COPY (BitVec.ofNat 32 0) (BitVec.ofNat 32 1), Instr.TABLE_SET (BitVec.ofNat 32 2215083056)], Table.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.EXN)) []] := by compute
example : Spec.tablesd [Decl.TAG (TypeUse.REC 1), Decl.EXPORT [Char.ofNat 0x800, Char.ofNat 0x80, Char.ofNat 0x7FF] (ExternIdx.MEM (BitVec.ofNat 32 2))] = [] := by compute
example : Spec.tablesxa [] = [] := by compute
example : Spec.tablesxa [ExternAddr.TABLE 255, ExternAddr.TAG 0, ExternAddr.FUNC 0] = [255] := by compute
example : Spec.tablesxa [ExternAddr.FUNC 0, ExternAddr.TABLE 8, ExternAddr.GLOBAL 1] = [8] := by compute
example : Spec.tablesxa [ExternAddr.MEM 1, ExternAddr.FUNC 2] = [] := by compute
example : Spec.tablesxa [ExternAddr.FUNC 0] = [] := by compute
example : Spec.tablesxa [ExternAddr.TABLE 1, ExternAddr.TABLE 255, ExternAddr.TABLE 0, ExternAddr.FUNC 33] = [1, 255, 0] := by compute
example : Spec.tablesxt [ExternType.MEM (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) (some (BitVec.ofNat 64 0)))), ExternType.FUNC (TypeUse.DEF (RecType.REC []) 16)] = [] := by compute
example : Spec.tablesxt [ExternType.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) (some (BitVec.ofNat 64 5923124328700819470))) (RefType.REF (some Null.NULL) HeapType.ARRAY)), ExternType.TAG (TypeUse.IDX (BitVec.ofNat 32 1))] = [TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) (some (BitVec.ofNat 64 5923124328700819470))) (RefType.REF (some Null.NULL) HeapType.ARRAY)] := by compute
example : Spec.tablesxt [ExternType.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) (RefType.REF none (HeapType.IDX (BitVec.ofNat 32 0)))), ExternType.TAG (TypeUse.DEF (RecType.REC []) 16)] = [TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) (RefType.REF none (HeapType.IDX (BitVec.ofNat 32 0)))] := by compute
example : Spec.tablesxt [ExternType.TAG (TypeUse.REC 1), ExternType.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) (some (BitVec.ofNat 64 9223372036854775807))) (RefType.REF none HeapType.NOEXTERN)), ExternType.MEM (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none))] = [TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) (some (BitVec.ofNat 64 9223372036854775807))) (RefType.REF none HeapType.NOEXTERN)] := by compute
example : Spec.tablesxt [ExternType.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF (some Null.NULL) HeapType.NOEXN)), ExternType.FUNC (TypeUse.DEF (RecType.REC []) 1), ExternType.MEM (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none)), ExternType.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 4800232934228131411) none) (RefType.REF none (HeapType.IDX (BitVec.ofNat 32 2))))] = [TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF (some Null.NULL) HeapType.NOEXN), TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 4800232934228131411) none) (RefType.REF none (HeapType.IDX (BitVec.ofNat 32 2)))] := by compute
example : Spec.tablesxt [ExternType.GLOBAL (GlobalType.mk none ValType.F64)] = [] := by compute
example : Spec.tablesxt [] = [] := by compute
example : Spec.tablesxx [ExternIdx.TAG (BitVec.ofNat 32 1), ExternIdx.GLOBAL (BitVec.ofNat 32 1), ExternIdx.FUNC (BitVec.ofNat 32 4294967295)] = [] := by compute
example : Spec.tablesxx [ExternIdx.TABLE (BitVec.ofNat 32 0)] = [BitVec.ofNat 32 0] := by compute
example : Spec.tablesxx [ExternIdx.TAG (BitVec.ofNat 32 1)] = [] := by compute
example : Spec.tablesxx [] = [] := by compute
example : Spec.tablesxx [ExternIdx.TABLE (BitVec.ofNat 32 0), ExternIdx.TABLE (BitVec.ofNat 32 8707599)] = [BitVec.ofNat 32 0, BitVec.ofNat 32 8707599] := by compute
example : Spec.tablesxx [ExternIdx.GLOBAL (BitVec.ofNat 32 1), ExternIdx.FUNC (BitVec.ofNat 32 4294967295)] = [] := by compute
example : Spec.tablesxx [ExternIdx.TAG (BitVec.ofNat 32 0), ExternIdx.MEM (BitVec.ofNat 32 0), ExternIdx.TABLE (BitVec.ofNat 32 4057252440), ExternIdx.TAG (BitVec.ofNat 32 0)] = [BitVec.ofNat 32 4057252440] := by compute
example : Spec.tag (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]) 0 : TagInst }, { TYPE := TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))]) 0 : TagInst }, { TYPE := TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [FieldType.mk (some Mut.MUT) StorageType.I8, FieldType.mk none (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 2)))]), SubType.SUB none [] (CompType.STRUCT [FieldType.mk none (StorageType.REF none (HeapType.IDX (BitVec.ofNat 32 1)))])]) 0 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk (some Mut.MUT) ValType.I32, VALUE := Val.CONST NumType.I32 (BitVec.ofNat 32 7) : GlobalInst }, { TYPE := GlobalType.mk (some Mut.MUT) ValType.I32, VALUE := Val.CONST NumType.I32 (BitVec.ofNat 32 8) : GlobalInst }, { TYPE := GlobalType.mk (some Mut.MUT) ValType.I32, VALUE := Val.CONST NumType.I32 (BitVec.ofNat 32 9) : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [2, 0], GLOBALS := [2, 0], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = some { TYPE := TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [FieldType.mk (some Mut.MUT) StorageType.I8, FieldType.mk none (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 2)))]), SubType.SUB none [] (CompType.STRUCT [FieldType.mk none (StorageType.REF none (HeapType.IDX (BitVec.ofNat 32 1)))])]) 0 : TagInst } := by compute
example : Spec.tag (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]) 0 : TagInst }, { TYPE := TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))]) 0 : TagInst }, { TYPE := TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [FieldType.mk (some Mut.MUT) StorageType.I8, FieldType.mk none (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 2)))]), SubType.SUB none [] (CompType.STRUCT [FieldType.mk none (StorageType.REF none (HeapType.IDX (BitVec.ofNat 32 1)))])]) 0 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk (some Mut.MUT) ValType.I32, VALUE := Val.CONST NumType.I32 (BitVec.ofNat 32 7) : GlobalInst }, { TYPE := GlobalType.mk (some Mut.MUT) ValType.I32, VALUE := Val.CONST NumType.I32 (BitVec.ofNat 32 8) : GlobalInst }, { TYPE := GlobalType.mk (some Mut.MUT) ValType.I32, VALUE := Val.CONST NumType.I32 (BitVec.ofNat 32 9) : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [2, 0], GLOBALS := [2, 0], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = some { TYPE := TypeUse.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]) 0 : TagInst } := by compute
example : Spec.tag (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 0 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none (ValType.REF none HeapType.FUNC), VALUE := Val.REF_STRUCT_ADDR 31 : GlobalInst }, { TYPE := GlobalType.mk none ValType.F32, VALUE := Val.CONST NumType.F32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [{ TYPE := RefType.REF none HeapType.NOEXTERN, REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 3, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [{ TAG := 8, FIELDS := [] : ExnInst }, { TAG := 100, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [1, 1], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.tag (State.mk { TAGS := [{ TYPE := TypeUse.REC 8 : TagInst }, { TYPE := TypeUse.IDX (BitVec.ofNat 32 0) : TagInst }], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none), BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none), BYTES := [] : MemInst }], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none HeapType.EXN), REFS := [] : TableInst }], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 7, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.FUNC, REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 3, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, some (Val.REF_STRUCT_ADDR 1)], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [1, 0, 2], FUNCS := [8, 2, 2], DATAS := [], ELEMS := [2, 0], EXPORTS := [{ NAME := [], ADDR := ExternAddr.TAG 0 : ExportInst }, { NAME := [], ADDR := ExternAddr.TAG 1 : ExportInst }] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = none := by compute
example : Spec.tag (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 555921337) = none := by compute
example : Spec.tag (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.V128, VALUE := Val.REF_EXN_ADDR 100 : GlobalInst }, { TYPE := GlobalType.mk none ValType.BOT, VALUE := Val.REF_I31_NUM (BitVec.ofNat 31 0) : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none), BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none), BYTES := [] : MemInst }], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 12800196918658275811) none) (RefType.REF none HeapType.I31), REFS := [] : TableInst }, { TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 6581413071853248308) none) (RefType.REF none HeapType.EQ), REFS := [] : TableInst }], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [{ TYPE := RefType.REF none HeapType.I31, REFS := [] : ElemInst }, { TYPE := RefType.REF none HeapType.BOT, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.tag (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none), BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 16, DefType.DEF (RecType.REC []) 4, DefType.DEF (RecType.REC []) 3], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = none := by compute
example : Spec.tag (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 3, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 3], TAGS := [8, 1], GLOBALS := [100], MEMS := [2, 1], TABLES := [1], FUNCS := [2, 2], DATAS := [2, 2, 1, 33, 1, 2, 31, 2, 1, 31, 0, 0, 0, 1, 0, 1], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = none := by compute
example : Spec.tag (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.V128, VALUE := Val.REF_EXN_ADDR 2 : GlobalInst }, { TYPE := GlobalType.mk none ValType.BOT, VALUE := Val.REF_EXN_ADDR 0 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 4, FIELDS := [FieldVal.REF_ARRAY_ADDR 2, FieldVal.REF_STRUCT_ADDR 2, FieldVal.REF_HOST_ADDR 0] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [1, 255, 0, 0, 2, 7, 1, 1, 1, 100, 1, 2, 3, 1, 0, 2], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [2, 8, 0, 1, 1, 0, 1, 7, 2, 0, 0, 2, 2, 0, 1, 2], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = none := by compute
example : Spec.tag (State.mk { TAGS := [{ TYPE := TypeUse.IDX (BitVec.ofNat 32 1) : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F32, VALUE := Val.REF_ARRAY_ADDR 2 : GlobalInst }, { TYPE := GlobalType.mk none ValType.F64, VALUE := Val.REF_NULL_ADDR : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none), BYTES := [UInt8.ofNat 1, UInt8.ofNat 128] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 0, FIELDS := [] : ArrayInst }], EXNS := [{ TAG := 1, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [TypeUse.DEF (RecType.REC []) 2, TypeUse.REC 0] (CompType.ARRAY (FieldType.mk none StorageType.I32))]) 8, DefType.DEF (RecType.REC [SubType.SUB none [TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [])]) 1] (CompType.FUNC [ValType.V128, ValType.I32] [ValType.BOT])]) 0, DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I16)), SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.V128))]) 3], TAGS := [0, 0, 31], GLOBALS := [], MEMS := [], TABLES := [2, 1, 1], FUNCS := [], DATAS := [1, 0], ELEMS := [2, 0, 1, 1, 3, 0, 100, 0, 1, 33, 2, 2, 1], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = some { TYPE := TypeUse.IDX (BitVec.ofNat 32 1) : TagInst } := by compute
example : Spec.tagsd [Decl.TAG (TypeUse.IDX (BitVec.ofNat 32 0)), Decl.TAG (TypeUse.IDX (BitVec.ofNat 32 1))] = [Tag.TAG (TypeUse.IDX (BitVec.ofNat 32 0)), Tag.TAG (TypeUse.IDX (BitVec.ofNat 32 1))] := by compute
example : Spec.tagsd [Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none))] = [] := by compute
example : Spec.tagsd [] = [] := by compute
example : Spec.tagsd [Decl.ELEM (RefType.REF none HeapType.NOEXN) [] ElemMode.PASSIVE, Decl.MEMORY (MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none))] = [] := by compute
example : Spec.tagsd [Decl.TAG (TypeUse.IDX (BitVec.ofNat 32 1))] = [Tag.TAG (TypeUse.IDX (BitVec.ofNat 32 1))] := by compute
example : Spec.tagsd [Decl.TYPE (RecType.REC []), Decl.FUNC (BitVec.ofNat 32 2) [] [], Decl.FUNC (BitVec.ofNat 32 4294967295) [] []] = [] := by compute
example : Spec.tagsd [Decl.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) (RefType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 2)))) [Instr.ELEM_DROP (BitVec.ofNat 32 4294967295), Instr.VCVTOP (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.U (by decide +kernel))], Decl.TAG (TypeUse.IDX (BitVec.ofNat 32 4294967295)), Decl.GLOBAL (GlobalType.mk none (ValType.REF none HeapType.NOEXN)) [], Decl.ELEM (RefType.REF none HeapType.BOT) [] (ElemMode.ACTIVE (BitVec.ofNat 32 2) [])] = [Tag.TAG (TypeUse.IDX (BitVec.ofNat 32 4294967295))] := by compute
example : Spec.tagsxa [ExternAddr.TABLE 2, ExternAddr.TAG 3, ExternAddr.MEM 1] = [3] := by compute
example : Spec.tagsxa [ExternAddr.TAG 3, ExternAddr.MEM 0, ExternAddr.TABLE 1, ExternAddr.TAG 1] = [3, 1] := by compute
example : Spec.tagsxa [ExternAddr.GLOBAL 8] = [] := by compute
example : Spec.tagsxa [ExternAddr.FUNC 255, ExternAddr.TAG 1] = [1] := by compute
example : Spec.tagsxa [] = [] := by compute
example : Spec.tagsxt [ExternType.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.NONE))] = [] := by compute
example : Spec.tagsxt [ExternType.TAG (TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT []), SubType.SUB none [] (CompType.FUNC [] [])]) 1)] = [TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT []), SubType.SUB none [] (CompType.FUNC [] [])]) 1] := by compute
example : Spec.tagsxt [ExternType.FUNC (TypeUse.DEF (RecType.REC []) 8), ExternType.FUNC (TypeUse.REC 1)] = [] := by compute
example : Spec.tagsxt [ExternType.FUNC (TypeUse.REC 8), ExternType.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) (some (BitVec.ofNat 64 9223372036854775808))) (RefType.REF none HeapType.STRUCT)), ExternType.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.EXN))] = [] := by compute
example : Spec.tagsxt [] = [] := by compute
example : Spec.tagsxt [ExternType.MEM (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none)), ExternType.TAG (TypeUse.REC 3)] = [TypeUse.REC 3] := by compute
example : Spec.tagsxt [ExternType.TAG (TypeUse.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [TypeUse.DEF (RecType.REC []) 2] (CompType.STRUCT [])]) 2), ExternType.TAG (TypeUse.IDX (BitVec.ofNat 32 1))] = [TypeUse.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [TypeUse.DEF (RecType.REC []) 2] (CompType.STRUCT [])]) 2, TypeUse.IDX (BitVec.ofNat 32 1)] := by compute
example : Spec.tagsxx [ExternIdx.TABLE (BitVec.ofNat 32 3034803965)] = [] := by compute
example : Spec.tagsxx [ExternIdx.TAG (BitVec.ofNat 32 0)] = [BitVec.ofNat 32 0] := by compute
example : Spec.tagsxx [] = [] := by compute
example : Spec.tagsxx [ExternIdx.GLOBAL (BitVec.ofNat 32 0), ExternIdx.MEM (BitVec.ofNat 32 3455155424)] = [] := by compute
example : Spec.tagsxx [ExternIdx.TAG (BitVec.ofNat 32 573777286), ExternIdx.TAG (BitVec.ofNat 32 1), ExternIdx.TABLE (BitVec.ofNat 32 1), ExternIdx.TABLE (BitVec.ofNat 32 0)] = [BitVec.ofNat 32 573777286, BitVec.ofNat 32 1] := by compute
example : Spec.tagsxx [ExternIdx.GLOBAL (BitVec.ofNat 32 0), ExternIdx.TAG (BitVec.ofNat 32 2)] = [BitVec.ofNat 32 2] := by compute
example : Spec.testop_ NumType.I64 TestOp.Inn.EQZ (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 32 0) := by compute
example : Spec.testop_ NumType.I64 TestOp.Inn.EQZ (BitVec.ofNat 64 3846630054422299307) = some (BitVec.ofNat 32 0) := by compute
example : Spec.testop_ NumType.I32 TestOp.Inn.EQZ (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.testop_ NumType.I64 TestOp.Inn.EQZ (BitVec.ofNat 64 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.testop_ NumType.I64 TestOp.Inn.EQZ (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 32 0) := by compute
example : Spec.testop_ NumType.I64 TestOp.Inn.EQZ (BitVec.ofNat 64 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.testop_ NumType.I32 TestOp.Inn.EQZ (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 0) := by compute
example : Spec.testop_ NumType.I32 TestOp.Inn.EQZ (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.testop_ NumType.I32 TestOp.Inn.EQZ (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.testop_ NumType.I64 TestOp.Inn.EQZ (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 32 0) := by compute
example : Spec.testop_ NumType.I32 TestOp.Inn.EQZ (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 0) := by compute
example : Spec.testop_ NumType.I32 TestOp.Inn.EQZ (BitVec.ofNat 32 1485571308) = some (BitVec.ofNat 32 0) := by compute
example : Spec.trunc__ 16 0 Sx.U (fN.POS FNMag.INF) = some none := by compute
example : Spec.trunc__ 64 16 Sx.U (fN.POS (FNMag.NAN 16 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 8 Sx.S (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc__ 64 0 Sx.U (fN.NEG (FNMag.NAN 4 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 32 Sx.U (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 16 128 Sx.U (fN.POS FNMag.INF) = some none := by compute
example : Spec.trunc__ 16 64 Sx.S (fN.NEG FNMag.INF) = some none := by compute
example : Spec.trunc__ 64 33 Sx.U (fN.NEG FNMag.INF) = some none := by compute
example : Spec.trunc__ 64 64 Sx.S (fN.POS (FNMag.NORM 4503599627370495 (63 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 1 Sx.U (fN.POS (FNMag.NORM 6216163 (-124) (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc__ 64 128 Sx.S (fN.NEG (FNMag.NORM 0 (127 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 170141183460469231731687303715884105728)) := by compute
example : Spec.trunc__ 64 16 Sx.U (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc__ 32 0 Sx.U (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 16 Sx.U (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc__ 32 1 Sx.S (fN.POS (FNMag.NAN 4 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 16 Sx.S (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 16 32 Sx.S (fN.POS FNMag.INF) = some none := by compute
example : Spec.trunc__ 64 32 Sx.S (fN.POS (FNMag.NORM 4503599626321920 (31 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 32 Sx.U (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 0 Sx.S (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 0 Sx.S (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 8 Sx.S (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 16 Sx.S (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 16 Sx.S (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc__ 64 2 Sx.S (fN.POS FNMag.INF) = some none := by compute
example : Spec.trunc__ 64 128 Sx.S (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc__ 64 16 Sx.U (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 2)) := by compute
example : Spec.trunc__ 32 16 Sx.S (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc__ 32 0 Sx.U (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 1 Sx.U (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc__ 64 64 Sx.S (fN.NEG FNMag.INF) = some none := by compute
example : Spec.trunc__ 32 8 Sx.S (fN.POS (FNMag.NORM 8257536 (6 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 127)) := by compute
example : Spec.trunc__ 32 128 Sx.U (fN.POS FNMag.INF) = some none := by compute
example : Spec.trunc__ 32 1 Sx.S (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc__ 32 32 Sx.S (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 1)) := by compute
example : Spec.trunc__ 64 8 Sx.U (fN.POS (FNMag.NORM 35184372088832 (7 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 129)) := by compute
example : Spec.trunc__ 32 0 Sx.U (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc__ 32 1 Sx.S (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 64 Sx.U (fN.NEG (FNMag.NORM 6643461 (2 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 1 Sx.U (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 0 Sx.U (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 7 Sx.U (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 1 Sx.U (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc__ 64 0 Sx.U (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc__ 32 64 Sx.S (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 0 Sx.U (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 8 Sx.S (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc__ 32 0 Sx.U (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 8 Sx.U (fN.NEG (FNMag.NORM 4433230883192832 (6 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 16 Sx.U (fN.POS (FNMag.NORM 0 (16 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 8 Sx.U (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc__ 64 64 Sx.S (fN.POS (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 64 9223372036854774784)) := by compute
example : Spec.trunc__ 64 0 Sx.U (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc__ 64 128 Sx.U (fN.NEG (FNMag.NORM 1 (127 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 0 Sx.U (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 8 Sx.U (fN.NEG (FNMag.NORM 0 (7 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 1 Sx.S (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 8 Sx.S (fN.POS (FNMag.NORM 17592186044416 (7 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 1 Sx.S (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc__ 64 32 Sx.S (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 8 Sx.U (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 16 Sx.U (fN.NEG (FNMag.NORM 8388096 (14 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 1 Sx.U (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 1 Sx.S (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 32 Sx.S (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.trunc__ 32 33 Sx.S (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 16 Sx.U (fN.NEG (FNMag.NORM 2293603402286495 (-16) (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc__ 32 64 Sx.U (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.trunc__ 32 128 Sx.U (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 7 Sx.U (fN.NEG (FNMag.NORM 4433230883192832 (5 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 64 Sx.U (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.trunc__ 64 1 Sx.U (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 16 Sx.S (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc__ 32 8 Sx.U (fN.POS (FNMag.NORM 0 (7 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 128)) := by compute
example : Spec.trunc__ 32 128 Sx.U (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 0 Sx.U (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 32 Sx.U (fN.NEG (FNMag.NORM 4503599625273344 (31 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 32 Sx.U (fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 2147483648)) := by compute
example : Spec.trunc__ 32 33 Sx.S (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.trunc__ 64 128 Sx.U (fN.POS (FNMag.NORM 2306400425842850 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 1)) := by compute
example : Spec.trunc__ 32 16 Sx.U (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 2)) := by compute
example : Spec.trunc__ 32 32 Sx.S (fN.NEG FNMag.INF) = some none := by compute
example : Spec.trunc__ 32 128 Sx.S (fN.POS (FNMag.NORM 355972 (-2) (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc__ 64 1 Sx.U (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 1 Sx.U (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 8 Sx.S (fN.NEG (FNMag.NORM 8323072 (7 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 33 Sx.S (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 33 8589934591)) := by compute
example : Spec.trunc__ 32 64 Sx.U (fN.POS (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 64 9223373136366403584)) := by compute
example : Spec.trunc__ 64 0 Sx.U (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc__ 64 8 Sx.U (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 8 Sx.S (fN.NEG (FNMag.NORM 0 (8 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 7 Sx.S (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 7 127)) := by compute
example : Spec.trunc__ 64 128 Sx.U (fN.POS (FNMag.NORM 4503599627370495 (126 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 170141183460469212842221372237303250944)) := by compute
example : Spec.trunc__ 32 1 Sx.U (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 32 Sx.S (fN.NEG (FNMag.NORM 1 (31 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 64 Sx.U (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.trunc__ 32 0 Sx.S (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 16 Sx.S (fN.POS (FNMag.NORM 0 (16 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 32 Sx.U (fN.POS (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 4294967040)) := by compute
example : Spec.trunc__ 64 8 Sx.U (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 0 Sx.S (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 1 Sx.U (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 32 Sx.U (fN.NEG (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 0 Sx.U (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc__ 64 128 Sx.S (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 0 Sx.U (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 64 Sx.S (fN.NEG (FNMag.NORM 0 (64 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 8 Sx.S (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 7 Sx.U (fN.POS (FNMag.NORM 8257536 (5 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 7 63)) := by compute
example : Spec.trunc__ 32 33 Sx.U (fN.POS (FNMag.NORM 1 (32 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 33 4294967808)) := by compute
example : Spec.trunc__ 32 8 Sx.S (fN.POS (FNMag.NORM 8323072 (7 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 1 Sx.S (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 32 Sx.S (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 1)) := by compute
example : Spec.trunc__ 64 128 Sx.S (fN.NEG (FNMag.NORM 4503599627370495 (127 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 2 Sx.U (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 2 0)) := by compute
example : Spec.trunc__ 32 64 Sx.S (fN.NEG (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 1 Sx.U (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc__ 32 7 Sx.U (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (some (BitVec.ofNat 7 0)) := by compute
example : Spec.trunc__ 64 1 Sx.S (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 128 Sx.S (fN.NEG (FNMag.NORM 1 (127 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 64 Sx.U (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 16 Sx.S (fN.NEG (FNMag.NORM 8388480 (15 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 8 Sx.U (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 32 8 Sx.U (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc__ 32 33 Sx.U (fN.NEG (FNMag.NORM 1 (32 : Int) (by decide +kernel))) = some none := by compute
example : Spec.trunc__ 64 128 Sx.S (fN.POS (FNMag.NORM 4503599627370495 (126 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 170141183460469212842221372237303250944)) := by compute
example : Spec.trunc_sat__ 16 0 Sx.U (fN.NEG FNMag.INF) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc_sat__ 64 16 Sx.U (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc_sat__ 32 64 Sx.S (fN.NEG (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 64 9223372586610589696)) := by compute
example : Spec.trunc_sat__ 32 16 Sx.U (fN.POS FNMag.INF) = some (some (BitVec.ofNat 16 65535)) := by compute
example : Spec.trunc_sat__ 32 0 Sx.S (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.trunc_sat__ 64 8 Sx.S (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.S (fN.NEG (FNMag.NAN 16 (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 16 8 Sx.U (fN.POS FNMag.INF) = some (some (BitVec.ofNat 8 255)) := by compute
example : Spec.trunc_sat__ 16 128 Sx.S (fN.POS FNMag.INF) = some (some (BitVec.ofNat 128 170141183460469231731687303715884105727)) := by compute
example : Spec.trunc_sat__ 32 1 Sx.U (fN.POS (FNMag.NORM 7134281 (-24) (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc_sat__ 16 0 Sx.S (fN.POS FNMag.INF) = none := by compute
example : Spec.trunc_sat__ 64 33 Sx.U (fN.POS (FNMag.NAN 2 (by decide +kernel))) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.U (fN.POS (FNMag.NORM 0 (128 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 340282366920938463463374607431768211455)) := by compute
example : Spec.trunc_sat__ 32 128 Sx.S (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.U (fN.NEG (FNMag.NAN 2 (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 64 32 Sx.U (fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 2147483648)) := by compute
example : Spec.trunc_sat__ 64 1 Sx.S (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc_sat__ 32 33 Sx.U (fN.NEG (FNMag.NORM 0 (33 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.trunc_sat__ 16 0 Sx.S (fN.NEG FNMag.INF) = none := by compute
example : Spec.trunc_sat__ 32 64 Sx.U (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.trunc_sat__ 64 33 Sx.U (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.trunc_sat__ 32 16 Sx.U (fN.NEG (FNMag.NORM 8388352 (14 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc_sat__ 16 64 Sx.S (fN.NEG FNMag.INF) = some (some (BitVec.ofNat 64 9223372036854775808)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.S (fN.POS (FNMag.NAN 7 (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 64 33 Sx.S (fN.NEG (FNMag.NORM 524288 (32 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 33 4294967296)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.NEG FNMag.INF) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 0 Sx.S (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.trunc_sat__ 64 33 Sx.S (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.S (fN.NEG (FNMag.NORM 0 (127 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 170141183460469231731687303715884105728)) := by compute
example : Spec.trunc_sat__ 64 0 Sx.U (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.U (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.U (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 1)) := by compute
example : Spec.trunc_sat__ 32 0 Sx.U (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc_sat__ 32 32 Sx.S (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.trunc_sat__ 64 7 Sx.U (fN.NEG (FNMag.NORM 4468415255281664 (6 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 7 0)) := by compute
example : Spec.trunc_sat__ 64 1 Sx.S (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc_sat__ 32 128 Sx.U (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 32 0 Sx.S (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.trunc_sat__ 32 32 Sx.S (fN.NEG (FNMag.NORM 1 (31 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 2147483648)) := by compute
example : Spec.trunc_sat__ 32 1 Sx.S (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 1 1)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.U (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 16 Sx.S (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 2)) := by compute
example : Spec.trunc_sat__ 32 128 Sx.S (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 64 Sx.S (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.trunc_sat__ 32 64 Sx.U (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.S (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute

end Wasm
