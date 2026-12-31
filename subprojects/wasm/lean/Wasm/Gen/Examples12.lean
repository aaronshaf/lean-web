import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.exninst (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 3, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 4294967295) [] [] : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 3, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [{ TAG := 8, FIELDS := [] : ExnInst }] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) 0 = some { TAG := 8, FIELDS := [] : ExnInst } := by compute
example : Spec.expon 1 = none := by compute
example : Spec.expon 32 = some 8 := by compute
example : Spec.expon 2 = none := by compute
example : Spec.expon 65 = none := by compute
example : Spec.expon 64 = some 11 := by compute
example : Spec.expon 128 = none := by compute
example : Spec.expon 16 = none := by compute
example : Spec.expon 8 = none := by compute
example : Spec.expon 0 = none := by compute
example : Spec.exportsd [Decl.EXPORT [] (ExternIdx.TAG (BitVec.ofNat 32 0)), Decl.EXPORT [] (ExternIdx.TAG (BitVec.ofNat 32 1))] = [Export.EXPORT [] (ExternIdx.TAG (BitVec.ofNat 32 0)), Export.EXPORT [] (ExternIdx.TAG (BitVec.ofNat 32 1))] := by compute
example : Spec.exportsd [Decl.ELEM (RefType.REF (some Null.NULL) (HeapType.REC 2)) [[Instr.ARRAY_NEW_ELEM (BitVec.ofNat 32 0) (BitVec.ofNat 32 0), Instr.BINOP NumType.I64 BinOp.Inn.XOR]] (ElemMode.ACTIVE (BitVec.ofNat 32 4294967295) [Instr.STRUCT_NEW (BitVec.ofNat 32 4294967295), Instr.REF_ARRAY_ADDR 0, Instr.UNOP NumType.I32 UnOp.Inn.POPCNT]), Decl.TYPE (RecType.REC []), Decl.EXPORT [] (ExternIdx.FUNC (BitVec.ofNat 32 0)), Decl.DATA [] (DataMode.ACTIVE (BitVec.ofNat 32 1) [])] = [Export.EXPORT [] (ExternIdx.FUNC (BitVec.ofNat 32 0))] := by compute
example : Spec.exportsd [Decl.FUNC (BitVec.ofNat 32 2) [] [], Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none)] = [] := by compute
example : Spec.exportsd [] = [] := by compute
example : Spec.exportsd [Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9802549217088573600) (some (BitVec.ofNat 64 9223372036854775807))) none)] = [] := by compute
example : Spec.exportsd [Decl.MEMORY (MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775807) (some (BitVec.ofNat 64 18446744073709551615))) (some Share.SHARED)), Decl.GLOBAL (GlobalType.mk (some Mut.MUT) (ValType.REF none HeapType.NONE)) [Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MIN Sx.U (by decide +kernel)), Instr.DROP], Decl.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) (some (BitVec.ofNat 64 18446744073709551615))) (RefType.REF none (HeapType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [TypeUse.REC 2] (CompType.ARRAY (FieldType.mk (some Mut.MUT) StorageType.F32))]) 0))) [Instr.ATOMIC_CMPXCHG NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 (by decide +kernel)) (by decide +kernel))) (BitVec.ofNat 32 2) { ALIGN := BitVec.ofNat 32 1, OFFSET := BitVec.ofNat 64 9223372036854775807 : MemArg }]] = [] := by compute
example : Spec.extend__ 64 2 Sx.S (BitVec.ofNat 64 9223372036854775807) = none := by compute
example : Spec.extend__ 16 32 Sx.U (BitVec.ofNat 16 1637) = some (BitVec.ofNat 32 1637) := by compute
example : Spec.extend__ 0 16 Sx.U (BitVec.ofNat 0 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.extend__ 7 0 Sx.U (BitVec.ofNat 7 127) = none := by compute
example : Spec.extend__ 128 128 Sx.U (BitVec.ofNat 128 30930893009909700711198920266307209055) = some (BitVec.ofNat 128 30930893009909700711198920266307209055) := by compute
example : Spec.extend__ 1 0 Sx.S (BitVec.ofNat 1 1) = none := by compute
example : Spec.extend__ 8 64 Sx.S (BitVec.ofNat 8 255) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.extend__ 32 8 Sx.U (BitVec.ofNat 32 0) = some (BitVec.ofNat 8 0) := by compute
example : Spec.extend__ 1 1 Sx.U (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.extend__ 64 16 Sx.U (BitVec.ofNat 64 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.extend__ 128 1 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) = none := by compute
example : Spec.extend__ 1 32 Sx.S (BitVec.ofNat 1 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.extend__ 32 2 Sx.U (BitVec.ofNat 32 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.extend__ 7 16 Sx.S (BitVec.ofNat 7 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.extend__ 2 0 Sx.S (BitVec.ofNat 2 3) = none := by compute
example : Spec.extend__ 16 33 Sx.S (BitVec.ofNat 16 32768) = some (BitVec.ofNat 33 8589901824) := by compute
example : Spec.extend__ 16 8 Sx.U (BitVec.ofNat 16 1) = some (BitVec.ofNat 8 1) := by compute
example : Spec.extend__ 64 16 Sx.U (BitVec.ofNat 64 9223372036854775808) = none := by compute
example : Spec.extend__ 8 2 Sx.S (BitVec.ofNat 8 128) = none := by compute
example : Spec.extend__ 33 0 Sx.U (BitVec.ofNat 33 4294967295) = none := by compute
example : Spec.extend__ 32 8 Sx.S (BitVec.ofNat 32 2147483648) = none := by compute
example : Spec.extend__ 32 1 Sx.S (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 1 1) := by compute
example : Spec.extend__ 7 128 Sx.S (BitVec.ofNat 7 64) = some (BitVec.ofNat 128 340282366920938463463374607431768211392) := by compute
example : Spec.extend__ 8 33 Sx.S (BitVec.ofNat 8 147) = some (BitVec.ofNat 33 8589934483) := by compute
example : Spec.extend__ 8 128 Sx.S (BitVec.ofNat 8 127) = some (BitVec.ofNat 128 127) := by compute
example : Spec.extend__ 128 1 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) = none := by compute
example : Spec.extend__ 16 32 Sx.S (BitVec.ofNat 16 32767) = some (BitVec.ofNat 32 32767) := by compute
example : Spec.extend__ 64 33 Sx.S (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.extend__ 8 1 Sx.S (BitVec.ofNat 8 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.extend__ 16 16 Sx.S (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.extend__ 128 16 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute
example : Spec.extend__ 128 1 Sx.S (BitVec.ofNat 128 1) = none := by compute
example : Spec.extend__ 32 1 Sx.S (BitVec.ofNat 32 2147483647) = none := by compute
example : Spec.extend__ 32 1 Sx.U (BitVec.ofNat 32 4069697775) = none := by compute
example : Spec.extend__ 33 1 Sx.S (BitVec.ofNat 33 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.extend__ 128 1 Sx.S (BitVec.ofNat 128 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.extend__ 64 1 Sx.U (BitVec.ofNat 64 13280355931023184226) = none := by compute
example : Spec.extend__ 8 7 Sx.U (BitVec.ofNat 8 1) = some (BitVec.ofNat 7 1) := by compute
example : Spec.extend__ 64 1 Sx.U (BitVec.ofNat 64 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.extend__ 16 7 Sx.U (BitVec.ofNat 16 65535) = none := by compute
example : Spec.extend__ 0 7 Sx.S (BitVec.ofNat 0 0) = none := by compute
example : Spec.extend__ 33 33 Sx.S (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.extend__ 7 8 Sx.U (BitVec.ofNat 7 80) = some (BitVec.ofNat 8 80) := by compute
example : Spec.extend__ 16 0 Sx.S (BitVec.ofNat 16 32767) = none := by compute
example : Spec.extend__ 7 32 Sx.S (BitVec.ofNat 7 63) = some (BitVec.ofNat 32 63) := by compute
example : Spec.extend__ 33 33 Sx.U (BitVec.ofNat 33 3296433666) = some (BitVec.ofNat 33 3296433666) := by compute
example : Spec.extend__ 2 1 Sx.S (BitVec.ofNat 2 2) = none := by compute
example : Spec.extend__ 33 0 Sx.U (BitVec.ofNat 33 1) = none := by compute
example : Spec.extend__ 33 33 Sx.U (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.extend__ 2 1 Sx.U (BitVec.ofNat 2 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.extend__ 2 128 Sx.S (BitVec.ofNat 2 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.extend__ 7 16 Sx.U (BitVec.ofNat 7 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.extwideop__ NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.U (by decide +kernel)) (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0, BitVec.ofNat 64 0) := by compute
example : Spec.extwideop__ NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.U (by decide +kernel)) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 0) := by compute
example : Spec.extwideop__ NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.S (by decide +kernel)) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0, BitVec.ofNat 64 0) := by compute
example : Spec.extwideop__ NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.S (by decide +kernel)) (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1, BitVec.ofNat 64 0) := by compute
example : Spec.extwideop__ NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.S (by decide +kernel)) (BitVec.ofNat 64 10616258288513677584) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0, BitVec.ofNat 64 0) := by compute
example : Spec.extwideop__ NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.U (by decide +kernel)) (BitVec.ofNat 64 1) (BitVec.ofNat 64 4837617510002346035) = some (BitVec.ofNat 64 4837617510002346035, BitVec.ofNat 64 0) := by compute
example : Spec.extwideop__ NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.U (by decide +kernel)) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.extwideop__ NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.U (by decide +kernel)) (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 4611686018427387903) := by compute
example : Spec.extwideop__ NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.U (by decide +kernel)) (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 0) := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.NOEXTERN, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [{ TYPE := TypeUse.REC 3 : TagInst }, { TYPE := TypeUse.REC 2 : TagInst }], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 12683994164927576280) none) none, BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 10946767744529351401) none) none, BYTES := [] : MemInst }], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) (RefType.REF none HeapType.ARRAY), REFS := [Ref.REF_I31_NUM (BitVec.ofNat 31 1073741823), Ref.REF_HOST_ADDR 2, Ref.REF_EXTERN (Ref.REF_EXTERN (Ref.REF_STRUCT_ADDR 2))] : TableInst }, { TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 12351948082065105691))) (RefType.REF none HeapType.FUNC), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [2, 1, 2], MEMS := [], TABLES := [2], FUNCS := [], DATAS := [2, 2, 2, 0, 1, 1, 3, 0, 7, 33, 0, 7, 2], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [2, 1, 2], MEMS := [], TABLES := [2], FUNCS := [], DATAS := [2, 2, 2, 0, 1, 1, 3, 0, 7, 33, 0, 7, 2], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 0, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 75932413) [] [] : FuncInst }], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : ArrayInst }], EXNS := [{ TAG := 2, FIELDS := [] : ExnInst }, { TAG := 3, FIELDS := [] : ExnInst }] : Store } { LOCALS := [none, none, some (Val.REF_FUNC_ADDR 0)], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [none, none, some (Val.REF_FUNC_ADDR 0)], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) (RefType.REF none HeapType.NOEXN), REFS := [] : TableInst }], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 2, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }, { TYPE := DefType.DEF (RecType.REC []) 1, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 4, DefType.DEF (RecType.REC []) 2], TAGS := [33, 1, 0], GLOBALS := [3, 0], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [2, 1, 31], EXPORTS := [{ NAME := [], ADDR := ExternAddr.TAG 1 : ExportInst }, { NAME := [], ADDR := ExternAddr.FUNC 1 : ExportInst }] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 4, DefType.DEF (RecType.REC []) 2], TAGS := [33, 1, 0], GLOBALS := [3, 0], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [2, 1, 31], EXPORTS := [{ NAME := [], ADDR := ExternAddr.TAG 1 : ExportInst }, { NAME := [], ADDR := ExternAddr.FUNC 1 : ExportInst }] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F32, VALUE := Val.CONST NumType.I64 (BitVec.ofNat 64 9223372036854775807) : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 2, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775808) (some (BitVec.ofNat 64 1556740029539302762))) (RefType.REF none HeapType.ANY), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 4, FIELDS := [] : StructInst }, { TYPE := DefType.DEF (RecType.REC []) 4, FIELDS := [] : StructInst }], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 7, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [1], GLOBALS := [0, 2, 0, 2], MEMS := [31, 2, 0], TABLES := [], FUNCS := [0, 1], DATAS := [], ELEMS := [], EXPORTS := [{ NAME := [], ADDR := ExternAddr.GLOBAL 1 : ExportInst }] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [1], GLOBALS := [0, 2, 0, 2], MEMS := [31, 2, 0], TABLES := [], FUNCS := [0, 1], DATAS := [], ELEMS := [], EXPORTS := [{ NAME := [], ADDR := ExternAddr.GLOBAL 1 : ExportInst }] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.fabs_ 16 (fN.POS FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NAN 5 (by decide +kernel))) = [fN.POS (FNMag.NAN 5 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NAN 16 (by decide +kernel))) = [fN.POS (FNMag.NAN 16 (by decide +kernel))] := by compute
example : Spec.fabs_ 16 (fN.NEG FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 933042221691438 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 933042221691438 (-1) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS FNMag.INF) = [fN.POS FNMag.INF] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = [fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 2587801710530267 (2 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2587801710530267 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = [fN.POS (FNMag.NAN 4194305 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = [fN.POS (FNMag.NAN 4194305 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = [fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = [fN.POS (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = [fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = [fN.POS (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = [fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 7355962 (-32) (by decide +kernel))) = [fN.POS (FNMag.NORM 7355962 (-32) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 5224245 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 5224245 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = [fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.fabs_ 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_4 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = none := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = none := by compute
example : Spec.fadd_ Choices.example_2 16 (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_3 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_4 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_1 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = none := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 1598149197950015 (3 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1175936732884031 (3 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 5861565 (16 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 5861757 (16 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = none := by compute
example : Spec.fadd_ Choices.example_4 64 (fN.POS FNMag.INF) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_4 16 (fN.POS FNMag.INF) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 3145728 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.POS (FNMag.NORM 2602286 (-2) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 2602286 (-2) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_4 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.NEG (FNMag.NORM 1615801677834176 (24 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2097152 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 6291456 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_3 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_4 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.POS (FNMag.NORM 824154278188340 (4 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 3929168015791679 (1020 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 3929168015791679 (1020 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute

end Wasm
