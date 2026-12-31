import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.expon 0 = none := by compute
example : Spec.exportsd [Decl.EXPORT [] (ExternIdx.TAG (BitVec.ofNat 32 0)), Decl.EXPORT [] (ExternIdx.TAG (BitVec.ofNat 32 1))] = [Export.EXPORT [] (ExternIdx.TAG (BitVec.ofNat 32 0)), Export.EXPORT [] (ExternIdx.TAG (BitVec.ofNat 32 1))] := by compute
example : Spec.exportsd [Decl.ELEM (RefType.REF (some Null.NULL) (HeapType.REC 2)) [[Instr.LOCAL_GET (BitVec.ofNat 32 0), Instr.REF_ARRAY_ADDR 2]] ElemMode.PASSIVE, Decl.MEMORY (MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none)), Decl.START (BitVec.ofNat 32 2), Decl.ELEM (RefType.REF none HeapType.I31) [] ElemMode.PASSIVE] = [] := by compute
example : Spec.exportsd [Decl.ELEM (RefType.REF none (HeapType.DEF (RecType.REC []) 4)) [] ElemMode.DECLARE, Decl.FUNC (BitVec.ofNat 32 2) [] []] = [] := by compute
example : Spec.exportsd [Decl.TAG (TypeUse.REC 3), Decl.MEMORY (MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none)), Decl.EXPORT [] (ExternIdx.TABLE (BitVec.ofNat 32 1))] = [Export.EXPORT [] (ExternIdx.TABLE (BitVec.ofNat 32 1))] := by compute
example : Spec.exportsd [Decl.ELEM (RefType.REF none HeapType.EXN) [] ElemMode.DECLARE] = [] := by compute
example : Spec.exportsd [Decl.TAG (TypeUse.IDX (BitVec.ofNat 32 0)), Decl.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none HeapType.FUNC)) [], Decl.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 8221919027810164707) none) (RefType.REF none HeapType.I31)) []] = [] := by compute
example : Spec.exportsd [] = [] := by compute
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
example : Spec.f (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none), BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [{ TYPE := TypeUse.REC 7 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none ValType.I32, VALUE := Val.REF_NULL_ADDR : GlobalInst }, { TYPE := GlobalType.mk none ValType.I32, VALUE := Val.REF_ARRAY_ADDR 0 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.BOT, REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 1, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [{ TYPE := TypeUse.REC 4 : TagInst }, { TYPE := TypeUse.DEF (RecType.REC []) 3 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none ValType.V128, VALUE := Val.REF_EXN_ADDR 2 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.ARRAY, REFS := [] : ElemInst }, { TYPE := RefType.REF none HeapType.ANY, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [some (Val.REF_STRUCT_ADDR 1), some (Val.REF_I31_NUM (BitVec.ofNat 31 1073741823)), none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [some (Val.REF_STRUCT_ADDR 1), some (Val.REF_I31_NUM (BitVec.ofNat 31 1073741823)), none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 11359754556536551265) none) (RefType.REF none HeapType.NOEXTERN), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [1, 7, 0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 7, 0, 1, 255], GLOBALS := [], MEMS := [], TABLES := [31, 255, 2], FUNCS := [], DATAS := [], ELEMS := [0], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [none], MODULE := { TYPES := [], TAGS := [1, 7, 0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 7, 0, 1, 255], GLOBALS := [], MEMS := [], TABLES := [31, 255, 2], FUNCS := [], DATAS := [], ELEMS := [0], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.V128, VALUE := Val.REF_FUNC_ADDR 0 : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 3464451069219347396) none), BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none), BYTES := [] : MemInst }], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 0, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 1) [] [] : FuncInst }], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [{ TYPE := RefType.REF none HeapType.NOEXN, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [1, 1, 2], MEMS := [], TABLES := [2], FUNCS := [1], DATAS := [0, 3], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [1, 1, 2], MEMS := [], TABLES := [2], FUNCS := [1], DATAS := [0, 3], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 4, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [none, none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [2], TABLES := [2, 2], FUNCS := [33, 1, 100], DATAS := [], ELEMS := [2, 1, 2, 2, 1, 1, 0, 0, 2, 1, 2, 0, 0, 0, 1, 2], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [none, none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [2], TABLES := [2, 2], FUNCS := [33, 1, 100], DATAS := [], ELEMS := [2, 1, 2, 2, 1, 1, 0, 0, 2, 1, 2, 0, 0, 0, 1, 2], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F32, VALUE := Val.REF_NULL_ADDR : GlobalInst }], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) (RefType.REF none HeapType.EXN), REFS := [] : TableInst }], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 5, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [1], GLOBALS := [0, 0], MEMS := [1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 31, 0, 1, 2, 33, 2], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [], MODULE := { TYPES := [], TAGS := [1], GLOBALS := [0, 0], MEMS := [1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 31, 0, 1, 2, 33, 2], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
example : Spec.f (State.mk { TAGS := [{ TYPE := TypeUse.REC 0 : TagInst }, { TYPE := TypeUse.REC 8 : TagInst }], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none), BYTES := [UInt8.ofNat 128, UInt8.ofNat 128] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.EQ, REFS := [Ref.REF_EXTERN (Ref.REF_FUNC_ADDR 0)] : ElemInst }, { TYPE := RefType.REF none HeapType.EXN, REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 5, FIELDS := [] : StructInst }, { TYPE := DefType.DEF (RecType.REC []) 4, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, some (Val.REF_FUNC_ADDR 1), some (Val.REF_ARRAY_ADDR 0)], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) = { LOCALS := [none, some (Val.REF_FUNC_ADDR 1), some (Val.REF_ARRAY_ADDR 0)], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame } := by compute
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
example : Spec.fadd_ Choices.example_5 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2594052452732020 (8 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_4 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1048576 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.NEG (FNMag.NORM 1411193551477971 (32 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1411193549905107 (32 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370494 (51 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_4 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2897040 (2 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 799888 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_4 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 6164951 (31 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 6164951 (31 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fadd_ Choices.example_4 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.POS (FNMag.NORM 4044525 (32 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 4044525 (32 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1 (-1022) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_4 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_2 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.NEG (FNMag.NORM 573521 (-124) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 573521 (-124) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fadd_ Choices.example_5 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute

end Wasm
