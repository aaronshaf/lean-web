import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irotr_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 67108864) := by compute
example : Spec.irotr_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1073741824) := by compute
example : Spec.irotr_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 0) := by compute
example : Spec.irotr_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irotr_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.irotr_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.irotr_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.irotr_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 536870912) := by compute
example : Spec.irotr_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 2) := by compute
example : Spec.irotr_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.irotr_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 254) := by compute
example : Spec.irotr_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 1) := by compute
example : Spec.irotr_ 32 (BitVec.ofNat 32 3023518648) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1511759324) := by compute
example : Spec.irotr_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 32) := by compute
example : Spec.irotr_ 33 (BitVec.ofNat 33 1166082853) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 1166082853) := by compute
example : Spec.irotr_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.irotr_ 7 (BitVec.ofNat 7 109) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 109) := by compute
example : Spec.irotr_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 128) := by compute
example : Spec.irotr_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irotr_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 12185171678940287956) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.irotr_ 8 (BitVec.ofNat 8 193) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 224) := by compute
example : Spec.irotr_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.irotr_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 2) := by compute
example : Spec.irotr_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 2) = some (BitVec.ofNat 7 127) := by compute
example : Spec.irotr_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 0) := by compute
example : Spec.irotr_ 8 (BitVec.ofNat 8 49) (BitVec.ofNat 8 48) = some (BitVec.ofNat 8 49) := by compute
example : Spec.irotr_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 1) := by compute
example : Spec.irotr_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irotr_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 95) := by compute
example : Spec.irotr_ 7 (BitVec.ofNat 7 107) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 117) := by compute
example : Spec.irotr_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 64) := by compute
example : Spec.irotr_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 8053063679) := by compute
example : Spec.irotr_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.is_packtype StorageType.I16 = true := by compute
example : Spec.is_packtype StorageType.BOT = false := by compute
example : Spec.is_packtype StorageType.I64 = false := by compute
example : Spec.is_packtype StorageType.V128 = false := by compute
example : Spec.is_packtype StorageType.I8 = true := by compute
example : Spec.is_packtype StorageType.F64 = false := by compute
example : Spec.is_packtype (StorageType.REF none HeapType.ANY) = false := by compute
example : Spec.is_packtype StorageType.I32 = false := by compute
example : Spec.is_packtype StorageType.F32 = false := by compute
example : Spec.is_shared (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [UInt8.ofNat 1, UInt8.ofNat 2] : MemInst }, { TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 1))) (some Share.SHARED), BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 2))) none, BYTES := [UInt8.ofNat 3, UInt8.ofNat 4] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 3))) (some Share.SHARED), BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [1, 2, 3], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = some true := by compute
example : Spec.is_shared (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [UInt8.ofNat 1, UInt8.ofNat 2] : MemInst }, { TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 1))) (some Share.SHARED), BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 2))) none, BYTES := [UInt8.ofNat 3, UInt8.ofNat 4] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 3))) (some Share.SHARED), BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [1, 2, 3], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = some false := by compute
example : Spec.is_shared (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [UInt8.ofNat 1, UInt8.ofNat 2] : MemInst }, { TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 1))) (some Share.SHARED), BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 2))) none, BYTES := [UInt8.ofNat 3, UInt8.ofNat 4] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) (some (BitVec.ofNat 64 3))) (some Share.SHARED), BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [1, 2, 3], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = some true := by compute
example : Spec.is_shared (State.mk { TAGS := [{ TYPE := TypeUse.REC 0 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none (ValType.REF none HeapType.STRUCT), VALUE := Val.REF_EXTERN (Ref.REF_EXTERN Ref.REF_NULL_ADDR) : GlobalInst }, { TYPE := GlobalType.mk none ValType.I64, VALUE := Val.REF_ARRAY_ADDR 7 : GlobalInst }], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF none HeapType.EQ), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.EQ, REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 4, FIELDS := [] : StructInst }], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 1, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 4294967295) = some false := by compute
example : Spec.is_shared (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 12689788374836247928) none) none, BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) none, BYTES := [] : MemInst }], TABLES := [{ TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) (RefType.REF none HeapType.NONE), REFS := [] : TableInst }], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 0, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 0) [] [] : FuncInst }], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.EXTERN, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = some false := by compute
example : Spec.is_shared (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F64, VALUE := Val.REF_STRUCT_ADDR 2 : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 5160486955761903056) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [TypeUse.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [])]) 3] (CompType.FUNC [ValType.V128] [])]) 2, FIELDS := [] : StructInst }], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 2, FIELDS := [] : ArrayInst }], EXNS := [{ TAG := 2, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [2, 31, 2], GLOBALS := [2], MEMS := [], TABLES := [], FUNCS := [], DATAS := [0, 0, 1], ELEMS := [1, 0, 1, 2, 2, 100, 0, 2, 255, 1, 0, 2, 7, 0, 2, 2], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = some false := by compute
example : Spec.is_shared (State.mk { TAGS := [{ TYPE := TypeUse.REC 8 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk (some Mut.MUT) ValType.F32, VALUE := Val.CONST NumType.F64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) : GlobalInst }, { TYPE := GlobalType.mk none ValType.BOT, VALUE := Val.REF_STRUCT_ADDR 3 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.ARRAY, REFS := [] : ElemInst }, { TYPE := RefType.REF none HeapType.I31, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [31, 2, 0], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = some false := by compute
example : Spec.is_shared (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 0, FIELDS := [] : ExnInst }, { TAG := 1, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [1, 2, 0, 31, 33, 2, 0, 0, 1, 0, 3, 1, 0, 31, 1, 0], GLOBALS := [2, 8], MEMS := [2, 3], TABLES := [2, 2], FUNCS := [], DATAS := [], ELEMS := [0], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = some false := by compute
example : Spec.is_shared (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.EXTERN), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, none, none], MODULE := { TYPES := [], TAGS := [7, 0], GLOBALS := [], MEMS := [1, 1], TABLES := [], FUNCS := [31, 1], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2690464839) = some false := by compute
example : Spec.is_shared (State.mk { TAGS := [{ TYPE := TypeUse.REC 2 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none ValType.I64, VALUE := Val.REF_STRUCT_ADDR 0 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [{ TYPE := RefType.REF none HeapType.NOEXTERN, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1299797792) = some false := by compute
example : Spec.is_shared (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 2, FIELDS := [] : ExnInst }] : Store } { LOCALS := [none, none, none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [100, 33], FUNCS := [], DATAS := [1, 2, 2, 0, 0, 2, 2, 7, 1, 100, 1, 3, 100, 1, 0, 2], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 4294967295) = some false := by compute
example : Spec.is_shared (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF none HeapType.I31), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [1, 1, 1], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = some false := by compute
example : Spec.ishl_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ishl_ 8 (BitVec.ofNat 8 144) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 144) := by compute
example : Spec.ishl_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 64) := by compute
example : Spec.ishl_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ishl_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ishl_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 17024) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ishl_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.ishl_ 32 (BitVec.ofNat 32 274628806) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 274628806) := by compute
example : Spec.ishl_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 128) := by compute
example : Spec.ishl_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 254) := by compute
example : Spec.ishl_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.ishl_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ishl_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.ishl_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ishl_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 3) := by compute
example : Spec.ishl_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 4294967294) := by compute
example : Spec.ishl_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ishl_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 126) := by compute
example : Spec.ishl_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.ishl_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 188) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ishl_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1491127861) = some (BitVec.ofNat 32 4292870144) := by compute
example : Spec.ishl_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.ishl_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 1) := by compute
example : Spec.ishl_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 128) := by compute
example : Spec.ishl_ 8 (BitVec.ofNat 8 209) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 128) := by compute
example : Spec.ishl_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 288285214212116403022485349280086342113) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ishl_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ishl_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.ishl_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483648) := by compute

end Wasm
