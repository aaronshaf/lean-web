import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.trunc_sat__ 64 64 Sx.U (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.trunc_sat__ 64 7 Sx.S (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (some (BitVec.ofNat 7 0)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.S (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 33 Sx.S (fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 33 4294967296)) := by compute
example : Spec.trunc_sat__ 32 0 Sx.S (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc_sat__ 64 0 Sx.S (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.trunc_sat__ 64 0 Sx.U (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.U (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.S (fN.POS (FNMag.NORM 4433230883192832 (6 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 127)) := by compute
example : Spec.trunc_sat__ 32 32 Sx.S (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.U (fN.NEG (FNMag.NORM 4503599627370495 (126 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 64 16 Sx.S (fN.POS (FNMag.NORM 137438953472 (15 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 32767)) := by compute
example : Spec.trunc_sat__ 64 7 Sx.U (fN.POS FNMag.INF) = some (some (BitVec.ofNat 7 127)) := by compute
example : Spec.trunc_sat__ 32 64 Sx.U (fN.NEG (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.U (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 32 Sx.U (fN.POS (FNMag.NORM 0 (32 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 4294967295)) := by compute
example : Spec.trunc_sat__ 64 64 Sx.U (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.trunc_sat__ 32 32 Sx.S (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.trunc_sat__ 32 32 Sx.U (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 1)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.S (fN.POS (FNMag.NORM 4468415255281664 (7 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 127)) := by compute
example : Spec.trunc_sat__ 64 0 Sx.U (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc_sat__ 64 32 Sx.S (fN.POS (FNMag.NORM 1048576 (31 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 2147483647)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.S (fN.NEG (FNMag.NORM 0 (128 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 170141183460469231731687303715884105728)) := by compute
example : Spec.trunc_sat__ 32 16 Sx.S (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc_sat__ 64 32 Sx.U (fN.POS (FNMag.NORM 4503599625273344 (30 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 2147483647)) := by compute
example : Spec.trunc_sat__ 64 16 Sx.S (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc_sat__ 32 1 Sx.S (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc_sat__ 32 16 Sx.U (fN.POS (FNMag.NORM 8388096 (14 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 32767)) := by compute
example : Spec.trunc_sat__ 32 0 Sx.S (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.trunc_sat__ 64 16 Sx.U (fN.POS (FNMag.NORM 4503530907893760 (15 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 65535)) := by compute
example : Spec.trunc_sat__ 32 1 Sx.U (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc_sat__ 64 16 Sx.U (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc_sat__ 32 1 Sx.U (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 1 1)) := by compute
example : Spec.trunc_sat__ 32 128 Sx.U (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 64 16 Sx.U (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 65535)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 3)) := by compute
example : Spec.trunc_sat__ 64 0 Sx.U (fN.NEG (FNMag.NORM 3883054097224620 (-510) (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 1 Sx.U (fN.POS FNMag.INF) = some (some (BitVec.ofNat 1 1)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.S (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.trunc_sat__ 64 2 Sx.U (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 2 0)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.U (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 64 32 Sx.U (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.trunc_sat__ 64 16 Sx.S (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc_sat__ 32 32 Sx.S (fN.NEG (FNMag.NORM 5741392 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 32 4294967293)) := by compute
example : Spec.trunc_sat__ 64 16 Sx.U (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.trunc_sat__ 64 1 Sx.U (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc_sat__ 64 1 Sx.S (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.trunc_sat__ 64 128 Sx.S (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 128 2)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.S (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 254)) := by compute
example : Spec.trunc_sat__ 64 32 Sx.S (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.U (fN.POS (FNMag.NORM 267873401124903 (-8) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 2)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.POS (FNMag.NORM 8323072 (6 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 127)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 33 Sx.U (fN.POS (FNMag.NORM 1 (32 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 33 4294967808)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.POS (FNMag.NORM 8323072 (7 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 255)) := by compute
example : Spec.trunc_sat__ 64 1 Sx.S (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 1 1)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.NEG (FNMag.NORM 8355840 (7 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 16 Sx.S (fN.NEG (FNMag.NORM 8388352 (15 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 32768)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.S (fN.NEG FNMag.INF) = some (some (BitVec.ofNat 8 128)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.U (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 32 8 Sx.S (fN.POS (FNMag.NORM 0 (7 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 127)) := by compute
example : Spec.trunc_sat__ 32 0 Sx.U (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc_sat__ 64 0 Sx.S (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (some (BitVec.ofNat 0 0)) := by compute
example : Spec.trunc_sat__ 32 16 Sx.U (fN.POS (FNMag.NORM 256 (15 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 16 32769)) := by compute
example : Spec.trunc_sat__ 64 2 Sx.S (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 2 2)) := by compute
example : Spec.trunc_sat__ 32 64 Sx.S (fN.POS (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 64 9223372036854775807)) := by compute
example : Spec.trunc_sat__ 64 33 Sx.S (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.U (fN.NEG (FNMag.NORM 4468415255281664 (7 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.trunc_sat__ 64 64 Sx.S (fN.NEG (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 64 9223372036854775808)) := by compute
example : Spec.trunc_sat__ 64 8 Sx.S (fN.NEG (FNMag.NORM 4468415255281664 (6 : Int) (by decide +kernel))) = some (some (BitVec.ofNat 8 129)) := by compute
example : Spec.truncz ((-1) : Rat) = (-1) := by compute
example : Spec.truncz ((3 : Rat) / (2 : Rat)) = (1 : Int) := by compute
example : Spec.truncz ((1 : Rat) / (2 : Rat)) = (0 : Int) := by compute
example : Spec.truncz (0 : Rat) = (0 : Int) := by compute
example : Spec.truncz ((5 : Rat) / (2 : Rat)) = (2 : Int) := by compute
example : Spec.truncz ((7 : Rat) / (2 : Rat)) = (3 : Int) := by compute
example : Spec.truncz (((-5) : Rat) / (2 : Rat)) = (-2) := by compute
example : Spec.truncz (((-7) : Rat) / (5 : Rat)) = (-1) := by compute
example : Spec.truncz (((-3) : Rat) / (2 : Rat)) = (-1) := by compute
example : Spec.truncz ((100 : Rat) / (1 : Rat)) = (100 : Int) := by compute
example : Spec.truncz ((7 : Rat) / (5 : Rat)) = (1 : Int) := by compute
example : Spec.truncz (((-680902) : Rat) / (38 : Rat)) = (-17918) := by compute
example : Spec.truncz (((-1) : Rat) / (2 : Rat)) = (0 : Int) := by compute
example : Spec.truncz ((22 : Rat) / (7 : Rat)) = (3 : Int) := by compute
example : Spec.truncz (((-22) : Rat) / (7 : Rat)) = (-3) := by compute
example : Spec.truncz (1 : Rat) = (1 : Int) := by compute
example : Spec.type (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 2 : TagInst }, { TYPE := TypeUse.IDX (BitVec.ofNat 32 0) : TagInst }], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 13220535298528255942) none), BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none), BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1369419632) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none), BYTES := [] : MemInst }], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 10918511926228262686) none) (RefType.REF none HeapType.ARRAY), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF none HeapType.ARRAY), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 3, FIELDS := [] : ArrayInst }, { TYPE := DefType.DEF (RecType.REC []) 1, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.type (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 2 : TagInst }], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 7, MODULE := { TYPES := [DefType.DEF (RecType.REC []) 4, DefType.DEF (RecType.REC []) 8], TAGS := [], GLOBALS := [], MEMS := [7, 1], TABLES := [2, 2], FUNCS := [], DATAS := [0, 1], ELEMS := [], EXPORTS := [{ NAME := [], ADDR := ExternAddr.GLOBAL 2 : ExportInst }] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [{ BYTES := [UInt8.ofNat 240, UInt8.ofNat 0, UInt8.ofNat 223] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [1, 255, 0, 3], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 2, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk (some Mut.MUT) ValType.BOT, VALUE := Val.REF_EXN_ADDR 1 : GlobalInst }], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF none HeapType.NOEXTERN), REFS := [] : TableInst }, { TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 0) none) (RefType.REF none HeapType.NOEXN), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 1, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [31, 2], MEMS := [], TABLES := [], FUNCS := [], DATAS := [1, 2], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none), BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [{ TYPE := RefType.REF none HeapType.EQ, REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 5, FIELDS := [] : StructInst }], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [0, 100], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 4, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 1720809267) [] [] : FuncInst }, { TYPE := DefType.DEF (RecType.REC []) 2, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 1) [] [] : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.EXTERN), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none (HeapType.DEF (RecType.REC []) 0), REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [0], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2625913456) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.V128, VALUE := Val.REF_EXTERN Ref.REF_NULL_ADDR : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [{ TYPE := RefType.REF none HeapType.ARRAY, REFS := [] : ElemInst }, { TYPE := RefType.REF none HeapType.EQ, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 4, DefType.DEF (RecType.REC []) 3, DefType.DEF (RecType.REC []) 4], TAGS := [1], GLOBALS := [0], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = some (DefType.DEF (RecType.REC []) 4) := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 255, FIELDS := [Val.REF_STRUCT_ADDR 1] : ExnInst }, { TAG := 2, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 0, DefType.DEF (RecType.REC []) 3, DefType.DEF (RecType.REC []) 3], TAGS := [2, 2], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [0], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = some (DefType.DEF (RecType.REC []) 3) := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.I64, VALUE := Val.REF_I31_NUM (BitVec.ofNat 31 1073741824) : GlobalInst }, { TYPE := GlobalType.mk none ValType.F64, VALUE := Val.CONST NumType.F32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 1, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I16))]) 16, DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.STRUCT [])]) 16], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [33, 1], DATAS := [2], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = some (DefType.DEF (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk none StorageType.I16))]) 16) := by compute
example : Spec.typesd [Decl.TYPE (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]), Decl.TYPE (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))])] = [TypeDef.TYPE (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]), TypeDef.TYPE (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))])] := by compute
example : Spec.typesd [Decl.EXPORT [] (ExternIdx.GLOBAL (BitVec.ofNat 32 1)), Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none)), Decl.TYPE (RecType.REC []), Decl.DATA [] (DataMode.ACTIVE (BitVec.ofNat 32 4294967295) [])] = [TypeDef.TYPE (RecType.REC [])] := by compute
example : Spec.typesd [Decl.FUNC (BitVec.ofNat 32 4294967295) [] [Instr.TABLE_COPY (BitVec.ofNat 32 1) (BitVec.ofNat 32 0), Instr.MEMORY_SIZE (BitVec.ofNat 32 2)], Decl.TAG (TypeUse.IDX (BitVec.ofNat 32 0)), Decl.EXPORT [Char.ofNat 0x10FFFF, Char.ofNat 0xD7FF] (ExternIdx.FUNC (BitVec.ofNat 32 0))] = [] := by compute
example : Spec.typesd [] = [] := by compute
example : Spec.typesd [Decl.TYPE (RecType.REC [])] = [TypeDef.TYPE (RecType.REC [])] := by compute
example : Spec.typesd [Decl.DATA [] DataMode.PASSIVE, Decl.DATA [] DataMode.PASSIVE] = [] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.FLOOR (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.I64 UnOp.Inn.CLZ (BitVec.ofNat 64 0) = some [BitVec.ofNat 64 64] := by compute
example : Spec.unop_ Choices.example_3 NumType.I64 UnOp.Inn.CLZ (BitVec.ofNat 64 18446744073709551615) = some [BitVec.ofNat 64 0] := by compute
example : Spec.unop_ Choices.example_5 NumType.I32 UnOp.Inn.POPCNT (BitVec.ofNat 32 962654615) = some [BitVec.ofNat 32 16] := by compute
example : Spec.unop_ Choices.example_1 NumType.I64 UnOp.Inn.CLZ (BitVec.ofNat 64 9223372036854775808) = some [BitVec.ofNat 64 0] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.ABS (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.I64 UnOp.Inn.POPCNT (BitVec.ofNat 64 9223372036854775807) = some [BitVec.ofNat 64 63] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.SQRT (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F32 UnOp.Fnn.TRUNC (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.NEAREST (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.TRUNC (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.I64 UnOp.Inn.CTZ (BitVec.ofNat 64 1) = some [BitVec.ofNat 64 0] := by compute
example : Spec.unop_ Choices.example_1 NumType.I32 UnOp.Inn.CTZ (BitVec.ofNat 32 4294967295) = some [BitVec.ofNat 32 0] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.FLOOR (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.CEIL (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.I32 (UnOp.Inn.EXTEND (Sz.mk 8 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 32 4294967295) = some [BitVec.ofNat 32 4294967295] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.NEG (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 32 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 64 9223372036854775808) = some [BitVec.ofNat 64 0] := by compute
example : Spec.unop_ Choices.example_4 NumType.F64 UnOp.Fnn.NEG (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.I32 UnOp.Inn.CLZ (BitVec.ofNat 32 2147483648) = some [BitVec.ofNat 32 0] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.TRUNC (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.ABS (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.I32 (UnOp.Inn.EXTEND (Sz.mk 16 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 32 1) = some [BitVec.ofNat 32 1] := by compute
example : Spec.unop_ Choices.example_2 NumType.I64 UnOp.Inn.CTZ (BitVec.ofNat 64 18446744073709551615) = some [BitVec.ofNat 64 0] := by compute
example : Spec.unop_ Choices.example_2 NumType.I32 (UnOp.Inn.EXTEND (Sz.mk 8 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 32 0) = some [BitVec.ofNat 32 0] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.NEAREST (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.unop_ Choices.example_1 NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 8 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 64 15662601542153154555) = some [BitVec.ofNat 64 18446744073709551611] := by compute
example : Spec.unop_ Choices.example_2 NumType.I32 UnOp.Inn.POPCNT (BitVec.ofNat 32 2147483647) = some [BitVec.ofNat 32 31] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.TRUNC (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.CEIL (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.ABS (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.SQRT (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.NEAREST (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.ABS (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.CEIL (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.SQRT (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.NEG (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194305 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F32 UnOp.Fnn.SQRT (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.NEAREST (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 8 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 64 0) = some [BitVec.ofNat 64 0] := by compute
example : Spec.unop_ Choices.example_2 NumType.F32 UnOp.Fnn.FLOOR (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.FLOOR (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.ABS (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.CEIL (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F32 UnOp.Fnn.FLOOR (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.NEAREST (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.TRUNC (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.NEAREST (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.NEAREST (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.FLOOR (fN.POS (FNMag.NORM 3731382 (8 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 3702784 (8 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 16 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 64 6733150890059495904) = some [BitVec.ofNat 64 18446744073709550048] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.NEG (fN.POS (FNMag.NORM 679401524460920 (2 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 679401524460920 (2 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.SQRT (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.TRUNC (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.ABS (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.CEIL (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.ABS (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.TRUNC (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.NEAREST (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F32 UnOp.Fnn.NEG (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.CEIL (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.unop_ Choices.example_2 NumType.F32 UnOp.Fnn.ABS (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F32 UnOp.Fnn.TRUNC (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.FLOOR (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.NEG (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.TRUNC (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.ABS (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.ABS (fN.NEG (FNMag.NORM 777294 (-124) (by decide +kernel))) = some [fN.POS (FNMag.NORM 777294 (-124) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.CEIL (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F32 UnOp.Fnn.NEG (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.ABS (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.SQRT (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2617216618617683 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F32 UnOp.Fnn.FLOOR (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.FLOOR (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F32 UnOp.Fnn.NEAREST (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.TRUNC (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.CEIL (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.ABS (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.CEIL (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.NEG (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F64 UnOp.Fnn.NEAREST (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.NEG (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F64 UnOp.Fnn.TRUNC (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.ABS (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.NEG (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.TRUNC (fN.NEG (FNMag.NORM 58839002526745 (16 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 58823872086016 (16 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.NEG (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.SQRT (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.CEIL (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.FLOOR (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.ABS (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 1 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F32 UnOp.Fnn.ABS (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.TRUNC (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.FLOOR (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F32 UnOp.Fnn.NEAREST (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.SQRT (fN.NEG FNMag.INF) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.I32 (UnOp.Inn.EXTEND (Sz.mk 8 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 32 2147483648) = some [BitVec.ofNat 32 0] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.NEG (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.unop_ Choices.example_4 NumType.F32 UnOp.Fnn.ABS (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194305 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.NEG (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.SQRT (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.ABS (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.NEAREST (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.CEIL (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.unop_ Choices.example_2 NumType.F32 UnOp.Fnn.CEIL (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F64 UnOp.Fnn.CEIL (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.CEIL (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.NEG (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.SQRT (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.SQRT (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_2 NumType.F32 UnOp.Fnn.SQRT (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.ABS (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.unop_ Choices.example_4 NumType.F64 UnOp.Fnn.FLOOR (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.ABS (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F64 UnOp.Fnn.FLOOR (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.TRUNC (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.ABS (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.ABS (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F64 UnOp.Fnn.NEAREST (fN.NEG FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.NEG (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F32 UnOp.Fnn.TRUNC (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_1 NumType.F64 UnOp.Fnn.FLOOR (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.SQRT (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-537) (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F32 UnOp.Fnn.NEG (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_3 NumType.F32 UnOp.Fnn.FLOOR (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_4 NumType.F32 UnOp.Fnn.FLOOR (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.unop_ Choices.example_2 NumType.F64 UnOp.Fnn.NEAREST (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unop_ Choices.example_5 NumType.F64 UnOp.Fnn.NEAREST (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.unpack StorageType.I32 = ValType.I32 := by compute
example : Spec.unpack StorageType.I8 = ValType.I32 := by compute
example : Spec.unpack StorageType.BOT = ValType.BOT := by compute
example : Spec.unpack StorageType.F64 = ValType.F64 := by compute
example : Spec.unpack StorageType.I16 = ValType.I32 := by compute
example : Spec.unpack StorageType.V128 = ValType.V128 := by compute
example : Spec.unpack StorageType.F32 = ValType.F32 := by compute
example : Spec.unpack StorageType.I64 = ValType.I64 := by compute
example : Spec.unpack (StorageType.REF (some Null.NULL) HeapType.NOEXN) = ValType.REF (some Null.NULL) HeapType.NOEXN := by compute
example : Spec.unpackfield_ StorageType.V128 none (FieldVal.PACK PackType.I8 (BitVec.ofNat 8 128)) = none := by compute
example : Spec.unpackfield_ (StorageType.REF none HeapType.BOT) none (FieldVal.REF_FUNC_ADDR 2) = some (Val.REF_FUNC_ADDR 2) := by compute
example : Spec.unpackfield_ StorageType.I16 none (FieldVal.VCONST VecType.V128 (BitVec.ofNat 128 0)) = none := by compute
example : Spec.unpackfield_ StorageType.I8 (some Sx.S) (FieldVal.PACK PackType.I8 (BitVec.ofNat 8 128)) = some (Val.CONST NumType.I32 (BitVec.ofNat 32 4294967168)) := by compute
example : Spec.unpackfield_ StorageType.I16 none (FieldVal.REF_I31_NUM (BitVec.ofNat 31 1073741824)) = none := by compute

end Wasm
