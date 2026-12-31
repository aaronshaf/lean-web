import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.lcvtop__ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Fnn.DEMOTE ZeroOp.ZERO (by decide +kernel)) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.lcvtop__ Choices.example_4 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S (some ZeroOp.ZERO) (by decide +kernel)) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 2147483648] := by compute
example : Spec.lcvtop__ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S none (by decide +kernel)) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 2147483647] := by compute
example : Spec.lcvtop__ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.U none (by decide +kernel)) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.lcvtop__ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Fnn.DEMOTE ZeroOp.ZERO (by decide +kernel)) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.lcvtop__ Choices.example_4 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S (some ZeroOp.ZERO) (by decide +kernel)) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 3] := by compute
example : Spec.lcvtop__ Choices.example_2 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.S none (by decide +kernel)) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 4294967295] := by compute
example : Spec.lcvtop__ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S (some ZeroOp.ZERO) (by decide +kernel)) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.lcvtop__ Choices.example_5 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.U (some ZeroOp.ZERO) (by decide +kernel)) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.lcvtop__ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.U none (by decide +kernel)) (fN.NEG FNMag.INF) = some [BitVec.ofNat 32 0] := by compute
example : Spec.lcvtop__ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Fnn.PROMOTE_LOW (by decide +kernel)) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.lift_result Result.TRAP = [Instr.TRAP] := by compute
example : Spec.lift_result (Result.VALS []) = [] := by compute
example : Spec.lift_result (Result.REF_EXN_ADDR_THROW_REF 0) = [Instr.REF_EXN_ADDR 0, Instr.THROW_REF] := by compute
example : Spec.lift_result (Result.REF_EXN_ADDR_THROW_REF 2) = [Instr.REF_EXN_ADDR 2, Instr.THROW_REF] := by compute
example : Spec.lift_result (Result.VALS [Val.REF_NULL_ADDR, Val.REF_EXN_ADDR 1, Val.REF_FUNC_ADDR 1]) = [Instr.REF_NULL_ADDR, Instr.REF_EXN_ADDR 1, Instr.REF_FUNC_ADDR 1] := by compute
example : Spec.lift_result (Result.VALS [Val.REF_HOST_ADDR 0]) = [Instr.REF_HOST_ADDR 0] := by compute
example : Spec.lift_result (Result.VALS [Val.REF_I31_NUM (BitVec.ofNat 31 1073741824), Val.REF_FUNC_ADDR 2]) = [Instr.REF_I31_NUM (BitVec.ofNat 31 1073741824), Instr.REF_FUNC_ADDR 2] := by compute
example : Spec.lift_result (Result.REF_EXN_ADDR_THROW_REF 3) = [Instr.REF_EXN_ADDR 3, Instr.THROW_REF] := by compute
example : Spec.lift_result (Result.REF_EXN_ADDR_THROW_REF 1) = [Instr.REF_EXN_ADDR 1, Instr.THROW_REF] := by compute
example : Spec.littleendian [BitVec.ofNat 1 1, BitVec.ofNat 1 1] = none := by compute
example : Spec.littleendian [] = some [] := by compute
example : Spec.littleendian [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0] = none := by compute
example : Spec.littleendian [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0] = none := by compute
example : Spec.littleendian [BitVec.ofNat 1 1] = none := by compute
example : Spec.littleendian [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0] = some [UInt8.ofNat 234] := by compute
example : Spec.littleendian [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1] = some [UInt8.ofNat 143, UInt8.ofNat 188] := by compute
example : Spec.littleendian [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1] = some [UInt8.ofNat 197] := by compute
example : Spec.local_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = none := by compute
example : Spec.local_ (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F64, VALUE := Val.REF_EXN_ADDR 7 : GlobalInst }, { TYPE := GlobalType.mk none ValType.I64, VALUE := Val.REF_FUNC_ADDR 2 : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 17791173495345789177) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 6, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 0, FIELDS := [] : StructInst }, { TYPE := DefType.DEF (RecType.REC []) 4, FIELDS := [] : StructInst }], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : ArrayInst }, { TYPE := DefType.DEF (RecType.REC []) 6, FIELDS := [] : ArrayInst }], EXNS := [{ TAG := 1, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 4], TAGS := [2], GLOBALS := [0, 7], MEMS := [1], TABLES := [2, 1], FUNCS := [], DATAS := [], ELEMS := [2, 31, 31, 1, 3, 2, 255, 8, 1, 1, 0, 0, 0, 2, 7, 1], EXPORTS := [{ NAME := [], ADDR := ExternAddr.TAG 0 : ExportInst }] : ModuleInst } : Frame }) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.local_ (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.V128, VALUE := Val.REF_EXTERN (Ref.REF_FUNC_ADDR 0) : GlobalInst }], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 16941930999605491760) none) (RefType.REF none HeapType.ANY), REFS := [] : TableInst }, { TYPE := TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none HeapType.BOT), REFS := [] : TableInst }], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 0, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }, { TYPE := DefType.DEF (RecType.REC []) 0, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [{ TYPE := RefType.REF none HeapType.NONE, REFS := [Ref.REF_I31_NUM (BitVec.ofNat 31 0)] : ElemInst }, { TYPE := RefType.REF none HeapType.ARRAY, REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 3, FIELDS := [] : StructInst }], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 7, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [none, none, none], MODULE := { TYPES := [], TAGS := [2, 2, 8], GLOBALS := [100], MEMS := [], TABLES := [], FUNCS := [1, 0, 2, 100, 0, 1, 7, 2, 0, 2, 0, 0, 2, 2, 0, 1], DATAS := [0], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = some none := by compute
example : Spec.local_ (State.mk { TAGS := [{ TYPE := TypeUse.REC 2 : TagInst }, { TYPE := TypeUse.DEF (RecType.REC []) 3 : TagInst }], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1351403931) = none := by compute
example : Spec.local_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [2], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.local_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 6, FIELDS := [] : ArrayInst }, { TYPE := DefType.DEF (RecType.REC []) 1, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [1, 2], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [1, 3], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = none := by compute
example : Spec.local_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) none, BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.I31, REFS := [Ref.REF_FUNC_ADDR 2, Ref.REF_HOST_ADDR 1, Ref.REF_HOST_ADDR 2] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [2], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [255, 2], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 3786328337) = none := by compute
example : Spec.local_ (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F64, VALUE := Val.VCONST VecType.V128 (BitVec.ofNat 128 0) : GlobalInst }], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) none, BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 1688467682027864890) none) none, BYTES := [] : MemInst }], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775807) none) (RefType.REF none HeapType.BOT), REFS := [] : TableInst }, { TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none HeapType.I31), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.local_ (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F32, VALUE := Val.REF_HOST_ADDR 255 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.ANY, REFS := [] : ElemInst }, { TYPE := RefType.REF none HeapType.EXTERN, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [some (Val.VCONST VecType.V128 (BitVec.ofNat 128 340282366920938463463374607431768211455)), some (Val.VCONST VecType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105728))], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = some (some (Val.VCONST VecType.V128 (BitVec.ofNat 128 340282366920938463463374607431768211455))) := by compute
example : Spec.local_ (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none HeapType.EQ), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.BOT, REFS := [] : ElemInst }, { TYPE := RefType.REF none (HeapType.IDX (BitVec.ofNat 32 2)), REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none, none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = some none := by compute
example : Spec.lowbits 8 127 = [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0] := by compute
example : Spec.lowbits 64 18446744073709551616 = [BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0] := by compute
example : Spec.lowbits 64 9223372036854775808 = [BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.lowbits 32 2 = [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0] := by compute
example : Spec.lowbits 33 8 = [BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0] := by compute
example : Spec.lowbits 1 0 = [BitVec.ofNat 1 0] := by compute
example : Spec.lowbits 64 18446744073709551615 = [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1] := by compute
example : Spec.lowbits 0 2 = [] := by compute
example : Spec.lowbits 16 1 = [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0] := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 1 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.I32 (BitVec.ofNat 32 2147483647) = BitVec.ofNat 32 2147483647 := by compute
example : Spec.lpacknum_ LaneType.I8 (BitVec.ofNat 32 2147483648) = BitVec.ofNat 8 0 := by compute
example : Spec.lpacknum_ LaneType.I16 (BitVec.ofNat 32 3548296871) = BitVec.ofNat 16 46759 := by compute
example : Spec.lpacknum_ LaneType.I64 (BitVec.ofNat 64 1) = BitVec.ofNat 64 1 := by compute
example : Spec.lpacknum_ LaneType.I16 (BitVec.ofNat 32 0) = BitVec.ofNat 16 0 := by compute
example : Spec.lpacknum_ LaneType.I32 (BitVec.ofNat 32 1) = BitVec.ofNat 32 1 := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 1 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.I8 (BitVec.ofNat 32 4294967295) = BitVec.ofNat 8 255 := by compute
example : Spec.lpacknum_ LaneType.I64 (BitVec.ofNat 64 0) = BitVec.ofNat 64 0 := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.I64 (BitVec.ofNat 64 9223372036854775808) = BitVec.ofNat 64 9223372036854775808 := by compute
example : Spec.lpacknum_ LaneType.I64 (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 18446744073709551615 := by compute
example : Spec.lpacknum_ LaneType.I64 (BitVec.ofNat 64 9223372036854775807) = BitVec.ofNat 64 9223372036854775807 := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS FNMag.INF) = fN.POS FNMag.INF := by compute
example : Spec.lpacknum_ LaneType.I64 (BitVec.ofNat 64 2331330703594970823) = BitVec.ofNat 64 2331330703594970823 := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = fN.NEG (FNMag.NAN 1 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = fN.NEG (FNMag.NAN 8388607 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = fN.POS (FNMag.NAN 8388607 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 1753818367674302 (1020 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 1753818367674302 (1020 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = fN.NEG (FNMag.NAN 4194305 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = fN.NEG (FNMag.NAN 4194304 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = fN.POS (FNMag.NAN 1 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = fN.NEG (FNMag.NAN 1 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 7141082 (-62) (by decide +kernel))) = fN.NEG (FNMag.NORM 7141082 (-62) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS FNMag.INF) = fN.POS FNMag.INF := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 1 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG FNMag.INF) = fN.NEG FNMag.INF := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = fN.POS (FNMag.NAN 4194305 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 4451716 (1 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 4451716 (1 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = fN.POS (FNMag.NAN 4194304 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 1 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = fN.POS (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG FNMag.INF) = fN.NEG FNMag.INF := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = fN.POS (FNMag.NORM 0 (-126) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = fN.POS (FNMag.NAN 1 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel)) := by compute
example : Spec.lpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 1857806752879694 (-765) (by decide +kernel))) = fN.NEG (FNMag.NORM 1857806752879694 (-765) (by decide +kernel)) := by compute
example : Spec.lsize LaneType.F32 = 32 := by compute
example : Spec.lsize LaneType.I8 = 8 := by compute
example : Spec.lsize LaneType.I16 = 16 := by compute
example : Spec.lsize LaneType.F64 = 64 := by compute
example : Spec.lsize LaneType.I32 = 32 := by compute
example : Spec.lsize LaneType.I64 = 64 := by compute
example : Spec.lsizenn LaneType.I8 = 8 := by compute
example : Spec.lsizenn LaneType.I32 = 32 := by compute
example : Spec.lsizenn LaneType.I64 = 64 := by compute
example : Spec.lsizenn LaneType.F64 = 64 := by compute
example : Spec.lsizenn LaneType.I16 = 16 := by compute
example : Spec.lsizenn LaneType.F32 = 32 := by compute
example : Spec.lsizenn1 LaneType.F64 = 64 := by compute
example : Spec.lsizenn1 LaneType.I16 = 16 := by compute
example : Spec.lsizenn1 LaneType.I8 = 8 := by compute
example : Spec.lsizenn1 LaneType.I32 = 32 := by compute
example : Spec.lsizenn1 LaneType.F32 = 32 := by compute
example : Spec.lsizenn1 LaneType.I64 = 64 := by compute
example : Spec.lsizenn2 LaneType.F64 = 64 := by compute
example : Spec.lsizenn2 LaneType.I8 = 8 := by compute
example : Spec.lsizenn2 LaneType.F32 = 32 := by compute
example : Spec.lsizenn2 LaneType.I64 = 64 := by compute
example : Spec.lsizenn2 LaneType.I32 = 32 := by compute
example : Spec.lsizenn2 LaneType.I16 = 16 := by compute
example : Spec.lunpack LaneType.I64 = NumType.I64 := by compute
example : Spec.lunpack LaneType.I16 = NumType.I32 := by compute
example : Spec.lunpack LaneType.F32 = NumType.F32 := by compute
example : Spec.lunpack LaneType.I32 = NumType.I32 := by compute
example : Spec.lunpack LaneType.F64 = NumType.F64 := by compute
example : Spec.lunpack LaneType.I8 = NumType.I32 := by compute
example : Spec.lunpacknum_ LaneType.I32 (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I8 (BitVec.ofNat 8 127) = some (BitVec.ofNat 32 127) := by compute
example : Spec.lunpacknum_ LaneType.I16 (BitVec.ofNat 16 32767) = some (BitVec.ofNat 32 32767) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I8 (BitVec.ofNat 8 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.lunpacknum_ LaneType.I64 (BitVec.ofNat 64 11421705555288296280) = some (BitVec.ofNat 64 11421705555288296280) := by compute
example : Spec.lunpacknum_ LaneType.I16 (BitVec.ofNat 16 37849) = some (BitVec.ofNat 32 37849) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I16 (BitVec.ofNat 16 32768) = some (BitVec.ofNat 32 32768) := by compute
example : Spec.lunpacknum_ LaneType.I64 (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I32 (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.lunpacknum_ LaneType.I8 (BitVec.ofNat 8 42) = some (BitVec.ofNat 32 42) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I64 (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.lunpacknum_ LaneType.I8 (BitVec.ofNat 8 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I32 (BitVec.ofNat 32 286409990) = some (BitVec.ofNat 32 286409990) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I8 (BitVec.ofNat 8 128) = some (BitVec.ofNat 32 128) := by compute
example : Spec.lunpacknum_ LaneType.I64 (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.lunpacknum_ LaneType.I64 (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I16 (BitVec.ofNat 16 65535) = some (BitVec.ofNat 32 65535) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG FNMag.INF) = some (fN.NEG FNMag.INF) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I64 (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 310198695287042 (1020 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 310198695287042 (1020 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS FNMag.INF) = some (fN.POS FNMag.INF) := by compute
example : Spec.lunpacknum_ LaneType.I16 (BitVec.ofNat 16 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 4244073926314643 (-2) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4244073926314643 (-2) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I8 (BitVec.ofNat 8 255) = some (BitVec.ofNat 32 255) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I16 (BitVec.ofNat 16 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.I32 (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.lunpacknum_ LaneType.I32 (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG FNMag.INF) = some (fN.NEG FNMag.INF) := by compute
example : Spec.lunpacknum_ LaneType.I32 (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 7706407 (-24) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 7706407 (-24) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 6448701 (16 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 6448701 (16 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (fN.POS (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.lunpacknum_ LaneType.F64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) := by compute

end Wasm
