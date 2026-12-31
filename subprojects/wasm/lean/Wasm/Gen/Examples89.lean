import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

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
example : Spec.type (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 2 : TagInst }, { TYPE := TypeUse.IDX (BitVec.ofNat 32 0) : TagInst }], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 13220535298528255942) none) none, BYTES := [] : MemInst }, { TYPE := MemType.PAGE AddrType.I64 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) none, BYTES := [] : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [{ TYPE := GlobalType.mk none ValType.BOT, VALUE := Val.REF_ARRAY_ADDR 100 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 7, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.NONE, REFS := [] : ElemInst }, { TYPE := RefType.REF none (HeapType.REC 1), REFS := [] : ElemInst }], STRUCTS := [{ TYPE := DefType.DEF (RecType.REC []) 16, FIELDS := [] : StructInst }, { TYPE := DefType.DEF (RecType.REC []) 0, FIELDS := [] : StructInst }], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 7, FIELDS := [] : ArrayInst }, { TYPE := DefType.DEF (RecType.REC []) 2, FIELDS := [] : ArrayInst }], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 3], TAGS := [1, 0], GLOBALS := [8, 7], MEMS := [1], TABLES := [3, 0, 1], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = none := by compute
example : Spec.type (State.mk { TAGS := [{ TYPE := TypeUse.REC 1 : TagInst }], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none (HeapType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [TypeUse.REC 4, TypeUse.DEF (RecType.REC []) 2] (CompType.FUNC [ValType.V128] [ValType.F32, ValType.F32])]) 6), REFS := [] : ElemInst }, { TYPE := RefType.REF none HeapType.FUNC, REFS := [Ref.REF_FUNC_ADDR 2, Ref.REF_NULL_ADDR, Ref.REF_NULL_ADDR] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [1], TABLES := [1, 1], FUNCS := [0], DATAS := [1, 0], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 4274909703) = none := by compute
example : Spec.type (State.mk { TAGS := [{ TYPE := TypeUse.IDX (BitVec.ofNat 32 3848879501) : TagInst }], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [{ TYPE := RefType.REF none HeapType.EXN, REFS := [] : ElemInst }], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 0, FIELDS := [] : ExnInst }] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.type (State.mk { TAGS := [{ TYPE := TypeUse.REC 5 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F32, VALUE := Val.REF_HOST_ADDR 31 : GlobalInst }, { TYPE := GlobalType.mk none ValType.BOT, VALUE := Val.REF_STRUCT_ADDR 1 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [{ TYPE := DefType.DEF (RecType.REC []) 0, FIELDS := [] : ArrayInst }], EXNS := [{ TAG := 100, FIELDS := [Val.REF_ARRAY_ADDR 0] : ExnInst }, { TAG := 2, FIELDS := [Val.REF_NULL_ADDR] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [2, 7, 2], ELEMS := [0, 0], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [{ BYTES := [] : DataInst }, { BYTES := [] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 3, DefType.DEF (RecType.REC []) 2], TAGS := [255, 2, 255, 8, 0, 0, 0, 1, 0, 2, 1, 0, 33, 100, 100, 33], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = some (DefType.DEF (RecType.REC []) 3) := by compute
example : Spec.type (State.mk { TAGS := [{ TYPE := TypeUse.IDX (BitVec.ofNat 32 4294967295) : TagInst }], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 1, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }, { TYPE := DefType.DEF (RecType.REC []) 4, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.FUNC (BitVec.ofNat 32 2) [] [] : FuncInst }], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 7, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC [SubType.SUB none [TypeUse.REC 1, TypeUse.REC 3] (CompType.ARRAY (FieldType.mk none (StorageType.REF none (HeapType.REC 3))))]) 16], TAGS := [255], GLOBALS := [31, 0, 1, 2, 100, 2, 2, 33, 2, 100, 0, 1, 2], MEMS := [2, 2], TABLES := [2, 2, 33, 33, 2, 2, 2, 0, 1, 8, 0, 0, 0], FUNCS := [8, 1, 0, 31, 0, 0, 0, 33, 2, 0, 2, 0, 1], DATAS := [8, 2, 1, 0, 0, 0, 0, 2, 8, 0, 8, 1, 0], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [{ TYPE := TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 9223372036854775808) none) (RefType.REF none (HeapType.REC 3)), REFS := [] : TableInst }], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [none], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [1], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.type (State.mk { TAGS := [{ TYPE := TypeUse.DEF (RecType.REC []) 4 : TagInst }], GLOBALS := [{ TYPE := GlobalType.mk none ValType.F64, VALUE := Val.REF_EXTERN (Ref.REF_ARRAY_ADDR 0) : GlobalInst }, { TYPE := GlobalType.mk none ValType.I64, VALUE := Val.REF_HOST_ADDR 3 : GlobalInst }], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 1, DefType.DEF (RecType.REC []) 3], TAGS := [1, 2], GLOBALS := [2, 1], MEMS := [], TABLES := [], FUNCS := [0, 7], DATAS := [0], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 0) = some (DefType.DEF (RecType.REC []) 1) := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [{ TYPE := DefType.DEF (RecType.REC []) 6, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }, { TYPE := DefType.DEF (RecType.REC []) 0, MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst }, CODE := FuncCode.HOSTFUNC "a" : FuncInst }], DATAS := [{ BYTES := [UInt8.ofNat 0] : DataInst }], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 2, FIELDS := [] : ExnInst }, { TAG := 2, FIELDS := [] : ExnInst }] : Store } { LOCALS := [some Val.REF_NULL_ADDR], MODULE := { TYPES := [], TAGS := [], GLOBALS := [0], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 2530177859) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [{ NAME := [], ADDR := ExternAddr.FUNC 100 : ExportInst }] : ModuleInst } : Frame }) (BitVec.ofNat 32 2) = none := by compute
example : Spec.type (State.mk { TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [{ TAG := 255, FIELDS := [Val.REF_STRUCT_ADDR 1] : ExnInst }, { TAG := 2, FIELDS := [] : ExnInst }] : Store } { LOCALS := [], MODULE := { TYPES := [DefType.DEF (RecType.REC []) 0, DefType.DEF (RecType.REC []) 3, DefType.DEF (RecType.REC []) 3], TAGS := [2, 2], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [0], EXPORTS := [] : ModuleInst } : Frame }) (BitVec.ofNat 32 1) = some (DefType.DEF (RecType.REC []) 3) := by compute
example : Spec.typesd [Decl.TYPE (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]), Decl.TYPE (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))])] = [TypeDef.TYPE (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC [ValType.I32, ValType.I64] [ValType.F32])]), TypeDef.TYPE (RecType.REC [SubType.SUB none [] (CompType.ARRAY (FieldType.mk (some Mut.MUT) (StorageType.REF (some Null.NULL) (HeapType.IDX (BitVec.ofNat 32 0)))))])] := by compute
example : Spec.typesd [Decl.EXPORT [] (ExternIdx.GLOBAL (BitVec.ofNat 32 1)), Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none) none), Decl.GLOBAL (GlobalType.mk none (ValType.REF none HeapType.I31)) [], Decl.EXPORT [] (ExternIdx.MEM (BitVec.ofNat 32 0))] = [] := by compute
example : Spec.typesd [Decl.TAG (TypeUse.REC 16), Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 1) none) none), Decl.START (BitVec.ofNat 32 0)] = [] := by compute
example : Spec.typesd [Decl.GLOBAL (GlobalType.mk none ValType.F32) [], Decl.FUNC (BitVec.ofNat 32 0) [] [], Decl.TYPE (RecType.REC [])] = [TypeDef.TYPE (RecType.REC [])] := by compute
example : Spec.typesd [Decl.TYPE (RecType.REC [])] = [TypeDef.TYPE (RecType.REC [])] := by compute
example : Spec.typesd [] = [] := by compute
example : Spec.typesd [Decl.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 1) none) (RefType.REF none HeapType.EXN)) [], Decl.TABLE (TableType.mk AddrType.I64 (Limits.mk (BitVec.ofNat 64 2541839435360817417) none) (RefType.REF none HeapType.BOT)) []] = [] := by compute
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

end Wasm
