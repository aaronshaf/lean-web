import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG FNMag.INF) = some (fN.NEG FNMag.INF) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG FNMag.INF) = some (fN.NEG FNMag.INF) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 487225 (4 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 487225 (4 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (fN.POS (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some (fN.POS (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 1229350518194974 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 1229350518194974 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F64 ConstType.F64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some (fN.NEG (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.cpacknum_ StorageType.F32 ConstType.F32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpack StorageType.I16 = some ConstType.I32 := by compute
example : Spec.cunpack StorageType.V128 = some ConstType.V128 := by compute
example : Spec.cunpack (StorageType.REF (some Null.NULL) HeapType.NONE) = none := by compute
example : Spec.cunpack StorageType.I32 = some ConstType.I32 := by compute
example : Spec.cunpack StorageType.F32 = some ConstType.F32 := by compute
example : Spec.cunpack StorageType.I8 = some ConstType.I32 := by compute
example : Spec.cunpack StorageType.F64 = some ConstType.F64 := by compute
example : Spec.cunpack StorageType.I64 = some ConstType.I64 := by compute
example : Spec.cunpack StorageType.BOT = none := by compute
example : Spec.cunpacknum_ StorageType.I32 (BitVec.ofNat 32 2147483647) ConstType.I32 = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.cunpacknum_ StorageType.I8 (BitVec.ofNat 8 128) ConstType.I32 = some (BitVec.ofNat 32 128) := by compute
example : Spec.cunpacknum_ StorageType.I8 (BitVec.ofNat 8 255) ConstType.I32 = some (BitVec.ofNat 32 255) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 2617291 (4 : Int) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 2617291 (4 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.I16 (BitVec.ofNat 16 6444) ConstType.I32 = some (BitVec.ofNat 32 6444) := by compute
example : Spec.cunpacknum_ StorageType.I32 (BitVec.ofNat 32 4294967295) ConstType.I32 = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.cunpacknum_ StorageType.I64 (BitVec.ofNat 64 18446744073709551615) ConstType.I64 = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105727) ConstType.V128 = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.cunpacknum_ StorageType.I8 (BitVec.ofNat 8 1) ConstType.I32 = some (BitVec.ofNat 32 1) := by compute
example : Spec.cunpacknum_ StorageType.I16 (BitVec.ofNat 16 65535) ConstType.I32 = some (BitVec.ofNat 32 65535) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS FNMag.INF) ConstType.F32 = some (fN.POS FNMag.INF) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.I32 (BitVec.ofNat 32 0) ConstType.I32 = some (BitVec.ofNat 32 0) := by compute
example : Spec.cunpacknum_ StorageType.I32 (BitVec.ofNat 32 2147483648) ConstType.I32 = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.cunpacknum_ StorageType.I32 (BitVec.ofNat 32 1305567881) ConstType.I32 = some (BitVec.ofNat 32 1305567881) := by compute
example : Spec.cunpacknum_ StorageType.V128 (BitVec.ofNat 128 306755511699464123648547834395685947476) ConstType.V128 = some (BitVec.ofNat 128 306755511699464123648547834395685947476) := by compute
example : Spec.cunpacknum_ StorageType.I64 (BitVec.ofNat 64 17259339379130324697) ConstType.I64 = some (BitVec.ofNat 64 17259339379130324697) := by compute
example : Spec.cunpacknum_ StorageType.I64 (BitVec.ofNat 64 9223372036854775808) ConstType.I64 = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.cunpacknum_ StorageType.V128 (BitVec.ofNat 128 0) ConstType.V128 = some (BitVec.ofNat 128 0) := by compute
example : Spec.cunpacknum_ StorageType.I32 (BitVec.ofNat 32 1) ConstType.I32 = some (BitVec.ofNat 32 1) := by compute
example : Spec.cunpacknum_ StorageType.I64 (BitVec.ofNat 64 0) ConstType.I64 = some (BitVec.ofNat 64 0) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.I64 (BitVec.ofNat 64 9223372036854775807) ConstType.I64 = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.V128 (BitVec.ofNat 128 170141183460469231731687303715884105728) ConstType.V128 = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.cunpacknum_ StorageType.I64 (BitVec.ofNat 64 1) ConstType.I64 = some (BitVec.ofNat 64 1) := by compute
example : Spec.cunpacknum_ StorageType.I8 (BitVec.ofNat 8 0) ConstType.I32 = some (BitVec.ofNat 32 0) := by compute
example : Spec.cunpacknum_ StorageType.I8 (BitVec.ofNat 8 115) ConstType.I32 = some (BitVec.ofNat 32 115) := by compute
example : Spec.cunpacknum_ StorageType.I16 (BitVec.ofNat 16 32768) ConstType.I32 = some (BitVec.ofNat 32 32768) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.I16 (BitVec.ofNat 16 32767) ConstType.I32 = some (BitVec.ofNat 32 32767) := by compute
example : Spec.cunpacknum_ StorageType.I16 (BitVec.ofNat 16 1) ConstType.I32 = some (BitVec.ofNat 32 1) := by compute
example : Spec.cunpacknum_ StorageType.I8 (BitVec.ofNat 8 127) ConstType.I32 = some (BitVec.ofNat 32 127) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.V128 (BitVec.ofNat 128 340282366920938463463374607431768211455) ConstType.V128 = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.cunpacknum_ StorageType.I16 (BitVec.ofNat 16 0) ConstType.I32 = some (BitVec.ofNat 32 0) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 3594253691537381 (-510) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 3594253691537381 (-510) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.V128 (BitVec.ofNat 128 1) ConstType.V128 = some (BitVec.ofNat 128 1) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 2796555461699403 (-1) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 2796555461699403 (-1) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG FNMag.INF) ConstType.F64 = some (fN.NEG FNMag.INF) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NAN 1 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS FNMag.INF) ConstType.F64 = some (fN.POS FNMag.INF) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) ConstType.F64 = some (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 3122897 (2 : Int) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 3122897 (2 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) ConstType.F64 = some (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG FNMag.INF) ConstType.F32 = some (fN.NEG FNMag.INF) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) ConstType.F32 = some (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) := by compute
example : Spec.cunpacknum_ StorageType.F32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) ConstType.F32 = some (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 4294967294] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 2] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F64 NumType.F32 (CvtOp.Fnn_Fnn.DEMOTE (by decide +kernel)) (fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.I64 NumType.F32 (CvtOp.Inn_Fnn.CONVERT Sx.S) (BitVec.ofNat 64 9223372036854775807) = some [fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.I64 NumType.F64 (CvtOp.Inn_Fnn.CONVERT Sx.U) (BitVec.ofNat 64 9223372036854775808) = some [fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [BitVec.ofNat 32 4290772993] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.I32 NumType.I64 (CvtOp.Inn_Inn.EXTEND Sx.U (by decide +kernel)) (BitVec.ofNat 32 3047642555) = some [BitVec.ofNat 64 3047642555] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.I64 NumType.F64 (CvtOp.Inn_Fnn.CONVERT Sx.U) (BitVec.ofNat 64 0) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.I64 NumType.F64 (CvtOp.Inn_Fnn.REINTERPRET (by decide +kernel)) (BitVec.ofNat 64 1) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [BitVec.ofNat 32 2139095041] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.I64 NumType.I32 (CvtOp.Inn_Inn.WRAP (by decide +kernel)) (BitVec.ofNat 64 0) = some [BitVec.ofNat 32 0] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.I64 NumType.F64 (CvtOp.Inn_Fnn.REINTERPRET (by decide +kernel)) (BitVec.ofNat 64 2658809421341336659) = some [fN.POS (FNMag.NORM 1685641192744019 (-433) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.I32 NumType.F32 (CvtOp.Inn_Fnn.CONVERT Sx.S) (BitVec.ofNat 32 0) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F64 NumType.F32 (CvtOp.Fnn_Fnn.DEMOTE (by decide +kernel)) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.I64 NumType.F32 (CvtOp.Inn_Fnn.CONVERT Sx.U) (BitVec.ofNat 64 18446744073709551615) = some [fN.POS (FNMag.NORM 0 (64 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.I32 NumType.F32 (CvtOp.Inn_Fnn.REINTERPRET (by decide +kernel)) (BitVec.ofNat 32 2147483648) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.I32 NumType.I64 (CvtOp.Inn_Inn.EXTEND Sx.S (by decide +kernel)) (BitVec.ofNat 32 1) = some [BitVec.ofNat 64 1] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.I64 NumType.I32 (CvtOp.Inn_Inn.WRAP (by decide +kernel)) (BitVec.ofNat 64 3283834459889932339) = some [BitVec.ofNat 32 4075624499] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [BitVec.ofNat 64 0] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.I32 NumType.F64 (CvtOp.Inn_Fnn.CONVERT Sx.S) (BitVec.ofNat 32 4294967295) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [BitVec.ofNat 64 4602678819172646912] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F64 NumType.I32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.I64 NumType.F64 (CvtOp.Inn_Fnn.CONVERT Sx.S) (BitVec.ofNat 64 10038043730015390773) = some [fN.NEG (FNMag.NORM 3708021802018333 (62 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [BitVec.ofNat 64 0] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.I32 NumType.F32 (CvtOp.Inn_Fnn.REINTERPRET (by decide +kernel)) (BitVec.ofNat 32 2147483647) = some [fN.POS (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 1069547520] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.F64 (CvtOp.Fnn_Fnn.PROMOTE (by decide +kernel)) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.I64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 2] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.I32 NumType.F64 (CvtOp.Inn_Fnn.CONVERT Sx.U) (BitVec.ofNat 32 2147483648) = some [fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [BitVec.ofNat 64 4503599627370496] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.TRUNC Sx.U) (fN.POS FNMag.INF) = some [] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [BitVec.ofNat 64 13826050856027422720] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.I32 NumType.F32 (CvtOp.Inn_Fnn.CONVERT Sx.U) (BitVec.ofNat 32 500135506) = some [fN.POS (FNMag.NORM 7240627 (28 : Int) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [BitVec.ofNat 64 9227875636482146303] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I32 (CvtOp.Fnn_Inn.TRUNC Sx.U) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [BitVec.ofNat 64 18444492273895866369] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.I32 NumType.I64 (CvtOp.Inn_Inn.EXTEND Sx.S (by decide +kernel)) (BitVec.ofNat 32 4294967295) = some [BitVec.ofNat 64 18446744073709551615] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F32 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.NEG (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some [] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 4611686018427387904] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.I32 NumType.F32 (CvtOp.Inn_Fnn.REINTERPRET (by decide +kernel)) (BitVec.ofNat 32 2147483648) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [BitVec.ofNat 32 4294967295] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [BitVec.ofNat 32 3208642560] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS FNMag.INF) = some [BitVec.ofNat 32 2139095040] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 3217031168] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 1168238 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 1066521454] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [BitVec.ofNat 64 4602678819172646912] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.U) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG FNMag.INF) = some [BitVec.ofNat 32 4286578688] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [BitVec.ofNat 32 4286578689] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [BitVec.ofNat 32 2147483647] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 14114281232179134465] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [] := by compute
example : Spec.cvtop__ Choices.example_5 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [BitVec.ofNat 64 1] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [BitVec.ofNat 64 0] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [BitVec.ofNat 32 2143289345] := by compute
example : Spec.cvtop__ Choices.example_3 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 13837309855095848960] := by compute
example : Spec.cvtop__ Choices.example_2 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 1065353216] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F32 NumType.F64 (CvtOp.Fnn_Fnn.PROMOTE (by decide +kernel)) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.cvtop__ Choices.example_4 NumType.F64 NumType.I64 (CvtOp.Fnn_Inn.REINTERPRET (by decide +kernel)) (fN.POS (FNMag.NORM 159576281183142 (-24) (by decide +kernel))) = some [BitVec.ofNat 64 4499255604024308646] := by compute
example : Spec.cvtop__ Choices.example_1 NumType.F32 NumType.I32 (CvtOp.Fnn_Inn.TRUNC Sx.S) (fN.POS (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 2147483520] := by compute

end Wasm
