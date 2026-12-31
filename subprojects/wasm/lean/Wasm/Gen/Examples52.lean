import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.inv_vbytes_ VecType.V128 [UInt8.ofNat 1, UInt8.ofNat 1, UInt8.ofNat 127, UInt8.ofNat 127, UInt8.ofNat 128, UInt8.ofNat 127, UInt8.ofNat 1, UInt8.ofNat 1, UInt8.ofNat 255, UInt8.ofNat 45, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 0] = some (BitVec.ofNat 128 5192376085705626557200649554952449) := by compute
example : Spec.inv_vbytes_ VecType.V128 [UInt8.ofNat 127] = none := by compute
example : Spec.inv_vbytes_ VecType.V128 [] = none := by compute
example : Spec.inv_vbytes_ VecType.V128 [UInt8.ofNat 0, UInt8.ofNat 79, UInt8.ofNat 255, UInt8.ofNat 128, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 217, UInt8.ofNat 127, UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 255, UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 128, UInt8.ofNat 144] = some (BitVec.ofNat 128 192073465752248629522292414067152736000) := by compute
example : Spec.inv_vbytes_ VecType.V128 [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 127, UInt8.ofNat 1, UInt8.ofNat 127, UInt8.ofNat 255, UInt8.ofNat 1, UInt8.ofNat 247, UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 128, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 255] = some (BitVec.ofNat 128 339617752883433137752099909297799954432) := by compute
example : Spec.inv_vbytes_ VecType.V128 [UInt8.ofNat 127, UInt8.ofNat 0] = none := by compute
example : Spec.inv_vbytes_ VecType.V128 [UInt8.ofNat 97, UInt8.ofNat 214, UInt8.ofNat 128] = none := by compute
example : Spec.inv_zbytes_ StorageType.F32 [UInt8.ofNat 0, UInt8.ofNat 255, UInt8.ofNat 127] = none := by compute
example : Spec.inv_zbytes_ StorageType.I64 [UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 127] = none := by compute
example : Spec.inv_zbytes_ StorageType.I64 [UInt8.ofNat 27, UInt8.ofNat 127, UInt8.ofNat 255, UInt8.ofNat 89, UInt8.ofNat 1, UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 233, UInt8.ofNat 128, UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 127, UInt8.ofNat 127, UInt8.ofNat 0, UInt8.ofNat 1] = none := by compute
example : Spec.inv_zbytes_ StorageType.V128 [UInt8.ofNat 128, UInt8.ofNat 172, UInt8.ofNat 1] = none := by compute
example : Spec.inv_zbytes_ StorageType.F32 [UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 188, UInt8.ofNat 255] = some (fN.NEG (FNMag.NAN 3932416 (by decide +kernel))) := by compute
example : Spec.inv_zbytes_ StorageType.I32 [UInt8.ofNat 189, UInt8.ofNat 1, UInt8.ofNat 128] = none := by compute
example : Spec.inv_zbytes_ (StorageType.REF (some Null.NULL) HeapType.STRUCT) [UInt8.ofNat 128] = none := by compute
example : Spec.inv_zbytes_ StorageType.I8 [] = none := by compute
example : Spec.inv_zbytes_ StorageType.I16 [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 16] = none := by compute
example : Spec.inv_zbytes_ (StorageType.REF none HeapType.NOEXTERN) [UInt8.ofNat 127, UInt8.ofNat 10] = none := by compute
example : Spec.inv_zbytes_ StorageType.F64 [] = none := by compute
example : Spec.inv_zbytes_ StorageType.I32 [] = none := by compute
example : Spec.inv_zbytes_ StorageType.I16 [UInt8.ofNat 127, UInt8.ofNat 127] = some (BitVec.ofNat 16 32639) := by compute
example : Spec.inv_zbytes_ StorageType.BOT [] = none := by compute
example : Spec.inv_zbytes_ StorageType.I16 [UInt8.ofNat 255, UInt8.ofNat 128] = some (BitVec.ofNat 16 33023) := by compute
example : Spec.inv_zbytes_ StorageType.F64 [UInt8.ofNat 128, UInt8.ofNat 1, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 1, UInt8.ofNat 54, UInt8.ofNat 1, UInt8.ofNat 255] = some (fN.NEG (FNMag.NORM 340855046996352 (1009 : Int) (by decide +kernel))) := by compute
example : Spec.inv_zbytes_ StorageType.V128 [] = none := by compute
example : Spec.inv_zbytes_ StorageType.I64 [UInt8.ofNat 128, UInt8.ofNat 255, UInt8.ofNat 82, UInt8.ofNat 128, UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 1, UInt8.ofNat 1] = some (BitVec.ofNat 64 72340170679189376) := by compute
example : Spec.inv_zbytes_ StorageType.V128 [UInt8.ofNat 1, UInt8.ofNat 185, UInt8.ofNat 114, UInt8.ofNat 127, UInt8.ofNat 127, UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 128, UInt8.ofNat 128, UInt8.ofNat 255, UInt8.ofNat 128, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 127, UInt8.ofNat 76, UInt8.ofNat 127] = some (BitVec.ofNat 128 169209145892108575599466355465682860289) := by compute
example : Spec.ior_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.ior_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 127) := by compute
example : Spec.ior_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.ior_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1) := by compute
example : Spec.ior_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 3) := by compute
example : Spec.ior_ 64 (BitVec.ofNat 64 10868516501499543856) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.ior_ 16 (BitVec.ofNat 16 36667) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 36667) := by compute
example : Spec.ior_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.ior_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.ior_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 752048716) = some (BitVec.ofNat 32 2899532364) := by compute
example : Spec.ior_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.ior_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 255) := by compute
example : Spec.ior_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 3) := by compute
example : Spec.ior_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.ior_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 4058548470) = some (BitVec.ofNat 32 4058548470) := by compute
example : Spec.ior_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 48537465181299846979634712220612867654) = some (BitVec.ofNat 128 48537465181299846979634712220612867655) := by compute
example : Spec.ior_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.ior_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 219) = some (BitVec.ofNat 8 255) := by compute
example : Spec.ior_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 127) := by compute
example : Spec.ior_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 1) := by compute
example : Spec.ior_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.ior_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.ior_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 128) := by compute
example : Spec.ior_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 21425) = some (BitVec.ofNat 16 21425) := by compute
example : Spec.ior_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 255) := by compute
example : Spec.ior_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 128) := by compute

end Wasm
