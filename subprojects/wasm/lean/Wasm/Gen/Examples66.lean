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
example : Spec.ishl_ 64 (BitVec.ofNat 64 16208237753771838167) (BitVec.ofNat 64 15281818910119747413) = some (BitVec.ofNat 64 5446704254446206976) := by compute

end Wasm
