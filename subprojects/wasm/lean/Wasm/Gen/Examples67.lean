import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irotl_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 16711158905321796657) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.irotl_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.irotl_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.irotl_ 16 (BitVec.ofNat 16 15865) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 40700) := by compute
example : Spec.irotl_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.irotl_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irotl_ 33 (BitVec.ofNat 33 3077799400) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 6295117445) := by compute
example : Spec.irotl_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 0) := by compute
example : Spec.irotl_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 16) := by compute
example : Spec.irotl_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 127) := by compute
example : Spec.irotl_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 3923396669) = some (BitVec.ofNat 33 8589934575) := by compute
example : Spec.irotl_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4) := by compute
example : Spec.irotr_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.irotr_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.irotr_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.irotr_ 33 (BitVec.ofNat 33 6657324577) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 7623629584) := by compute
example : Spec.irotr_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 1) := by compute
example : Spec.irotr_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.irotr_ 128 (BitVec.ofNat 128 261185855884286342558807834422074971179) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 261185855884286342558807834422074971179) := by compute
example : Spec.irotr_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irotr_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 0) := by compute
example : Spec.irotr_ 64 (BitVec.ofNat 64 11253007083845596616) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 11253007083845596616) := by compute
example : Spec.irotr_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irotr_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 2) := by compute
example : Spec.irotr_ 16 (BitVec.ofNat 16 26600) (BitVec.ofNat 16 48433) = some (BitVec.ofNat 16 13300) := by compute
example : Spec.irotr_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 2) := by compute
example : Spec.irotr_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.irotr_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.irotr_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 255) := by compute
example : Spec.irotr_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 16384) := by compute
example : Spec.irotr_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 274084308155541966933158740853117064064) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irotr_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1561261544) = some (BitVec.ofNat 32 4286578687) := by compute
example : Spec.irotr_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 8520823005) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irotr_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 3) := by compute
example : Spec.irotr_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 3) := by compute
example : Spec.irotr_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 2) := by compute
example : Spec.irotr_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 1) := by compute
example : Spec.irotr_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 255211775190703847597530955573826158591) := by compute
example : Spec.irotr_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.irotr_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 199941100568642344485827479606044958062) = some (BitVec.ofNat 128 131072) := by compute
example : Spec.irotr_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 4294967294) := by compute

end Wasm
