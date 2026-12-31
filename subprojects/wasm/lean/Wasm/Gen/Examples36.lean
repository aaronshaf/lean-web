import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.iandnot_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 45443752236492607016841740978537656220) = some (BitVec.ofNat 128 294838614684445856446532866453230555235) := by compute
example : Spec.iandnot_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 7726338731) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iandnot_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.iandnot_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.iandnot_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iandnot_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.iandnot_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iandnot_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 12792864943539275579281660677329786692) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iandnot_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 4294967294) := by compute
example : Spec.iandnot_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 65534) := by compute
example : Spec.iandnot_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.iandnot_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iandnot_ 7 (BitVec.ofNat 7 104) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 40) := by compute
example : Spec.iandnot_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 18446744073709551614) := by compute
example : Spec.iandnot_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iandnot_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 255) := by compute
example : Spec.iandnot_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2147483648) := by compute

end Wasm
