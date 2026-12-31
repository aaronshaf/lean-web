import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.iandnot_ 64 (BitVec.ofNat 64 16556524884091592411) (BitVec.ofNat 64 11988649680858987184) = some (BitVec.ofNat 64 4721041934221624395) := by compute
example : Spec.iandnot_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 340282366920938463463374607431768211454) := by compute
example : Spec.iandnot_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 8646364399552549493) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iandnot_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iandnot_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 1121478315) = some (BitVec.ofNat 32 3173488980) := by compute
example : Spec.iandnot_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iandnot_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.iandnot_ 64 (BitVec.ofNat 64 15316929543191048541) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 6093557506336272733) := by compute
example : Spec.iandnot_ 16 (BitVec.ofNat 16 25513) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 25513) := by compute
example : Spec.iandnot_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 2) := by compute
example : Spec.iandnot_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.iandnot_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iandnot_ 32 (BitVec.ofNat 32 4287224301) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iandnot_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iandnot_ 16 (BitVec.ofNat 16 56491) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute

end Wasm
