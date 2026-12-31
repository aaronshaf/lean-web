import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ibitselect_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ibitselect_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 3485388562) (BitVec.ofNat 32 2683502341) = some (BitVec.ofNat 32 1074528274) := by compute
example : Spec.ibitselect_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ibitselect_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 78) (BitVec.ofNat 7 69) = some (BitVec.ofNat 7 79) := by compute
example : Spec.ibitselect_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.ibitselect_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ibitselect_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2147483649) := by compute
example : Spec.ibitselect_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 3) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 3) := by compute
example : Spec.ibitselect_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 1) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 1) := by compute
example : Spec.ibitselect_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 0) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ibitselect_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ibitselect_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.ibitselect_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775808) := by compute

end Wasm
