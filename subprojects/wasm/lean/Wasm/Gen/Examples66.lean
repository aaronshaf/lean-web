import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irotl_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 111) = some (BitVec.ofNat 7 64) := by compute
example : Spec.irotl_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irotl_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irotl_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 64) := by compute
example : Spec.irotl_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.irotl_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 3221225471) := by compute
example : Spec.irotl_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irotl_ 128 (BitVec.ofNat 128 199535997161281155256083734551839517721) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 199535997161281155256083734551839517721) := by compute
example : Spec.irotl_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 93549961414698432388267067238696594906) = some (BitVec.ofNat 128 340282366920319493443731917294318649343) := by compute
example : Spec.irotl_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.irotl_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.irotl_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irotl_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.irotl_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 1) := by compute
example : Spec.irotl_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 5512) = some (BitVec.ofNat 16 128) := by compute
example : Spec.irotl_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 1) := by compute
example : Spec.irotl_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.irotl_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irotl_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.irotl_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 126) := by compute
example : Spec.irotl_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 1) := by compute
example : Spec.irotl_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.irotl_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.irotl_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 55) = some (BitVec.ofNat 8 255) := by compute
example : Spec.irotl_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 128) := by compute
example : Spec.irotl_ 64 (BitVec.ofNat 64 15065296798780208732) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 11683849523850865849) := by compute
example : Spec.irotl_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.irotl_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 1) := by compute
example : Spec.irotl_ 7 (BitVec.ofNat 7 76) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 76) := by compute
example : Spec.irotl_ 8 (BitVec.ofNat 8 56) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 28) := by compute
example : Spec.irotl_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.irotl_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.irotl_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 3) := by compute
example : Spec.irotl_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.irotl_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.irotl_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 63) := by compute
example : Spec.irotl_ 8 (BitVec.ofNat 8 46) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 46) := by compute
example : Spec.irotl_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.irotl_ 64 (BitVec.ofNat 64 4599925556072760580) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 2299962778036380290) := by compute
example : Spec.irotl_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1240739749) = some (BitVec.ofNat 32 16) := by compute
example : Spec.irotl_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.irotl_ 32 (BitVec.ofNat 32 3195716012) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2096464729) := by compute

end Wasm
