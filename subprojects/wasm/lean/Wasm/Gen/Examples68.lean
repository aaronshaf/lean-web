import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ishr_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ishr_ 64 Sx.S (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ishr_ 128 Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ishr_ 32 Sx.U (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ishr_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9795638787488945697) = some (BitVec.ofNat 64 18446744072635809792) := by compute
example : Spec.ishr_ 64 Sx.S (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ishr_ 1 Sx.U (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.ishr_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.ishr_ 128 Sx.U (BitVec.ofNat 128 15432853894582776690460353999255804501) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 15432853894582776690460353999255804501) := by compute
example : Spec.ishr_ 128 Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ishr_ 0 Sx.U (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.ishr_ 32 Sx.U (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ishr_ 16 Sx.U (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 16384) := by compute
example : Spec.ishr_ 33 Sx.U (BitVec.ofNat 33 1) (BitVec.ofNat 33 328915343) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ishr_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.ishr_ 64 Sx.U (BitVec.ofNat 64 8834084605266691128) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 8834084605266691128) := by compute
example : Spec.ishr_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.ishr_ 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 3) := by compute
example : Spec.ishr_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ishr_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.ishr_ 2 Sx.U (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 0) := by compute
example : Spec.ishr_ 32 Sx.S (BitVec.ofNat 32 445027393) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 445027393) := by compute
example : Spec.ishr_ 16 Sx.S (BitVec.ofNat 16 65535) (BitVec.ofNat 16 45390) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.ishr_ 32 Sx.S (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ishr_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ishr_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 85070591730234615865843651857942052864) := by compute
example : Spec.ishr_ 8 Sx.U (BitVec.ofNat 8 255) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 255) := by compute
example : Spec.ishr_ 128 Sx.U (BitVec.ofNat 128 230610607936059984385383478003682357320) (BitVec.ofNat 128 132090480266442785451589360325584099538) = some (BitVec.ofNat 128 47689155983444) := by compute
example : Spec.ishr_ 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 182) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ishr_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2486270004) = some (BitVec.ofNat 32 4095) := by compute
example : Spec.ishr_ 8 Sx.U (BitVec.ofNat 8 255) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 1) := by compute
example : Spec.ishr_ 16 Sx.U (BitVec.ofNat 16 40735) (BitVec.ofNat 16 6866) = some (BitVec.ofNat 16 10183) := by compute
example : Spec.ishr_ 7 Sx.S (BitVec.ofNat 7 99) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 113) := by compute
example : Spec.ishr_ 33 Sx.S (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 268435455) := by compute
example : Spec.ishr_ 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 29838707903986934966032965886674177092) = some (BitVec.ofNat 128 1152921504606846975) := by compute
example : Spec.ishr_ 8 Sx.S (BitVec.ofNat 8 128) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 255) := by compute
example : Spec.ishr_ 2 Sx.U (BitVec.ofNat 2 3) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 3) := by compute
example : Spec.ishr_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ishr_ 7 Sx.U (BitVec.ofNat 7 127) (BitVec.ofNat 7 48) = some (BitVec.ofNat 7 1) := by compute
example : Spec.ishr_ 2 Sx.S (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute

end Wasm
