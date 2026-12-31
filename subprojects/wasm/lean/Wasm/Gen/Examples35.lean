import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.iand_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iand_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.iand_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 1) := by compute
example : Spec.iand_ 128 (BitVec.ofNat 128 287319484169458943534327299999471838248) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iand_ 128 (BitVec.ofNat 128 268551023871381795750448490710843862117) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iand_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2450040131) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.iand_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.iand_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 127) := by compute
example : Spec.iand_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iand_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iand_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.iand_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.iand_ 16 (BitVec.ofNat 16 31761) (BitVec.ofNat 16 36705) = some (BitVec.ofNat 16 3073) := by compute
example : Spec.iand_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iand_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 127) := by compute
example : Spec.iand_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iand_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.iand_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iand_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iand_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iand_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iand_ 7 (BitVec.ofNat 7 35) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iand_ 32 (BitVec.ofNat 32 2818625437) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 671141789) := by compute
example : Spec.iand_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 1) := by compute
example : Spec.iand_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iand_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 1601446794) = some (BitVec.ofNat 33 1601446794) := by compute
example : Spec.iand_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.iand_ 33 (BitVec.ofNat 33 4510992564) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 4510992564) := by compute
example : Spec.iand_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 64) := by compute
example : Spec.iand_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iand_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 96) = some (BitVec.ofNat 7 32) := by compute
example : Spec.iand_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 1) := by compute
example : Spec.iand_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iand_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 1) := by compute
example : Spec.iandnot_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 63) := by compute
example : Spec.iandnot_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 4530) = some (BitVec.ofNat 16 61005) := by compute
example : Spec.iandnot_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iandnot_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iandnot_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iandnot_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute

end Wasm
