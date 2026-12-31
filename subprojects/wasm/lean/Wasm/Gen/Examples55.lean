import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ior_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.ior_ 128 (BitVec.ofNat 128 298242110704096153288811175908207273178) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 298242110704096153288811175908207273178) := by compute
example : Spec.ior_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.ior_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.ior_ 33 (BitVec.ofNat 33 7765762461) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 7765762461) := by compute
example : Spec.ior_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 1) := by compute
example : Spec.ior_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1) := by compute
example : Spec.ior_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ior_ 32 (BitVec.ofNat 32 2012189367) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 2012189367) := by compute
example : Spec.ior_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.ior_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 3786079845351153753) = some (BitVec.ofNat 64 3786079845351153753) := by compute
example : Spec.ior_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.ior_ 8 (BitVec.ofNat 8 211) (BitVec.ofNat 8 54) = some (BitVec.ofNat 8 247) := by compute
example : Spec.ior_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 3) := by compute
example : Spec.ior_ 16 (BitVec.ofNat 16 54150) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 54150) := by compute
example : Spec.ior_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.ior_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 7634730018989271887) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.ior_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.ior_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.ior_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 994315509) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.ior_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.ior_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 1) := by compute
example : Spec.ior_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.ior_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 127) := by compute
example : Spec.ior_ 32 (BitVec.ofNat 32 1436168772) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 3583652420) := by compute
example : Spec.ior_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775809) := by compute
example : Spec.ior_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.ior_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.ior_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 50) = some (BitVec.ofNat 7 63) := by compute
example : Spec.ior_ 7 (BitVec.ofNat 7 5) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 63) := by compute
example : Spec.ior_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 4294967297) := by compute

end Wasm
