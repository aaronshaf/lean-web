import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.iandnot_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iandnot_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iandnot_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.iandnot_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.iandnot_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.iandnot_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iandnot_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 128) := by compute
example : Spec.iandnot_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iandnot_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.iandnot_ 7 (BitVec.ofNat 7 66) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iandnot_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.iandnot_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.iandnot_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iandnot_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 53) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iandnot_ 128 (BitVec.ofNat 128 93854596589536453782803799817615914388) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 93854596589536453782803799817615914388) := by compute
example : Spec.iandnot_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iandnot_ 8 (BitVec.ofNat 8 148) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 20) := by compute
example : Spec.iandnot_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 1) := by compute
example : Spec.iandnot_ 33 (BitVec.ofNat 33 3604589523) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iandnot_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iandnot_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.iandnot_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 63) := by compute

end Wasm
