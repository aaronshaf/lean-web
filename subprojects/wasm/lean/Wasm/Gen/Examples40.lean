import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ibitselect_ 128 (BitVec.ofNat 128 89386794042594500566875235287570627688) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 279386299056843812099728565653555389465) = some (BitVec.ofNat 128 148870451945470892754986924677630001134) := by compute
example : Spec.ibitselect_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.ibitselect_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 9004) (BitVec.ofNat 16 7752) = some (BitVec.ofNat 16 16236) := by compute
example : Spec.ibitselect_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 1) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 1) := by compute
example : Spec.ibitselect_ 16 (BitVec.ofNat 16 39836) (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.ibitselect_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 1) (BitVec.ofNat 8 133) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ibitselect_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.ibitselect_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 128) (BitVec.ofNat 8 86) = some (BitVec.ofNat 8 128) := by compute
example : Spec.ibitselect_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 45) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ibitselect_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.ibitselect_ 32 (BitVec.ofNat 32 1918600656) (BitVec.ofNat 32 0) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 1918600656) := by compute
example : Spec.ibitselect_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.ibitselect_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 0) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 32768) := by compute

end Wasm
