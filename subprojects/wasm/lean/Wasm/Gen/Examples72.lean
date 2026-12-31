import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ivshufflop_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 0, BitVec.ofNat 8 2] (BitVec.ofNat 128 27252978301215853058976536769464859261) (BitVec.ofNat 128 1) = none := by compute
example : Spec.ivshufflop_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 2, BitVec.ofNat 8 0] (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 18446744073709551615) := by compute
example : Spec.ixor_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 1) := by compute
example : Spec.ixor_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.ixor_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 127) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 9223372036854775806) := by compute
example : Spec.ixor_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32766) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 14846084804450164369) = some (BitVec.ofNat 64 14846084804450164368) := by compute
example : Spec.ixor_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.ixor_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.ixor_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.ixor_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ixor_ 33 (BitVec.ofNat 33 1674025734) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 6915908857) := by compute
example : Spec.ixor_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.ixor_ 7 (BitVec.ofNat 7 79) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 15) := by compute
example : Spec.ixor_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.ixor_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 56) = some (BitVec.ofNat 7 57) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 237) = some (BitVec.ofNat 8 237) := by compute
example : Spec.ixor_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute

end Wasm
