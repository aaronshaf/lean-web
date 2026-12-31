import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vrelop_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VRelOp.Jnn.GE Sx.S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 268118362766702664606448125655499368502) = some (BitVec.ofNat 128 340282366920938463444927863362353627135) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VRelOp.Jnn.GE Sx.U (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vrelop_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.EQ (BitVec.ofNat 128 3273248284452435604594301616496763771) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vrelop_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.NE (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute

end Wasm
