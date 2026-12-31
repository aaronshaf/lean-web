import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VShiftOp.Jnn.SHL (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VShiftOp.Jnn.SHR Sx.U) (BitVec.ofNat 128 1) (BitVec.ofNat 32 3458260093) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VShiftOp.Jnn.SHR Sx.S) (BitVec.ofNat 128 0) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VShiftOp.Jnn.SHL (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 32 0) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VShiftOp.Jnn.SHL (BitVec.ofNat 128 183656581735877500155254650610922223864) (BitVec.ofNat 32 1) = some (BitVec.ofNat 128 27030796550816536847134693785781268976) := by compute

end Wasm
