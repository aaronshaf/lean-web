import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VShiftOp.Jnn.SHR Sx.U) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 32 0) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VShiftOp.Jnn.SHR Sx.U) (BitVec.ofNat 128 0) (BitVec.ofNat 32 325434298) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VShiftOp.Jnn.SHR Sx.U) (BitVec.ofNat 128 267729637141155246653487175851842139515) (BitVec.ofNat 32 2872808214) = some (BitVec.ofNat 128 3992937132064699661848642346658300673) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VShiftOp.Jnn.SHR Sx.S) (BitVec.ofNat 128 1) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VShiftOp.Jnn.SHR Sx.S) (BitVec.ofNat 128 1) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VShiftOp.Jnn.SHR Sx.S) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 128 79228162514264337593543950335) := by compute

end Wasm
