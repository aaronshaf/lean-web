import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vextunop__ (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 2596069201104881103183576616140798) := by compute
example : Spec.vextunop__ (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.U (by decide +kernel)) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vextunop__ (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 340279770772509196049560342183603601408) := by compute
example : Spec.vloadbits none = 128 := by compute
example : Spec.vloadbits (some (VLoadOp.ZERO (Sz.mk 64 (by decide +kernel)) (by decide +kernel))) = 64 := by compute
example : Spec.vloadbits (some (VLoadOp.SPLAT (Sz.mk 16 (by decide +kernel)))) = 16 := by compute
example : Spec.vloadbits (some (VLoadOp.SHAPE_X (Sz.mk 16 (by decide +kernel)) (Dim.mk 4 (by decide +kernel)) Sx.U (by decide +kernel))) = 64 := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) Sx.S (BitVec.ofNat 128 281224660152920784315726002763069302068) (BitVec.ofNat 128 340282366920938463463374607431768211455) = none := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 340282366920938463463374607431768211455) = none := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231713240559642174554113) := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = none := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute

end Wasm
