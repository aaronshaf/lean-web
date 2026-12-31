import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vextbinop__ Choices.example_5 (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.DOT_S (by decide +kernel)) (BitVec.ofNat 128 323596140155362515305927559643103978312) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340280806284593323708264042350220637569) := by compute
example : Spec.vextbinop__ Choices.example_5 (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.U (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vextbinop__ Choices.example_2 (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.S (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vextbinop__ Choices.example_2 (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.U (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 65535) := by compute

end Wasm
