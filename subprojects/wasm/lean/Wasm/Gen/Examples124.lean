import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vextbinop__ Choices.example_4 (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.RELAXED_DOT_S (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 86098506095908141484291088266478260295) = some (BitVec.ofNat 128 71) := by compute
example : Spec.vextbinop__ Choices.example_3 (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.RELAXED_DOT_S (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vextbinop__ Choices.example_4 (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 255214371339133115011345220821990768640) := by compute

end Wasm
