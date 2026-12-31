import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vextbinop__ Choices.example_1 (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.U (by decide +kernel)) (BitVec.ofNat 128 140262268440679747077042301701662733640) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 70131134188352497221877174090292264960) := by compute
example : Spec.vextbinop__ Choices.example_4 (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.DOT_S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 255214371339133115011345220821990768640) := by compute
example : Spec.vextbinop__ Choices.example_2 (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.U (by decide +kernel)) (BitVec.ofNat 128 32406918414467363460679495369031559905) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute

end Wasm
