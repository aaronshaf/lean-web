import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vextbinop__ Choices.example_5 (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.RELAXED_DOT_S (by decide +kernel)) (BitVec.ofNat 128 332186760283080842502546612451656602886) (BitVec.ofNat 128 320187260592966088227705887823340838415) = some (BitVec.ofNat 128 303524519278929909012683061719432954576) := by compute
example : Spec.vextbinop__ Choices.example_4 (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vextbinop__ Choices.example_2 (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.S (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vextbinop__ Choices.example_1 (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.S (by decide +kernel)) (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute

end Wasm
