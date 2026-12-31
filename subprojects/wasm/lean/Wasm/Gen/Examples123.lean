import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vextbinop__ Choices.example_3 (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.RELAXED_DOT_S (by decide +kernel)) (BitVec.ofNat 128 332186760283080842502546612451656602886) (BitVec.ofNat 128 320187260592966088227705887823340838415) = some (BitVec.ofNat 128 303524519278929909012683061719432954576) := by compute
example : Spec.vextbinop__ Choices.example_4 (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtBinOp.Jnn_Jnn.RELAXED_DOT_S (by decide +kernel)) (BitVec.ofNat 128 332186760283080842502546612451656602886) (BitVec.ofNat 128 320187260592966088227705887823340838415) = some (BitVec.ofNat 128 4445035861471788332801570422793962192) := by compute

end Wasm
