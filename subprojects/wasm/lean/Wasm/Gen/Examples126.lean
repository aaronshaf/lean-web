import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vextunop__ (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.U (by decide +kernel)) (BitVec.ofNat 128 282797808921059259665506332268364761098) = some (BitVec.ofNat 128 2097715185773612613761504004103864338) := by compute
example : Spec.vextunop__ (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.U (by decide +kernel)) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 1) := by compute
example : Spec.vextunop__ (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.S (by decide +kernel)) (BitVec.ofNat 128 264128356804751468673021288462920008190) = some (BitVec.ofNat 128 339591805303747051829776040585203548223) := by compute
example : Spec.vextunop__ (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.U (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 2648111804832205941349218734877573630) := by compute
example : Spec.vextunop__ (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 339617752923046005526922703901628039168) := by compute

end Wasm
