import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.ADD (BitVec.ofNat 128 216569774770909535141080272151180667936) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170099645085600953119880179982291435520] := by compute
example : Spec.vbitmaskop_ (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 32 32768) := by compute
example : Spec.vbitmaskop_ (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 328408011779876287437377468302714755407) = some (BitVec.ofNat 32 154) := by compute
example : Spec.vbitmaskop_ (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 32 7) := by compute
example : Spec.vbitmaskop_ (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.vbitmaskop_ (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 1) = some (BitVec.ofNat 32 0) := by compute

end Wasm
