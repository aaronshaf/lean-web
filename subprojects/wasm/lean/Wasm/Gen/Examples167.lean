import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vunop_ Choices.example_5 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.NEAREST (BitVec.ofNat 128 312072906132123864318529157522220177191) = some [BitVec.ofNat 128 312072906122503565572872980859896004608] := by compute
example : Spec.vunop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.ABS (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 1] := by compute
example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.SQRT (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 169808876501059712777343542120893382656] := by compute
example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.NEAREST (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170099645085600953119880179982291435520] := by compute
example : Spec.vunop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.FLOOR (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute

end Wasm
