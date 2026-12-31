import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vunop_ Choices.example_3 (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Jnn.ABS (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.FLOOR (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170099645085600953119880179982291435520] := by compute
example : Spec.vunop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.NEAREST (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vunop_ Choices.example_5 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.NEG (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 340282366881324382197019066595993976831] := by compute
example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.FLOOR (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 169808876501059712777343542120893382656] := by compute
example : Spec.vunop_ Choices.example_3 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.ABS (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170141183420855150465331762880109871103] := by compute

end Wasm
