import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vswizzlop_ Choices.example_2 (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VSwizzleOp.Only.RELAXED_SWIZZLE (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vswizzlop_ Choices.example_3 (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VSwizzleOp.Only.RELAXED_SWIZZLE (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 11436393314603054571514732332290651542) = some (BitVec.ofNat 128 338953139004380501197290209815545446400) := by compute
example : Spec.vternop_ Choices.example_3 (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VTernOp.Jnn.RELAXED_LANESELECT (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 18446744073709551615] := by compute

end Wasm
