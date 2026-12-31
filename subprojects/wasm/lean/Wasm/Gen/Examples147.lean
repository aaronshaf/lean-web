import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vshufflop_ (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 1, BitVec.ofNat 8 0] (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = none := by compute
example : Spec.vshufflop_ (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 1, BitVec.ofNat 8 1] (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = none := by compute
example : Spec.vshufflop_ (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 255] (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 132612723482200530718185998834220478535) = none := by compute
example : Spec.vsize VecType.V128 = 128 := by compute
example : Spec.vsizenn VecType.V128 = 128 := by compute
example : Spec.vswizzlop_ Choices.example_4 (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VSwizzleOp.Only.SWIZZLE (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vswizzlop_ Choices.example_2 (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VSwizzleOp.Only.RELAXED_SWIZZLE (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vswizzlop_ Choices.example_1 (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VSwizzleOp.Only.SWIZZLE (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute

end Wasm
