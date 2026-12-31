import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vswizzlop_ Choices.example_3 (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VSwizzleOp.Only.SWIZZLE (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 1334440654591915542993625911497130241) := by compute
example : Spec.vswizzlop_ Choices.example_5 (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VSwizzleOp.Only.RELAXED_SWIZZLE (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 318240572078225136108067933328622483692) = some (BitVec.ofNat 128 1324035778154543541093150459267317760) := by compute
example : Spec.vswizzlop_ Choices.example_1 (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VSwizzleOp.Only.SWIZZLE (BitVec.ofNat 128 137427568562669456554895620833324167554) (BitVec.ofNat 128 124629272691159499454130940585070992251) = some (BitVec.ofNat 128 6488064) := by compute

end Wasm
