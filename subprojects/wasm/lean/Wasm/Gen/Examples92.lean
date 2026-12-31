import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.AVGR_U (by decide +kernel)) (BitVec.ofNat 128 0) (BitVec.ofNat 128 222644699024035452129582168054423651972) = some [BitVec.ofNat 128 111989569839313077012158818884619748162] := by compute
example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MUL (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.ADD_SAT Sx.S (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 340282366920938463463374607431768211200] := by compute

end Wasm
