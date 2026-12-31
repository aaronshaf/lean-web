import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.TRUNC (BitVec.ofNat 128 71814868111552347612288874821215961586) = some [BitVec.ofNat 128 68841996338795944418647998464] := by compute
example : Spec.vunop_ Choices.example_5 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) VUnOp.Jnn.ABS (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 5192376087906286159508272029171713] := by compute
example : Spec.vunop_ Choices.example_2 (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Jnn.NEG (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) VUnOp.Jnn.NEG (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vunop_ Choices.example_4 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.CEIL (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 4607182418800017408] := by compute
example : Spec.vunop_ Choices.example_5 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.TRUNC (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 0] := by compute

end Wasm
