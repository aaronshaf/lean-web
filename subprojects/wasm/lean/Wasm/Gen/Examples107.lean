import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.ADD (BitVec.ofNat 128 1) (BitVec.ofNat 128 112232118509983858474727867732231683691) = some [BitVec.ofNat 128 112232118509983858474727867732231683691] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.PMIN (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 170141183460469231731687303715884105727] := by compute
example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.ADD (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.PMAX (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 340282366920938463463374607431768211455] := by compute

end Wasm
