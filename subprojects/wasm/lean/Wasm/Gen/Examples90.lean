import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MAX (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170099645085600953119880179982291435520] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.SUB (BitVec.ofNat 128 63689215483063268600266997325931689686) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170099645085600953119880179982291435520] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MIN Sx.U (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute

end Wasm
