import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MIN (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 108193388481229525964520092826972620342) = some [BitVec.ofNat 128 170141183460469231749387769987526033408] := by compute
example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) VBinOp.Jnn.SUB (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170146375836557138017846811987913277441] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MUL (BitVec.ofNat 128 0) (BitVec.ofNat 128 158953389627638440940901457659161218811) = some [BitVec.ofNat 128 2147483648] := by compute

end Wasm
