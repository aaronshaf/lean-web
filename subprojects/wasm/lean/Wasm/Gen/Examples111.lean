import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.PMAX (BitVec.ofNat 128 88413533259381663161113201023053158865) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 88413533259381663142715786766157044177] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MIN (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 169808876501059712777343542120893382656] := by compute
example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.ADD_SAT Sx.S (by decide +kernel)) (BitVec.ofNat 128 243828260381190177038021052709880062917) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170144375661722438161544779301917680581] := by compute

end Wasm
