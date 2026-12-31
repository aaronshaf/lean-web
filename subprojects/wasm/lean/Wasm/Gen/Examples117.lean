import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.PMAX (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 170141183460469231731687303715884105729] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.SUB (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 170099645085600953119880179982291435520] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MIN (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 33450041055299574920670505435974641083) = some [BitVec.ofNat 128 169808876501059712777343542120893382656] := by compute

end Wasm
