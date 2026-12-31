import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MAX (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170099645085600953119880179982291435520] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.ADD (BitVec.ofNat 128 221887562533221448921586891138332404089) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 221887562533221448921586891138332404089] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MIN (BitVec.ofNat 128 261153886802642444175188420136522042407) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170099645085600953119880179982291435520] := by compute

end Wasm
