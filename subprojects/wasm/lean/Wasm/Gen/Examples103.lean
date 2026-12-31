import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MUL (by decide +kernel)) (BitVec.ofNat 128 117051698098251652208254738869010438271) (BitVec.ofNat 128 87418260039557072568904941775608683594) = some [BitVec.ofNat 128 131789505126407457174643541223544453302] := by compute
example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MIN (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.SUB (BitVec.ofNat 128 5728459179105757119828334067383920946) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 5728459179105757119828334067383920946] := by compute

end Wasm
