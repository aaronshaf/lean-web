import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MAX (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.DIV (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 170099645085600953119877928182477750272, BitVec.ofNat 128 340240828546070184851565231898361856000] := by compute
example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MIN (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute

end Wasm
