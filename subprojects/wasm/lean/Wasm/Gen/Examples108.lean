import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MAX (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.ADD (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 1] := by compute
example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.DIV (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170099645085600953119880179982291435520, BitVec.ofNat 128 340240828546070184851567483698175541248, BitVec.ofNat 128 170099645085600953129103552019146211328, BitVec.ofNat 128 340240828546070184860790855735030317056] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.DIV (BitVec.ofNat 128 0) (BitVec.ofNat 128 258339740454034720841005688685934294060) = some [BitVec.ofNat 128 170141183460469231740910675752738881536] := by compute

end Wasm
