import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.DIV (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 169808876501059712777343542119815446528, BitVec.ofNat 128 339950059961528944509030845835699552256, BitVec.ofNat 128 169808876540673794034475710916587421696, BitVec.ofNat 128 339950060001143025766163014632471527424, BitVec.ofNat 128 169808876501059712786566914156670222336, BitVec.ofNat 128 339950059961528944518254217872554328064, BitVec.ofNat 128 169808876540673794043699082953442197504, BitVec.ofNat 128 339950060001143025775386386669326303232] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.Q15MULR_SAT_S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MAX (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MIN (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute

end Wasm
