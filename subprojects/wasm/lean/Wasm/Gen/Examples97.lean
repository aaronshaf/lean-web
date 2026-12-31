import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) VBinOp.Jnn.ADD (BitVec.ofNat 128 102607246763154840267187880656120285467) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 272743237847536165712715676099975219482] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.RELAXED_Q15MULR_S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MAX Sx.S (by decide +kernel)) (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183381241069217422966122340155392] := by compute

end Wasm
