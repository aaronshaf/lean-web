import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MAX (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 4586817744802106314244581629854071172) = some [BitVec.ofNat 128 4586817744802106314244581626918993920] := by compute
example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MAX (BitVec.ofNat 128 0) (BitVec.ofNat 128 132726805658166287329099672485893134267) = some [BitVec.ofNat 128 132726805658166287312431977629189406720] := by compute
example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.SUB_SAT Sx.U (by decide +kernel)) (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 0] := by compute

end Wasm
