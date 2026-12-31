import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.SUB (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.RELAXED_Q15MULR_S (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 94712632215827077287229769236430050242) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MAX Sx.U (by decide +kernel)) (BitVec.ofNat 128 262151963151328061124364379023282021766) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 262151963151328061124364379023282021766] := by compute

end Wasm
