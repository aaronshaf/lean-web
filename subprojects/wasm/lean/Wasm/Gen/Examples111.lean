import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.Q15MULR_SAT_S (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MAX (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MIN (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MAX (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 169808876501059712777343542120893382656] := by compute

end Wasm
