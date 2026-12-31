import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MUL (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 333395142013815305307491659648142982570) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.ADD (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.PMIN (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 340282366920938463463374607431768211455] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.PMIN (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute

end Wasm
