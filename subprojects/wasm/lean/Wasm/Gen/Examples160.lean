import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vternop_ Choices.example_3 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VTernOp.Fnn.RELAXED_MADD (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 1] := by compute
example : Spec.vternop_ Choices.example_3 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VTernOp.Fnn.RELAXED_MADD (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vternop_ Choices.example_3 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VTernOp.Fnn.RELAXED_NMADD (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 1] := by compute
example : Spec.vternop_ Choices.example_5 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VTernOp.Fnn.RELAXED_MADD (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 1] := by compute

end Wasm
