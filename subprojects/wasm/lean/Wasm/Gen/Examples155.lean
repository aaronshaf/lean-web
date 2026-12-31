import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vternop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VTernOp.Fnn.RELAXED_NMADD (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 174633265823820952913934914099025802121) = some [BitVec.ofNat 128 174633265823820952913934914099025802121] := by compute
example : Spec.vternop_ Choices.example_3 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) VTernOp.Jnn.RELAXED_LANESELECT (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170141183460469231731687303715884105727] := by compute

end Wasm
