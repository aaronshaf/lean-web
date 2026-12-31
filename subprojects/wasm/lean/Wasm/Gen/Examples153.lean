import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vternop_ Choices.example_4 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) VTernOp.Jnn.RELAXED_LANESELECT (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 170141183460469231731687303715884105729] := by compute

end Wasm
