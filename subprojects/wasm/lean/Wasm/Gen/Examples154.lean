import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vternop_ Choices.example_1 (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VTernOp.Jnn.RELAXED_LANESELECT (BitVec.ofNat 128 298234138164231397442822207485957437624) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 203983183621326465380522840731414000993) = some [BitVec.ofNat 128 306884516200251363678734798379795544766] := by compute

end Wasm
