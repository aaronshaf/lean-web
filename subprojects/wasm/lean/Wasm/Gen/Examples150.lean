import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vternop_ Choices.example_5 (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VTernOp.Jnn.RELAXED_LANESELECT (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 170141183460469231731687303715884105727] := by compute
example : Spec.vternop_ Choices.example_1 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) VTernOp.Jnn.RELAXED_LANESELECT (BitVec.ofNat 128 0) (BitVec.ofNat 128 29873118848693217776356966233215691620) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 29873118848693217776356966233215691620] := by compute
example : Spec.vternop_ Choices.example_2 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) VTernOp.Jnn.RELAXED_LANESELECT (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183460469231731687303715884105727] := by compute

end Wasm
